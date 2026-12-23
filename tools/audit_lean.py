#!/usr/bin/env python3
"""Build and replay the M41 core and its range add-on, checking its explicit declarations."""
import argparse, csv, hashlib, json, os, re, shutil, subprocess, sys, tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / 'Lean'
ARCHIVE = ROOT / 'verification'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def require(condition, message):
    if not condition:
        raise SystemExit('Check failed: ' + str(message))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inventory():
    meta = json.loads((ARCHIVE / 'snapshot.json').read_text())
    for name, expected in {**meta['unchanged_files'], **meta['audit_files']}.items():
        require(digest(ROOT / name) == expected, name)
    mods = tomllib.loads((SRC / 'lakefile.toml').read_text())['lean_lib'][0]['roots']
    files = sorted([*SRC.glob('*.lean'), *(SRC / n for n in ('lean-toolchain','lakefile.toml','lake-manifest.json'))])
    require(len(mods) == len(set(mods)) == meta['project_modules'], 'module count')
    require(sorted(mods) == sorted(p.stem for p in SRC.glob('*.lean')), 'module list')
    require(hashlib.sha256(''.join(digest(p) for p in files).encode()).hexdigest() == meta['lean_source_digest'], 'Lean source digest')
    rows = {}
    for mod in mods:
        name = mod + '.lean'
        text = (SRC / name).read_text()
        require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|opaque|sorryAx|implemented_by|run_tac)\b', text), name)
        stack = []
        for i, line in enumerate(text.splitlines(), 1):
            if m := re.match(r'^namespace (\S+)', line):
                stack.append(m[1])
            elif m := re.match(r'^end (\S+)', line):
                require(stack.pop() == m[1], name)
            # In this source set @[simp] can precede a theorem on the same line.
            elif m := re.match(r'^\s*(?:@\[[^\]]+\]\s+)*(private )?(?:theorem|lemma)\s+([^\s(\[{]+)', line):
                q = '.'.join([*stack, m[2]])
                require(q not in rows, q)
                rows[q] = (name, str(i), 'private' if m[1] else 'public')
        require(not stack, name)
    with (ARCHIVE / 'declarations.csv').open(newline='') as f:
        catalog = list(csv.DictReader(f))
    require(len(catalog) == len(rows) == meta['named_theorems_and_lemmas'], 'declaration count')
    require(list(rows) == [r['declaration'] for r in catalog], 'index order')
    for r in catalog:
        require(rows[r['declaration']] == (r['module_file'],r['line'],r['visibility']), r['declaration'])
    audit = (ARCHIVE / 'Audit.lean').read_text()
    require(re.findall(r'^import all (\S+)$', audit, re.M) == mods, 'audit module imports')
    commands = re.findall(r'^#print axioms (\S+)$', audit, re.M)
    require(list(rows) == commands, 'audit inventory')
    return mods, files, catalog


def check_logs(folder, mods, catalog, fresh=False):
    build = (folder / 'build.log').read_text()
    require('Build completed successfully' in build, 'build exit')
    require(not re.search(r'(^|: )(error|warning)(\(|:)|\bsorryAx\b', build, re.M), 'build diagnostics')
    if fresh:
        for mod in mods:
            require(re.search(r'Built ' + re.escape(mod) + r'\b', build), 'fresh build of '+mod)
    text = (folder / 'signatures.log').read_text()
    require(not re.search(r'\bsorryAx\b|(^|: )(error|warning)(\(|:)', text, re.M), 'Lean diagnostics')
    ax = re.findall(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",text,re.M)
    require(len(ax) == len(catalog), 'printed axiom count')
    for (q, names), row in zip(ax, catalog):
        actual = set(names.split(', ')) if names else set()
        expected = set() if row['printed_axioms']=='none' else set(row['printed_axioms'].split(', '))
        prefix = '_private.' + Path(row['module_file']).stem + '.0.' if row['visibility']=='private' else ''
        require(q == prefix + row['declaration'] and actual == expected and actual <= ALLOWED, q)
    replay = (folder / 'replay.log').read_text()
    require(replay.splitlines() == [verb + m for m in mods for verb in ('replaying ', 'checked ')], 'kernel replay inventory')
    print('Checked',len(catalog),'named declarations and',len(mods),'project modules in',folder.name)


def run():
    require(__debug__, 'run with assertions enabled')
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--fetch',action='store_true',help='obtain the pinned public dependencies and Mathlib cache via Lake')
    args = cli.parse_args()
    mods, files, catalog = inventory()
    stage = ROOT / 'work' / 'lean-replay'
    stage.mkdir(parents=True, exist_ok=True)
    require(not (stage / '.lake/build').exists(), 'use a fresh checkout (work/lean-replay/.lake/build exists)')
    for p in [*files, ARCHIVE / 'Audit.lean', ARCHIVE / 'ReplayRoots.lean']:
        shutil.copyfile(p, stage / p.name)
    env = dict(os.environ, GIT_TERMINAL_PROMPT='0')
    env.setdefault('LEAN_NUM_THREADS','2')
    def command(out, *cmd):
        print('Running:', *cmd[:5], flush=True)
        with (stage / out).open('w') as f:
            rc = subprocess.call(cmd, cwd=stage, env=env, stdout=f, stderr=subprocess.STDOUT)
        require(rc == 0, f'see work/lean-replay/{out}')
    if args.fetch:
        command('dependencies.log','lake','exe','cache','get')
    else:
        env.update(GIT_ALLOW_PROTOCOL='file',MATHLIB_NO_CACHE_ON_UPDATE='1')
    manifest = json.loads((SRC / 'lake-manifest.json').read_text())
    for dep in manifest['packages']:
        pkg = stage / '.lake/packages' / dep['name']
        require(pkg.is_dir(), 'preload the pinned packages or pass --fetch')
        head = subprocess.check_output(['git','rev-parse','HEAD'], cwd=pkg, text=True).strip()
        require(head == dep['rev'], 'revision of '+dep['name'])
    version = subprocess.check_output(['lean','--version'], cwd=stage, env=env, text=True)
    require('version 4.37.1,' in version, 'Lean version')
    command('build.log','lake','--no-cache','build','Checks')
    command('signatures.log','lake','env','lean','-DwarningAsError=true','Audit.lean')
    command('replay.log','lake','env','lean','-j2','-DwarningAsError=true','ReplayRoots.lean')
    for p in files:
        require(digest(stage/p.name)==digest(p),p.name)
    check_logs(stage, mods, catalog, fresh=True)
    subprocess.run([sys.executable, '-B', str(ROOT/'tools/build_range.py')], cwd=ROOT, env=env, check=True)
    print('Project modules only; hypotheses, imported dependencies and manuscript correspondence require separate review.')


if __name__=='__main__':
    run()
