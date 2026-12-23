#!/usr/bin/env python3
"""Verify release-file integrity, archived evidence, equation pointers and local links.
This program does not run Lean or certify the scope of a mathematical argument.
"""
from pathlib import Path
import csv, json, re, sys
from audit_lean import ALLOWED
from urllib.parse import unquote, urlsplit
from audit_lean import ROOT, ARCHIVE, inventory, check_logs, require, digest


def location(path, line, marker):
    text = path.read_text(encoding='utf-8').splitlines()
    require(1 <= line <= len(text) and marker in text[line-1], f'{path.name}:{line}')


def rows(rel):
    with (ARCHIVE/rel).open(encoding='utf-8-sig',newline='') as f:
        return list(csv.DictReader(f))


def check_m41(mods, catalog, recorded):
    # Read existing records only. No Lean code is executed by this command.
    extra = ROOT/'Range'
    meta = json.loads((ARCHIVE/'snapshot.json').read_text())
    require(digest(extra/'sources.sha256')==meta['range_source_manifest_sha256'], 'range manifest')
    manifest = {n:h for h,n in (s.split('  ') for s in (extra/'sources.sha256').read_text().splitlines())}
    addons = [Path(n).stem for n in manifest]
    require(len(mods)==551 and len(addons)==17 and not set(mods)&set(addons), 'module lists')
    require(set(manifest)=={p.name for p in extra.glob('*.lean')}, 'range sources')
    require('let names := "'+' '.join(mods)+'"' in (ARCHIVE/'ReplayRoots.lean').read_text(), 'replay roots')
    deps = json.loads((ROOT/'Lean/lake-manifest.json').read_text())['packages']
    locked = {p['name']:p['rev'] for p in deps}
    require(locked=={r['package']:r['actual'] for r in rows('dependencies.csv') if r['locked']==r['actual'] and r['tracked changes']=='0'}, 'dependencies')
    for name,h in manifest.items():
        require('Range/'+name in recorded and digest(extra/name)==h, name)
    require([r['module'] for r in rows('range/modules.csv')]==addons,'range order')
    for r in rows('range/modules.csv'):
        require(manifest[r['module']+'.lean']==r['source sha256'], r['module'])
    replay = (ARCHIVE/'range/replay.log').read_text().splitlines()
    require(replay==[v+m for m in addons for v in ('replaying ', 'checked ')], 'range replay')
    steps = rows('range/build.csv')
    require(len(steps)==22 and all(r['exit']=='0' for r in steps), 'range build records')
    for step,log in [('ReplayAddon','replay'),('Environment','environment'),('Signatures','signatures')]:
        require([x['log sha256'] for x in steps if x['step']==step]==[digest(ARCHIVE/('range/'+log+'.log'))],step)
    env = (ARCHIVE/'range/environment.log').read_text().splitlines()
    require(env[:2]==['MATCH RTwo.CAR.uniform_integrated Actual.recover',
                      'MATCH RTwo.CAR.uniform_integrated_order Actual.recover_order'], 'entry type recovery')
    env_items = [json.loads(e[5:]) for e in env if e.startswith('ITEM ')]
    require(len(env_items)==305 and all(not e['unsafe'] and set(e['axioms'])<=ALLOWED for e in env_items), 'range environment')
    declared = {e['name']:e for e in env_items}
    lines = (ARCHIVE/'range/signatures.log').read_text().splitlines()
    extra_index = rows('range/inventory.csv')
    require(len(extra_index)==129 and sum(x['kind']=='theorem' for x in extra_index)==107,'range inventory')
    for x in extra_index:
        name=x['name']
        location(extra/(x['module']+'.lean'),int(x['line']),name.split('.')[-1])
        require(declared[name]['module']==x['module'] and set(declared[name]['axioms'])==set(filter(None,x['axioms'].split(', '))),name)
        require(lines[int(x['log start'])-1].startswith("'"+name+"' "),name)
    entries = rows('export/logic.csv')
    index = {r['name']:r for r in entries}
    require(len(entries)==len(index)==6957 and {r['module'] for r in entries}==set(mods+addons), 'logical inventory')
    require(all(set(filter(None,r['axioms'].split(';')))<=ALLOWED for r in entries), 'axiom closure')
    require(sum(int(r['direct_refs']) for r in entries)==485623,'reference count')
    require(sum(r['source_kind']=='theorem' for r in entries)==2859, 'named proof count')
    for x in catalog:
        key=x['declaration']
        if x['visibility']=='private': key='_private.'+Path(x['module_file']).stem+'.0.'+key
        r=index[key]
        require(r['source_kind']=='theorem' and r['location']==x['module_file']+':'+x['line'],key)
        require(set(filter(None,r['axioms'].split(';')))==(set() if x['printed_axioms']=='none' else set(x['printed_axioms'].split(', '))),key)
    for x in extra_index:
        require(index[x['name']]['location']==x['module']+'.lean:'+x['line'],x['name'])
    runtime=rows('export/runtime.csv')
    require(len(runtime)==8 and all(r['logical_incoming_edges']=='0' and r['logical_definition'] in index for r in runtime),'runtime exclusions')
    checks=rows('export/checkers.csv')
    require(len(checks)==len({r['tool'] for r in checks})==5 and all(r['exit']=='0' for r in checks) and len({r['input_sha256'] for r in checks})==1,'export checks')
    readback=(ARCHIVE/'export/readback.log').read_text().splitlines()
    require(readback[-1]=='SUMMARY all=55889 project=6957 omitted=8 normalized=4320 localNormalized=1497 failures=0','readback totals')
    seen={}
    for line in readback[:-1]:
        m=re.fullmatch(r'LOCAL (.+) raw=(true|false) match=true',line)
        require(m is not None,line)
        seen[m[1]]='direct' if m[2]=='true' else 'normalized'
    require(len(readback)==6958 and seen=={k:x['readback'] for k,x in index.items()},'readback identities')
    tests=rows('export/substitutions.csv')
    require(len(tests)==12 and sum(x['expected']=='reject' and x['exit']=='1' and x['identified']=='1' for x in tests)==8 and
            sum(x['expected']=='accept' and x['exit']=='0' for x in tests)==4,'proof substitutions')
    ctrl=rows('export/identity.csv')
    require(len(ctrl)==2 and all(r['exit']=='1' and r['mismatch']=='FAIL '+r['theorem']+' params=true type=true value=false' for r in ctrl),'identity controls')
    print('Checked 17 additional modules, 107 named proofs and 6,957 logical entries across both layers.')
    return index


def main():
    recorded = set()
    for item in (ROOT/'SHA256SUMS.txt').read_text().splitlines():
        key, name = item.split('  ',1)
        path = ROOT / name
        require(path.resolve().is_relative_to(ROOT) and not path.is_symlink() and name not in recorded, name)
        require(path.is_file() and digest(path)==key, name)
        recorded.add(name)
    mods, _, catalog = inventory()
    require({'Lean/' + m + '.lean' for m in mods} <= recorded, 'Lean modules missing from manifest')
    require(all('verification/' + n in recorded for n in (
        'Audit.lean', 'build.log', 'replay.log', 'signatures.log', 'declarations.csv',
        'correspondence.csv', 'versions.txt', 'snapshot.json')), 'verification files missing from manifest')
    check_logs(ARCHIVE, mods, catalog, fresh=True)
    names = check_m41(mods, catalog, recorded)
    with (ARCHIVE/'correspondence.csv').open(newline='') as f:
        rows=list(csv.DictReader(f))
    require([r['equation'] for r in rows]==[str(i) for i in range(1,18)]+['S'+str(i) for i in range(1,51)], 'equation sequence')
    for row in rows:
        require(row['status'] in {'model','result','component','alternative','example'}, row['equation'])
        require(row['scope'].strip() and (row['related_declarations'] or row['status']=='example'), row['equation'])
        require(row['tex_file'] in recorded and row['pdf'] in recorded,row['equation'])
        location(ROOT/row['tex_file'], int(row['line']), '\\label{'+row['tex_label']+'}')
        points=[]
        for q in row['related_declarations'].split():
            require(q in names, q)
            points.append('Lean/'+names[q]['location'])
            filename, lineno = names[q]['location'].split(':')
            location(ROOT/'Lean'/filename, int(lineno), q.split('.')[-1])
        require('; '.join(points)==row['lean_locations'],row['equation'])
    # Keep the established English URL usable and the five displays identical.
    en = (ROOT/'README.md').read_text(encoding='utf-8')
    zh = (ROOT/'README.zh-CN.md').read_text(encoding='utf-8')
    require(en == (ROOT/'README.en.md').read_text(encoding='utf-8'), 'English overview mirror')
    def displays(text):
        return re.findall(r'^```math\n(.*?)\n```$', text, re.M | re.S)
    require(len(displays(en)) == 5 and displays(en) == displays(zh), 'overview equations')
    links=0
    for n in sorted(recorded):
        if not n.endswith(('.md','.html')): continue
        src = ROOT / n
        text = src.read_text(encoding='utf-8')
        # The overview uses one relative file per responsive picture source.
        urls = re.findall(r'\b(?:href|src|srcset)="([^"]+)"', text)
        if n.endswith('.md'):
            urls.extend(re.findall(r'\]\(([^)\s]+)\)', text))
        for url in urls:
            u=urlsplit(url)
            if u.scheme or u.netloc: continue
            target = (src.parent / unquote(u.path)).resolve()
            require(target.is_relative_to(ROOT) and target.exists(), f'{n} -> {url}')
            if target.is_file():
                rel=target.relative_to(ROOT).as_posix()
                require(rel in recorded or rel=='SHA256SUMS.txt',rel)
            if a:=re.fullmatch(r'L(\d+)(?:-L(\d+))?',u.fragment):
                require(1<=int(a[1])<=int(a[2] or a[1])<=len(target.read_text().splitlines()),url)
            links+=1
    print(f'{len(recorded)} file digests, {len(rows)} equation entries and {links} local references checked.')
    print('Archived evidence only. Use tools/audit_lean.py for a fresh project build and kernel replay.')


if __name__=='__main__':
    main()
