#!/usr/bin/env python3
"""Verify release-file integrity, archived evidence, equation pointers and local links.
This program does not run Lean or certify the scope of a mathematical argument.
"""
from pathlib import Path
import csv, re, sys
from urllib.parse import unquote, urlsplit
from audit_lean import ROOT, ARCHIVE, inventory, check_logs, require, digest


def location(path, line, marker):
    text = path.read_text(encoding='utf-8').splitlines()
    require(1 <= line <= len(text) and marker in text[line-1], f'{path.name}:{line}')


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
    names = {row['declaration']:row for row in catalog}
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
            points.append('Lean/'+names[q]['module_file']+':'+names[q]['line'])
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
