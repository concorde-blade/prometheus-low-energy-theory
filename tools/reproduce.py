#!/usr/bin/env python3
"""Regenerate the finite diagnostics and plots without changing any archived result."""
from pathlib import Path
import csv, json, math, os, subprocess, sys

root = Path(__file__).resolve().parents[1]
results = root/'work/results'
results.mkdir(exist_ok=True, parents=True)
if not __debug__ or os.environ.get('PYTHONOPTIMIZE'):
    raise SystemExit('Run without -O or PYTHONOPTIMIZE: the numerical checks use assertions.')

def same(a,b,key):
    if isinstance(a,dict):
        assert a.keys()==b.keys(),key
        for k,v in a.items():
            if k not in ('python','numpy','scipy','matplotlib'):
                same(v,b[k],key+'.'+k)
    elif isinstance(a,list):
        assert len(a)==len(b),key
        for i,(x,y) in enumerate(zip(a,b)):
            same(x,y,f'{key}[{i}]')
    else:
        assert math.isclose(float(a),float(b),rel_tol=2e-8,abs_tol=2e-10), (key,a,b)

def load(p):
    if p.suffix=='.json': return json.loads(p.read_text())
    with p.open(newline='') as f: return list(csv.DictReader(f))

for name in ('examples','graded_reset','boundaries','overview','readme_figures'):
    subprocess.run([sys.executable,'-B',str(root/'tools'/(name+'.py'))],cwd=root,check=True)
for data in sorted((root/'data').iterdir()):
    if data.suffix in ('.csv','.json'):
        same(load(data),load(results/data.name),data.name)
        print('Matched:',data.name)
ring = root/'figures/ring-scales.csv'
same(load(ring), load(results/ring.name), ring.name)
print('Matched:', ring.name)
assets = ['chain.pdf', 'overview.pdf', 'overview.png']
for stem in ('spectral-window', 'filter-transport', 'proof-dependencies', 'ring-pulses'):
    assets.extend(stem + suffix for suffix in ('.pdf', '.png', '-dark.png'))
    if stem != 'spectral-window':
        assets.extend(stem + suffix for suffix in ('-mobile.png', '-mobile-dark.png'))
for asset in assets:
    assert (results/asset).stat().st_size > 1000, asset
print('Finite checks passed. See work/results/. These checks do not establish a uniform theorem.')
