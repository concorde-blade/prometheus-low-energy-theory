"""Rebuild the retained-subspace add-on after tools/audit_lean.py builds the core.
Only use this script in a separate release copy with the pinned dependencies.
"""
from audit_lean import ROOT, ARCHIVE, inventory, check_logs
from pathlib import Path
import csv,hashlib,json,os,re,shutil,subprocess as sp,sys,tomllib
if not __debug__:raise SystemExit('Enable assertions')
base=ROOT/'Range'
candidate=ROOT
stage=ROOT/'work/lean-replay'
out=ROOT/'work/range-replay'
assert len(sys.argv)==1 and not out.exists(), 'Use a fresh output directory'
assert stage.is_dir() and stage.resolve().is_relative_to(ROOT)
roots=['Range'+s for s in 'Operators Calculus Spectra Registers Lines Responses Records Drive Kernel Rank Counting Tests Model Order Recover RecoverOrder Sharp'.split()]
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
assert sha(base/'sources.sha256')=='8cb17f84256f7cff639829a48820035dedf98ec9e4b552e119585e88285405ab'
assert sorted(f.stem for f in base.glob('*.lean'))==sorted(roots)
manifest=''.join(sha(base/(k+'.lean'))+'  '+k+'.lean\n' for k in roots)
assert (base/'sources.sha256').read_text()==manifest
env=dict(os.environ,GIT_ALLOW_PROTOCOL='file',MATHLIB_NO_CACHE_ON_UPDATE='1',GIT_TERMINAL_PROMPT='0',LEAN_NUM_THREADS='1')
mods=tomllib.loads((candidate/'Lean/lakefile.toml').read_text())['lean_lib'][0]['roots']
assert len(mods)==551 and not set(roots)&set(mods)
dest=out/'.lake/build/lib/lean';dest.mkdir(parents=True);logs=out/'records';logs.mkdir();runlog=[]
def run(argv,log,cwd):
    f=logs/(log+'.log')
    with f.open('xb') as fd:proc=sp.run(argv,cwd=cwd,env=env,stdout=fd,stderr=sp.STDOUT)
    text=f.read_text();runlog.append([log,proc.returncode,sha(f),len(text.splitlines())])
    with (logs/'exit.csv').open('w',newline='',encoding='utf-8-sig') as fd:
        w=csv.writer(fd);w.writerow(['step','exit','log sha256','lines']);w.writerows(runlog)
    if proc.returncode or re.search(r'(?m)(?:^|: )(?:warning|error)(?:\(|:)|\bsorryAx\b',text):raise RuntimeError(log+' failed\n'+text[-1500:])
    print(log,proc.returncode,flush=True);return text
modules, core_files, catalogue=inventory()
assert modules==mods
for p in [*core_files, ARCHIVE/'Audit.lean', ARCHIVE/'ReplayRoots.lean']:
    assert sha(stage/p.name)==sha(p),p.name
check_logs(stage,mods,catalogue,fresh=True)
for pkg in json.loads((stage/'lake-manifest.json').read_text())['packages']:
    dep=stage/'.lake/packages'/pkg['name']
    assert sp.check_output(['git','rev-parse','HEAD'],cwd=dep,env=env,text=True).strip()==pkg['rev']
assert 'version 4.37.1,' in run(['lean','--version'],'Version',stage)
search=sp.check_output(['lake','env','printenv','LEAN_PATH'],cwd=stage,env=env,text=True).strip().split(os.pathsep)
paths=[(stage/z).resolve() for z in search if z]
for m in mods:
    assert next(k for k in paths if (k/(m+'.olean')).is_file())==(stage/'.lake/build/lib/lean').resolve()
assert all(not (z/(r+'.olean')).exists() for z in paths for r in roots)
env['LEAN_PATH']=os.pathsep.join(map(str,[dest,*paths]));assert not list(dest.iterdir())
items=[];deps=[];seen=set();matches=[]
for suffix,old,name in [('', 'CARLiteral','Model'),('_order','CARLiteralOrder','Order')]:
    ref=(candidate/'Lean'/(old+'.lean')).read_text().split('theorem uniform_integrated'+suffix+' ',1)[1].split(' := by\n  let u := strictScale',1)[0]
    new=(base/('Range'+name+'.lean')).read_text().split('theorem literal_'+name.lower()+' ',1)[1]
    rev=(base/('RangeRecover'+('Order' if suffix else '')+'.lean')).read_text().split('theorem recover'+suffix+' ',1)[1]
    assert new.startswith(ref+' ∧\n') and rev.startswith(ref+' := by\n')
    matches.append([old,len(ref.encode()),hashlib.sha256(ref.encode()).hexdigest()])
def save(name,head,rows):
    with (logs/name).open('x',encoding='utf-8-sig',newline='') as f:
        w=csv.writer(f);w.writerow(head);w.writerows(rows)
save('prefix.csv',['base','bytes','binder and conclusion prefix sha256'],matches)
for r in roots:
    src=base/(r+'.lean');s=src.read_text();assert not src.is_symlink()
    assert not re.search(r'(?<!\w)(sorry|admit|axiom|unsafe|native_decide|opaque|sorryAx|implemented_by|run_tac|extern|partial|elab|macro|instance)(?!\w)',s),r
    assert not re.search(r'(?m)^(?:#|run_cmd|private |attribute |set_option (?:linter|debug|warningAsError))',s)
    assert s.count('namespace Actual\n')==1 and s.endswith('end Actual\n')
    imports=re.findall(r'^public import (\S+)$',s,re.M)
    assert set(imports)<=set(mods)|seen|{'Mathlib.Analysis.InnerProductSpace.Adjoint'} and len(imports)>0
    deps.append([r,','.join(imports),len(s.splitlines()),sha(src)])
    for i,line in enumerate(s.splitlines(),1):
        if m:=re.match(r'^(?:@\[expose\] )?(?:noncomputable )?(def|theorem|abbrev) (\S+)',line):
            items.append([r,i,m[1],'Actual.'+m[2]])
    shutil.copyfile(src,out/src.name);seen.add(r)
    run(['lean','-j1','-DwarningAsError=true','-o',str(dest/(r+'.olean')),src.name],r,out)
assert sorted(k.stem for k in dest.glob('*.olean'))==sorted(roots)
save('modules.csv',['module','direct imports','lines','source sha256'],deps)
assert len({x[3] for x in items})==len(items)
intro='module\n'+''.join('import all '+r+'\n' for r in roots)
def driver(k,s):
    path=out/(k+'.lean');path.write_text(s);shutil.copyfile(path,logs/path.name)
    return run(['lean','-j1','-DwarningAsError=true',path.name],k,out)
audit=intro+'set_option pp.deepTerms true\nset_option pp.maxSteps 4000000\nset_option pp.proofs false\n'
for _,_,tag,n in items:audit+=f'#print axioms {n}\n#check @{n}\n'+(f'#print {n}\n' if tag!='theorem' else '')
text=driver('Signatures',audit);lines=text.splitlines()
found=[(i+1,m[1],m[2] or '') for i,line in enumerate(lines) if (m:=re.match(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",line))]
allowed={'propext','Classical.choice','Quot.sound'}
assert [a[1] for a in found]==[x[3] for x in items] and all(set(filter(None,x[2].split(', ')))<=allowed for x in found)
scan=intro+'''import Lean
open Lean Elab Command
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
run_cmd do
  let env ← getEnv
  for (orig,rev) in [("RTwo.CAR.uniform_integrated","Actual.recover"),("RTwo.CAR.uniform_integrated_order","Actual.recover_order")] do
    let some a := env.find? orig.toName | throwError "missing candidate"
    let some b := env.find? rev.toName | throwError "missing recovery"
    let t := b.type.instantiateLevelParams b.levelParams (a.levelParams.map Level.param)
    unless a.type == t do throwError "elaborated recovery differs: {orig}"
    IO.println ("MATCH " ++ orig ++ " " ++ rev)
  let roots : Array String := #'''+json.dumps(roots)+'''
  let selected : NameSet := roots.foldl (fun s x => s.insert x.toName) {}
  for raw in roots do
    let some idx := env.getModuleIdx? raw.toName | throwError "missing: {raw}"
    for ci in env.header.moduleData[idx.toNat]!.constants do
      let name := ci.name
      let tag := match ci with
        | .defnInfo _ => "def"
        | .thmInfo _ => "theorem"
        | _ => "other"
      let mut used := #[]
      for n in ci.getUsedConstantsAsSet do
        if let some k := env.getModuleIdxFor? n then
          let m := env.header.moduleNames[k.toNat]!
          if selected.contains m || m == `CARLiteral || m == `CARLiteralOrder then used := used.push n.toString
      let axs ← collectAxioms name
      let row := Json.mkObj [("module",toJson raw),("name",toJson name.toString),("tag",toJson tag),
        ("unsafe",toJson ci.isUnsafe),("axioms",toJson (axs.map (·.toString))),("used",toJson used)]
      IO.println ("ITEM " ++ row.compress)
'''
scanlog=driver('Environment',scan);assert len([a for a in scanlog.splitlines() if a.startswith('MATCH ')])==2
envs=[json.loads(a[5:]) for a in scanlog.splitlines() if a.startswith('ITEM ')]
assert all(a['tag']!='other' and not a['unsafe'] and set(a['axioms'])<=allowed for a in envs)
by={a['name']:a for a in envs};assert len(by)==len(envs)
for (m,i,tag,n),(_,_,ax) in zip(items,found):
    assert by[n]['module']==m and set(by[n]['axioms'])==set(filter(None,ax.split(', ')))
    assert (tag=='theorem')==(by[n]['tag']=='theorem')
def closure(name):
    seen=set();todo=[name]
    while todo:
        n=todo.pop()
        if n not in seen:seen.add(n);todo.extend(by[n]['used'] if n in by else [])
    return seen
hi=closure('Actual.literal_model');lo=closure('Actual.literal_order')
for c,suf,root in [(hi,'','Actual.literal_model'),(lo,'_order','Actual.literal_order')]:
    assert 'RTwo.CAR.uniform_integrated'+suf in c
    assert all('Actual.'+n in c for n in ['count_all','count_sector','low_spaces','sector_spaces','original_rank','bare_kernel','word_exact','register_output','history_output','drive_output','ground_lines','dressed_line'])
    assert root in by['Actual.recover'+suf]['used'] and 'RTwo.CAR.uniform_integrated'+suf not in by['Actual.recover'+suf]['used']
assert 'Actual.true_exponential' in hi and 'Actual.site_ratio' in hi and 'Actual.site_ratio' not in lo
assert 'RTwo.CAR.uniform_integrated' not in lo and 'RTwo.CAR.uniform_integrated_order' not in hi
save('inventory.csv',['module','line','kind','name','axioms','log start','log end','high closure','low closure'],[row+[x[2],x[0],(found[j+1][0]-1 if j+1<len(items) else len(lines)),int(row[3] in hi),int(row[3] in lo)] for j,(row,x) in enumerate(zip(items,found))])
replay=(ARCHIVE/'ReplayRoots.lean').read_text();assert replay.count(' '.join(mods))==1
assert driver('ReplayAddon',replay.replace(' '.join(mods),' '.join(roots))).splitlines()==[s+r for r in roots for s in ['replaying ','checked ']]
assert all(sha(out/(r+'.lean'))==sha(base/(r+'.lean')) for r in roots)
assert manifest==''.join(sha(base/(k+'.lean'))+'  '+k+'.lean\n' for k in roots)
assert len(items)==129 and sum(x[2]=='theorem' for x in items)==107
summary=dict(base_modules=len(mods),base_mode='verified existing logs',modules=len(roots),source_lines=sum(x[2] for x in deps),source_manifest_sha=sha(base/'sources.sha256'),named=len(items),proofs=sum(x[2]=='theorem' for x in items),env_constants=len(envs),high_named=sum(x[3] in hi for x in items),low_named=sum(x[3] in lo for x in items),exit_records=len(runlog),kernel_replay=len(roots),type_matches=2)
(logs/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');print(summary,flush=True)
