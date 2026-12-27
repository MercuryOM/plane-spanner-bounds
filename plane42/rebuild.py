"""Offline, isolated build. Invoke using python -B rebuild.py NEW_DIRECTORY [--workers N]."""
from pathlib import Path
import re,os,sys,json,shutil,time,subprocess as sp,argparse
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
from replay import binary,sha,REF
HERE=Path(__file__).resolve().parent
ROOTS='bottleneck digits exact_maximal exact_mixed exact_plane lower plane_lower radicals result42 strictH unique_route'.split()
AX={'propext','Classical.choice','Quot.sound'}
def env_for(d):
 p=Path(os.environ['R42_PACKAGES']).resolve(strict=True)
 bins=Path(os.environ['R42_BIN']).resolve(strict=True)
 deps=[p/k/'.lake/build/lib/lean' for k in json.loads((HERE/'packages.json').read_text()) if k!='Cli']
 for path in deps:
  if not path.is_dir():raise FileNotFoundError(path)
  if any(path.glob('R*.olean')) and any((path/f.with_suffix('.olean').name).exists() for f in HERE.glob('R*.lean')):raise RuntimeError('module collision')
 e=dict(os.environ,TEMP=str(d),TMP=str(d),TMPDIR=str(d),LEAN_NUM_THREADS='1',RAYON_NUM_THREADS='1',LEAN_PATH=os.pathsep.join(map(str,[d,*deps])),PATH=str(bins)+os.pathsep+os.environ['PATH'])
 for k in ['LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_OPTS','LEAN_AR','LEAN_CC']:e.pop(k,None)
 return e,bins/('lean.exe' if os.name=='nt' else 'lean')
def main():
 if not __debug__:raise RuntimeError('Enable assertions')
 ap=argparse.ArgumentParser()
 ap.add_argument('out',type=Path)
 ap.add_argument('--workers',type=int,default=2)
 ap.add_argument('--no-export',action='store_true')
 a=ap.parse_args()
 d=a.out.resolve()
 d.mkdir(parents=True,exist_ok=False)
 e,lean=env_for(d)
 info=sp.check_output([lean,'--version'],env=e,cwd=d).decode().strip()
 print(info,sha(lean),flush=True)
 assert '4.38.0-rc1' in info and '4b0b4e960f45' in info
 def run(cmd,log):
  t=time.monotonic()
  with (d/log).open('wb') as out:
   rc=sp.call(cmd,cwd=d,env=e,stdout=out,stderr=sp.STDOUT,creationflags=getattr(sp,'BELOW_NORMAL_PRIORITY_CLASS',0)|getattr(sp,'CREATE_NO_WINDOW',0))
  if rc:raise RuntimeError((log,rc,(d/log).read_bytes()[-800:]))
  print('OK',log,round(time.monotonic()-t,2),flush=True)
 files={f.stem:f for f in HERE.glob('R*.lean')}
 generated={'RData','RGeneric','RNear','RWitness'}|{m for m in files if m.startswith(('RLeaf','RDag','RCut'))}
 assert len(files)==40 and len(generated)==28
 for name in ['gen.py','witness.py','points.csv','upper.json','exact.gz','exact.json','lean-toolchain']+[f.name for m,f in files.items() if m not in generated]:
  shutil.copyfile(HERE/name,d/name)
 for g in ['gen','witness']:run([sys.executable,'-B','-I','-X','utf8',g+'.py'],g+'.log')
 dep={}
 for m,f in files.items():
  src=(d/f.name).read_text('utf-8')
  assert src==f.read_text('utf-8'),m
  assert not re.search(r'\b(axiom|axioms(?! )|constant|sorry|sorryAx|admit|unsafe|opaque|partial|meta|native_decide|bv_decide|ofReduceBool|trustCompiler|skipKernelTC|run_cmd|elab|macro|syntax|notation|extern|implemented_by|initialize|set_option\s+debug)\b|#(eval|exit)|[\u202a-\u202e\u2066-\u2069]',src),m
  deps=set(re.findall(r'^import (\S+)$',src,re.M))
  assert deps-set(files)<={'Mathlib.Analysis.Real.Sqrt','Mathlib.Tactic'}
  dep[m]=deps&set(files)
 print('Regenerated 28 modules from scratch. 40 source texts match, modulo newlines.',flush=True)
 assert not list(d.glob('*.olean'))
 def build(m):
  assert not (d/(m+'.olean')).exists()
  run([lean,'-j1','-s65536','-DmaxRecDepth=16384','-DautoImplicit=false','-o',m+'.olean',m+'.lean'],m+'.log')
  out=(d/(m+'.log')).read_text('utf-8')
  assert not re.search('warning:|error:|sorryAx|trustCompiler|ofReduceBool',out)
  axs=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',out)
  assert len(axs)==files[m].read_text('utf-8').count('#print axioms') and all(set(x.split(', '))<=AX for x in axs)
  assert (d/(m+'.olean')).stat().st_size>0
  return m
 done=set()
 active=set()
 with ThreadPoolExecutor(a.workers) as pool:
  while dep or active:
   for m in sorted(list(dep),key=lambda m:(m.startswith('RLeaf'),m)):
    if dep[m]<=done and len(active)<a.workers:
     active.add(pool.submit(build,m))
     del dep[m]
   assert active,'cyclic imports'
   ready,active=wait(active,return_when=FIRST_COMPLETED)
   for f in ready:done.add(f.result())
 assert done==set(files)
 print('PASS 40',sum(sha(f)==sha(d/f.name) for f in files.values()),'byte matches',flush=True)
 if not a.no_export:
  exporter=binary('leanexport')
  print('leanexport',sha(exporter),flush=True)
  run([exporter,'RResult','--',*['R42.L.'+x for x in ROOTS]],'proof.ndjson')
  h=sha(d/'proof.ndjson')
  print('export',h,'matches archived export:',h==REF,flush=True)
if __name__=='__main__':main()
