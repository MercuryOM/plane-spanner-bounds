"""Run one or more checkers on the same exported proof. No network access."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from hashlib import file_digest
import sys,subprocess as sp,shutil,time,os,argparse
REF='9e912e4f8073edfb98f680d587ae2e0ffca31c29629b1280abff55fa7e39b03a'
COMBINED='e9af5fe7e8204ec34a4fcb22740531f84c5266032b87015f1addf22375b9a839'
def sha(p):
 with p.open('rb') as f:return file_digest(f,'sha256').hexdigest()
def binary(n):
 name=n+('.exe' if os.name=='nt' else '')
 if os.getenv('R42_TOOLS') and (p:=Path(os.environ['R42_TOOLS'])/name).is_file():return p.resolve()
 return Path(shutil.which(name) or name).resolve(strict=True)
def main():
 ap=argparse.ArgumentParser()
 ap.add_argument('proof',type=Path)
 ap.add_argument('checkers',nargs='+',choices=['leanchecker-paranoid','con-leche','con-ron'])
 ap.add_argument('--jobs',type=int,default=3)
 ap.add_argument('--parallel',action='store_true')
 ap.add_argument('--other-export',action='store_true',help='Allow a different serialization for a local rebuild')
 a=ap.parse_args()
 f=a.proof.resolve(strict=True)
 h=sha(f)
 if h not in (REF,COMBINED) and not a.other_export:raise ValueError('Not the archived proof')
 wd=f.parent
 env=dict(os.environ,TEMP=str(wd),TMP=str(wd),TMPDIR=str(wd),LEAN_NUM_THREADS='1')
 def run(name):
  log=wd/(name+'.log')
  exe=binary(name)
  args=['--from-export'] if name.startswith('lean') else ['--verified','--jobs='+str(a.jobs),'--progress=30s']
  print('START',name,sha(exe),*args,h,flush=True)
  t=time.monotonic()
  with log.open('wb') as out:
   rc=sp.call([exe,*args,f.name],cwd=wd,env=env,stdout=out,stderr=sp.STDOUT,creationflags=getattr(sp,'BELOW_NORMAL_PRIORITY_CLASS',0)|getattr(sp,'CREATE_NO_WINDOW',0))
  tail=log.read_text('utf8',errors='replace')[-500:]
  print('EXIT',name,rc,round(time.monotonic()-t,2),tail,flush=True)
  return rc==0 and sha(f)==h and (not name.startswith('lean') or 'Lean default kernel accepts the solution' in tail)
 with ThreadPoolExecutor(len(a.checkers) if a.parallel else 1) as pool:
  if not all(list(pool.map(run,a.checkers))):raise SystemExit(1)
 print('PASS',h,flush=True)
if __name__=='__main__':main()
