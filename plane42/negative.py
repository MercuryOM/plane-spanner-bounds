"""Negative control. The theorem statement stays fixed. Replace only its value with Nat."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from replay import binary,sha,REF
import os,sys,json,subprocess as sp,time
if not __debug__:raise RuntimeError('Enable assertions')
src=Path(sys.argv[1]).resolve()
assert sha(src)==REF
wd=Path(sys.argv[2]).resolve()
wd.mkdir(exist_ok=False)
dst=wd/'bad.ndjson'
names={0:''}
changes=0
target='R42.L.price_ok'
with src.open('rb') as f,dst.open('wb') as out:
 for line in f:
  if line.startswith(b'{"in":'):
   x=json.loads(line)
   n=x.get('str',x.get('num'))
   names[x['in']]=(names[n['pre']]+'.'+str(n.get('str',n.get('i')))).lstrip('.')
  elif line.startswith(b'{"thm":'):
   th=json.loads(line)['thm']
   if names[th['name']]==target:
    print('replace',target,'value',th['value'],'with expr 1 (Nat)',flush=True)
    th['value']=1
    line=json.dumps({'thm':th},separators=(',',':')).encode()+b'\n'
    changes+=1
  if b'"ie":1}' in line:assert names[json.loads(line)['const']['name']]=='Nat'
  out.write(line)
assert changes==1
print('negative file',sha(dst),flush=True)
def reject(tool):
 t=time.monotonic()
 args=['--from-export'] if tool.startswith('lean') else ['--verified','--jobs=2']
 log=wd/(tool+'.log')
 with log.open('wb') as out:
  rc=sp.call([binary(tool),*args,dst.name],cwd=wd,env=dict(os.environ,LEAN_NUM_THREADS='1',TEMP=str(wd),TMP=str(wd),TMPDIR=str(wd)),stdout=out,stderr=sp.STDOUT,creationflags=getattr(sp,'CREATE_NO_WINDOW',0)|getattr(sp,'BELOW_NORMAL_PRIORITY_CLASS',0))
 s=log.read_text('utf8',errors='replace')
 print(tool,'exit',rc,'seconds',round(time.monotonic()-t,1),s[-650:],flush=True)
 assert rc==1 and target in s,(tool,rc)
with ThreadPoolExecutor(3) as pool:list(pool.map(reject,['leanchecker-paranoid','con-ron','con-leche']))
print('PASS negative')

