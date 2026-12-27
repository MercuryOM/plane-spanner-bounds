"""Build the supplementary modules in a completed project build and export the combined closure."""
from pathlib import Path
from rebuild import env_for,ROOTS,HERE,AX
from replay import binary,sha
import os,sys,shutil,subprocess as sp,re
def main():
 if not __debug__:raise RuntimeError('Enable assertions')
 d=Path(sys.argv[1]).resolve(strict=True)
 e,lean=env_for(d)
 assert (d/'RResult.olean').is_file()
 for m in ['Shift','ShiftPay','General']:
  assert not (d/(m+'.olean')).exists()
  shutil.copyfile(HERE/(m+'.lean'),d/(m+'.lean'))
  with (d/(m+'.log')).open('wb') as out:
   sp.run([lean,'-j1','-s65536','-DmaxRecDepth=16384','-DautoImplicit=false','-o',m+'.olean',m+'.lean'],cwd=d,env=e,stdout=out,stderr=sp.STDOUT,check=True,creationflags=getattr(sp,'BELOW_NORMAL_PRIORITY_CLASS',0)|getattr(sp,'CREATE_NO_WINDOW',0))
  log=(d/(m+'.log')).read_text('utf8')
  assert not re.search('warning:|error:|sorryAx|ofReduceBool|trustCompiler',log)
  if m=='General':
   a=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log)
   assert len(a)==4 and all(set(v.split(', '))<=AX for v in a)
  print('OK',m,sha(d/(m+'.lean')),flush=True)
 roots=['R42.L.'+m for m in ROOTS]+['Audit42.'+m for m in ['fromOriginal','shifted','general','witness']]
 if '--no-export' not in sys.argv:
  f=d/'combined.ndjson'
  with f.open('wb') as out:
   sp.run([binary('leanexport'),'General','--',*roots],cwd=d,env=e,stdout=out,check=True,creationflags=getattr(sp,'BELOW_NORMAL_PRIORITY_CLASS',0)|getattr(sp,'CREATE_NO_WINDOW',0))
  print('combined',sha(f),f.stat().st_size,flush=True)
if __name__=='__main__':main()
