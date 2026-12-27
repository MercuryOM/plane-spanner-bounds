"""Inspect actual theorem dependencies in a lean4export 3.2 NDJSON file."""
import sys,json,gzip,re,hashlib
from pathlib import Path
from collections import Counter
from array import array
if not __debug__:raise RuntimeError("Enable assertions")
wd=Path(__file__).resolve().parent
rows=gzip.open(wd/'exact.gz','rt').readlines()
expect={'n':set(range(len(rows))),'c':{int(r.split()[1]) for r in rows if r.startswith('R')},'l':{i for i,r in enumerate(rows) if r.startswith('L')}}
base='R42.L.'
roots=[base+s for s in 'bottleneck digits exact_maximal exact_mixed exact_plane lower plane_lower radicals result42 strictH unique_route'.split()]
extra=['Audit42.'+s for s in 'fromOriginal shifted general witness'.split()]
p=Path(sys.argv[1])
with p.open('rb') as f: print('sha256',hashlib.file_digest(f,'sha256').hexdigest())
# Negative slots name constants. A nonnegative slot points to another expression.
names=['']; left=array('i');right=array('i');third=array('i')
records=Counter();decl={};kind={}
def register(k,d):
 n=d['name']
 assert n not in decl and not d.get('isUnsafe',False) and d.get('safety','safe')=='safe'
 decl[n]=[d['type']]+([d['value']] if 'value' in d else [])+[x['rhs'] for x in d.get('rules',[])]
 kind[n]=k
with p.open('rb') as f:
 meta=json.loads(next(f))['meta']
 assert meta['format']['version']=='3.2.0'
 print(meta)
 for line in f:
  z=json.loads(line)
  if 'ie' in z:
   assert z['ie']==len(left)
   a=b=c=0
   if 'app' in z:
    t=z['app'];a=t['arg'];b=t['fn']
   elif 'const' in z:a=-z['const']['name']
   elif 'lam' in z or 'forallE' in z or 'letE' in z:
    t=z.get('lam') or z.get('forallE') or z['letE']
    a=t['type'];b=t['body'];c=t.get('value',0)
   elif 'proj' in z:
    t=z['proj'];a=-t['typeName'];b=t['struct']
   else:assert set(z)&{'sort','bvar','natVal','strVal'}
   assert max(a,b,c)<len(left) or (len(left)==0 and 'sort' in z)
   left.append(a);right.append(b);third.append(c)
  elif 'in' in z:
   assert z['in']==len(names)
   t=z.get('str') or z['num']
   names.append((names[t['pre']]+'.'+str(t.get('str',t.get('i')))).lstrip('.'))
  elif 'il' in z:continue
  else:
   [(k,d)]=z.items(); records[k]+=1
   if k=='inductive':
    for tag in ['types','ctors','recs']:
     for u in d[tag]:register(tag,u)
   else:
    assert k in ['thm','def','opaque','axiom','quot']
    register(k,d)
axioms={names[n] for n in decl if kind[n]=='axiom'}
print('records',sum(records.values()),records,'all axiom records',sorted(axioms),'opaque',[names[n] for n in decl if kind[n]=='opaque'])
assert axioms=={'Classical.choice','propext','Quot.sound'}
assert not any(re.search(r'(^|\.)(sorryAx|ofReduceBool|ofReduceNat|trustCompiler|admit|sorry|nativeDecide)($|\.)',names[n]) for n in decl)
byname={names[n]:n for n in decl}
assert len(byname)==len(decl)
if extra[-1] in byname:roots+=extra
def deps(terms):
 seen=set();todo=list(terms);consts=set()
 while todo:
  i=todo.pop()
  if i<0:consts.add(-i);continue
  if i==0 or i in seen:continue
  seen.add(i)
  todo.append(left[i]);todo.append(right[i]);todo.append(third[i])
 return consts
# Conservative expansion includes expressions in types and inductive eliminator rules.
edges={n:deps(v) for n,v in decl.items()}
assert not set().union(*edges.values())-set(decl)
def closure(name):
 todo=[byname[name]];seen=set()
 while todo:
  v=todo.pop()
  if v in seen:continue
  seen.add(v)
  todo.extend(edges[v]-seen)
 return {names[v] for v in seen}
def numbered(s):
 a={k:set() for k in expect}
 for n in s:
  if m:=re.fullmatch(r'R42\.L\.([nlc])(\d+)',n):
   assert kind[byname[n]]=='thm'
   a[m[1]].add(int(m[2]))
 return a
assert numbered(byname)==expect
for root in roots:
 assert kind[byname[root]]=='thm'
 cl=closure(root)
 ns=numbered(cl)
 print(root,len(cl),sorted(cl&axioms),{k:len(v) for k,v in ns.items()})
 assert 'sorryAx' not in cl
 if root.rsplit('.',1)[-1] in ['digits','radicals','strictH']:
  assert all(not x for x in ns.values())
 else:
  assert ns==expect and base+'impossible' in cl
 if root==base+'result42':
  for s in 'simpleZ size_ok price_ok gen_ok line_ok hard_bad combine fromCert paid planeH boundH hops_ok flat_ok exact_plane exact_mixed digits'.split():assert base+s in cl,s
 if root==base+'unique_route':assert base+'forced' in cl
 if root=='Audit42.general':
  for s in ['simple','signs','lengths','billWalk','entail','special','shifted','larger']:assert 'Audit42.'+s in cl
print('PASS explicit reference graph')
