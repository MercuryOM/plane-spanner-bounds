"""Standalone integer proof checker. No Lean installation, generator or optimizer required."""
from pathlib import Path
from itertools import combinations
from collections import defaultdict
from math import isqrt
import re,json,gzip
if not __debug__:raise RuntimeError("Do not use -O")
wd=Path(__file__).resolve().parent
N=42
V=range(N)
E=list(combinations(V,2))
S=(2,21)
chain=(2,0,19,9,21)
legs=[tuple(sorted(e)) for e in zip(chain,chain[1:])]
def read(f):return (wd/f).read_text('utf8')
def decode(n):
 assert n>=0 and n<1<<(58*N)
 return [(n>>(58*i))%2**58 for i in V]
def matrix(txt,key):
 s=re.search(r'^def '+key+r' \(i j : Nat\) := dig (.*) j$',txt,re.M)[1]
 words=iter(re.findall(r'if|\d+',s))
 def tree(i,j):
  v=next(words)
  if v.isdigit():
   assert j==i+1
   return [decode(int(v))]
  k=int(next(words))
  assert i<k<j
  return tree(i,k)+tree(k,j)
 r=tree(0,42)
 assert next(words,None)==None
 return {(i,j):r[i][j] for i in V for j in V}
def cross(p,q):
 x,y,z=p; a,b,c=q
 return y*c-z*b,z*a-x*c,x*b-y*a
def dot(p,q):return sum(x*y for x,y in zip(p,q))
def squared(p,q):return (p[0]-q[0])**2+(p[1]-q[1])**2
def area(T,i,j,k):return dot(cross(T[i],T[j]),T[k])
def lengths(T):return {e:squared(T[e[0]],T[e[1]]) for e in E}
def bit(e):return 1<<(42*e[0]+e[1])
def dec(s):return tuple(map(int,s.split(',')))+(1,)
P=list(map(dec,read('points.csv').splitlines()))
assert len(P)==len(set(P))==42 and all(len(p)==3 for p in P)
Q=[(10**8*(x+15*10**9),10**8*(y+15*10**9)-(i==19),1) for i,(x,y,_) in enumerate(P)]
assert json.loads(read('exact.json'))=={'num':0,'den':0,'near':50,'angle':18,'band':0}
data=read('RData.lean')
xy=[decode(int(re.search(r'def '+k+r' : Nat := (\d+)',data)[1])) for k in 'XY']
assert P==[(x-15*10**9,y-15*10**9,1) for x,y in zip(*xy)]
areas=[(area(P,*t),area(Q,*t)) for t in combinations(V,3)]
assert len(areas)==11480 and all(x*y>0 for x,y in areas)
# Count hull edges by supporting-line test.
hull=[(i,j) for i,j in E if len({area(P,i,j,k)>0 for k in V if k!=i and k!=j})==1]
assert len(hull)==23
L=lengths(P); M=lengths(Q)
W={e:isqrt(x*10**12) for e,x in L.items()}
assert W=={e:isqrt(x)//100 for e,x in M.items()} and min(W.values())>4
price={e:x-4*(e not in legs) for e,x in W.items()}
C=sum(W[e] for e in legs);D=W[S]
assert (C,D)==(40279648592087222,27867991949512838)
for key,values in [('W',W),('price',price)]:
 t=matrix(data,key)
 assert all(t[e]==values.get(e,0) for e in t)
assert [int(re.search(r'def '+k+r' : Nat := (\d+)',data)[1]) for k in 'CD']==[C,D]
print('sites',N,'hull',len(hull),'min abs determinant',min(abs(x) for x,y in areas),'C D',C,D)
print('squares',[L[e] for e in legs+[S]])
assert [L[e] for e in legs+[S]]==[79395033224216442065,435143519199356616980,6613544923730995442,63003656197362473073,776624975298112388552]
def interval(d):
 b=[isqrt(d[e]*10**120) for e in legs+[S]]
 return sum(b[:4])*10**40//(b[4]+1), (sum(b[:4])+4)*10**40//b[4]+1
low,high=interval(L)
lm,hm=interval(M)
r0=144537319606880949147073482061546068
s=14453731960688094917
assert r0*10**5<low<high<(r0+1)*10**5<s*10**21<lm<hm
assert s*D<(C+4)*10**19
z=[isqrt(M[e]*10**40) for e in legs+[S]]
assert (z[-1]+1)*s < min(sum(z[:-1])*10**19,(C+4)*10**41)
shift=read('Shift.lean')
assert [int(x) for x in re.findall(r'if i = (?:0|19|9|21) then (\d{20,})',shift)]==[sum(z[:i]) for i in range(1,5)]
assert 'def upper : Nat := '+str(z[-1]+1) in shift and 'def r : ℝ := '+str(s)+' / 10^19' in shift
print('open bounds x10^40',low,high,'shifted chain',lm,hm)
# Test all unordered edge pairs using projective lines. Do not use the Lean near masks.
lines={e:cross(P[e[0]],P[e[1]]) for e in E}
sides={e:[dot(t,p) for p in P] for e,t in lines.items()}
clashes=set()
ban={e:0 for e in E}
angle=near=0
for e,f in combinations(E,2):
 a,b=e;i,j=f
 if sides[e][i]*sides[e][j]>=0 or sides[f][a]*sides[f][b]>=0:continue
 clashes.add((e,f))
 x,y,w=cross(lines[e],lines[f])
 assert w
 if 2500*w*w<=81*L[e]*L[f]:
  angle+=1;continue
 limit=w*w*max(L[e],L[f])
 if any(400000000*((x-w*u)**2+(y-w*v)**2)<=limit for u,v,_ in P):
  near+=1;continue
 ban[e]|=bit(f);ban[f]|=bit(e)
assert (len(clashes),angle,near)==(108241,3105,214)
print('proper crossings',len(clashes),'angle exemptions',angle,'additional near exemptions',near)
guide=json.loads(read('upper.json'))
H=set(map(tuple,guide['edges']))
assert tuple(guide['path'])==chain and len(guide['edges'])==len(H)==100 and H<=set(E)
def plane(h):
 assert not any(e in h and f in h for e,f in clashes),'crossing'
 assert set(legs)<=h,'chain'
plane(H)
wit=read('RWitness.lean')
assert int(re.search(r'Nat.testBit (\d+)',wit)[1])==sum(bit(e)+bit(e[::-1]) for e in H)
# Floyd-Warshall on exact upper edge prices, separate from generated next hops.
U=matrix(wit,'U')
K=matrix(wit,'K')
ds=[[0 if i==j else 10**50 for j in V] for i in V]
for i,j in H:ds[i][j]=ds[j][i]=W[i,j]+1
for k in V:
 for i in V:
  for j in V:ds[i][j]=min(ds[i][j],ds[i][k]+ds[k][j])
for i,j in U:
 assert U[i,j]==ds[i][j]
 if i!=j:
  k=K[i,j]; e=tuple(sorted((i,k)))
  assert e in H and U[i,j]==U[k,j]+W[e]+1
margin=min((W[e]*C-U[e]*(D+1),e) for e in E if e!=S)
assert margin[0]>0
print('100 edges, 860 strict upper bounds, min product slack and pair',margin)
# Reconstruct the clauses from the independent ban table. Match the literal masks and pointers.
leaf={};nodes=[];cuts={}
def content(pattern):
 for f in sorted(wd.glob(pattern)):yield from f.read_text('utf8').splitlines()
for line in content('RLeaf*.lean'):
 if not line.startswith('theorem '):continue
 n,i,j,p,p2,q=map(int,re.fullmatch(r'theorem l(\d+) : \(enough (\d+) (\d+) (\d+) && cert price (\d+) (\d+)\) = true := by decide \+kernel',line).groups())
 assert n not in leaf and p==p2
 leaf[n]=((i,j),p,q)
for line in content('RCut*.lean'):
 if not line.startswith('theorem '):continue
 n,i,j,q=map(int,re.fullmatch(r'theorem c(\d+) : bans near (\d+) (\d+) (\d+) = true := by decide \+kernel',line).groups())
 assert E[n]==(i,j) and (i,j) not in cuts and not q&~ban[i,j]
 cuts[i,j]=q
for line in content('RDag*.lean'):
 if not line.startswith('theorem n'):continue
 n,q,term=re.fullmatch(r'theorem n(\d+) : Need (\d+) := (.+)',line).groups()
 assert int(n)==len(nodes)
 nodes.append((int(q),term))
def potential(e,v):
 i,j=e
 assert len(v)==42 and all(0<=x<2**58 for x in v)
 assert v[j]-v[i]>(C-1 if e==S else (W[e]+1)*(C+4)//D),'insufficient potential'
 return sum(bit((a,b)) for a,b in E if abs(v[a]-v[b])>price[a,b])
def merge(e,left,right):
 assert left&ban[e] and right&bit(e),'pivot'
 return (left&~ban[e]) | (right&~bit(e))
qs=[];parents=[];used=defaultdict(int);demands=set();leaf_ids=set()
with gzip.open(wd/'exact.gz','rt',encoding='ascii') as f:
 for n,row in enumerate(f):
  op,edge,*args=row.split();id_e=int(edge)
  assert 0<=id_e<len(E)
  e=E[id_e];a,b=e
  v=list(map(int,args))
  if op=='L':
   q=potential(e,v);demands.add(e);leaf_ids.add(n)
   h,p,w=leaf[n]
   assert decode(p)==v and h==e and w==q
   term=f'fromCert {a} {b} (by decide) {p} l{n}'
   parents.append([])
  else:
   assert op=='R'
   i,j=v
   assert 0<=i<n and 0<=j<n
   q=merge(e,qs[i],qs[j])
   used[e]|=qs[i]&~q
   term=f'combine {a} {b} (by decide) c{id_e} n{i} n{j} rfl rfl'
   parents.append(v)
  assert nodes[n]==(q,term)
  qs.append(q)
assert qs[-1]==0 and 0 not in qs[:-1] and len(nodes)==len(qs)==23690
assert used==cuts and leaf_ids==set(leaf)
reach={len(qs)-1}
for n in reversed(range(len(qs))):
 if n in reach:reach.update(parents[n])
assert len(reach)==len(qs) and S in demands and len(demands)==96 and len(leaf)==3667 and len(cuts)==691
print('DAG all reachable',len(reach),'leaves',len(leaf),'merges',len(qs)-len(leaf),'demands',len(demands),'pivots',len(cuts),'directed bans used',sum(m.bit_count() for m in used.values()))
def invalid(fn,reason):
 try:fn()
 except AssertionError as e:
  if str(e)==reason:print('negative rejected',reason);return
  raise
 raise ValueError('accepted bad input')
invalid(lambda:plane(H-{legs[0]}),'chain')
invalid(lambda:plane(H|{S}),'crossing')
invalid(lambda:potential(S,[0]*42),'insufficient potential')
invalid(lambda:merge(e,qs[i],qs[j]&~bit(e)),'pivot')
print('PASS original and supplementary integer checks')
