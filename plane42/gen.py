from pathlib import Path
from itertools import combinations
from math import isqrt
from hashlib import sha256
import gzip,json
assert __debug__
for n,h in zip(('exact.gz','exact.json','points.csv','upper.json'),('6717cf699a5e3388494448e4be2de641d8d07956bf8a589ef193c4ff8ba7c75b','6597e330758cb7c5c93575ea7a647b23caa60719a1032f49c0290ebac1927c35','ecb9ab15f352935564ebcfb466535d37ca616e815d931c7a8ffafe708545e419','64a2fe26b775d7029a5b0888a12e09d6d8d4d2e91d3630b2e061278c22b9011e')):
 assert sha256(Path(n).read_bytes()).hexdigest()==h
P=[tuple(map(int,l.split(','))) for l in open('points.csv')]
E=list(combinations(range(42),2))
def sub(p,q):return p[0]-q[0],p[1]-q[1]
def det(p,q):return p[0]*q[1]-p[1]*q[0]
def sq(p):return p[0]**2+p[1]**2
V=[sub(P[j],P[i]) for i,j in E]
L=list(map(sq,V))
W=[isqrt(x*10**12) for x in L]
guide=json.load(open('upper.json'))
assert guide['path']==[2,0,19,9,21]
legs=[E.index(tuple(sorted(e))) for e in zip(guide['path'],guide['path'][1:])]
star=E.index((2,21))
C=sum(W[e] for e in legs)
price=[w if e in legs else w-4 for e,w in enumerate(W)]
print('C',C,'D',W[star], 'legs',legs,[W[e] for e in legs])
def pack(v):
 assert all(0<=x<2**58 for x in v)
 return sum(x<<(58*i) for i,x in enumerate(v))
def matrix(x):
 rows=[pack([x[E.index((i,j))] if j>i else 0 for j in range(42)]) for i in range(42)]
 def fn(i,j):
  if j==i+1:return str(rows[i])
  k=(i+j)//2
  return f'(if i < {k} then {fn(i,k)} else {fn(k,j)})'
 return fn(0,42)
def save(name,s,imports='RData'):
 Path(name+'.lean').write_text(''.join('import '+m+'\n' for m in imports.split())+'namespace R42.L\nset_option maxHeartbeats 80000000\n'+s+'end R42.L\n','utf8')
X,Y=[pack([p[k]+15000000000 for p in P]) for k in (0,1)]
save('RData',f"""def X : Nat := {X}
def Y : Nat := {Y}
def W (i j : Nat) := dig {matrix(W)} j
def price (i j : Nat) := dig {matrix(price)} j
def C : Nat := {C}
def D : Nat := {W[star]}
def leg (i j : Nat) := (i = 0 ∧ (j = 2 ∨ j = 19)) ∨ (i = 9 ∧ (j = 19 ∨ j = 21))
instance (i j : Nat) : Decidable (leg i j) := by unfold leg; infer_instance
def prices := pairs fun i j => decide (price i j + (if leg i j then 0 else 4) = W i j)
def enough (a b p : Nat) :=
  if a = 2 ∧ b = 21 then decide (C + dig p a ≤ dig p b)
  else decide ((W a b+1)*(C+4) + dig p a * D < dig p b * D)
""",'RCheck')
save('RGeneric',''.join('theorem '+k+' : '+v+' = true := by decide +kernel\n' for k,v in [('size_ok','sizes X Y W'),('gen_ok','generic X Y'),('price_ok','prices')]))
blocked={}
def conflict(e,f):
 a,b=E[e]; i,j=E[f]
 d=det(V[e],V[f]);u=sub(P[i],P[a]);s,t=det(u,V[f]),det(u,V[e])
 if d<0:d,s,t=-d,-s,-t
 if not(0<s<d and 0<t<d and d*d*2500>81*L[e]*L[f]):return False
 for p in P:
  x,y=sub(p,P[a])
  if 20000**2*sq((d*x-s*V[e][0],d*y-s*V[e][1]))<=d*d*max(L[e],L[f]):return False
 return True
ms=[1<<(42*i+j) for i,j in E]
def members(b):
 while b:
  yield (b&-b).bit_length()-1
  b&=b-1
def mask(q):return sum(ms[j] for j in members(q))
qs=[];ls={};rs={};cuts={}
for row in gzip.open('exact.gz','rt'):
 op,*args=row.split();e,*v=map(int,args);n=len(qs);a,b=E[e]
 if op=='L':
  assert len(v)==42 and v[b]-v[a]>(C-1 if e==star else (W[e]+1)*(C+4)//W[star])
  q=sum(1<<k for k,(i,j) in enumerate(E) if abs(v[i]-v[j])>price[k])
  ls[n]=(e,pack(v))
 else:
  assert op=='R'
  l,r=v
  assert min(l,r)>=0 and max(l,r)<n
  if e not in blocked:blocked[e]=sum(1<<k for k in range(len(E)) if conflict(e,k))
  assert qs[l]&blocked[e] and qs[r]>>e&1
  q=(qs[l]&~blocked[e])|(qs[r]^(1<<e))
  cuts[e]=cuts.get(e,0)|(qs[l]&~q)
  rs[n]=(e,l,r)
 qs.append(q)
assert q==0
print(len(qs),len(ls),len(rs),len(cuts),sum(q.bit_count() for q in cuts.values()),'distinct directed conflicts')
m=list(map(mask,qs))
bits=[]
for n,(e,p) in ls.items():
 a,b=E[e]
 bits.append(f'theorem l{n} : (enough {a} {b} {p} && cert price {p} {m[n]}) = true := by decide +kernel\n')
for i in range(12):save(f'RLeaf{i:02}',''.join(bits[i::12]))
near=[sum(1<<k for k,p in enumerate(P) if 400000000*det(V[e],sub(p,P[a]))**2<=10**21*L[e]) for e,(a,b) in enumerate(E)]
print('near overlaps',sum(1 for e,q in cuts.items() for f in members(q) if near[e]&near[f]))
save('RNear',f'def near (i j : Nat) := dig {matrix(near)} j\ntheorem line_ok : lineTest near = true := by decide +kernel\n','RTest')
bs=[]
for e,q in cuts.items():
 a,b=E[e]
 bs.append(f'theorem c{e} : bans near {a} {b} {mask(q)} = true := by decide +kernel\n')
for j in range(6):save(f'RCut{j}',''.join(bs[j::6]),'RNear')
imports='RLogic '+' '.join(f'RLeaf{i:02}' for i in range(12))+' '+' '.join(f'RCut{i}' for i in range(6))
for k in range(6):
 body=['set_option exponentiation.threshold 2000\n']
 for n in range(k*4000,min((k+1)*4000,len(qs))):
  if n in ls:
   e,p=ls[n];a,b=E[e];t=f'fromCert {a} {b} (by decide) {p} l{n}'
  else:
   e,l,r=rs[n];a,b=E[e];t=f'combine {a} {b} (by decide) c{e} n{l} n{r} rfl rfl'
  body.append(f'theorem n{n} : Need {m[n]} := {t}\n')
 if k==5:body.append(f'theorem impossible : ∀ G, ¬Consistent G := exclude n{n}\n#print axioms impossible\n')
 save(f'RDag{k}',''.join(body),imports)
 imports=f'RDag{k}'
