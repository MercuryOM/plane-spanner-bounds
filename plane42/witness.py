from pathlib import Path
import json,heapq,math
P=[tuple(map(int,l.split(','))) for l in open('points.csv')]
g=json.load(open('upper.json'))
adj=[{} for _ in P]
bits=0
for i,j in g['edges']:
 x,y=P[i];u,v=P[j]
 adj[i][j]=adj[j][i]=1+math.isqrt(((x-u)**2+(y-v)**2)*10**12)
 bits|=1<<(42*i+j)|1<<(42*j+i)
assert bits.bit_count()==200
U=[];K=[]
for a in range(42):
 u=[10**30]*42;u[a]=0;k=[0]*42;q=[(0,a)]
 while q:
  cost,i=heapq.heappop(q)
  if cost>u[i]:continue
  for j,w in adj[i].items():
   if cost+w<u[j]:
    k[j]=j if i==a else k[i];u[j]=cost+w
    heapq.heappush(q,(cost+w,j))
 U.append(u);K.append(k)
def matrix(x):
 def fn(i,j):
  if j==i+1:
   assert all(0<=t<2**58 for t in x[i])
   return str(sum(t<<(58*n) for n,t in enumerate(x[i])))
  k=(i+j)//2
  return f'(if i < {k} then {fn(i,k)} else {fn(k,j)})'
 return fn(0,42)
Path('RWitness.lean').write_text(f"""import RData
namespace R42.L
set_option maxHeartbeats 80000000
def edge (i j : Nat) := Nat.testBit {bits} (idx i j)
def U (i j : Nat) := dig {matrix(U)} j
def K (i j : Nat) := dig {matrix(K)} j
def all2 (f : Nat → Nat → Bool) := every (fun i => every (f i) 42) 42
def link (i j : Nat) := W (min i j) (max i j) + 1
def hops := all2 fun i j => if i = j then decide (U i j = 0 ∧ edge i i = false)
  else decide (K i j < 42 ∧ edge i (K i j) = true ∧
    link i (K i j) + U (K i j) j ≤ U i j)
def flat := all2 fun i j => !edge i j || (edge j i &&
  all2 fun a b => !edge a b || !clash X Y i j a b)
def limits := pairs fun i j => decide ((i = 2 ∧ j = 21) ∨ U i j * (D+1) < W i j * C)
theorem limits_ok : limits = true := by decide +kernel
theorem hops_ok : hops = true := by decide +kernel
theorem flat_ok : flat = true := by decide +kernel
theorem chain_ok : (edge 2 0 && edge 0 19 && edge 19 9 && edge 9 21) = true := by decide +kernel
end R42.L
""",'utf8')
