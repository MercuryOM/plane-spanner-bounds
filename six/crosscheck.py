"""Independent numerical diagnostic and exact order-type cross-check.
No imports from the proof checker. The official certificates remain necessary.
"""
from decimal import Decimal as D, getcontext
from itertools import combinations, permutations
from pathlib import Path
import json
if not __debug__: raise RuntimeError("enable assertions")
getcontext().prec=68
def poly(t,b):
    s=t*t-1
    h=(2*t+(t-1)*b)**2-t*t*(2*s+(t*t+2*t**3+1)*b*b)
    return h*h-4*t**4*s*s*(1-b*b)*(1-t*t*b*b)
def peak(t):
    l,h=D('0.08'),D('0.13')
    for _ in range(154):
        x,y=(2*l+h)/3,(l+2*h)/3
        if poly(t,x)<poly(t,y):l=x
        else:h=y
    return (l+h)/2
lo,hi=D('1.4197'),D('1.4198')
for _ in range(124):
    t=(lo+hi)/2
    if poly(t,peak(t))>0:lo=t
    else:hi=t
t=(lo+hi)/2;b=peak(t)
assert D('1.41973508956576357449')<t<D('1.41973508956576357450')
def p(u):return t*u,((t*t-1)*(1-u*u)).sqrt()
A=(D(1),D(0));B=p(b);C=p(-b)
points=[A,B,C,tuple(-x for x in A),tuple(-x for x in p(t*b)),tuple(-x for x in p(-t*b))]
def dist(i,j):return sum((x-y)**2 for x,y in zip(points[i],points[j])).sqrt()
E=list(combinations(range(6),2))
cross=lambda e,f:e[0]<f[0]<e[1]<f[1] or f[0]<e[0]<f[1]<e[1]
scores=[]
for edges in combinations(E,9):
    if any(cross(e,f) for e,f in combinations(edges,2)): continue
    d=[[D(0) if i==j else D(100) for j in range(6)] for i in range(6)]
    for i,j in edges:d[i][j]=d[j][i]=dist(i,j)
    for k in range(6):
        for i in range(6):
            for j in range(6):d[i][j]=min(d[i][j],d[i][k]+d[k][j])
    scores.append(max(d[i][j]/dist(i,j) for i,j in E))
assert len(scores)==14 and abs(min(scores)-t)<D('1e-34')
print('reference hexagon, 14 triangulations, min',min(scores))
# Independent enumeration of labelings for sampled integer point sets.
import random
rng=random.Random(617)
def det(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def canon(P):
    triples=list(combinations(range(1,6),3))
    return max(''.join('+' if det(v[i],v[j],v[k])*sgn>0 else '-' for i,j,k in triples)
      for v in permutations(P) for sgn in (1,-1) if all(det(v[0],v[i],v[j])*sgn>0 for i,j in combinations(range(1,6),2)))
cases=json.loads(Path(__file__).with_name('cases.json').read_text())
seen=set()
for _ in range(5000):
    P=[(rng.randrange(1000),rng.randrange(1000)) for i in range(6)]
    if any(det(*q)==0 for q in combinations(P,3)):continue
    seen.add(canon(P))
    if len(seen)==16:break
assert len(seen)==16 and set(cases)<=seen
print('all 16 six-site types realized by exact integer samples')


