"""Finite audit of the forest step. Rational geometry and upper-rounded distances.
No files modified. Does not execute the final topological straightening."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from heapq import heappop,heappush
from collections import defaultdict,Counter

assert __debug__
K=10**32
m=5
q=F(1,2**m)
def pt(x,y):return F(x),F(y)
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def add(a,u,t):return a[0]+t*u[0],a[1]+t*u[1]
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def vec(e):return sub(e[1],e[0])
def d2(a,b):return dot(sub(a,b),sub(a,b))
def low(a,b):
    d=d2(a,b)*K*K
    return isqrt(d.numerator//d.denominator)
def turn(a,b,c):return det(sub(b,a),sub(c,a))
def on(x,e):return turn(*e,x)==0 and dot(sub(x,e[0]),sub(x,e[1]))<=0
def meet(e,f):
    u,v=vec(e),vec(f)
    if det(u,v)==0:return None
    z=sub(f[0],e[0]);s=det(z,v)/det(u,v);t=det(z,u)/det(u,v)
    if 0<=s<=1 and 0<=t<=1:return add(e[0],u,s)
def cross(e,f):
    x=meet(e,f)
    return x if x and x not in e and x not in f else None
def size(e):
    R=F(1)
    while R*R>d2(*e):R/=2
    while 4*R*R<=d2(*e):R*=2
    return R
def via(a,b,u):
    A=d2(a,u);B=d2(b,u);C=4*d2(a,b)-A-B
    return C>=0 and C*C>=4*A*B
def check(P,E,A,label):
    R=list(map(size,E));N=len(E)
    assert len(set(P))==len(P) and all(turn(*t) for t in combinations(P,3))
    for e in E:
        for a,b in combinations(P,2):
            if cross(e,(a,b)):assert any(via(a,b,u) for u in e),(label,'B',E.index(e),P.index(a),P.index(b))
    events=Counter()
    X={}
    for i,j in combinations(range(N),2):
        x=cross(E[i],E[j])
        if not x:continue
        assert x not in X
        X[x]=(i,j)
        assert min(d2(p,x) for p in P)<=q**4*max(d2(*E[i]),d2(*E[j])),(label,'N',i,j)
        for h,l in [(i,j),(j,i)]:
            if R[h]<=R[l]<=R[h]/q and min(d2(x,p) for p in E[h])>(5*q*R[l])**2:
                assert any(k==q*R[l] and on(f[1],E[h]) and d2(f[1],x)<=(5*k)**2 for k,f in A),(label,'knot',h,l)
    for k,a in A:
        assert d2(*a)<=(2*q*k)**2
        if a[0] not in P:
            assert a[0] in X and all(R[i]<k for i in X[a[0]])
            events['short-source']+=1
        for i,e in enumerate(E):
            if R[i]<k:assert meet(a,e) in [None,a[0]]
    lines=E+[a for k,a in A]
    pts=set(P)|{x for a in lines for x in a}
    for e,f in combinations(lines,2):
        x=meet(e,f)
        if x:pts.add(x)
    def parts(e):return sorted([x for x in pts if on(x,e)],key=lambda x:d2(e[0],x))
    parent={p:None for p in P}
    D={p:0 for p in P}
    def grow(segments):
        adj=defaultdict(set)
        for e in segments:
            a=parts(e)
            for x,y in zip(a,a[1:]):adj[x].add(y);adj[y].add(x)
        dist={x:0 for x in adj if x in parent}
        queue=[]
        for x in dist:heappush(queue,(0,x))
        while queue:
            dx,x=heappop(queue)
            if dx!=dist[x]:continue
            if dx:
                y=pred[x];parent[x]=y;D[x]=D[y]+low(x,y)+1
            for y in adj[x]:
                r=dx+low(x,y)+1
                if y not in dist or r<dist[y]:
                    dist[y]=r;pred[y]=x;heappush(queue,(r,y))
        assert set(adj)<=parent.keys()
        return adj
    pred={};peak=F(0)
    for r in sorted(set(R)|{k for k,a in A}):
        adj=grow([a for k,a in A if k==r])
        assert all(D[x]<=K*14*q*r for x in adj)
        batch=[i for i in range(N) if R[i]==r]
        stop={i:{x for x in parts(E[i]) if x in parent or (x in X and max(R[l] for l in X[x])==r)} for i in batch}
        grow([E[i] for i in batch])
        for i in batch:
            v=parts(E[i]);charge=0;gap=0
            for x in v:
                if x in stop[i]:assert D[x]<=K*24*q*r
                else:
                    assert x in X and max(R[l] for l in X[x])>r
                    events['passenger']+=1
                    assert D[x]<=K*(24*q*r+min(2*r,5*q*max(R[l] for l in X[x])))
            for x,y in zip(v,v[1:]):
                if parent[x]!=y and parent[y]!=x:
                    gap+=1;charge+=D[x]+D[y]+low(x,y)+1
                if y in stop[i]:
                    assert gap<=1
                    gap=0
            assert charge<=low(*E[i])+2*sum(D[x] for x in stop[i])+2*len(v)
            peak=max(peak,F(charge,low(*E[i])))
    assert set(parent)==pts
    for x in pts:
        while parent[x] is not None:
            assert D[x]>D[parent[x]]
            x=parent[x]
        assert x in P
    print(label,'stations',len(P),'edges',N,'cross',len(X),'aux',len(A),'vertices',len(pts),'counts',dict(events),'max charged ratio (display)',float(peak))

def blocked():
    # The first auxiliary reaches a short-short crossing before the short edge's tip.
    x=F(11,100000);y=F(4,100000)
    p=pt(F(9,100000),F(12,100000));r=pt(x,y)
    def h(dx,t):return pt(x+dx,y-t*dx)
    E=[(pt(-14,0),pt(F(3,2),0)),(pt(-1,-12),pt(F(7,50),F(42,25))),
       (h(-F(7,100000),F(1,1000)),h(F(1,100),F(1,1000))),
       (h(-F(6,100000),F(2,1000)),h(F(9,1000),F(2,1000)))]
    z=pt(x+F(1,10**8),y+F(1,10**7))
    P=[u for e in E for u in e]+[p,z]
    def foot(u,e):return add(e[0],vec(e),dot(sub(u,e[0]),vec(e))/d2(*e))
    A=[(q*size(E[0]),(r,foot(r,E[0]))),(q*size(E[1]),(p,foot(p,E[1])))]
    check(P,E,A,'obstructed')
def ladder(n):
    E=[(pt(0,0),pt(97,0))]
    P=list(E[0]);A=[]
    for j in range(n):
        x=F(1,4**j);u=pt(F(1,j+41),1)
        g=(add(pt(x,0),u,-x/13),add(pt(x,0),u,6*x))
        E.append(g);P.extend(g)
        P.append(pt(x-x/10**5,-x/(10**5+j+1)))
    check(P,E,A,'ladder')
def fan():
    E=[];A=[];t=F(1,10**9)
    p=pt(-F(1,10**5),-F(1,10**5))
    for i in range(8):
        v=pt(1,F(i+3,25));b=pt(0,t*(i+1)**2)
        e=(add(b,v,-F(161+i*i,100)),add(b,v,F(1101+i**3//3,100)))
        E.append(e)
        foot=add(b,v,dot(sub(p,b),v)/dot(v,v))
        A.append((q*size(e),(p,foot)))
    check([p]+[u for e in E for u in e],E,A,'fan')
def unequal():
    p=pt(F(1,200),F(1,300))
    E=[(pt(-6,0),pt(2,0)), (pt(-3,-29),pt(F(3,10),F(29,10)))]
    check([p]+[v for e in E for v in e],E,[(q*size(E[1]),(p,pt(p[0],0)))],'unequal')
if __name__=="__main__":
    blocked()
    ladder(18)
    fan()
    unequal()
