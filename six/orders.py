"""Finite order-type and angular implication verifier, standard library only.
All angles here are expressed in quarter turns, with exact integer bounds.
"""
from itertools import combinations,permutations
from functools import lru_cache
from pathlib import Path
import json
HERE=Path(__file__).resolve().parent
def need(ok,why='not certified'):
    if not ok:raise ValueError(why)
def sign(S,i,j,k):
    p=1
    if i>j:i,j=j,i;p=-p
    if j>k:j,k=k,j;p=-p
    if i>j:i,j=j,i;p=-p
    return p*S[i,j,k]
def orders(n):
    # With distinct increasing abscissae every four-subset has at most
    # one change of sign among its triples in lexicographic order.
    T=list(combinations(range(n),3))
    last={}
    for q in combinations(range(n),4):
        a,b,c,d=combinations(q,3);last.setdefault(d,[]).append((a,b,c))
    def grow(j,S):
        if j==len(T):yield S.copy();return
        p=T[j]
        for s in [-1,1]:
            if all((S[a]!=S[b])+(S[b]!=S[c])+(S[c]!=s)<=1 for a,b,c in last.get(p,[])):
                S[p]=s;yield from grow(j+1,S);del S[p]
    yield from grow(0,{})
def numberings(n,S):
    # The first vertex is a hull vertex, all remaining rays are in CCW
    # order inside one open half-plane. Reflection is also allowed.
    for x in range(n):
        I=[i for i in range(n)if i!=x]
        r=[sum(sign(S,x,i,j)<0 for j in I if j!=i)for i in I]
        if len(set(r))!=len(r):continue
        J=[i for _,i in sorted(zip(r,I))]
        for v,t in [([x]+J,1),([x]+J[::-1],-1)]:
            need(all(t*sign(S,v[0],v[i],v[j])==1 for i,j in combinations(range(1,n),2)))
            yield v,t
def encode(S,v,t):
    return ''.join('+'if t*sign(S,a,b,c)>0 else '-'for a,b,c in combinations(v[1:],3))
def gettypes(n):
    seen={};count=0
    for S in orders(n):
        count+=1
        key=max(encode(S,w,t)for w,t in numberings(n,S))
        seen[key]=seen.get(key,0)+1
    return count,sorted(seen)
def hull(n,key):
    R=list(combinations(range(1,n),3))
    need(len(R)==len(key))
    S={a:1 if s=='+'else -1 for a,s in zip(R,key)}
    S.update({(0,i,j):1 for i,j in combinations(range(1,n),2)})
    return S
def crosses(S,i,j,k,l):
    return (len({i,j,k,l})==4 and sign(S,i,j,k)!=sign(S,i,j,l) and sign(S,k,l,i)!=sign(S,k,l,j))

def maximal(n,S):
    E=set(combinations(range(n),2))
    conflict={e:{f for f in E if crosses(S,*e,*f)}for e in E}
    def rec(G,F):
        if not F:
            if all(conflict[e]&G for e in E-G):yield G
            return
        x=min(F);F=F-{x}
        yield from rec(G|{x},F-conflict[x])
        if F&conflict[x]:yield from rec(G,F)
    yield from rec(set(),E)
def induced(n,E,a,b):
    A=[set()for _ in range(n)]
    for x,y in E:A[x].add(y);A[y].add(x)
    def go(p):
        x=p[-1]
        if x==b:yield tuple(p);return
        for z in A[x]:
            if z not in p and all(z not in A[j] for j in p[:-1]):yield from go(p+[z])
    yield from go([a])
def subseq(p,q):
    if p[0]!=q[0] or p[-1]!=q[-1]:return False
    it=iter(q);return all(i in it for i in p)
def reduced(P):return [r for r in P if not any(len(q)<len(r)and subseq(q,r)for q in P)]
def relabel(P,v):
    for p in P:
        q=tuple(v[i] for i in p);yield min(q,q[::-1])
def tighten(M,i,j,x):
    # Matrices contain upper bounds on angle(j) - angle(i).
    if M[i][j]<=x:return M
    return tuple(tuple(min(u,v+row[i]+x)for u,v in zip(row,M[j]))for row in M)
class Angles:
    def __init__(self,n,key):
        S=self.S=hull(n,key);self.n=n
        self.E=E=list(combinations(range(n),2))
        self.ix=idx={(i,j):E.index(tuple(sorted((i,j))))for i,j in permutations(range(n),2)}
        self.m=m=len(E)
        M=[[None if i!=j else 0 for j in range(m)]for i in range(m)]
        def add(i,j,u):
            if M[i][j] is None or M[i][j]>u:M[i][j]=u
        self.extra={}
        for x,y,z in permutations(range(n),3):
            a,b=idx[y,x],idx[y,z]
            order=sign(S,y,x,z)
            left=x<y;right=z<y
            # All rays y -> points with a higher index precede all
            # rays y -> lower indices in the chosen lift at y.
            u=2*int(right)-2*int(left)
            if left and not right and order>0:u+=4
            if right and not left and order<0:u-=4
            if order>0:
                add(a,b,2-u);add(b,a,u)
            else:
                add(a,b,-u);add(b,a,2+u)
            self.extra[x,y,z]=u-2*order
        for k in range(m):
            for i in range(m):
                if M[i][k] is None:continue
                for j in range(m):
                    if M[k][j] is not None:add(i,j,M[i][k]+M[k][j])
        need(all(M[i][j]+M[j][i]>0 for i,j in combinations(range(m),2)))
        self.base=tuple(map(tuple,M))
    def bound(self,p):
        trip=list(zip(p,p[1:],p[2:]))
        dirs=[sign(self.S,*a)for a in trip]
        if len(set(dirs))>1:return None
        u=sum(self.extra[a]for a in trip)
        i,j=self.ix[p[:2]],self.ix[p[-2:]]
        return (j,i,u-1)if dirs[0]>0 else (i,j,-1-u)
    def strict(self,P):
        M=self.base
        for p in P:
            b=self.bound(p)
            if b is None:continue
            i,j,u=b
            if M[j][i]+u<=0:return None
            M=tighten(M,i,j,u)
        return M

def bits(w):
    while w:
        x=w&-w;yield x.bit_length()-1;w-=x
def cover(n,key,exclude):
    T=Angles(n,key)
    C=[]
    for G in maximal(n,T.S):
        A=[list(induced(n,G,*d))for d in T.E if d not in G]
        need(all(A))
        C.append(A)
    need(C)
    R=sorted(set(p for A in C for L in A for p in L))
    ext={p:sum(1<<k for k,q in enumerate(R)if subseq(p,q))for p in R}
    def union(seq):
        w=0
        for p in seq:w|=ext[p]
        return w
    goals=[[union(L)for L in A]for A in C]
    # Each excluded list has a separate proof or belongs to the single
    # remaining explicit family. Verify the renumberings preserve signs.
    done=set()
    for v,t in numberings(n,T.S):
        if encode(T.S,v,t)!=key:continue
        for P in exclude:
            done.add(sum(1<<R.index(p) for p in set(relabel(P,v))))
    bounds=[T.bound(p)for p in R]
    cache=set()
    def recurse(mask,M):
        if mask in cache:return
        cache.add(mask)
        if any(not (q&~mask)for q in done):return
        remaining=[G for G in goals if all(q&~mask for q in G)]
        need(remaining,('uncovered',key,[R[x]for x in bits(mask)]))
        G=min(remaining,key=lambda H:sum((q&~mask).bit_count()for q in H))
        for q in G:
            N=M
            for k in bits(q&~mask):
                if bounds[k] is None:continue
                a,b,w=bounds[k]
                if N[b][a]+w<=0:break
                N=tighten(N,a,b,w)
            else:recurse(mask|q,N)
    recurse(0,T.base)
    return len(C),len(cache)

def checkorders(patterns):
    for n in [4,5,6]:
        count,types=gettypes(n)
        print('sites',n,'sign assignments',count,'types',len(types),flush=True)
        for key in types:
            cases=patterns.get(key,[])
            print(key,cover(n,key,cases),'patterns',len(cases),flush=True)
if __name__=='__main__':
    patterns={k:[list(map(tuple,h))for h in groups]for k,groups in json.loads((HERE/'cases.json').read_text()).items()}
    checkorders(patterns)

