"""Adversarial finite checks for the chord replacement in Theory/37.
Sample generator uses floating rotations. All geometry after integer rounding
is checked by determinants, distances by integer enclosures. This is NOT a
proof of any continuum statement. Python stdlib only.
"""
import sys, math, random, itertools, hashlib, heapq
from math import isqrt
from collections import Counter
NORM=10**14

def pair(i,j):return (i,j) if i<j else (j,i)
def rootsq(a,b):
    x=a[0]-b[0];y=a[1]-b[1]
    return isqrt((x*x+y*y)<<144)
def turn(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def inc(a,b,c,d):
    def v(p):return (p[0]-d[0])**2+(p[1]-d[1])**2
    return (v(a)*turn(d,b,c)+v(b)*turn(d,c,a)+v(c)*turn(d,a,b))*turn(a,b,c)
def seg(a,b,c,d):
    return turn(a,b,c)*turn(a,b,d)<0 and turn(c,d,a)*turn(c,d,b)<0
def generator(rng,n,i):
    g=rng.uniform(.37,2.74)
    e=complex(math.cos(g),math.sin(g))
    A=e;B=e.conjugate();O=0j
    typs=[1]*n if i%5==0 else [rng.random()<(.22+(i%4)*.15) for _ in range(n)]
    vals=[rng.uniform(.45,1.6) for _ in range(n)]
    if sum(v for u,v in zip(typs,vals)if u)*2<sum(vals):typs=[not u for u in typs]
    width=rng.uniform(.025,.18)
    steps=[v*width/sum(vals)for v in vals]
    pts=[A,B];U=[0];L=[1]
    E=[(0,1)];F=[];cost=[0.]
    for j,(up,m)in enumerate(zip(typs,steps)):
        amt=rng.uniform(.00001,.018)*m
        if i%3==0 and j==n//2:amt*=130
        if j:O+=-.5j*(A-B)*amt
        z=complex(math.cos(2*m),math.sin(2*m))
        if up:
            A=O+(A-O)*z.conjugate()
            U.append(len(pts));pts.append(A)
            cost.append(cost[-1]+m)
        else:
            B=O+(B-O)*z
            L.append(len(pts));pts.append(B)
        F.append((E[-1][0],E[-1][1],len(pts)-1))
        E.append((U[-1],L[-1]))
    p=[(round(z.real*NORM),round(z.imag*NORM))for z in pts]
    return p,U,L,E,F,cost

def weights(P,G):
    return {(i,j):rootsq(P[i],P[j])for i,j in G}
def lengths(n,W,up):
    E=[[]for i in range(n)]
    for (i,j),d in W.items():E[i].append((j,d+up));E[j].append((i,d+up))
    A=[]
    for i in range(n):
        d=[10**100]*n
        d[i]=0;Q=[(0,i)]
        while Q:
            t,x=heapq.heappop(Q)
            if t>d[x]:continue
            for y,w in E[x]:
                if t+w<d[y]:
                    d[y]=t+w;heapq.heappush(Q,(t+w,y))
        A.append(d)
    return A
def possible(a,b,i,j,lo,hi,W):
    return a!=b and min(lo[a][i]+lo[j][b],lo[a][j]+lo[i][b])+W[pair(i,j)]<=hi[a][b]
def sample(rng,n,i,stats,digest):
    P,U,L,E,F,c=generator(rng,n,i)
    N=len(P)
    if len(U)<6:return False
    # Check strict empty circles of ALL original faces, positive orientation
    # up to a common sign, and no edge crossings.
    for a,b,q in F:
        assert turn(P[a],P[b],P[q])>0
        for j in range(N):
            if j not in (a,b,q):assert inc(P[a],P[b],P[q],P[j])<0
    T=U+L[::-1]
    if len(L)==1:stats['single-apex']+=1
    if any(turn(P[T[j-2]],P[T[j-1]],P[T[j]])>0 for j in range(N)):stats['reflex-boundary']+=1
    rim={pair(j,k)for j,k in zip(T,T[1:]+T[:1])}
    G=rim|{pair(a,b)for a,b in E}
    assert len(G)==2*N-3
    W=weights(P,G)
    lo,hi=[lengths(N,W,h)for h in [0,1]]
    pos={k:j for j,k in enumerate(U)}
    protected=set()
    for x,y in [(U[0],L[-1]),(L[0],U[-1])]:
        for a,b in E:
            if possible(x,y,a,b,lo,hi,W):protected.add(pos[a])
    # Pick a gap for the new chord from a sampled (larger) range.
    options=[(c[v]-c[u],u,v)for u in range(1,len(U))for v in range(u+2,len(U)-1)
        if c[u]>=c[-1]*.20 and c[v]<=c[-1]*.80 and not any(u<=r<=v for r in protected)]
    if not options:return False
    w,u,v=max(options)
    a,b=U[u],U[v]
    rm={pair(j,k)for j,k in E if u<pos[j]<v}
    assert rm and not rm.intersection(rim)
    crossing={e for e in G if seg(P[a],P[b],P[e[0]],P[e[1]])}
    assert crossing==rm
    assert all(turn(P[a],P[b],P[j])>0 for j in U[u+1:v])
    assert all(turn(P[a],P[b],P[j])<0 for j in L)
    assert all(turn(P[a],P[b],P[j])!=0 for j in range(N)if j not in (a,b))
    # AB cuts at least one face from first vertex to its immediate inside:
    # all other rim points strictly lie off the open chord. Test local polygon.
    first=max(j for j,m in enumerate(E)if m[0]==a)
    last=min(j for j,m in enumerate(E)if m[0]==b)
    assert first<last
    # Every triangle in the removed strip meets AB at an edge (or an endpoint).
    assert all(pair(*E[t])in rm for t in range(first+1,last))
    assert sum(W[pair(k,r)] for k,r in zip(U[u:v],U[u+1:v+1]))>rootsq(P[a],P[b])+1
    # Deletion is the more pessimistic graph. The inserted chord and remaining
    # triangulation can only shorten distances. Prove removed rungs unusable by
    # the old shortest routes needed for all regular classes.
    pairs=set(itertools.combinations(U,2))|set(itertools.combinations(L,2))
    P0={U[0],L[0],U[-1],L[-1]}
    pairs.update(itertools.combinations(P0,2))
    for I in (0,-1):
        for A,B in [(U,L),(L,U)]:
            for k in A:
                # A deliberately wider test than the theorem, but capped.
                if rootsq(P[A[I]],P[k])<NORM*(1<<72)//10**5:pairs.add((k,B[I]))
    for x,y in pairs:
        assert all(not possible(x,y,j,k,lo,hi,W)for j,k in rm)
    # Global edge distortion for this stress test, lo computed after rounding.
    Tnew={k:w for k,w in W.items()if k not in rm}
    Tnew[(a,b)]=rootsq(P[a],P[b])
    h=lengths(N,Tnew,1)
    for r,s in rm:
        assert h[r][s]<2*W[(r,s)]
    digest.update(repr((P,E,a,b,sorted(rm))).encode('ascii'))
    stats['accepted']+=1
    stats['deleted-rungs']+=len(rm)
    stats['endpoint-pairs']+=len(pairs)
    stats['faces-checked']+=len(F)
    return True
if __name__=='__main__':
    seed=728462
    rng=random.Random(seed)
    amount=int(sys.argv[1])if len(sys.argv)>1 else 128
    stats=Counter()
    digest=hashlib.sha256()
    for i in range(amount):
        n=rng.randrange(26,65)
        try:
            if not sample(rng,n,i,stats,digest):stats['no-slot']+=1
        except Exception:
            print('error',i,n,seed)
            raise
    print('seed',seed,'cases',amount,dict(stats))
    print('replay digest',digest.hexdigest())
    print('finite witness tests passed; no continuum certification')
