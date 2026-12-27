"""Independent integer replay. No external modules. Read-only."""
from itertools import combinations
from math import isqrt
from pathlib import Path
import gzip, json
from collections import Counter

def check(cond,label):
    if not cond:raise ValueError(label)

root=Path(__file__).parent/'proof42'
P=[tuple(map(int,line.split(','))) for line in (root/'points.csv').read_text('ascii').splitlines()]
n=len(P)
check(n==42 and len(set(P))==42 and all(len(p)==2 for p in P),'instance')
E=list(combinations(range(n),2))
lookup={t:k for k,t in enumerate(E)}
def edge(i,j):return lookup[tuple(sorted([i,j]))]
m=len(E)
def sub(p,q):return (p[0]-q[0],p[1]-q[1])
def det(p,q):return p[0]*q[1]-p[1]*q[0]
def sq(p):return p[0]**2+p[1]**2
V=[sub(P[j],P[i]) for i,j in E]
L=list(map(sq,V))
origin=[P[i] for i,j in E]
hull=set()
for a,(i,j) in enumerate(E):
    t=[det(sub(p,P[i]),V[a]) for p in P]
    check(t.count(0)==2,'non-generic')
    if max(t)==0 or min(t)==0:hull.update((i,j))
g=json.loads((root/'upper.json').read_text('ascii'))
path=g['path']
check(path==[2,0,19,9,21],'wrong path')
special=edge(path[0],path[-1])
legs=[edge(i,j) for i,j in zip(path,path[1:])]
chosen={lookup[tuple(e)] for e in g['edges']}
check(set(legs)<=chosen and len(chosen)==len(g['edges']),'leg or duplicate')
check(json.loads((root/'exact.json').read_text('ascii'))==dict(num=0,den=0,near=50,angle=18,band=0),'threshold')
allcross=[0]*m; conflict=[0]*m
stats=Counter()
for a,b in combinations(range(m),2):
    d=det(V[a],V[b])
    if d==0:continue
    u=sub(origin[b],origin[a])
    s,t=det(u,V[b]),det(u,V[a])
    if d<0:d,s,t=-d,-s,-t
    if not (0<s<d and 0<t<d):continue
    allcross[a]|=1<<b; allcross[b]|=1<<a
    stats['proper']+=1
    if d*d*2500<=81*L[a]*L[b]:
        stats['angle']+=1;continue
    # Evaluate the squared distance from every site using homogeneous coordinates.
    hits=[]
    for i,p in enumerate(P):
        x,y=sub(p,origin[a])
        if 20000**2*((d*x-s*V[a][0])**2+(d*y-s*V[a][1])**2)<=d*d*max(L[a],L[b]):
            hits.append(i)
    if hits:
        stats['near_only']+=1
        if set(hits).isdisjoint(E[a]+E[b]):stats['third_only']+=1
        continue
    conflict[a]|=1<<b;conflict[b]|=1<<a
check(stats['proper']==108241 and stats['angle']==3105 and stats['near_only']==214,'crossing counts')
print('n, hull, interior, pairs',n,len(hull),n-len(hull),m)
print('crossing counts',dict(stats))
def planar(G):
    mask=sum(1<<a for a in G)
    check(not any(allcross[e]&mask for e in G),'nonplane')
planar(chosen)
W=[isqrt(l*10**12) for l in L]
C=sum(W[h] for h in legs)
k=len(legs)
prices=[c if h in legs else c-k for h,c in enumerate(W)]
budget=[(w+1)*(C+k)//W[special] for w in W];budget[special]=C-1
check(min(prices)>0,'zero weight')
# Independently verify strict upper bounds by shortest paths with edge upper prices.
inf=2*sum(W)+10**6
upper=[[0 if i==j else inf for j in range(n)] for i in range(n)]
for e in chosen:
    i,j=E[e];upper[i][j]=upper[j][i]=W[e]+1
for l in range(n):
    for i in range(n):
        for j in range(n):
            upper[i][j]=min(upper[i][j],upper[i][l]+upper[l][j])
check(all(upper[i][j]<inf and (e==special or upper[i][j]*(W[special]+1)<W[e]*C) for e,(i,j) in enumerate(E)),'upper fails')
print('plane upper edges',len(chosen),'sole possible tie',E[special])
def proof(it,blocked):
    table=[]; queries=set(); leaves=0
    for row in it:
        op,*args=row.split(); h,*a=map(int,args)
        check(0<=h<m,'bad pivot')
        if op=='L':
            u,v=E[h]
            check(len(a)==n and a[v]-a[u]>budget[h],'bad potential')
            z=sum(1<<i for i,(x,y) in enumerate(E) if abs(a[x]-a[y])>prices[i])
            queries.add(h);leaves+=1
        else:
            check(op=='R' and len(a)==2 and min(a)>=0 and max(a)<len(table),'bad pointer')
            left,right=map(table.__getitem__,a)
            check((left&blocked[h])!=0 and (right>>h)&1,'bad pivot use')
            z=(right^(1<<h)) | (left & ~blocked[h])
        table.append(z)
    check(table and table[-1]==0 and special in queries,'not refuted')
    return len(table),leaves,queries
with gzip.open(root/'exact.gz','rt',encoding='ascii') as stream: lines=stream.readlines()
count,leaves,queries=proof(lines,conflict)
long={e for e in range(m) if L[e]*10**6>=949**2*max(L)}
print('total records, leaves, merges',count,leaves,count-leaves)
print('queries, long, number of sites used',len(queries),len(queries&long),len(set(v for e in queries for v in E[e])))
print('queries below .949 diameter',sorted(E[h] for h in queries-long))
B=10**55
u=sum(isqrt(L[h]*B**2) for h in legs)
v=isqrt(L[special]*B**2)
lo=u*10**35//(v+1); hi=(u+k)*10**35//v
check(lo==hi and lo>1445373196068*10**23,'digits')
print('squares',*[L[h] for h in legs],'denominator square',L[special])
print('strict lower, width 1e-35',f'{lo//10**35}.{lo%10**35:035d}')
def reject(fn,why):
    try:fn()
    except ValueError as er:
        check(str(er)==why,'wrong rejection')
        return
    raise AssertionError('accepted invalid data')
reject(lambda:proof(['L 1 '+'0 '*n],conflict),'bad potential')
reject(lambda:proof(['R 2 1 0'],conflict),'bad pointer')
reject(lambda:proof(lines[:2],conflict),'not refuted')
reject(lambda:proof(lines,[0]*m),'bad pivot use')
bad=next(i for i in range(m) if any((allcross[i]>>j)&1 for j in chosen))
reject(lambda:planar(chosen|{bad}),'nonplane')
print('PASS including five negative controls')
band=root.parent/'band'
e1,e2=edge(0,17),edge(8,21)
for file,blocked,extra in [('proof.gz',conflict,{e1,e2}),('plane.gz',allcross,{e2})]:
    with gzip.open(band/file,'rt',encoding='ascii') as stream:
        cnt,num,dem=proof(stream,blocked)
    check(dem-long==extra,'short list')
    print('subset',file,cnt,num,cnt-num,len(dem&long),sorted(E[v] for v in extra))
print('long pairs',len(long))
def witness(data,blocked,ex,tag):
    G={lookup[tuple(p)] for p in data}
    cross=sum((allcross[i]>>j)&1 for i,j in combinations(G,2))
    check(len(G)==len(data) and all((blocked[i]>>j)&1==0 for i,j in combinations(G,2)),'illegal witness')
    D=[[0 if i==j else inf for j in range(n)] for i in range(n)]
    for e in G:
        i,j=E[e];D[i][j]=D[j][i]=W[e]+1
    for h in range(n):
        for i in range(n):
            for j in range(n):D[i][j]=min(D[i][j],D[i][h]+D[h][j])
    check(all(r<inf for row in D for r in row),'not connected')
    r=max(D[E[e][0]][E[e][1]]*10**13//W[e]+1 for e in long|ex)
    print('deletion',tag,'edges',len(G),'crossings',cross,'strict upper x1e13',r)
    check(r<=(14453521459387 if tag!="relaxed without (0, 17)" else 14453731934342) and r*(W[special]+1)<10**13*C,'no strict gap')
witness(json.loads((band/'long.json').read_text()),allcross,set(),'plane long only')
witness(json.loads((band/"drop.json").read_text())["8,21"],allcross,{e1},"plane long plus (0,17)")
drops=json.loads((band/'drop_loose.json').read_text())
for u,v in [(e1,e2),(e2,e1)]:
    witness(drops[str(E[u])],conflict,{v},'relaxed without '+str(E[u]))
print('PASS both short-demand tests')

