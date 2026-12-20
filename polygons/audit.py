"""Independent tests. Explicit graphs, small exhaustive searches, broken proofs."""
from pathlib import Path
from functools import lru_cache
from fractions import Fraction as Q
from heapq import heappush,heappop
import math,struct,subprocess
import bounds

def demand(b):
    if not b: raise ValueError("audit failed")

def params(n):
    for line in Path(__file__).with_name("anchors.txt").read_text().splitlines():
        k,*v=map(int,line.split())
        if n==k: return v
    def rounded(x):return (n*x+500000)//1000000
    a=rounded(373600)
    r=list(map(rounded,[120800,198650,320300]))
    return [a,a,n//2-a,*r,*r]

def fan_graph(n):
    a,b,p,l,r,z,L,R,Z=params(n)
    E=set()
    def put(i,j):
        i%=n;j%=n
        if i!=j: E.add(tuple(sorted((i,j))))
    for i in range(n):put(i,i+1)
    put(0,a);put(0,-b);put(a,-b)
    for sign,m,left,right,end in [(1,a,l,r,z),(-1,b,L,R,Z)]:
        for i in range(m+1):
            if i<=left or right<=i<=end:put(0,sign*i)
            if left<=i<=right:put(sign*right,sign*i)
            if i>=end:put(sign*m,sign*i)
    for i in range(a,a+p+1):put(a,i)
    for i in range(a+p,n-b+1):put(-b,i)
    return E

def planar(n,E):
    demand(len(E)==2*n-3)
    stack=[]
    for i,j in sorted(E,key=lambda e:(e[0],-e[1])):
        demand(0<=i<j<n)
        while stack and stack[-1]<=i:stack.pop()
        demand(not stack or j<=stack[-1])
        stack.append(j)

def distance_extreme(n,E,cost,den):
    G=[[] for i in range(n)]
    for a,b in E:
        G[a].append((b,cost[b-a]));G[b].append((a,cost[b-a]))
    best=(0,1,0,0)
    for s in range(n-1):
        d=[10**30]*n;d[s]=0;Q=[(0,s)]
        while Q:
            t,x=heappop(Q)
            if t!=d[x]:continue
            for y,w in G[x]:
                if t+w<d[y]:
                    d[y]=t+w;heappush(Q,(t+w,y))
        for i in range(s+1,n):
            if d[i]*best[1]>best[0]*den[i-s]:best=(d[i],den[i-s],s,i)
    return best

@lru_cache(None)
def triang(i,j):
    if j==i+1:return [((i,j),)]
    return [((i,j),)+L+R for k in range(i+1,j)
            for L in triang(i,k) for R in triang(k,j)]

def small(d,prod,check):
    tab=d/"tiny.tab";binfile=d/"tiny.bin"
    for n in range(4,12):
        w=bounds.table(n,Q(3,2))
        lo=[r[0] for r in w];hi=[r[1] for r in w]
        smallest=10
        for E in triang(0,n-1):
            a,b,_,_=distance_extreme(n,E,lo,hi)
            smallest=min(smallest,Q(a,b))
        T=(smallest*1000000).__floor__()-1
        bounds.output(n,Q(T,1000000),tab)
        subprocess.run([prod,tab,binfile],check=True,stdout=subprocess.DEVNULL)
        subprocess.run([check,tab,binfile],check=True,stdout=subprocess.DEVNULL)
        # A higher target must allow a completion. Confirm by explicit paths.
        feasible=False
        for E in triang(0,n-1):
            a,b,_,_=distance_extreme(n,E,hi,lo)
            if a*1000000<(T+4)*b:
                feasible=True;break
        demand(feasible)
        bounds.output(n,Q(T+4,1000000),tab)
        r=subprocess.run([prod,tab,binfile],capture_output=True)
        demand(r.returncode==1 and b'No proof' in r.stderr)
        print("exhaustive",n,len(triang(0,n-1)),"triangulations OK",flush=True)

def tests(d,raw,prod,check):
    with raw.open('rb') as f: head=bytearray(f.read(2048))
    bad=d/"bad.bin"
    for name,at,x in [("missing root",1,168),("bad split",5,168),("bad separator",31,360),("false witness",30,347),("truncated",None,None)]:
        v=head.copy()
        if at is not None:struct.pack_into("<H",v,at*2,x)
        bad.write_bytes(v)
        r=subprocess.run([check,d/"chords.txt",bad],capture_output=True)
        demand(r.returncode==1 and b'REJECT' in r.stderr)
        if at is not None: demand(b"byte -1" not in r.stderr)
        print(name,r.stderr.decode().strip(),flush=True)
    small(d,prod,check)
    sizes=set(range(5,501))
    sizes.update(int(line.split()[0]) for line in Path(__file__).with_name("anchors.txt").read_text().splitlines())
    for n in sorted(sizes): planar(n,fan_graph(n))
    print("explicit triangulations",len(sizes),"passed crossing & size checks",flush=True)
    for n in [5,7,17,23,84,95,173,251,499,647]:
        w=bounds.table(n,Q(7231,5000))
        a,b,i,j=distance_extreme(n,fan_graph(n),[v[1] for v in w],[v[0] for v in w])
        demand(a*5000<=7231*b)
        print("actual fan graph",n,"ratio <=",a,"/",b,"extreme pair",i,j,flush=True)


