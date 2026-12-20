"""An optimal triangulation of the regular 499-gon. Exact upper certificate.
Run from any directory. Requires only Python and the companion pilot files.
No heuristic, external numerical library or floating-point test is used."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from bounds import pi_interval,sin_interval,SCALE,require
from heapq import heappop,heappush
from fractions import Fraction as Q
n=499
K1=[0,1,2,3,30,31,32,33,*range(41,51),52,*range(54,70),71,73,76,81,83,93,94,97,*range(168,190)]
K2=[0,20,34,40,43,45,*range(47,63),64,66,69,74,86,121,146,182]
def edges():
    E=set()
    def add(i,j):
        i%=n;j%=n
        if i!=j:E.add(tuple(sorted((i,j))))
    for i in range(n):add(i,i+1)
    for p,d,K in [(0,1,K1),(373,-1,K2)]:
        for i in K:add(p+d*i,190)
        for i,j in zip(K,K[1:]):
            for u in range(i+1,j+1):add(p+d*i,p+d*u)
    add(0,373)
    for i in range(373,416):add(373,i)
    for i in range(415,500):add(0,i)
    return sorted(E)
def bounds():
    a,b=pi_interval()
    hull=[]
    for i in range(n//2+1):
        l,h=sin_interval(a*i/n)
        hull.append((l,h+(b-a)*i/n))
    l0,h0=hull[128];l1,h1=hull[243]
    require(2*l0/h1>Q('1.44406110935205') and 2*h0/l1<Q('1.44406110935206'))
    cost=[];allow=[]
    for i in range(n):
        j=min(i,n-i);l,h=hull[j]
        cost.append(SCALE if j==128 else (SCALE*h/l0).__ceil__())
        allow.append(2*SCALE if j==243 else (2*SCALE*l/h1).__floor__())
    return cost,allow
def verify():
    E=edges()
    require(len(E)==2*n-3)
    for i,j in E:
        require(0<=i<j<n)
        for u,v in E:require(not i<u<j<v)
    cost,allow=bounds()
    G=[[] for _ in range(n)]
    for i,j in E:
        G[i].append(j);G[j].append(i)
    equal=[];nearest=[]
    for i in range(n-1):
        d=[10**30]*n;d[i]=0
        via=[None]*n;todo=[(0,i)]
        while todo:
            length,x=heappop(todo)
            if d[x]!=length:continue
            for y in G[x]:
                v=length+cost[abs(x-y)]
                if v>=d[y]:continue
                d[y]=v;via[y]=x
                heappush(todo,(v,y))
        for j in range(i+1,n):
            gap=allow[j-i]-d[j]
            if gap<=0:
                path=[j]
                while path[-1]!=i:path.append(via[path[-1]])
                path.reverse()
                if gap<0:raise ValueError((i,j,gap,path))
                require(len(path)==3 and all(min(abs(v-u),n-abs(v-u))==128 for u,v in zip(path,path[1:])))
                equal.append(path)
            else:nearest.append((gap,i,j))
    print('ACCEPT n=499 upper 2*sin(128*pi/499)/sin(243*pi/499) = sec(128*pi/499)')
    print('edges',len(E),'pairs',n*(n-1)//2,'positive margins',len(nearest),'zero margins',len(equal))
    print('ties via two 128-step chords',equal)
    print('minimum positive integer margin, endpoints',min(nearest))
    print('scale',SCALE,'in units of the 128-step chord')
    return E,equal
if __name__=='__main__':verify()

