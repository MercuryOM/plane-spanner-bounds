"""Exact, independent, small nearest-neighbour counterexample. Standard Python."""
from itertools import combinations
from fractions import Fraction
from math import isqrt
P=[(416,-38),(98,421),(-31,432),(-426,41),(-130,-408),(50,-430),(-23,427),(13,457)]
n=len(P)
def check(b):
    if not b:raise ArithmeticError('rejected')
def area(a,b,c):
    x,y=P[a];s,t=P[b];u,v=P[c]
    return (s-x)*(v-y)-(t-y)*(u-x)
def cross(e,f):
    a,b=e;c,d=f
    return area(a,b,c)*area(a,b,d)<0 and area(c,d,a)*area(c,d,b)<0
def d2(i,j):return sum((a-b)**2 for a,b in zip(P[i],P[j]))
def all_meshes():
    E=list(combinations(range(n),2))
    sets=[sum(1<<j for j,f in enumerate(E) if i!=j and not cross(e,f)) for i,e in enumerate(E)]
    def step(inside,available,earlier):
        if not available:
            if not earlier:yield [e for i,e in enumerate(E) if inside>>i&1]
            return
        while available:
            bit=available&-available
            k=bit.bit_length()-1
            available-=bit
            yield from step(inside|bit,available&sets[k],earlier&sets[k])
            earlier|=bit
    yield from step(0,(1<<len(E))-1,0)
S=10**18
LOW=[[isqrt(d2(i,j)*S*S) for j in range(n)] for i in range(n)]
HIGH=[[v+1 for v in row] for row in LOW]
def metric(E,W,C):
    D=[[0 if i==j else 10**50 for j in range(n)] for i in range(n)]
    for i,j in E:D[i][j]=D[j][i]=W[i][j]
    for k in range(n):
        for i in range(n):
            for j in range(n):D[i][j]=min(D[i][j],D[i][k]+D[k][j])
    return max(Fraction(D[i][j],C[i][j]) for i,j in combinations(range(n),2))
def run():
    check(all(area(*q)!=0 for q in combinations(range(n),3)))
    check(all(d2(6,7)<d2(j,7) for j in range(6)))
    print('squared distances to vertex 7',*[d2(i,7) for i in range(7)])
    records=[(metric(E,LOW,HIGH),metric(E,HIGH,LOW),E) for E in all_meshes()]
    for forced,low,high in [(False,'1.4139167320968','1.4139167320969'),(True,'1.4152039933347','1.4152039933348')]:
        use=[r for r in records if not forced or (6,7) in r[2]]
        l=min(r[0]for r in use)
        v,b,e=min(use,key=lambda r:r[1])
        check(Fraction(low)<l<=b<Fraction(high))
        check(Fraction(low)**2>2 if forced else Fraction(high)**2<2)
        print('ACCEPT forced',forced,'maximal',len(use),'range',low,high,'first upper witness',e)
if __name__=='__main__':run()

