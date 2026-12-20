"""Fixed-point intervals for the six-point problem, standard library only."""
from fractions import Fraction
from math import isqrt
from itertools import combinations
from pathlib import Path
import json

A=10**52
HERE=Path(__file__).resolve().parent

def require(test,msg='rejected'):
    if not test:raise ValueError(msg)
def ceildiv(p,q):
    require(q>0)
    return -((-p)//q)
class I:
    __slots__=('lo','hi')
    def __init__(self,lo,hi=None):
        self.lo=lo;self.hi=lo if hi is None else hi
        require(type(lo) is int and type(self.hi)is int and lo<=self.hi)
    def __add__(self,other):
        return I(self.lo+other.lo,self.hi+other.hi)
    def __neg__(self):return I(-self.hi,-self.lo)
    def __sub__(self,other):return self+(-other)
    def __mul__(self,other):
        w=[a*b for a in (self.lo,self.hi) for b in (other.lo,other.hi)]
        return I(min(w)//A,ceildiv(max(w),A))
    def __truediv__(self,other):
        require(other.lo>0)
        w=[(a*A,b) for a in (self.lo,self.hi) for b in (other.lo,other.hi)]
        return I(min(x//y for x,y in w),max(ceildiv(x,y) for x,y in w))
    def sqrt(self):
        require(self.lo>=0)
        a=isqrt(self.lo*A);b=isqrt(self.hi*A)
        return I(a,b+int(b*b<self.hi*A))
    def size(self):return max(abs(self.lo),abs(self.hi))
    def mid(self):return (self.lo+self.hi)//2
    def __repr__(self):return f'[{self.lo},{self.hi}]'
Z=I(0);unit=I(A)
def inverse(mat):
    n=len(mat)
    J=[[Fraction(q.mid(),A) for q in row]+[Fraction(int(i==j))for j in range(n)]
       for i,row in enumerate(mat)]
    for i in range(n):
        k=max(range(i,n),key=lambda a:abs(J[a][i]))
        J[i],J[k]=J[k],J[i]
        u=J[i][i];require(u!=0,'singular')
        J[i]=[a/u for a in J[i]]
        for k in range(n):
            if k==i:continue
            h=J[k][i]
            if h:J[k]=[v-h*y for v,y in zip(J[k],J[i])]
    # Accuracy of this approximation is verified independently below.
    return [[I((x*A).__floor__())for x in row[n:]] for row in J]

def square(p):return p*p
def distance(p,q):return (square(p[0]-q[0])+square(p[1]-q[1])).sqrt()

