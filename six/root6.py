"""Polynomial root and the seven-dimensional strict comparison.
Interval arithmetic is outward, with exact integers only."""
from i6 import *
from orders import reduced,relabel
from weights import data
def Iq(s):
    v=Fraction(str(s))*A
    require(v.denominator==1)
    return I(int(v))
def box(a,b):return I(Iq(a).lo,Iq(b).hi)
def widen(t,h):return I(t.lo-h,t.hi+h)
c2=Iq(2);c4=Iq(4);c8=Iq(8)
T=box('1.41973508956576357449','1.41973508956576357450')
b0=Iq('0.105913127475998229575');bBox=box('0.08','0.13')
def polynomial(t,b):
    u=t*t;v=u-unit;k=u+c2*u*t+unit;z=c2*t+(t-unit)*b
    C=z*z-u*(c2*v+k*b*b)
    Cb=c2*(z*(t-unit)-u*k*b)
    Cbb=c2*((t-unit)*(t-unit)-u*k)
    Ct=c2*z*(c2+b)-c2*t*(c2*v+k*b*b)-u*(c4*t+(c2*t+Iq(6)*u)*b*b)
    V=c4*u*u*v*v
    Vt=Iq(16)*u*t*v*(u+v)
    G=(unit-b*b)*(unit-u*b*b)
    Gb=-c2*b*(unit+u-c2*u*b*b)
    Gbb=-c2*(unit+u-Iq(6)*u*b*b)
    Gt=-c2*t*b*b*(unit-b*b)
    return C,C*C-V*G,c2*C*Cb-V*Gb,c2*(Cb*Cb+C*Cbb)-V*Gbb,c2*C*Ct-Vt*G-V*Gt
def sym(t,b):
    u=t*b;w=t*u
    v=((t*t-unit)*(unit-b*b)).sqrt()
    r=((t*t-unit)*(unit-u*u)).sqrt()
    return [(unit,Z),(u,v),(-u,v),(-unit,Z),(-w,-r),(w,-r)]
def root():
    C,_,_,Pbb,Pt=polynomial(T,bBox)
    require(C.lo>0 and Pbb.hi<-100*A and Pt.hi<0)
    r=A//10**18
    require(polynomial(T,I(b0.lo-r))[2].lo>0 and polynomial(T,I(b0.hi+r))[2].hi<0)
    require(polynomial(I(T.lo),b0)[1].lo>0)
    _,P,Pb,_,_=polynomial(I(T.hi),b0)
    require((P+Pb*Pb/Iq(200)).hi<0)
    P=sym(T,widen(b0,r))
    def det(i,j,k):
        x,y=P[i];u,v=P[j];a,b=P[k]
        return (u-x)*(b-y)-(v-y)*(a-x)
    require(all(det(i,j,k).lo>0 for i,j,k in combinations(range(6),3)))
    print('root bracket endpoints times 10^52',T.lo,T.hi)
    print('Pbb, Pt upper times 10^52',Pbb.hi,Pt.hi)
    return P
def critical():
    P=list(relabel(data()['++++++++++'][0],[5,0,1,2,3,4]))
    K=reduced(P)
    require(set(K)=={tuple(map(int,v))for v in '013 023 043 053 104 235 1234 2105'.split()})
    return P,K
def matrix(P,t):
    M=[]
    for path in critical()[1]:
        grad=[Z]*12
        def edge(i,j,s):
            L=distance(P[i],P[j])
            for k in (0,1):
                v=(P[i][k]-P[j][k])/L*s
                grad[2*i+k]=grad[2*i+k]+v
                grad[2*j+k]=grad[2*j+k]-v
        for i,j in zip(path,path[1:]):edge(i,j,unit)
        edge(path[0],path[-1],-t)
        M.append([grad[2]+grad[4],grad[3],grad[5]]+grad[8:12]+[unit])
    return M
def stress(P,verbose=False):
    # With R an approximate inverse, seek w^T=e_last^T R + w^T(I-JR).
    J=matrix(P,T);R=inverse(J);n=range(8)
    D=[[(Iq(int(i==j))-sum((J[i][k]*R[k][j]for k in n),Z)).size()for j in n]for i in n]
    w=[v.lo for v in R[-1]]
    h=[0]*8
    for _ in range(40):
        v=[ceildiv(sum((abs(w[i])+h[i])*D[i][j]for i in n),A)for j in n]
        if any(a>=b for a,b in zip(v,w)):return False
        if all(a<b for a,b in zip(v,h)):
            if verbose:print('strictly positive weights, lower times 10^52',min(w[i]-h[i]for i in n))
            return True
        h=[ceildiv(a*105,100)+1 for a in v]
    return False
def bounds(radius):
    Q=sym(T,widen(b0,A//10**18))
    return [list(p)if i in (0,3)else [widen(t,radius)for t in p]for i,p in enumerate(Q)]
def localbox(radius):
    P=bounds(radius)
    b=(P[1][0]-P[2][0])/(c2*T)
    require(bBox.lo<=b.lo<=b.hi<=bBox.hi)
    Q=sym(T,b)
    for i in (1,2,4,5):
        for j in range(2):
            x=P[i][j];y=Q[i][j]
            P[i][j]=I(min(x.lo,y.lo),max(x.hi,y.hi))
    return P
if __name__=='__main__':
    root()
    for k in [1,2,3,4,5,6,7,8,9,10,15,20]:
        print('radius',k,'/1000',stress(localbox(k*A//1000)))

