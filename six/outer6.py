"""The last angular box can be checked without distances at a rounded threshold."""
from weights import *
import root6 as f
import i6
def trigbox(lo,hi):
    need(-12*R<=lo<=hi<=12*R and hi-lo<=4*R)
    L,H=cosbox(lo);a,b=cosbox(hi)
    L=min(L,a);H=max(H,b)
    for i in range(-6,7):
        if lo<=i*2*R<=hi:
            if i%2:L=-S
            else:H=S
    need(i6.A%S==0)
    return i6.I(L*(i6.A//S),H*(i6.A//S))
def sinbox(lo,hi):return trigbox(R-hi,R-lo)
def signed(x,y):
    if y.lo>0:return x/y
    if y.hi<0:return (-x)/(-y)
    return None
def position(A,U,i):
    h=A.h;a=A.ix[0,i];b=A.ix[3,i]
    B=sinbox(-U[b][h],U[h][b])
    D=sinbox(-U[b][a],U[a][b])
    r=signed(f.c2*B,D)
    if r is None:return None
    x=trigbox(-U[a][h],U[h][a])
    y=sinbox(-U[a][h],U[h][a])
    return i6.unit-r*x,-r*y
rad=3*i6.A//1000
Q=f.bounds(rad)
def small(A,U,node=None):
    if A.ref!=(0,3):return False
    for i in [1,2,4,5]:
        P=position(A,U,i)
        if P is None or not all(j.lo<=v.lo<=v.hi<=j.hi for j,v in zip(Q[i],P)):return False
    return True
def last():
    P,K=f.critical()
    return Rows(6,'++++++++++',K,(0,3),141973508956576*(S//10**14),P)
def outside(tree):
    f.root()
    need(f.stress(f.localbox(rad),True))
    G=last()
    need(G.T*i6.A<f.T.lo*S)
    print('last system leaves',G.replay(tree,local=small))
if __name__=='__main__':
    import lzma
    outside(json.loads(lzma.decompress((HERE/'last.json.xz').read_bytes())))
