"""Six rational sites distinguish ordinary dilation and ordered gate costs.
Uses integers only. A lower test for ordinary cost is valid for the
ordered version, too.  No triangulation enumeration.
"""
from itertools import combinations,product
from math import isqrt
P=((35,36),(-8,-47),(-14,-18),(5,44),(9,40),(-20,-11))
E=((0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,5),(2,5),(3,4),(3,5),(4,5))
N=range(6)
def det(i,j,k):
    a,b=P[i];c,d=P[j];e,f=P[k];return (c-a)*(f-b)-(d-b)*(e-a)
def cross(i,j,u,v):
    return det(i,j,u)*det(i,j,v)<0 and det(u,v,i)*det(u,v,j)<0
def dist2(i,j):
    a,b=P[i];c,d=P[j];return (a-c)**2+(b-d)**2
B=10**12
def L(i,j):return isqrt(B*B*dist2(i,j))
def H(i,j):return L(i,j)+(i!=j)
def cost(path,weight):
    return sum(weight(i,j)for i,j in zip(path,path[1:]))
def check():
    assert all(det(*triple)for triple in combinations(N,3))
    assert all(not cross(*e,*f)for e,f in combinations(E,2))
    rim=[(i,j)for i in N for j in N if i!=j and all(det(i,j,k)>0 for k in N if k not in (i,j))]
    assert len(E)==3*len(N)-3-len(rim)
    assert len(rim)==4
    # All missing pairs have ordinary detours via 5.
    for i,j in combinations(N,2):
        if (i,j)in E:continue
        assert tuple(sorted((i,5)))in E and tuple(sorted((j,5)))in E
        assert 100*cost((i,5,j),H)<109*L(i,j)
    print("plane triangulation with 4 hull vertices and ordinary dilation < 1.09")
    num=cost((1,2,5,4),L);den=H(1,4)
    up=cost((1,2,5,4),H);bot=L(1,4)
    assert 1099914*den<num*10**6 and up*10**6<1099915*bot
    for i,j in [(0,2),(0,5)]:
        for k in N:
            if k not in (i,j):assert cost((i,k,j),L)*bot>up*H(i,j)
        assert cross(1,4,i,j)
    def times(j):
        a=abs(det(0,j,1));b=abs(det(0,j,4));return a,a+b
    a,b=times(2);c,d=times(5);assert a*d<c*b
    for i,j in product((0,2),(0,5)):
        if (i,j)!=(2,5):assert cost((1,i,j,4),L)>up
    print("forced 02 then 05 across 14. Every ordered walk has ratio at least R")
    for q,walk in {(1,3):(1,2,5,3),(1,4):(1,2,5,4),(2,3):(2,5,3),(2,4):(2,5,4)}.items():
        gates=[e for e in E if cross(*q,*e)]
        def onset(e):
            a=abs(det(*e,q[0]));b=abs(det(*e,q[1]));return a,a+b
        # Verify the needed order by cross multiplication.
        desired={(1,3):[(0,2),(0,5),(4,5)],(1,4):[(0,2),(0,5)],(2,3):[(0,5),(4,5)],(2,4):[(0,5)]}[q]
        assert set(gates)==set(desired)
        for e,f in zip(desired,desired[1:]):
            a,b=onset(e);c,d=onset(f);assert a*d<b*c
        assert all(tuple(sorted(e))in E for e in zip(walk,walk[1:]))
        i=0
        for e in desired:
            while walk[i]not in e:i+=1
        if q!=(1,4):
            assert cost(walk,H)*den<num*L(*q)
    print("The same T attains the minimum ordered ratio R in (1.099914, 1.099915)")
if __name__=='__main__':check()

