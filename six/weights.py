"""Check a positive integral combination of valid Euclidean inequalities.
No trigonometric library. Angles live on a dyadic mesh of quarter turns.
"""
from orders import *
from math import isqrt
R=1<<42
S=10**34
SQ=10**90
def up(x):
    y=isqrt(x);return y+int(y*y<x)
def hyp(x,y):return up(x*x+y*y)
@lru_cache(None)
def co_raw(x):
    # cosine of x/R quarter turns at scale SQ
    x=x%(4*R)
    if x>2*R:return co_raw(4*R-x)
    if x>R:
        a,b=co_raw(2*R-x);return -b,-a
    if x==0:return SQ,SQ
    if x==R:return 0,0
    a,b=co_raw(2*x)
    return isqrt(max(0,(SQ+a)*SQ//2)),up(max(0,(SQ+b)*SQ//2))
@lru_cache(None)
def cosbox(x):
    a,b=co_raw(int(x))
    return a*S//SQ,-((-b*S)//SQ)
@lru_cache(None)
def sector(lo,hi):
    need(0<=hi-lo<=2*R)
    need((lo+hi)%2==0)
    mid=(lo+hi)//2
    x,a=cosbox(mid);y,b=cosbox(R-mid)
    c,_=cosbox((hi-lo)//2)
    return -x,-y,c-(a-x)-(b-y)
def split(U,h,i,m,branch):
    a,b,w=(h,i,m)if branch==0 else (i,h,-m)
    need(-U[i][h]<m<U[h][i])
    return tighten(U,a,b,w)
class Rows:
    def __init__(self,n,key,P,ref,T,allP=None):
        need(type(T)==int and T>0)
        self.n=n;self.T=T;self.P=P
        self.A=A=Angles(n,key);self.E=E=A.E;self.m=len(E)
        self.ix=I=A.ix;self.ref=ref;self.h=E.index(ref)
        U=A.strict(P if allP is None else allP)
        need(U is not None)
        self.U=tuple(tuple(R*x for x in r)for r in U)
        # constant rows for the length variables only
        rows=[]
        for i,j,k in combinations(range(n),3):
            K=[I[i,j],I[i,k],I[j,k]]
            for a in K:rows.append([(e,S if e==a else -S)for e in K])
        for a,b,c,d in combinations(range(n),4):
            for i,j,k,l in [(a,b,c,d),(a,c,b,d),(a,d,b,c)]:
                if crosses(A.S,i,j,k,l):
                    for x,y,r,s in [(i,k,j,l),(i,l,j,k)]:
                        rows.append([(I[x,y],S),(I[r,s],S),(I[i,j],-S),(I[k,l],-S)])
        rows.append([(self.h,-S)])
        for p in P:
            rows.append([(I[p[0],p[-1]],T)]+[(I[a,b],-S)for a,b in zip(p,p[1:])])
        self.rows=rows
    def active(self,U):
        return [i for i in range(self.m)if i!=self.h and U[i][self.h]+U[self.h][i]<=2*R]
    def combine(self,U,weights):
        W,B,D=weights
        L=[0]*self.m;X=[0]*self.n;Y=X.copy();h=self.h
        def add(i,x,y,z):
            a,b=self.E[i]
            L[i]+=z;X[a]-=x;X[b]+=x;Y[a]-=y;Y[b]+=y
        for i,v in W:
            need(type(i)==int and 0<=i<len(self.rows) and type(v)==int and v>=0)
            for j,w in self.rows[i]:L[j]+=w*v
        for i,v in B:
            need(type(i)==int and 0<=i<self.m and type(v)==int and v>=0)
            x,y,z=sector(-U[i][h],U[h][i]);add(i,v*x,v*y,v*z)
        for i,x,y in D:
            need(type(i)==int and 0<=i<self.m and type(x)==type(y)==int)
            add(i,x*S,y*S,-hyp(x,y)*S)
        a,b=self.ref
        L[h]+=X[b]
        for j in range(self.n):
            if j not in self.ref:L[self.ix[a,j]]-=hyp(X[j],Y[j])
        return L
    def accept(self,U,weights):
        L=self.combine(U,weights)
        return min(L)>=0 and max(L)>0
    def replay(self,node,U=None,local=None):
        if U is None:U=self.U
        if node[0]=='b':
            _,i,m,left,right=node
            need(type(i)==int and 0<=i<self.m and type(m)==int)
            return self.replay(left,split(U,self.h,i,m,0),local)+self.replay(right,split(U,self.h,i,m,1),local)
        if node[0]=='w':
            need(self.accept(U,node[1]),'failed integer inequality')
        elif node[0]=='l':
            need(local is not None and local(self,U,node))
        else:raise ValueError('invalid node type')
        return 1
def data():
    return {k:[list(map(tuple,L))for L in xs] for k,xs in json.loads((HERE/'cases.json').read_text()).items()}
def short(A,U,p):
    e=[(A.ix[a,b],2*int(a>b)) for a,b in zip(p,p[1:])]
    return all(any(U[i][j]+v-u+k<=1 and U[j][i]-v+u-k<=1 for k in (-8,-4,0,4,8))
               for (i,u),(j,v) in combinations(e,2))
def angular_only(key,P):
    A=Angles(6,key);U=A.strict(P)
    return U is None or any(short(A,U,p)for p in P)
def check_trees(obj):
    T=1414213562*(S//10**9);need(T*T<2*S*S)
    count=leaves=0
    for key,groups in data().items():
        for i,P in enumerate(groups):
            if key=='++++++++++' and i==0:continue
            if '-' in key:
                need(angular_only(key,P));continue
            ref,tree=obj[key][str(i)]
            rows=Rows(6,key,reduced(P),tuple(ref),T,P)
            leaves+=rows.replay(tree);count+=1
    print('accepted excluded lists',count,'dual leaves',leaves)
if __name__=='__main__':
    import lzma
    check_trees(json.loads(lzma.decompress((HERE/'angular.json.xz').read_bytes())))
