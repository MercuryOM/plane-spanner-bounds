"""Discovery only. Convert one float proposal to exact coefficients.
The proof never runs the numerical optimization. Files written in cwd.
"""
from tri_margin import *
def poly(t,den=10**7):
    from numpy.polynomial.chebyshev import cheb2poly
    T=[cheb2poly(np.eye(6)[i]) for i in range(6)]
    out=np.zeros((4,6,6))
    for (i,j,k),a in zip(t['terms'],t['coef']):
        out[:i+1,:j+1,:k+1]+=np.einsum('i,j,k->ijk',T[i],T[j],T[k])*a
    out[1::2]*=np.sqrt(3.)
    V=np.rint(den*out).astype(np.int64)
    V[1,0,0]=-den-V[3,0,0]
    V[0,1,3]=4*round(V[0,1,3]/4)
    V[0,1,5]=16*round(V[0,1,5]/16)
    V[0,1,1]=den-V[0,1,3]//4-V[0,1,5]//16
    return V
def generate(name,target='poly.txt',den=10**7):
    d=json.loads(Path(name).read_text())
    V=poly(d,den)
    with open(target,'w')as f:
        print(den,file=f)
        for i in range(4):
            for j in range(6):
                print(*V[i,j],file=f)
def scan(src,rounds=18):
    r=json.load(open(src));p=Mar(r['spec']);co=np.r_[r['coef'],0.,1.]
    worst=-1.;sh=-1.
    for it in range(rounds):
        Q=randomQ(16,it+880)
        for j in range(0,len(Q),20000):
            H=Q[j:j+20000]
            v=p.rows(H)@co
            m=np.argsort(-v)[:15]
            x,y=p.local(H[m],co,nsteps=62)
            if x.max()>worst:
                worst=x.max();print('edge',worst,p.data(y[x.argmax():x.argmax()+1]),flush=True)
        S=(p.shape(2*Q[:6000,:3]-1)@co).reshape(3,-1).max(axis=0)
        x,y=p.local(Q[np.argsort(-S)[:18],:3],co,True,36)
        if x.max()>sh:sh=x.max();print('shape',sh,2*y[x.argmax()]-1,flush=True)
    print('done',src,worst,sh)
if __name__=='__main__':
    src='tm_4_6_6_11.json'
    generate(src)
    scan(src)

