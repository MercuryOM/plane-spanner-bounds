"""Floating search of a two-circle infinitesimal condition, NOT proof."""
import numpy as np
def joint(a1,a2,phi,z,q,u,v,where=1.,t=1.5934986018461815):
    S=np.array([np.sin(a1),np.sin(a2)])
    C=np.array([np.cos(a1),np.cos(a2)])
    s=np.array([u,v])
    b=t*np.sin(phi);c=t*np.cos(phi)
    r=1./S;l=C/S
    Y=b*C-z*c*S
    # (K-s*b)*C + (1+s*z)*c*S=1-s*y
    e=1-(1+s*z)*c*S+s*b*C
    det=C[0]*s[1]-C[1]*s[0]
    K=(e[0]*s[1]-e[1]*s[0])/det
    y=(e[1]*C[0]-e[0]*C[1])/det
    A=K+q*y
    w=-z*b-A
    D=(1+s*z)*c*l+s*b-K
    check=(np.abs(y)<1)&(s*(Y-y)>=-1.e-9).all(axis=0)&(np.abs(w-q)<=t*(1-z)+1.e-8)&(np.abs(w+q)<=t*(1+z)+1.e-8)
    a=np.array([1,-1]).reshape((-1,)+(1,)*np.ndim(z))
    projection=c*l+z*b
    ext=r*np.sqrt(t*t-Y**2)
    X=where*ext-a*projection
    P=X+a*(K+z*b)
    k=S/(1-s*q*C)
    A2=((k*k/S)*P).sum(axis=0)
    A3=(k*(P+a*D)).sum(axis=0)
    L=X.sum(axis=0)
    Q=A2-A3**2/L
    return locals()
def play(n=2000000):
    rng=np.random.default_rng(141)
    for im,where in enumerate([1.,.0]):
        for W in [1,-1]:
            U=rng.uniform(-1.,1.,(5,n))
            a,b=np.sort((U[:2]+1.)*np.pi/2,axis=0)
            V=joint(b,a,U[2]*1.57,U[3],U[4],np.ones(n),W*np.ones(n),where)
            good=V['check']
            Q=V['Q']
            print(im,W,good.sum(),(good & (Q<0)).sum(),(good &(V['P'].min(axis=0)<0)).sum(),np.percentile(Q[good],[0,1,5,50,99]))
            ix=np.where(good)[0]
            if len(ix):
                j=ix[np.argmin(Q[ix])]
                print('ex',{k:np.round(v[...,j],5).tolist() for k,v in V.items() if k!="check" and np.ndim(v) and v.shape[-1]==n})
if __name__=='__main__':play(700000)
