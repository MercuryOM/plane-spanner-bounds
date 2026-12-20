"""Integer enclosures for half-length chords, from rational series only."""
import sys
from fractions import Fraction as Q
from pathlib import Path

SCALE = 10**12

def require(condition):
    if not condition:
        raise ValueError("bad enclosure")

def atan_recip(q):
    # The 24 terms end in a negative term.
    lo = sum(Q((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(24))
    return lo, lo + Q(1,49*q**49)

def pi_interval():
    a,b = atan_recip(5)
    c,d = atan_recip(239)
    # Machin identity. tan(2a)=5/12, tan(4a)=120/119, tan(4a-c)=1
    # for a=atan(1/5), c=atan(1/239), with 0<4a-c<pi/2.
    den = 10**23
    l = (16*a-4*d)*den
    h = (16*b-4*c)*den
    low, high = Q(l.__floor__(),den), Q(h.__ceil__(),den)
    require(3 < low < high < 4)
    return low,high

def sin_interval(x):
    # x is nonnegative and <= pi/2. 12 terms, through -x^23/23!.
    term = s = x
    for j in range(1,12):
        term *= -x*x / (2*j*(2*j+1))
        s += term
    return s, s-term*x*x/(24*25)

def table(n, target):
    require(4 <= n <= 1500 and 1 < target < 2)
    a,b = pi_interval()
    values=[]
    for i in range(n//2+1):
        lo,hi=sin_interval(a*i/n)
        # Lipschitz 1, valid also at the maximum.
        hi += (b-a)*i/n
        floor=(SCALE*lo).__floor__()
        ceil=(SCALE*hi).__ceil__()
        require(0 <= floor <= ceil <= SCALE+1 and ceil-floor <= 2)
        values.append((floor,ceil,(target*SCALE*hi).__ceil__()))
    return [values[min(i,n-i)] for i in range(n+1)]

def output(n,t,path):
    q=Q(t)
    data=table(n,q)
    lines=[f"{n} {q.numerator} {q.denominator} {SCALE}"]
    lines += [" ".join(map(str,row)) for row in data]
    Path(path).write_text("\n".join(lines)+"\n",encoding="ascii")
    print(f"Certified chord bounds, n={n}, t={q}, scale={SCALE}",flush=True)


def secant_table():
    # Unit of length is the chord of span 128. We disprove strict
    # improvement on 2*sin(128*pi/499)/sin(243*pi/499).
    n=499
    a,b=pi_interval()
    hull=[]
    for i in range(n//2+1):
        l,h=sin_interval(a*i/n)
        hull.append((l,h+(b-a)*i/n))
    l0,h0=hull[128]
    l1,h1=hull[243]
    require(2*l0/h1>Q('1.44406110935205') and 2*h0/l1<Q('1.44406110935206'))
    result=[]
    for i,(l,h) in enumerate(hull):
        w=(SCALE*l/h0).__floor__()
        top=(SCALE*h/l0).__ceil__()
        if i==128:
            w=top=SCALE
        # To rule out length strictly less than B, compare to ceil(B)-1.
        bnd=(2*SCALE*h/l1).__ceil__()-1
        if i==243:
            bnd=2*SCALE-1
        require(0<=w<=top<=2*SCALE and top-w<=2)
        result.append((w,top,max(0,bnd)))
    data=[result[min(i,n-i)] for i in range(n+1)]
    require(all(data[(i+j)%n][0]<=data[i][0]+data[j][0]
                for i in range(n) for j in range(n)))
    return data

def exact(path):
    data=secant_table()
    lines=['499 128 243 '+str(SCALE)]
    lines+=[' '.join(map(str,row)) for row in data]
    Path(path).write_text('\n'.join(lines)+'\n',encoding="ascii")

if __name__=='__main__':
    if len(sys.argv)==2:
        exact(sys.argv[1])
    else:
        output(int(sys.argv[1]),sys.argv[2],sys.argv[3])
