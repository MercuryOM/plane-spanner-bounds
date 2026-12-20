"""Alternative chord enclosures and independent lower replay. Standard Python and C++17."""
from pathlib import Path
from fractions import Fraction as Q
from math import factorial,ceil
import tempfile,os,lzma,subprocess,shutil
if not __debug__:raise RuntimeError('Enable assertions')
here=Path(__file__).resolve().parent
# pi/4 = atan(1/2) + atan(1/3). Use 76 terms and enclose with next term.
def angle(d):
    a=sum(Q((-1)**i,(2*i+1)*d**(2*i+1)) for i in range(76))
    return a,a+Q(1,153*d**153)
l,r=angle(2);a,b=angle(3)
scale=10**40
low=Q((4*(l+a)*scale).__floor__(),scale)
high=Q(ceil(4*(r+b)*scale),scale)
def chord(j):
    x=low*j/499
    lo=sum((-1)**i*x**(2*i+1)/factorial(2*i+1) for i in range(16))
    return lo,lo+x**33/factorial(33)+(high-low)*j/499
D=[chord(min(i,499-i)) for i in range(500)]
assert 2*D[128][0]>Q('1.44406110935205')*D[243][1]
assert 2*D[128][1]<Q('1.44406110935206')*D[243][0]
M=10**12
rows=['499 128 243 '+str(M)]
for j,(a,b) in enumerate(D):
    w=M if j in (128,371) else (M*a/D[128][1]).__floor__()
    lim=2*M-1 if j in (243,256) else max(0,ceil(2*M*b/D[243][0])-1)
    rows.append(f'{w} 0 {lim}')
with tempfile.TemporaryDirectory() as tmp:
    d=Path(tmp)
    (d/'table').write_text('\n'.join(rows)+'\n',encoding='ascii')
    with lzma.open(here/'499.proof.xz') as z,(d/'proof').open('wb') as f:shutil.copyfileobj(z,f)
    exe=d/('second.exe' if os.name=='nt' else 'second')
    subprocess.run([os.environ.get('CXX','g++'),'-std=c++17','-O3',here/'recheck.cpp','-o',exe],check=True)
    subprocess.run([exe,d/'table',d/'proof'],check=True)

