"""Small rational checks for applying the old integer separating certificate to a new input."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from bounds import secant_table,pi_interval,sin_interval,SCALE,require
from fractions import Fraction as Q
data=secant_table()
a,b=pi_interval()
H=[]
for i in range(250):
    l,r=sin_interval(a*i/499);H.append((l,r+(b-a)*i/499))
ew=min((h[0]*SCALE/H[128][1]-data[i][0],i)for i,h in enumerate(H)if i not in(0,128))
et=min((data[i][2]+1-2*SCALE*h[1]/H[243][0],i)for i,h in enumerate(H)if i not in(0,243))
require(ew[0]>Q(1,2000) and et[0]>Q(1,500) and H[128][0]>Q(7,10))
require(SCALE==10**12 and data[128][0]==SCALE and data[243][2]+1==2*SCALE)
require(all((i*256)%499!=384 for i in range(251)) and (251*256)%499==384)
require(3<a<b<4 and 128*a/499>Q(79,100) and 128*b/499<Q(81,100))
print('ACCEPT strict slack in weight and target tables, exact rational checks')
print('non-128 edge slack > 1/2000, minimizing span',ew[1])
print('non-243 target slack > 1/500, minimizing span',et[1])

