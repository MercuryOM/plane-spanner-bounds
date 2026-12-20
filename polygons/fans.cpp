// Regular polygons only. The grid in realmode indexes closed intervals,
// not sample points. See the proof for the rounding step at n=350000.
#include <algorithm>
#include <iostream>
#include <vector>
#include <cstdint>
#include <cstdlib>
#include <fstream>
using namespace std;
using Z=int64_t;
const Z M=1000000,F=100000000, piLo=314159265,piHi=314159266;
int dn[M/2+1],up[M/2+1];
Z ceildiv(Z a,Z b){return (a+b-1)/b;}
void precompute(){
 for(Z k=0;k<=M/2;k++){
  Z x=piLo*k/M, y=ceildiv(piHi*k,M);
  Z l=x,r=y,tl=x,tr=y;
  // Summation through -x^19/19!, plus one positive term in upper.
  for(int j=1;j<=10;j++){
   Z den=2*j*(2*j+1);
   tl=(tl*x/F)*x/(F*den);
   tr=ceildiv(ceildiv(tr*y,F)*y,F*den);
   if(j&1){l-=tr;r-=tl;}else{if(j<10)l+=tl;r+=tr;}
  }
  dn[k]=max<Z>(l,0);
  up[k]=min<Z>(r,F);
 }
}
int n;Z target,calls;
bool realmode=false;
inline Z arc(int k){return ceildiv(piHi*k,n);}
inline Z D(int k){return up[ceildiv(M*k,n)];} // only arguments 0..n/2
inline Z low(int k){return dn[M*min(k,n-k)/n];}
struct Arm {
 int a,l,r,z;
 Z h,f,g,L,R,Zed,base;
 Arm(int a,int l,int r,int z):a(a),l(l),r(r),z(z){
   h=D(a-z); f=h+arc(z-r); g=f+D(r-l); L=D(l);R=D(r);Zed=D(z);base=D(a);
 }
};
struct Part{
 int i,j; Z outer,hub;
};
struct Piece{
 const Arm *arm;
 int type;
 int c,p;
 Part get(int i,int j)const{
    Z u,v;
    if(type==4){u=D(j);v=D(c-p)+arc(p-i);}
    else if(type==5){u=D(p)+arc(j-p);v=D(c-i);}
    else{
       const Arm &a=*arm;
       if(type==0){u=a.g+arc(a.l-i);v=D(j);}
       else if(type==1){u=a.f+D(a.r-i);v=min(a.L+arc(j-a.l),a.R+D(a.r-i));}
       else if(type==2){u=a.h+arc(a.z-i);v=D(j);}
       else {u=D(a.a-i);v=min(a.Zed+arc(j-a.z),a.base+D(a.a-i));}
       u=min(u,v+a.base);
    }
    return {i,j,u,v};
 }
};
struct Test{
 Piece x,y; bool both; Z extra;
 bool visit(const Part& a,const Part& b)const{
    calls++;
    int s=both?a.i+b.i:x.arm->a-a.j+b.i;
    int t=both?a.j+b.j:x.arm->a-a.i+b.j;
    // Use the perimeter for short arcs.
    if(5*t<=2*n || 5*s>=3*n)return true;
    Z w=both?min(a.hub+b.hub,a.outer+extra+b.outer):min(a.outer+b.outer,a.hub+extra+b.hub);
    if(M*w<=target*min(low(s),low(t)))return true;
    if(max(a.j-a.i,b.j-b.i)<=(int)realmode)return false;
    int inc=realmode?0:1;
    if(a.j-a.i>b.j-b.i){
        int k=(a.i+a.j)/2;
        return visit(x.get(a.i,k),b)&&visit(x.get(k+inc,a.j),b);
    }
    int k=(b.i+b.j)/2;
    return visit(a,y.get(b.i,k))&&visit(a,y.get(k+inc,b.j));
 }
};
bool valid(int a,int b,int p,int l,int r,int z,int L,int R,int Z){
 int c=n-a-b;
 if(min({a,b,c})<1||25*max({a,b,c})>11*n||p<0||p>c||l<0||l>r||r>z||z>a||L<0||L>R||R>Z||Z>b)return false;
 Arm x(a,l,r,z),y(b,L,R,Z);
 int X[]={0,l,r,z,a},Y[]={0,L,R,Z,b};
 for(int i=0;i<4;i++)for(int j=0;j<4;j++){
   Test ll={{&x,i,0,0},{&y,j,0,0},true,D(c)};
   if(!ll.visit(ll.x.get(X[i],X[i+1]),ll.y.get(Y[j],Y[j+1])))return false;
 }
 for(int side=0;side<2;side++){
   int m=side?c-p:p;
   int P[]={0,m,c};
   auto W=side?Y:X;
   for(int i=0;i<4;i++)for(int j=0;j<2;j++){
     Test ls={{side?&y:&x,i,0,0},{nullptr,4+j,c,m},false,D(side?a:b)};
     if(!ls.visit(ls.x.get(W[i],W[i+1]),ls.y.get(P[j],P[j+1])))return false;
   }
   if(a==b && p==c-p && l==L && r==R && z==Z)break;
 }
 return true;
}
int rnd(int k){return int((Z(n)*k+500000)/M);}


int main(int argc,char**argv){
 if(argc!=2)return 2;
 ifstream in(argv[1]);
 precompute();
 n=M;realmode=true;target=1446100;
 if(!valid(373600,373600,126400,120800,198650,320300,120800,198650,320300)){
    cerr<<"Continuous certificate rejected\n";return 1;
 }
 cout<<"Continuous profile ACCEPT at 1.446100, rectangles "<<calls<<endl;
 if(!in)return 2;
 int ex=0,num=0;
 if(!(in>>ex))return 2;
 calls=0;realmode=false;target=1446200;
 for(n=5;n<350000;n++){
   int a=rnd(373600),b=a,p=n/2-a;
   int l=rnd(120800),r=rnd(198650),z=rnd(320300),L=l,R=r,Z=z;
   if(ex==n){
      if(!(in>>a>>b>>p>>l>>r>>z>>L>>R>>Z))return 2;
      for(int i:{a,b,p,l,r,z,L,R,Z})if(i<0||i>n)return 2;
      if(!(in>>ex)){
        if(!in.eof())return 2;
        ex=350000;
      }
      num++;
   }
   if(!valid(a,b,p,l,r,z,L,R,Z)){cerr<<"FAIL n="<<n<<endl;return 1;}
   if(n%50000==0)cout<<"checked through n="<<n<<endl;
 }
 cout<<"Discrete ACCEPT for 5..349999 at 1.446200, exceptions "<<num
     <<", rectangles "<<calls<<endl;
 return 0;
}
