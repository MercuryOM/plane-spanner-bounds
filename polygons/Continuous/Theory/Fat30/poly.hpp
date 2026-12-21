#pragma once
#include "interval.hpp"
// Monomial coefficients of f(x,z,d). Odd powers of x include 1/sqrt(3).
constexpr int NX=3,NZ=5,ND=5;
using Poly=array<array<array<I,ND+1>,NZ+1>,NX+1>;
Poly CO;
void readf(const char *name){
    ifstream in(name);demand(in.good(),"coefficient file missing");
    i64 A=0;in>>A;demand(A==10000000,"scale");
    i64 w=0,b=0;
    for(int i=0;i<=NX;i++)for(int j=0;j<=NZ;j++)for(int k=0;k<=ND;k++){
        i64 v=0;in>>v;
        demand(in.good()&&v>=-100000000&&v<=100000000,"input coefficient");
        demand(v==0||((i+k)%2==1&&(j+k)%2==0),"symmetry");
        if(j==0&&k==0)w+=v;
        if(i==0&&j==1)b+=v*(1<<(ND-k))*(k%2?-1:1);
        CO[i][j][k]=I::frac(v,A);
        if(i%2)CO[i][j][k]=CO[i][j][k]/ROOT;
    }
    demand(w==-A&&b==-16*A,"two exact contacts");
    string junk;demand(!(in>>junk),"trailing coefficient data");
}
template<typename V>
inline V evalf(const V& x,const V& z,const V& d){
    // Exact parity of every monomial was checked on input.
    V a=x*x,b=z*z,c=d*d;
    auto U=[&](int i,int j,int k){return (V(CO[i][j][k+4])*c+V(CO[i][j][k+2]))*c+V(CO[i][j][k]);};
    auto T=[&](int i,int k){return (U(i,k+4,k)*b+U(i,k+2,k))*b+U(i,k,k);};
    return z*d*(T(2,1)*a+T(0,1))+x*(T(3,0)*a+T(1,0));
}
int choose(int a,int b){
    int n=1;for(int k=0;k<b;k++)n=n*(a-k)/(k+1);return n;
}
// Bernstein on [-1,1]^3. Conversion from an ordinary power basis.
int degree(int j){return j==0?NX:j==1?NZ:ND;}
I& at(Poly& f,int dir,int m,int j,int k){
    return dir==0?f[m][j][k]:dir==1?f[k][m][j]:f[j][k][m];
}
Poly bern(Poly f){
    for(int dir=0;dir<3;dir++){
        int a=degree(dir),b=degree((dir+1)%3),c=degree((dir+2)%3);
        I M[6][6]{};
        for(int i=0;i<=a;i++)for(int j=0;j<=a;j++){
            for(int l=0;l<=min(i,j);l++){
                int nom=choose(j,l)*choose(i,l)*(1<<l)*((j-l)%2?-1:1);
                M[i][j]=M[i][j]+I::frac(nom,choose(a,l));
            }
        }
        Poly g{};
        for(int j=0;j<=b;j++)for(int k=0;k<=c;k++)
            for(int i=0;i<=a;i++)for(int m=0;m<=a;m++){
                I &y=at(g,dir,i,j,k);y=y+M[i][m]*at(f,dir,m,j,k);
            }
        f=g;
    }
    return f;
}
void split(Poly& f,int dir,Poly& g,Poly& h){
    int a=degree(dir),b=degree((dir+1)%3),c=degree((dir+2)%3);
    I q[6];
    for(int j=0;j<=b;j++)for(int k=0;k<=c;k++){
        for(int i=0;i<=a;i++)q[i]=at(f,dir,i,j,k);
        for(int i=0;i<=a;i++){
            at(g,dir,i,j,k)=q[0];at(h,dir,a-i,j,k)=q[a-i];
            for(int m=0;m<a-i;m++)q[m]=halve(q[m],q[m+1]);
        }
    }
}
// Check monotonicity in x and the two label coefficients by exact polynomial signs.
int signcheck(Poly& f,int dep=0){
    bool valid=true;
    for(auto &i:f)for(auto &j:i)for(I k:j)valid&=k.l>0;
    if(valid)return 1;
    demand(dep<60,"shape sign unresolved");
    Poly a{},b{};split(f,dep%3,a,b);
    return signcheck(a,dep+1)+signcheck(b,dep+1);
}
void shape(){
    Poly U{};
    for(int i=0;i<=NX;i++)for(int j=0;j<=NZ;j++)for(int k=0;k<=ND;k++){
        auto q=CO[i][j][k];
        if(i)U[i-1][j][k]=-i*q;

    }
    U=bern(U);
    cout<<"strictly negative f_x, Bernstein leaves "<<signcheck(U)<<endl;
}
// Bounds of f and its first partials on an axis-parallel grid.
struct Bound{
    I f,x,z,d;
    void add(const Bound& b){f.unite(b.f);x.unite(b.x);z.unite(b.z);d.unite(b.d);}
};
#ifndef LEVEL
#define LEVEL 5
#endif
constexpr int N=1<<LEVEL,NT=2*N;
vector<Bound> tbl;
size_t shapeLeaves=0;
Bound gather(Poly& t,int level){
    Bound b;
    b.f=t[0][0][0];int g=1<<level;
    b.x=NX*g*(t[1][0][0]-t[0][0][0])/2;
    b.z=NZ*g*(t[0][1][0]-t[0][0][0])/2;
    b.d=ND*g*(t[0][0][1]-t[0][0][0])/2;
    for(int i=0;i<=NX;i++)for(int j=0;j<=NZ;j++)for(int k=0;k<=ND;k++){
        I p=t[i][j][k];b.f.unite(p);
        if(i)b.x.unite(NX*g*(p-t[i-1][j][k])/2);
        if(j)b.z.unite(NZ*g*(p-t[i][j-1][k])/2);
        if(k)b.d.unite(ND*g*(p-t[i][j][k-1])/2);
    }
    return b;
}
void dcheck(Poly& t,int l,int iz,Bound b){
    I z=I::raw(i64(iz)*(2*UNIT>>l)-UNIT,i64(iz+1)*(2*UNIT>>l)-UNIT);
    if(((1+z)*b.d).h<2*UNIT&&((1-z)*b.d).l>-2*UNIT){
        shapeLeaves++;return;
    }
    demand(l<16,"label weight sign unresolved");
    Poly a[2],c[2],e[2];
    split(t,0,a[0],a[1]);
    for(auto& u:a){
        split(u,1,c[0],c[1]);
        for(int i=0;i<2;i++){
            split(c[i],2,e[0],e[1]);
            for(auto& h:e)dcheck(h,l+1,2*iz+i,gather(h,l+1));
        }
    }
}
Bound& cell(int i,int j,int k){return tbl[(i*NT+j)*NT+k];}
void fillTable(Poly& f,int d,int x,int z,int y){
    if(d==3*LEVEL){
        auto b=gather(f,LEVEL);cell(x+N,z+N,y+N)=b;dcheck(f,LEVEL,z,b);return;
    }
    int k=d%3;
    Poly p,q;split(f,k,p,q);
    fillTable(p,d+1,k==0?2*x:x,k==1?2*z:z,k==2?2*y:y);
    fillTable(q,d+1,k==0?2*x+1:x,k==1?2*z+1:z,k==2?2*y+1:y);
}
void build(){
    shape();tbl.resize(NT*NT*NT);auto f=bern(CO);
    fillTable(f,0,0,0,0);
    for(int i=NT-1;i;i--)for(int j=NT-1;j;j--)for(int k=NT-1;k;k--){
        Bound& b=cell(i,j,k);
        if(i<N){b=cell(2*i,j,k);b.add(cell(2*i+1,j,k));}
        else if(j<N){b=cell(i,2*j,k);b.add(cell(i,2*j+1,k));}
        else if(k<N){b=cell(i,j,2*k);b.add(cell(i,j,2*k+1));}
    }
    cout<<"label coefficient leaves "<<shapeLeaves<<", grid "<<N<<", f range "<<cell(1,1,1).f<<endl;
}
pair<int,int> ids(I a){
    demand(a.l>=-UNIT&&a.h<=UNIT,"polynomial outside cube");
    i64 l=a.l+UNIT,h=a.h+UNIT;
    int i=min(N-1,int(l>>(SHIFT+1-LEVEL)))+N;
    int j=max(0,int((max<i64>(1,h)-1)>>(SHIFT+1-LEVEL)))+N;
    j=max(i,j);
    while(j-i>1){i/=2;j/=2;}
    return {i,j};
}
Bound lookup(I x,I z,I d){
    auto [i,u]=ids(x);auto [j,v]=ids(z);auto [k,w]=ids(d);
    Bound b=cell(i,j,k);
    for(int l=i;l<=u;l++)for(int m=j;m<=v;m++)for(int n=k;n<=w;n++)b.add(cell(l,m,n));
    return b;
}
// Fallback for small boxes to avoid resolving a near contact with coarse ranges.
struct Jet{
    I f,x,z,d;
    Jet(I f=0,I x=0,I z=0,I d=0):f(f),x(x),z(z),d(d){}
    Jet operator*(const Jet& b)const{return Jet(f*b.f,x*b.f+f*b.x,z*b.f+f*b.z,d*b.f+f*b.d);}
    Jet operator+(const Jet& b)const{return Jet(f+b.f,x+b.x,z+b.z,d+b.d);}
};
Bound fine(I x,I z,I d,Bound b){
    auto q=evalf(Jet(x,1),Jet(z,0,1),Jet(d,0,0,1));
    return {meet(q.f,b.f),meet(q.x,b.x),meet(q.z,b.z),meet(q.d,b.d)};
}
