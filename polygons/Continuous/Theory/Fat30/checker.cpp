// Exact fixed-point interval proof, C++20. Read poly.txt as the only data.
// All branch choices are allowed to be heuristic. Only interval lower bounds,
// proved monotonicity and positive Hessian bounds can discharge a region.
#include "poly.hpp"
#include <iomanip>
#include <ctime>
using Box=array<I,5>;
using B3=array<I,3>;
const I unit=I::raw(0,UNIT),sgn=I::raw(-UNIT,UNIT),half=I::frac(1,2);
constexpr i64 bound(i64 n){return n*UNIT;}
const I angleRange=I::raw(-UNIT,3*UNIT);
ostream& operator<<(ostream& o,const Box& a){for(auto x:a)o<<" "<<x;return o;}
struct Data{
    I u,v,U,V,dx,dq,dp,H,d,e,X,Y,S,G,k,w,T,J;
    bool i,j,flip;
    // Five charts for u,v >= -1, u,v <= 3, (u+3)(v+3)>=12.
    Data(int chart,const Box& B){
        auto [p,r,y,s,t]=B;
        flip=chart==2||chart==4;
        if(chart==0){
            u=1+2*p;v=1+2*r;dx=dq=2;dp=0;i=j=false;
        }else{
            bool high=chart<=2;
            dx=high?I(2):I(4)-2*ROOT;
            I a=high?1+2*p:1-dx*(1-p);
            I b=high?I(1):a;
            I l=12*inv(a+3)-3;
            dq=meet(b-l,I::raw(0,4*UNIT));
            // Lower and upper limits are monotone in a separately.
            I small=meet(l+dq*r,meet((1-r)*l+r*b,I::raw(l.l,b.h)));
            dp=(high?I(0):r)-12*(1-r)*inv(sq(a+3));
            u=flip?small:a;v=flip?a:small;
            i=(!high||flip);j=(!high||!flip);
        }
        u=meet(u,angleRange);v=meet(v,angleRange);
        X=i?meet(u,sgn):I(1);Y=j?meet(v,sgn):I(1);
        U=root(3+sq(u));V=root(3+sq(v));
        auto diff=[](I x){
            // sqrt(3+x^2)-x decreases on the whole range.
            I a=x.low(),b=x.high();
            return I::raw((root(3+sq(b))-b).l,(root(3+sq(a))-a).h);
        };
        I a=diff(u),b=diff(v);H=a+b;
        w=meet(y*a-(1-y)*b,y*H-b);
        d=meet(y*H/V-1,sgn);e=meet((1-y)*H/U-1,sgn);
        S=s;k=t;G=k*S;
        J=v+k*u;
        T=root(3*sq(1-k)+sq(J));
    }
    I val()const{
        I B=(1-S)*evalf(X,2*S-1,d);
        I C=(1-G)*evalf(Y,2*G-1,e);
        return THREEHALF*T + (1-k)*w-J + V*B+k*U*C;
    }
};
struct Base{
    I b,bx,bs,bd;
    Base(I X,I S,I d,bool tight){
        I z=2*S-1;auto b0=lookup(X,z,d);if(tight)b0=fine(X,z,d,b0);
        b=(1-S)*b0.f;bx=(1-S)*b0.x;bs=2*(1-S)*b0.z-b0.f;bd=(1-S)*b0.d;
    }
};
struct Gradient{
    I coarse;Box g;
    Gradient(const Data& c,const Box& B,bool tight){
        const auto & [P,R,y,s,k]=B;
        Base f(c.X,s,c.d,tight),h(c.Y,c.G,c.e,tight);
        coarse=THREEHALF*c.T+(1-k)*c.w-c.J+c.V*f.b+k*c.U*h.b;
        if(coarse.l>=0)return;
        I r,t;
        if(c.T.l>0){
            I invT=inv(c.T);
            r=meet(THREEHALF*c.J*invT,I::raw(-THREEHALF.h,THREEHALF.h));
            t=meet(THREEHALF*3*(1-k)*invT,I::raw(0,(THREEHALF*ROOT).h));
        }else{
            r=I::raw(-THREEHALF.h,THREEHALF.h);
            t=I::raw(0,(THREEHALF*ROOT).h);
        }
        I ch=y*f.bd+k*(1-y)*h.bd;
        I U=k*(h.b-(1+c.e)*h.bd)+ch+(1-k)*y;
        I V=f.b-(1+c.d)*f.bd+ch-(1-k)*(1-y);
        I a=k*(r-1)-(1-k)*y-ch+(c.i?c.V*f.bx:I(0))+(c.u/c.U)*U;
        I b=(r-1)+(1-k)*(1-y)-ch+(c.j?k*c.U*h.bx:I(0))+(c.v/c.V)*V;
        if(c.flip)swap(a,b);
        g[0]=c.dx*(a+b*c.dp);
        g[1]=b*c.dq;
        g[2]=c.H*((1-k)+f.bd-k*h.bd);
        g[3]=c.V*f.bs+sq(k)*c.U*h.bs;
        g[4]=(r-1)*c.u-t-c.w+c.U*(h.b+c.G*h.bs);
    }
};
struct H3{
    I f;
    B3 g{};
    array<B3,3> H{};
    H3(I a=0,int i=-1):f(a){if(i>=0)g[i]=1;}
    H3 operator+(const H3& b)const{
        H3 c(f+b.f);
        for(int i=0;i<3;i++){
            c.g[i]=g[i]+b.g[i];
            for(int j=0;j<3;j++)c.H[i][j]=H[i][j]+b.H[i][j];
        }
        return c;
    }
    H3 operator*(const H3& b)const{
        H3 c(f*b.f);
        for(int i=0;i<3;i++){
            c.g[i]=g[i]*b.f+f*b.g[i];
            for(int j=0;j<3;j++)
                c.H[i][j]=H[i][j]*b.f+g[i]*b.g[j]+g[j]*b.g[i]+f*b.H[i][j];
        }
        return c;
    }
    H3 operator-()const{return *this*H3(-1);}
    H3 operator-(const H3& b)const{return *this+(-b);}
};
H3 sqrtjet(H3 a){
    H3 b(root(a.f));I p=inv(2*b.f);
    for(int i=0;i<3;i++)b.g[i]=p*a.g[i];
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)
        b.H[i][j]=p*(a.H[i][j]-2*b.g[i]*b.g[j]);
    return b;
}
H3 hessian(const Data& c,const Box& B){
    H3 y(B[2],0),s(B[3],1),k(B[4],2),g=s*k,one(1),two(2);
    H3 d=y*H3(c.H/c.V)-one,e=(one-y)*H3(c.H/c.U)-one;
    H3 w=y*H3(c.H)-H3(c.V-c.v),J=H3(c.v)+k*H3(c.u);
    H3 T=sqrtjet(H3(3)*(one-k)*(one-k)+J*J);
    H3 b=(one-s)*evalf(H3(c.X),two*s-one,d);
    H3 r=(one-g)*evalf(H3(c.Y),two*g-one,e);
    return H3(THREEHALF)*T+(one-k)*w-J+H3(c.V)*b+k*H3(c.U)*r;
}
bool positive(array<B3,3> h){
    for(int a=0;a<3;a++){
        if(h[a][a].l<=0)return false;
        for(int i=a+1;i<3;i++)for(int j=a+1;j<3;j++)
            h[i][j]=h[i][j]-h[i][a]*h[a][j]/h[a][a];
    }
    return true;
}


struct Check{
    int chart;
    i64 calls=0,nsplit=0,dom=0,coarse=0,center=0,local=0,failed=0;
    int maxlevel=0; i64 cap;
    explicit Check(int c,i64 budget=0):chart(c),cap(budget){}
    bool contact(Box B){
        if(chart==0)return false;
        bool spike=chart==1;
        for(int test=spike?0:1;test<2;test++){
            bool p0=(test==1&&chart<=2);
            I yi=chart==2||chart==4?inv(ROOT+1):ROOT/(ROOT+1);
            Box C={p0?I(0):I(1),I(0),test?yi:I(0),test?half:I(1),test?I(1):half};
            Box Z=B;
            bool close=true;
            for(int i=0;i<5;i++){Z[i].unite(C[i]);if(Z[i].width()>UNIT/50)close=false;}
            if(!close)continue;
            Data a(chart,Z);Gradient r(a,Z,true);
            if(r.coarse.l>0)continue; // cannot contain a zero unless it is exact
            const Box& g=r.g;
            if((p0?g[0].l<=0:g[0].h>=0)||g[1].l<=0)continue;
            Z[0]=C[0];Z[1]=C[1];
            if(test==0){
                if(g[2].l<=0||g[3].h>=0)continue;
                Z[2]=C[2];Z[3]=C[3];
            }
            Data a1(chart,Z);
            auto H=hessian(a1,Z);
            if(test==0?H.H[2][2].l>0:positive(H.H))return true;
        }
        return false;
    }
    bool visit(Box b,int depth=0){
        ++calls;
        if(cap>0&&calls>cap)return false;
        maxlevel=max(maxlevel,depth);
        bool tiny=true,near=true;
        for(auto a:b){
            if(a.width()>UNIT/60)tiny=false;
            if(a.width()>UNIT/240)near=false;
        }
        Data c(chart,b);
        Gradient g(c,b,tiny);
        if(g.coarse.l>0){coarse++;return true;}
        if(near&&contact(b)){local++;return true;}
        bool cut=false;
        Box a=b;
        for(int i=0;i<5;i++)if(a[i].width()){
            I p=g.g[i];
            if(p.l>0){a[i]=a[i].low();cut=true;}
            else if(p.h<0){a[i]=a[i].high();cut=true;}
        }
        if(cut){dom++;return visit(a,depth+1);}
        Box mid;I loss(0);
        double score=0;int k=-1;
        for(int i=0;i<5;i++){
            mid[i]=a[i].center();
            if(!a[i].width())continue;
            I p=g.g[i];loss=loss+(a[i]-mid[i])*p;
            double s=double(a[i].width())*(double(p.ab())+.0001*UNIT);
            if(s>score&&a[i].width()>=2){score=s;k=i;}
        }
        I value=Data(chart,mid).val();
        if(value.l+loss.l>0){center++;return true;}
        if(value.h<0||depth>195||k<0){
            failed++;
            cerr<<setprecision(14)<<"FAILED chart "<<chart<<" depth "<<depth<<" calls "<<calls<<" box"<<b<<endl;
            cerr<<"gradient"<<g.g<<" value "<<value<<" loss "<<loss<<" coarse "<<g.coarse<<endl;
            cerr<<"u v d e S G "<<c.u<<" "<<c.v<<" "<<c.d<<" "<<c.e<<" "<<c.S<<" "<<c.G<<endl;
            return false;
        }
        nsplit++;
        a[k].h=mid[k].h;
        if(!visit(a,depth+1))return false;
        b[k].l=mid[k].l;
        return visit(b,depth+1);
    }
    void stat(bool ok){
        cout<<"chart "<<chart<<" "<<(ok?"ACCEPT":failed?"FAIL":"LIMIT")<<" calls "<<calls<<" bifurcations "<<nsplit<<" monotone "<<dom<<" direct "<<coarse<<" centered "<<center<<" contacts "<<local<<" depth "<<maxlevel<<endl;
    }
};
int main(int argc,char**argv){
    if(argc<2)return 2;
    readf(argv[1]);build();
    i64 cap=argc>2?atoll(argv[2]):0;
    int ch=argc>3?atoi(argv[3]):-1;
    demand(ch>=-1&&ch<5&&cap>=0,"range");
    bool pass=true;
    for(int j=0;j<5;j++)if(ch<0||ch==j){
        Check s(j,cap);Box a={unit,unit,unit,unit,unit};
        bool ok=s.visit(a);
        s.stat(ok);
        pass&=ok;
    }
    if(pass&&ch<0)cout<<"ALL FIVE CLOSED"<<endl;
    return pass?0:1;
}
