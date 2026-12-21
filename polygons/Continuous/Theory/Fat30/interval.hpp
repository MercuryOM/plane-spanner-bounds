#pragma once
#include <array>
#include <vector>
#include <cmath>
#include <cstring>
#include <fstream>
#include <iostream>
#include <utility>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <limits>
using namespace std;
using i64=int64_t;
using i128=__int128_t;
constexpr int SHIFT=39;
constexpr i64 UNIT=i64(1)<<SHIFT;
inline void demand(bool c,const char *message){
    if(!c){ cerr<<"CHECK FAILED: "<<message<<endl; abort(); }
}
inline i64 narrow(i128 v){
    // In particular every pair of these values can be added in int64.
    demand(-(i128(1)<<61)<v&&v<(i128(1)<<61),"fixed-point range");
    return (i64)v;
}
inline i128 fl(i128 v,i128 d){return v/d-(v<0 && v%d!=0);}
inline i128 ceilq(i128 v,i128 d){return v/d+(v>0 && v%d!=0);}
inline i64 mullo(i128 v){return narrow(v>>SHIFT);}
inline i64 mulhi(i128 v){return narrow((v+UNIT-1)>>SHIFT);}
struct I{
    i64 l=0,h=0;
    I()=default;
    I(int a):l(narrow(i128(a)*UNIT)),h(l){}
    static I raw(i64 a,i64 b){
        demand(a<=b,"inverted interval");
        I x;x.l=a;x.h=b;return x;
    }
    static I dot(i64 a){return raw(a,a);}
    static I frac(i64 a,i64 b){
        demand(b>0,"nonpositive denominator");
        return raw(narrow(fl(i128(a)*UNIT,b)),narrow(ceilq(i128(a)*UNIT,b)));
    }
    i64 mid()const{return (l+h)>>1;}
    i64 width()const{return h-l;}
    i64 ab()const{return max(h,-l);}
    double value()const{return (l+h)/(2.*UNIT);}
    I operator-()const{return raw(-h,-l);}
    I low()const{return dot(l);}
    I high()const{return dot(h);}
    I center()const{return dot(mid());}
    void unite(I a){l=min(l,a.l);h=max(h,a.h);}
};
ostream& operator<<(ostream& s,I a){return s<<"["<<double(a.l)/UNIT<<","<<double(a.h)/UNIT<<"]";}
inline I operator+(I a,I b){return I::raw(narrow(a.l+b.l),narrow(a.h+b.h));}
inline I operator-(I a,I b){return I::raw(narrow(a.l-b.h),narrow(a.h-b.l));}
inline I operator*(I a,I b){
    i128 p=i128(a.l)*b.l,q=i128(a.l)*b.h,r=i128(a.h)*b.l,s=i128(a.h)*b.h;
    return I::raw(mullo(min(min(p,q),min(r,s))),mulhi(max(max(p,q),max(r,s))));
}
inline I operator*(I a,int m){
    i64 u=narrow(i128(a.l)*m),v=narrow(i128(a.h)*m);
    return I::raw(min(u,v),max(u,v));
}
inline I operator*(int m,I a){return a*m;}
inline I operator/(I a,int d){
    demand(d>0,"positive division required");
    return I::raw(narrow(fl(a.l,d)),narrow(ceilq(a.h,d)));
}
inline I inv(I a){
    demand(a.l>0,"nonpositive interval denominator");
    constexpr i128 u=i128(UNIT)*UNIT;
    return I::raw(narrow(u/a.h),narrow((u+a.l-1)/a.l));
}
inline I operator/(I a,I b){return a*inv(b);}
inline I sq(I a){
    i64 x=max<i64>(0,max(a.l,-a.h)),y=a.ab();
    return I::raw(mullo(i128(x)*x),mulhi(i128(y)*y));
}
inline i64 rt(i64 a){
    demand(a>=0,"negative root");
    i128 A=i128(a)*UNIT;
    i64 b=(i64)sqrt((double)A);
    demand(b>=0&&b<(i64(1)<<55),"bad root guess");
    while(i128(b)*b>A)--b;
    while(i128(b+1)*(b+1)<=A)++b;
    return b;
}
inline I root(I a){
    i64 lo=rt(a.l),hi=rt(a.h);
    if(i128(hi)*hi!=i128(a.h)*UNIT)hi++;
    return I::raw(lo,hi);
}
inline I meet(I a,I b){return I::raw(max(a.l,b.l),min(a.h,b.h));}
inline I halve(I a,I b){return I::raw((a.l+b.l)>>1,(a.h+b.h+1)>>1);}
inline I powi(I a,int n){
    I b(1);for(;n>0;--n)b=b*a;return b;
}
const I ROOT=root(I(3)),THREEHALF=I::frac(3,2);

