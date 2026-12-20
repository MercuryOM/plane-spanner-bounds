#include <algorithm>
#include <iostream>
#include <fstream>
#include <vector>
#include <cmath>
#include <cstring>
#include <ctime>
#include <cstdlib>
using namespace std;
constexpr int N=1505;
using I=long long;
ofstream trace;
void put(int x){
 if(x<0 || x>=65536)abort();
 trace.put(char(x&255));trace.put(char(x>>8));
}
int off;
long long witnesses=0;

I D[N],L[N],H[N][N],U[N],V[N]; 
bool can[N][N],reach[N][N];
int n,p[4],count0,nodes,limit=1;
int totalrounds=0;
short lo[N][N],hi[N][N];
// Initial central obstruction involving the first and second sides
bool first(int a,int b,int c){
 for(int l=0;l<=a;l++){
   int i=(a+1)/2+((l&1)?-(l+1)/2:l/2);
   if(i<1||i>=a)continue;
   int x=a-i;
   for(int j=1;j<b;j++){
     if(D[i]+D[j]>L[i+j] && D[x]+D[c]+D[b-j]>L[i+j]){put(0);put(off);put(i);put(j);return true;}
   }
 }
 return false;
}
void init(int a,int b,int c){
 p[0]=0;p[1]=a;p[2]=a+b;p[3]=n;
 for(int s=0;s<3;s++)for(int i=p[s];i<p[s+1];i++)
    memset(can[i]+i+1,1,p[s+1]-i);
}
bool refine(){
 for(int rounds=0;;rounds++){
   totalrounds++;
   for(int s=0;s<3;s++){
     int a=p[s],b=p[s+1];

     for(int x=a;x<=b;x++){U[x]=10000000000000LL;V[x]=10000000000000LL;}
     U[a]=V[b]=0;
     bool changed=true;
     while(changed){
       changed=false;
       for(int u=a;u<b;u++)for(int v=u+1;v<=b;v++)if(can[u][v]){
          if(U[v]>U[u]+D[v-u])U[v]=U[u]+D[v-u],changed=true;
          if(V[v]>V[u]+D[v-u])V[v]=V[u]+D[v-u],changed=true;
       }
       for(int v=b;v>a;v--)for(int u=v-1;u>=a;u--)if(can[u][v]){
          if(U[u]>U[v]+D[v-u])U[u]=U[v]+D[v-u],changed=true;
          if(V[u]>V[v]+D[v-u])V[u]=V[v]+D[v-u],changed=true;
       }
     }
   }
   // U and V at shared vertices are overwritten. Only open gaps use both here.
   for(int s=0;s<3;s++){
     int a=p[s],b=p[s+1],c=p[(s+1)%3+1],d=p[(s+2)%3+1]-p[(s+2)%3];
     int z=p[(s+1)%3]; 
     for(int x=a;x<=b;x++)for(int y=z;y<=c;y++){
       I xb=x==a?D[b-a]:(x==b?0:V[x]),xa=x==a?0:(x==b?D[b-a]:U[x]);
       I yb=y==z?0:(y==c?D[c-z]:U[y]),yc=y==z?D[c-z]:(y==c?0:V[y]);
       I h=min(xb+yb,xa+D[d]+yc);
       if(h>L[abs(x-y)]){put(1);put(x%n);put(y%n);return false;}
       H[x][y]=H[y][x]=h;
       if(!y)H[n][x]=H[x][n]=h;
       if(y==n)H[0][x]=H[x][0]=h;
       if(!x)H[n][y]=H[y][n]=h;
       if(x==n)H[0][y]=H[y][0]=h;
     }
   }
   int del=0;
   for(int s=0;s<3;s++){
     int a=p[s],b=p[s+1],m=b-a;
     if(m<3)continue;
     int size=n-m-1;
     for(int u=a;u<=b;u++){
       for(int k=0;k<size;k++){
         int y=b+1+k;if(y>=n)y-=n;
         I cost=H[u][y];
         int i=u,j=b+1;
         if(cost+D[b-u]<=L[abs(y-b)])i=b;
         else while(i+1<j){
           int x=(i+j)/2;
           if(cost+D[x-u]>L[abs(y-x)])j=x;else i=x;
         }
         lo[u][k]=i+1;
         i=a-1;j=u;
         if(cost+D[u-a]<=L[abs(y-a)])j=a;
         else while(i+1<j){
           int x=(i+j)/2;
           if(cost+D[u-x]>L[abs(y-x)])i=x;else j=x;
         }
         hi[u][k]=j-1;
       }
     }
     for(int d=2;d<=m;d++)for(int u=a,v=u+d;v<=b;u++,v++){
       if(!can[u][v])continue;
       bool possible=false;
       for(int k=u+1;k<v;k++)if(can[u][k]&&can[k][v]){possible=true;break;}
       if(possible){
          int good=1;
          for(int k=0;k<size;k++)good&=lo[u][k]>hi[v][k];
          if(!good)for(int k=0;k<size;k++)if(lo[u][k]<=hi[v][k]){
            int x=lo[u][k],y=b+1+k;if(y>=n)y-=n;
            if(u<x&&x<v&&H[u][y]+D[x-u]>L[abs(y-x)]&&H[v][y]+D[v-x]>L[abs(y-x)]){witnesses++;put(2);put(u);put(v);put(x);put(y);possible=false;break;}
          }
       }
       if(!possible){del++;can[u][v]=0;}
     }
     if(!can[a][b]){put(3);return false;}
     for(int i=a;i<b;i++)memset(reach[i]+i+1,0,b-i);
     reach[a][b]=1;
     for(int d=m;d>=2;d--)for(int u=a,v=u+d;v<=b;u++,v++){
       if(!can[u][v])continue;
       if(!reach[u][v]){del++;can[u][v]=false;continue;}
       for(int k=u+1;k<v;k++)if(can[u][k]&&can[k][v])reach[u][k]=reach[k][v]=1;
     }
   }
   if(!del)return true;
   put(3);
 }
}
bool go(int depth=0){
  nodes++;if(!refine())return false;
  if(nodes>=limit)return true;
  int u0=0,v0=0,M=0;
  for(int s=0;s<3;s++){
    vector<pair<int,int>> work={{p[s],p[s+1]}};
    while(work.size()){
     auto [u,v]=work.back();work.pop_back();
     if(v-u<=max(2,M))continue;
     int f=0,k0=0;
     for(int k=u+1;k<v;k++)if(can[u][k]&&can[k][v]){f++;k0=k;if(f>1)break;}
     if(f>1){M=v-u;u0=u;v0=v;}else if(f==1){work.emplace_back(u,k0);work.emplace_back(k0,v);}else abort();
   }
  }
  if(!M)return true;
  int u=u0,v=v0;
  vector<pair<int,int>> cache;
  for(int s=0;s<3;s++)for(int i=p[s];i<p[s+1];i++)for(int j=i+1;j<=p[s+1];j++)if(can[i][j])cache.emplace_back(i,j);

  vector<int> spl;
  for(int k=u+1;k<v;k++)if(can[u][k]&&can[k][v])spl.push_back(k);
  put(4);put(u);put(v);
  for(int which=0;which<2;which++){
    int l=which?spl[spl.size()/2]:spl.front(),r=which?spl.back():spl[spl.size()/2-1];
    for(int i=u;i<l;i++)for(int j=r+1;j<=v;j++)if(i>u||j<v)can[i][j]=0;
    if(go(depth+1))return true;
    for(auto [i,j]:cache)can[i][j]=true;
  }
  return false;
}

// Reads the certified table produced by bounds.py. The independent checker
// has no dependency on this search code, its branch heuristic or its caches.
int main(int argc,char**argv){
 if(argc<3)return 2;
 ifstream tab(argv[1]);
 trace.open(argv[2],ios::binary);
 I num,den,scale,up;
 if(!(tab>>n>>num>>den>>scale)||n<4||n>1500||scale!=1000000000000LL)return 2;
 for(int i=0;i<=n;i++)if(!(tab>>D[i]>>up>>L[i]))return 2;
 put(n);
 limit=argc>3?atoi(argv[3]):50000;
 int roots=0,total=0,largest=0;
 for(int a=(n+2)/3;a<=n/2;a++)for(int b=(n-a+1)/2;b<=a;b++){
    int c=n-a-b;if(c<1||c>b)continue;
    roots++;
    put(a);put(b);
    off=0;
    if(first(a,b,c)) {count0++;continue;}
    off=1;
    if(first(b,c,a)) {count0++;continue;}
    off=2;
    if(first(c,a,b)) {count0++;continue;}
    init(a,b,c);nodes=0;
    if(go()){
      cerr<<"No proof at "<<a<<" "<<b<<" "<<c<<" after "<<nodes<<" calls\n";
      return 1;
    }
    total+=nodes;largest=max(largest,nodes);
    if(nodes>1)cout<<"Split root "<<a<<" "<<b<<" "<<c<<", calls "<<nodes<<endl;
 }
 put(65535);
 trace.close();
 if(!trace)return 2;
 cout<<"Producer: roots "<<roots<<", direct "<<count0<<", recursive calls "<<total
     <<", max calls "<<largest<<", rounds "<<totalrounds<<", witnesses "<<witnesses<<endl;
}
