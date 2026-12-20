// Independent replay of the supplied 499-point refutation.
// Compile with assertions enabled. The input chord file comes from bounds.py.
#ifdef NDEBUG
#error Assertions required
#endif
#include <cassert>
#include <algorithm>
#include <array>
#include <bitset>
#include <queue>
#include <fstream>
#include <iostream>
#include <tuple>
#include <set>
#include <memory>
#include <vector>
using namespace std;
using I=long long;
constexpr int N=499;
using Mat=array<bitset<N+1>,N+1>;
I w[N+1],budget[N+1],distances[3][N];
int v[4],roots=0,leaves=0;
ifstream f;
int take(){int x=f.get();int y=f.get();assert(x>=0&&y>=0);return x+256*y;}
int vertex(){int a=take();assert(a<=N);return a;}
int part(int x){
 for(int i=0;i<3;i++)if(v[i]<x&&x<v[i+1])return i;
 return -1;
}
void relax(const Mat& m){
 vector<pair<int,I>> adj[N];
 for(int x=0;x<N;x++)for(int y=x+1;y<=N;y++)if(m[x][y]){
  adj[x].emplace_back(y%N,w[y-x]);adj[y%N].emplace_back(x,w[y-x]);
 }
 for(int k=0;k<3;k++){
  auto& d=distances[k];fill(d,d+N,10000000000000LL);d[v[k]]=0;
  queue<int> q;q.push(v[k]);bitset<N> in;
  while(!q.empty()){
   int x=q.front();q.pop();in.reset(x);
   for(auto [y,c]:adj[x])if(d[y]>d[x]+c){
    d[y]=d[x]+c;
    if(!in[y]){in.set(y);q.push(y);}
   }
  }
  for(int x=0;x<N;x++)for(auto [y,c]:adj[x])assert(d[y]<=d[x]+c);
 }
}
I cut(int x,int y){
 assert(part(x)<0||part(x)!=part(y));I best=30000000000000LL;
 for(auto& d:distances)best=min(best,d[x%N]+d[y%N]);
 return best;
}
// For each viable cell store all possible third vertices. Propagate
// reachability by a queue instead of the original in-place sweeps.
bool prune(Mat& m){
 auto rows=make_unique<Mat>(),cols=make_unique<Mat>();
 for(int width=1;width<=N/2;width++)
  for(int i=0;i+width<=N;i++){
   int j=i+width;
   if(m[i][j]&&(width==1||((*rows)[i]&(*cols)[j]).any())){
    (*rows)[i].set(j);(*cols)[j].set(i);
   }
  }
 for(auto& row:m)row.reset();
 queue<pair<int,int>> q;
 auto push=[&](int x,int y){if(!m[x][y]){m[x].set(y);q.emplace(x,y);}};
 for(int s=0;s<3;s++){if(!(*rows)[v[s]][v[s+1]])return false;push(v[s],v[s+1]);}
 while(!q.empty()){
  auto [x,y]=q.front();q.pop();auto choices=(*rows)[x]&(*cols)[y];
  for(int k=x+1;k<y;k++)if(choices[k]){push(x,k);push(k,y);}
 }
 return true;
}
void replay(Mat& m,int depth){
 assert(depth<100);bool ready=false;
 while(true){
  int op=take();
  if(op==3){if(!prune(m)){++leaves;return;}ready=false;continue;}
  if(op==4){
   int u=vertex(),b=vertex();assert(u<b&&m[u][b]);
   int s=0;while(s<3&&u>=v[s+1])s++;assert(s<3&&b<=v[s+1]);
   int x=v[s],y=v[s+1];vector<int> ks;
   while(true){
    ks.clear();for(int j=x+1;j<y;j++)if(m[x][j]&&m[j][y])ks.push_back(j);
    if(x==u&&y==b)break;
    assert(ks.size()==1);int z=ks.front();
    if(z<=u)x=z;else{assert(z>=b);y=z;}
   }
   assert(ks.size()>1);
   int half=ks.size()/2;
   for(int h:{0,1}){
    auto out=make_unique<Mat>(m);
    for(int i=u;i<b;i++)for(int j=i+1;j<=b;j++)if(m[i][j]&&(i!=u||j!=b)){
     bool keep=false;
     for(int l=h?half:0;l<(h?int(ks.size()):half);l++)if(ks[l]<=i||ks[l]>=j){keep=true;break;}
     if(!keep)(*out)[i].reset(j);
    }
    replay(*out,depth+1);
   }
   return;
  }
  assert(op==1||op==2);if(!ready){relax(m);ready=true;}
  int u=-1,b=-1;if(op==2){u=vertex();b=vertex();assert(m[u][b]);}
  int x=vertex(),y=vertex();assert(x<N&&y<N&&x!=y);
  I target=budget[abs(y-x)];
  if(op==1){assert(cut(x,y)>target);++leaves;return;}
  assert(u<x&&x<b&&(y<u||y>b)&&y!=b%N);
  for(int a:{u,b})assert(w[abs(x-a)]+cut(a,y)>target);
  m[u].reset(b);
 }
}
int main(int argc,char** argv){
 assert(argc==3);ifstream tab(argv[1]);f.open(argv[2],ios::binary);
 int n,a,b;I scale;assert(tab>>n>>a>>b>>scale);assert(n==N&&a==128&&b==243&&scale==1000000000000LL);
 for(int i=0;i<=N;i++){I unused;assert(tab>>w[i]>>unused>>budget[i]);assert(0<=w[i]&&w[i]<=2*scale);}
 assert(take()==N);set<array<int,3>> todo;
 for(int i=1;i<250;i++)for(int j=1;j<250;j++){
  int k=N-i-j;if(k<=0||k>=250)continue;
  array<int,3> t{i,j,k};sort(t.rbegin(),t.rend());todo.insert(t);
 }
 while(!todo.empty()){
  int x=take(),y=take();array<int,3> t{x,y,N-x-y};assert(todo.erase(t)==1);++roots;
  v[0]=0;v[1]=x;v[2]=x+y;v[3]=N;
  auto mark=f.tellg();
  if(take()==0){
   int s=take(),u=take(),b=take();assert(s<3);rotate(t.begin(),t.begin()+s,t.end());
   assert(u>0&&u<t[0]&&b>0&&b<t[1]);
   assert(min(w[u]+w[b],w[t[0]-u]+w[t[1]-b]+w[t[2]])>budget[u+b]);++leaves;
  }else{
   f.seekg(mark);Mat m{};
   for(int i=0;i<N;i++)for(int j=i+1;j<=N;j++){
    bool ok=true;for(int p:v)if(i<p&&p<j)ok=false;
    if(ok)m[i].set(j);
   }
   replay(m,0);
  }
 }
 assert(take()==65535&&f.get()==EOF&&f.eof());
 cout<<"Independent replay accepted "<<roots<<" roots and "<<leaves<<" leaves\n";
}
