// Offline derivation of transfer identities, separate from the constructor.
// Reads the branching signature and a sequence of symbolic pendant parities.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <cstdlib>
#include <string>
#include <vector>
using namespace std;
constexpr int N=16;
int D,H,T,P[N],nums[N];
int parentBack[N];
string shape;
char digit(int k) {return "0123456789abcdef"[k];}
bool boundary_case = false, centered = false, reduced = false, loose_end = false;
struct Frame {
  array<int8_t,N> pos;
  int left, small;
};
vector<Frame> bank;
int val[N];
// Enumerate ranked cores whose small differences are separated by a cut.
// Permute only the quotas of symmetric siblings in vary().
void generate(int i, int avail, int diffs) {
  if(i==T) {
    for(int c=1;c<T;c++){
      int low=0,high=T;
      for(int j=1;j<T;j++){
        int x=val[j],y=val[P[j]],d=abs(x-y);
        if ((x<c)==(y<c)) low=max(low,d);
        else high=min(high,d);
      }
      if(low>=high || (c-1-low<0 && c+low-T>=0))continue;
      Frame t={};t.left=c;t.small=low;
      for(int j=0;j<T;j++) t.pos[j]=val[j]<c?val[j]:val[j]-T;
      bank.push_back(t);
    }
    return;
  }
  for(int a=avail;a;a&=a-1) {
    int v=__builtin_ctz(a);
    if(i==0 && (centered ? v!=0 : v*2>T-1))continue;
    if(parentBack[i]>=0 && val[parentBack[i]]>v)continue;
    if(!i) {val[0]=v;generate(1,avail^(1<<v),diffs);continue;}
    int w=abs(v-val[P[i]]);
    if(diffs>>w&1)continue;
    val[i]=v;generate(i+1,avail^(1<<v),diffs|(1<<w));
  }
}
int a[N],quota[N],path[3*N],plen;
int perms[N],family[N];
string src,res;
// Offline only. Enumerate walks that pay minimum displacements on non-final
// visits. A quota of zero may still serve as a turn after leaf reservation.
bool trace(int prev,int x,int mask,int depth,bool bounced){
   if(depth>=3*N) return false;
   path[depth]=x;
   int rest=mask^(1<<x);
   if(!rest){plen=depth+1;return true;}
   for(int available=rest;available;available&=available-1){
     int y=__builtin_ctz(available);
     if((a[x]<0)==(a[y]<0))continue;
     int cost=abs(a[y]-prev);
     if(cost>quota[x] || (bounced && !cost))continue;
     if((quota[x]-cost)%2==0 && trace(a[x],y,rest,depth+1,false))return true;
     if(cost<quota[x]){
       quota[x]-=cost;
       bool ok=trace(a[x],y,mask,depth+1,cost==0);
       quota[x]+=cost;
       if(ok)return true;
     }
   }
   return false;
}
bool test(int extra,int exEnd) {
  int any=0;
  for(int i=0;i<H;i++) {
    quota[i]=src[perms[i]]-'0';
    if(quota[i])any|=1<<i;
    if(i==extra && --quota[i]<0)return false;
    if(i==extra && boundary_case && !quota[i]) any^=1<<i;
  }
  for(auto &v:bank) {
    auto p=v.pos;
    int start[2]={-1,-1};
    int lo=v.left-1-v.small,hi=v.left+v.small-T;
    int f=-1;
    for(int i=0;i<H;i++) {
      a[i]=p[i];
      if(a[i]==lo && lo>=0)start[0]=i;
      if(a[i]==hi && hi<0)start[1]=i;
      if(exEnd && a[i]==(exEnd==1?0:-1))f=i;
    }
    if(exEnd && (f<0 || !(any>>f&1)))continue;
    int m=exEnd?any^(1<<f):any;
    for(int k=0;k<2;k++) {
      int x=start[k];
      if(x<0 || !(m>>x&1))continue;
      if(trace(k?lo:hi,x,m,0,false)){
        string rows(T,'?');
        for(int i=0;i<T;i++)rows[i<H?perms[i]:i]=digit(p[i]<0?p[i]+T:p[i]);
        res=string(1,digit(v.left))+rows+":"+string(1,extra<0?'-':digit(perms[extra]))+string(1,f<0?'-':digit(perms[f]))+":";
        for(int i=0;i<plen;i++)res+=digit(perms[path[i]]);
        return true;
      }
    }
  }
  return false;
}
bool vary(int i,int extra,int free,int used){
  if(i==H)return test(extra,free);
  if(i<=D && nums[i]!=0){perms[i]=i;return vary(i+1,extra,free,used);}
  if(i==0){perms[i]=0;return vary(1,extra,free,1);}
  int tried=0;
  for(int j=1;j<H;j++){
    if(family[j]!=family[i] || (used>>j&1))continue;
    int w=src[j]-'0'; if(tried>>w&1)continue;
    tried|=1<<w;
    perms[i]=j;
    if(vary(i+1,extra,free,used|(1<<j)))return true;
  }
  return false;
}
void fill(int extra) {
  T=H+(extra>=0);
  if(extra>=0)P[H]=extra;
  for(int i=0;i<T;i++) {
    parentBack[i]=-1;
    if(i<H && extra!=i && (i>D || (i>0 && nums[i]==0))){
      for(int j=1;j<i;j++)if(family[j]==family[i] && j!=extra)parentBack[i]=j;
    }
  }
  // For the high-order compact cases a sufficient subset of frames
  // has the long branch roots in order within each group of equal arity.
  if(reduced && H>=14) for(int i=2;i<=D;i++)
    if((!loose_end || i<D) && nums[i] && nums[i]==nums[i-1])parentBack[i]=i-1;
  bank.clear();generate(0,(1<<T)-1,0);
}
int main(int argc, char** argv){
  // Only for the small side of a split, where the frozen demand is exactly 1.
  boundary_case = argc==2 && string(argv[1])=="fixed";

  centered = argc==2 && string(argv[1])=="center";
  bool compact = argc==2 && string(argv[1]).rfind("compact",0)==0;
  reduced = compact;
  loose_end = compact && string(argv[1])=="compactloose";
  if(compact) boundary_case = string(argv[1]).find("fixed")!=string::npos;
  cin>>shape;D=shape.size(); H=1+D;
  if(D<2 || D>(compact?9:8)) return 2;
  for(char c : shape) if(c<'0' || c>'8') return 2;
  int bound=H;
  for(char c : shape) bound+=c-'0';
  if(bound<5 || bound>(compact?15:14)) return 2;
  // The additional finite proof uses longer skeletons only on these shapes.
  if(!compact && bound==14 && shape!="111112") return 2;
  if(!compact && bound>=12 && (shape.find('0')!=string::npos || bound-D-1>8)) return 2;
  family[0]=0;
  for(int j=1;j<=D;j++){
    nums[j]=shape[j-1]-'0';
    family[j]=nums[j]?N+j:0;
    for(int i=0;i<nums[j];i++){P[H]=j;family[H]=j;H++;}
  }
  vector<string> waiting;
  while(cin>>src) {
    if(int(src.size())!=H || src.find_first_not_of("0123")!=string::npos) return 2;
    waiting.push_back(src);
  }
  int total=waiting.size();
  for(int extra=-1;extra<H && waiting.size();extra++){
    // At a vertex with exchangeable terminal siblings only one reserve
    // position is necessary; its parity can vary in the permutation.
    if(extra>1 && family[extra]==family[extra-1])continue;
    fill(extra);
    vector<string> nxt;
    for(auto &q:waiting) {
       src=q;res="";
       for(int k=0;k<=(centered?1:2);k++)if(vary(0,extra,k,0))break;
       if(res.size())cout<<shape<<"."<<q<<" "<<res<<"\n";
       else nxt.push_back(q);
    }
    cerr<<shape<<" "<<total<<" "<<extra<<" "<<bank.size()<<" "<<nxt.size()<<"\n";
    waiting.swap(nxt);
  }
  for(auto &q:waiting)cerr<<"FAIL "<<shape<<"."<<q<<"\n";
}
