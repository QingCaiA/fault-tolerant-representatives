/* Test 141 on the all-positive branch. No comparison against saved answers.
   Zero subset is included as failure. All totals are integer multiples of 1/L. */
#ifdef NO_HEADERS
extern int printf(const char*,...);
extern int fflush(void*);
extern void abort(void);
#define assert(p) do{if(!(p))abort();}while(0)
#define stdout ((void*)0)
#else
#include <stdio.h>
#include <stdlib.h>
#define assert(p) do{if(!(p))abort();}while(0)
#endif
#define FOR(i,n) for(int i=0;i<(n);i++)
enum { L=360360, M=15*L, target=141, b=target-128 };
typedef unsigned long long U;
unsigned char V[M+1],W[M+1],Uset[M+1],ok[M+1];
int vals[145],core[145],ds[512],nv,nc,nd,T,s[128],dp[128];
long long total,passes;
int best;
typedef struct {U a,b0,c;} Mask;
static inline void add(Mask *m,int index) {
 if(!index)return;
 if(index<64)m->a|=1ULL<<index;
 else if(index<128)m->b0|=1ULL<<(index-64);
 else m->c|=1ULL<<(index-128);
}
static inline int size(Mask x){
 return __builtin_popcountll(x.a)+__builtin_popcountll(x.b0)+__builtin_popcountll(x.c);
}
// Exact optimal order of the remaining indices. All entries share s[].
int opt(int rem) {
 if(dp[rem])return dp[rem];
 int ans=0;
 for(int i=rem;i;i&=i-1){
  int u=i&-i, rest=rem^u;
  Mask g={0};
  for(int z=rest;;z=(z-1)&rest){
   add(&g,V[s[z|u]]);
   if(!z)break;
  }
  int cand=size(g)+opt(rest);
  if(cand>ans)ans=cand;
 }
 return dp[rem]=ans;
}
void test(void){
 total++;
 Mask hi={0};int low=0;
 FOR(i,128){
  low+=V[s[i]]!=0;
  add(&hi,W[s[i]]);
 }
 int h=size(hi);
 if(h+low<target)return;
 passes++;
 FOR(i,128)dp[i]=0;
 dp[0]=1;
 int ans=h+opt(127);
 if(ans>best)best=ans;
 if(ans>=target){
  printf("witness %d %d",ans,T-s[127]);
  FOR(i,7)printf(" %d",s[1<<i]);
  printf("\n");fflush(stdout);abort();
 }
}
// Unordered multiset of 7 positive weights summing to R. The last one
// is determined. Entries in ds are increasing, including the first index.
void enumerate(int k,int start,int R){
 if(k==6){
  if(ds[start]>R||!ok[R])return;
  FOR(j,64)s[64+j]=R+s[j];
  test();return;
 }
 for(int j=start;j<nd;j++){
  int x=ds[j];
  if(x*(7-k)>R)break;
  if(x+ds[nd-1]*(6-k)<R)continue;
  FOR(i,1<<k)s[(1<<k)+i]=s[i]+x;
  enumerate(k+1,j,R-x);
 }
}
int main(void){
 V[0]=1;
 for(int i=1;i<=15;i++)for(int j=1;j<=15;j++)V[i*L/j]=1;
 FOR(i,M+1)if(V[i]){vals[nv++]=i; V[i]=(unsigned char)nv;}
 assert(nv==144);
 for(int j=1;j<nv;j++){
  T=vals[j]; nc=0;
  for(int i=0;i<=j;i++)if(V[T-vals[i]])core[nc++]=vals[i];
  if(nc<b)continue;
  FOR(i,T+1){W[i]=V[T-i];Uset[i]=V[i]||W[i];}
  nd=0;int nfirst=0,first[512];
  for(int d=1;d<T;d++){
   int n=0,n1=0;
   FOR(i,nc){
    int c=core[i],p=(c+d<=T && Uset[c+d]);
    n1+=p;n+=p||(c>=d && Uset[c-d]);
   }
   if(n>=b){assert(nd<512);ds[nd++]=d;}
   if(n1>=b){assert(nfirst<512);first[nfirst++]=d;}
  }
  FOR(i,nd)ok[ds[i]]=1;
  total=passes=best=0;
  FOR(i,nfirst)enumerate(0,0,T-first[i]);
  printf("positive %d %d %d %d %lld %lld %d\n",T,nc,nd,nfirst,total,passes,best);
  fflush(stdout);
  FOR(i,nd)ok[ds[i]]=0;
 }
 return 0;
}
