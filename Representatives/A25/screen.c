/* Exhaustion for a 3-coordinate constraint: all 4/5 free tail steps.
   All weight arithmetic is scaled by lcm(1,...,15). No floating point.
   leanc on Windows omits the standard C headers. The other branch uses C11. */
#ifdef NO_HEADERS
extern int printf(const char*,...);
extern int fflush(void*);
extern void qsort(void*,unsigned long long,unsigned long long,int(*)(const void*,const void*));
extern void abort(void);
#define assert(p) do{if(!(p))abort();}while(0)
#define stdout ((void*)0)
typedef unsigned char uint8_t;
typedef unsigned long long uint64_t;
#else
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#define assert(p) do{if(!(p))abort();}while(0)
#endif
#define FOR(i,n) for (int i=0;i<(n);i++)
enum {L=360360, M=15*L};
typedef long long ll;
typedef struct { uint64_t a,b;} Bits;
static inline Bits un(Bits a,Bits b){return (Bits){a.a|b.a,a.b|b.b};}
static inline int size(Bits a){return __builtin_popcountll(a.a)+__builtin_popcountll(a.b);}
static inline int diff(Bits a,Bits b){return __builtin_popcountll(a.a&~b.a)+__builtin_popcountll(a.b&~b.b);}
static uint8_t V[M+1],U[M+1],ID[M+1],seen[7*M+1];
int vals[150],nv,C[150],nc,T,steps[200],ns, m, copies, q, goal;
int a[8],s[64],zlist[5000],cnt;
ll stats[10];
typedef struct {Bits set;int cost,z,gain;} Item;
Item items[5000];
int compare(const void *x,const void *y){return ((Item*)y)->gain-((Item*)x)->gain;}
// Items are sorted by standalone gain. Non-positive marginal gains can
// be dropped since subsequent unions can only make those gains smaller.
int solve(int i,Bits got,int more,int need){
 if(need<=0)return 1;
 if(more==0)return 0;
 for(;i<cnt && items[i].gain*more>=need;i++){
  int g=diff(items[i].set,got)-items[i].cost;
  if(g<=0)continue;
  if(solve(i+1,un(got,items[i].set),more-1,need-g))return 1;
 }
 return 0;
}

// Recursively choose the first free winner among either side of each axis.
// Skip the already winning face. Count distinct valid totals on that face.
int dp[32][32];
int val(int z,int i){int x=z+s[i];return (x>=0&&x<=T&&V[x])?x:-1;}
int opt(int z,int fixed,int mask) {
 int *d=&dp[fixed][mask];
 if(*d>=0)return *d;
 if(!mask)return *d=val(z,fixed)>=0;
 int ans=0;
 for(int r=mask;r;r&=r-1){
  int bit=r&-r;
  FOR(b,2){
   int f=fixed+b*bit;int row[32],n=0;
   for(int i=mask^bit;;i=(i-1)&(mask^bit)){
    int v=val(z,f+i),hit=v>=0;
    FOR(j,n)if(row[j]==v)hit=0;
    if(hit)row[n++]=v;
    if(!i)break;
   }
   int t=n+opt(z,fixed+(1-b)*bit,mask^bit);
   if(t>ans)ans=t;
  }
 }
 return *d=ans;
}
// Besides the low-side winners, the high side can get non-core values
// at most once per distinct value. Charge the remaining slots as cost.
int upgrade(Item *it){
 int z=it->z,b=0;
 FOR(i,q)FOR(j,q)dp[i][j]=-1;
 int n=opt(z,0,q-1);
 FOR(i,q){
  int v=z+s[i];if(v<0||v>T||V[v]||!V[T-v])continue;
  int hit=1;FOR(j,i)if(s[j]==s[i])hit=0;
  b+=hit;
 }
 it->cost=q-n-b;assert(it->cost>=0);
 it->gain=size(it->set)-it->cost;
 return it->gain;
}
int improve(){
 FOR(i,cnt)upgrade(&items[i]);
 qsort(items,cnt,sizeof(Item),compare);
 if(!solve(0,(Bits){0,0},copies,goal))return 0;
 stats[3]++;
 return 1;
}
// First pass: |union of core hits| minus the number of holes.
// Second pass: recompute costs using the winner recursion above.
void check(void){
 stats[0]++;
 int nz=0;
 FOR(i,q) FOR(j,nc){
   int z=C[j]-s[i]; if(!seen[z+5*M]){seen[z+5*M]=1;zlist[nz++]=z;}
 }
 cnt=0;
 Bits all={0,0};
 FOR(j,nz){
  int z=zlist[j];seen[z+5*M]=0;
  int cost=0;
  Bits b={0,0};
  FOR(i,q){
    int p=z+s[i];
    if(p<0||p>T||!U[p]){cost++;continue;}
    int u=ID[p]-1;
    if(u>=0){
     if(u<64)b.a|=1ULL<<u;
     else b.b|=1ULL<<(u-64);
    }
  }
  if(size(b)>cost){
    items[cnt++]=(Item){b,cost,z,size(b)-cost};
    all=un(all,b);
  }
 }
 if(size(all)<goal)return;
 stats[1]++;
 qsort(items,cnt,sizeof(Item),compare);
 if(!solve(0,(Bits){0,0},copies,goal))return;
 stats[2]++;
 if(!improve())return;
 printf("tail %d %d",T,m); FOR(i,m)printf(" %d",a[i]); printf("\n");
}
void rec(int j,int start){
 if(j==m){check();return;}
 for(int i=start;i<ns;i++){
  int u=steps[i];
  a[j]=u;FOR(k,1<<j)s[(1<<j)+k]=s[k]+u;
  rec(j+1,i);
 }
}
// Absolute steps include zero. Any omitted rational step has no links
// or too few links from C to U (see the finite proof).
int main(void){
 V[0]=1;
 for(int i=1;i<=15;i++)for(int j=1;j<=15;j++)V[i*L/j]=1;
 FOR(i,M+1)if(V[i])vals[nv++]=i;
 assert(nv==144);
 FOR(l,nv){
  T=vals[l];nc=0;for(int i=0;i<=T;i++){U[i]=V[i]||V[T-i];ID[i]=0;if(V[i]&&V[T-i])C[nc++]=i,ID[i]=nc;}
  assert(nc<=73);if(nc<23)continue;
  ns=0;
  for(int u=0;u<=T;u++){
   int n=0;FOR(i,nc){int p=C[i];if((p>=u&&U[p-u])||(p+u<=T&&U[p+u]))n++;}
   if(n>=23){assert(ns<200);steps[ns++]=u;}
  }
  for(m=4;m<=5;m++){
   FOR(j,10)stats[j]=0;
   q=1<<m;copies=96/q;goal=23;
   rec(0,0);
   printf("stage %d %d %d %lld %lld %lld %lld\n",T,m,ns,stats[0],stats[1],stats[2],stats[3]);
   fflush(stdout);
  }
 }
 return 0;
}
