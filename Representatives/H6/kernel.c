typedef unsigned __int128 M;
typedef unsigned long long U;
typedef struct { M l,u; } I;
extern int printf(const char*,...);
extern int fflush(void*);
extern int atoi(const char*);
extern void exit(int);
#define CHECK(b) do{if(!(b)){printf("check failed line %d\n",__LINE__);exit(2);}}while(0)
#define MAX 2187
static I level[129][MAX];
static M neigh[MAX];
static int J[7],start,stride,lim;
static U configs,visited,nodes,fails,lab,nmax,refine,extra;
static U by[8],label[8],exceptions[8];
#include "data.h"
int pc(M x){return __builtin_popcountll((U)x)+__builtin_popcountll(x>>64);}
int solve(int d,int k){
  nodes++;
  CHECK(d<=PN);
  I *r=level[d],pool[28];int c=0;M gap=0,twice=0,three=0;
  for(int i=0;i<k;i++){
    M l=r[i].l,u=r[i].u;
    if(!l)continue;
    int p=0;
    for(;p<c;p++)if(!((pool[p].l&~u)|(l&~pool[p].u))){
        pool[p].l|=l;pool[p].u&=u;break;
    }
    if(p==c){M a=l^u;three|=twice&a;twice|=gap&a;gap|=a;pool[c++]=r[i];if(c>=28)break;}
  }
  if(c<28)return 1;
  if(three)gap=three;else if(twice)gap=twice;
  if(!gap)for(int i=0;i<k;i++)gap|=r[i].u^r[i].l;
  if(!gap)return 0;
  M pick=gap&-gap;
  I *w=level[d+1];int z=0;
  for(int i=0;i<k;i++)if(!((r[i].u^r[i].l)&pick))w[z++]=r[i];
  if(!solve(d+1,z))return 0;
  z=0;
  for(int i=0;i<k;i++)if(r[i].l&~pick)w[z++]=(I){r[i].l&~pick,r[i].u&~pick};
  return solve(d+1,z);
}
static unsigned short powers[MAX],upper[MAX];
static int constraint[7];
int verify(int refined){
  I r[MAX];int k=0,base=0;
  for(int i=0;i<MAX;i++){
    int g=powers[i];
    if(!i||us[i]!=us[i-1])base=k;
    if(g>=MAX)continue;
    if(refined){
      int j=0;
      for(;j<N;j++)if(constraint[j]>=0 && !pair[j][constraint[j]][i])break;
      if(j!=N)continue;
    }
    M l=neigh[g],v=neigh[upper[i]];
    CHECK(!(l&~v));
    int j=base;
    for(;j<k;j++)if(!(l&~r[j].l))break;
    if(j<k)continue;
    for(j=base;j<k;)if(!(r[j].l&~l))r[j]=r[--k];else j++;
    r[k++]=(I){l,v};
  }
  int bins[129]={0},tmp[MAX];
  for(int i=0;i<k;i++)bins[tmp[i]=pc(r[i].l^r[i].u)]++;
  for(int i=1;i<=PN;i++)bins[i]+=bins[i-1];
  I rr[MAX];
  for(int i=k-1;i>=0;i--)rr[--bins[tmp[i]]]=r[i];
  int size=0;
  I *a=level[0];
  for(int i=0;i<k;i++){
    M l=rr[i].l,u=rr[i].u;
    int j=0;
    for(;j<size;j++)if(!((l&~a[j].l)|(a[j].u&~u)))break;
    if(j==size)a[size++]=rr[i];
  }
  return solve(0,size);
}
int restore(int i){
  while(i<N&&(J[i]<10||J[i]>=14))i++;
  if(i==N){extra++;return verify(1);}
  for(int z=0;z<10;z++){
    constraint[i]=z;
    if(!restore(i+1))return 0;
  }
  constraint[i]=-1;
  return 1;
}
void check(int singles){
  U old=nodes;
  for(int u=0;u<MAX;u++)powers[u]=0,upper[u]=us[u];
  for(int i=0;i<N;i++){
    constraint[i]=-1;
    const unsigned short *ptr=put[i][J[i]];
    for(int u=0;u<MAX;u++)powers[u]+=ptr[u];
    if(J[i]>=14)for(int u=0;u<MAX;u++)upper[u]+=bump[i][u];
  }
  if(!verify(0)){
    refine++;
    exceptions[singles]++;
    int ok=restore(0);
    if(!ok)fails++;
    if(refine<=50||(!ok&&fails<=50)){
      printf(ok?"RESTORED":"UNRESOLVED");for(int j=0;j<N;j++)printf(" %d",J[j]);printf("\n");
      fflush(0);
    }
  }
  if(nodes-old>nmax)nmax=nodes-old;
}

void enumerate(int i){
 if(i<N){
   for(int v=0;v<B;v++){
    J[i]=v;
    int ok=1;
    for(int t=0;t<PERMS;t++){
      for(int j=0;j<=i;j++){
        int p=act[t][j];if(p>i)break;
        int x=val[t][j][J[p]];
        if(x<J[j]){ok=0;break;}
        if(x>J[j])break;
      }
      if(!ok)break;
    }
    if(ok)enumerate(i+1);
   }
   return;
 }
 int stabilizer=0;
 for(int t=0;t<PERMS;t++){
    int j=0;
    for(;j<N;j++)if(val[t][j][J[act[t][j]]]!=J[j])break;
    stabilizer+=j==N;
 }
 CHECK(stabilizer>0&&PERMS%stabilizer==0);
 if((configs++)%stride!=start)return;
 lab+=PERMS/stabilizer;
 int singles=0;
 for(int j=0;j<N;j++)singles+=J[j]>=14;
 by[singles]++;label[singles]+=PERMS/stabilizer;
 check(singles);visited++;
 if(visited%10000==0||visited==lim){
    printf("step %llu lab %llu nodes %llu max %llu fails %llu\n",visited,lab,nodes,nmax,fails);
    fflush(0);
 }
 if(visited==lim)exit(0);
}
int main(int argc,char**argv){
 CHECK(argc==4);
 start=atoi(argv[1]);stride=atoi(argv[2]);lim=atoi(argv[3]);
 CHECK(start>=0&&start<stride);
 for(int i=0;i<NS;i++)neigh[i]=((M)hi[i]<<64)+lo[i];
 printf("n=%d profiles=%d group=%d shard=%d/%d\n",N,PN,PERMS,start,stride);
 fflush(0);
 enumerate(0);
 for(int j=0;j<=N;j++)printf("singles=%d reps=%llu labelled=%llu restored_or_pending=%llu\n",j,by[j],label[j],exceptions[j]);
 printf("END reps=%llu checked=%llu labelled=%llu nodes=%llu max=%llu refine=%llu extra=%llu fails=%llu\n",configs,visited,lab,nodes,nmax,refine,extra,fails);
 return fails!=0;
}
