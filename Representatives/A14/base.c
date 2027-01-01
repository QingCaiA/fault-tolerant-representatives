/* Candidate lists for five.c. No libc development headers are needed.
   The driver supplies valid 9+9-point seed pairs, one per line.
   Bits are point identities. A menu has three rows x and their union m. */
extern int printf(const char*,...);
extern int scanf(const char*,...);
extern void exit(int);
typedef unsigned long long U;
#define FOR(i,n) for(int i=0;i<(n);i++)
#define TR(i) FOR(i,3)
#define cnt __builtin_popcountll
typedef struct {U x[3],m;} G;
int rz,dist,id;
G A,B;
int num;
G cand[10000];
int miss(U x,G b){return !(x&b.x[0])+!(x&b.x[1])+!(x&b.x[2]);}
int z(G a,G b){return miss(a.x[0],b)+miss(a.x[1],b)+miss(a.x[2],b);}
int lim(G a,G b){
 int w=z(a,b);
 return w<rz||(w==rz&&cnt(a.m&b.m)>=9-dist);
}
/* Reject a two-singleton, one-double saving. A singleton x that misses
   some row of A cannot miss two rows of B, and conversely. Every row
   of B must meet the union of any disjoint singleton pair from X,A. */
int lone(U x,G a,G b){
 int ma=miss(x,a),mb=miss(x,b);
 if(ma&&mb&&(ma>1||mb>1))return 0;
 TR(i)if(!(x&a.x[i])){
   if(miss(x|a.x[i],b))return 0;
   if(miss(a.x[i],b)>1)return 0;
 }
 TR(i)if(!(x&b.x[i])&&miss(b.x[i],a)>1)return 0;
 return 1;
}
int tri(G a,G b,G c){
 TR(i)if(!lone(c.x[i],a,b))return 0;
 TR(i)if(!lone(a.x[i],b,c)||!lone(b.x[i],c,a))return 0;
 return 1;
}
/* Project onto A union B. For k exterior points, use the first k
   placeholders. We retain only a list index for each projection.
   The actual equalities outside A union B are filled in by dfs. */
void list(){
 U r[1300];int n=0;
 int p=9+dist;
 FOR(i,p+1)for(int j=i+1;j<=p+1;j++)for(int k=j+1;k<=p+2;k++){
   if((j>p&&i!=p)||(k>p&&j!=k-1))continue;
   U x=(1ULL<<i)|(1ULL<<j)|(1ULL<<k);
   if(n>=1300)exit(6);
   if(lone(x,A,B)&&miss(x,A)<=rz&&miss(x,B)<=rz)r[n++]=x&((1ULL<<p)-1);
 }
 num=0;
 FOR(i,n)for(int j=i;j<n;j++)if(!(r[i]&r[j]))for(int k=j;k<n;k++)if(!((r[i]|r[j])&r[k])){
   int u=p; G c={{r[i],r[j],r[k]},0};
   TR(d){int e=3-cnt(c.x[d]);c.x[d]|=((1ULL<<e)-1)<<u;u+=e;c.m|=c.x[d];}
   if(!lim(A,c)||!lim(B,c)||!tri(A,B,c))continue;
   if(num>=10000)exit(3);
   cand[num++]=c;
 }
}
