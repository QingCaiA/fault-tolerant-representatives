#include "base.c"
G v[12];
/* All goodN functions return 1 if the obstruction is still possible.
   Fix one single x, select all 3x3x3 double choices cyclically.
   a1,a2 and b1,b2 are the two pairings for the first two doubles.
   D tests a singleton and two doubles. The last condition tests the
   three doubles by intersections of the matched triples. */
int good4(G a,G b,G c,G d){
 G s[4]={a,b,c,d};
 FOR(i,4){
  G p=s[i],q=s[(i+1)%4],r=s[(i+2)%4],t=s[(i+3)%4];
  TR(j){U x=p.x[j];
    TR(k)TR(l){
     U y=q.x[k],z=q.x[(k+1)%3],e=r.x[l],f=r.x[(l+1)%3];
     U a1=y&e,a2=z&f,b1=y&f,b2=z&e;
     if((a1&&a2&&((a1|a2)&x))||(b1&&b2&&((b1|b2)&x)))continue;
     TR(m){
      U g=t.x[m],u=t.x[(m+1)%3];
      #define D(x,y,z,a,b) (((y&a)&&(z&b)&&(((y&a)|(z&b))&x))||((y&b)&&(z&a)&&(((y&b)|(z&a))&x)))
      if(!D(x,y,z,g,u)&&!D(x,e,f,g,u)&&
        !(((a1&g)&&(a2&u))||((a1&u)&&(a2&g))||
          ((b1&g)&&(b2&u))||((b1&u)&&(b2&g))))return 0;
      #undef D
     }
    }
  }
 }
 return 1;
}
/* Pair each of two rows with one of each of the other two doubles. */
int allhit(U x,U y,U b,U c,U e,U f){
 return ((x&b&e)&&(y&c&f))||((x&b&f)&&(y&c&e))||((x&c&e)&&(y&b&f))||((x&c&f)&&(y&b&e));
}
int good5(G a,G b,G c,G d,G e){
 TR(i)TR(j)TR(k){
  U x=a.x[i],y=a.x[(i+1)%3],p=b.x[j],q=b.x[(j+1)%3],r=c.x[k],s=c.x[(k+1)%3];
  if(allhit(x,y,p,q,r,s))continue;
  TR(l){U t=d.x[l],u=d.x[(l+1)%3];
   if(allhit(x,y,p,q,t,u)||allhit(x,y,r,s,t,u)||allhit(p,q,r,s,t,u))continue;
   TR(m){U w=e.x[m],z=e.x[(m+1)%3];
    if(!allhit(x,y,p,q,w,z)&&!allhit(x,y,r,s,w,z)&&!allhit(p,q,r,s,w,z)&&!allhit(x,y,t,u,w,z)&&!allhit(p,q,t,u,w,z)&&!allhit(r,s,t,u,w,z))return 0;
   }
  }
 }
 return 1;
}
/* Prefix is already checked. Test all new subsets only. */
int ok(int n,G c){
 for(int i=2;i<n;i++){
  if(!lim(v[i],c))return 0;
  FOR(j,i)if(!tri(v[i],v[j],c))return 0;
 }
 for(int i=2;i<n;i++)FOR(j,i)FOR(k,j)if(!good4(v[i],v[j],v[k],c))return 0;
 for(int i=3;i<n;i++)FOR(j,i)FOR(k,j)FOR(l,k)if(!good5(v[i],v[j],v[k],v[l],c))return 0;
 return 1;
}
U counts[10];
int list2[10][10000];
/* list2[n] is a sorted list of still possible projection indices.
   For each one, enumerate every old/new assignment outside the seed pool.
   The recursive list contains this index too (repetitions permitted).
   Discard an index only after all its assignments fail against the prefix.
   n rows of positions have point labels 0,...,last-1 in use. */
void dfs(int n,int size,int last){
 if(n==5){
   printf("FIVE %d",last);
   FOR(i,n)TR(j)printf(" %llu",v[i].x[j]);
   printf("\n");
 }
 if(n==6){printf("FOUND %d",id);FOR(i,n)TR(j)printf(" %llu",v[i].x[j]);printf("\n");exit(1);}
 int len=0;
 FOR(t,size){
  int a=list2[n][t]; G c=cand[a];
  int u=cnt(c.m&~(A.m|B.m));if(u>2)exit(4);
  int one=9+dist,lo=one;
  if(u>0)TR(j)c.x[j]&=A.m|B.m;
  int used=0;
  for(int i=lo;i<=(u?last:lo);i++)for(int j=lo;j<=(u>1?last+(i==last):lo);j++){
    if(u>1&&i==j)continue;
    G d=c;
    if(u){
     TR(k){
       if(cand[a].x[k]&(1ULL<<one))d.x[k]|=1ULL<<i;
       if(cand[a].x[k]&(2ULL<<one))d.x[k]|=1ULL<<j;
     }
     d.m=d.x[0]|d.x[1]|d.x[2];
    }
    if(!ok(n,d))continue;
    used=1;
    counts[n+1]++;
    v[n]=d;
    int l=last+(u>0&&i==last);l+=u>1&&j==l;
    list2[n+1][len]=a;
    dfs(n+1,len+1,l);
  }
  if(used)list2[n+1][len++]=a;
 }
}
int main(){
 A=(G){{7,56,448},511};
 while(scanf("%d%d%d%llu%llu%llu",&id,&dist,&rz,&B.x[0],&B.x[1],&B.x[2])==6){
 B.m=B.x[0]|B.x[1]|B.x[2];
 list();
 v[0]=A;v[1]=B;
 FOR(k,10)counts[k]=0;
 if(num>=10000)exit(5);
 FOR(i,num)list2[2][i]=i;
 dfs(2,num,9+dist);
 printf("%d %d %d %d %llu %llu %llu %llu\n",id,dist,rz,num,counts[3],counts[4],counts[5],counts[6]);
 }
 return 0;
}
