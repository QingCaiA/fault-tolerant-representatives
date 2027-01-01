/* Second exhaustion. No input files. Use every admissible overlap matrix
   modulo row and column names, keeping the two positions ordered.
   Choose a pair with largest pool distance. Grow the entire used pool. */
extern int printf(const char *, ...);
extern void exit(int);
typedef unsigned long long mask;
#define EACH(i,n) for(int i=0;i<(n);++i)
#define M(i) (1ULL<<(i))
#define PC __builtin_popcountll
#define FORBIT(i,x) for(mask i=(x);i;i&=i-1)
#define BIT(i) __builtin_ctzll(i)
typedef struct {mask a[3],un;} Menu;
static Menu G[6];
static int D;
static mask first;
static mask rows[6][27000];
static mask signature[6][3];
static int tag[6][54], plan[6], positions[5];
static mask passes[7],tested[7],pairs[10];

static void labels(int i){
 EACH(x,54)tag[i][x]=0;
 EACH(j,3)FORBIT(t,G[i].a[j])tag[i][BIT(t)]=1<<j;
}
static int dead(int k,int x,int y){
 int p=positions[k];
 return !(plan[k]&~(tag[p][x]|tag[p][y]));
}
/* k is the newest slot. It retains two rows.
   If three slots newly fail, the two bans must hit both of these rows. */
static int conflict(int k){
 Menu m=G[positions[k]];
 int a=plan[k]&1?0:1,b=plan[k]&4?2:1;
 FORBIT(i,m.a[a]) FORBIT(j,m.a[b]){
    int hits=0;
    EACH(l,k) if(dead(l,BIT(i),BIT(j))&& ++hits==2)return 1;
 }
 return 0;
}
static int fill(int k,int n){
 if(k==n)return 1;
 EACH(i,3){
  plan[k]=7^(1<<i);
  if((k<2||!conflict(k))&&fill(k+1,n))return 1;
 }
 return 0;
}
static int any4(int a,int b,int c,int d){
 positions[0]=a;positions[1]=b;positions[2]=c;positions[3]=d;
 EACH(j,4){
   int t=positions[0];positions[0]=positions[j];positions[j]=t;
   EACH(i,3){plan[0]=1<<i;if(fill(1,4))return 1;}
 }
 return 0;
}
static int any5(int a,int b,int c,int d,int e){
 positions[0]=a;positions[1]=b;positions[2]=c;positions[3]=d;positions[4]=e;
 return fill(0,5);
}
static int avoids(mask x,int i){
 return !(G[i].a[0]&x)+!(G[i].a[1]&x)+!(G[i].a[2]&x);
}
/* New row x considered before its private points are assigned.
   Try both singles, arbitrary two rows of the third position. */
static int rowOK(mask x,int n){
 EACH(i,n){
   if(PC(x&G[i].un)+D<3)return 0;
   EACH(j,3){
     mask y=G[i].a[j];
     if(x&y)continue;
     EACH(k,n)if(k!=i){
        if(avoids(y,k)>1||avoids(x,k)>1||avoids(x|y,k)>0)return 0;
     }
   }
 }
 return 1;
}
/* If y already has a disjoint partner, two new rows cannot both miss y. */
static int twoOK(mask u,int n){
 EACH(i,n){
   if(PC(u&G[i].un)+D<6)return 0;
   EACH(j,3){
     mask y=G[i].a[j];
     if(u&y)continue;
     EACH(k,n)if(k!=i&&avoids(y,k)>0)return 0;
   }
 }
 return 1;
}
static void store3(mask *v,mask a,mask b,mask c){
 mask t;
 if(a>b){t=a;a=b;b=t;} if(b>c){t=b;b=c;c=t;} if(a>b){t=a;a=b;b=t;}
 v[0]=a;v[1]=b;v[2]=c;
}
static int less(mask *a,mask *b){
 EACH(i,3)if(a[i]!=b[i])return a[i]<b[i];
 return 0;
}
static void grow(int n,int pool){
 passes[n]++;
 if(n==5){
   printf("FIVE %d",pool);
   EACH(i,n)EACH(j,3)printf(" %llu",G[i].a[j]);
   printf("\n");
 }
 if(n==6){
  printf("COUNTEREXAMPLE");EACH(i,n)EACH(j,3)printf(" %llu",G[i].a[j]);printf("\n");exit(2);
 }
 if(pool>45)exit(3);
 int nr=0;
 /* All subsets of at most three old points, in a fixed order. */
 for(int a=-1;a<pool;a++)for(int b=a;b<pool;b++)for(int c=b;c<pool;c++){
   if((a==b&&a>=0)||(b==c&&b>=0))continue;
   mask x=(a<0?0:M(a))|(b<0?0:M(b))|(c<0?0:M(c));
   if(rowOK(x,n)){if(nr>=27000)exit(4);rows[n][nr++]=x;}
 }
 mask *r=rows[n];
 EACH(i,nr)for(int j=i;j<nr;j++){
   if((r[i]&r[j])||!twoOK(r[i]|r[j],n))continue;
   for(int k=j;k<nr;k++){
    mask x=r[i]|r[j]|r[k];
    if(((r[i]|r[j])&r[k])||!twoOK(r[i]|r[k],n)||!twoOK(r[j]|r[k],n))continue;
    int ok=1;
    EACH(t,n)if(PC(x&G[t].un)+D<9)ok=0;
    if(!ok)continue;
    store3(signature[n],r[i]&first,r[j]&first,r[k]&first);
    if(n>2&&less(signature[n],signature[n-1]))continue;
    mask u[]={r[i],r[j],r[k]};int p=pool;
    EACH(t,3){
      mask v=u[t];
      while(PC(v)<3){v|=M(p);p++;}
      G[n].a[t]=v;
    }
    G[n].un=G[n].a[0]|G[n].a[1]|G[n].a[2];
    tested[n+1]++;
    labels(n);
    EACH(a,n)EACH(b,a)EACH(c,b)if(any4(n,a,b,c))goto reject;
    EACH(a,n)EACH(b,a)EACH(c,b)EACH(d,c)if(any5(n,a,b,c,d))goto reject;
    grow(n+1,p);
    reject:;
   }
 }
}
/* Enumerate the independent 4^9 matrices. Row and column permutations only. */
static int canonical(int t,int *q){
 EACH(i,3)EACH(j,3)if(i!=j)EACH(a,3)EACH(b,3)if(a!=b){
   int row[]={i,j,3-i-j},col[]={a,b,3-a-b},code=0;
   EACH(x,3)EACH(y,3)code=4*code+q[3*row[x]+col[y]];
   if(code<t)return 0;
 }
 return 1;
}
int main(void){
 G[0]=(Menu){{7,56,448},511};labels(0);
 EACH(t,262144){
   int q[9],m=t,k=0;
   for(int i=8;i>=0;i--){q[i]=m%4;m/=4;k+=q[i];}
   if(k>9)continue;
   int ok=1;
   EACH(i,3)if(q[3*i]+q[3*i+1]+q[3*i+2]>3||q[i]+q[3+i]+q[6+i]>3)ok=0;
   if(!ok||!canonical(t,q))continue;
   D=9-k;
   EACH(j,3)G[1].a[j]=0;
   EACH(i,3){
     int pos=3*i;
     EACH(j,3)EACH(x,q[3*i+j]){G[1].a[j]|=M(pos);pos++;}
   }
   int pos=9;
   EACH(j,3)while(PC(G[1].a[j])<3){G[1].a[j]|=M(pos);pos++;}
   if(pos!=9+D)exit(5);
   G[1].un=G[1].a[0]|G[1].a[1]|G[1].a[2];
   labels(1);first=G[0].un|G[1].un;
   pairs[D]++;
   EACH(i,7)passes[i]=tested[i]=0;
   grow(2,pos);
   printf("%d %d",t,D);
   for(int i=3;i<=6;i++)printf(" %llu %llu",tested[i],passes[i]);
   printf("\n");
 }
 printf("DONE");EACH(i,10)printf(" %llu",pairs[i]);printf("\n");
 return 0;
}
