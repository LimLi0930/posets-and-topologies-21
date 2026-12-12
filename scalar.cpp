// Scalar implementation for GCC with __uint128_t. Optional BMI2.
#include<bits/stdc++.h>
#if defined(__BMI2__)
#include <immintrin.h>
#else
static inline unsigned _pext_u32(unsigned a,unsigned m){
    unsigned v=0,q=1;
    while(m){
        if(a&(m&(-m)))v|=q;
        m&=m-1;q<<=1;
    }
    return v;
}
#endif
using namespace std;
using U=__uint128_t;
using u64=uint64_t;
using mask=unsigned;
using G=array<mask,24>;
// Unsigned 192-bit arithmetic. The compiler's 128-bit integers serve as
// multiply-and-add temporaries. Overflow is checked on every upper limb.
struct Count {
    u64 a=0,b=0,c=0;
    Count(U x=0): a(u64(x)), b(u64(x>>64)) {}
    explicit operator u64()const{return a;}
    explicit operator bool()const{return (a|b|c)!=0;}
    Count &operator+=(const Count&x){
        U t=U(a)+x.a;a=t;
        t=(t>>64)+b+U(x.b);b=t;
        t=(t>>64)+c+U(x.c);c=t;
        assert(!(t>>64));return *this;
    }
    Count operator*(u64 m)const{
        Count out;
        U t=U(a)*m;out.a=t;
        t=(t>>64)+U(b)*m;out.b=t;
        t=(t>>64)+U(c)*m;out.c=t;
        assert(!(t>>64));return out;
    }
    Count operator*(const Count& x)const{
        Count out=(*this)*x.a;
        if(x.b){
            Count sh;sh.b=a;sh.c=b;assert(!c);
            out+=sh*x.b;
        }
        if(x.c){
            Count sh;sh.c=a;assert(!b&&!c);
            out+=sh*x.c;
        }
        return out;
    }
    string text()const{
        Count x=*this;string s;
        do{
            U z=x.c;x.c=z/10;
            z=((z%10)<<64)|x.b;x.b=z/10;
            z=((z%10)<<64)|x.a;x.a=z/10;
            s+=char('0'+z%10);
        }while(x);
        reverse(s.begin(),s.end());return s;
    }
};

int fac[24][24];
u64 calls[24],misses[24],fronts[24],backs[24];
#ifndef FBITS
#define FBITS 21
#endif
#ifndef SCALE
#define SCALE 0
#endif
constexpr int cbit[]={0,0,0,5,6,7,9,11,14,17,18,18,17,15,13,12,10,9,9,8,8,8};
struct Tiny{u64 key,value;};
struct Mid{u64 a,b,v;};
struct Big{u64 key[7];Count value;};
Tiny front[1<<FBITS];
Tiny *small;Mid *medium;Big *large;
constexpr int SBITS=FBITS+1,MBITS=FBITS,BBITS=FBITS-4;
static_assert(FBITS>=21&&FBITS<=23);
constexpr u64 mul=0x9e3779b97f4a7c15ULL;
static inline u64 mix(u64 x){
    x*=0xd6e8feb86659fd93ULL;return (x^(x>>31))*mul;
}
void init_cache(int){
    small=(Tiny*)calloc(1UL<<SBITS,sizeof(Tiny));
    medium=(Mid*)calloc(1UL<<MBITS,sizeof(Mid));
    large=(Big*)calloc(1UL<<BBITS,sizeof(Big));
}
#define each(i,m) for(unsigned _z##i=(m), i;_z##i && ((i=__builtin_ctz(_z##i)),true); _z##i &=_z##i-1)
int pc(mask x){return __builtin_popcount(x);}
string out(U x){return x<10?string(1,'0'+x%10):out(x/10)+char('0'+x%10);}

const char *decimal[]={"1","1","3","19","219","4231","130023","6129859","431723379","44511042511","6611065248783","1396281677105899","414864951055853499","171850728381587059351","98484324257128207032183","77567171020440688353049939","83480529785490157813844256579","122152541250295322862941281269151","241939392597201176602897820148085023","646099441937791106493755218560442089979","2318349898859360533546006682188851320190219"};
Count precomputed[21];
struct Graph{
    G g;
    mask in,up,dn,rest;
    int h=0;
    mask cls[24];
    Count value=0;
    Count solve(){
        int n=pc(in);
        if(n<2)return 1;
        // The first cache uses the current order of the twin classes.
        // Omit strictly lower entries except the first subdiagonal.
        auto fast=[&](u64 &low)->Tiny*{
            if(n>12)return nullptr;
            u64 z=1,high=0;
            if(n<=6){
                each(i,in)z=(z<<n)|_pext_u32(g[i],in);
                z|=1ULL<<62;
            }else{
                mask m=in;int r=n;
                each(i,in){
                    m&=m-1;
                    if(!m)break;
                    if(n>10)high=(high<<r)|(z>>(64-r));
                    z=(z<<r)|(_pext_u32(g[i],m)<<1)|((g[__builtin_ctz(m)]>>i)&1);
                    --r;
                }
            }
            low=z;
            // XOR the recoverable high bits into the bucket number.
            size_t idx=((mix(z)>>(64-FBITS))^high);
            return front+idx;
        };
        u64 fkey=0,fkey2=0;
        Tiny *fslot=fast(fkey),*fslot2=nullptr;
        if(fslot&&fslot->value&&fslot->key==fkey){fronts[n]++;return fslot->value;}
        int before=n;
        G left{};
        each(i,in)each(j,g[i]&in)left[j]|=1<<i;

        U factor=1;G adj;
        each(i,in)adj[i]=left[i]|(g[i]&in);
        each(i,in){
            mask x=1u<<i;
            each(j,adj[i]&~((x<<1)-1))if(!(adj[i]&adj[j])){
                mask y=1u<<j;
                if(left[i]&g[i]&y)factor*=3;else factor<<=1;
                g[i]&=~y;left[i]&=~y;adj[i]&=~y;
                g[j]&=~x;left[j]&=~x;adj[j]&=~x;
            }
        }
        auto put=[&](Count v){
            if(fslot2)*fslot2={fkey2,u64(v)};
            if(factor!=1)v=v*Count(factor);
            if(fslot)*fslot={fkey,u64(v)};

            return v;
        };
        int best=1000,x=-1;
        mask keep=0;
        int asy=0;
        each(i,in){
            mask a=left[i],b=g[i]&in;
            int cost=5*pc(a^b)+8*pc(a&b);
            if(!cost)continue;
            keep|=1<<i;
            asy+=pc(a)*pc(a)-pc(b)*pc(b);
            if(cost<best)best=cost,x=i;
        }
        in=keep;n=pc(in);if(n<=1)return put(1);
        if(n==2){int t=__builtin_ctz(in);return put(1+pc(left[t])+pc(g[t]&in));}


#if !NO_TRIM_FRONT
        if(n!=before||factor!=1){
            fslot2=fast(fkey2);
            if(fslot2&&fslot2->value&&fslot2->key==fkey2){fronts[n]++;return put(fslot2->value);}
        }
#endif
        mask done=in&-in,rset=done;
        while(rset){
            mask t=0;
            each(i,rset)t|=adj[i];
            rset=t&~done;done|=rset;
        }
        if(done!=in){
            Graph a{g,done},b{g,in^done};
            return put(a.solve()*b.solve());
        }
        if((g[__builtin_ctz(in)]&left[__builtin_ctz(in)])==(in&(in-1)))return put(precomputed[n]);
        calls[n]++;
        G v=g,w=left;each(i,in)v[i]&=in;
    mask inv[24]={},wsig[24]={};
    int root=-1;uint64_t most=0;
    each(i,in) inv[i]=(pc(adj[i])*32+pc(v[i]&w[i]))*2891336453u;
    each(i,in){
        mask z=0;
        each(j,adj[i])z+=inv[j];
        wsig[i]=z+inv[i]*11995u;
        uint64_t k=(uint64_t(pc(adj[i]))<<32)|wsig[i];
        if(k>most)most=k,root=i;
    }
    // 以根为统一锚。各三角形环和在有向切口取反下保持不变。
    int byroot=0;
    each(i,adj[root]){
        mask y=adj[root]&adj[i];
        int f=bool(v[root]>>i&1)-bool(w[root]>>i&1);
        int flow=f*pc(y)+pc(y&v[i])-pc(y&w[i])+pc(y&w[root])-pc(y&v[root]);
        byroot+=flow*int(wsig[i]>>16);
    }
    if(byroot<0)each(i,in)swap(v[i],w[i]);
    mask pre=0,cur=1u<<root;
    while(cur){
        mask todo=cur;
        do{
            mask temp=0;
            each(i,todo)temp|=v[i];
            todo=temp&~cur;
            cur|=todo;
        }while(todo&&cur!=in);
        if(cur==in)break;
        mask next=0;
        each(i,cur^pre)next|=w[i];
        next&=~cur;
        each(i,cur^pre){mask s=w[i]&next;w[i]^=s;v[i]|=s;}
        each(i,next){mask s=v[i]&cur;v[i]^=s;w[i]|=s;}
        pre=cur;cur|=next;
    }
        u64 vs[24];
        uint32_t val[24];
        uint32_t sign=0;
        each(i,in){
            uint32_t d=pc(v[i]&in),u=pc(w[i]&in),c=pc(v[i]&w[i]&in);
            sign+=uint32_t(mix(d+32*u+1024*c))-uint32_t(mix(u+32*d+1024*c));
        }

        each(i,in){
            uint32_t d=pc(v[i]&in),u=pc(w[i]&in),c=pc(v[i]&w[i]&in);
            val[i]=uint32_t(mix(d+32*u+1024*c));
        }
        int layer[24]{};
        if(n>=7&&n<=15){
            mask todo=in;
            for(int depth=0;todo;depth++){
                mask take=0;
                each(i,todo)if(!(w[i]&~v[i]&todo))take|=1u<<i,layer[i]=depth;
                assert(take);todo^=take;
            }
        }
        int l=0;
        each(i,in){
            int sig=(layer[i]<<15)|(pc(v[i]&w[i]&in)<<10)|(pc(v[i]&in)<<5)|pc(w[i]&in);

            uint32_t u=0,t0=0;
            each(j,v[i]&in)u+=val[j];
            each(j,w[i]&in)t0+=val[j];
            u64 q=(u64(sig)<<37)|(u64(u+13331*t0)<<5)|i;
            int t=l++;
            while(t&&vs[t-1]>q){vs[t]=vs[t-1];t--;}
            vs[t]=q;
        }
        mask bits[24];
        for(int a=0;a<n;a++)bits[vs[a]&31]=1<<a;
        auto row=[&](int a){
            mask z=0;
            each(j,v[vs[a]&31]&in)z|=bits[j];
            return z;
        };
        Tiny *s=nullptr;Mid *m=nullptr;Big *b=nullptr;
        u64 key[7]{};
        Count cached=0;
        constexpr u64 mask40=(1ULL<<40)-1;
        constexpr int ways=4;
        if(n<=15){
            U z=n;
            // Every retained twin class has consecutive representatives at
            // the same layer. Bits for allowed edges follow topological order.
            if(n<=6){
                for(int a=0;a<n;a++)z|=U(row(a))<<(4+n*a);
            }else{
                for(int a=0;a<n-1;a++){
                    unsigned q=row(a)>>(a+1);
                    int first=vs[a]&31,second=vs[a+1]&31;
                    q=(q<<1)|((v[second]>>first)&1);
                    z|=U(q)<<(4+(n-a)*(n-a+1)/2-(n-a)+(-1));
                }
            }
            key[0]=z;
            if(n<=12){
                size_t idx=((mix(key[0])>>(64-SBITS+2))^u64(z>>64));
                s=small+ways*idx;
                for(int j=0;j<ways;j++){
                    if(s[j].key==key[0]){cached=s[j].value;if(j)swap(s[j],s[j-1]);break;}
                    if(!s[j].key)break;
                }
            }else{
                key[1]=u64(z>>64)&mask40;
                size_t idx=((mix(key[0]+mul*key[1])>>(64-MBITS+2))^u64(z>>104));
                m=medium+ways*idx;
                for(int j=0;j<ways;j++){
                    if(m[j].a==key[0] && (m[j].b&mask40)==key[1]){
                        cached=U(m[j].v)|(U(m[j].b>>40)<<64);if(j)swap(m[j],m[j-1]);break;
                    }
                    if(!m[j].a)break;
                }
            }
        }else{
            for(int a=0;a<n;a++){
                int off=n*a;
                u64 q=row(a);
                key[off/64]|=q<<(off&63);
                if((off&63)+n>64)key[off/64+1]|=q>>(64-(off&63));
            }
            key[6]|=u64(n)<<59;
            u64 hash=key[0];
            for(int j=1;j<7;j++)hash=hash*mul+key[j];
            b=large+(mix(hash)>>(64-BBITS));
            if(!memcmp(key,b->key,sizeof(key)))cached=b->value;
        }
        if(cached){

            backs[n]++;
            return put(cached);
        }
        misses[n]++;

#if PIVOT
        {
            mask rem=in,c[24];int nc=0;
            while(rem){
                int i=__builtin_ctz(rem);mask y=1u<<i;rem^=y;
                mask z=y;
                each(j,rem)if(!(((g[i]^g[j])|(left[i]^left[j]))&in&~(y|(1<<j))) && !(((g[i]^left[i])>>j)&1))z|=1<<j;
                rem&=~z;c[nc++]=z;
            }
            u64 best=-1;
            for(int i=0;i<nc;i++){
                int a=__builtin_ctz(c[i]);u64 cost=1;
                for(int j=0;j<nc;j++)if(c[j]&adj[a]){
                    int q=pc(c[j]&adj[a]);
                    cost*=(c[j]&left[a]&g[a])?(q+1)*(q+2)/2:q+1;
                }
#if PIVOT==2
                cost*=pc(adj[a]);
#endif
                if(cost<best)best=cost,x=a;
            }
        }
#endif
        up=g[x]&in;dn=left[x];rest=in^(1<<x);
        if(n<7){
            for(mask u=up;;u=(u-1)&up){
                mask p=dn&~u;
                for(mask d=p;;d=(d-1)&p){
                    step(u,d,1);if(!d)break;
                }
                if(!u)break;
            }
        }else{
            for(mask a=up|dn;a;){
                int i=__builtin_ctz(a);
                mask c=1<<i;
                each(j,a^c){
                    mask exc=in&~(1<<i)&~(1<<j);
                    if(((g[i]^g[j])&exc) || ((left[i]^left[j])&exc))continue;
                    if(((g[i]>>j)^(g[j]>>i))&1)continue;
                    c|=1<<j;
                }
                cls[h++]=c;a^=c;
            }
            enum_sets(0,0,0,1);
        }
        if(s){
            assert(!value.b&&!value.c);for(int i=ways-1;i>0;i--)s[i]=s[i-1];
            *s={key[0],u64(value)};
        }else if(m){
            assert(!value.c&&!(value.b>>24));for(int i=ways-1;i>0;i--)m[i]=m[i-1];
            *m={key[0],key[1]|(value.b<<40),u64(value)};
        }
        else{memcpy(b->key,key,sizeof(key));b->value=value;}
        return put(value);

    }
    inline void step(mask u, mask d, u64 mult){
        Graph s{g,rest};
        each(i,u)s.g[i]&=~(up^u);
        each(i,d)s.g[i]&=~u;
        each(i,dn^d)s.g[i]&=~d;
        auto v=s.solve();if(mult==1)value+=v;else value+=v*mult;
    }
    void enum_sets(int r,mask u,mask d,u64 mult){
        if(r==h){step(u,d,mult);return;}
        mask a=cls[r],b=0;
        int n=pc(a),nu=0;
        while(true){
            mask z=0,avail=a;
            int nd=0;
            while(true){
                enum_sets(r+1,u|b,d|z,mult*fac[n][nu]*fac[n-nu][nd]);
                if(!(avail&dn))break;
                z|=avail&-avail;avail^=avail&-avail;nd++;
            }
            if(!(a&up))break;
            mask q=1u<<(31-__builtin_clz(a));b|=q;a^=q;nu++;
        }
    }
};

int main(){
    for(int i=0;i<=20;i++)for(const char *p=decimal[i];*p;p++){
        precomputed[i]=precomputed[i]*10;precomputed[i]+=Count(*p-'0');
    }
    for(int n=0;n<=21;n++)for(int j=0;j<=n;j++)fac[n][j]=j==0||j==n?1:fac[n-1][j-1]+fac[n-1][j];
    init_cache(21);
    int c,z[6],nrow=0;
    double start=clock();
    while(cin>>c>>z[0]>>z[1]>>z[2]>>z[3]>>z[4]>>z[5]){
        int n=c+accumulate(z,z+6,0);
        assert(n<=18&&c>=0&&*min_element(z,z+6)>=0);
        int order[]={0,2,4,1,3,5};
        int first=c;
        mask grp[6]{};
        for(int j:order){
            grp[j]=((1u<<z[j])-1)<<first;
            first+=z[j];
        }
        Graph q{};q.in=(1u<<n)-1;
        for(int i=0;i<c;i++)q.g[i]=q.in^(1u<<i);
        for(int j=0;j<6;j++){
            mask t=grp[j];
            if(!(j&1))t|=grp[(j+1)%6]|grp[(j+5)%6];
            each(i,grp[j])q.g[i]=t^(1u<<i);
        }
        double t=clock();
        auto ans=q.solve();
        cout<<c;
        for(int i=0;i<6;i++)cout<<" "<<z[i];
        cout<<" "<<ans.text()<<endl;
        double dt=(clock()-t)/CLOCKS_PER_SEC;
        if(++nrow%100==0||dt>0.5||nrow<=5){
            cerr<<"row "<<nrow<<" CPU "<<(clock()-start)/CLOCKS_PER_SEC<<" last "<<dt<<"s center "<<c<<" ring";
            for(int i:z)cerr<<" "<<i;cerr<<endl;
        }
    }
}
