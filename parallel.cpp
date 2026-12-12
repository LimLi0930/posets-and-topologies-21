// Shared second-level cache. g++ -O3 -march=native -std=c++17 -pthread -DPBITS=25 -DFBITS=22 parallel.cpp -o parallel
#include<bits/stdc++.h>
#include<immintrin.h>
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
thread_local u64 calls[24],misses[24],fronts[24],backs[24];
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
thread_local Tiny *front;
Tiny *small;Mid *medium;Big *large;
#ifndef PBITS
#define PBITS 25
#endif
constexpr int SBITS=PBITS+2,MBITS=PBITS,BBITS=PBITS-5;
static_assert(PBITS>=23 && PBITS<=27);
struct Hold {
    static constexpr size_t mask=(1UL<<18)-1;
    static inline atomic<bool> slots[mask+1]{};
    atomic<bool>& flag;
    Hold(const void* p):flag(slots[(uintptr_t(p)>>6)&mask]) {
        while(flag.exchange(true,memory_order_acquire))while(flag.load(memory_order_relaxed))_mm_pause();
    }
    ~Hold(){flag.store(false,memory_order_release);}
};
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
using V=__m512i;
static inline V rep(int x){return _mm512_set1_epi32(x);}
static inline V pop(V v){return _mm512_popcnt_epi32(v);}
static inline V fetch(const G&v){return _mm512_loadu_epi32(v.data());}
static inline void save(G&v,V b){_mm512_storeu_epi32(v.data(),b);}
static inline V trsp(V b){
    alignas(64) mask t[16];
    #pragma GCC unroll 16
    for(int i=0;i<16;i++)t[i]=_mm512_test_epi32_mask(b,rep(1u<<i));
    return _mm512_load_epi32(t);
}
static inline V shared(V b){
    alignas(64) mask t[16];
    #pragma GCC unroll 16
    for(int i=0;i<16;i++)
        t[i]=_mm512_test_epi32_mask(b,_mm512_permutexvar_epi32(rep(i),b));
    return _mm512_load_epi32(t);
}
struct EdgeIndex {U src,dst;};
alignas(64) EdgeIndex edgeindex[13][1<<12];
struct FrontSetup { U baseline,rows,cols; EdgeIndex* table; };
static void prepare_edges(){
    for(int n=7;n<=12;n++){
        auto *t=edgeindex[n];
        for(int i=0;i<n-1;i++){
            int k=n-i;
            int z=k*(k-1)/2-1;
            for(int j=i+1;j<n;j++){
                U b=U(1)<<(z+j-i);
                t[1<<i].src|=b;
                t[1<<j].dst|=b;
            }
            U b=U(1)<<z;
            t[1<<(i+1)].src|=b;
            t[1<<i].dst|=b;
        }
        for(int a=1;a<(1<<n);a++){
            int b=a&-a;
            t[a].src=t[a-b].src|t[b].src;
            t[a].dst=t[a-b].dst|t[b].dst;
        }
    }
}

struct Graph{
    G g;
    mask in,up,dn,rest;
    int h=0;
    mask cls[24];
    Count value=0;
    FrontSetup lookup;
    Count solve(Tiny* pre=nullptr, u64 initial_key=0){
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
        u64 fkey=initial_key,fkey2=0;
        Tiny *fslot=pre?pre:fast(fkey),*fslot2=nullptr;
        if(!pre&&fslot&&fslot->value&&fslot->key==fkey){fronts[n]++;return fslot->value;}
        int before=n;
        if(n<=16&&in>>16){
            G ng{};int l=0;
            each(i,in)ng[l++]=_pext_u32(g[i],in);
            g=ng;in=(1u<<n)-1;
        }

        G left{},adj{};U factor=1;
        if(!(in>>16)){
            V r=_mm512_maskz_loadu_epi32(in,g.data())&rep(in);
            V t=trsp(r),a=r|t;
            V f=shared(a);
            V rem=_mm512_andnot_si512(f,a);
            if(_mm512_test_epi32_mask(rem,rem)){
                int arcs=_mm512_reduce_add_epi32(pop(rem))/2;
                int multi=_mm512_reduce_add_epi32(pop(rem&r&t))/2;
                factor<<=(arcs-multi);
                while(multi--)factor*=3;
                r&=f;t&=f;a&=f;
            }
            save(g,r);save(left,t);save(adj,a);
        }else{
        
        each(i,in)each(j,g[i]&in)left[j]|=1<<i;

        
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

        u64 vs[24];
        if(!(in>>16)){
            V R=fetch(v),L=fetch(w),A=_mm512_maskz_mov_epi32(in,fetch(adj));
            R=_mm512_maskz_mov_epi32(in,R);L=_mm512_maskz_mov_epi32(in,L);
            V deg=pop(A),inv=_mm512_mullo_epi32(_mm512_add_epi32(_mm512_slli_epi32(deg,5),pop(R&L)),rep(2891336453u));
            G invs,wsigs;save(invs,inv);
            V wsig=_mm512_mullo_epi32(inv,rep(11995));
            each(i,in)wsig=_mm512_mask_add_epi32(wsig,adj[i],wsig,rep(invs[i]));
            save(wsigs,wsig);
            int root=-1;u64 most=0;
            each(i,in){
                u64 z=u64(pc(adj[i]))<<32|wsigs[i];
                if(z>most)most=z,root=i;
            }
            V y=A&rep(adj[root]),yd=pop(y);
            V flow=_mm512_add_epi32(_mm512_sub_epi32(pop(y&R),pop(y&L)),_mm512_sub_epi32(pop(y&rep(w[root])),pop(y&rep(v[root]))));
            flow=_mm512_mask_add_epi32(flow,v[root],flow,yd);
            flow=_mm512_mask_sub_epi32(flow,w[root],flow,yd);
            int byroot=_mm512_mask_reduce_add_epi32(adj[root],_mm512_mullo_epi32(flow,_mm512_srli_epi32(wsig,16)));
            if(byroot<0)swap(R,L);
            mask cur=1u<<root;
            while(cur!=in){
                mask reaches=_mm512_test_epi32_mask(L,rep(cur))&~cur;
                if(reaches){cur|=reaches;continue;}
                mask next=_mm512_test_epi32_mask(R,rep(cur))&~cur;
                assert(next);
                V cross=A&_mm512_mask_blend_epi32(cur,rep(cur),rep(next));
                R^=cross;L^=cross;
                cur|=next;
            }
            save(v,R);save(w,L);
            V counts=pop(R)+_mm512_slli_epi32(pop(L),5)+_mm512_slli_epi32(pop(R&L),10);
            G val;save(val,counts);
            each(i,in)val[i]=uint32_t(mix(val[i]));
            V sig=_mm512_slli_epi32(pop(R&L),10)+_mm512_slli_epi32(pop(R),5)+pop(L);
            if(n>=7){
                V tr=_mm512_andnot_si512(R,L);
                mask todo=in;
                for(int depth=0;todo;depth++){
                    mask take=todo&~_mm512_test_epi32_mask(tr,rep(todo));
                    assert(take);todo^=take;
                    sig=_mm512_mask_add_epi32(sig,take,sig,rep(depth<<15));
                }
            }
            V t=_mm512_setzero_si512();
            each(i,in){
                t=_mm512_mask_add_epi32(t,w[i],t,rep(val[i]));
                t=_mm512_mask_add_epi32(t,v[i],t,rep(val[i]*13331u));
            }
            G o,m;save(o,sig);save(m,t);
            int l=0;
            each(i,in){
                u64 q=(u64(o[i])<<37)|(u64(m[i])<<5)|i;
                int t=l++;
                while(t&&vs[t-1]>q){vs[t]=vs[t-1];--t;}
                vs[t]=q;
            }
        }else{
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
                s=small+ways*idx;Hold guard(s);
                for(int j=0;j<ways;j++){
                    if(s[j].key==key[0]){cached=s[j].value;if(j)swap(s[j],s[j-1]);break;}
                    if(!s[j].key)break;
                }
            }else{
                key[1]=u64(z>>64)&mask40;
                size_t idx=((mix(key[0]+mul*key[1])>>(64-MBITS+2))^u64(z>>104));
                m=medium+ways*idx;Hold guard(m);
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
            b=large+(mix(hash)>>(64-BBITS));Hold guard(b);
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
        lookup.table=nullptr;
        if(n>=8 && n<=13){
            EdgeIndex*t=edgeindex[n-1];
            mask m=rest;int r=n-1;U main=1;
            each(i,rest){
                m&=m-1;if(!m)break;
                main=(main<<r)|(_pext_u32(g[i],m)<<1)|((g[__builtin_ctz(m)]>>i)&1);
                --r;
            }
            lookup={main,t[_pext_u32(dn,rest)].src,t[_pext_u32(up,rest)].dst,t};
        }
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
        if(s){ Hold guard(s);
            assert(!value.b&&!value.c);for(int i=ways-1;i>0;i--)s[i]=s[i-1];
            *s={key[0],u64(value)};
        }else if(m){ Hold guard(m);
            assert(!value.c&&!(value.b>>24));for(int i=ways-1;i>0;i--)m[i]=m[i-1];
            *m={key[0],key[1]|(value.b<<40),u64(value)};
        }
        else{Hold guard(b);memcpy(b->key,key,sizeof(key));b->value=value;}
        return put(value);

    }
    inline void step(mask u, mask d, u64 mult){
        Tiny *pre=nullptr;u64 key=0;
        if(lookup.table){
            auto a=lookup.table[_pext_u32(u,rest)];
            auto b=lookup.table[_pext_u32(d,rest)];
            U maskoff=(a.src&lookup.cols&~a.dst)|(b.src&a.dst)|(lookup.rows&~b.src&b.dst);
            U z=lookup.baseline&~maskoff;
            key=u64(z);
            pre=front+((mix(key)>>(64-FBITS))^u64(z>>64));
            if(pre->key==key&&pre->value){
                fronts[pc(rest)]++;
                value+=Count(U(pre->value)*mult);return;
            }
        }
        Graph s{g,rest};
        each(i,u)s.g[i]&=~(up^u);
        each(i,d)s.g[i]&=~u;
        each(i,dn^d)s.g[i]&=~d;
        auto v=s.solve(pre,key);if(mult==1)value+=v;else value+=v*mult;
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

double cpu_time(){
    timespec t{};clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t);return t.tv_sec+t.tv_nsec*1e-9;
}
mutex inputMx,outputMx;
void run(int id){
    front=(Tiny*)calloc(1UL<<FBITS,sizeof(Tiny));
    int c,z[6],nrow=0; double start=cpu_time();
    for(;;){
        {lock_guard<mutex> lg(inputMx);
         if(!(cin>>c>>z[0]>>z[1]>>z[2]>>z[3]>>z[4]>>z[5]))break;}
        memset(misses,0,sizeof misses);memset(calls,0,sizeof calls);memset(fronts,0,sizeof fronts);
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

        string task=to_string(c);
        for(int i:z)task+=" "+to_string(i);
        double t=cpu_time();
        {lock_guard<mutex> g(outputMx);cerr<<"start "<<id<<" "<<task<<endl;}
        Count result=q.solve();
        double dt=cpu_time()-t;
        {lock_guard<mutex> g(outputMx);
         cout<<task<<" "<<result.text()<<endl;
         cerr<<"end "<<id<<" "<<task<<" time "<<dt<<" total "<<cpu_time()-start<<" hit "<<accumulate(fronts,fronts+24,u64(0))<<" calls "<<accumulate(calls,calls+24,u64(0))<<" misses "<<accumulate(misses,misses+24,u64(0))<<endl;}
    }
    free(front);
}
int main(int argc,char**argv){
    int nthread=argc>1?stoi(argv[1]):1;
    assert(1<=nthread&&nthread<=128);
    
    for(int i=0;i<=20;i++)for(const char *p=decimal[i];*p;p++){
        precomputed[i]=precomputed[i]*10;precomputed[i]+=Count(*p-'0');
    }
    for(int n=0;n<=21;n++)for(int j=0;j<=n;j++)fac[n][j]=j==0||j==n?1:fac[n-1][j-1]+fac[n-1][j];
    init_cache(21);

    prepare_edges();
    vector<thread> workers;
    for(int i=0;i<nthread;i++)workers.emplace_back(run,i);
    for(auto&t:workers)t.join();
}
