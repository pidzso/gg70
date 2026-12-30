# Exact rejection of the symbols that tile_transitive_first leaves undecided: a homomorphism psi of the group of the symbol to a finite
# group such that the image of ker(phi) is not abelian; then ker(phi) is not Z^3.
# usage: python quotients.py FILE SECONDS    FILE: output of 'tile_transitive_first presentation', SECONDS: time limit per finite group
import sys, json, time
def _reject(t, e, tb): print('REJECTED:' if t is AssertionError else t.__name__ + ':', *e.args)
sys.excepthook = _reject
sys.setrecursionlimit(10000)
def table(gens):
    n=len(gens[0]); e=tuple(range(n)); L=[e]; ix={e:0}
    for a in L:
        for g in gens:
            c=tuple(g[i] for i in a)
            if c not in ix: ix[c]=len(L); L.append(c)
    mul=[[ix[tuple(b[i] for i in a)] for b in L] for a in L]
    inv=[r.index(0) for r in mul]
    return mul,inv
def lin(p,ms,proj=False):
    d=2; V=[(a,b) for a in range(p) for b in range(p) if (a,b)!=(0,0)]
    if proj:
        def nrm(v):
            s=v[0] if v[0] else v[1]; i=pow(s,-1,p); return (v[0]*i%p,v[1]*i%p)
        V=sorted({nrm(v) for v in V})
    else: nrm=lambda v:v
    ix={v:i for i,v in enumerate(V)}
    return [tuple(ix[nrm(((v[0]*m[0]+v[1]*m[2])%p,(v[0]*m[1]+v[1]*m[3])%p))] for v in V) for m in ms]
Q=[('S3',table([(1,0,2),(1,2,0)])),('S4',table([(1,2,3,0),(1,0,2,3)])),('A5',table([(1,2,3,4,0),(1,2,0,3,4)])),
   ('S5',table([(1,2,3,4,0),(1,0,2,3,4)])),('SL23',table(lin(3,[(1,1,0,1),(1,0,1,1)]))),('SL25',table(lin(5,[(1,1,0,1),(1,0,1,1)]))),
   ('L27',table(lin(7,[(1,1,0,1),(1,0,1,1)],True))),('PGL27',table(lin(7,[(1,1,0,1),(1,0,1,1),(3,0,0,1)],True))),('A6',table([(1,2,3,4,0,5),(0,1,2,4,5,3)])),
   ('L211',table(lin(11,[(1,1,0,1),(1,0,1,1)],True))),('S6',table([(1,2,3,4,5,0),(1,0,2,3,4,5)]))]
def mm(a,b): return tuple(sum(a[3*i+k]*b[3*k+j] for k in range(3)) for i in range(3) for j in range(3))
I=(1,0,0,0,1,0,0,0,1)
def solve(P,name,T,limit):
    mul,inv=T; n=len(mul); ng=P['ng']; t0=time.time()
    rel=[]
    for v,w in P['rel']:
        rel.append(w*v)
    seen=[False]*n; cls=[]
    for x in range(n):
        if not seen[x]:
            cls.append(x)
            for h in range(n): seen[mul[mul[h][x]][inv[h]]]=True
    phi=[tuple(m) for m in P['phi']]
    def nonab(val):
        # kernel of phi inside the image of (psi,phi)
        G=[(val[i+1],phi[i]) for i in range(ng)]; e=(0,I); L=[e]; S={e}
        for a in L:
            for g in G:
                c=(mul[a[0]][g[0]],mm(a[1],g[1]))
                if c not in S: S.add(c); L.append(c)
        K=[a[0] for a in L if a[1]==I]
        return len(set(K)) if any(mul[x][y]!=mul[y][x] for x in K for y in K) else 0
    val=[-1]*(ng+1); found=[None]; cnt=[0]
    def rec(first):
        if found[0] or time.time()-t0>limit: return
        setl=[]; ok=True; best=(99,0,0); ch=True
        while ch and ok:
            ch=False; best=(99,0,0)
            for w in rel:
                un=[a for a in w if val[abs(a)]<0]
                if not un:
                    c=0
                    for a in w: c=mul[c][val[a] if a>0 else inv[val[-a]]]
                    if c: ok=False; break
                    continue
                if len(un)==1:
                    i=w.index(un[0]); c=0
                    for a in w[i+1:]+w[:i]: c=mul[c][val[a] if a>0 else inv[val[-a]]]
                    g=abs(un[0]); val[g]=inv[c] if un[0]>0 else c; setl.append(g); ch=True; continue
                d=len(set(map(abs,un)))
                if (d,len(un))<best[:2]: best=(d,len(un),abs(un[0]))
        if ok:
            g=best[2] or next((i for i in range(1,ng+1) if val[i]<0),0)
            if not g:
                cnt[0]+=1
                k=nonab(val)
                if k: found[0]=(k,val[1:])
            else:
                for x in (cls if first and not setl else range(n)):
                    val[g]=x; rec(False); val[g]=-1
                    if found[0]: break
        for g in setl: val[g]=-1
    rec(True)
    return found[0],cnt[0],time.time()-t0<=limit
for i,l in enumerate(open(sys.argv[1])):
    P=json.loads(l); done=False
    for name,T in Q:
        f,c,full=solve(P,name,T,float(sys.argv[2]))
        if f:
            print('symbol',i,'REJECTED: ker phi has a nonabelian image in',name,'of order',f[0],'psi =',f[1]); done=True; break
        print('symbol',i,name,'homomorphisms',c,'complete' if full else 'time limit',flush=True)
    if not done: print('symbol',i,'NOT REJECTED')
