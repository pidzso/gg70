# arcs_50_digits.py            the search for the segments shorter than 360 degrees (Lemma 3.3, Table 1) with 50 digits
# arcs_50_digits.py control    the same search with the regular pentagon of side 57 degrees: (T1) must fail
#
# The strips are followed by angles: a segment is given by its direction at the corner A, and the distances at which it meets the
# sides of the pentagons come from trigonometric formulas. Every decision (order of the directions, side through which a strip is
# left, comparison with 360 degrees) is recorded with its margin; a margin below 10^-20 stops the program.
import sys
from mpmath import mp, mpf, sin, cos, tan, acos, asin, atan2, sqrt, pi, degrees
mp.dps = 50
LIM = 2*pi
S60 = pi/3                             # side and angle of the pentagon
if sys.argv[1:] == ['control']: S60 = 57*pi/180
TH = 2*asin(cos(pi/5)/cos(S60/2))
margin = {}
def note(name, x):
    x = abs(x)
    if name not in margin or x < margin[name]: margin[name] = x
    if x < mpf(10)**-20: raise Exception('margin too small: '+name)
def dot(a,b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def cross(a,b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def lin(p,a,q,b): return (p*a[0]+q*b[0],p*a[1]+q*b[1],p*a[2]+q*b[2])
def unit(a):
    n=sqrt(dot(a,a)); return (a[0]/n,a[1]/n,a[2]/n)
def nextv(p,q):
    u=unit(lin(1,p,-dot(p,q),q)); w=cross(q,u)
    return unit(lin(cos(S60),q,sin(S60),lin(cos(TH),u,-sin(TH),w)))
def pentagon(x,y):
    o=[x,y]
    for _ in range(3): o.append(nextv(o[-2],o[-1]))
    assert abs(dot(o[4],o[0])-cos(S60)) < mpf(10)**-40      # it closes up with equal sides
    return o
A=(mpf(0),mpf(0),mpf(1)); X1=(sin(S60),mpf(0),cos(S60))
E1=(mpf(1),mpf(0),mpf(0)); E2=cross(A,E1)
def direc(f): return lin(cos(f),E1,sin(f),E2)
def meets(f,x,y):
    """distance in (0,2pi) at which the geodesic with direction f meets the arc xy, or None (at most one)"""
    N=cross(x,y); u=direc(f); a=dot(N,A); b=dot(N,u); s=atan2(-a,b); r=[]
    for k in (-1,0,1,2):
        t=s+pi*k
        if 0<t<2*pi:
            p=lin(cos(t),A,sin(t),u); c1=dot(cross(x,p),N); c2=dot(cross(p,y),N)
            note('exit edge',c1); note('exit edge',c2)
            if c1>0 and c2>0: r.append(t)
    assert len(r)<=1
    return r[0] if r else None
def least(x,y,l,h,sent):
    """least distance at which directions in [l,h] (all of them leave through xy) meet the line of xy, after sent"""
    N=cross(x,y); a=dot(N,A); c=[l,h]; f0=atan2(dot(N,E2),dot(N,E1))
    for k in range(-2,4):
        f=f0+pi*k
        if l<f<h: c.append(f)
    mid=meets((l+h)/2,x,y)
    if mid<sent: mid+=2*pi
    best=None
    for f in c:
        s=atan2(-a,dot(N,direc(f)))
        # the branch that belongs to the crossing: the one within pi/2 of the crossing at the middle direction
        cand=[s+pi*k for k in range(-1,5)]
        t=min(cand,key=lambda z:abs(z-mid)); note('branch',abs(abs(t-mid)-pi/2))
        if best is None or t<best: best=t
    return best
table=[]; nodes=0
def directions(w,l,h,sent):
    c=dot(w,A); u=lin(1,w,-c,A); n=sqrt(dot(u,u)); note('antipode',n)
    f=atan2(dot(u,E2),dot(u,E1)); s=atan2(n,c); r=[]
    for a,b in ((f,s),(f+pi,2*pi-s)):
        for k in (-1,0,1):
            z=a+2*pi*k; note('direction',z-l); note('direction',z-h)
            if l<z<h: r.append((z,b if b>sent else b+2*pi))
    return r
def rec(P,cells,l,h,sent,n):
    global nodes
    nodes+=1
    first=len(cells)==1
    cuts=sorted((z,s,j) for j in (range(2,4) if first else range(2,5)) for z,s in directions(P[j],l,h,sent))
    for z,s,j in cuts:
        note('length against 360',s-LIM)
        if s<LIM: table.append((s,z,[c[:] for c in cells],j,P[j]))
    b=[l]+[c[0] for c in cuts]+[h]
    for x,y in zip(b,b[1:]):
        note('order',y-x)
        m=(x+y)/2; got=[]
        for i in (range(1,4) if first else range(1,5)):
            t=meets(m,P[i],P[(i+1)%5])
            if t is not None: got.append(i)
        assert len(got)==1
        i=got[0]
        lo=least(P[i],P[(i+1)%5],x,y,sent)
        note('pruning',lo-LIM)
        if lo>=LIM: continue
        ids=cells[-1]
        rec(pentagon(P[(i+1)%5],P[i]),cells+[[ids[(i+1)%5],ids[i],n,n+1,n+2]],x,y,lo,n+3)
rec(pentagon(A,X1),[[0,1,2,3,4]],mpf(0),TH,mpf(0),5)

def paths(cells,a,b):
    adj={}
    for c in cells:
        for i in range(5):
            adj.setdefault(c[i],set()).add(c[(i+1)%5]); adj.setdefault(c[(i+1)%5],set()).add(c[i])
    fr=[[a]]
    while True:
        d=[p for p in fr if p[-1]==b]
        if d: return d
        fr=[p+[w] for p in fr for w in sorted(adj[p[-1]]) if w not in p]
def edge_in(c,x,y): return x in c and y in c and (c.index(x)-c.index(y))%5 in (1,4)
def coords(cells):
    pos={0:A,1:X1}
    for c in cells:
        for v,p in zip(c,pentagon(pos[c[0]],pos[c[1]])): pos.setdefault(v,p)
    return pos
def angle(p,x,y):
    """angle at p between the unit tangent x and the direction to the point y"""
    v=unit(lin(1,y,-dot(y,p),p)); return acos(dot(x,v))
print('angle of the pentagon',mp.nstr(degrees(TH),15),'nodes of the search',nodes)
print('least margins (radians, exit edge: products of vectors)',{k:mp.nstr(v,5) for k,v in margin.items()})
print('the edge: length',mp.nstr(degrees(S60),10),'k=1, (T1)',S60-54*pi/180>0)
ok=S60-54*pi/180>0
lengths=set()
for s,z,cells,j,w in sorted(table,key=lambda r:(r[0],r[1])):
    pos=coords(cells); end=cells[-1][j]; u=direc(z)
    p=lin(cos(s),A,sin(s),u); assert abs(dot(p,w)-1)<mpf(10)**-40
    back=lin(sin(s),A,-cos(s),u)                              # tangent at the end pointing back along the segment
    good=None
    for q in paths(cells,0,end):
        k=len(q)-1
        pairs=set()
        t4=True
        for i in range(1,k):
            cs=[n for n,c in enumerate(cells) if edge_in(c,q[i-1],q[i]) and edge_in(c,q[i],q[i+1])]
            pairs.update(cs)
            # cells of the strip at q[i] between the two edges: at most 2, so the two edges are different in L
            at=[n for n,c in enumerate(cells) if q[i] in c]
            n1=[n for n in at if edge_in(cells[n],q[i-1],q[i])]; n2=[n for n in at if edge_in(cells[n],q[i],q[i+1])]
            between=min(abs(x-y) for x in n1 for y in n2)+1
            if between>2: t4=False
        a1=angle(A,u,pos[q[1]]); a2=angle(w,back,pos[q[-2]])
        T1=s-mpf(54)/180*pi*k >= -mpf(10)**-40
        T2=len(pairs)>=1 and (k<3 or len(pairs)>=2)
        T3=a1<pi/2 and a2<pi/2
        if T1 and T2 and T3 and t4: good=(q,sorted(pairs),a1,a2); break
    ok=ok and good is not None
    lengths.add(mp.nstr(degrees(s),12))
    print('length %s k=%d crossed pentagons %d'%(mp.nstr(degrees(s),10),k,len(cells)),
          'with two consecutive edges of w: %s, end angles %s'%([n+1 for n in good[1]],[mp.nstr(degrees(x),7) for x in good[2:]]) if good else '(T1) to (T4) fail')
print('different segments',len(lengths)+1)
print('(T1) to (T4) hold for every segment:',ok)
def cap(m): return 360*(1-sqrt(1-(m/360)**2))
if sys.argv[1:] != ['control']:
    print('least cone angle 3 theta',mp.nstr(degrees(3*TH),10),' area of the pentagon',mp.nstr(degrees(5*TH-3*pi),10),
          ' area of a cap of perimeter 300:',mp.nstr(cap(mpf(300)),10),' of perimeter 348:',mp.nstr(cap(mpf(348)),10))
