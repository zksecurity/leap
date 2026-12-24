"""kernel-sections-equal.py A B: whether the module artifacts of two builds of the same sources (directories of files named
by module) have kernel sections of the same meaning.

Positions are resolved to names, so the order of declarations, terms and imports does not count, nor which unsafe or
partial definitions share a block; both are named where they differ. Exits 1 when a
declaration, its type, body, hint, flags, safety, inductive data or proof differs. A theorem's proof is not in the kernel
section, only a fingerprint over the positions of the constants it names, which equal fingerprints of reordered modules
don't show to be the same proof: wherever two sections with theorems aren't identical, the artifacts' constants sections,
which hold the proofs, must be.

A section names each import with the hash of its kernel section. The one compared for it must have that hash, on each
side, since positions in another version mean other declarations. The hashes are those in the artifacts' directories, and
are not computed again. A module that only one side has is named and not compared; its importers must agree on its hash.
An artifact that lacks part of a section is an error."""
import struct,sys,hashlib,collections,json
from pathlib import Path
SELF=0xffffffff
H=lambda *x: hashlib.blake2b(repr(x).encode(),digest_size=16).digest()
class R:
    def __init__(s,b): s.b=b; s.i=0
    def by(s,n): x=s.b[s.i:s.i+n]; assert len(x)==n; s.i+=n; return x
    def u8(s): return s.by(1)[0]
    def u32(s): return struct.unpack('<I',s.by(4))[0]
    def blob(s): return s.by(s.u32())
    def row(s): return s.u32(),s.u32()
    def own(s):
        """The index of a row of the section's own table: names, levels and terms are written with every section."""
        slot,i=s.row()
        if slot!=SELF: raise SystemExit(f'a name, level or term of import {slot}, which no section refers to')
        return i
    def nat(s): return tuple(s.u32() for _ in range(s.u32()))
def parse(b,imp):
    """imp(module, index) -> how an imported declaration is named"""
    r=R(b); assert r.by(19)==b'leap-kernel-section' and r.u32()==2; o={'toolchain':r.by(32),'prov':r.u8(),'name':r.blob().decode()}
    o['direct']=[(r.blob().decode(),r.by(32)) for _ in range(r.u32())]; o['refs']=[(r.blob().decode(),r.by(32)) for _ in range(r.u32())]
    names=[]
    for _ in range(r.u32()):
        t=r.u8()
        if t==0: names.append(()); continue
        i=r.own(); names.append(names[i]+((r.blob().decode(),) if t==1 else (r.nat(),)))
    lv=[]
    L=lambda: lv[r.own()]
    for _ in range(r.u32()):
        t=r.u8()
        if t==0: lv.append(('0',))
        elif t==1: lv.append(('p',names[r.own()]))
        elif t==2: lv.append(('s',L()))
        else: a=L(); lv.append((t,a,L()))
        lv[-1]=(lv[-1][0],)+(tuple(H(x) if t>=2 else x for x in lv[-1][1:]))
    blocks=[]; decls=[]
    for _ in range(r.u32()):
        g=r.u8(); n=r.u32(); ad=r.by(32); mem=[]
        for k in range(n):
            nm=names[r.own()]; par=r.u32() if r.u8() else None; ar=r.u32(); decls.append(nm); mem.append((nm,par,ar))
        blocks.append((g,ad,mem))
    D=lambda rw: decls[rw[1]] if rw[0]==SELF else ('import',)+imp(o['refs'][rw[0]][0],rw[1])
    tm=[]
    T=lambda: tm[r.own()]
    raw=0
    for _ in range(r.u32()):
        t=r.u8(); raw+=1
        if t==0: k=(0,r.u32())
        elif t==1: k=(1,L())
        elif t==2: d=D(r.row()); k=(2,d,tuple(L() for _ in range(r.u32())))
        elif t in(3,4,5): k=(t,T(),T())
        elif t==6: k=(6,T(),T(),T())
        elif t==7: d=D(r.row()); f=r.u32(); k=(7,d,f,T())
        elif t==8: k=(8,r.nat())
        else: k=(9,r.blob())
        tm.append(H(*k))
    NN=lambda: tuple(names[r.own()] for _ in range(r.u32()))
    DD=lambda: tuple(D(r.row()) for _ in range(r.u32()))
    out=[]
    for g,ad,mem in blocks:
        ds=[]
        for nm,par,ar in mem:
            f=collections.OrderedDict(unsafe=r.u8(),partial=r.u8(),params=NN(),type=T()); t=r.u8(); f['kind']=t
            if t==1: f['value']=T(); h=r.u8(); f['hint']=(h,r.u32()) if h==2 else (h,)
            elif t==3: f['ind']=(r.u32(),r.u32(),DD(),r.u8(),r.u8(),r.u32(),DD(),L(),L())
            elif t==4: f['ctor']=(D(r.row()),r.u32(),r.u32())
            elif t==5: f['rec']=(r.u32(),r.u32(),r.u32(),r.u32(),r.u8(),D(r.row()),tuple((D(r.row()),r.u32(),T()) for _ in range(r.u32())))
            elif t==6: f['quot']=r.blob()
            q=r.u8(); f['idkind']=q
            if q==1: f['idbody']=T()
            elif q==2: f['fingerprint']=r.by(16)
            elif q==3: f['idind']=(r.u32(),r.u32(),DD(),DD(),r.u32(),r.u8(),r.u8(),r.u8())
            elif q==4: f['idctor']=(D(r.row()),r.u32(),r.u32(),r.u8())
            ds.append((nm,par,ar,f))
        out.append((g,ad,ds))
    assert r.i==len(b); o.update(blocks=out,terms=len(tm),termset=collections.Counter(tm),names=len(names),order=decls)
    return o
def section(p,kind):
    """The bytes of the section `kind` of the artifact `p`, and its hash in the artifact's directory."""
    with open(p,'rb') as f:
        def read(at,n):
            f.seek(at); b=f.read(n)
            if len(b)!=n: raise SystemExit(f'{p}: cut off: {len(b)} of {n} bytes at {at}')
            return b
        end=struct.unpack('<I',read(12,4))[0]; at=end-56
        while at>=16:
            k,_,off,ln=struct.unpack('<IIQQ',read(at,24))
            if k==kind: return read(off,ln),read(at+24,32)
            if not 0<k<9: break
            at-=56
    raise SystemExit(f'{p}: no section {kind}')
def named(b):
    """The direct and the referenced imports of the kernel section `b`: names and hashes."""
    r=R(b); r.by(55); r.u8(); r.blob()
    return [(r.blob().decode(),r.by(32)) for _ in range(2) for _ in range(r.u32())]
def side(d,both):
    cache={}
    def order(m):
        if m not in cache:
            p=Path(d)/m
            if m not in both: cache[m]=None
            else:
                r=R(section(p,5)[0]); r.by(55); r.u8(); r.blob()
                for _ in range(2): [(r.blob(),r.by(32)) for _ in range(r.u32())]
                ns=[]
                for _ in range(r.u32()):
                    t=r.u8()
                    if t==0: ns.append(()); continue
                    i=r.own(); ns.append(ns[i]+((r.blob().decode(),) if t==1 else (r.nat(),)))
                for _ in range(r.u32()): t=r.u8(); r.by({0:0,1:8,2:8,3:16,4:16}[t])
                ds=[]
                for _ in range(r.u32()):
                    r.u8(); n=r.u32(); r.by(32)
                    for _ in range(n):
                        ds.append(ns[r.own()]); r.u8() and r.u32(); r.u32()
                cache[m]=ds
        return cache[m]
    return lambda m,i: (m,i) if order(m) is None else (m,order(m)[i])

X,Y=map(Path,sys.argv[1:3]); S=lambda n:'.'.join(x if isinstance(x,str) else str(x) for x in n); bad=0; c=collections.Counter()
xs,ys=({p.name for p in d.iterdir()} for d in (X,Y))
A,B=side(X,xs&ys),side(Y,xs&ys)
if xs!=ys: print(len(xs^ys),'modules on one side only, not compared:',sorted(xs^ys)[:4])
hx,hy=({m:section(d/m,5)[1] for m in ms} for d,ms in ((X,xs),(Y,ys)))
for m in sorted(xs&ys):
    u,v=section(X/m,5)[0],section(Y/m,5)[0]; why=[]
    for d,w,h in ((X,u,hx),(Y,v,hy)):
        old=sorted({i for i,g in named(w) if h.get(i,g)!=g})
        if old: why.append(f'in {d} it names another version of its imports {old[:3]}')
    if u==v and not why: c['identical']+=1; continue
    a,b=parse(u,A),parse(v,B); da,db=({d[0]:(x[0],x[1],d) for x in o['blocks'] for d in x[2]} for o in (a,b))
    if len(da)!=len(a['order']) or len(db)!=len(b['order']): why.append('a name twice')
    if da.keys()!=db.keys(): why.append(f'declarations on one side only: {[S(n) for n in da.keys()^db.keys()][:3]}')
    if (a['toolchain'],a['prov'],a['name'],[x[0] for x in a['direct']])!=(b['toolchain'],b['prov'],b['name'],[x[0] for x in b['direct']]): why.append('toolchain, origin, name or direct imports')
    ha,hb=dict(a['refs']+a['direct']),dict(b['refs']+b['direct'])
    if any(ha[n]!=hb.get(n) for n in ha if n not in xs&ys): why.append('another version of an import that was not compared')
    for n in da.keys()&db.keys():
        (g,_,x),(h,_,y)=da[n],db[n]
        f=[k for k in x[3].keys()|y[3].keys() if k!='fingerprint' and x[3].get(k)!=y[3].get(k)]
        if g!=h or x[2]!=y[2] or (x[1] is None)!=(y[1] is None) or f: why.append(f'{S(n)}: {f or "block"}')
        if ('fingerprint' in x[3])!=('fingerprint' in y[3]): why.append(f'{S(n)}: a theorem on one side only')
    theorems=any('fingerprint' in d[2][3] for o in (da,db) for d in o.values())
    if theorems and section(X/m,1)[0]!=section(Y/m,1)[0]: why.append('it has theorems, and the constants sections, which hold their proofs, differ')
    blocks=lambda o: {frozenset(d[0] for d in x[2]) for x in o['blocks']}
    c['differs' if why else 'same meaning'+('' if a['order']==b['order'] else ', own declarations in another order')+('' if blocks(a)==blocks(b) else ', in other blocks')]+=1
    if why: bad+=1; print(m,'DIFFERS:',why[:3])
print(dict(c)); sys.exit(bool(bad))
