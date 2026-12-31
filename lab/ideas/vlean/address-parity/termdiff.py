"""termdiff.py STOCK.ndjson OURS.ndjson NAME...: where the types and values of these declarations first differ.

Prints for each the topmost differing subterms (up to 3), constants by name. Rows are parsed only when reached.
"""
import sys, json, re
sys.setrecursionlimit(1000000)
last=re.compile(rb'"ie":(\d+)')
class X:
    def __init__(s,p,want):
        s.N={0:''}; s.R={}; s.D={}; s.P={}
        for l in open(p,'rb'):
            if l.startswith(b'{"in"') or b'"in":' in l[:9] or (b'"pre":' in l[:60] and b'"ie"' not in l):
                r=json.loads(l)
                if 'in' in r: v=r.get('str') or r.get('num'); s.N[r['in']]=(s.N[v['pre']]+'.' if v['pre'] else '')+str(v.get('str',v.get('i'))); continue
            if l.startswith((b'{"def"',b'{"thm"',b'{"opaque"')):
                r=json.loads(l); d=next(iter(r.values()))
                if s.N[d['name']] in want: s.D[s.N[d['name']]]=d
                continue
            m=last.search(l)
            if m: s.R[int(m[1])]=l
    def t(s,e):
        if e not in s.P: r=json.loads(s.R[e]); k=next(f for f in r if f!='ie'); s.P[e]=(k,r[k])
        return s.P[e]
    def kids(s,e):
        k,v=s.t(e)
        if k=='mdata': return s.kids(v['expr'])
        if k=='const': return ('const',s.N[v['name']]),[]
        if k=='app': return ('app',),[v['fn'],v['arg']]
        if k in('lam','forallE'): return (k,),[v['type'],v['body']]
        if k=='letE': return (k,),[v['type'],v['value'],v['body']]
        if k=='proj': return (k,s.N[v['typeName']],v['idx']),[v['struct']]
        return ((k,) if k=='sort' else (k,str(v))),[]
    def show(s,e,d=0):
        h,c=s.kids(e)
        if h[0]=='const': return h[1]
        if h[0]=='bvar': return '#'+h[1]
        if d>5: return '…'
        if h[0]=='app':
            a=[]
            while h[0]=='app': a.append(c[1]); e=c[0]; h,c=s.kids(e)
            return '('+' '.join([s.show(e,d+1)]+[s.show(x,d+1) for x in reversed(a)])+')'
        return h[0]+''.join(str(x) for x in h[1:])+'['+', '.join(s.show(x,d+1) for x in c)+']'
want=set(sys.argv[3:]); A,B=X(sys.argv[1],want),X(sys.argv[2],want); memo={}
def eq(a,b):
    if (a,b) in memo: return memo[a,b]
    ha,ca=A.kids(a); hb,cb=B.kids(b)
    r=ha==hb and len(ca)==len(cb) and all([eq(x,y) for x,y in zip(ca,cb)]); memo[a,b]=r; return r
def spine(X,e):
    a=[]; h,c=X.kids(e)
    while h[0]=='app': a.append(c[1]); e=c[0]; h,c=X.kids(e)
    return e,a[::-1]
def diffs(a,b,out,seen):
    if eq(a,b) or (a,b) in seen or len(out)>=3: return
    seen.add((a,b)); (fa,xa),(fb,xb)=spine(A,a),spine(B,b)
    if xa or xb:
        if len(xa)!=len(xb) or not eq(fa,fb): out.append((a,b)); return
        for x,y in zip(xa,xb): diffs(x,y,out,seen)
        return
    ha,ca=A.kids(a); hb,cb=B.kids(b)
    if ha!=hb or len(ca)!=len(cb): out.append((a,b)); return
    for x,y in zip(ca,cb): diffs(x,y,out,seen)
for n in sys.argv[3:]:
    print('=====',n)
    if n not in A.D or n not in B.D: print('  in stock:',n in A.D,' in ours:',n in B.D); continue
    for f in('type','value'):
        if f in A.D[n]:
            out=[]; diffs(A.D[n][f],B.D[n][f],out,set())
            for a,b in out: print(' ',f,'\n    stock:',A.show(a)[:600],'\n    ours: ',B.show(b)[:600])
