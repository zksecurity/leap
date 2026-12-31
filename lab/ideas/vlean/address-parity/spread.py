"""spread.py STOCK.tsv OURS.tsv: what differing addresses mean for what a user states.

Splits declarations into user-written and generated names, and theorems from the rest, and says for each class how
many of stock's are present with the same address. Then lists user-written declarations that differ, with their causes:
the nearest declarations below them whose own content differs.
"""
import sys, json, re, collections
def load(p):
    R=[l.rstrip('\n').split('\t') for l in open(p)]; return R,{r[0]:i for i,r in enumerate(R)}
(A,a),(B,b)=load(sys.argv[1]),load(sys.argv[2])
gen=re.compile(r'^(_|(match|eq|congr_eq|hcongr|ext|induct|fun_cases)_?\d+(_\d+)*$)|_@|^(eq_def|eq_unfold|congr_simp|sizeOf_spec|injEq|noConfusion\w*|casesOn|recOn|below|brecOn|ctorIdx|ctorElim\w*|induct\w*|fun_cases\w*)$')
def generated(n):
    p=json.loads(n)
    if p and p[0]=='_private' and 0 in p: p=p[p.index(0)+1:]
    return any(isinstance(x,int) or gen.search(x) for x in p)
nm=lambda n:'.'.join(map(str,json.loads(n)))
G={n:generated(n) for n in a}
T=collections.defaultdict(collections.Counter)
bad=set()
for n,i in a.items():
    s='same' if n in b and B[b[n]][2]==A[i][2] else 'other address' if n in b else 'absent'
    T[('generated' if G[n] else 'written')+' '+('theorem' if A[i][1]=='Theorem' else 'other')][s]+=1
    if s!='same': bad.add(n)
for k,c in sorted(T.items()): print(f"{k:20s} {dict(c)}  {100*c['same']/sum(c.values()):.4f}%")
def causes(n):
    out,seen,st=set(),{n},[n]
    while st:
        x=st.pop(); r=A[a[x]]
        if x not in b or B[b[x]][4]!=r[4]: out.add(x); continue
        for d in filter(None,r[6].split(',')):
            y=A[int(d)][0]
            if y in bad and y not in seen: seen.add(y); st.append(y)
    return out
W=[n for n in bad if not G[n]]
print('\nwritten declarations with another address or absent:',len(W))
by=collections.Counter()
for n in W:
    for c in causes(n): by[c]+=1
print('their causes, by how many each explains:')
for c,k in by.most_common(40): print(f"  {k:6d} {A[a[c]][1]:10s} {nm(c)}{'' if c in b else '   (absent in ours)'}")
print('\nexamples:')
for n in sorted(W,key=nm)[:60]: print('  ',A[a[n]][1],nm(n),'' if n in b else '(absent)',' <- ',', '.join(map(nm,list(causes(n))[:3])))
