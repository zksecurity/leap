"""compare.py STOCK.tsv OURS.tsv [N]: compare two tables of dump_addresses.

A declaration of stock's with the same name on our side matches when the addresses are equal. One that doesn't is a
cause when its own shape differs or one of its direct dependencies is absent on the other side, and otherwise spread:
it differs only through a dependency. For each cause: how many of stock's declarations it reaches.
"""
import sys, json, collections, re
def load(p):
    rows=[l.rstrip('\n').split('\t') for l in open(p)]
    return rows, {r[0]:i for i,r in enumerate(rows)}
A,a=load(sys.argv[1]); B,b=load(sys.argv[2]); show=int(sys.argv[3]) if len(sys.argv)>3 else 15
def aux(n):
    ps=json.loads(n)
    if any(isinstance(p,int) for p in ps): ps=ps[max(i for i,p in enumerate(ps) if isinstance(p,int))+1:] or ps
    return any(isinstance(p,str) and (p.startswith('_') or re.match(r'(match|eq|congr_eq|instDecidable\w*)_\d+',p) or '._@' in p) for p in ps)
show_name=lambda n:'.'.join(map(str,json.loads(n)))
only_a=[n for n in a if n not in b]; only_b=[n for n in b if n not in a]
both=[n for n in a if n in b]; same=[n for n in both if A[a[n]][2]==B[b[n]][2]]; diff=[n for n in both if A[a[n]][2]!=B[b[n]][2]]
info=[n for n in same if A[a[n]][3]!=B[b[n]][3]]
kind=lambda n:A[a[n]][1]
print(f"stock {len(A)}  ours {len(B)}  same name {len(both)}  same address {len(same)} ({100*len(same)/len(A):.3f}% of stock's)  different {len(diff)}  only stock {len(only_a)}  only ours {len(only_b)}  same address, other info {len(info)}")
print('different by kind', dict(collections.Counter(map(kind,diff))))
causes=[n for n in diff if A[a[n]][4]!=B[b[n]][4]]
C=set(causes); print('causes', len(causes), dict(collections.Counter(map(kind,causes))), ' in the type:', sum(A[a[n]][5]!=B[b[n]][5] for n in causes))
rev=collections.defaultdict(list)
for i,r in enumerate(A):
    for d in (r[6].split(',') if r[6] else []): rev[int(d)].append(i)
def reach(n):
    seen={a[n]}; st=[a[n]]
    while st:
        for j in rev[st.pop()]:
            if j not in seen: seen.add(j); st.append(j)
    return seen
size={n:len(reach(n)) for n in causes[:3000]}
print('\ncauses by number of declarations their change reaches:')
for n in sorted(size,key=lambda n:-size[n])[:show]: print(f"  {size[n]:7d} {kind(n):11s} {'type ' if A[a[n]][5]!=B[b[n]][5] else 'value'} {show_name(n)}")
for t,l,T,t_ in (('only stock',only_a,A,a),('only ours',only_b,B,b)):
    print(f"\n{t}: {len(l)}, auxiliary {sum(map(aux,l))}; kinds {dict(collections.Counter(T[t_[n]][1] for n in l))}")
    for n in sorted(l,key=lambda n:(aux(n),n))[:show]: print('  ',T[t_[n]][1],show_name(n))
