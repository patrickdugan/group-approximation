"""Finite proof-carrying word partition, using only previously replayed relations."""
from collections import defaultdict, deque
from functools import lru_cache
import numpy as np

# Alphabet 0..8: E12,E13,E21,E23,E31,E32,V1,V2,V3; +9 is inverse.
RLET=tuple(range(6))+tuple(range(9,15))
SHEARS=[(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)]
AREAS=(59,122,116,68,59,60,43,18,16,37,37,39,219)
RELS=[(a,b,a+9,b+9,c+9) for a,b,c in [(0,3,1),(1,5,0),(2,1,3),(3,4,2),(4,0,5),(5,2,4)]]
RELS += [(a,b,a+9,b+9) for a,b in [(0,1),(0,5),(1,3),(2,3),(2,4),(4,5)]]
RELS.append((0,11,0)*4)

def inv(w): return tuple((s+9)%18 for s in reversed(w))
def red(w):
    a=[]
    for s in w:
        if a and (s+9)%18==a[-1]: a.pop()
        else: a.append(s)
    return tuple(a)

def make_rules():
    rules=defaultdict(dict); witness={}
    for ri,r in enumerate(RELS):
        for w in (r,inv(r)):
            for i in range(len(w)):
                v=w[i:]+w[:i]
                for k in range(1,len(v)+1):
                    a=red(v[:k]); b=inv(red(v[k:]))
                    if a and a!=b:
                        # a b^-1 is a cyclic conjugate of a signed relator.
                        assert red(a+inv(b))==red(v)==red(inv(w[:i])+w+w[:i])
                        if AREAS[ri]<rules[a].get(b,10**9):
                            rules[a][b]=AREAS[ri]; witness[a,b]=(ri,w==r,i,k)
    return {a:dict(sorted(bs.items())) for a,bs in rules.items()},witness

def rotation_words(radius):
    words=[()]; front=[()]
    for _ in range(radius):
        front=[w+(s,) for w in front for s in RLET if not w or (s+9)%18!=w[-1]]
        words+=front
    return words

def rotation_forest(radius=5):
    rules,witness=make_rules(); words=rotation_words(radius); pool=set(words)
    rep={}; depth={}; area={}; parents={}; components=edges=0
    for start in words:
        if start in rep: continue
        components+=1; rep[start]=start; depth[start]=area[start]=0
        parents[start]=None; q=deque([start])
        while q:
            w=q.popleft()
            for i in range(len(w)):
                for j in range(i+1,len(w)+1):
                    for b,cost in rules.get(w[i:j],{}).items():
                        z=red(w[:i]+b+w[j:])
                        if z not in pool: continue
                        edges+=1
                        if z in rep: continue
                        rep[z]=start; depth[z]=depth[w]+1; area[z]=area[w]+cost
                        parents[z]=(w,i,j,b); q.append(z)
    # Explicitly replay the forest. Completeness of the partition is unnecessary.
    for z,p in parents.items():
        if p is None:
            assert rep[z]==z and depth[z]==area[z]==0; continue
        w,i,j,b=p; a=w[i:j]; ri,positive,shift,split=witness[a,b]
        r=RELS[ri] if positive else inv(RELS[ri]); cyc=r[shift:]+r[:shift]
        assert a==red(cyc[:split]) and b==inv(red(cyc[split:]))
        assert red(a+inv(b))==red(inv(r[:shift])+r+r[:shift])
        assert red(w[:i]+b+w[j:])==z and rep[w]==rep[z]
        assert depth[z]==depth[w]+1 and area[z]==area[w]+AREAS[ri]
    return rep,area,dict(rules=len(witness),words=len(words),classes=components,
        edges=edges,forest_edges=len(words)-components,max_depth=max(depth.values()))

def red_trans(a):
    r=[]
    for x in a:
        if r and r[-1]==-x: r.pop()
        else: r.append(x)
    return tuple(r)

def canon_trans(a):
    swaps=sum(abs(x)>abs(y) for i,x in enumerate(a) for y in a[i+1:])
    return red_trans(sorted(a,key=abs)),swaps

def shear_trans(s,a):
    i,j=SHEARS[s%9]; sign=1 if s<9 else -1; out=[]
    for x in a:
        if abs(x)==j+1: out.extend((sign*(i+1)*(1 if x>0 else -1),x))
        else: out.append(x)
    # GA-04: each signed basis action costs <=102 delta in canonical order;
    # allow one further swap per letter for this target-first order.
    b,swaps=canon_trans(out)
    return b,103*len(a)+swaps

@lru_cache(None)
def normalize(w):
    a=(); r=(); cost=0
    for s in w:
        if s%9<6: r=red(r+(s,)); continue
        x=s%9-5; v=(x if s<9 else -x,)
        for g in reversed(r): v,c=shear_trans(g,v); cost+=c
        a,c=canon_trans(a+v); cost+=c
    u=tuple(sum((1 if x>0 else -1) for x in a if abs(x)==i) for i in (1,2,3))
    return u,r,cost

def build():
    rep,area,stats=rotation_forest(5)
    @lru_cache(None)
    def key_cost(w):
        u,r,c=normalize(w); return (u,rep[r]),c+area[r]
    # Radius-two support chosen entirely by proved equality; no matrices used.
    support={key_cost(())[0]:()}; front=[()]
    for _ in range(2):
        nex=[]
        for w in front:
            for s in range(18):
                v=red(w+(s,)); key=key_cost(v)[0]
                if key not in support: support[key]=v; nex.append(v)
        front=nex
    words=list(support.values()); assert len(words)==241 and words[0]==()
    classes={}; reps=[]; rep_cost=[]; rawmeta={}; cls=[]
    def insert(w):
        w=red(w); key,c=key_cost(w)
        if key not in classes:
            classes[key]=len(reps); reps.append(w); rep_cost.append(c)
        j=classes[key]
        if (len(w),c,w)<(len(reps[j]),rep_cost[j],reps[j]): reps[j]=w; rep_cost[j]=c
        if w in rawmeta: assert rawmeta[w]==(j,c)
        rawmeta[w]=(j,c); return j
    for a in words:
        for b in words: cls.append(insert(inv(a)+b))
    delta=[(insert(()),18)]+[(insert((s,)),-1) for s in range(18)]
    square=[(insert(()),324)]+[(insert((s,)),-36) for s in range(18)]+[(insert((s,t)),1) for s in range(18) for t in range(18)]
    meta={w:(j,c+rep_cost[j]) for w,(j,c) in rawmeta.items()}
    stats.update(support=len(words),raw_words=len(meta),product_entries=len(cls),product_classes=len(reps),max_area=max(c for j,c in meta.values()))
    return words,np.array(cls,dtype=np.int64),reps,meta,delta,square,stats
