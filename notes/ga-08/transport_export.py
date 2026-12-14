"""Exact integer cancellation on proved affine word classes (GA-06)."""
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as F
from pathlib import Path
import argparse, hashlib, json, sys
import numpy as np
from optimal import mincost
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'ga-05'))
from normal_forms import build, inv, red, AREAS, RELS, SHEARS, rotation_forest, normalize, canon_trans
from certificate import read_factor, cert_stats, D, DEN

# Alphabet, relations and cost bounds are inherited from GA-05.
# Bind to all 72 GA-04 checks before using these relations in CI.
def shear_costs():
    words=['YxzYX','xzYXY','Yxyxz','XYxzY','xYxzYx','XzYXYX']
    sub={'x':[[3],[1],[2]],'y':[[1],[-2,3],[1,-2]],'z':[[2,-3],[1,-3],[-3]]}
    def rinv(a):return [-x for x in a[::-1]]
    def rred(a):
        r=[]
        for x in a:
            if r and r[-1]==-x:r.pop()
            else:r.append(x)
        return r
    costs={}
    for a,w0 in enumerate(words):
        for sign in [1,-1]:
            w=w0 if sign==1 else ''.join(x.swapcase() for x in w0[::-1]); exp='';c=0
            for x in w:
                y=x.lower(); exp+=y*(2 if x!=y and y!='z' else 1);c+=2*(x!=y)
            for v in [1,-1,2,-2,3,-3]:
                z=[v];cost=c
                for y in exp[::-1]:
                    cost+=len(z);z=rred([p for x in z for p in (sub[y][x-1] if x>0 else rinv(sub[y][-x-1]))])
                cost+=sum(abs(x)>abs(y) for j,x in enumerate(z) for y in z[j+1:])
                can=rred(sorted(z,key=abs));i,j=SHEARS[a];want=[0,0,0];want[abs(v)-1]=1 if v>0 else -1
                if abs(v)==j+1:want[i]+=sign*(1 if v>0 else -1)
                assert [sum((1 if x>0 else -1) for x in can if abs(x)==l) for l in [1,2,3]]==want
                costs[a,sign,v]=cost+(abs(v)==j+1 and i>j)
    assert len(costs)==72 and max(costs.values())<=103
    return costs

def relation_rules():
    rels=list(zip(RELS,AREAS)); shear=shear_costs()
    for i in range(6,9):
        for j in range(i+1,9): rels.append(((i,j,i+9,j+9),1))
    for a,(i,j) in enumerate(SHEARS):
        for sign in [1,-1]:
            s=a if sign==1 else a+9
            for v in range(6,9):
                for v_sign in [1,-1]:
                    t=v if v_sign==1 else v+9
                    out=[t]
                    if v-6==j:
                        b=i+6 if sign*v_sign==1 else i+15
                        out.insert(0,b)
                    # GA-04's bound covers canonical order; target-first costs one extra swap.
                    rels.append(((s,t,(s+9)%18)+inv(tuple(out)),shear[a,sign,(v-5)*v_sign]))
    rules=defaultdict(dict)
    for r,cost in rels:
        for w in (r,inv(r)):
            for i in range(len(w)):
                cyc=w[i:]+w[:i]
                for k in range(1,len(cyc)+1):
                    a=red(cyc[:k]); b=inv(red(cyc[k:]))
                    if not a or a==b:continue
                    assert red(a+inv(b))==red(inv(w[:i])+w+w[:i])
                    rules[a][b]=min(cost,rules[a].get(b,10**9))
    return {a:dict(sorted(bs.items())) for a,bs in rules.items()}

def raw_coefficients(data,factor):
    words,cls,reps,meta,delta,square,stats=data
    nrows,n=factor.shape;m=max(abs(int(x)) for x in factor.flat)
    assert n==len(words) and 0<nrows<=n and nrows*m*m<2**63 and n*m<2**63
    assert np.all(factor.sum(axis=1)==0)
    G=factor.T@factor; raw=defaultdict(int)
    for i,a in enumerate(words):
        for j,b in enumerate(words):raw[red(inv(a)+b)]-=5*int(G[i,j])
    raw[()]+=324*DEN-18*D**2
    for s in range(18):raw[(s,)]+=-36*DEN+D**2
    for s in range(18):
        for t in range(18):raw[red((s,t))]+=DEN
    assert raw.keys()==meta.keys() and sum(raw.values())==0
    return raw

def cheap_normalizer():
    sc=shear_costs()
    @lru_cache(None)
    def norm(w):
        a=(); r=(); cost=0
        for s in w:
            if s%9<6:r=red(r+(s,));continue
            x=s%9-5;v=(x if s<9 else -x,)
            for g in reversed(r):
                i,j=SHEARS[g%9];sign=1 if g<9 else -1;out=[]
                for t in v:
                    cost+=sc[g%9,sign,t]
                    if abs(t)==j+1:out.append(sign*(i+1)*(1 if t>0 else -1))
                    out.append(t)
                v,c=canon_trans(out);cost+=c
            a,c=canon_trans(a+v);cost+=c
        u=tuple(sum((1 if x>0 else -1) for x in a if abs(x)==i) for i in (1,2,3))
        return u,r,cost
    return norm

def shortest_paths(dist):
    # Complete positive-cost graph. All costs are small exact integers.
    assert dist.dtype==np.int64 and int(dist.max())<2**30
    n=len(dist); d=dist.copy(); p=np.broadcast_to(np.arange(n)[:,None],(n,n)).copy()
    for k in range(n):
        via=d[:,k,None]+d[k,None,:]; better=via<d
        p=np.where(better,p[k,None,:],p);d=np.minimum(d,via)
    return d,p

def transport(data,raw,observer=None):
    _,_,reps,meta,*_=data
    groups=[[] for _ in reps]
    for w,(j,c) in meta.items():groups[j].append(w)
    rules=relation_rules(); counts=defaultdict(int)
    rr,ra,_=rotation_forest(5)
    rootcost={}; norm=cheap_normalizer()
    for w in meta:
        u,r,c=normalize(w);rootcost[w]=c+ra[r]
        rw=reps[meta[w][0]];v,t,k=normalize(rw)
        assert (u,rr[r])==(v,rr[t]) and rootcost[w]+k+ra[t]==meta[w][1]
        u2,r2,c2=norm(w);assert (u2,r2)==(u,r) and c2<=c
        rootcost[w]=c2+ra[r2]
    total=star_total=0; residual=[]
    for j,words in enumerate(groups):
        root=reps[j]; assert root in words
        words.sort(); idx={w:i for i,w in enumerate(words)}; n=len(words); ir=idx[root]
        coeff=[raw[w] for w in words]; net=sum(coeff); residual.append(net)
        star=sum(abs(v)*meta[w][1] for w,v in zip(words,coeff));star_total+=star
        coeff[ir]-=net
        if n==1 or not any(coeff):
            if observer is not None: observer(j,words,ir,net,coeff,[])
            continue
        # Direct certified contextual rewrites and the inherited star paths.
        dist=np.array([[rootcost[w]+rootcost[z] for z in words] for w in words],dtype=np.int64);np.fill_diagonal(dist,0)
        for i,w in enumerate(words):
            if i!=ir:assert dist[i,ir]<=meta[w][1]
            for a in range(len(w)):
                for b in range(a+1,len(w)+1):
                    for right,c in rules.get(w[a:b],{}).items():
                        z=red(w[:a]+right+w[b:]); k=idx.get(z)
                        if k is not None and k!=i:
                            if c<dist[i,k]:counts['direct_edges']+=1;dist[i,k]=dist[k,i]=c
        # Compute shortest paths using only bounded integer min and addition.
        # Verify a concrete path for every chosen transport below.
        assert np.count_nonzero(dist==0)==n
        d,p=shortest_paths(dist)
        pos=[i for i,v in enumerate(coeff) if v>0];neg=[i for i,v in enumerate(coeff) if v<0]
        pairs=sorted((int(d[i,k]),i,k) for i in pos for k in neg)
        cost=0; flow=coeff[:]
        for c,i,k in pairs:
            amount=min(flow[i],-flow[k]);
            if amount<=0:continue
            # Verify a real path of legal edges, and its integer cost.
            v=k;path_cost=0;steps=0
            while v!=i:
                u=int(p[i,v]);assert 0<=u<n;path_cost+=int(dist[u,v]);v=u;steps+=1;assert steps<=n
            assert path_cost==c
            cost+=amount*c;flow[i]-=amount;flow[k]+=amount;counts['transports']+=1
        assert not any(flow)
        optimal,plan,iters=mincost(coeff,d)
        assert optimal<=cost
        for i,k,amount in plan:
            v=k;path_cost=steps=0
            while v!=i:
                u=int(p[i,v]);assert 0<=u<n;path_cost+=int(dist[u,v]);v=u;steps+=1;assert steps<=n
            assert path_cost==int(d[i,k])
        counts['optimal_transports']+=len(plan);counts['optimal_iterations']+=iters
        counts['improved_classes']+=int(optimal<cost);counts['greedy_savings']+=cost-optimal
        cost=optimal
        # In the unlikely event matching loses to the baseline, retain
        # the original all-to-root certificate, which was independently checked.
        total+=min(star,cost);counts['greedy_classes']+=int(cost<=star)
        if observer is not None:
            assert cost<=star, 'export requires optimal plan in every nonzero class'
            observer(j,words,ir,net,coeff,[(int(i),int(k),int(amount),int(d[i,k])) for i,k,amount in plan])
    assert sum(residual)==0
    return total,star_total,residual,dict(counts,rule_count=sum(map(len,rules.values())),max_class=max(map(len,groups)))

def bind(root):
    from certificate import bind as parent_bind
    binding=parent_bind(root)
    manifest=json.loads((root/'notes/ga-04/manifest.json').read_text())
    names=['12','13','21','23','31','32']; checked=shear_costs()
    seen=set()
    for action in manifest['results']['covariance']['actions']:
        a=names.index(action['shear']); sign=action['sign']; v=action['translation']
        k=(a,sign,v);i,j=SHEARS[a]
        assert k not in seen
        assert checked[k]==action['cost']+int(abs(v)==j+1 and i>j)
        seen.add(k)
    assert seen==set(checked)
    binding['GA06_exact_signed_cost_bindings']=len(seen)
    return binding

def main():
    p=argparse.ArgumentParser();p.add_argument('factor',type=Path);p.add_argument('--root',type=Path);p.add_argument('--receipt',type=Path,default=Path('ga06.json'));a=p.parse_args()
    binding=bind(a.root) if a.root else None
    data=build();factor=read_factor(a.factor,data);old=cert_stats(data,factor);assert old['pass'];raw=raw_coefficients(data,factor)
    cost,star,residual,stats=transport(data,raw);assert star==old['area_numerator']
    print('transport',stats, 'old',float(F(star,DEN)),'new',float(F(cost,DEN)),flush=True)
    result=dict(status='PASS_TRANSPORT',source_binding=binding,factor_sha256=hashlib.sha256(a.factor.read_bytes()).hexdigest(),partition=data[-1],old=old,transport=stats,area_numerator=cost,denominator=DEN,error=float(F(cost,DEN)))
    a.receipt.write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':main()
