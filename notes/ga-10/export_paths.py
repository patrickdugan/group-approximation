"""Export explicit free-group witnesses for every GA-06 optimal flow arc.
No matrix-model equality, numerical discovery, or unrestricted word search.
A witness is a product of conjugates of 88 costed elementary relators.
"""
import argparse, hashlib, json, sys
from collections import defaultdict, deque
from functools import lru_cache
from pathlib import Path
import numpy as np

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/"notes/ga-08"))
sys.path.insert(0,str(ROOT/"notes/ga-06"))
import transport_export as t
import normal_forms as nf

INV=lambda s:(s+9)%18
inv,red=t.inv,t.red

def relator_table():
    rels=list(zip(t.RELS,t.AREAS))
    shear=t.shear_costs(); actions={}
    for i in range(6,9):
        for j in range(i+1,9):
            rels.append(((i,j,i+9,j+9),1))
    for a,(i,j) in enumerate(t.SHEARS):
        for sign in [1,-1]:
            s=a if sign==1 else a+9
            for v in range(6,9):
                for v_sign in [1,-1]:
                    x=v if v_sign==1 else v+9
                    out=(x,)
                    if v-6==j:out=(i+6 if sign*v_sign==1 else i+15,x)
                    actions[s,x]=(out,len(rels))
                    rels.append(((s,x,INV(s))+inv(out),shear[a,sign,(v-5)*v_sign]))
    assert len(rels)==88 and len(actions)==72
    return rels,actions

RELS,ACTIONS=relator_table()

def atom_word(a):
    i,neg,p=a
    r=RELS[i][0]
    return p+(inv(r) if neg else r)+inv(p)

def opposite(a):
    i,neg,p=a
    return (i,not neg,p)

def reverse_path(ps):
    return tuple(opposite(a) for a in reversed(ps))

def cost(ps):
    return sum(RELS[a[0]][1] for a in ps)

def verify(u,v,ps,budget):
    assert cost(ps)==budget
    assert red(tuple(x for a in ps for x in atom_word(a)))==red(u+inv(v)),(u,v,ps)
    assert all(0<=a[0]<len(RELS) and all(0<=x<18 for x in a[2]) for a in ps)

def rule_witnesses():
    rules=defaultdict(dict);witness={}
    for i,(r,c) in enumerate(RELS):
        for neg,w in ((False,r),(True,inv(r))):
            for j in range(len(w)):
                cy=w[j:]+w[:j]
                for k in range(1,len(cy)+1):
                    a=red(cy[:k]);b=inv(red(cy[k:]))
                    if not a or a==b:continue
                    atom=(i,neg,red(inv(w[:j])))
                    assert red(atom_word(atom))==red(a+inv(b))
                    if c<rules[a].get(b,10**9):
                        rules[a][b]=c;witness[a,b]=atom
    rules={a:dict(sorted(bs.items())) for a,bs in rules.items()}
    assert rules==t.relation_rules()
    return rules,witness

RULES,WITNESS=rule_witnesses()

def context(atom,prefix):
    i,neg,h=atom
    return i,neg,red(prefix+h)

def rotation_forest_with_parents():
    rules,witness=nf.make_rules();words=nf.rotation_words(5);pool=set(words)
    roots={};areas={};parent={}
    for start in words:
        if start in roots:continue
        roots[start]=start;areas[start]=0;parent[start]=None;q=deque([start])
        while q:
            w=q.popleft()
            for i in range(len(w)):
                for j in range(i+1,len(w)+1):
                    for b,c in rules.get(w[i:j],{}).items():
                        z=red(w[:i]+b+w[j:])
                        if z not in pool or z in roots:continue
                        ri,positive,shift,split=witness[w[i:j],b]
                        r=RELS[ri][0] if positive else inv(RELS[ri][0])
                        atom=(ri,not positive,red(w[:i]+inv(r[:shift])))
                        verify(w,z,(atom,),c)
                        roots[z]=start;areas[z]=areas[w]+c
                        parent[z]=(w,opposite(atom));q.append(z)
    assert len(parent)==193261 and sum(x is not None for x in parent.values())==133456
    return roots,areas,parent

def sort_translation(v,prefix,atoms):
    a=list(v)
    for i in range(1,len(a)):
        j=i
        while j>0 and a[j-1]%9>a[j]%9:
            lhs=(a[j-1],a[j]);rhs=lhs[::-1]
            witness=WITNESS[lhs,rhs]
            assert RELS[witness[0]][1]==1
            atoms.append(context(witness,prefix+tuple(a[:j-1])))
            a[j-1],a[j]=a[j],a[j-1];j-=1
    return red(tuple(a))

def make_normalizer(roots,areas,parent):
    old=t.cheap_normalizer()
    @lru_cache(None)
    def root_cost(w):
        u,r,c=old(w)
        return c+areas[r]
    @lru_cache(None)
    def prove(w):
        a=();r=();atoms=[]
        for s in w:
            if s%9<6:
                r=red(r+(s,));continue
            v=(s,)
            # Move the new translation left through the rotation prefix.
            # Each elementary relation rewrites g*x to action(g,x)*g.
            for j in reversed(range(len(r))):
                g=r[j];prefix=a+r[:j];out=()
                for x in v:
                    rhs,ri=ACTIONS[g,x]
                    atoms.append((ri,False,red(prefix+out)))
                    out+=rhs
                v=sort_translation(out,prefix,atoms)
            a=sort_translation(a+v,(),atoms)
        u,r0,c=old(w)
        expected=tuple(i+6 if n>0 else i+15 for i,n in enumerate(u) for _ in range(abs(n)))
        assert a==expected and r==r0 and cost(atoms)==c
        # Follow the already certified forest backwards to its root.
        root=roots[r]
        while parent[r] is not None:
            r,atom=parent[r]
            atoms.append(context(atom,a))
        assert r==root
        dest=a+root;ps=tuple(atoms)
        verify(w,dest,ps,root_cost(w))
        return dest,ps
    return root_cost,prove

def class_paths(words,arcs,root_cost,prove,stats):
    if not arcs:return []
    n=len(words);idx={w:i for i,w in enumerate(words)}
    dist=np.array([[root_cost(w)+root_cost(z) for z in words] for w in words],dtype=np.int64)
    np.fill_diagonal(dist,0);direct={}
    for i,w in enumerate(words):
        for a in range(len(w)):
            for b in range(a+1,len(w)+1):
                for right,c in RULES.get(w[a:b],{}).items():
                    z=red(w[:a]+right+w[b:]);k=idx.get(z)
                    if k is not None and k!=i and c<dist[i,k]:
                        atom=context(WITNESS[w[a:b],right],w[:a])
                        verify(w,z,(atom,),c)
                        dist[i,k]=dist[k,i]=c
                        direct[i,k]=(atom,);direct[k,i]=(opposite(atom),)
    d,p=t.shortest_paths(dist)
    @lru_cache(None)
    def edge(i,k):
        if (i,k) in direct:
            stats["direct_edge_uses"]+=1
            return direct[i,k]
        u,a=prove(words[i]);v,b=prove(words[k])
        assert u==v
        ps=a+reverse_path(b)
        verify(words[i],words[k],ps,int(dist[i,k]))
        stats["normalizer_edge_uses"]+=1
        return ps
    paths=[]
    for i,k,m,budget in arcs:
        assert int(d[i,k])==budget
        chain=[];v=k
        while v!=i:
            u=int(p[i,v]);chain.append((u,v));v=u
            assert len(chain)<=n
        ps=tuple(a for u,v in reversed(chain) for a in edge(u,v))
        verify(words[i],words[k],ps,budget)
        paths.append(ps);stats["arcs"]+=1;stats["atoms"]+=len(ps)
        stats["max_atoms"]=max(stats["max_atoms"],len(ps))
        stats["weighted_cost"]+=m*budget
        stats["graph_steps"]+=len(chain)
    return paths

def arr(xs):
    return "["+", ".join(xs)+"]"

def atom_lit(a):
    i,neg,h=a
    return "⟨"+str(i)+", "+str(neg).lower()+", "+arr(map(str,h))+"⟩"

def table_source(folder):
    lines=["import GA10.PathKernel","namespace GA10.Table","open GA10.Path",
           "def relators : Array Relator := #["]
    lines.append(",\n".join("⟨"+arr(map(str,r))+", "+str(c)+"⟩" for r,c in RELS))
    lines+=["]","theorem tableSize : relators.size = 88 := by decide +kernel",
            "theorem tableOK : relators.toList.all relatorOK = true := by decide +kernel",
            "end GA10.Table","#audit_closed_axioms GA10.Table.tableSize",
            "#audit_closed_axioms GA10.Table.tableOK"]
    (folder/"Table.lean").write_text("\n".join(lines)+"\n")

def write_shard(folder,idx,classes):
    name=f"Shard{idx:03d}"
    lines=[f"import GA08.Shard{idx:03d}","import GA10.Table",
           "set_option maxRecDepth 100000","set_option maxHeartbeats 0",
           f"namespace GA10.{name}","open GA10.Path"]
    checks=[];ths=[]
    for b,start in enumerate(range(0,len(classes),32)):
        n=f"p{b}";part=classes[start:start+32]
        lines+=[f"def {n} : List (List (List Atom)) := [",
                ",\n".join(arr(arr(atom_lit(a) for a in ps) for ps in c) for c in part),"]"]
        exp=f"checkBatch GA10.Table.relators GA08.Shard{idx:03d}.b{b} {n}"
        th=n+"_ok";ths.append(th);checks.append(exp)
        lines+=[f"theorem {th} : {exp} = true := by decide +kernel"]
    lines+=[f"def shardOK : Bool := ({arr(checks)} : List Bool).all id",
            "theorem shardChecked : shardOK = true := by",
            "  simp [shardOK, "+", ".join(ths)+"]",
            f"end GA10.{name}",f"#audit_closed_axioms GA10.{name}.shardChecked"]
    (folder/(name+".lean")).write_text("\n".join(lines)+"\n")
    return name,len(ths)

def main():
    p=argparse.ArgumentParser();p.add_argument("out",type=Path);a=p.parse_args()
    out=a.out.resolve();folder=out/"GA10";folder.mkdir(parents=True,exist_ok=True)
    previous=json.loads((ROOT/"notes/ga-08/gram-bound-export-receipt.json").read_text())
    for name,digest in previous["files"].items():
        assert hashlib.sha256((out/"GA08"/name).read_bytes()).hexdigest()==digest,name
    parent_receipt=json.loads((ROOT/"notes/ga-06/transport-receipt.json").read_text())
    factor_path=ROOT/"notes/ga-05/affine-factor.json"
    assert hashlib.sha256(factor_path.read_bytes()).hexdigest()==parent_receipt["factor_sha256"]
    assert t.bind(ROOT)==parent_receipt["source_binding"]
    data=t.build();factor=t.read_factor(factor_path,data);old=t.cert_stats(data,factor)
    assert old==parent_receipt["old"]
    raw=t.raw_coefficients(data,factor)
    keys={",".join(map(str,w)):int(c) for w,c in raw.items()}
    digest=hashlib.sha256("".join(k+":"+str(keys[k])+"\n" for k in sorted(keys)).encode("ascii")).hexdigest()
    assert digest==previous["raw_sha256"]
    roots,areas,forest=rotation_forest_with_parents()
    root_cost,prove=make_normalizer(roots,areas,forest)
    stats=defaultdict(int);classes=[]
    def observe(j,words,root,net,coeff,arcs):
        assert j==len(classes)
        paths=class_paths(words,arcs,root_cost,prove,stats)
        assert len(paths)==len(arcs)
        # Confirm the complete row and the actual GA08 class ordering.
        b=[int(raw[w]) for w in words];b[root]-=net;assert b==coeff
        for i,k,m,c in arcs:b[i]-=m;b[k]+=m
        assert not any(b)
        classes.append(paths)
    total,star,residual,counts=t.transport(data,raw,observer=observe)
    assert total==parent_receipt["area_numerator"]==stats["weighted_cost"]
    assert counts==parent_receipt["transport"] and stats["arcs"]==29905 and len(classes)==21591
    (folder/"PathKernel.lean").write_text((ROOT/"notes/ga-10/PathKernel.lean").read_text())
    table_source(folder)
    names=[];batches=0
    for i,start in enumerate(range(0,len(classes),512)):
        name,n=write_shard(folder,i,classes[start:start+512]);names.append(name);batches+=n
    qualified=["GA10."+n for n in names]
    lines=[*(f"import {n}" for n in qualified),"namespace GA10.Total",
           f"def allPaths : Bool := ({arr(n+'.shardOK' for n in qualified)} : List Bool).all id",
           "theorem allPathsChecked : allPaths = true := by",
           "  simp [allPaths, "+", ".join(n+".shardChecked" for n in qualified)+"]",
           "end GA10.Total","#audit_closed_axioms GA10.Total.allPathsChecked"]
    (folder/"Total.lean").write_text("\n".join(lines)+"\n")
    receipt={"status":"PASS_GA10_EXPLICIT_PATH_EXPORT","factor_sha256":parent_receipt["factor_sha256"],
        "raw_sha256":digest,"inherited_lean_files_verified":len(previous["files"]),
        "relators":len(RELS),"classes":len(classes),"rotation_forest_edges":133456,
        "rules":sum(map(len,RULES.values())),"shards":len(names),"batches":batches,
        "stats":dict(stats),"normalizer_paths":prove.cache_info().currsize,
        "files":{f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in sorted(folder.glob("*.lean"))},
        "scope":"Every arc is explicitly a product of conjugates of costed relators; primitive relator defect bounds remain the source-bound GA03/04 interface."}
    (out/"ga10-export-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt,indent=2))
if __name__=="__main__":main()
