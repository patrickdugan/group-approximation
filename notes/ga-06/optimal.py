"""Exact integral min-cost transport for tiny proof classes."""
from heapq import heappush,heappop

def mincost(coeff,dist):
    """Return a feasible integral plan and its cost, with dual optimality check."""
    p=[i for i,x in enumerate(coeff) if x>0]
    q=[i for i,x in enumerate(coeff) if x<0]
    n=len(coeff);src=n;sink=n+1;N=n+2
    total=sum(coeff[i] for i in p)
    assert total==-sum(coeff[i] for i in q)
    if not total:return 0,[],0
    adj=[[] for _ in range(N)]
    def add(u,v,cap,c):
        a=[v,len(adj[v]),cap,c];b=[u,len(adj[u]),0,-c]
        adj[u].append(a);adj[v].append(b);return a
    for i in p:add(src,i,coeff[i],0)
    for j in q:add(j,sink,-coeff[j],0)
    arcs=[]
    # One unit of slack keeps the forward arc residual, allowing a clean
    # complementary-slackness test even if a single arc carries all mass.
    for i in p:
        for j in q:
            c=int(dist[i,j]);arcs.append((i,j,c,add(i,j,total+1,c)))
    pot=[0]*N;remain=total;iterations=0
    while remain:
        ds=[None]*N;prev=[None]*N;ds[src]=0;heap=[(0,src)]
        while heap:
            d,u=heappop(heap)
            if ds[u]!=d:continue
            for k,(v,rev,cap,c) in enumerate(adj[u]):
                if cap==0:continue
                rc=c+pot[u]-pot[v];assert rc>=0
                nd=d+rc
                if ds[v] is None or nd<ds[v]:
                    ds[v]=nd;prev[v]=(u,k);heappush(heap,(nd,v))
        assert ds[sink] is not None
        # Give unreachable vertices the largest finite distance; this keeps
        # all residual reduced costs nonnegative, including unreachable tails.
        mx=max(d for d in ds if d is not None)
        for v in range(N):pot[v]+=mx if ds[v] is None else ds[v]
        v=sink;amount=remain;path=[]
        while v!=src:
            u,k=prev[v];a=adj[u][k];amount=min(amount,a[2]);path.append((u,k));v=u
            assert len(path)<=N
        assert amount>0
        for u,k in path:
            a=adj[u][k];v,rev=a[:2];a[2]-=amount;adj[v][rev][2]+=amount
        remain-=amount;iterations+=1
    # Independent primal/dual certificate: a feasible transportation matrix,
    # dual potentials alpha_i=-pot[i], beta_j=pot[j], and equality on used arcs.
    flow=coeff[:];cost=0;plan=[]
    for i,j,c,a in arcs:
        amount=total+1-a[2];assert 0<=amount<=total
        assert pot[j]-pot[i]<=c
        if amount:
            assert pot[j]-pot[i]==c
            flow[i]-=amount;flow[j]+=amount;cost+=amount*c;plan.append((i,j,amount))
    assert not any(flow)
    dual=-sum(x*pot[i] for i,x in enumerate(coeff));assert dual==cost
    return cost,plan,iterations
