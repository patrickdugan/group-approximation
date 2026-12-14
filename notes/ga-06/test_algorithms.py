"""Deterministic small exact control problems for the GA-06 verifier."""
from itertools import permutations
from random import Random
from heapq import heappush,heappop
import json
import numpy as np
from optimal import mincost
from transport import shortest_paths

rng=Random(606)
count=0
for _ in range(64):
    n=6
    a=np.array([[0 if i==j else rng.randrange(1,40) for j in range(n)] for i in range(n)],dtype=np.int64)
    a=np.minimum(a,a.T)
    d,p=shortest_paths(a)
    # Independent all-source integer Dijkstra with checked predecessor paths.
    for i in range(n):
        ds=[None]*n;ds[i]=0;heap=[(0,i)]
        while heap:
            v,u=heappop(heap)
            if v!=ds[u]:continue
            for j in range(n):
                z=v+int(a[u,j])
                if ds[j] is None or z<ds[j]:ds[j]=z;heappush(heap,(z,j))
        assert list(d[i])==ds
        for j in range(n):
            k=j;c=0;steps=0
            while k!=i:
                t=int(p[i,k]);c+=int(a[t,k]);k=t;steps+=1;assert steps<=n
            assert c==ds[j]
    supply=[rng.randrange(1,3) for _ in range(3)];mass=sum(supply)
    # Distribute demand across three nodes, allowing zero demands.
    demand=[0]*3
    for j in range(mass):demand[rng.randrange(3)]+=1
    coeff=supply+[-v for v in demand]
    left=[i for i,v in enumerate(supply) for _ in range(v)]
    right=[j+3 for j,v in enumerate(demand) for _ in range(v)]
    brute=min(sum(int(d[i,j]) for i,j in zip(left,pmt)) for pmt in permutations(right))
    got,plan,_=mincost(coeff,d);assert got==brute
    count+=1
# Explicit greedy trap in a metric on four vertices, shortest path closure.
a=np.array([[0,10,1,3],[10,0,3,9],[1,3,0,10],[3,9,10,0]],dtype=np.int64)
d,_=shortest_paths(a)
assert int(d[0,2]+d[1,3])==8
assert mincost([1,1,-1,-1],d)[0]==6
# Also check zero-mass behavior.
assert mincost([0]*4,d)==(0,[],0)
print(json.dumps({'status':'PASS','brute_force_transport_cases':count,'dijkstra_source_checks':count*6,'predecessor_path_checks':count*36,'greedy_traps':1,'zero_mass_cases':1}))
