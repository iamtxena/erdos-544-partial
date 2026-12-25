"""Bron-Kerbosch enumeration of all maximal independent sets of F.
Test Lemma 1 with all five certificates on up to 12 oriented cycles per host."""
import json, random, itertools as it, sys
from pathlib import Path
if not __debug__: raise SystemExit("do not run with -O")
def mk(n,E):
    N={i:set() for i in range(n)}
    for a,b in E: N[a].add(b); N[b].add(a)
    return N
def maxind(N):
    V=set(N); C={v:V-N[v]-{v} for v in V}; out=[]
    def bk(R,P,X):
        if not P and not X: out.append(frozenset(R)); return
        u=max(P|X,key=lambda z:len(P&C[z]))
        for v in list(P-C[u]):
            bk(R|{v},P&C[v],X&C[v]); P=P-{v}; X=X|{v}
    bk(set(),V,set()); return out
def alpha(N): return max(map(len,maxind(N)))
def alpha_mis(N):
    # branch on max degree vertex
    def go(S):
        if not S: return 0
        v=min(S,key=lambda z:len(N[z]&S)); d=len(N[v]&S)
        if d<=1: return 1+go(S-N[v]-{v})
        v=max(S,key=lambda z:len(N[z]&S))
        return max(go(S-{v}),1+go(S-N[v]-{v}))
    return go(frozenset(N))
def trifree(N): return all(not(N[a]&N[b]) for a in N for b in N[a])
W={t:json.load(open(Path(__file__).resolve().parent / f"witnesses/F_t{t}.json")) for t in (1,2,3,4,6)}
for t,w in W.items():
    F=mk(w["n"],w["edges"]); p,q=w["p"],w["q"]; B,D=set(w["WB"]),set(w["WD"])
    assert sum(map(len,F.values()))==2*len(w["edges"]) and trifree(F) and p!=q and q not in F[p] and not F[p]&F[q]
    assert not (B&D) and not (B|D)&(F[p]|F[q]|{p,q})
    assert all(not F[x]&S for S in (B,D) for x in S)
    M=maxind(F); a=max(map(len,M)); assert a==alpha_mis(F)<=t+2
    hits=[I for I in M if len(I)==t+2 and not I&{p,q}]
    # size-f sets are maximum hence maximal; sets avoiding p and q automatically hit N(p),N(q)
    assert all(I&F[p] and I&F[q] and I&(B|D) for I in hits)
    print(t,"n",w["n"],"alpha",a,"sets",len(hits),"|WB|,|WD|",len(B),len(D),flush=True)
def glue(G,cyc,w):
    a,c,b,d=cyc; F=mk(w["n"],w["edges"]); p,q=w["p"],w["q"]
    H={("g",v):{("g",u) for u in G[v] if u not in(a,c)} for v in G if v not in(a,c)}
    H.update({("f",v):{("f",u) for u in F[v] if u not in(p,q)} for v in F if v not in(p,q)})
    for v in G:
        if v in(a,c): continue
        S=F[p] if a in G[v] else F[q] if c in G[v] else w["WB"] if b in G[v] else w["WD"] if d in G[v] else ()
        for y in S: H["g",v].add(("f",y)); H["f",y].add(("g",v))
    return H
def rnd(n,r):
    N={i:set() for i in range(n)}; P=list(it.combinations(range(n),2)); r.shuffle(P)
    for a,b in P[:r.randint(n,len(P))]:
        if not N[a]&N[b]: N[a].add(b);N[b].add(a)
    return N
def circ(n,D): return mk(n,{tuple(sorted((i,(i+d)%n))) for i in range(n) for d in D})
r=random.Random(20261225); hosts=[(circ(8,[1,4]),None),(circ(13,[1,5]),None),(circ(17,[1,3,7]) if trifree(circ(17,[1,3,7])) else circ(16,[1,4,7]),None),(circ(21,[1,3,8]),None)]
hosts+=[(rnd(r.randint(5,14),r),None) for _ in range(150)]
cnt=tight=0
for G,_ in hosts:
    if not trifree(G): continue
    al=alpha_mis(G)
    cyc=[(a,c,b,d) for a in G for c in G[a] for b in G[c]-{a} for d in (G[a]&G[b])-{c}]
    if len(cyc)>12: r.shuffle(cyc)
    for cy in cyc[:12]:
        for t,w in W.items():
            H=glue(G,cy,w); cnt+=1
            assert len(H)==len(G)+w["n"]-4 and trifree(H); x=alpha_mis(H); assert x<=al+t; tight+=x==al+t
print("glued",cnt,"with alpha exactly alpha(G)+t:",tight)
