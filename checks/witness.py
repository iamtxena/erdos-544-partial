#!/usr/bin/env python3
"""Exact verifier (standard library, integers only) for the gluing data in witnesses/F_t*.json.
  python3 verify.py             certificates, sample gluings, threshold arithmetic
  python3 verify.py --self-test planted invalid data must be rejected
"""
import sys, json, random, itertools as it
from math import isqrt
from pathlib import Path
HERE = Path(__file__).resolve().parent
GAIN = {1: 4, 2: 8, 3: 13, 4: 18, 6: 30}     # t: certified gain |F|-4
G5 = GAIN[4] + GAIN[1]                      # t=5 by composition
COUNTS = {1: (11, 2), 2: (22, 7), 3: (41, 30), 4: (61, 124), 6: (132, 1228)}

def bits(S):
    while S:
        b = S & -S; yield b.bit_length() - 1; S ^= b
def adjacency(n, edges):
    adj = [0] * n; seen = set()
    for a, b in edges:
        assert type(a) is int and type(b) is int and 0 <= a < n and 0 <= b < n and a != b, "bad edge"
        assert (min(a, b), max(a, b)) not in seen, "repeated edge"
        seen.add((min(a, b), max(a, b))); adj[a] |= 1 << b; adj[b] |= 1 << a
    return adj
def triangle_free(adj): return all(not adj[a] & adj[b] for a in range(len(adj)) for b in bits(adj[a]))
def independent(adj, S): return all(not adj[v] & S for v in bits(S))
def independent_sets(adj, cand, size):
    """All independent sets of exactly this size inside cand."""
    if size == 0: yield 0; return
    while cand.bit_count() >= size:
        b = cand & -cand; cand ^= b
        for J in independent_sets(adj, cand & ~adj[b.bit_length() - 1], size - 1): yield J | b
def has_independent(adj, size):
    return next(independent_sets(adj, (1 << len(adj)) - 1, size), None) is not None
def alpha(adj):
    a = 0
    while has_independent(adj, a + 1): a += 1
    return a
def mask(L): return sum(1 << v for v in set(L))

def check_F(w):
    """Validate a certificate and count the size-f sets subject to the hitting test."""
    assert all(type(w[k]) is int for k in ("n", "gain", "t", "p", "q")), "noninteger field"
    n, t, p, q = w["n"], w["t"], w["p"], w["q"]; f = t + 2
    assert t in GAIN and n - 4 == w["gain"] == GAIN[t], "wrong order or gain"
    for S in (w["WB"], w["WD"]):
        assert type(S) is list and all(type(v) is int and 0 <= v < n for v in S), "bad W vertex"
        assert len(set(S)) == len(S), "repeated W vertex"
    adj = adjacency(n, w["edges"]); full = (1 << n) - 1
    assert p != q and 0 <= p < n and 0 <= q < n
    assert triangle_free(adj), "F has a triangle"
    assert not has_independent(adj, f + 1), "alpha(F) > t+2"
    assert not adj[p] >> q & 1 and not adj[p] & adj[q], "p,q adjacent or with a common neighbour"
    WB, WD = mask(w["WB"]), mask(w["WD"]); pq = 1 << p | 1 << q
    assert not (WB | WD) & (adj[p] | adj[q] | pq) and not WB & WD, "W sets not disjoint"
    assert independent(adj, WB) and independent(adj, WD), "W set not independent"
    c = 0
    for I in independent_sets(adj, full & ~pq, f):
        # Otherwise p or q could be added, contradicting the preceding bound.
        assert I & adj[p] and I & adj[q]
        c += 1; assert I & (WB | WD), "hitting condition fails"
    return c

def find_c4(adj):
    """a,c,b,d in cyclic order: a,b share neighbours c,d."""
    for a, b in it.combinations(range(len(adj)), 2):
        L = list(bits(adj[a] & adj[b]))
        if len(L) >= 2: return a, L[0], b, L[1]
def glue(G, cyc, w):
    a, c, b, d = cyc; n = len(G); F = adjacency(w["n"], w["edges"]); p, q = w["p"], w["q"]
    V = [("G", v) for v in range(n) if v not in (a, c)] + [("F", v) for v in range(w["n"]) if v not in (p, q)]
    ix = {v: i for i, v in enumerate(V)}; E = []
    for s, X in (("G", G), ("F", F)):
        E += [(ix[s, u], ix[s, v]) for u in range(len(X)) for v in bits(X[u]) if u < v and (s, u) in ix and (s, v) in ix]
    for v in range(n):
        if v in (a, c): continue
        N = G[v]; S = 0
        if N >> a & 1: S = F[p]
        elif N >> c & 1: S = F[q]
        elif N >> b & 1: S = mask(w["WB"])
        elif N >> d & 1: S = mask(w["WD"])
        E += [(ix["G", v], ix["F", y]) for y in bits(S)]
    return adjacency(len(V), E)
def star_step(G, v):
    """C4-free G: delete v, double its d neighbours, add x,y; gain d+1, cost 1."""
    n = len(G); U = list(bits(G[v])); d = len(U); keep = [u for u in range(n) if u != v]
    ix = {u: i for i, u in enumerate(keep)}; m = len(keep); x, y = m + d, m + d + 1
    E = [(ix[a], ix[b]) for a in keep for b in bits(G[a]) if a < b and b != v] + [(x, y)]
    for i, u in enumerate(U):
        E += [(m + i, ix[z]) for z in bits(G[u]) if z != v] + [(x, ix[u]), (y, m + i)]
        E += [(ix[u], m + j) for j in range(d) if j != i]
    return adjacency(m + d + 2, E)

def random_host(n, rng, c4):
    adj = [0] * n; P = list(it.combinations(range(n), 2)); rng.shuffle(P); stop = rng.randint(n, len(P))
    for a, b in P[:stop]:
        if adj[a] & adj[b]: continue
        if not c4 and any((adj[z] & ~(1 << a)) & adj[b] for z in bits(adj[a])): continue  # closes a C4
        adj[a] |= 1 << b; adj[b] |= 1 << a
    return adj
def circulant(n, D): return adjacency(n, sorted({tuple(sorted((i, (i + d) % n))) for i in range(n) for d in D}))

def samples(W):
    rng = random.Random(544); cnt = 0
    hosts = [circulant(8, [1, 4]), circulant(13, [1, 5]), circulant(4, [1])]
    while len(hosts) < 40:
        G = random_host(rng.randint(5, 12), rng, True)
        if find_c4(G): hosts.append(G)
    for G in hosts:
        assert triangle_free(G) and find_c4(G) is not None
        al = alpha(G)
        for t, w in W.items():
            if t > 4 and len(G) > 8: continue
            H = glue(G, find_c4(G), w); cnt += 1
            assert triangle_free(H) and len(H) == len(G) + GAIN[t] and not has_independent(H, al + t + 1), "gluing"
    pet = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    hosts = [adjacency(10, pet)] + [random_host(rng.randint(5, 13), rng, False) for _ in range(60)]; star = 0
    for G in hosts:
        assert find_c4(G) is None and triangle_free(G); al = alpha(G)
        for v in range(len(G)):
            d = G[v].bit_count()
            if d == 0: continue
            H = star_step(G, v); star += 1
            assert triangle_free(H) and len(H) == len(G) + d + 1 and not has_independent(H, al + 2), "star step"
            assert d < 2 or find_c4(H) is not None
    return cnt, star

def thresholds(W):
    """Finite arithmetic for the saturated-host argument in the draft."""
    base = W[1]
    F = adjacency(base["n"], base["edges"])
    assert len(F) == 8 and find_c4(F) == (0, 3, 1, 5)
    assert len(F) + GAIN[1] >= 12 > 1 + 3**2
    for d in (4, 5, 6):
        assert d*d - 2*d != 0 and isqrt(4*d - 3)**2 != 4*d - 3
    g = {0: 0, **GAIN, 5: G5}
    assert G5 == 22
    assert [5 + g[t-1] for t in range(1, 5)] == [5, 9, 13, 18]
    assert all(5 + g[t-1] >= GAIN[t] for t in range(1, 5))
    assert 8 + g[5] == GAIN[6]

def reject_number(s):
    raise ValueError(f"noninteger JSON number: {s}")

def load():
    return {t: json.loads((HERE / f"witnesses/F_t{t}.json").read_text(),
                          parse_float=reject_number, parse_constant=reject_number) for t in GAIN}
def main():
    W = load()
    for t, w in W.items():
        assert w["t"] == t
        c = check_F(w)
        assert c > 0 and (len(w["edges"]), c) == COUNTS[t], "certificate table mismatch"
        print(f"t={t}: |F|={w['n']} edges={len(w['edges'])} alpha(F)={t+2} gain={w['n']-4}; {c} maximum sets hit")
    print("sample gluings / star steps:", *samples(W)); thresholds(W); print("ALL CHECKS PASSED")
def self_test():
    W = load(); bad = 0
    def reject(w, why):
        nonlocal bad
        try: check_F(w)
        except AssertionError as e:
            assert str(e) == why, (str(e), why); bad += 1; print("rejected:", why); return
        raise SystemExit("planted invalid witness was accepted: " + why)
    w = W[3]
    assert check_F(w) == 30
    unhit = {**w, "WB": [], "WD": []}
    reject(unhit, "hitting condition fails")
    # This mutation breaks the conclusion for the very same gluing rule.
    host = circulant(13, [1, 5])
    cycle = (0, 5, 4, 12)
    assert find_c4(host) == cycle and triangle_free(host) and alpha(host) == 4
    assert alpha(glue(host, cycle, w)) == 7
    broken = glue(host, cycle, unhit)
    assert triangle_free(broken) and alpha(broken) == 8
    print("empty W sets on the 13-vertex host: alpha rises from 7 to 8")
    reject({**w, "edges": w["edges"][1:]}, "alpha(F) > t+2")
    reject({**w, "edges": w["edges"] + [sorted((w["p"], w["q"]))]}, "p,q adjacent or with a common neighbour")
    adj = adjacency(17, w["edges"]); e = next([a, b] for a, b in it.combinations(range(17), 2) if not adj[a] >> b & 1 and adj[a] & adj[b])
    reject({**w, "edges": w["edges"] + [e]}, "F has a triangle")
    reject({**w, "WD": w["WB"]}, "W sets not disjoint")
    reject({**w, "gain": 14}, "wrong order or gain")
    reject({**w, "WB": [False, 7, 12]}, "bad W vertex")
    assert bad == 7; print("SELF-TEST PASSED")
if __name__ == "__main__":
    if not __debug__: raise SystemExit("do not run with -O")
    self_test() if "--self-test" in sys.argv else main()
