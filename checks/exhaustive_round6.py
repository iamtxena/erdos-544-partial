"""Exhaustive small-host test of Lemmas 1 and 2, written from the text of the draft (integers only).
Hosts: every triangle-free graph on 1..7 vertices up to isomorphism.
Lemma 1: every directed, rooted 4-cycle and every certificate printed in SUBMISSION_DRAFT.md.
Lemma 2: every vertex of positive degree on no 4-cycle, even if the host has 4-cycles elsewhere.
Shards (certificates and Lemma 2) run in separate processes."""
import sys
from itertools import permutations
from multiprocessing import Pool
from pathlib import Path
if not __debug__: raise SystemExit("do not run with -O")

def bits(S):
    while S:
        yield (S & -S).bit_length() - 1
        S &= S - 1
def tri_free(N): return all(not N[i] & N[j] for i in range(len(N)) for j in bits(N[i]))
def alpha(N, S=None):
    if S is None: S = (1 << len(N)) - 1
    best = -1
    for v in bits(S):
        d = (N[v] & S).bit_count()
        if d <= 1: return 1 + alpha(N, S & ~N[v] & ~(1 << v))
        if d > best: best, w = d, v
    if best < 0: return 0
    return max(alpha(N, S & ~(1 << w)), 1 + alpha(N, S & ~N[w] & ~(1 << w)))
def canon(N):
    n = len(N); E = [(i, j) for i in range(n) for j in bits(N[i]) if i < j]
    deg = [x.bit_count() for x in N]; want = sorted(deg); best = None
    for P in permutations(range(n)):
        if any(want[P[v]] != deg[v] for v in range(n)): continue
        k = sum(1 << (min(P[i], P[j]) * n + max(P[i], P[j])) for i, j in E)
        if best is None or k < best: best = k
    return best
def hosts(top):
    level = [[0]]; out = [level]
    for n in range(1, top):
        seen = {}
        for N in level:
            for S in range(1 << n):
                if any(N[i] & S for i in bits(S)): continue
                M = [N[i] | ((S >> i & 1) << n) for i in range(n)] + [S]
                seen.setdefault(canon(M), M)
        level = list(seen.values()); out.append(level)
    assert [len(L) for L in out] == [1, 2, 3, 7, 14, 38, 107][:top]     # OEIS A006785
    return [N for L in out for N in L]
def cert(t):
    for line in (Path(__file__).resolve().parent.parent / "SUBMISSION_DRAFT.md").read_text().split('data = """')[1].split('"""')[0].splitlines():
        s, pq, B, D, rows = line.split()
        if int(s) == t:
            rows = rows.split("/"); F = [0] * len(rows)
            for i, r in enumerate(rows):
                for c in r.replace("-", ""): j = int(c, 36); F[i] |= 1 << j; F[j] |= 1 << i
            m = lambda x: sum(1 << int(c, 36) for c in x)
            return F, int(pq[0], 36), int(pq[1], 36), m(B), m(D)
def drop(N, gone):
    """Delete vertices by renumbering."""
    keep = [v for v in range(len(N)) if not gone >> v & 1]
    return [sum(1 << i for i, u in enumerate(keep) if N[v] >> u & 1) for v in keep]
def lemma1(G, a, c, b, d, F, p, q, B, D):
    n = len(G); H = list(G) + [x << n for x in F]
    for x in range(n):
        S = F[p] if G[a] >> x & 1 else F[q] if G[c] >> x & 1 else B if G[b] >> x & 1 else D if G[d] >> x & 1 else 0
        if x in (a, c): continue
        for y in bits(S): H[x] |= 1 << n + y; H[n + y] |= 1 << x
    return drop(H, 1 << a | 1 << c | 1 << n + p | 1 << n + q)
def lemma2(G, v):
    n = len(G); U = list(bits(G[v])); d = len(U); x, y = n + d, n + d + 1; H = list(G) + [0] * (d + 2)
    def join(i, j): H[i] |= 1 << j; H[j] |= 1 << i
    for i, u in enumerate(U):
        for z in bits(G[u] & ~(1 << v)): join(n + i, z)
        for j in range(d):
            if j != i: join(u, n + j)
        join(u, x); join(n + i, y)
    join(x, y)
    return drop(H, 1 << v)
def on_c4(G, v): return any(u != v and (G[u] & G[v]).bit_count() > 1 for u in range(len(G)))
def shard(job):
    t, top, empty = job; cnt = bad = mixed = 0
    C = cert(t) if t else None
    if empty: C = C[:3] + (0, 0)
    for G in hosts(top):
        s = alpha(G); n = len(G)
        if t:
            for a in range(n):
                for c in bits(G[a]):
                    for b in bits(G[c] & ~(1 << a)):
                        for d in bits(G[a] & G[b] & ~(1 << c)):
                            H = lemma1(G, a, c, b, d, *C); cnt += 1
                            bad += not (tri_free(H) and len(H) == n + len(C[0]) - 4 and alpha(H) <= s + t)
        else:
            for v in range(n):
                if G[v] and not on_c4(G, v):
                    H = lemma2(G, v); cnt += 1; mixed += any(on_c4(G, u) for u in range(n))
                    bad += not (tri_free(H) and len(H) == n + G[v].bit_count() + 1 and alpha(H) <= s + 1)
    return t, cnt, bad, mixed
if __name__ == "__main__":
    if "--self-test" in sys.argv:        # emptied W sets must break the bound on some small host
        r = shard((1, 6, True)); print("emptied W, t=1: violations", r[2], "of", r[1]); assert r[2] > 0
    else:
        with Pool(3) as P:
            for t, c, bad, mixed in P.imap(shard, [(t, 7, False) for t in (6, 4, 3, 2, 1, 0)]):
                print(f"Lemma 1, t={t}: {c} gluings, {bad} violations" if t else
                      f"Lemma 2: {c} vertices ({mixed} in hosts with a 4-cycle elsewhere), {bad} violations", flush=True)
                assert c and not bad
        print("EXHAUSTIVE CHECK PASSED")
