"""Independent exact check using all possible outside traces on the deleted subgraph.
Optional argument: rolottr's gadgets.json (or - for stdin).
"""
import json
import sys
from functools import cache
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent

if not __debug__:
    raise SystemExit("do not run with -O")


def graph(n, edges):
    adj = [set() for _ in range(n)]
    for x, y in edges:
        assert 0 <= x < n and 0 <= y < n and x != y and y not in adj[x]
        adj[x].add(y)
        adj[y].add(x)
    assert all(adj[x].isdisjoint(adj[y]) for x in range(n) for y in adj[x])
    return adj


def counter(adj):
    """Return (independence number, number of maximum independent sets)."""
    @cache
    def solve(S):
        if not S:
            return 0, 1
        v = max(S, key=lambda u: len(S & adj[u]))
        if S.isdisjoint(adj[v]):
            return len(S), 1
        T = S - {v}
        a, c = solve(T)
        b, d = solve(T - adj[v])
        if a == b + 1:
            return a, c + d
        return (a, c) if a > b + 1 else (b + 1, d)
    return solve


def subsets(S):
    for k in range(len(S) + 1):
        for T in combinations(S, k):
            yield frozenset(T)


def independent(adj, S):
    return all(adj[x].isdisjoint(S) for x in S)


def replacement(K, Q, t, contact):
    """Check all independent traces and every family thereof, including no traces."""
    V, U = frozenset(range(len(K))), frozenset(range(len(Q)))
    traces = [T for T in subsets(V) if T and independent(K, T)]
    assert set(contact) == set(traces)
    for T, X in contact.items():
        assert X <= U and independent(Q, X)
        for R, Y in contact.items():
            assert T & R or not X & Y
    old, new = counter(K), counter(Q)
    total = 0
    for family in subsets(traces):
        blocked = frozenset().union(*family)
        hit = frozenset().union(*(contact[T] for T in family))
        assert new(U - hit)[0] <= old(V - blocked)[0] + t, (t, family)
        total += 1
    return total


def check_main(w):
    # Cycle shores (a,b)=(0,1), (c,d)=(2,3). The replacement is F + pq,
    # identifying retained d with p and b with q. Outside traces see them as before.
    n, t, p, q = (w[k] for k in ("n", "t", "p", "q"))
    B, D = set(w["WB"]), set(w["WD"])
    F = graph(n, w["edges"])
    V = frozenset(range(n))
    count = counter(F)
    assert p != q and p in V and q in V and q not in F[p] and not F[p] & F[q]
    assert not B & D and B | D <= V - {p,q} - F[p] - F[q]
    assert independent(F, B) and independent(F, D)
    a, ways = count(V)
    f, hits = count(V - {p,q})
    left = count(V - {p,q} - B - D)[0]
    assert a == f == t + 2 and left < f
    assert (ways, hits) == {1:(10,2), 2:(27,7), 3:(82,30), 4:(272,124), 6:(2592,1228)}[t]
    K = graph(4, [(0,2),(2,1),(1,3),(3,0)])
    Q = graph(n, w["edges"] + [[p,q]])
    contact = {frozenset(key): val for key, val in [
        ((0,), F[p]), ((1,), B | {q}), ((0,1), F[p] | {q}),
        ((2,), F[q]), ((3,), D | {p}), ((2,3), F[q] | {p})]}
    families = replacement(K, Q, t, contact)
    assert families == 64
    print(f"t={t} alpha={a} maximum={ways} avoiding p,q={hits} after W deletion={left} families={families}")


def by_label(K, labels):
    return {T: {j for j, i in enumerate(labels) if i in T}
            for T in subsets(range(len(K))) if T and independent(K, T)}


def draft_witnesses():
    """Compare the public, base-36 data with the JSON without running Markdown code."""
    doc = (HERE.parent / "SUBMISSION_DRAFT.md").read_text()
    data = doc.split('data = """', 1)[1].split('"""', 1)[0]
    def digits(s):
        return [int(c, 36) for c in s]
    for line in data.splitlines():
        t, pair, X, Y, rows = line.split()
        p, q = digits(pair)
        rows = rows.split("/")
        edges = [[i,j] for i,row in enumerate(rows) if row != "-" for j in digits(row)]
        yield dict(t=int(t), n=len(rows), gain=len(rows)-4, p=p, q=q,
                   WB=digits(X), WD=digits(Y), edges=edges)


def check_p4(data):
    """Optional independent verification of the cited P4 data. No external code."""
    K = graph(4, data["p4_edges"])
    assert K == [{1},{0,2},{1,3},{2}]
    gains = {}
    for w in data["gadgets"]:
        t, n = w["m"], w["n"]
        if t < 6:
            labels, edges = w["part"], w["edges"]
        else:
            assert w["cyclic_parent"] == dict(order=35, distances=[1,7,11,16], deleted_vertex=0)
            edges = [(i,j) for i,j in combinations(range(34),2)
                     if min(j-i, 35-j+i) in {1,7,11,16}]
            labels = [4]*34
            for i in range(4):
                for v in w["interface_sets_in_Z35"][f"A{i}"]:
                    assert 1 <= v <= 34 and labels[v-1] == 4
                    labels[v-1] = i
        assert len(labels) == n and n - 4 == w["gain"]
        assert replacement(K, graph(n, edges), t, by_label(K, labels)) == 128
        gains[t] = n - 4
    assert gains == {2:8,3:12,4:17,5:22,6:30}
    print("P4 gains", gains)


if __name__ == "__main__":
    for t, printed in zip((1,2,3,4,6), draft_witnesses(), strict=True):
        w = json.loads((HERE / f"witnesses/F_t{t}.json").read_text())
        assert w["t"] == t and w == printed
        check_main(w)
    if len(sys.argv) > 1:
        check_p4(json.loads(sys.stdin.read() if sys.argv[1] == "-" else Path(sys.argv[1]).read_text()))
