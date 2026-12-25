# Erdős #544 — A gain of 13 over three triangle Ramsey steps

**Problem** [Erdős #544](https://www.erdosproblems.com/544)  
**Submission type** Partial result  
**Public name** Txena

## Summary

Write $R_k=R(3,k)$, the least order at which every triangle-free graph has an independent set of size $k$. Erdős and Sós ask whether $R_{k+1}-R_k$ tends to infinity and whether it is $o(k)$. We prove that for every integer $k\ge4$,
$$
R_{k+3}-R_k\ge13.
$$
This three-step bound is the only result proposed as new here.
Since $13>3\cdot4$, every three consecutive gaps starting at $k\ge4$ include a gap of at least five.

**Only the bound 13 is proposed as new.** The best earlier three-step guarantee we found is 12, from both [Zifan Yang’s composition bound](https://doi.org/10.5281/zenodo.25314089) (first posted 12 December 2026) and [Nicolas Fernando Martini’s December 24 submission](https://erdosproblemaday.com/submission/6kuwwg). As a supporting result we also prove $R_{k+4}-R_k\ge18$ for $k\ge4$, but the bound 18 is **not new**. Yang’s inequality gives it for $k\ge5$, and $R_8-R_4=28-9=19$ covers $k=4$. We give a different proof. Martini’s bounds start at $k=3$, where the three- and four-step differences are exactly 12 and 17. Our proof uses a 4-cycle and a finite condition on an auxiliary graph. If the starting graph still has no 4-cycle after adding as many edges as possible without creating triangles, a known construction at a vertex of high degree suffices.

## Theorem and exact data

For every $k\ge4$ and $t$ in the table, $R_{k+t}\ge R_k+g_t$.

| Steps $t$ | Gain $g_t$ | Earlier guarantee on this range | Vertices of $F$ | Edges of $F$ | $\alpha(F)$ | Maximum sets avoiding $p,q$ |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 4 | 4 | 8 | 11 | 3 | 2 |
| 2 | 8 | 8 | 12 | 22 | 4 | 7 |
| 3 | **13** | 12 | 17 | 41 | 5 | 30 |
| 4 | 18 (known) | 18 | 22 | 61 | 6 | 124 |
| 5 | 22 (superseded) | **23** | — | — | — | — |
| 6 | 30 | 30 | 34 | 132 | 8 | 1228 |

The last column counts independent sets of size $\alpha(F)$ containing neither $p$ nor $q$. Each meets $W_B\cup W_D$ as defined below. The five-step row follows by adding the four- and one-step bounds, and is weaker than Yang’s 23. “Earlier guarantee” is the best bound we found for all $k\ge4$, using exact values where a cited theorem starts later.

## Relation to earlier work

* [Yang, Theorem 1](https://github.com/wuqingnoeyu-alt/ramsey-gap-and-perfect-numbers/blob/75a64ad6/paper/ramsey.tex) proves $R_{s+t-1}\ge R_s+R_t+s-1$ for $2\le s\le t$, $t\ge4$, with a Lean proof. Hence $R_{k+m}-R_k\ge R_{m+1}+m$ for $k\ge\max(4,m+1)$, which is $4,8,12,18,23,29$ for $m=1,\ldots,6$. For $m=4,k=4$ and $m=5,k=4,5$ the known values give at least $19$, $27$ and $26$, the last from $R_{10}\ge40$. An earlier version of this draft missed this preprint and wrongly presented 18 as an improvement.
* The comparison also uses the [one-step gain of four](https://github.com/1337isnot1337/solved-conjectures/blob/3d99feb38af02a7fb82434e3ae9b383af539c1b7/results/erdos-544-ramsey-gaps/PROOF.md) for $k\ge4$ and [Martini’s path construction, Theorem 3](https://github.com/rolottr/erdos-544-ramsey-p4-gadgets/blob/144ac5c6eacbae1d437d2a5ff48d020d06200e35/README.md) for $k\ge3$. Martini already gives **30 in six steps**. Our six-step result is an independent derivation on the smaller range $k\ge4$. Taking sums of the cited bounds, including Yang’s, does not increase the comparison column.
* The classical common-subgraph bound gives $R_{k+t}-R_k\ge R_{t+1}+t-1$ when $k\ge t+1$. The restriction permits a common independent $t$-set. See [Radziszowski, DS1.18, §2.3(h)](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf#page=12) and [Gyárfás, Sebő and Trotignon, Proposition 3.17](https://arxiv.org/pdf/1108.3444#page=16). In particular this gives 11, 17 and 28 for $t=3,4,6$ in its stated range.
* [Zhu, Xu and Radziszowski, Construction 5 and Corollary 6](https://www.sciencedirect.com/science/article/pii/S0166218X16302682) already give the order and independence estimate of Lemma 1 for the parameters used here when **both** graphs have a nonadjacent pair with no common neighbor. Their general construction loses the common neighbors of the chosen pairs. For example, the required pair in a Ramsey extremal graph is available if an edge can be added without a triangle, or after deleting an edge whose removal preserves the independence bound. Lemma 1 handles a 4-cycle even when neither operation is available. It deletes an adjacent pair and uses two extra independent sets to handle the resulting obstruction.

## Lemma 1. Gluing at a 4-cycle

Graphs are finite and simple. Write $N(v)$ for the open neighborhood and $\alpha$ for the independence number. Fix an integer $f\ge2$ and let $F$ be triangle-free with $\alpha(F)\le f$. Choose distinct nonadjacent $p,q$ in $F$ with no common neighbor, and disjoint independent sets $W_B,W_D$ outside $\{p,q\}\cup N_F(p)\cup N_F(q)$. Require
$$
\alpha\big(F-(\{p,q\}\cup W_B\cup W_D)\big)<f. \tag{1}
$$
Equivalently, every independent $f$-set avoiding $p,q$ must meet $W_B\cup W_D$. Such a set automatically meets both $N_F(p)$ and $N_F(q)$, since otherwise we could add $p$ or $q$.

If a triangle-free $G$ contains a cycle $a,c,b,d$ in this order, we can construct a triangle-free $H$ with
$$
|V(H)|=|V(G)|+|V(F)|-4,\qquad
\alpha(H)\le\alpha(G)+f-2.
$$

**Proof.** The cycle has no chords. Start with disjoint copies of $G-\{a,c\}$ and $F-\{p,q\}$. Join each remaining vertex $x$ of $G$ to the indicated set in $F$ using the **first** applicable row. Leave all other vertices without cross edges.

| Condition in $G$ | Class | New neighbors |
|---|---|---|
| $x\in N_G(a)$ | A | $N_F(p)$ |
| $x\in N_G(c)$ | C | $N_F(q)$ |
| $x\in N_G(b)$ | B | $W_B$ |
| $x\in N_G(d)$ | D | $W_D$ |

Each class is independent since its vertices share a neighbor in $G$. Each new neighbor set is independent, and the four sets are pairwise disjoint. Thus a triangle with one vertex on the $G$ side would require an edge inside a new neighbor set. A triangle with two would require adjacent vertices in one class. The two induced parts are triangle-free.

Split an independent set of $H$ into its old part $J$ and its part $L$ in $F$. Put $s=\alpha(G)$. The neighborhoods of $a,c$ are disjoint since $ac$ is an edge. Thus if $J$ misses A we can add $a$ to $J$ in $G$, and if $J$ meets A we can add $p$ to $L$ in $F$. The analogous statements hold for C with $c,q$.

* If $J$ meets both A and C, we can add both $p,q$ to $L$, giving $|L|\le f-2$ and $|J|\le s$.
* If $J$ meets just one of A and C, then $|L|\le f-1$ and $|J|\le s-1$.
* If $J$ misses both, then $|J|\le s-1$. The only possible excess occurs at $|J|=s-1$ and $|L|=f$. Now $b$ belongs to C and $d$ to A, so neither belongs to $J$. If $J$ missed $N_G(b)$, then $J\cup\{a,b\}$ would be independent of size $s+1$. Since $J$ misses A and C, the vertex in $N_G(b)$ must belong to B. Applying the same argument to $\{c,d\}$ gives a vertex in D, since $N_G(b)$ and $N_G(d)$ are disjoint by the edge $bd$. Hence $L$ avoids both $W_B,W_D$, contradicting (1).

The order follows from the four deletions. $\square$

## Lemma 2. A vertex on no 4-cycle

We use the full degree-dependent construction in the [earlier one-step proof](https://github.com/1337isnot1337/solved-conjectures/blob/3d99feb38af02a7fb82434e3ae9b383af539c1b7/results/erdos-544-ramsey-gaps/PROOF.md#when-the-graph-has-no-four-cycle), which credits [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/blob/62d8b7544649e3f637e1d869b1c4a46bed2f9795/proofs/Erdos544.erdos_544.parts.i.R2.H2.lean#L54-L88).

Let $v$ have degree $d\ge1$ in a triangle-free graph and lie on no 4-cycle. There is a triangle-free graph with $d+1$ additional vertices and independence number at most one larger.

**Proof.** Write $u_1,\ldots,u_d$ for the neighbors of $v$. They are independent and the sets $N_i=N(u_i)\setminus\{v\}$ are pairwise disjoint, since an overlap gives a 4-cycle through $v$. Delete $v$, keep the $u_i$, and add $u'_1,\ldots,u'_d,x,y$. Give $u'_i$ the outside neighbors $N_i$. Between $\{u_i\}\cup\{y\}$ and $\{u'_i\}\cup\{x\}$ add all edges except $u_i u'_i$. The order increases by $-1+d+2$. This bipartite part has no triangle. Each outside vertex sees at most a single nonadjacent pair $u_i,u'_i$, and each $N_i$ is independent, excluding all mixed triangles.

An independent set meeting at most one side of the bipartite part projects into the original graph by dropping $x$ or $y$ if present and replacing each selected $u'_i$ by $u_i$. One meeting both sides uses precisely a single pair $u_i,u'_i$ there, which projects to $u_i$. In either case the loss is at most one. $\square$

## Proof of the theorem

Take a triangle-free graph $G$ of order $n=R_k-1$ with $\alpha(G)\le k-1$. A triangle-free graph $H$ with $n+g_t$ vertices and $\alpha(H)\le\alpha(G)+t$ has no independent $(k+t)$-set. Thus $R_{k+t}\ge n+g_t+1=R_k+g_t$. Whenever the graph contains a 4-cycle, Lemma 1 with $f=t+2$ gives all five direct rows of the table.

**Starting case.** For $k=4$ we can use the first certificate itself, which has order 8, independence number 3 and cycle $0,3,1,5$. To see that $R_4=9$, suppose a triangle-free graph on nine vertices has no independent four. Every degree is at most three. Some degree is at most two by parity. Among the at least six nonneighbors of that vertex, excluding itself, there is an independent triple. Indeed, on six triangle-free vertices a vertex of degree at least three has three independent neighbors. Otherwise any vertex has at least three nonneighbors among the other five, two of which must be nonadjacent, giving an independent triple with that vertex. Adding the original vertex gives a contradiction.

**One through five steps.** The starting case gives $R_5-1\ge8+4=12$, hence $n\ge12$ for all $k\ge5$. Add edges to the extremal graph until no further edge can be added without a triangle. This preserves the independence bound. If a 4-cycle appears, Lemma 1 applies. Otherwise every nonadjacent pair has a common neighbor by maximality, so the graph is connected. Consequently, with $\Delta$ the maximum degree,
$$
n\le 1+\Delta+\Delta(\Delta-1)=1+\Delta^2
$$
by counting vertices up to distance two from any vertex. Thus $\Delta\ge4$. At a maximum-degree vertex Lemma 2 gains at least five in one step. Induct on $t=1,2,3,4$ simultaneously for all $k\ge4$, with $g_0=0$. Apply the already proved $t-1$ bound at $k+1$ after this step. The four lower bounds $5+g_{t-1}$ are $5,9,13,18$, sufficient in each case. Composing four and one steps gives $g_5=22$.

**Six steps.** Only the saturated graph without a 4-cycle needs further attention. We show $\Delta\ge7$. This uses the standard [Hoffman–Singleton argument for Moore graphs](https://mathweb.ucsd.edu/~jverstra/262A-Notes4A.pdf#page=3), included here for the three degrees needed.

Suppose $4\le\Delta\le6$ and let $\delta$ be the minimum degree. Every nonadjacent pair has exactly one common neighbor since a second would close a 4-cycle. From any vertex $z$, two-step walks without backtracking therefore reach all its nonneighbors exactly once and none of its neighbors. Counting them together with the neighbors gives
$$
n-1=\sum_{u\in N(z)}\deg(u).
$$
At a minimum-degree vertex this is at most $\delta\Delta$, and at a maximum-degree vertex it is at least $\delta\Delta$. Equality forces every neighbor of each extreme-degree vertex to have the other extreme degree. If $\delta<\Delta$, connectedness forces the whole graph to be bipartite. Every opposite-side pair must be adjacent, since it cannot have a common neighbor. A complete bipartite graph without 4-cycles is a star here, impossible since $n-1>6$.

Thus the graph is regular of degree $d=\Delta$ with $n=1+d^2$. Counting walks of length two shows that its adjacency matrix $A$ satisfies $A^2+A=(d-1)I+\mathbf{1}\mathbf{1}^{\mathsf T}$. The vector $\mathbf{1}$ has eigenvalue $2d+1$ for $2A+I$. On its orthogonal complement, $(2A+I)^2=(4d-3)I$, so the remaining eigenvalues of $2A+I$ are in $\{\pm\sqrt{4d-3}\}$. Their sum is $n-(2d+1)=d(d-2)$ by the trace. This nonzero integer cannot be an integer multiple of $\sqrt{13},\sqrt{17}$ or $\sqrt{21}$, respectively. This proves the degree claim. Lemma 2 followed by the five-step bound at $k+1$ gives $8+22=30$. $\square$

## Scope and limitations

* **The only proposed new contribution is $R_{k+3}-R_k\ge13$ for every $k\ge4$**, one more than the best earlier three-step guarantee found, 12 (Yang; Martini). The four-step bound 18 is an independent proof of a known result (Yang; exact value at $k=4$), and the five-step bound 22 is weaker than Yang's 23.
* The result bounds sums of consecutive differences. It gives no growing lower bound on each individual difference and no sublinear upper bound, so it settles neither question of #544: $R_{k+1}-R_k\to\infty$, nor $R_{k+1}-R_k=o(k)$. Even the fixed-length divergence in [Zhu, Xu and Radziszowski, Conjecture 11](https://arxiv.org/pdf/1507.01133#page=8) would require a sum tending to infinity.
* For $k=3$ the three- and four-step differences are $18-6=12$ and $23-6=17$. This rules out extending the bounds 13 and 18 to $k=3$. As in the path construction cited above, a replacement valid for every induced four-vertex path would apply to the five-cycle, which has independence number two. A gain of 13 at cost three would then give 18 vertices with independence number at most five. A gain of 18 at cost four would give 23 vertices with independence number at most six. Both contradict the exact Ramsey values. The 4-cycle hypothesis avoids this obstruction.
* For $4\le k\le6$ the exact values of $R(3,k)$ already give a three-step difference of at least 13. The content is uniformity in $k$.
* With $f=t+2$, Lemma 1 can gain at most $R_{t+3}-5$ since $|V(F)|\le R_{t+3}-1$. The ceilings for $t=1,\ldots,6$ are $4,9,13,18,23,31$ by [DS1.18, Table Ia](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf#page=6). The certificates reach the ceiling for $t=1,3,4$. This is a limit of the lemma with that parameter choice. Optimal Ramsey gaps are a separate question. The search for a 27-vertex five-step certificate was inconclusive.
* The comparison concerns the cited bounds. The literature search was bounded (erdosproblems.com/544 and its thread, EPD, Yang's Zenodo and GitHub, Martini, Zenodo, GitHub), and priority is not claimed. The rows for one to five steps, including both lemmas, all graph-theoretic steps and the existence of $R(3,k)$, are proved in Lean 4 without Mathlib; in Lean, `MainStatement` is exactly the three-step bound 13. The six-step row is formalized only for graphs containing a 4-cycle. Its remaining case, with the eigenvalue argument, is a written proof. No independent human review is claimed.

## Reproduction

The standalone block at the end of this section needs no other files. The commands here use the accompanying directory, with Python 3.10 or later, standard library only, and assertions enabled.

```sh
lake build                              # Lean 4.37.1, about 45 s
python3 checks/verify.py
python3 checks/verify.py --self-test
python3 checks/recheck_round6.py
python3 checks/exhaustive_round6.py
```

`Challenge.lean` contains the definitions, data and statements, and `Solution.lean` the proofs.

The first Python command checks the five JSON files in `checks/witnesses/`, the certificate counts and the finite arithmetic used in the theorem. It also checks the order, triangle-freeness and independence bounds in 176 sample gluings and 564 applications of Lemma 2 in our run. The second requires seven invalid inputs to fail for their respective reasons, including the three-step witness with both $W$ sets emptied. On the 13-vertex circulant with distances 1 and 5, emptying those sets actually raises the glued graph's independence number from 7 to 8. All commands should exit zero.

The third matches the embedded data below to the JSON files and independently counts maximum sets by including or excluding a vertex. It also checks the gluing rule as a replacement of the whole cycle by $F+pq$, identifying $d$ with $p$ and $b$ with $q$. Each outside vertex sees either no cycle vertices or one of the six nonempty independent subsets of the cycle. For each of the $2^6$ families of such neighborhoods, the checker removes the vertices blocked by that family before and after replacement and verifies that the remaining independence number grows by at most $t$. Only the union of the neighborhoods of a selected independent set of outside vertices matters on each side. Repetitions and empty neighborhoods have no effect. For an optional comparison, pass [Martini’s data file](https://github.com/rolottr/erdos-544-ramsey-p4-gadgets/blob/144ac5c6eacbae1d437d2a5ff48d020d06200e35/gadgets.json) as an argument with `python3 checks/recheck_round6.py gadgets.json`. A separate script, `python3 checks/audit.py`, enumerates all maximal independent sets of each certificate. It tested 7,900 gluings in our run. No SAT solver or search log is a proof input.

The fourth rebuilds both constructions from the text above and runs through every triangle-free graph on at most seven vertices up to isomorphism. For each certificate it tests all 1,904 rooted, directed 4-cycles, and it applies Lemma 2 at all 577 vertices of positive degree on no 4-cycle, including 108 in graphs with a 4-cycle elsewhere. It finds no violation.

### Standalone certificate check

Save this block as `standalone.py` and run `python3 standalone.py` to verify the certificates without any other files. Each line encodes $t$, the pair $pq$, $W_B$, $W_D$, and the higher-numbered neighbors of successive vertices starting at zero. Each vertex is one base-36 digit. A slash separates rows and a dash denotes an empty row.

```python
from functools import cache

data = """1 47 1 5 345/235/46/7/-/6/7/-
2 01 35 8a 47b/269/37a/48b/59/6a/7b/8/9/a/b/-
3 12 07c 36g 46afg/45ef/9abd/47abc/9d/8adg/8bce/8def/9/cg/e/fg/df/-/g/-/-
4 6l 09bf 35ch 1257gi/346hj/39ael/8bfk/5ail/bjk/8aek/9bfkl/9dg/ch/cdf/cde/gij/hij/fi/j/hl/k/k/l/-/-
6 01 357bds 4egjmo 6afinrx/28chkpt/39dilqu/4aejmrv/5bfknsw/6cglotx/7dhmpu/8einqv/9fjorw/agkpsx/bhlqt/cimru/djnsv/ekotw/flpux/gmqv/hnrw/iosx/jpt/kqu/lrv/msw/ntx/ou/pv/qw/rx/s/t/u/v/w/x/-"""

def digits(s):
    return [int(c, 36) for c in s]

def check(line):
    t, pair, X, Y, rows = line.split()
    t, (p, q) = int(t), digits(pair)
    B, D = set(digits(X)), set(digits(Y))
    rows = rows.split("/")
    V = frozenset(range(len(rows)))
    N = [set() for _ in rows]
    for i, row in enumerate(rows):
        for j in (digits(row) if row != "-" else []):
            assert i < j < len(V) and j not in N[i]
            N[i].add(j)
            N[j].add(i)
    assert all(not N[i] & N[j] for i in V for j in N[i])
    assert p != q and q not in N[p] and not N[p] & N[q]
    assert not B & D and (B | D) <= V - {p,q} - N[p] - N[q]
    assert all(not N[i] & S for S in (B,D) for i in S)
    if t == 1:
        assert all(j in N[i] for i,j in [(0,3),(3,1),(1,5),(5,0)])

    @cache
    def best(S):
        # Return the maximum size and the number of sets attaining it.
        if not S:
            return 0, 1
        v = max(S, key=lambda x: len(S & N[x]))
        T = S - {v}
        a, c = best(T)
        b, d = best(T - N[v])
        if a == b + 1:
            return a, c + d
        return (a, c) if a > b + 1 else (b + 1, d)

    U = V - {p,q}
    f, hits = best(U)
    assert best(V)[0] == f == t + 2 and best(U - B - D)[0] < f
    return t, len(V)-4, sum(map(len, N))//2, f, hits

if not __debug__:
    raise SystemExit("enable assertions")
results = [check(line) for line in data.splitlines()]
assert results == [(1,4,11,3,2), (2,8,22,4,7), (3,13,41,5,30),
                   (4,18,61,6,124), (6,30,132,8,1228)]
print(results)
```

## AI tools used

Claude Opus 5.6 developed the gluing argument, found the certificates, wrote the verifier and made the last audit pass with an exhaustive small-graph test. OpenAI Codex (GPT-6, Astra) did an adversarial audit, found the overlapping six-step result, revised the proof for graphs without a 4-cycle and edited the text. Claude Opus 5.6 then wrote the Lean proof and corrected the novelty claim in a post-review. All checks were AI-assisted.
