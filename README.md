# Erdős Problem #544: thirteen more vertices in three triangle Ramsey steps

**Partial result. It does not solve #544.**
**Author:** Txena (Independent)

## Proposed new result

Let $R(3,k)$ be the least order at which every triangle-free graph has an independent set of size $k$. For every integer $k\ge4$,

$$R(3,k+3)-R(3,k)\ge13.$$

The best earlier three-step guarantee found is 12, from [Zifan Yang's composition bound](https://doi.org/10.5281/zenodo.25314089) (GitHub 12 December 2026, Zenodo v1.1 17 December 2026) and from [Nicolas Fernando Martini's submission 6kuwwg](https://erdosproblemaday.com/submission/6kuwwg) (24 December 2026). The proposed improvement is one vertex. Since $13>3\cdot4$, every three consecutive gaps starting at $k\ge4$ include a gap of at least five.

## Other bounds proved here, none of them new

| Steps | This work | Best earlier guarantee found, all $k\ge4$ | Status |
|---:|---:|---:|---|
| 1 | 4 | 4 | known (Solved Conjectures; Yang) |
| 2 | 8 | 8 | known (Yang; Martini) |
| **3** | **13** | 12 | **proposed as new** |
| 4 | 18 | 18 | known: Yang for $k\ge5$, and $R(3,8)-R(3,4)=28-9=19$ at $k=4$. Independent formalization only |
| 5 | 22 | 23 | superseded by Yang's 23 |
| 6 | 30 | 30 | known (Martini) |

![Gains](figures/gains.png)

![Certified graphs](figures/gadgets.png)

## What is checked, and how

| Statement | Lean 4 kernel | Other evidence |
|---|---|---|
| Five certificates (order, edges, triangle-freeness, independence bounds, hitting condition) | yes | `checks/verify.py`, `checks/audit.py`, `checks/recheck_round6.py` |
| Lemma 1, gluing at a 4-cycle, for all finite graphs | yes | proof in the draft, exhaustive test on hosts up to 7 vertices |
| Lemma 2, for graphs without 4-cycles | yes | same |
| $R(3,k)$ exists for every $k$ | yes | |
| **Three-step gain 13 for every $k\ge4$ (`MainStatement`)** | yes | proof in the draft |
| Gains 4, 8, 18, 22 for 1, 2, 4, 5 steps and every $k\ge4$ (`SupportingStatement`, not claimed as new) | yes | proof in the draft |
| Gain 30 in six steps, host contains a 4-cycle | yes | |
| Gain 30 in six steps, host without a 4-cycle | **no** | written eigenvalue argument |
| Lemma 2 at a vertex on no 4-cycle when the host has one elsewhere | **no** | written proof, exhaustive test. Not needed for the theorem |
| Comparison with earlier work | **no** | literature search |

`Challenge.lean` holds the definitions, data and statements (`MainStatement` is the three-step bound 13), and `Solution.lean` the proofs. The project uses no Mathlib, `sorry`, `native_decide` or added axioms. The theorems depend only on Lean's `propext`, `Classical.choice` and `Quot.sound`.

## Reproduction

```sh
lake build                              # Lean 4.37.1, about 45 s
python3 checks/verify.py
python3 checks/verify.py --self-test    # planted errors must be rejected
python3 checks/witness.py               # identical to checks/verify.py
python3 checks/audit.py
python3 checks/recheck_round6.py
python3 checks/exhaustive_round6.py
python3 scripts/make_certs.py --check   # Lean data equals the JSON data
```

`checks/witness.py` is identical to `checks/verify.py`. `figures/generate_figures.py` needs matplotlib.

## Scope and limitations

- The only proposed new contribution is $R(3,k+3)-R(3,k)\ge13$ for $k\ge4$, one more than the earlier 12.
- These are constant bounds on sums of consecutive differences. They settle neither question of #544, divergence of $R(3,k+1)-R(3,k)$ or sublinearity.
- The four-step bound 18 is a new proof of a result already implied by Yang's composition bound. The five-step bound 22 is weaker than Yang's 23.
- The bound 13 does not extend to $k=3$, where the three-step difference is exactly 12.
- For $4\le k\le6$ the exact values of $R(3,k)$ already give a three-step difference of at least 13. The content is uniformity in $k$.
- The six-step row is not fully formalized and matches Martini's earlier bound.
- The search for earlier work was not exhaustive (erdosproblems.com/544 and its thread, its history, EPD, Yang's Zenodo and GitHub, Martini, Zenodo, GitHub). Priority is not claimed.
- The work was produced and reviewed with AI systems. No human has independently checked it.

See `SUBMISSION_DRAFT.md` for the proofs, attribution and AI disclosure.
