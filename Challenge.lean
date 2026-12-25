/-
Erdős Problem #544, partial result: definitions, certificate data and statements.
No Mathlib. The proofs are in `Solution.lean`.
The certificate block is generated from `checks/witnesses/` by `scripts/make_certs.py`.
-/
namespace Erdos544

/-- A finite simple graph: a duplicate-free list of vertices of a type and an
irreflexive symmetric relation. Only the listed vertices belong to the graph. -/
structure Graph (V : Type) where
  verts : List V
  nodup : verts.Nodup
  adj : V → V → Prop
  symm : ∀ {x y}, adj x y → adj y x
  irrefl : ∀ x, ¬ adj x x

namespace Graph
variable {V : Type} (G : Graph V)

def TriFree : Prop :=
  ∀ x ∈ G.verts, ∀ y ∈ G.verts, ∀ z ∈ G.verts, G.adj x y → G.adj y z → ¬ G.adj x z

/-- `L` lists distinct, pairwise nonadjacent vertices of `G`. -/
def Indep (L : List V) : Prop :=
  L.Nodup ∧ (∀ x ∈ L, x ∈ G.verts) ∧ ∀ x ∈ L, ∀ y ∈ L, ¬ G.adj x y

/-- The independence number is at most `s`. -/
def AlphaLe (s : Nat) : Prop := ∀ L, G.Indep L → L.length ≤ s

/-- `a, c, b, d` is a 4-cycle in this cyclic order. -/
def Cycle4 (a c b d : V) : Prop :=
  a ∈ G.verts ∧ c ∈ G.verts ∧ b ∈ G.verts ∧ d ∈ G.verts ∧
  G.adj a c ∧ G.adj c b ∧ G.adj b d ∧ G.adj d a ∧ a ≠ b ∧ c ≠ d

def HasC4 : Prop := ∃ a c b d, G.Cycle4 a c b d
end Graph

/-- Every triangle-free graph of order `n` has an independent set of size `k`. -/
def Forces (n k : Nat) : Prop :=
  ∀ (V : Type) (G : Graph V), G.verts.length = n → G.TriFree →
    ∃ L, G.Indep L ∧ L.length = k

/-- `r = R(3,k)`: the least order that forces an independent set of size `k`. -/
def IsRamsey3 (k r : Nat) : Prop := Forces r k ∧ ∀ m, Forces m k → r ≤ m

/-- Hypotheses of Lemma 1 on `(F, p, q, W_B, W_D)` with `f = t + 2`. -/
structure Gadget {W : Type} (F : Graph W) (p q : W) (WB WD : List W) (t : Nat) : Prop where
  tri : F.TriFree
  alpha : F.AlphaLe (t + 2)
  pmem : p ∈ F.verts
  qmem : q ∈ F.verts
  pq : p ≠ q
  npq : ¬ F.adj p q
  nocommon : ∀ y ∈ F.verts, F.adj p y → ¬ F.adj q y
  indB : F.Indep WB
  indD : F.Indep WD
  disj : ∀ y ∈ WB, y ∉ WD
  outB : ∀ y ∈ WB, y ≠ p ∧ y ≠ q ∧ ¬ F.adj p y ∧ ¬ F.adj q y
  outD : ∀ y ∈ WD, y ≠ p ∧ y ≠ q ∧ ¬ F.adj p y ∧ ¬ F.adj q y
  /-- Condition (1): every independent set avoiding `p, q, W_B, W_D` has size `< t + 2`. -/
  hit : ∀ L, F.Indep L → (∀ y ∈ L, y ≠ p ∧ y ≠ q ∧ y ∉ WB ∧ y ∉ WD) → L.length ≤ t + 1

/-! ### Certificate data -/

structure Cert where
  order : Nat
  gain : Nat
  steps : Nat
  p : Nat
  q : Nat
  wB : List Nat
  wD : List Nat
  edges : List (Nat × Nat)
  /-- Bit `64 * a + b` is set exactly for the edges `(a, b)`, `a < b`. -/
  mask : Nat

/-- Boolean adjacency read from the mask. -/
def Cert.badj (c : Cert) (x y : Nat) : Bool :=
  x != y && (c.mask.testBit (64 * x + y) || c.mask.testBit (64 * y + x))

def Cert.graph (c : Cert) : Graph Nat where
  verts := List.range c.order
  nodup := List.nodup_range
  adj x y := c.badj x y = true
  symm := by
    intro x y h
    simp only [Cert.badj, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h ⊢
    exact ⟨fun e => h.1 e.symm, h.2.symm⟩
  irrefl := by intro x; simp [Cert.badj]

def cert1 : Cert where
  order := 8
  gain := 4
  steps := 1
  p := 4
  q := 7
  wB := [1]
  wD := [5]
  edges := [(0,3), (0,4), (0,5), (1,2), (1,3), (1,5), (2,4), (2,6), (3,7), (5,6), (6,7)]
  mask := 0x800000000000000040000000000000000000000000000000800000000000000050000000000000002c0000000000000038

def cert2 : Cert where
  order := 12
  gain := 8
  steps := 2
  p := 0
  q := 1
  wB := [3, 5]
  wD := [8, 10]
  edges := [(0,4), (0,7), (0,11), (1,2), (1,6), (1,9), (2,3), (2,7), (2,10), (3,4), (3,8), (3,11), (4,5), (4,9), (5,6), (5,10), (6,7), (6,11), (7,8), (8,9), (9,10), (10,11)]
  mask := 0x8000000000000000400000000000000020000000000000001000000000000000880000000000000044000000000000002200000000000000910000000000000048800000000000002440000000000000890

def cert3 : Cert where
  order := 17
  gain := 13
  steps := 3
  p := 1
  q := 2
  wB := [0, 7, 12]
  wD := [3, 6, 16]
  edges := [(0,4), (0,6), (0,10), (0,15), (0,16), (1,4), (1,5), (1,14), (1,15), (2,9), (2,10), (2,11), (2,13), (3,4), (3,7), (3,10), (3,11), (3,12), (4,9), (4,13), (5,8), (5,10), (5,13), (5,16), (6,8), (6,11), (6,12), (6,14), (7,8), (7,13), (7,14), (7,15), (8,9), (9,12), (9,16), (10,14), (11,15), (11,16), (12,13), (12,15), (14,16)]
  mask := 0x100000000000000000000000000000000a0000000000000018000000000000000400000000000000110000000000000000200000000000000e1000000000000005900000000000001250000000000000022000000000000001c900000000000002e00000000000000c0300000000000018450

def cert4 : Cert where
  order := 22
  gain := 18
  steps := 4
  p := 6
  q := 21
  wB := [0, 9, 11, 15]
  wD := [3, 5, 12, 17]
  edges := [(0,1), (0,2), (0,5), (0,7), (0,16), (0,18), (1,3), (1,4), (1,6), (1,17), (1,19), (2,3), (2,9), (2,10), (2,14), (2,21), (3,8), (3,11), (3,15), (3,20), (4,5), (4,10), (4,18), (4,21), (5,11), (5,19), (5,20), (6,8), (6,10), (6,14), (6,20), (7,9), (7,11), (7,15), (7,20), (7,21), (8,9), (8,13), (8,16), (9,12), (9,17), (10,12), (10,13), (10,15), (11,12), (11,13), (11,14), (12,16), (12,18), (12,19), (13,17), (13,18), (13,19), (14,15), (14,18), (15,19), (16,17), (16,21), (17,20), (18,20), (19,21)]
  mask := 0x2000000000000000100000000000000010000000000000002200000000000000080000000000000004800000000000000e000000000000000d00000000000000007000000000000000b000000000000002100000000000000122000000000000308a000000000000104500000000000018080000000000002404200000000000108900000000000020460800000000000a005800000000000500a6

def cert6 : Cert where
  order := 34
  gain := 30
  steps := 6
  p := 0
  q := 1
  wB := [3, 5, 7, 11, 13, 28]
  wD := [4, 14, 16, 19, 22, 24]
  edges := [(0,6), (0,10), (0,15), (0,18), (0,23), (0,27), (0,33), (1,2), (1,8), (1,12), (1,17), (1,20), (1,25), (1,29), (2,3), (2,9), (2,13), (2,18), (2,21), (2,26), (2,30), (3,4), (3,10), (3,14), (3,19), (3,22), (3,27), (3,31), (4,5), (4,11), (4,15), (4,20), (4,23), (4,28), (4,32), (5,6), (5,12), (5,16), (5,21), (5,24), (5,29), (5,33), (6,7), (6,13), (6,17), (6,22), (6,25), (6,30), (7,8), (7,14), (7,18), (7,23), (7,26), (7,31), (8,9), (8,15), (8,19), (8,24), (8,27), (8,32), (9,10), (9,16), (9,20), (9,25), (9,28), (9,33), (10,11), (10,17), (10,21), (10,26), (10,29), (11,12), (11,18), (11,22), (11,27), (11,30), (12,13), (12,19), (12,23), (12,28), (12,31), (13,14), (13,20), (13,24), (13,29), (13,32), (14,15), (14,21), (14,25), (14,30), (14,33), (15,16), (15,22), (15,26), (15,31), (16,17), (16,23), (16,27), (16,32), (17,18), (17,24), (17,28), (17,33), (18,19), (18,25), (18,29), (19,20), (19,26), (19,30), (20,21), (20,27), (20,31), (21,22), (21,28), (21,32), (22,23), (22,29), (22,33), (23,24), (23,30), (24,25), (24,31), (25,26), (25,32), (26,27), (26,33), (27,28), (28,29), (29,30), (30,31), (31,32), (32,33)]
  mask := 0x20000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000020800000000000001040000000000000082000000000000004100000000000002208000000000000110400000000000008820000000000000441000000000000022080000000000021104000000000001088200000000000084410000000000024220800000000001211040000000000090882000000000004844100000000000242208000000000212110400000000010908820000000000848441000000000042422080000000022121104000000001109088200000000088484410000000004424220800000000221211040000000208848440

/-! ### Statements -/

/-- The data are valid: order `gain + 4`, the mask is the edge list, all gadget conditions. -/
def Cert.Valid (c : Cert) : Prop :=
  c.order = c.gain + 4 ∧
  (∀ x < c.order, ∀ y < c.order, c.badj x y = true ↔ (x, y) ∈ c.edges ∨ (y, x) ∈ c.edges) ∧
  Gadget c.graph c.p c.q c.wB c.wD c.steps

def CertificatesStatement : Prop :=
  (cert1.Valid ∧ cert1.steps = 1 ∧ cert1.gain = 4) ∧
  (cert2.Valid ∧ cert2.steps = 2 ∧ cert2.gain = 8) ∧
  (cert3.Valid ∧ cert3.steps = 3 ∧ cert3.gain = 13) ∧
  (cert4.Valid ∧ cert4.steps = 4 ∧ cert4.gain = 18) ∧
  (cert6.Valid ∧ cert6.steps = 6 ∧ cert6.gain = 30)

/-- Lemma 1, for arbitrary finite graphs `G` and `F`. -/
def GluingStatement : Prop :=
  ∀ (V W : Type) (G : Graph V) (F : Graph W) (a c b d : V) (p q : W) (WB WD : List W) (s t : Nat),
    G.TriFree → G.AlphaLe s → G.Cycle4 a c b d → Gadget F p q WB WD t →
    ∃ H : Graph (V ⊕ W), H.verts.length + 4 = G.verts.length + F.verts.length ∧
      H.TriFree ∧ H.AlphaLe (s + t)

/-- Lemma 2, for a graph without 4-cycles. -/
def StarStatement : Prop :=
  ∀ (V : Type) (G : Graph V) (v : V) (N : List V) (s : Nat),
    G.TriFree → G.AlphaLe s → ¬ G.HasC4 → v ∈ G.verts →
    N.Nodup → (∀ x, x ∈ N ↔ x ∈ G.verts ∧ G.adj v x) →
    ∃ H : Graph (V ⊕ (V ⊕ Bool)), H.verts.length = G.verts.length + N.length + 1 ∧
      H.TriFree ∧ H.AlphaLe (s + 1)

/-- `R(3,k)` exists for every `k`, so the statements about `IsRamsey3` are not vacuous. -/
def RamseyExistsStatement : Prop := ∀ k, ∃ r, IsRamsey3 k r

/-- `R(3,k+t) - R(3,k) ≥ g` for every `k ≥ 4`. -/
def GainStatement (t g : Nat) : Prop :=
  ∀ k, 4 ≤ k → ∀ r r', IsRamsey3 k r → IsRamsey3 (k + t) r' → r + g ≤ r'

/-- The proposed new bound: `R(3,k+3) - R(3,k) ≥ 13` for every `k ≥ 4`. -/
def MainStatement : Prop := GainStatement 3 13

/-- Supporting bounds, none claimed as new: 4 and 8 (one and two steps) are known;
the four-step bound 18 follows from Zifan Yang's composition bound (Dec 2026) and
exact values; the five-step bound 22 is weaker than Yang's 23. -/
def SupportingStatement : Prop :=
  GainStatement 1 4 ∧ GainStatement 2 8 ∧ GainStatement 4 18 ∧ GainStatement 5 22

/-- The six-step gain, only for a host that contains a 4-cycle. -/
def SixStepC4Statement : Prop :=
  ∀ (V : Type) (G : Graph V) (s : Nat), G.TriFree → G.AlphaLe s → G.HasC4 →
    ∃ (W : Type) (H : Graph W), H.verts.length = G.verts.length + 30 ∧
      H.TriFree ∧ H.AlphaLe (s + 6)

end Erdos544
