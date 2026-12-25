/-
Erdős Problem #544, partial result: proofs of the statements in `Challenge.lean`.
Zero Mathlib, zero sorry, zero native_decide, no added axioms.
-/
import Challenge

namespace Erdos544
open Classical

/-! ### Lists -/

theorem nodup_filter' {α} {p : α → Bool} {l : List α} (h : l.Nodup) : (l.filter p).Nodup :=
  h.sublist List.filter_sublist

theorem nodup_map_inj {α β} {f : α → β} (hf : ∀ x y, f x = f y → x = y) {l : List α}
    (h : l.Nodup) : (l.map f).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map]
  exact h.imp fun hne e => hne (hf _ _ e)

theorem filter_split {α} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h] <;> omega

theorem length_erase2 {α} {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l)
    (ne : a ≠ b) : ((l.erase a).erase b).length + 2 = l.length := by
  have hb' : b ∈ l.erase a := (List.mem_erase_of_ne (Ne.symm ne)).2 hb
  have h1 := List.length_erase_of_mem ha
  have h2 := List.length_erase_of_mem hb'
  have := List.length_pos_of_mem ha
  have := List.length_pos_of_mem hb'
  omega

theorem mem_erase2 {α} {l : List α} (h : l.Nodup) {a b x : α} :
    x ∈ (l.erase a).erase b ↔ x ≠ a ∧ x ≠ b ∧ x ∈ l := by
  rw [(h.erase a).mem_erase_iff, h.mem_erase_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3⟩

def lefts {α β} (L : List (α ⊕ β)) : List α := L.filterMap Sum.getLeft?
def rights {α β} (L : List (α ⊕ β)) : List β := L.filterMap Sum.getRight?

theorem mem_lefts {α β} {L : List (α ⊕ β)} {x : α} : x ∈ lefts L ↔ .inl x ∈ L := by
  simp [lefts, List.mem_filterMap]

theorem mem_rights {α β} {L : List (α ⊕ β)} {x : β} : x ∈ rights L ↔ .inr x ∈ L := by
  simp [rights, List.mem_filterMap]

theorem length_split {α β} (L : List (α ⊕ β)) :
    L.length = (lefts L).length + (rights L).length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases a with
    | inl a =>
      have h1 : lefts (.inl a :: L) = a :: lefts L := rfl
      have h2 : rights (.inl a :: L) = rights L := rfl
      rw [h1, h2]; simp only [List.length_cons]; omega
    | inr a =>
      have h1 : lefts (.inr a :: L) = lefts L := rfl
      have h2 : rights (.inr a :: L) = a :: rights L := rfl
      rw [h1, h2]; simp only [List.length_cons]; omega

theorem nodup_lefts {α β} {L : List (α ⊕ β)} (h : L.Nodup) : (lefts L).Nodup := by
  unfold lefts List.Nodup at *
  rw [List.pairwise_filterMap]
  refine h.imp ?_
  intro a b hab x hx y hy e
  subst e
  cases a <;> cases b <;> simp_all

theorem nodup_rights {α β} {L : List (α ⊕ β)} (h : L.Nodup) : (rights L).Nodup := by
  unfold rights List.Nodup at *
  rw [List.pairwise_filterMap]
  refine h.imp ?_
  intro a b hab x hx y hy e
  subst e
  cases a <;> cases b <;> simp_all

/-! ### Basic facts about independent sets -/

namespace Graph
variable {V : Type} {G : Graph V}

theorem Indep.cons {L : List V} (h : G.Indep L) {x : V} (hx : x ∈ G.verts) (hn : x ∉ L)
    (ha : ∀ y ∈ L, ¬ G.adj x y) : G.Indep (x :: L) := by
  refine ⟨List.nodup_cons.2 ⟨hn, h.1⟩, ?_, ?_⟩
  · intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact h.2.1 y hy
  · intro y hy z hz
    rcases List.mem_cons.1 hy with ey | hy <;> rcases List.mem_cons.1 hz with ez | hz
    · rw [ey, ez]; exact G.irrefl _
    · rw [ey]; exact ha z hz
    · rw [ez]; exact fun e => ha y hy (G.symm e)
    · exact h.2.2 y hy z hz

theorem Indep.mono {L M : List V} (h : G.Indep L) (hn : M.Nodup) (hs : ∀ x ∈ M, x ∈ L) :
    G.Indep M :=
  ⟨hn, fun x hx => h.2.1 x (hs x hx), fun x hx y hy => h.2.2 x (hs x hx) y (hs y hy)⟩

theorem indep_nil : G.Indep [] := ⟨List.nodup_nil, by simp, by simp⟩

/-- Neighbours of a vertex are pairwise nonadjacent. -/
theorem TriFree.nbr (h : G.TriFree) {v x y : V} (hv : v ∈ G.verts) (hx : x ∈ G.verts)
    (hy : y ∈ G.verts) (h1 : G.adj v x) (h2 : G.adj v y) : ¬ G.adj x y :=
  fun e => h x hx v hv y hy (G.symm h1) h2 e

end Graph

/-! ### Lemma 1 -/

section Glue
variable {V W : Type} (G : Graph V) (F : Graph W) (a c b d : V) (p q : W) (WB WD : List W)

/-- The table of cross edges; the first applicable row is used. -/
def cross (x : V) (y : W) : Prop :=
  (G.adj x a ∧ F.adj p y) ∨ (G.adj x c ∧ F.adj q y) ∨
  (¬ G.adj x a ∧ ¬ G.adj x c ∧ G.adj x b ∧ y ∈ WB) ∨
  (¬ G.adj x a ∧ ¬ G.adj x c ∧ G.adj x d ∧ y ∈ WD)

def glueAdj : V ⊕ W → V ⊕ W → Prop
  | .inl x, .inl y => G.adj x y
  | .inr x, .inr y => F.adj x y
  | .inl x, .inr y => cross G F a c b d p q WB WD x y
  | .inr y, .inl x => cross G F a c b d p q WB WD x y

noncomputable def glue : Graph (V ⊕ W) where
  verts := ((G.verts.erase a).erase c).map .inl ++ ((F.verts.erase p).erase q).map .inr
  nodup := by
    rw [List.nodup_append]
    refine ⟨nodup_map_inj (fun _ _ => Sum.inl.inj) ((G.nodup.erase a).erase c),
      nodup_map_inj (fun _ _ => Sum.inr.inj) ((F.nodup.erase p).erase q), ?_⟩
    intro x hx y hy e
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨_, _, h⟩ := List.mem_map.1 hy
    rw [← h] at e; cases e
  adj := glueAdj G F a c b d p q WB WD
  symm := by
    intro x y h
    cases x <;> cases y <;> first | exact G.symm h | exact F.symm h | exact h
  irrefl := by
    intro x h
    cases x with
    | inl x => exact G.irrefl x h
    | inr x => exact F.irrefl x h

end Glue

theorem gluing : GluingStatement := by
  intro V W G F a c b d p q WB WD s t hG hs hC hF
  obtain ⟨ha, hc, hb, hd, ac, cb, bd, da, nab, ncd⟩ := hC
  have ne_ac : a ≠ c := fun e => G.irrefl a (by rw [← e] at ac; exact ac)
  have nadj_ab : ¬ G.adj a b := fun e => hG a ha c hc b hb ac cb e
  have nadj_cd : ¬ G.adj c d := fun e => hG c hc b hb d hd cb bd e
  let H := glue G F a c b d p q WB WD
  have ml : ∀ x, Sum.inl x ∈ H.verts ↔ x ≠ a ∧ x ≠ c ∧ x ∈ G.verts := by
    intro x; simp only [H, glue, List.mem_append, List.mem_map]
    rw [← mem_erase2 G.nodup]; simp
  have mr : ∀ x, Sum.inr x ∈ H.verts ↔ x ≠ p ∧ x ≠ q ∧ x ∈ F.verts := by
    intro x; simp only [H, glue, List.mem_append, List.mem_map]
    rw [← mem_erase2 F.nodup]; simp
  -- one outside vertex has an independent set of new neighbours
  have oneG : ∀ x ∈ G.verts, ∀ y ∈ F.verts, ∀ z ∈ F.verts,
      cross G F a c b d p q WB WD x y → cross G F a c b d p q WB WD x z → ¬ F.adj y z := by
    intro x hx y hy z hz h1 h2
    have xac : G.adj x a → ¬ G.adj x c := fun h h' => hG x hx a ha c hc h ac h'
    have xbd : G.adj x b → ¬ G.adj x d := fun h h' => hG x hx b hb d hd h bd h'
    rcases h1 with ⟨u, h1⟩ | ⟨u, h1⟩ | ⟨u, u', u'', h1⟩ | ⟨u, u', u'', h1⟩ <;>
    rcases h2 with ⟨v, h2⟩ | ⟨v, h2⟩ | ⟨v, v', v'', h2⟩ | ⟨v, v', v'', h2⟩ <;>
    first
      | exact hF.tri.nbr hF.pmem hy hz h1 h2
      | exact hF.tri.nbr hF.qmem hy hz h1 h2
      | exact hF.indB.2.2 y h1 z h2
      | exact hF.indD.2.2 y h1 z h2
      | exact absurd v (xac u)
      | exact absurd u (xac v)
      | exact absurd v'' (xbd u'')
      | exact absurd u'' (xbd v'')
      | exact absurd v u
      | exact absurd v u'
      | exact absurd u v
      | exact absurd u v'
  -- two adjacent outside vertices have no common new neighbour
  have twoG : ∀ x ∈ G.verts, ∀ x' ∈ G.verts, ∀ y ∈ F.verts, G.adj x x' →
      cross G F a c b d p q WB WD x y → ¬ cross G F a c b d p q WB WD x' y := by
    intro x hx x' hx' y hy e h1 h2
    have cls : ∀ z ∈ G.verts, G.adj x z → ¬ G.adj x' z := fun z hz h h' =>
      hG x hx x' hx' z hz e h' h
    rcases h1 with ⟨u, h1⟩ | ⟨u, h1⟩ | ⟨u, u', u'', h1⟩ | ⟨u, u', u'', h1⟩ <;>
    rcases h2 with ⟨v, h2⟩ | ⟨v, h2⟩ | ⟨v, v', v'', h2⟩ | ⟨v, v', v'', h2⟩ <;>
    first
      | exact cls a ha u v
      | exact cls c hc u v
      | exact cls b hb u'' v''
      | exact cls d hd u'' v''
      | exact hF.nocommon y hy h1 h2
      | exact hF.nocommon y hy h2 h1
      | exact (hF.outB y h1).2.2.1 h2
      | exact (hF.outB y h1).2.2.2 h2
      | exact (hF.outD y h1).2.2.1 h2
      | exact (hF.outD y h1).2.2.2 h2
      | exact (hF.outB y h2).2.2.1 h1
      | exact (hF.outB y h2).2.2.2 h1
      | exact (hF.outD y h2).2.2.1 h1
      | exact (hF.outD y h2).2.2.2 h1
      | exact hF.disj y h1 h2
      | exact hF.disj y h2 h1
  refine ⟨H, ?_, ?_, ?_⟩
  · have h1 := length_erase2 ha hc ne_ac
    have h2 := length_erase2 hF.pmem hF.qmem hF.pq
    simp only [H, glue, List.length_append, List.length_map]
    omega
  · intro x hx y hy z hz h1 h2 h3
    cases x with
    | inl x =>
      have hx := ((ml x).1 hx).2.2
      cases y with
      | inl y =>
        have hy := ((ml y).1 hy).2.2
        cases z with
        | inl z => exact hG x hx y hy z ((ml z).1 hz).2.2 h1 h2 h3
        | inr z => exact twoG x hx y hy z ((mr z).1 hz).2.2 h1 h3 h2
      | inr y =>
        have hy := ((mr y).1 hy).2.2
        cases z with
        | inl z => exact twoG x hx z ((ml z).1 hz).2.2 y hy h3 h1 h2
        | inr z => exact oneG x hx y hy z ((mr z).1 hz).2.2 h1 h3 h2
    | inr x =>
      have hx := ((mr x).1 hx).2.2
      cases y with
      | inl y =>
        have hy := ((ml y).1 hy).2.2
        cases z with
        | inl z => exact twoG y hy z ((ml z).1 hz).2.2 x hx h2 h1 h3
        | inr z => exact oneG y hy x hx z ((mr z).1 hz).2.2 h1 h2 h3
      | inr y =>
        have hy := ((mr y).1 hy).2.2
        cases z with
        | inl z => exact oneG z ((ml z).1 hz).2.2 x hx y hy h3 h2 h1
        | inr z => exact hF.tri x hx y hy z ((mr z).1 hz).2.2 h1 h2 h3
  · intro L hL
    rw [length_split L]
    have hJ : G.Indep (lefts L) := by
      refine ⟨nodup_lefts hL.1, ?_, ?_⟩
      · intro x hx; exact ((ml x).1 (hL.2.1 _ (mem_lefts.1 hx))).2.2
      · intro x hx y hy; exact hL.2.2 _ (mem_lefts.1 hx) _ (mem_lefts.1 hy)
    have hK : F.Indep (rights L) := by
      refine ⟨nodup_rights hL.1, ?_, ?_⟩
      · intro x hx; exact ((mr x).1 (hL.2.1 _ (mem_rights.1 hx))).2.2
      · intro x hx y hy; exact hL.2.2 _ (mem_rights.1 hx) _ (mem_rights.1 hy)
    have hcr : ∀ x ∈ lefts L, ∀ y ∈ rights L, ¬ cross G F a c b d p q WB WD x y :=
      fun x hx y hy => hL.2.2 _ (mem_lefts.1 hx) _ (mem_rights.1 hy)
    have aJ : a ∉ lefts L := fun h => ((ml a).1 (hL.2.1 _ (mem_lefts.1 h))).1 rfl
    have cJ : c ∉ lefts L := fun h => ((ml c).1 (hL.2.1 _ (mem_lefts.1 h))).2.1 rfl
    have pK : p ∉ rights L := fun h => ((mr p).1 (hL.2.1 _ (mem_rights.1 h))).1 rfl
    have qK : q ∉ rights L := fun h => ((mr q).1 (hL.2.1 _ (mem_rights.1 h))).2.1 rfl
    have b1 := hs _ hJ
    have b2 := hF.alpha _ hK
    by_cases hA : ∃ x ∈ lefts L, G.adj x a
    · obtain ⟨x, hx, xa⟩ := hA
      have hp : ∀ y ∈ rights L, ¬ F.adj p y := fun y hy e => hcr x hx y hy (.inl ⟨xa, e⟩)
      have Kp := hK.cons hF.pmem pK hp
      by_cases hB : ∃ x ∈ lefts L, G.adj x c
      · obtain ⟨x', hx', xc⟩ := hB
        have hq : ∀ y ∈ rights L, ¬ F.adj q y :=
          fun y hy e => hcr x' hx' y hy (.inr (.inl ⟨xc, e⟩))
        have := hF.alpha _ (Kp.cons (x := q) hF.qmem
          (by simp only [List.mem_cons, not_or]; exact ⟨Ne.symm hF.pq, qK⟩)
          (by
            intro y hy
            rcases List.mem_cons.1 hy with rfl | hy
            · exact fun e => hF.npq (F.symm e)
            · exact hq y hy))
        simp only [List.length_cons] at this
        omega
      · have := hs _ (hJ.cons hc cJ fun y hy e => hB ⟨y, hy, G.symm e⟩)
        have := hF.alpha _ Kp
        simp only [List.length_cons] at *
        omega
    · have noA : ∀ x ∈ lefts L, ¬ G.adj x a := fun x hx e => hA ⟨x, hx, e⟩
      have Ja := hJ.cons ha aJ fun y hy e => noA y hy (G.symm e)
      by_cases hB : ∃ x ∈ lefts L, G.adj x c
      · obtain ⟨x', hx', xc⟩ := hB
        have hq : ∀ y ∈ rights L, ¬ F.adj q y :=
          fun y hy e => hcr x' hx' y hy (.inr (.inl ⟨xc, e⟩))
        have := hs _ Ja
        have := hF.alpha _ (hK.cons hF.qmem qK hq)
        simp only [List.length_cons] at *
        omega
      · have noC : ∀ x ∈ lefts L, ¬ G.adj x c := fun x hx e => hB ⟨x, hx, e⟩
        have Jc := hJ.cons hc cJ fun y hy e => noC y hy (G.symm e)
        have l1 := hs _ Ja
        simp only [List.length_cons] at l1
        by_cases hJB : ∃ x ∈ lefts L, G.adj x b
        · by_cases hJD : ∃ x ∈ lefts L, G.adj x d
          · obtain ⟨x, hx, xb⟩ := hJB
            obtain ⟨z, hz, zd⟩ := hJD
            have := hF.hit _ hK (by
              intro y hy
              refine ⟨fun e => pK (e ▸ hy), fun e => qK (e ▸ hy), fun h => ?_, fun h => ?_⟩
              · exact hcr x hx y hy (.inr (.inr (.inl ⟨noA x hx, noC x hx, xb, h⟩)))
              · exact hcr z hz y hy (.inr (.inr (.inr ⟨noA z hz, noC z hz, zd, h⟩))))
            omega
          · have dJ : d ∉ lefts L := fun h => noA d h da
            have := hs _ (Jc.cons (x := d) hd
              (by simp only [List.mem_cons, not_or]; exact ⟨Ne.symm ncd, dJ⟩)
              (by
                intro y hy
                rcases List.mem_cons.1 hy with rfl | hy
                · exact fun e => nadj_cd (G.symm e)
                · exact fun e => hJD ⟨y, hy, G.symm e⟩))
            simp only [List.length_cons] at this
            omega
        · have bJ : b ∉ lefts L := fun h => noC b h (G.symm cb)
          have := hs _ (Ja.cons (x := b) hb
            (by simp only [List.mem_cons, not_or]; exact ⟨Ne.symm nab, bJ⟩)
            (by
              intro y hy
              rcases List.mem_cons.1 hy with rfl | hy
              · exact fun e => nadj_ab (G.symm e)
              · exact fun e => hJB ⟨y, hy, G.symm e⟩))
          simp only [List.length_cons] at this
          omega

/-! ### Lemma 2 -/

section Star
variable {V : Type} (G : Graph V) (v : V)

/-- `inl u` is an old vertex, `inr (inl u)` the copy `u'`, and `inr (inr true)`,
`inr (inr false)` are `x`, `y`. -/
def starAdj : V ⊕ (V ⊕ Bool) → V ⊕ (V ⊕ Bool) → Prop
  | .inl u, .inl w => G.adj u w
  | .inl u, .inr (.inl w) => G.adj u w ∨ (G.adj v u ∧ u ≠ w)
  | .inr (.inl w), .inl u => G.adj u w ∨ (G.adj v u ∧ u ≠ w)
  | .inl u, .inr (.inr e) => e = true ∧ G.adj v u
  | .inr (.inr e), .inl u => e = true ∧ G.adj v u
  | .inr (.inl _), .inr (.inl _) => False
  | .inr (.inl _), .inr (.inr e) => e = false
  | .inr (.inr e), .inr (.inl _) => e = false
  | .inr (.inr e), .inr (.inr e') => e ≠ e'

noncomputable def star (N : List V) (hN : N.Nodup) : Graph (V ⊕ (V ⊕ Bool)) where
  verts := (G.verts.erase v).map Sum.inl ++
    ((N.map Sum.inl ++ [true, false].map Sum.inr : List (V ⊕ Bool)).map Sum.inr)
  nodup := by
    have h1 : (N.map Sum.inl ++ [true, false].map Sum.inr : List (V ⊕ Bool)).Nodup := by
      rw [List.nodup_append]
      refine ⟨nodup_map_inj (fun _ _ => Sum.inl.inj) hN, by simp, ?_⟩
      intro x hx y hy e
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨_, _, h⟩ := List.mem_map.1 hy
      rw [← h] at e; cases e
    rw [List.nodup_append]
    refine ⟨nodup_map_inj (fun _ _ => Sum.inl.inj) (G.nodup.erase v),
      nodup_map_inj (fun _ _ => Sum.inr.inj) h1, ?_⟩
    intro x hx y hy e
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨_, _, h⟩ := List.mem_map.1 hy
    rw [← h] at e; cases e
  adj := starAdj G v
  symm := by
    intro x y h
    rcases x with x | x | x <;> rcases y with y | y | y <;>
      first | exact G.symm h | exact Ne.symm h | exact h
  irrefl := by
    intro x h
    rcases x with x | x | x
    · exact G.irrefl x h
    · exact h
    · exact h rfl

end Star

theorem star_step : StarStatement := by
  intro V G v N s hG hs h4 hv hN memN
  let H := star G v N hN
  have ml : ∀ x, Sum.inl x ∈ H.verts ↔ x ≠ v ∧ x ∈ G.verts := by
    intro x; simp only [H, star, List.mem_append, List.mem_map]
    rw [← G.nodup.mem_erase_iff]; simp
  have mc : ∀ x, Sum.inr (Sum.inl x) ∈ H.verts ↔ x ∈ N := by
    intro x; simp [H, star]
  -- two distinct neighbours of `v` have no other common neighbour
  have c4 : ∀ z ∈ G.verts, z ≠ v → ∀ u ∈ G.verts, ∀ w ∈ G.verts, G.adj v u → G.adj v w →
      u ≠ w → G.adj z u → ¬ G.adj z w := fun z hz zv u hu w hw vu vw uw zu zw =>
    h4 ⟨v, u, z, w, hv, hu, hz, hw, vu, G.symm zu, zw, G.symm vw, Ne.symm zv, uw⟩
  -- a triangle `u, w, z'` with a single copy
  have copy : ∀ u ∈ G.verts, u ≠ v → ∀ w ∈ G.verts, w ≠ v → ∀ z ∈ N, G.adj u w →
      (G.adj u z ∨ (G.adj v u ∧ u ≠ z)) → ¬ (G.adj w z ∨ (G.adj v w ∧ w ≠ z)) := by
    intro u hu uv w hw wv z hz e h1 h2
    obtain ⟨hz, vz⟩ := (memN z).1 hz
    rcases h1 with h1 | ⟨h1, n1⟩ <;> rcases h2 with h2 | ⟨h2, n2⟩
    · exact hG u hu w hw z hz e h2 h1
    · exact c4 u hu uv w hw z hz h2 vz n2 e h1
    · exact c4 w hw wv u hu z hz h1 vz n1 (G.symm e) h2
    · exact hG.nbr hv hu hw h1 h2 e
  refine ⟨H, ?_, ?_, ?_⟩
  · have := List.length_erase_of_mem hv
    have := List.length_pos_of_mem hv
    simp only [H, star, List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega
  · have nb : ∀ u ∈ G.verts, ∀ w ∈ G.verts, G.adj v u → G.adj v w → ¬ G.adj u w :=
      fun u hu w hw => hG.nbr hv hu hw
    intro x hx y hy z hz h1 h2 h3
    rcases x with x | x | x <;> rcases y with y | y | y <;> rcases z with z | z | z <;>
      (try simp only [ml, mc] at hx hy hz) <;>
      simp only [H, star, starAdj] at h1 h2 h3
    all_goals first
      | contradiction
      | exact hG x hx.2 y hy.2 z hz.2 h1 h2 h3
      | exact copy x hx.2 hx.1 y hy.2 hy.1 z hz h1 h3 h2
      | exact copy x hx.2 hx.1 z hz.2 hz.1 y hy h3 h1 h2
      | exact copy y hy.2 hy.1 z hz.2 hz.1 x hx h2 h1 h3
      | exact nb x hx.2 y hy.2 h3.2 h2.2 h1
      | exact nb x hx.2 z hz.2 h1.2 h2.2 h3
      | exact nb y hy.2 z hz.2 h1.2 h3.2 h2
      | (revert h1 h2 h3; revert x; intro x; cases x <;> simp_all)
      | (revert h1 h2 h3; revert y; intro y; cases y <;> simp_all)
      | (revert h1 h2 h3; revert z; intro z; cases z <;> simp_all)
  · intro L hL
    rw [length_split L, length_split (rights L)]
    have hJ : G.Indep (lefts L) := by
      refine ⟨nodup_lefts hL.1, ?_, ?_⟩
      · intro x hx; exact ((ml x).1 (hL.2.1 _ (mem_lefts.1 hx))).2
      · intro x hx y hy; exact hL.2.2 _ (mem_lefts.1 hx) _ (mem_lefts.1 hy)
    have hKn := nodup_lefts (nodup_rights hL.1)
    have hEn := nodup_rights (nodup_rights hL.1)
    have hE : (rights (rights L)).length ≤ 1 := by
      match hh : rights (rights L) with
      | [] => simp
      | [_] => simp
      | x :: y :: l =>
        rw [hh] at hEn
        have hxy : x ≠ y := by
          intro e; subst e; simp at hEn
        exact absurd hxy (hL.2.2 _ (mem_rights.1 (mem_rights.1 (hh ▸ (by simp : x ∈ x :: y :: l))))
          _ (mem_rights.1 (mem_rights.1 (hh ▸ (by simp : y ∈ x :: y :: l)))))
    have KN : ∀ w ∈ lefts (rights L), w ∈ N := fun w hw =>
      (mc w).1 (hL.2.1 _ (mem_rights.1 (mem_lefts.1 hw)))
    have hJK : ∀ u ∈ lefts L, ∀ w ∈ lefts (rights L), ¬ (G.adj u w ∨ (G.adj v u ∧ u ≠ w)) :=
      fun u hu w hw => hL.2.2 _ (mem_lefts.1 hu) _ (mem_rights.1 (mem_lefts.1 hw))
    have b1 := hs _ hJ
    by_cases hU : ∃ u ∈ lefts L, G.adj v u
    · obtain ⟨u, hu, vu⟩ := hU
      have Ku : ∀ w ∈ lefts (rights L), w ∈ [u] := by
        intro w hw
        by_cases e : u = w
        · simp [e]
        · exact absurd (.inr ⟨vu, e⟩) (hJK u hu w hw)
      have k1 := hKn.length_le_of_subset Ku
      simp only [List.length_cons, List.length_nil] at k1
      by_cases hK0 : lefts (rights L) = []
      · have := congrArg List.length hK0; simp only [List.length_nil] at this; omega
      · obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hK0
        have hE0 : rights (rights L) = [] := by
          apply List.eq_nil_iff_forall_not_mem.2
          intro e he
          cases e with
          | true => exact hL.2.2 _ (mem_lefts.1 hu) _ (mem_rights.1 (mem_rights.1 he)) ⟨rfl, vu⟩
          | false =>
            exact hL.2.2 _ (mem_rights.1 (mem_lefts.1 hw)) _ (mem_rights.1 (mem_rights.1 he)) rfl
        have := congrArg List.length hE0; simp only [List.length_nil] at this; omega
    · have hJKi : G.Indep (lefts L ++ lefts (rights L)) := by
        refine ⟨?_, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hJ.1, hKn, ?_⟩
          intro x hx y hy e
          subst e
          exact hU ⟨x, hx, ((memN x).1 (KN x hy)).2⟩
        · intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact hJ.2.1 x hx
          · exact ((memN x).1 (KN x hx)).1
        · intro x hx y hy
          rcases List.mem_append.1 hx with hx | hx <;> rcases List.mem_append.1 hy with hy | hy
          · exact hJ.2.2 x hx y hy
          · exact fun e => hJK x hx y hy (.inl e)
          · exact fun e => hJK y hy x hx (.inl (G.symm e))
          · have h1 := (memN x).1 (KN x hx)
            have h2 := (memN y).1 (KN y hy)
            exact hG.nbr hv h1.1 h2.1 h1.2 h2.2
      have := hs _ hJKi
      rw [List.length_append] at this
      omega

/-! ### Kernel check of the certificates -/

/-- `true` only if every independent sublist of `cand` has at most `k` elements. -/
def bound (adj : Nat → Nat → Bool) : Nat → List Nat → Nat → Bool
  | _, [], _ => true
  | 0, _ :: _, _ => false
  | _ + 1, _ :: _, 0 => false
  | fuel + 1, v :: vs, k + 1 =>
    bound adj fuel (vs.filter fun w => !adj v w) k && bound adj fuel vs (k + 1)

theorem bound_sound (adj : Nat → Nat → Bool) :
    ∀ fuel cand k, bound adj fuel cand k = true →
      ∀ L : List Nat, L.Nodup → (∀ x ∈ L, x ∈ cand) → (∀ x ∈ L, ∀ y ∈ L, adj x y = false) →
        L.length ≤ k := by
  intro fuel
  induction fuel with
  | zero =>
    intro cand k h L _ hs _
    cases cand with
    | nil =>
      have : L = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by simpa using hs x hx
      simp [this]
    | cons v vs => simp [bound] at h
  | succ fuel ih =>
    intro cand k h L hn hs hi
    cases cand with
    | nil =>
      have : L = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by simpa using hs x hx
      simp [this]
    | cons v vs =>
      cases k with
      | zero => simp [bound] at h
      | succ k =>
        simp only [bound, Bool.and_eq_true] at h
        by_cases hv : v ∈ L
        · have := ih _ _ h.1 (L.erase v) (hn.erase v) (by
            intro x hx
            obtain ⟨xv, hx⟩ := hn.mem_erase_iff.1 hx
            rcases List.mem_cons.1 (hs x hx) with e | h'
            · exact absurd e xv
            · simp [h', hi v hv x hx]) (by
            intro x hx y hy
            exact hi x (List.mem_of_mem_erase hx) y (List.mem_of_mem_erase hy))
          rw [List.length_erase_of_mem hv] at this
          omega
        · refine ih _ _ h.2 L hn ?_ hi
          intro x hx
          rcases List.mem_cons.1 (hs x hx) with rfl | h'
          · exact absurd hx hv
          · exact h'

def Cert.verts (c : Cert) : List Nat := List.range c.order

def Cert.indep (c : Cert) (L : List Nat) : Bool :=
  L.all fun x => decide (x < c.order) && L.all fun y => !c.badj x y

/-- The complete Boolean check evaluated by the kernel. -/
def Cert.check (c : Cert) : Bool :=
  decide (c.order = c.gain + 4) &&
  (c.verts.all fun x => c.verts.all fun y =>
    c.badj x y == (c.edges.contains (x, y) || c.edges.contains (y, x))) &&
  (c.verts.all fun x => c.verts.all fun y => !c.badj x y ||
    c.verts.all fun z => !(c.badj y z && c.badj x z)) &&
  bound c.badj c.order c.verts (c.steps + 2) &&
  (decide (c.p < c.order) && decide (c.q < c.order) && c.p != c.q && !c.badj c.p c.q) &&
  (c.verts.all fun y => !(c.badj c.p y && c.badj c.q y)) &&
  (decide c.wB.Nodup && c.indep c.wB) && (decide c.wD.Nodup && c.indep c.wD) &&
  (c.wB.all fun y => !c.wD.contains y) &&
  ((c.wB ++ c.wD).all fun y => y != c.p && y != c.q && !c.badj c.p y && !c.badj c.q y) &&
  bound c.badj c.order
    (c.verts.filter fun y => y != c.p && y != c.q && !c.wB.contains y && !c.wD.contains y)
    (c.steps + 1)

theorem Cert.indep_sound {c : Cert} {L : List Nat} (hn : L.Nodup) (h : c.indep L = true) :
    c.graph.Indep L := by
  simp only [Cert.indep, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  refine ⟨hn, fun x hx => List.mem_range.2 (h x hx).1, fun x hx y hy e => ?_⟩
  have := (h x hx).2 y hy
  simp only [Cert.graph] at e
  rw [this] at e; cases e

theorem Cert.check_sound (c : Cert) (h : c.check = true) : c.Valid := by
  simp only [Cert.check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  have alphaOf : ∀ cand k, bound c.badj c.order cand k = true → ∀ L, c.graph.Indep L →
      (∀ x ∈ L, x ∈ cand) → L.length ≤ k := by
    intro cand k hb L hL hs
    refine bound_sound c.badj _ _ _ hb L hL.1 hs ?_
    intro x hx y hy
    have := hL.2.2 x hx y hy
    simpa [Cert.graph] using this
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, bne_iff_ne, Cert.verts, List.mem_range, List.mem_append,
    beq_iff_eq, List.contains_eq_mem, decide_eq_false_iff_not, Bool.and_eq_false_iff]
    at h1 h2 h3 h5 h6 h7 h8 h9 h10
  refine ⟨h1, ?_, ?_⟩
  · intro x hx y hy
    rw [h2 x hx y hy]; simp
  · constructor
    · intro x hx y hy z hz e1 e2 e3
      simp only [Cert.graph, List.mem_range] at *
      rcases h3 x hx y hy with h | h
      · rw [h] at e1; cases e1
      · rcases h z hz with h | h
        · rw [h] at e2; cases e2
        · rw [h] at e3; cases e3
    · intro L hL; exact alphaOf _ _ h4 L hL hL.2.1
    · exact List.mem_range.2 h5.1.1.1
    · exact List.mem_range.2 h5.1.1.2
    · exact h5.1.2
    · simp [Cert.graph, h5.2]
    · intro y hy e1 e2
      simp only [Cert.graph, List.mem_range] at *
      rcases h6 y hy with h | h
      · rw [h] at e1; cases e1
      · rw [h] at e2; cases e2
    · exact Cert.indep_sound h7.1 h7.2
    · exact Cert.indep_sound h8.1 h8.2
    · exact h9
    · intro y hy
      have := h10 y (.inl hy)
      simp only [Cert.graph]
      exact ⟨this.1.1.1, this.1.1.2, by simp [this.1.2], by simp [this.2]⟩
    · intro y hy
      have := h10 y (.inr hy)
      simp only [Cert.graph]
      exact ⟨this.1.1.1, this.1.1.2, by simp [this.1.2], by simp [this.2]⟩
    · intro L hL ho
      refine alphaOf _ _ h11 L hL ?_
      intro x hx
      have := ho x hx
      have hm := hL.2.1 x hx
      simp only [Cert.graph] at hm
      simp [Cert.verts, List.mem_range.1 hm, this]

theorem certificates : CertificatesStatement :=
  ⟨⟨cert1.check_sound (by decide +kernel), rfl, rfl⟩,
   ⟨cert2.check_sound (by decide +kernel), rfl, rfl⟩,
   ⟨cert3.check_sound (by decide +kernel), rfl, rfl⟩,
   ⟨cert4.check_sound (by decide +kernel), rfl, rfl⟩,
   ⟨cert6.check_sound (by decide +kernel), rfl, rfl⟩⟩

/-- Planted errors: the checker rejects the three-step certificate with empty `W` sets,
with edge `(0,4)` missing, with `pq` added, and with a wrong gain. -/
theorem planted_errors_rejected :
    ({ cert3 with wB := [], wD := [] } : Cert).check = false ∧
    ({ cert3 with edges := cert3.edges.tail, mask := cert3.mask - 2 ^ 4 } : Cert).check = false ∧
    ({ cert3 with edges := (1, 2) :: cert3.edges, mask := cert3.mask + 2 ^ 66 } : Cert).check
      = false ∧
    ({ cert3 with gain := 14 } : Cert).check = false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ### Existence of graphs with given parameters -/

/-- There is a triangle-free graph of order `n` with independence number at most `s`. -/
def Real (n s : Nat) : Prop :=
  ∃ (V : Type) (G : Graph V), G.verts.length = n ∧ G.TriFree ∧ G.AlphaLe s

/-- The induced subgraph on a duplicate-free list of vertices. -/
def Graph.induce {V : Type} (G : Graph V) (M : List V) (h : M.Nodup) : Graph V where
  verts := M
  nodup := h
  adj := G.adj
  symm := G.symm
  irrefl := G.irrefl

theorem Real.mono {n s m s' : Nat} (h : Real n s) (hm : m ≤ n) (hs : s ≤ s') : Real m s' := by
  obtain ⟨V, G, hn, hT, hA⟩ := h
  have sub : ∀ x ∈ G.verts.take m, x ∈ G.verts := fun x hx => List.mem_of_mem_take hx
  refine ⟨V, G.induce (G.verts.take m) (G.nodup.sublist (List.take_sublist _ _)), ?_, ?_, ?_⟩
  · simp only [Graph.induce, List.length_take]; omega
  · intro x hx y hy z hz; exact hT x (sub x hx) y (sub y hy) z (sub z hz)
  · intro L hL
    exact Nat.le_trans (hA L ⟨hL.1, fun x hx => sub x (hL.2.1 x hx), hL.2.2⟩) hs

theorem glue_cert {c : Cert} (hc : c.Valid) {V : Type} {G : Graph V} {s : Nat}
    (hT : G.TriFree) (hA : G.AlphaLe s) (h4 : G.HasC4) :
    ∃ (W : Type) (H : Graph W), H.verts.length = G.verts.length + c.gain ∧
      H.TriFree ∧ H.AlphaLe (s + c.steps) := by
  obtain ⟨a, x, b, d, h4⟩ := h4
  obtain ⟨H, h1, h2, h3⟩ := gluing _ _ G c.graph a x b d c.p c.q c.wB c.wD s c.steps hT hA h4 hc.2.2
  refine ⟨_, H, ?_, h2, h3⟩
  have : c.graph.verts.length = c.order := List.length_range
  have := hc.1
  omega

theorem six_step_c4 : SixStepC4Statement := fun _ _ _ hT hA h4 =>
  glue_cert certificates.2.2.2.2.1 hT hA h4

/-! ### Adding edges until no more fit -/

theorem countP_lt {α} {p q : α → Bool} (himp : ∀ x, q x = true → p x = true) {l : List α}
    {a : α} (ha : a ∈ l) (hp : p a = true) (hq : q a = false) : l.countP q < l.countP p := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    have le : l.countP q ≤ l.countP p := List.countP_mono_left fun x _ => himp x
    rcases List.mem_cons.1 ha with rfl | ha
    · simp [hp, hq]; omega
    · have := ih ha
      have := himp b
      cases h1 : q b <;> cases h2 : p b <;> simp_all <;> omega

/-- Every nonadjacent pair has a common neighbour. -/
def Saturated {V : Type} (G : Graph V) : Prop :=
  ∀ x ∈ G.verts, ∀ y ∈ G.verts, x ≠ y → ¬ G.adj x y → ∃ z ∈ G.verts, G.adj x z ∧ G.adj z y

/-- Number of ordered nonadjacent pairs. -/
noncomputable def nonEdges {V : Type} (G : Graph V) : Nat :=
  (G.verts.flatMap fun x => G.verts.map fun y => (x, y)).countP fun e => decide (¬ G.adj e.1 e.2)

theorem saturate {V : Type} (s : Nat) : ∀ (m : Nat) (G : Graph V), nonEdges G = m →
    G.TriFree → G.AlphaLe s →
    ∃ G' : Graph V, G'.verts = G.verts ∧ G'.TriFree ∧ G'.AlphaLe s ∧ Saturated G' := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro G hm hT hA
    by_cases hS : Saturated G
    · exact ⟨G, rfl, hT, hA, hS⟩
    · have : ∃ u ∈ G.verts, ∃ w ∈ G.verts, u ≠ w ∧ ¬ G.adj u w ∧
          ∀ z ∈ G.verts, G.adj u z → ¬ G.adj z w := by
        apply Classical.byContradiction
        intro hne
        apply hS
        intro x hx y hy nxy axy
        apply Classical.byContradiction
        intro hz
        exact hne ⟨x, hx, y, hy, nxy, axy, fun z hz' h1 h2 => hz ⟨z, hz', h1, h2⟩⟩
      obtain ⟨u, hu, w, hw, uw, auw, hz⟩ := this
      let G' : Graph V :=
        { verts := G.verts
          nodup := G.nodup
          adj := fun x y => G.adj x y ∨ (x = u ∧ y = w) ∨ (x = w ∧ y = u)
          symm := by
            intro x y h
            rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
            · exact .inl (G.symm h)
            · exact .inr (.inr ⟨h', h⟩)
            · exact .inr (.inl ⟨h', h⟩)
          irrefl := by
            intro x h
            rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
            · exact G.irrefl x h
            · exact uw (h.symm.trans h')
            · exact uw (h'.symm.trans h) }
      have hz' : ∀ z ∈ G.verts, G.adj w z → ¬ G.adj z u := fun z h h1 h2 =>
        hz z h (G.symm h2) (G.symm h1)
      have hT' : G'.TriFree := by
        intro x hx y hy z hzv h1 h2 h3
        have ir := G.irrefl
        have sy : ∀ a b, G.adj a b → G.adj b a := fun a b h => G.symm h
        rcases h1 with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with h2 | ⟨e2, e2'⟩ | ⟨e2, e2'⟩ <;>
        rcases h3 with h3 | ⟨e3, e3'⟩ | ⟨e3, e3'⟩ <;>
        first
          | exact hT x hx y hy z hzv h1 h2 h3
          | grind
      have hA' : G'.AlphaLe s := fun L hL =>
        hA L ⟨hL.1, hL.2.1, fun x hx y hy e => hL.2.2 x hx y hy (.inl e)⟩
      have lt : nonEdges G' < m := by
        rw [← hm]; unfold nonEdges
        refine countP_lt (a := (u, w)) ?_ ?_ ?_ ?_
        · intro e he
          simp only [decide_eq_true_eq] at he ⊢
          exact fun h => he (.inl h)
        · simp only [List.mem_flatMap, List.mem_map]
          exact ⟨u, hu, w, hw, rfl⟩
        · simpa using auw
        · simp [G']
      exact ih _ lt G' rfl hT' hA'

/-! ### A vertex of degree four -/

noncomputable def nbrs {V : Type} (G : Graph V) (v : V) : List V := G.verts.filter fun x => decide (G.adj v x)

theorem mem_nbrs {V : Type} {G : Graph V} {v x : V} :
    x ∈ nbrs G v ↔ x ∈ G.verts ∧ G.adj v x := by simp [nbrs]

theorem nbrs_nodup {V : Type} (G : Graph V) (v : V) : (nbrs G v).Nodup := nodup_filter' G.nodup

theorem nbrs_indep {V : Type} {G : Graph V} (hT : G.TriFree) {v : V} (hv : v ∈ G.verts) :
    G.Indep (nbrs G v) :=
  ⟨nbrs_nodup G v, fun _ hx => (mem_nbrs.1 hx).1, fun _ hx _ hy =>
    hT.nbr hv (mem_nbrs.1 hx).1 (mem_nbrs.1 hy).1 (mem_nbrs.1 hx).2 (mem_nbrs.1 hy).2⟩

theorem length_flatMap_le {α β} (f : α → List β) (k : Nat) (l : List α)
    (h : ∀ x ∈ l, (f x).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- The counting `n ≤ 1 + Δ²` for `Δ ≤ 3`. -/
theorem exists_degree_four {V : Type} {G : Graph V} (hS : Saturated G) (hn : 11 ≤ G.verts.length) :
    ∃ v ∈ G.verts, 4 ≤ (nbrs G v).length := by
  apply Classical.byContradiction
  intro hne
  have deg : ∀ v ∈ G.verts, (nbrs G v).length ≤ 3 := by
    intro v hv
    apply Classical.byContradiction
    intro h
    exact hne ⟨v, hv, by omega⟩
  obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos (by omega : 0 < G.verts.length)
  have sub : G.verts ⊆
      v :: (nbrs G v ++ (nbrs G v).flatMap fun u => (nbrs G u).erase v) := by
    intro x hx
    by_cases e : x = v
    · simp [e]
    · by_cases a : G.adj v x
      · simp [mem_nbrs, hx, a]
      · obtain ⟨z, hz, h1, h2⟩ := hS v hv x hx (Ne.symm e) a
        refine List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨z, ?_, ?_⟩))
        · exact mem_nbrs.2 ⟨hz, h1⟩
        · exact (nbrs_nodup G z).mem_erase_iff.2 ⟨e, mem_nbrs.2 ⟨hx, h2⟩⟩
  have h1 := G.nodup.length_le_of_subset sub
  have h2 := length_flatMap_le (fun u => (nbrs G u).erase v) 2 (nbrs G v) (by
    intro u hu
    obtain ⟨hu, vu⟩ := mem_nbrs.1 hu
    have := List.length_erase_of_mem (mem_nbrs.2 ⟨hv, G.symm vu⟩)
    have := deg u hu
    omega)
  have := deg v hv
  simp only [List.length_cons, List.length_append] at h1
  omega

/-! ### `R(3,4) ≤ 9` -/

theorem three_of_length {α} {l : List α} (h : 3 ≤ l.length) (hn : l.Nodup) :
    ∃ a b c, a ∈ l ∧ b ∈ l ∧ c ∈ l ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  match l, h, hn with
  | a :: b :: c :: l, _, hn =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    exact ⟨a, b, c, by simp, by simp, by simp, hn.1.1, hn.1.2.1, hn.2.1.1⟩

theorem indep3 {V : Type} {G : Graph V} {a b c : V} (ha : a ∈ G.verts) (hb : b ∈ G.verts)
    (hc : c ∈ G.verts) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (h1 : ¬ G.adj a b)
    (h2 : ¬ G.adj a c) (h3 : ¬ G.adj b c) : G.Indep [a, b, c] := by
  refine ((Graph.indep_nil.cons hc (by simp) (by simp)).cons hb (by simpa using bc) ?_).cons ha
    (by simp [ab, ac]) ?_
  · intro y hy; rw [List.mem_singleton.1 hy]; exact h3
  · intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h1
    · rw [List.mem_singleton.1 hy]; exact h2

theorem ramsey33 {V : Type} {G : Graph V} (hT : G.TriFree) {M : List V} (hn : M.Nodup)
    (hM : ∀ x ∈ M, x ∈ G.verts) (h6 : 6 ≤ M.length) :
    ∃ L, G.Indep L ∧ (∀ x ∈ L, x ∈ M) ∧ L.length = 3 := by
  match M, hn, hM, h6 with
  | w :: M, hn, hM, h6 =>
    have hw := hM w (by simp)
    have hM' : ∀ x ∈ M, x ∈ G.verts := fun x hx => hM x (by simp [hx])
    obtain ⟨wM, hn⟩ := List.nodup_cons.1 hn
    have sp := filter_split (fun x => decide (G.adj w x)) M
    simp only [List.length_cons] at h6
    by_cases h : 3 ≤ (M.filter fun x => decide (G.adj w x)).length
    · obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := three_of_length h (nodup_filter' hn)
      simp only [List.mem_filter, decide_eq_true_eq] at ha hb hc
      refine ⟨[a, b, c], indep3 (hM' a ha.1) (hM' b hb.1) (hM' c hc.1) ab ac bc
        (hT.nbr hw (hM' a ha.1) (hM' b hb.1) ha.2 hb.2)
        (hT.nbr hw (hM' a ha.1) (hM' c hc.1) ha.2 hc.2)
        (hT.nbr hw (hM' b hb.1) (hM' c hc.1) hb.2 hc.2), ?_, rfl⟩
      simp [ha.1, hb.1, hc.1]
    · obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := three_of_length
        (l := M.filter fun x => !decide (G.adj w x)) (by omega) (nodup_filter' hn)
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at ha hb hc
      have fin : ∀ x y, x ∈ M → y ∈ M → ¬ G.adj w x → ¬ G.adj w y → x ≠ y → ¬ G.adj x y →
          ∃ L, G.Indep L ∧ (∀ z ∈ L, z ∈ w :: M) ∧ L.length = 3 := by
        intro x y hx hy wx wy xy axy
        refine ⟨[w, x, y], indep3 hw (hM' x hx) (hM' y hy) (fun e => wM (e ▸ hx))
          (fun e => wM (e ▸ hy)) xy wx wy axy, ?_, rfl⟩
        simp [hx, hy]
      by_cases h1 : G.adj a b
      · by_cases h2 : G.adj b c
        · exact fin a c ha.1 hc.1 ha.2 hc.2 ac
            (hT a (hM' a ha.1) b (hM' b hb.1) c (hM' c hc.1) h1 h2)
        · exact fin b c hb.1 hc.1 hb.2 hc.2 bc h2
      · exact fin a b ha.1 hb.1 ha.2 hb.2 ab h1

/-- The degree sum is even. -/
theorem handshake {V : Type} (G : Graph V) (l : List V) :
    ∃ m, (l.map fun x => l.countP fun y => decide (G.adj x y)).sum = 2 * m := by
  induction l with
  | nil => exact ⟨0, rfl⟩
  | cons a l ih =>
    obtain ⟨m, hm⟩ := ih
    have key : ∀ k : List V, (k.map fun x => (a :: l).countP fun y => decide (G.adj x y)).sum =
        (k.map fun x => l.countP fun y => decide (G.adj x y)).sum +
          k.countP fun y => decide (G.adj a y) := by
      intro k
      induction k with
      | nil => rfl
      | cons b k ih =>
        have e : G.adj b a ↔ G.adj a b := ⟨G.symm, G.symm⟩
        simp only [List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢
        rw [ih]
        simp only [e]
        omega
    refine ⟨m + l.countP fun y => decide (G.adj a y), ?_⟩
    have := key l
    simp only [List.map_cons, List.sum_cons]
    rw [this, hm]
    simp only [List.countP_cons, G.irrefl a, decide_false]
    simp
    omega

theorem sum_const {α} (f : α → Nat) (k : Nat) (l : List α) (h : ∀ x ∈ l, f x = k) :
    (l.map f).sum = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, h a (by simp),
      ih fun x hx => h x (by simp [hx]), Nat.add_mul, Nat.one_mul]
    omega

theorem ramsey34 {n : Nat} (h : Real n 3) : n ≤ 8 := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨V, G, h9, hT, hA⟩ := h.mono (m := 9) (by omega) (Nat.le_refl 3)
  have deg : ∀ v ∈ G.verts, (G.verts.countP fun y => decide (G.adj v y)) = 3 := by
    intro v hv
    rw [List.countP_eq_length_filter]
    have up := hA _ (nbrs_indep hT hv)
    unfold nbrs at up
    apply Classical.byContradiction
    intro ne
    have sp := filter_split (fun x => decide (G.adj v x)) G.verts
    have vm : v ∈ G.verts.filter fun x => !decide (G.adj v x) := by
      simp [hv, G.irrefl v]
    have el := List.length_erase_of_mem vm
    have nd : ((G.verts.filter fun x => !decide (G.adj v x)).erase v).Nodup :=
      (nodup_filter' G.nodup).erase v
    have hm : ∀ x ∈ (G.verts.filter fun x => !decide (G.adj v x)).erase v,
        x ≠ v ∧ x ∈ G.verts ∧ ¬ G.adj v x := by
      intro x hx
      have := (nodup_filter' G.nodup).mem_erase_iff.1 hx
      simpa using this
    obtain ⟨L, hL, sL, l3⟩ := ramsey33 hT nd (fun x hx => (hm x hx).2.1) (by omega)
    have := hA _ (hL.cons hv (fun h => (hm v (sL v h)).1 rfl) fun y hy => (hm y (sL y hy)).2.2)
    simp only [List.length_cons] at this
    omega
  obtain ⟨m, hm⟩ := handshake G G.verts
  rw [sum_const _ 3 _ deg, h9] at hm
  omega

/-! ### The gains -/

theorem cert1_c4 : cert1.graph.Cycle4 0 3 1 5 := by
  unfold Graph.Cycle4 Cert.graph
  decide +kernel

theorem base_graph : ∃ G : Graph Nat, G.verts.length = 8 ∧ G.TriFree ∧ G.AlphaLe 3 ∧ G.HasC4 :=
  ⟨cert1.graph, by decide +kernel, certificates.1.1.2.2.tri, certificates.1.1.2.2.alpha,
    0, 3, 1, 5, cert1_c4⟩

theorem real_twelve {s : Nat} (hs : 4 ≤ s) : Real 12 s := by
  obtain ⟨G, h8, hT, hA, h4⟩ := base_graph
  obtain ⟨W, H, h1, h2, h3⟩ := glue_cert certificates.1.1 hT hA h4
  have g : cert1.gain = 4 := rfl
  have t : cert1.steps = 1 := rfl
  have : Real 12 4 := ⟨W, H, by omega, h2, by rw [t] at h3; exact h3⟩
  exact this.mono (Nat.le_refl _) hs

/-- `g` more vertices for `t` more units of independence, for all `s = k - 1 ≥ 3`. -/
def Gain (t g : Nat) : Prop := ∀ s, 3 ≤ s → ∀ n, Real n s → Real (n + g) (s + t)

theorem gain_succ {t g : Nat} (ih : Gain t g) {c : Cert} (hc : c.Valid)
    (ht : c.steps = t + 1) (hg : c.gain ≤ 5 + g) : Gain (t + 1) c.gain := by
  intro s hs n hn
  by_cases s3 : s = 3
  · subst s3
    have := ramsey34 hn
    obtain ⟨G, h8, hT, hA, h4⟩ := base_graph
    obtain ⟨W, H, h1, h2, h3⟩ := glue_cert hc hT hA h4
    rw [ht] at h3
    exact Real.mono ⟨W, H, h1, h2, h3⟩ (by omega) (Nat.le_refl _)
  · have big : ∃ N, n ≤ N ∧ 12 ≤ N ∧ Real N s := by
      by_cases h : 12 ≤ n
      · exact ⟨n, Nat.le_refl _, h, hn⟩
      · exact ⟨12, by omega, Nat.le_refl _, real_twelve (by omega)⟩
    obtain ⟨N, nN, N12, V, G, hl, hT, hA⟩ := big
    obtain ⟨G', hv, hT', hA', hS⟩ := saturate s _ G rfl hT hA
    rw [← hv] at hl
    by_cases h4 : G'.HasC4
    · obtain ⟨W, H, h1, h2, h3⟩ := glue_cert hc hT' hA' h4
      rw [ht] at h3
      exact Real.mono ⟨W, H, h1, h2, h3⟩ (by omega) (Nat.le_refl _)
    · obtain ⟨v, hv, hd⟩ := exists_degree_four hS (by omega)
      obtain ⟨H, h1, h2, h3⟩ :=
        star_step V G' v (nbrs G' v) s hT' hA' h4 hv (nbrs_nodup G' v) fun _ => mem_nbrs
      have r : Real (N + 5) (s + 1) :=
        Real.mono ⟨_, H, rfl, h2, h3⟩ (by omega) (Nat.le_refl _)
      exact (ih (s + 1) (by omega) _ r).mono (by omega) (by omega)

theorem gain0 : Gain 0 0 := fun _ _ _ h => h
theorem gain1 : Gain 1 4 := gain_succ gain0 certificates.1.1 rfl (by decide)
theorem gain2 : Gain 2 8 := gain_succ gain1 certificates.2.1.1 rfl (by decide)
theorem gain3 : Gain 3 13 := gain_succ gain2 certificates.2.2.1.1 rfl (by decide)
theorem gain4 : Gain 4 18 := gain_succ gain3 certificates.2.2.2.1.1 rfl (by decide)
theorem gain5 : Gain 5 22 := fun s hs n h => gain1 (s + 4) (by omega) _ (gain4 s hs n h)

/-! ### Ramsey numbers -/

theorem forces_square {V : Type} {G : Graph V} (hT : G.TriFree) : ∀ (k : Nat) (M : List V),
    M.Nodup → (∀ x ∈ M, x ∈ G.verts) → k * k ≤ M.length →
    ∃ L, G.Indep L ∧ (∀ x ∈ L, x ∈ M) ∧ L.length = k := by
  intro k
  induction k with
  | zero => intro M _ _ _; exact ⟨[], Graph.indep_nil, by simp, rfl⟩
  | succ k ih =>
    intro M hn hM hk
    have e : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    match M, hn, hM, hk with
    | [], _, _, hk => simp at hk
    | v :: M, hn, hM, hk =>
      have hv := hM v (by simp)
      have hM' : ∀ x ∈ M, x ∈ G.verts := fun x hx => hM x (by simp [hx])
      obtain ⟨vM, hn⟩ := List.nodup_cons.1 hn
      have sp := filter_split (fun x => decide (G.adj v x)) M
      simp only [List.length_cons] at hk
      by_cases h : k + 1 ≤ (M.filter fun x => decide (G.adj v x)).length
      · have mem : ∀ x ∈ (M.filter fun x => decide (G.adj v x)).take (k + 1),
            x ∈ M ∧ G.adj v x := by
          intro x hx
          simpa using List.mem_of_mem_take hx
        refine ⟨(M.filter fun x => decide (G.adj v x)).take (k + 1), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
        · exact (nodup_filter' hn).sublist (List.take_sublist _ _)
        · exact fun x hx => hM' x (mem x hx).1
        · exact fun x hx y hy =>
            hT.nbr hv (hM' x (mem x hx).1) (hM' y (mem y hy).1) (mem x hx).2 (mem y hy).2
        · exact fun x hx => List.mem_cons_of_mem _ (mem x hx).1
        · rw [List.length_take]; omega
      · have mem : ∀ x ∈ M.filter fun x => !decide (G.adj v x), x ∈ M ∧ ¬ G.adj v x := by
          intro x hx; simpa using hx
        obtain ⟨L, hL, sL, l⟩ := ih (M.filter fun x => !decide (G.adj v x)) (nodup_filter' hn)
          (fun x hx => hM' x (mem x hx).1) (by omega)
        refine ⟨v :: L, hL.cons hv (fun h => vM (mem v (sL v h)).1)
          (fun y hy => (mem y (sL y hy)).2), ?_, by simp [l]⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · simp
        · exact List.mem_cons_of_mem _ (mem x (sL x hx)).1

theorem ramsey_exists : RamseyExistsStatement := by
  intro k
  have ex : Forces (k * k) k := by
    intro V G hl hT
    obtain ⟨L, h, _, l⟩ := forces_square hT k G.verts G.nodup (fun _ h => h) (by omega)
    exact ⟨L, h, l⟩
  have least : ∀ n, Forces n k → ∃ r, IsRamsey3 k r := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases h : ∃ m, m < n ∧ Forces m k
      · obtain ⟨m, hm, fm⟩ := h
        exact ih m hm fm
      · exact ⟨n, hn, fun m fm => Classical.byContradiction fun hl => h ⟨m, by omega, fm⟩⟩
  exact least _ ex

/-- Orders that do not force an independent set of size `s + 1` are those of the graphs above. -/
theorem not_forces_iff {n s : Nat} : ¬ Forces n (s + 1) ↔ Real n s := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hr
    apply h
    intro V G hl hT
    apply Classical.byContradiction
    intro hL
    refine hr ⟨V, G, hl, hT, fun L hi => ?_⟩
    apply Classical.byContradiction
    intro hlen
    refine hL ⟨L.take (s + 1), hi.mono (hi.1.sublist (List.take_sublist _ _))
      (fun x hx => List.mem_of_mem_take hx), ?_⟩
    rw [List.length_take]; omega
  · rintro ⟨V, G, hl, hT, hA⟩ hF
    obtain ⟨L, hi, l⟩ := hF V G hl hT
    have := hA L hi
    omega

theorem gain_statement {t g : Nat} (h : Gain t g) : GainStatement t g := by
  intro k hk r r' hr hr'
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
  have rpos : 0 < r := by
    apply Classical.byContradiction
    intro h0
    have h0 : r = 0 := by omega
    have : Real 0 s := (real_twelve (s := s + 4) (by omega)).mono (m := 0) (by omega)
      (Nat.le_refl _) |> fun ⟨V, G, hl, hT, _⟩ => ⟨V, G, hl, hT, fun L hL => by
        have := hL.1.length_le_of_subset hL.2.1
        omega⟩
    exact not_forces_iff.2 this (h0 ▸ hr.1)
  have h1 : Real (r - 1) s := not_forces_iff.1 fun hF => by
    have := hr.2 _ hF
    omega
  have h2 := h s (by omega) _ h1
  apply Classical.byContradiction
  intro lt
  have h3 : Real r' (s + t) := h2.mono (by omega) (Nat.le_refl _)
  have e : s + 1 + t = s + t + 1 := by omega
  exact not_forces_iff.2 h3 (e ▸ hr'.1)

/-- The three-step bound 13 for every `k ≥ 4`. -/
theorem main : MainStatement := gain_statement gain3

/-- Supporting bounds 4, 8, 18, 22; not claimed as new. -/
theorem supporting : SupportingStatement :=
  ⟨gain_statement gain1, gain_statement gain2, gain_statement gain4, gain_statement gain5⟩

end Erdos544
