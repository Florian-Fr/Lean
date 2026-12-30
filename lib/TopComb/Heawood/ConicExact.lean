module

public import TopComb.ExteriorRank.RobustConicRank

/-!
# Exactness of the chain complexes of conic complexes

A family of faces is `r`-conic if every set `U` of at most `r` vertices has a vertex `a` such that
`insert a s` is a face for every face `s ⊆ U`.  A theorem of Barmak says that a `(2n+2)`-conic
complex is `n`-connected.  This file proves the homological form over an arbitrary field, which is
`TopComb.Heawood.degreeExact_of_weaklyConic`: the augmented chain complex of a `2p`-conic family of
faces is exact at the chains on faces with `p` vertices, that is, reduced homology vanishes in
degree `p - 1`.

The proof compares the faces `s` with the sets `t` of vertices `v` for which `insert v s` is a
face, in a double complex.  For fixed `t` the faces `s` form the intersection of the closed stars of
the vertices of `t`.  This intersection is a cone if `t` has one element, and otherwise it is
`(2p - |t|)`-conic, so that induction applies.  The general fact about double complexes is
`TopComb.Heawood.double_complex_fill`.
-/

@[expose] public section

noncomputable section
open Finset Finsupp TopComb.SetChain TopComb.ExteriorRank
open scoped BigOperators Classical

namespace TopComb.Heawood

section Fill

variable {M : Type*} [AddCommGroup M]

/-- Let `V i j` be the terms of a double complex with commuting differentials `dx` and `dy`.
Suppose that `dx` is exact at `V i j` for `p ≤ i` and `i + j = p + q`, and that `dy` is exact at
`V i j` for `p + 1 ≤ i` and `i + j = p + q + 1`.  Then every `z` in `V p q` with `dx z = 0` and
`dy z = 0` is of the form `dx (dy w)` with `w` in `V (p + 1) (q + 1)`. -/
theorem double_complex_fill (V : ℕ → ℕ → AddSubgroup M) (dx dy : M →+ M)
    (dy₂ : ∀ z, dy (dy z) = 0) (comm : ∀ z, dx (dy z) = dy (dx z))
    (dx₂ : ∀ z, dx (dx z) = 0)
    (dx_mem : ∀ i j z, z ∈ V (i + 1) j → dx z ∈ V i j)
    (dy_mem : ∀ i j z, z ∈ V i (j + 1) → dy z ∈ V i j)
    (dy_zero : ∀ i z, z ∈ V i 0 → dy z = 0) (q : ℕ) :
    ∀ p, (∀ i j, i + j = p + q → p ≤ i → ∀ z ∈ V i j, dx z = 0 → ∃ a ∈ V (i + 1) j, dx a = z) →
      (∀ i j, i + j = p + q + 1 → p + 1 ≤ i →
        ∀ z ∈ V i j, dy z = 0 → ∃ a ∈ V i (j + 1), dy a = z) →
      ∀ z ∈ V p q, dx z = 0 → dy z = 0 → ∃ w ∈ V (p + 1) (q + 1), dx (dy w) = z := by
  induction q with
  | zero =>
    intro p hx hy z hz hxz _
    obtain ⟨a, ha, rfl⟩ := hx p 0 rfl le_rfl z hz hxz
    obtain ⟨b, hb, rfl⟩ := hy (p + 1) 0 rfl le_rfl a ha (dy_zero _ _ ha)
    exact ⟨b, hb, rfl⟩
  | succ q ih =>
    intro p hx hy z hz hxz hyz
    obtain ⟨a, ha, rfl⟩ := hx p (q + 1) rfl le_rfl z hz hxz
    obtain ⟨b, hb, hba⟩ := ih (p + 1) (fun i j hij hi => hx i j (by omega) (by omega))
      (fun i j hij hi => hy i j (by omega) (by omega)) (dy a) (dy_mem _ _ _ ha)
      (by rw [comm, hyz]) (dy₂ a)
    have hmem : a - dx b ∈ V (p + 1) (q + 1) := sub_mem ha (dx_mem _ _ _ hb)
    obtain ⟨w, hw, hwa⟩ := hy (p + 1) (q + 1) (by omega) le_rfl _ hmem
      (by rw [map_sub, ← comm, hba, sub_self])
    exact ⟨w, hw, by rw [hwa, map_sub, dx₂, sub_zero]⟩

end Fill

variable {F α : Type*} [Field F] [Fintype α] [LinearOrder α]

/-- Every set `U` of at most `r` vertices has a vertex `a` such that `insert a s` is a face for
every face `s ⊆ U`.  The vertex `a` may belong to `U`. -/
def WeaklyConic (S : Set (Finset α)) (r : ℕ) : Prop :=
  ∀ U : Finset α, U.card ≤ r → ∃ a : α, ∀ s ∈ S, s ⊆ U → insert a s ∈ S

omit [Fintype α] in
theorem _root_.TopComb.ExteriorRank.Conic.weaklyConic {S : Set (Finset α)} {r : ℕ} (h : Conic S r) :
    WeaklyConic S r := fun U hU => (h U hU).imp fun _ ha => ha.2

/-- The augmented chain complex of a cone is exact in every degree. -/
theorem degreeExact_of_cone {S : Set (Finset α)} (v : α) (h : ∀ s ∈ S, insert v s ∈ S) (p : ℕ) :
    DegreeExact (F := F) S p := by
  intro z hz hb
  have hb' : bd F (chainEquiv.symm z) = 0 := by
    apply (chainEquiv (F := F) (α := α)).injective
    exact hb.trans (chainEquiv.map_zero.symm)
  refine ⟨chainEquiv (cone F v (chainEquiv.symm z)), ?_, ?_⟩
  · intro s hs
    rw [chainEquiv_apply] at hs
    obtain ⟨t, ht, hvt, rfl⟩ := exists_of_cone_apply_ne_zero F hs
    rw [chainEquiv_symm_apply] at ht
    obtain ⟨htS, htc⟩ := hz t ht
    exact ⟨h t htS, by rw [Finset.card_insert_of_notMem hvt, htc]⟩
  · change chainEquiv (bd F (chainEquiv.symm (chainEquiv _))) = z
    rw [LinearEquiv.symm_apply_apply, bd_cone_eq, hb', map_zero, sub_zero,
      LinearEquiv.apply_symm_apply]

section Pairs

/-- Chains on the pairs `(s, t)` with `|s| = p` and `|t| = q` that satisfy a relation `R`. -/
def relDegree (F : Type*) [Field F] (R : Finset α → Finset α → Prop) (p q : ℕ) :
    AddSubgroup (PairChains F α) where
  carrier := {z | ∀ s t, z s t ≠ 0 → R s t ∧ s.card = p ∧ t.card = q}
  zero_mem' := by simp
  add_mem' := by
    intro z w hz hw s t hn
    by_cases h : z s t = 0
    · exact hw s t fun h' => hn (by simp [h, h'])
    · exact hz s t h
  neg_mem' := by
    intro z hz s t hn
    exact hz s t fun h => hn (by simp [h])

omit [Fintype α] [LinearOrder α] in
theorem mem_relDegree {R : Finset α → Finset α → Prop} {p q : ℕ} {z : PairChains F α} :
    z ∈ relDegree F R p q ↔ ∀ s t, z s t ≠ 0 → R s t ∧ s.card = p ∧ t.card = q := Iff.rfl

variable {R : Finset α → Finset α → Prop}

theorem horizontal_mem_relDegree (hR : ∀ s t, R s t → ∀ s' ⊆ s, R s' t) (p q : ℕ)
    (z : PairChains F α) (hz : z ∈ relDegree F R (p + 1) q) :
    horizontal z ∈ relDegree F R p q := by
  intro s t hst
  have hz' : chainDegree {s | R s t ∧ t.card = q} (p + 1) (fun s => z s t) := fun s hs =>
    ⟨⟨(hz s t hs).1, (hz s t hs).2.2⟩, (hz s t hs).2.1⟩
  have := functionBd_degree {s | R s t ∧ t.card = q}
    (fun s hs s' hs' => ⟨hR s t hs.1 s' hs', hs.2⟩) p _ hz' s hst
  exact ⟨this.1.1, this.2, this.1.2⟩

theorem vertical_mem_relDegree (hR : ∀ s t, R s t → ∀ t' ⊆ t, R s t') (p q : ℕ)
    (z : PairChains F α) (hz : z ∈ relDegree F R p (q + 1)) :
    vertical z ∈ relDegree F R p q := by
  intro s t hst
  have hz' : chainDegree {t | R s t ∧ s.card = p} (q + 1) (z s) := fun t ht =>
    ⟨⟨(hz s t ht).1, (hz s t ht).2.1⟩, (hz s t ht).2.2⟩
  have := functionBd_degree {t | R s t ∧ s.card = p}
    (fun t ht t' ht' => ⟨hR s t ht.1 t' ht', ht.2⟩) q _ hz' t hst
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem vertical_relDegree_zero (p : ℕ) (z : PairChains F α) (hz : z ∈ relDegree F R p 0) :
    vertical z = 0 := by
  funext s t
  have hz' : chainDegree {t | R s t} 0 (z s) := fun t ht => ⟨(hz s t ht).1, (hz s t ht).2.2⟩
  exact congrFun (functionBd_degree_zero _ _ hz') t

/-- Exactness of the first differential of a double complex of pairs follows from exactness for
every fixed second member. -/
theorem horizontal_exact_rel (p q : ℕ)
    (h : ∀ t : Finset α, t.card = q → DegreeExact (F := F) {s | R s t} p)
    (z : PairChains F α) (hz : z ∈ relDegree F R p q) (hb : horizontal z = 0) :
    ∃ a ∈ relDegree F R (p + 1) q, horizontal a = z := by
  have H (t : Finset α) : ∃ a : Chains F α, (t.card = q → chainDegree {s | R s t} (p + 1) a) ∧
      (t.card ≠ q → a = 0) ∧ functionBd a = fun s => z s t := by
    by_cases ht : t.card = q
    · obtain ⟨a, ha, he⟩ := h t ht (fun s => z s t) (fun s hs => ⟨(hz s t hs).1, (hz s t hs).2.1⟩)
        (funext fun s => congrFun (congrFun hb s) t)
      exact ⟨a, fun _ => ha, fun hn => absurd ht hn, he⟩
    · refine ⟨0, fun h' => absurd h' ht, fun _ => rfl, ?_⟩
      rw [map_zero]
      funext s
      by_contra hn
      exact ht (hz s t (Ne.symm hn)).2.2
  choose a ha ha0 he using H
  refine ⟨fun s t => a t s, fun s t hst => ?_, funext fun s => funext fun t => congrFun (he t) s⟩
  have ht : t.card = q := by
    by_contra hn
    exact hst (congrFun (ha0 t hn) s)
  exact ⟨(ha t ht s hst).1, (ha t ht s hst).2, ht⟩

/-- Exactness of the second differential of a double complex of pairs follows from exactness for
every fixed first member. -/
theorem vertical_exact_rel (p q : ℕ)
    (h : ∀ s : Finset α, s.card = p → DegreeExact (F := F) {t | R s t} q)
    (z : PairChains F α) (hz : z ∈ relDegree F R p q) (hb : vertical z = 0) :
    ∃ a ∈ relDegree F R p (q + 1), vertical a = z := by
  have H (s : Finset α) : ∃ a : Chains F α, (s.card = p → chainDegree {t | R s t} (q + 1) a) ∧
      (s.card ≠ p → a = 0) ∧ functionBd a = z s := by
    by_cases hs : s.card = p
    · obtain ⟨a, ha, he⟩ := h s hs (z s) (fun t ht => ⟨(hz s t ht).1, (hz s t ht).2.2⟩)
        (congrFun hb s)
      exact ⟨a, fun _ => ha, fun hn => absurd hs hn, he⟩
    · refine ⟨0, fun h' => absurd h' hs, fun _ => rfl, ?_⟩
      rw [map_zero]
      funext t
      by_contra hn
      exact hs (hz s t (Ne.symm hn)).2.1
  choose a ha ha0 he using H
  refine ⟨a, fun s t hst => ?_, funext fun s => he s⟩
  have hs : s.card = p := by
    by_contra hn
    exact hst (congrFun (ha0 s hn) t)
  exact ⟨(ha s hs t hst).1, hs, (ha s hs t hst).2⟩

end Pairs

/-- The intersection of the closed stars of the vertices in `t`. -/
def starInter (S : Set (Finset α)) (t : Finset α) : Set (Finset α) :=
  {s | s ∈ S ∧ ∀ v ∈ t, insert v s ∈ S}

omit [Fintype α] in
theorem starInter_down {S : Set (Finset α)} (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (t : Finset α) :
    ∀ s ∈ starInter S t, ∀ s' ⊆ s, s' ∈ starInter S t := fun s hs s' hs' =>
  ⟨hS s hs.1 s' hs', fun v hv => hS _ (hs.2 v hv) _ (Finset.insert_subset_insert v hs')⟩

omit [Fintype α] in
theorem starInter_weaklyConic {S : Set (Finset α)} {r : ℕ} (h : WeaklyConic S r)
    (t : Finset α) {m : ℕ} (hm : m + t.card ≤ r) : WeaklyConic (starInter S t) m := by
  intro U hU
  obtain ⟨a, ha⟩ := h (U ∪ t) ((Finset.card_union_le _ _).trans (by omega))
  refine ⟨a, fun s hs hsU => ⟨ha s hs.1 (hsU.trans Finset.subset_union_left), fun v hv => ?_⟩⟩
  rw [Finset.insert_comm]
  exact ha _ (hs.2 v hv) (Finset.insert_subset (Finset.mem_union_right _ hv)
    (hsU.trans Finset.subset_union_left))

/-- **Homological form of Barmak's theorem on conic complexes.**  If every set of at most `2p`
vertices of a finite simplicial complex is coned by a vertex, then the augmented chain complex over
a field is exact at the chains on faces with `p` vertices. -/
theorem degreeExact_of_weaklyConic (p : ℕ) :
    ∀ (S : Set (Finset α)), (∀ s ∈ S, ∀ t ⊆ s, t ∈ S) → WeaklyConic S (2 * p) →
      DegreeExact (F := F) S p := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  intro S hS hcone z hz hb
  let R : Finset α → Finset α → Prop := fun t s => s ∈ starInter S t
  have hR1 : ∀ t s, R t s → ∀ t' ⊆ t, R t' s := fun t s h t' ht' =>
    ⟨h.1, fun v hv => h.2 v (ht' hv)⟩
  have hR2 : ∀ t s, R t s → ∀ s' ⊆ s, R t s' := fun t s h => starInter_down hS t s h
  let Z : PairChains F α := fun t s => if t = ∅ then z s else 0
  have hZ : Z ∈ relDegree F R 0 p := by
    intro t s hts
    by_cases ht : t = ∅
    · subst ht
      have h := hz s (by simpa [Z] using hts)
      exact ⟨⟨h.1, by simp⟩, rfl, h.2⟩
    · simp [Z, ht] at hts
  have hZx : horizontal Z = 0 := by
    funext t s
    refine congrFun (functionBd_degree_zero Set.univ (fun t => Z t s) fun t ht => ?_) t
    exact ⟨trivial, (hZ t s ht).2.1⟩
  have hZy : vertical Z = 0 := by
    funext t s
    change functionBd (Z t) s = 0
    by_cases ht : t = ∅
    · have : Z t = z := funext fun s => by simp [Z, ht]
      rw [this, hb]; rfl
    · have : Z t = 0 := funext fun s => by simp [Z, ht]
      rw [this, map_zero]; rfl
  -- for a fixed face the sets of cone vertices form a full simplex
  have hx : ∀ i j, i + j = 0 + p → 0 ≤ i → ∀ y ∈ relDegree F R i j, horizontal y = 0 →
      ∃ a ∈ relDegree F R (i + 1) j, horizontal a = y := by
    intro i j hij _ y hy hyx
    refine horizontal_exact_rel i j (fun s hs => ?_) y hy hyx
    by_cases hsS : s ∈ S
    · obtain ⟨a, ha⟩ := hcone s (by omega)
      refine degreeExact_of_cone (S := {t | R t s}) a (fun t ht => ⟨hsS, fun v hv => ?_⟩) i
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact ha s hsS Finset.Subset.rfl
      · exact ht.2 v hv
    · exact degreeExact_of_cone (S := {t | R t s}) (Classical.choice
        (let ⟨a, _⟩ := hcone ∅ (by simp); ⟨a⟩)) (fun t ht => absurd ht.1 hsS) i
  -- for a fixed set of vertices the faces form an intersection of closed stars
  have hy : ∀ i j, i + j = 0 + p + 1 → 0 + 1 ≤ i → ∀ y ∈ relDegree F R i j, vertical y = 0 →
      ∃ a ∈ relDegree F R i (j + 1), vertical a = y := by
    intro i j hij hi y hy hyy
    refine vertical_exact_rel i j (fun t ht => ?_) y hy hyy
    change DegreeExact (starInter S t) j
    rcases Nat.lt_or_ge j p with hj | hj
    · exact ih j hj _ (starInter_down hS t) (starInter_weaklyConic hcone t (by omega))
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (show t.card = 1 by omega)
      refine degreeExact_of_cone (S := starInter S {v}) v (fun s hs => ?_) j
      have hvs : insert v s ∈ S := hs.2 v (Finset.mem_singleton_self v)
      refine ⟨hvs, fun u hu => ?_⟩
      rw [Finset.mem_singleton.1 hu, Finset.insert_idem]
      exact hvs
  obtain ⟨w, hw, hwZ⟩ := double_complex_fill (relDegree F R) horizontal vertical vertical_squared
    horizontal_vertical_commute horizontal_squared (horizontal_mem_relDegree hR1)
    (vertical_mem_relDegree hR2) (vertical_relDegree_zero) p 0 hx hy Z hZ hZx hZy
  -- the filling is the horizontal boundary of `w`, evaluated at the empty set
  have hmem := horizontal_mem_relDegree hR1 _ _ w hw
  refine ⟨horizontal w ∅, fun s hs => ⟨(hmem ∅ s hs).1.1, (hmem ∅ s hs).2.2⟩, ?_⟩
  rw [horizontal_vertical_commute] at hwZ
  have := congrFun hwZ ∅
  exact this.trans (funext fun s => by simp [Z])

/-- The reduced homology with coefficients in a field of a finite complex in which every set of at
most `2n + 2` vertices is coned by a vertex vanishes in degree `n`. -/
theorem subsingleton_redHom_of_weaklyConic {S : Set (Finset α)} (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)
    {n : ℕ} (h : WeaklyConic S (2 * n + 2)) : Subsingleton (RedHom F S n) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨z, rfl⟩ := homClass_surjective n x
  obtain ⟨hz, hb⟩ := mem_cycles.1 z.2
  obtain ⟨a, ha, he⟩ := degreeExact_of_weaklyConic (F := F) (n + 1) S hS h
    (chainEquiv (z : Finset α →₀ F))
    ((chainDegree_iff _ _ _).2 (by rw [LinearEquiv.symm_apply_apply]; exact hz))
    (by unfold functionBd; simp [hb])
  refine homClass_eq_zero_iff.2 ⟨chainEquiv.symm a, (chainDegree_iff _ _ _).1 ha, ?_⟩
  exact (chainEquiv (F := F) (α := α)).injective he

end TopComb.Heawood
