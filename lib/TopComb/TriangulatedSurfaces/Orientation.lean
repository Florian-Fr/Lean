module

public import TopComb.TriangulatedSurfaces.Basic
public import TopComb.Rigidity.Pseudomanifold
public import TopComb.CohenMacaulay.Homology
public import TopComb.Simplicial.OrientedChains

/-!
# Orientations of triangulated surfaces

An orientation of the triangles of a complex is a choice of one of the two cyclic orders of the
vertices of each triangle. It is coherent if any two triangles with a common edge induce opposite
directions on this edge.

* `TopComb.TriangulatedSurfaces.IsCoherentOrientation`, `TopComb.TriangulatedSurfaces.IsOrientable`:
  coherent orientations.
* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.isOrientable_iff_exists_cycle`: a connected
  triangulated closed surface is orientable if and only if there is a cycle `z ≠ 0` of degree two
  with integer coefficients.
* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.isOrientable_iff_nontrivial_redHom`: **a
  connected triangulated closed surface `K` is orientable if and only if `H₂(K; ℤ) ≠ 0`.**

## References

* J. R. Munkres, *Elements of Algebraic Topology*, Addison–Wesley, 1984.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.Pseudomanifold TopComb.SetChain Finset

namespace TopComb.TriangulatedSurfaces

variable {ι : Type*}

section Definition

variable [DecidableEq ι]

/-- A coherent orientation of the triangles of `K`: `o a b c` says that the triangle with the
vertices `a`, `b`, `c` carries the cyclic order `a, b, c`. Exactly one of the two cyclic orders of
each triangle is chosen, and two different triangles `a, b, c` and `a, b, d` induce opposite
directions on their common edge. -/
def IsCoherentOrientation (K : PreAbstractSimplicialComplex ι) (o : ι → ι → ι → Prop) : Prop :=
  ∀ a b c, ({a, b, c} : Finset ι) ∈ K → a ≠ b → b ≠ c → a ≠ c →
    (o a b c ↔ o b c a) ∧ (o a b c ↔ ¬ o b a c) ∧
      ∀ d, ({a, b, d} : Finset ι) ∈ K → d ≠ a → d ≠ b → d ≠ c → (o a b c ↔ ¬ o a b d)

/-- A complex is orientable if its triangles have a coherent orientation. -/
def IsOrientable (K : PreAbstractSimplicialComplex ι) : Prop :=
  ∃ o, IsCoherentOrientation K o

end Definition

variable [LinearOrder ι] {K : PreAbstractSimplicialComplex ι}

/-! ### Signs -/

/-- The sign of the ordered triangle `[a, b, c]` with respect to the order of the vertices. -/
noncomputable def triangleSign (a b c : ι) : ℤ := oriented ℤ [a, b, c] {a, b, c}

theorem triangleSign_swap (a b c : ι) : triangleSign b a c = -triangleSign a b c := by
  have h := oriented_swap ℤ [] a b [c]
  rw [List.nil_append, List.nil_append] at h
  rw [triangleSign, triangleSign, h, Finsupp.neg_apply, neg_neg, Finset.insert_comm]

theorem triangleSign_rotate (a b c : ι) : triangleSign b c a = triangleSign a b c := by
  have h1 := oriented_swap ℤ [b] a c []
  simp only [List.cons_append, List.nil_append] at h1
  have h2 := oriented_swap ℤ [] a b [c]
  rw [List.nil_append, List.nil_append] at h2
  have h3 : oriented ℤ [b, c, a] = oriented ℤ [a, b, c] := by rw [h2, h1, neg_neg]
  have h4 : ({b, c, a} : Finset ι) = {a, b, c} := by
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  rw [triangleSign, triangleSign, h3, h4]

theorem triangleSign_eq_or {a b c : ι} (h1 : a ≠ b) (h2 : b ≠ c) (h3 : a ≠ c) :
    triangleSign a b c = 1 ∨ triangleSign a b c = -1 := by
  have := oriented_apply_toFinset_eq_or (R := ℤ) (l := [a, b, c]) (by simp [h1, h2, h3])
  simpa [triangleSign] using this

/-- The coefficient of an edge in the boundary of a triangle. -/
theorem bd_single_triangle_apply {a b c : ι} (h1 : a ≠ b) (h2 : b ≠ c) (h3 : a ≠ c) :
    bd ℤ (Finsupp.single {a, b, c} 1) {a, b} =
      triangleSign a b c * oriented ℤ [a, b] {a, b} := by
  have h4 : oriented ℤ [a, b, c] = triangleSign a b c • Finsupp.single {a, b, c} 1 := by
    have := oriented_eq_smul ℤ [a, b, c]
    simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, triangleSign] using this
  have h5 : triangleSign a b c * triangleSign a b c = 1 := by
    rcases triangleSign_eq_or h1 h2 h3 with h | h <;> rw [h] <;> norm_num
  have h6 : Finsupp.single ({a, b, c} : Finset ι) (1 : ℤ) =
      triangleSign a b c • oriented ℤ [a, b, c] := by
    rw [h4, smul_smul, h5, one_smul]
  have h7 : bd ℤ (oriented ℤ [a, b, c]) {a, b} = oriented ℤ [a, b] {a, b} := by
    rw [bd_oriented ℤ (by simp [h1, h2, h3])]
    have e1 : oriented ℤ [b, c] {a, b} = 0 := oriented_apply_of_ne ℤ fun h => by
      have : a ∈ [b, c].toFinset := h ▸ by simp
      simp [h1, h3] at this
    have e2 : oriented ℤ [a, c] {a, b} = 0 := oriented_apply_of_ne ℤ fun h => by
      have : b ∈ [a, c].toFinset := h ▸ by simp
      simp [h1.symm, h2] at this
    simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
      List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.zero_apply, e1, e2]
    norm_num
  rw [h6, map_smul, Finsupp.smul_apply, h7, smul_eq_mul]

theorem bd_single_apply_of_not_subset {σ ρ : Finset ι} (h : ¬ ρ ⊆ σ) :
    bd ℤ (Finsupp.single σ 1) ρ = 0 := by
  rw [bd_single_one, bdFace, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
  rintro rfl
  exact h (Finset.erase_subset _ _)

/-! ### Triangles at an edge -/

theorem exists_eq_insert_of_card {a b : ι} {σ : Finset ι} (hab : a ≠ b) (h : {a, b} ⊆ σ)
    (hσ : σ.card = 3) : ∃ c, σ = {a, b, c} ∧ b ≠ c ∧ a ≠ c := by
  have h1 : (σ \ {a, b}).card = 1 := by
    rw [Finset.card_sdiff_of_subset h, hσ, Finset.card_pair hab]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h1
  have h2 : c ∈ σ \ {a, b} := hc ▸ Finset.mem_singleton_self c
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at h2
  refine ⟨c, ?_, fun h => h2.2.2 h.symm, fun h => h2.2.1 h.symm⟩
  rw [← Finset.union_sdiff_of_subset h, hc]
  ext x
  simp

namespace IsTriangulatedSurface

variable (h : IsTriangulatedSurface K)

include h

/-- The triangles at an edge. -/
theorem exists_triangles {a b : ι} (hab : a ≠ b) (hK : ({a, b} : Finset ι) ∈ K) :
    ∃ c d, b ≠ c ∧ a ≠ c ∧ b ≠ d ∧ a ≠ d ∧ d ≠ c ∧
      K.incidentFacets 2 {a, b} = {{a, b, c}, {a, b, d}} := by
  obtain ⟨σ, τ, hne, he⟩ := Set.ncard_eq_two.1
    (h.ncard_incidentFacets hK (Finset.card_pair hab))
  have h1 : σ ∈ K.incidentFacets 2 {a, b} := he ▸ by simp
  have h2 : τ ∈ K.incidentFacets 2 {a, b} := he ▸ by simp
  obtain ⟨c, rfl, h3, h4⟩ := exists_eq_insert_of_card hab (mem_incidentFacets_iff.1 h1).2.1
    (mem_incidentFacets_iff.1 h1).2.2
  obtain ⟨d, rfl, h5, h6⟩ := exists_eq_insert_of_card hab (mem_incidentFacets_iff.1 h2).2.1
    (mem_incidentFacets_iff.1 h2).2.2
  exact ⟨c, d, h3, h4, h5, h6, fun h => hne (by rw [h]), he⟩

/-- The coefficient of an edge in the boundary of a chain of triangles. -/
theorem bd_apply {z : Finset ι →₀ ℤ} (hz : supp ℤ (augFaces K) 3 z) {a b c d : ι} (hab : a ≠ b)
    (hbc : b ≠ c) (hac : a ≠ c) (hbd : b ≠ d) (had : a ≠ d) (hdc : d ≠ c)
    (hc : ({a, b, c} : Finset ι) ∈ K) (hd : ({a, b, d} : Finset ι) ∈ K) :
    bd ℤ z {a, b} = (z {a, b, c} * triangleSign a b c + z {a, b, d} * triangleSign a b d) *
      oriented ℤ [a, b] {a, b} := by
  have hcard : ∀ {x : ι}, b ≠ x → a ≠ x → ({a, b, x} : Finset ι).card = 3 := fun h1 h2 =>
    Finset.card_eq_three.2 ⟨_, _, _, hab, h2, h1, rfl⟩
  have hsub : ∀ x : ι, ({a, b} : Finset ι) ⊆ {a, b, x} := fun x y hy => by
    simp only [mem_insert, mem_singleton] at hy ⊢
    tauto
  have hne : ({a, b, c} : Finset ι) ≠ {a, b, d} := fun h' => by
    have : d ∈ ({a, b, c} : Finset ι) := h' ▸ by simp
    simp [had.symm, hbd.symm, hdc] at this
  have hinc : K.incidentFacets 2 {a, b} = {{a, b, c}, {a, b, d}} := by
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ ?_).symm
    · rintro _ (rfl | rfl)
      · exact mem_incidentFacets_iff.2 ⟨hc, hsub c, hcard hbc hac⟩
      · exact mem_incidentFacets_iff.2 ⟨hd, hsub d, hcard hbd had⟩
    · rw [h.ncard_incidentFacets ((K.isRelLowerSet_faces hc).2 (hsub c) ⟨a, by simp⟩)
        (Finset.card_pair hab), Set.ncard_pair hne]
    · exact h.finite.subset fun σ hσ => (mem_incidentFacets_iff.1 hσ).1
  have h1 : bd ℤ z = ∑ σ ∈ z.support ∪ {{a, b, c}, {a, b, d}},
      z σ • bd ℤ (Finsupp.single σ 1) := by
    conv_lhs => rw [← Finsupp.sum_single z]
    rw [Finsupp.sum_of_support_subset z Finset.subset_union_left _ (by simp), map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h1, Finsupp.finsetSum_apply, ← Finset.sum_subset
    (Finset.subset_union_right (s₁ := z.support)), Finset.sum_pair hne]
  · rw [Finsupp.smul_apply, Finsupp.smul_apply, bd_single_triangle_apply hab hbc hac,
      bd_single_triangle_apply hab hbd had, smul_eq_mul, smul_eq_mul]
    ring
  · intro σ _ hσ
    rw [Finsupp.smul_apply, smul_eq_mul]
    by_cases h2 : ({a, b} : Finset ι) ⊆ σ
    · rw [mul_eq_zero]
      left
      by_contra h3
      obtain ⟨h4, h5⟩ := (supp_iff ℤ).1 hz σ h3
      have h6 : σ ∈ K.incidentFacets 2 {a, b} :=
        mem_incidentFacets_iff.2 ⟨h4.resolve_left (by rintro rfl; simp at h5), h2, h5⟩
      rw [hinc] at h6
      exact hσ (by simpa using h6)
    · rw [bd_single_apply_of_not_subset h2, mul_zero]

/-- The coefficients of a cycle of degree two are all zero, or none of them is zero. -/
theorem ne_zero_of_cycle (hc : IsConnectedComplex K) {z : Finset ι →₀ ℤ}
    (hz : z ∈ cycles ℤ (augFaces K) 2) (h0 : z ≠ 0) {σ : Finset ι} (hσ : σ ∈ K)
    (hcard : σ.card = 3) : z σ ≠ 0 := by
  obtain ⟨τ, hτ⟩ := Finsupp.ne_iff.1 h0
  obtain ⟨h1, h2⟩ := (supp_iff ℤ).1 hz.1 τ hτ
  have h3 : τ ∈ K := h1.resolve_left (by rintro rfl; simp at h2)
  have h4 := Rigidity.isPseudomanifold_of_isNormalPseudomanifold
    (isTriangulatedSurface_and_isConnectedComplex_iff.1 ⟨h, hc⟩).2
  have h5 := (isPseudomanifold_iff.1 h4).2 ⟨τ, h3, h2⟩ ⟨σ, hσ, hcard⟩
  suffices ∀ ρ : {σ : Finset ι // σ ∈ K ∧ σ.card = 2 + 1},
      Relation.ReflTransGen (fun τ₁ τ₂ ↦ RidgeAdjacent 2 τ₁.1 τ₂.1) ⟨τ, h3, h2⟩ ρ → z ρ.1 ≠ 0 from
    this _ h5
  intro ρ hρ
  induction hρ with
  | refl => exact hτ
  | @tail α β _ hαβ ih =>
    obtain ⟨hne, hn⟩ := (ridgeAdjacent_def _ _ _).1 hαβ
    rw [← Finset.coe_inter, Set.ncard_coe_finset, Finset.card_eq_two] at hn
    obtain ⟨a, b, hab, he⟩ := hn
    obtain ⟨c, hc', hbc, hac⟩ := exists_eq_insert_of_card hab
      (he ▸ Finset.inter_subset_left) α.2.2
    obtain ⟨d, hd', hbd, had⟩ := exists_eq_insert_of_card hab
      (he ▸ Finset.inter_subset_right) β.2.2
    have hdc : d ≠ c := by
      rintro rfl
      exact hne (hc'.trans hd'.symm)
    have h6 := h.bd_apply hz.1 hab hbc hac hbd had hdc (hc' ▸ α.2.1) (hd' ▸ β.2.1)
    rw [show bd ℤ z = 0 from hz.2, Finsupp.zero_apply] at h6
    rw [hd']
    intro h7
    rw [h7, zero_mul, add_zero, ← hc'] at h6
    have h8 : oriented ℤ [a, b] {a, b} ≠ 0 := by
      rcases oriented_apply_toFinset_eq_or (R := ℤ) (l := [a, b]) (by simp [hab]) with h9 | h9 <;>
        simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] at h9 <;> rw [h9] <;>
        norm_num
    have h10 : triangleSign a b c ≠ 0 := by
      rcases triangleSign_eq_or hab hbc hac with h9 | h9 <;> rw [h9] <;> norm_num
    exact mul_ne_zero (mul_ne_zero ih h10) h8 h6.symm

omit h in
/-- A property of ordered triangles that does not change under permutations depends on the set of
vertices only. -/
theorem of_eq_of_perm {P : ι → ι → ι → Prop} {a b c a' b' c' : ι}
    (hr : ∀ x y z, ({x, y, z} : Finset ι) = {a, b, c} → x ≠ y → y ≠ z → x ≠ z →
      P x y z → P y z x)
    (hs : ∀ x y z, ({x, y, z} : Finset ι) = {a, b, c} → x ≠ y → y ≠ z → x ≠ z →
      P x y z → P y x z)
    (h1 : a' ≠ b') (h2 : b' ≠ c') (h3 : a' ≠ c')
    (he : ({a', b', c'} : Finset ι) = {a, b, c}) (h : P a' b' c') : P a b c := by
  have ha : a ∈ ({a', b', c'} : Finset ι) := he ▸ by simp
  have hb : b ∈ ({a', b', c'} : Finset ι) := he ▸ by simp
  have hc : c ∈ ({a', b', c'} : Finset ι) := he ▸ by simp
  have hcard : ({a, b, c} : Finset ι).card = 3 :=
    he ▸ Finset.card_eq_three.2 ⟨_, _, _, h1, h3, h2, rfl⟩
  have h4 : a ≠ b := by
    rintro rfl
    rw [Finset.insert_eq_of_mem (by simp)] at hcard
    have := Finset.card_le_two (a := a) (b := c)
    omega
  have h5 : b ≠ c := by
    rintro rfl
    rw [Finset.pair_eq_singleton] at hcard
    have := Finset.card_le_two (a := a) (b := b)
    omega
  have h6 : a ≠ c := by
    rintro rfl
    rw [Finset.insert_comm, Finset.pair_eq_singleton] at hcard
    have := Finset.card_le_two (a := b) (b := a)
    omega
  have hr1 := hr _ _ _ he h1 h2 h3 h
  have he1 : ({b', c', a'} : Finset ι) = {a, b, c} := by
    rw [← he]; ext x; simp only [mem_insert, mem_singleton]; tauto
  have hr2 := hr _ _ _ he1 h2 h3.symm h1.symm hr1
  have he2 : ({c', a', b'} : Finset ι) = {a, b, c} := by
    rw [← he]; ext x; simp only [mem_insert, mem_singleton]; tauto
  have hs0 := hs _ _ _ he h1 h2 h3 h
  have hs1 := hs _ _ _ he1 h2 h3.symm h1.symm hr1
  have hs2 := hs _ _ _ he2 h3.symm h1 h2.symm hr2
  simp only [mem_insert, mem_singleton] at ha hb hc
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first
    | exact absurd rfl h4
    | rcases hc with rfl | rfl | rfl <;> first
      | exact absurd rfl h5
      | exact absurd rfl h6
      | assumption

/-- A cycle `z ≠ 0` of degree two gives a coherent orientation. -/
theorem isOrientable_of_cycle (hc : IsConnectedComplex K) {z : Finset ι →₀ ℤ}
    (hz : z ∈ cycles ℤ (augFaces K) 2) (h0 : z ≠ 0) : IsOrientable K := by
  refine ⟨fun a b c => 0 < z {a, b, c} * triangleSign a b c, fun a b c hK hab hbc hac => ?_⟩
  have h1 : z {a, b, c} * triangleSign a b c ≠ 0 := by
    refine mul_ne_zero (h.ne_zero_of_cycle hc hz h0 hK
      (Finset.card_eq_three.2 ⟨_, _, _, hab, hac, hbc, rfl⟩)) ?_
    rcases triangleSign_eq_or hab hbc hac with h9 | h9 <;> rw [h9] <;> norm_num
  refine ⟨?_, ?_, fun d hd hda hdb hdc => ?_⟩
  · have h4 : ({b, c, a} : Finset ι) = {a, b, c} := by
      ext x
      simp only [mem_insert, mem_singleton]
      tauto
    beta_reduce
    rw [triangleSign_rotate a b c, h4]
  · beta_reduce
    rw [triangleSign_swap a b c, Finset.insert_comm b a, mul_neg]
    omega
  · have h2 := h.bd_apply hz.1 hab hbc hac hdb.symm hda.symm hdc hK hd
    rw [show bd ℤ z = 0 from hz.2, Finsupp.zero_apply] at h2
    have h8 : oriented ℤ [a, b] {a, b} ≠ 0 := by
      rcases oriented_apply_toFinset_eq_or (R := ℤ) (l := [a, b]) (by simp [hab]) with h9 | h9 <;>
        simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] at h9 <;> rw [h9] <;>
        norm_num
    have h3 := (mul_eq_zero.1 h2.symm).resolve_right h8
    grind

omit h in
/-- An alternating function on the ordered triangles comes from a chain. -/
theorem exists_coefficient {o : ι → ι → ι → Prop} (ho : IsCoherentOrientation K o)
    (hfin : K.faces.Finite) : ∃ z : Finset ι →₀ ℤ, supp ℤ (augFaces K) 3 z ∧
      ∀ a b c, ({a, b, c} : Finset ι) ∈ K → a ≠ b → b ≠ c → a ≠ c →
        (o a b c → z {a, b, c} * triangleSign a b c = 1) ∧
          (¬ o a b c → z {a, b, c} * triangleSign a b c = -1) := by
  classical
  let p : Finset ι → Prop := fun σ => ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ σ = {a, b, c} ∧
    o a b c ∧ triangleSign a b c = 1
  have hfin' : {σ | σ ∈ K ∧ σ.card = 3}.Finite := hfin.subset fun σ hσ => hσ.1
  let z : Finset ι →₀ ℤ := Finsupp.onFinset hfin'.toFinset
    (fun σ => if σ ∈ K ∧ σ.card = 3 then (if p σ then 1 else -1) else 0) (by
      intro σ hσ
      rw [Set.Finite.mem_toFinset]
      by_contra h1
      exact hσ (ite_eq_right h1))
  refine ⟨z, (supp_iff ℤ).2 fun σ hσ => ?_, fun a b c hK hab hbc hac => ?_⟩
  · by_contra h1
    refine hσ (ite_eq_right fun h2 => h1 ⟨.inr h2.1, h2.2⟩)
  have hz : z {a, b, c} = if p {a, b, c} then 1 else -1 :=
    ite_eq_left ⟨hK, Finset.card_eq_three.2 ⟨_, _, _, hab, hac, hbc, rfl⟩⟩
  have hp : p {a, b, c} ↔ (o a b c ↔ triangleSign a b c = 1) := by
    constructor
    · rintro ⟨a', b', c', h1, h2, h3, he, h4, h5⟩
      refine of_eq_of_perm (P := fun a b c => (o a b c ↔ triangleSign a b c = 1)) ?_ ?_ h1 h2 h3
        he.symm (iff_of_true h4 h5)
      · intro x y w hxyw hxy hyw hxw hP
        rw [triangleSign_rotate, ← (ho x y w (hxyw ▸ hK) hxy hyw hxw).1, hP]
      · intro x y w hxyw hxy hyw hxw hP
        have h6 := (ho x y w (hxyw ▸ hK) hxy hyw hxw).2.1
        rw [triangleSign_swap]
        rcases triangleSign_eq_or hxy hyw hxw with h7 | h7 <;> rw [h7] at hP ⊢ <;>
          norm_num at hP ⊢ <;> tauto
    · intro h1
      rcases triangleSign_eq_or hab hbc hac with h2 | h2
      · exact ⟨a, b, c, hab, hbc, hac, rfl, h1.2 h2, h2⟩
      · refine ⟨b, a, c, hab.symm, hac, hbc, Finset.insert_comm _ _ _, ?_, ?_⟩
        · by_contra h3
          have := h1.1 ((ho a b c hK hab hbc hac).2.1.2 h3)
          rw [h2] at this
          norm_num at this
        · rw [triangleSign_swap, h2, neg_neg]
  rw [hz]
  rcases triangleSign_eq_or hab hbc hac with h2 | h2
  · rw [h2] at hp ⊢
    constructor <;> intro h3
    · rw [ite_eq_left (hp.2 (iff_of_true h3 rfl))]; rfl
    · rw [ite_eq_right fun h4 => h3 ((hp.1 h4).2 rfl)]; rfl
  · rw [h2] at hp ⊢
    constructor <;> intro h3
    · rw [ite_eq_right fun h4 => absurd ((hp.1 h4).1 h3) (by norm_num)]; rfl
    · rw [ite_eq_left (hp.2 (iff_of_false h3 (by norm_num)))]; rfl

/-- **Orientations and cycles.** A connected triangulated closed surface is orientable if and only
if there is a cycle `z ≠ 0` of degree two with integer coefficients. -/
theorem isOrientable_iff_exists_cycle (hc : IsConnectedComplex K) :
    IsOrientable K ↔ ∃ z ∈ cycles ℤ (augFaces K) 2, z ≠ 0 := by
  refine ⟨fun ⟨o, ho⟩ => ?_, fun ⟨z, hz, h0⟩ => h.isOrientable_of_cycle hc hz h0⟩
  obtain ⟨z, hz, hoz⟩ := exists_coefficient ho h.finite
  refine ⟨z, ⟨hz, ?_⟩, ?_⟩
  · change bd ℤ z = 0
    by_contra h1
    obtain ⟨ρ, hρ⟩ := Finsupp.ne_iff.1 h1
    obtain ⟨h2, h3⟩ := (supp_iff ℤ).1 (supp_bd ℤ augFaces_down (n := 2) hz) ρ hρ
    have h4 : ρ ∈ K := h2.resolve_left (by rintro rfl; simp at h3)
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h3
    obtain ⟨c, d, hbc, hac, hbd, had, hdc, he⟩ := h.exists_triangles hab h4
    have h5 : ({a, b, c} : Finset ι) ∈ K.incidentFacets 2 {a, b} := he ▸ by simp
    have h6 : ({a, b, d} : Finset ι) ∈ K.incidentFacets 2 {a, b} := he ▸ by simp
    replace h5 := (mem_incidentFacets_iff.1 h5).1
    replace h6 := (mem_incidentFacets_iff.1 h6).1
    refine hρ ?_
    rw [h.bd_apply hz hab hbc hac hbd had hdc h5 h6]
    have h7 := (ho a b c h5 hab hbc hac).2.2 d h6 had.symm hbd.symm hdc
    by_cases h8 : o a b c
    · rw [(hoz a b c h5 hab hbc hac).1 h8, (hoz a b d h6 hab hbd had).2 (h7.1 h8)]
      simp
    · rw [(hoz a b c h5 hab hbc hac).2 h8,
        (hoz a b d h6 hab hbd had).1 (not_not.1 fun h9 => h8 (h7.2 h9))]
      simp
  · obtain ⟨x, hx⟩ := hc.1
    obtain ⟨σ, hσ, -, hcard⟩ := isPure_iff.1 h.isPure _ hx
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hcard
    rintro rfl
    have h1 := hoz a b c hσ hab hbc hac
    by_cases h2 : o a b c
    · simpa using h1.1 h2
    · simpa using h1.2 h2

/-- **A connected triangulated closed surface is orientable if and only if its homology of degree
two with integer coefficients is not zero.** -/
theorem isOrientable_iff_nontrivial_redHom (hc : IsConnectedComplex K) :
    IsOrientable K ↔ Nontrivial (RedHom ℤ (augFaces K) 2) := by
  rw [h.isOrientable_iff_exists_cycle hc]
  have h1 : ∀ z : cycles ℤ (augFaces K) 2, homClass ℤ (augFaces K) 2 z = 0 ↔ z = 0 := by
    intro z
    rw [homClass_eq_zero_iff]
    refine ⟨fun ⟨c, hc', he⟩ => Subtype.ext ?_, fun h2 => h2 ▸ Submodule.zero_mem _⟩
    have h2 : c = 0 := by
      by_contra h2
      obtain ⟨σ, hσ⟩ := Finsupp.ne_iff.1 h2
      obtain ⟨h3, h4⟩ := (supp_iff ℤ).1 hc' σ hσ
      have := h.card_le (h3.resolve_left (by rintro rfl; simp at h4))
      omega
    rw [← he, h2, map_zero]
    rfl
  constructor
  · rintro ⟨z, hz, h0⟩
    exact ⟨homClass ℤ (augFaces K) 2 ⟨z, hz⟩, 0, fun h2 =>
      h0 (congrArg Subtype.val ((h1 _).1 h2))⟩
  · intro h2
    obtain ⟨x, hx⟩ := exists_ne (0 : RedHom ℤ (augFaces K) 2)
    obtain ⟨z, rfl⟩ := homClass_surjective (R := ℤ) (S := augFaces K) 2 x
    exact ⟨z.1, z.2, fun h3 => hx ((h1 z).2 (Subtype.ext h3))⟩

end IsTriangulatedSurface

end TopComb.TriangulatedSurfaces
