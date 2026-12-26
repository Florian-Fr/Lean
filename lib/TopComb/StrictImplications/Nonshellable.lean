module

public import TopComb.ComplexClasses.FacetCollapses
public import TopComb.ConstructibleComplexes.Pseudomanifolds
public import TopComb.ConstructibleComplexes.Wedges
public import PaperLib.AlgebraicTopology.SimplicialComplex.TriangulatedManifold.CombinatorialBoundary

/-!
# Complexes from which no facet can be removed

A shelling of a complex ends with a facet `s`. If `r` is the set of the vertices `x` of `s` for
which the face `s \ {x}` lies in another facet, then the faces of `s` that contain `r` are the ones
that are attached with `s`. The remaining complex is shellable, so its links are wedges of spheres
of the top dimension. In the link of `s \ r` only the simplex `r` is attached, and the boundary of
`r` was there before; so the reduced Euler characteristic of this link is not zero. This gives a
criterion for complexes that are not shellable.

* `TopComb.StrictImplications.IsConstructible.neg_one_pow_mul_reducedEulerChar_nonneg`: the sign of
  the reduced Euler characteristic of a constructible complex.
* `TopComb.StrictImplications.not_isShellable_of_link`: if for every possible last facet `s` the
  link of `s \ r` has reduced Euler characteristic zero, the complex is not shellable.
* `TopComb.StrictImplications.eulerChar_link_of_mem_boundary`: the link of a boundary face of a
  combinatorial ball has Euler characteristic one.
* `TopComb.StrictImplications.not_isShellable_of_isCombinatorialBall`: a combinatorial ball, not a
  simplex, is not shellable if `s \ r` is empty or a face of the boundary for every facet `s`.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex PaperLib.PreAbstractSimplicialComplex TauCeti

namespace TopComb.StrictImplications

variable {ι : Type*} {K L : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- The reduced Euler characteristic of a constructible complex of dimension `d` is zero or has the
sign `(-1) ^ d`. -/
theorem IsConstructible.neg_one_pow_mul_reducedEulerChar_nonneg (h : IsConstructible K (d + 1)) :
    0 ≤ (-1) ^ d * K.reducedEulerChar := by
  rw [← h.nonempty_homotopyEquiv_sphereBouquet.1]
  exact Int.natCast_nonneg _

variable [DecidableEq ι]

/-- If all faces that contain the face `r` are contained in the face `s`, then the link of `s \ r`
is obtained from its link in the complex without the faces that contain `r` by attaching `r`. -/
theorem eulerChar_link_sdiff (hK : K.faces.Finite) {r s : Finset ι} (hs : s ∈ K) (hrs : r ⊆ s)
    (hr : r.Nonempty) (h : ∀ ρ ∈ K, r ⊆ ρ → ρ ⊆ s) :
    (link K (s \ r)).eulerChar =
      (link (deletion K r) (s \ r)).eulerChar + (-1) ^ (r.card + 1) := by
  have h₁ : (link K (s \ r)).faces.Finite := hK.subset link_le
  have h₂ : (link (deletion K r) (s \ r)).faces.Finite :=
    (hK.subset deletion_le).subset link_le
  have hmem : ∀ {M : PreAbstractSimplicialComplex ι} (hM : M.faces.Finite) (ρ : Finset ι),
      ρ ∈ hM.toFinset ↔ ρ ∈ M := fun hM ρ => hM.mem_toFinset
  have hnot : r ∉ h₂.toFinset := fun hr' => by
    rw [hmem, mem_link_nonempty, mem_deletion] at hr'
    exact hr'.2.2.2 subset_union_left
  have key : h₁.toFinset = insert r h₂.toFinset := by
    ext ρ
    rw [mem_insert, hmem, hmem, mem_link_nonempty, mem_link_nonempty, mem_deletion]
    constructor
    · rintro ⟨hne, hdis, hρ⟩
      by_cases hsub : r ⊆ ρ ∪ s \ r
      · left
        have h₃ : r ⊆ ρ := fun x hx => (mem_union.1 (hsub hx)).resolve_right fun hx' =>
          (mem_sdiff.1 hx').2 hx
        refine Subset.antisymm (fun x hx => ?_) h₃
        by_contra hxr
        exact disjoint_left.1 hdis hx
          (mem_sdiff.2 ⟨h _ hρ hsub (mem_union_left _ hx), hxr⟩)
      · exact .inr ⟨hne, hdis, hρ, hsub⟩
    · rintro (rfl | ⟨hne, hdis, hρ, -⟩)
      · exact ⟨hr, disjoint_sdiff, by rwa [union_sdiff_of_subset hrs]⟩
      · exact ⟨hne, hdis, hρ⟩
  rw [eulerChar_eq_sum_toFinset h₁, eulerChar_eq_sum_toFinset h₂, key, sum_insert hnot, add_comm]

/-- **A criterion for complexes that are not shellable.** Let `K` be a complex that is not a
simplex. Suppose that the link of `s \ r` has reduced Euler characteristic zero whenever `s` is a
face with `d + 1` vertices and `r ⊆ s` is a nonempty set such that every face that contains `r`
is contained in `s`, and that for each `x ∈ r` the set `s \ {x}` is contained in another face with
`d + 1` vertices. Then `K` is not shellable of dimension `d`: there is no last facet. -/
theorem not_isShellable_of_link (hne : ∀ V, K ≠ simplex V)
    (h : ∀ s ∈ K, s.card = d + 1 → ∀ r ⊆ s, r.Nonempty → (∀ ρ ∈ K, r ⊆ ρ → ρ ⊆ s) →
      (∀ x ∈ r, ∃ t ∈ K, t.card = d + 1 ∧ t ≠ s ∧ s.erase x ⊆ t) →
      (link K (s \ r)).reducedEulerChar = 0) : ¬ K.IsShellable d := by
  intro hK
  have hbot : K ≠ ⊥ := simplex_empty (ι := ι) ▸ hne ∅
  obtain ⟨V, hV, hred⟩ := ComplexClasses.isShellable_iff_reflTransGen.1 ⟨hK, hbot⟩
  obtain hKV | ⟨L, ⟨k, -, hKL⟩, hred⟩ := hred.cases_head
  · exact hne V hKV
  obtain ⟨hL, hLbot⟩ := ComplexClasses.isShellable_iff_reflTransGen.2 ⟨V, hV, hred⟩
  obtain ⟨r, hr, s, hs, hrk, hsd, hrs, hall, rfl⟩ := hKL.exists_eq_deletion
  have hrne : r.Nonempty := card_pos.1 (by omega)
  have hsmall : ∀ x ∈ r, ¬ r ⊆ s.erase x := fun x hx hsub => notMem_erase x s (hsub hx)
  have hχ := h s hs hsd r hrs hrne hall fun x hx => by
    obtain ⟨t, ht, hsub⟩ : ∃ t ∈ deletion K r, s.erase x ⊆ t := by
      rcases (s.erase x).eq_empty_or_nonempty with he | he
      · obtain ⟨t, ht⟩ := exists_mem_of_ne_bot hLbot
        exact ⟨t, ht, he ▸ empty_subset _⟩
      · exact ⟨_, mem_deletion.2 ⟨(K.isRelLowerSet_faces hs).2 (erase_subset _ _) he,
          hsmall x hx⟩, Subset.rfl⟩
    obtain ⟨u, hu, htu, hud⟩ := hL.isPure.exists_coface ht
    obtain ⟨hu, hru⟩ := mem_deletion.1 hu
    exact ⟨u, hu, hud, fun e => hru (e ▸ hrs), hsub.trans htu⟩
  have hc : IsConstructible (deletion K r) (d + 1) := IsShellable.isConstructible hL hLbot
  have hT : s \ r ∈ augFaces (deletion K r) := by
    rcases (s \ r).eq_empty_or_nonempty with he | he
    · exact .inl he
    · refine .inr (mem_deletion.2 ⟨(K.isRelLowerSet_faces hs).2 sdiff_subset he, fun hsub => ?_⟩)
      obtain ⟨x, hx⟩ := hrne
      exact (mem_sdiff.1 (hsub hx)).2 hx
  have hc' := hc.link hT
  rw [show d + 1 - (s \ r).card = k + 1 by
    have := card_sdiff_add_card_eq_card hrs
    omega] at hc'
  have hsign := IsConstructible.neg_one_pow_mul_reducedEulerChar_nonneg hc'
  rw [reducedEulerChar_def, eulerChar_link_sdiff hK.finite_faces hs hrs hrne hall, hrk] at hχ
  rw [reducedEulerChar_def, show (link (deletion K r) (s \ r)).eulerChar - 1 =
    -(-1) ^ (k + 1 + 1) by linarith, pow_succ, pow_succ] at hsign
  have : ((-1 : ℤ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  linarith

/-- In a combinatorial ball, the link of a boundary face has Euler characteristic one: it is a
ball. -/
theorem eulerChar_link_of_mem_boundary (hK : IsCombinatorialBall K d) {τ : Finset ι}
    (hτ : τ ∈ K.pseudomanifoldBoundary d) (hc : τ.card < d) : (link K τ).eulerChar = 1 := by
  obtain ⟨hne, ρ, hρ, hτρ⟩ := mem_pseudomanifoldBoundary_iff.1 hτ
  obtain ⟨hρK, hρd⟩ := isRidge_iff.1 (isBoundaryRidge_iff.1 hρ).1
  have hτK : τ ∈ K := (K.isRelLowerSet_faces hρK).2 hτρ hne
  rcases IsCombinatorialBall.link_isCombinatorialSphere_or_isCombinatorialBall
      hK hτK hc.le with h | h
  · have hbd := (isClosedWeakPseudomanifold_iff.1 h.isClosedWeakPseudomanifold).2
    rw [← link_pseudomanifoldBoundary_eq K hc] at hbd
    have hmem : ρ \ τ ∈ link (K.pseudomanifoldBoundary d) τ := by
      refine mem_link_nonempty.2 ⟨card_pos.1 ?_, sdiff_disjoint, ?_⟩
      · have := card_sdiff_add_card_eq_card hτρ
        omega
      · rw [sdiff_union_of_subset hτρ]
        exact mem_pseudomanifoldBoundary_iff.2 ⟨hne.mono hτρ, ρ, hρ, Subset.rfl⟩
    rw [hbd] at hmem
    exact hmem.elim
  · exact IsCombinatorialBall.eulerChar_eq_one h

/-- **Balls from which no facet can be removed are not shellable.** Let `K` be a combinatorial ball
of dimension `d` that is not a simplex. For a facet `s` let `r` be the set of the vertices `x` of
`s` such that `s \ {x}` is contained in another facet. If for each `s` with `r ≠ ∅` the complement
`s \ r` is empty or a face of the boundary with less than `d` vertices, then `K` is not shellable. -/
theorem not_isShellable_of_isCombinatorialBall (hK : IsCombinatorialBall K d)
    (hne : ∀ V, K ≠ simplex V)
    (h : ∀ s ∈ K, s.card = d + 1 → ∀ r ⊆ s, r.Nonempty →
      (∀ x ∈ r, ∃ t ∈ K, t.card = d + 1 ∧ t ≠ s ∧ s.erase x ⊆ t) →
      (∀ x ∈ s, x ∉ r → ∀ t ∈ K, t.card = d + 1 → s.erase x ⊆ t → t = s) →
      s \ r = ∅ ∨ (s \ r ∈ K.pseudomanifoldBoundary d ∧ (s \ r).card < d)) :
    ¬ K.IsShellable d := by
  refine not_isShellable_of_link hne fun s hs hsd r hrs hr hall hx => ?_
  rw [reducedEulerChar_def, sub_eq_zero]
  rcases h s hs hsd r hrs hr hx fun x hxs hxr t ht htd hsub =>
    eq_of_subset_of_card_le (hall t ht ((subset_erase.2 ⟨hrs, hxr⟩).trans hsub))
      (by rw [hsd, htd]) with he | ⟨hτ, hc⟩
  · rw [he, link_empty]
    exact IsCombinatorialBall.eulerChar_eq_one hK
  · exact eulerChar_link_of_mem_boundary hK hτ hc

end TopComb.StrictImplications
