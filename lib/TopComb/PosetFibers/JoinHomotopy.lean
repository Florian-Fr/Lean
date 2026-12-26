module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
public import TopComb.PosetFibers.Attach

/-!
# Null-homotopic inclusions and joins

If the inclusion of a finite simplicial complex `M` into `N` is null-homotopic, so is the inclusion
of the join `M * T` into `N * T`. The result is stated for subcomplexes of a simplex, in the form
that applies to order complexes: the vertices are divided into a set `A` and its complement, the
part of a face of `P` in `A` is a face of `M`, and it may be replaced by any face of `N` with a
result in `Q`.

* `TopComb.homotopic_const_of_join`: the inclusion of `P` into `Q` is null-homotopic.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  TauCeti.AbstractSimplicialComplex TopComb.Nerve
open scoped ContinuousMap

universe u

namespace TopComb

namespace Nerve

variable {ι : Type*} [Fintype ι]

/-- The point of a polyhedron with given barycentric coordinates. -/
def polyMk {Q : PreAbstractSimplicialComplex ι} (z : ι → ℝ) (h₀ : ∀ i, 0 ≤ z i)
    (h₁ : ∑ i, z i = 1) (hQ : (Finsupp.equivFunOnFinite.symm z).support ∈ Q) : Poly Q :=
  ⟨⟨Finsupp.equivFunOnFinite.symm z, by
    refine (TauCeti.mem_standardGeometricComplex_space_iff
      (K := (⊤ : AbstractSimplicialComplex ι))).2
      ⟨h₀, ?_, (Q.isRelLowerSet_faces hQ).1⟩
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl]⟩, hQ⟩

theorem polyMk_apply {Q : PreAbstractSimplicialComplex ι} {z : ι → ℝ} {h₀ : ∀ i, 0 ≤ z i}
    {h₁ : ∑ i, z i = 1} {hQ : (Finsupp.equivFunOnFinite.symm z).support ∈ Q} (i : ι) :
    (polyMk z h₀ h₁ hQ).1.1 i = z i :=
  rfl

theorem sum_poly {Q : PreAbstractSimplicialComplex ι} (x : Poly Q) : ∑ i, x.1.1 i = 1 := by
  rw [← Realization.sum_eq_one _ x.1, Finsupp.sum_fintype _ _ fun _ => rfl]

omit [Fintype ι] in
theorem poly_nonneg {Q : PreAbstractSimplicialComplex ι} (x : Poly Q) (i : ι) : 0 ≤ x.1.1 i :=
  Realization.nonneg _ x.1 i

omit [Fintype ι] in
theorem poly_le_one {Q : PreAbstractSimplicialComplex ι} (x : Poly Q) (i : ι) : x.1.1 i ≤ 1 :=
  Realization.le_one _ x.1 i

/-- For finitely many vertices, a map to a polyhedron is continuous if its barycentric coordinates
are. -/
theorem continuous_poly_iff {X : Type*} [TopologicalSpace X] {Q : PreAbstractSimplicialComplex ι}
    {f : X → Poly Q} : Continuous f ↔ ∀ i, Continuous fun x => (f x).1.1 i := by
  have h := ((isClosedEmbedding_realization_coe (⊤ : AbstractSimplicialComplex ι)
    (Set.toFinite _)).isEmbedding.comp
      (Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ {x | x.1.support ∈ Q}))).isInducing
  exact h.continuous_iff.trans continuous_pi_iff

end Nerve

section Join

variable {ι : Type u} [Finite ι] [DecidableEq ι]

/-- **Joins with a null-homotopic inclusion.** Let `M ≤ N` be complexes on a finite set of vertices
such that the inclusion of `M` into `N` is homotopic to the constant map at a vertex `v`. Let `A` be
a set of vertices, and let `P` and `Q` be complexes such that the vertices in `A` of a face of `P`
form a face of `M`, and such that the union of a face of `N` and the vertices outside of `A` of a
face of `P` is a face of `Q`. Then the inclusion of `P` into `Q` is homotopic to the constant map at
`v`. For `P = M * T` and `Q = N * T` this is the statement for joins. -/
theorem homotopic_const_of_join {P Q M N : PreAbstractSimplicialComplex ι} (hPQ : P ≤ Q)
    (hMN : M ≤ N) (A : Set ι) [DecidablePred (· ∈ A)] {v : ι} (hv : ({v} : Finset ι) ∈ N)
    (hvQ : ({v} : Finset ι) ∈ Q)
    (h : (polyInclusion hMN).Homotopic (ContinuousMap.const _ (polyVertex hv)))
    (hM : ∀ σ ∈ P, (σ.filter (· ∈ A)).Nonempty → σ.filter (· ∈ A) ∈ M)
    (hN : ∀ σ ∈ P, ∀ τ ∈ N, τ ∪ σ.filter (· ∉ A) ∈ Q) :
    (polyInclusion hPQ).Homotopic (ContinuousMap.const _ (polyVertex hvQ)) := by
  have := Fintype.ofFinite ι
  obtain ⟨H⟩ := h
  -- the weight of the vertices in `A`
  let s : Poly P → ℝ := fun x => ∑ i, if i ∈ A then x.1.1 i else 0
  have hsc : Continuous s := by
    refine continuous_finsetSum _ fun i _ => ?_
    split_ifs
    · exact continuous_poly_iff.1 continuous_id i
    · exact continuous_const
  have hs0 (x : Poly P) : 0 ≤ s x := Finset.sum_nonneg fun i _ => by
    split_ifs
    exacts [poly_nonneg x i, le_rfl]
  have hsupp (x : Poly P) (i : ι) : 0 < x.1.1 i ↔ i ∈ x.1.1.support := by
    rw [Finsupp.mem_support_iff]
    exact ⟨ne_of_gt, fun h => lt_of_le_of_ne (poly_nonneg x i) h.symm⟩
  have hsz (x : Poly P) (hx : s x = 0) (i : ι) (hi : i ∈ A) : x.1.1 i = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by
      split_ifs
      exacts [poly_nonneg x i, le_rfl])).1 hx i (Finset.mem_univ i)
    rwa [ite_eq_left hi] at this
  -- the projection to `M`, for points with positive weight
  have hz (x : Poly P) : (Finsupp.equivFunOnFinite.symm
      fun i => if i ∈ A then x.1.1 i / s x else 0).support ⊆
        x.1.1.support.filter (· ∈ A) := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi
    by_cases hA : i ∈ A
    · refine Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 fun h0 => hi ?_, hA⟩
      simp [h0]
    · exact (hi (by simp [hA])).elim
  let a : {x : Poly P // s x ≠ 0} → Poly M := fun x =>
    polyMk (fun i => if i ∈ A then x.1.1.1 i / s x.1 else 0)
      (fun i => by
        split_ifs
        exacts [div_nonneg (poly_nonneg x.1 i) (hs0 x.1), le_rfl])
      (by
        have : ∀ i, (if i ∈ A then x.1.1.1 i / s x.1 else 0) =
            (if i ∈ A then x.1.1.1 i else 0) / s x.1 := fun i => by split_ifs <;> simp
        simp_rw [this, ← Finset.sum_div]
        exact div_self x.2)
      (by
        have hne : (Finsupp.equivFunOnFinite.symm
            fun i => if i ∈ A then x.1.1.1 i / s x.1 else 0).support.Nonempty := by
          by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hne
          refine x.2 (Finset.sum_eq_zero fun i _ => ?_)
          have := DFunLike.congr_fun hne i
          split_ifs with hi
          · simpa [hi, x.2] using this
          · rfl
        exact (M.isRelLowerSet_faces (hM _ x.1.2 (hne.mono (hz x.1)))).2 (hz x.1) hne)
  have hac : Continuous a := by
    refine continuous_poly_iff.2 fun i => ?_
    change Continuous fun x : {x : Poly P // s x ≠ 0} => if i ∈ A then x.1.1.1 i / s x.1 else 0
    split_ifs
    · exact ((continuous_poly_iff.1 continuous_id i).comp continuous_subtype_val).div
        (hsc.comp continuous_subtype_val) fun x => x.2
    · exact continuous_const
  -- the homotopy, scaled by the weight
  let G : unitInterval × Poly P → ι → ℝ := fun p i =>
    if hx : s p.2 ≠ 0 then s p.2 * (H (p.1, a ⟨p.2, hx⟩)).1.1 i else 0
  have hG0 (p : unitInterval × Poly P) (i : ι) : 0 ≤ G p i := by
    by_cases hx : s p.2 ≠ 0
    · simp only [G, hx, not_false_eq_true, dite_true, ne_eq]
      exact mul_nonneg (hs0 _) (poly_nonneg _ _)
    · simp only [G, hx, dite_false, le_refl]
  have hGle (p : unitInterval × Poly P) (i : ι) : G p i ≤ s p.2 := by
    by_cases hx : s p.2 ≠ 0
    · simp only [G, hx, not_false_eq_true, dite_true, ne_eq]
      exact mul_le_of_le_one_right (hs0 _) (poly_le_one _ _)
    · simp only [G, hx, dite_false, hs0]
  have hGsum (p : unitInterval × Poly P) : ∑ i, G p i = s p.2 := by
    by_cases hx : s p.2 ≠ 0
    · simp only [G, hx, not_false_eq_true, dite_true, ne_eq]
      rw [← Finset.mul_sum, sum_poly, mul_one]
    · simp only [G, hx, dite_false, Finset.sum_const_zero]
      exact (not_not.1 hx).symm
  have hGc (i : ι) : Continuous fun p => G p i := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hx : s p.2 ≠ 0
    · have hopen : IsOpen {p : unitInterval × Poly P | s p.2 ≠ 0} :=
        isOpen_ne.preimage (hsc.comp continuous_snd)
      refine ContinuousOn.continuousAt (s := {p : unitInterval × Poly P | s p.2 ≠ 0}) ?_
        (hopen.mem_nhds hx)
      rw [continuousOn_iff_continuous_domRestrict]
      have : Set.domRestrict {p : unitInterval × Poly P | s p.2 ≠ 0} (fun p => G p i) =
          fun p => s p.1.2 * (H (p.1.1, a ⟨p.1.2, p.2⟩)).1.1 i := by
        funext p
        have hp : s p.1.2 ≠ 0 := p.2
        simp only [Set.domRestrict_apply, G, hp, not_false_eq_true, dite_true, ne_eq]
      rw [this]
      refine (hsc.comp (continuous_snd.comp continuous_subtype_val)).mul ?_
      refine (continuous_poly_iff.1 continuous_id i).comp (H.continuous.comp ?_)
      exact (continuous_fst.comp continuous_subtype_val).prodMk (hac.comp
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
    · have hs : s p.2 = 0 := not_not.1 hx
      have hp : G p i = 0 := by simp only [G, hx, dite_false]
      rw [ContinuousAt, hp]
      refine squeeze_zero (fun p => hG0 p i) (fun p => hGle p i) ?_
      have := (hsc.comp (continuous_snd (X := unitInterval))).tendsto p
      rwa [Function.comp_apply, hs] at this
  let F : unitInterval × Poly P → ι → ℝ := fun p i => G p i + if i ∈ A then 0 else p.2.1.1 i
  have hF0 (p : unitInterval × Poly P) (i : ι) : 0 ≤ F p i := by
    refine add_nonneg (hG0 p i) ?_
    split_ifs
    exacts [le_rfl, poly_nonneg _ _]
  have hF1 (p : unitInterval × Poly P) : ∑ i, F p i = 1 := by
    rw [Finset.sum_add_distrib, hGsum, ← Finset.sum_add_distrib, ← sum_poly p.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hFc (i : ι) : Continuous fun p => F p i := by
    refine (hGc i).add ?_
    split_ifs
    · exact continuous_const
    · exact (continuous_poly_iff.1 continuous_id i).comp continuous_snd
  have hFne (p : unitInterval × Poly P) :
      (Finsupp.equivFunOnFinite.symm (F p)).support.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hne
    have h0 : ∀ i, F p i = 0 := fun i => DFunLike.congr_fun hne i
    have := hF1 p
    simp [h0] at this
  have hFQ (p : unitInterval × Poly P) : ∃ τ ∈ N, (Finsupp.equivFunOnFinite.symm (F p)).support ⊆
      τ ∪ p.2.1.1.support.filter (· ∉ A) := by
    have hsub (τ : Finset ι) (hτ : ∀ i, G p i ≠ 0 → i ∈ τ) :
        (Finsupp.equivFunOnFinite.symm (F p)).support ⊆
          τ ∪ p.2.1.1.support.filter (· ∉ A) := by
      intro i hi
      rw [Finsupp.mem_support_iff] at hi
      by_cases hG : G p i = 0
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ?_)
        have hi' : (if i ∈ A then 0 else p.2.1.1 i) ≠ 0 := by
          intro h0
          exact hi (by change G p i + _ = 0; rw [hG, h0, add_zero])
        by_cases hA : i ∈ A
        · exact (hi' (ite_eq_left hA)).elim
        · rw [ite_eq_right hA] at hi'
          exact ⟨Finsupp.mem_support_iff.2 hi', hA⟩
      · exact Finset.mem_union_left _ (hτ i hG)
    by_cases hx : s p.2 ≠ 0
    · refine ⟨_, (H (p.1, a ⟨p.2, hx⟩)).2, hsub _ fun i hi => ?_⟩
      simp only [G, hx, not_false_eq_true, dite_true, ne_eq] at hi
      exact Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hi)
    · exact ⟨_, hv, hsub _ fun i hi => (hi (by simp only [G, hx, dite_false])).elim⟩
  let Φ : unitInterval × Poly P → Poly Q := fun p => polyMk (F p) (hF0 p) (hF1 p) (by
    obtain ⟨τ, hτ, hsub⟩ := hFQ p
    exact (Q.isRelLowerSet_faces (hN _ p.2.2 τ hτ)).2 hsub (hFne p))
  have hΦ : Continuous Φ := continuous_poly_iff.2 hFc
  -- the end of the homotopy has values in a cone with apex `v`
  let C : PreAbstractSimplicialComplex ι :=
    { faces := {σ | σ ∈ Q ∧ insert v σ ∈ Q}
      isRelLowerSet_faces := fun σ hσ => ⟨(Q.isRelLowerSet_faces hσ.1).1, fun τ hτσ hτ =>
        ⟨(Q.isRelLowerSet_faces hσ.1).2 hτσ hτ, (Q.isRelLowerSet_faces hσ.2).2
          (Finset.insert_subset_insert v hτσ) (Finset.insert_nonempty _ _)⟩⟩ }
  have hvC : ({v} : Finset ι) ∈ C := ⟨hvQ, by
    rwa [Finset.insert_eq_of_mem (Finset.mem_singleton_self v)]⟩
  have hcone : IsCone C v := ⟨hvC, fun σ hσ => ⟨hσ.2, by rw [Finset.insert_idem]; exact hσ.2⟩⟩
  have : ContractibleSpace (Poly C) := contractibleSpace_poly_top_of_isCone hcone
  have hCQ : C ≤ Q := fun σ hσ => hσ.1
  have hG1 (x : Poly P) (i : ι) (hi : G (1, x) i ≠ 0) : i = v := by
    by_cases hx : s x ≠ 0
    · simp only [G, hx, not_false_eq_true, dite_true, ne_eq] at hi
      have h1 : H (1, a ⟨x, hx⟩) = polyVertex hv := H.map_one_left _
      rw [h1] at hi
      by_contra hiv
      refine right_ne_zero_of_mul hi ?_
      change (vertex ⊤ v).1 i = 0
      rw [vertex_val]
      exact Finsupp.single_eq_of_ne hiv
    · exact (hi (by simp only [G, hx, dite_false])).elim
  have hend (x : Poly P) : (Finsupp.equivFunOnFinite.symm (F (1, x))).support ∈ C := by
    have hins : insert v (x.1.1.support.filter (· ∉ A)) ∈ Q := by
      rw [Finset.insert_eq]
      exact hN _ x.2 _ hv
    have hsub : (Finsupp.equivFunOnFinite.symm (F (1, x))).support ⊆
        insert v (x.1.1.support.filter (· ∉ A)) := by
      intro i hi
      by_cases hG : G (1, x) i = 0
      · rw [Finsupp.mem_support_iff] at hi
        refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ?_)
        have hi' : (if i ∈ A then 0 else x.1.1 i) ≠ 0 := by
          intro h0
          exact hi (by change G (1, x) i + _ = 0; rw [hG, h0, add_zero])
        by_cases hA : i ∈ A
        · exact (hi' (ite_eq_left hA)).elim
        · rw [ite_eq_right hA] at hi'
          exact ⟨Finsupp.mem_support_iff.2 hi', hA⟩
      · exact Finset.mem_insert.2 (Or.inl (hG1 x i hG))
    refine ⟨(Q.isRelLowerSet_faces hins).2 hsub (hFne _), ?_⟩
    refine (Q.isRelLowerSet_faces hins).2 ?_ (Finset.insert_nonempty _ _)
    exact Finset.insert_subset (Finset.mem_insert_self _ _) hsub
  let j : C(Poly P, Poly C) := ⟨fun x => polyMk (F (1, x)) (hF0 _) (hF1 _) (hend x),
    continuous_poly_iff.2 fun i => (hFc i).comp (by fun_prop)⟩
  have h₁ : (polyInclusion hPQ).Homotopic ((polyInclusion hCQ).comp j) := by
    refine ⟨⟨⟨Φ, hΦ⟩, fun x => ?_, fun x => ?_⟩⟩
    · refine poly_ext (Finsupp.ext fun i => ?_)
      change G (0, x) i + (if i ∈ A then 0 else x.1.1 i) = x.1.1 i
      by_cases hx : s x ≠ 0
      · simp only [G, hx, not_false_eq_true, dite_true, ne_eq]
        have h0 : H (0, a ⟨x, hx⟩) = polyInclusion hMN (a ⟨x, hx⟩) := H.map_zero_left _
        rw [h0]
        change s x * (if i ∈ A then x.1.1 i / s x else 0) + _ = _
        split_ifs
        · rw [mul_div_cancel₀ _ hx, add_zero]
        · rw [mul_zero, zero_add]
      · simp only [G, hx, dite_false, zero_add]
        split_ifs with hi
        · exact (hsz x (not_not.1 hx) i hi).symm
        · rfl
    · exact poly_ext rfl
  refine h₁.trans ?_
  exact (ContinuousMap.Homotopic.refl (polyInclusion hCQ)).comp
    (homotopic_of_contractibleSpace j (ContinuousMap.const _ (polyVertex hvC)))

end Join

end TopComb
