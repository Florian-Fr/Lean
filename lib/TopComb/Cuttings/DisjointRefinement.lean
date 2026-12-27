module

public import TopComb.Cuttings.SimplexCuttings
public import TopComb.Polytopes.BottomVertexTriangulations
public import TopComb.Convex.VPolyhedron

@[expose] public section

/-!
# Cuttings with disjoint interiors from triangulations

The cuttings of `TopComb.Cuttings.exists_simplices_card_le_of_scheme` consist of simplices whose
interiors may overlap. If the simplices of a decomposition scheme have disjoint interiors, then the
simplices of the cutting can be chosen with disjoint interiors, since every compact polyhedron has a
triangulation without additional vertices.

* `TopComb.Cuttings.exists_disjoint_simplices_of_isCompact`: a compact polyhedron with `m`
  inequalities and with interior points is a union of at most `C(2 ^ m, d + 1)` simplices with
  disjoint interiors.
* `TopComb.Cuttings.exists_disjoint_simplices_card_le_of_scheme`: **cuttings of optimal order with
  disjoint interiors** from a scheme whose simplices have disjoint interiors.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  pp. 154–161.
-/

noncomputable section

open Set Module TopComb.Polytopes

universe u v w

namespace TopComb.Cuttings

/-- A compact set that is given by finitely many inequalities is a polytope. -/
theorem isPolytope_setOf_nonneg {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite κ] (g : κ → E →ᵃ[ℝ] ℝ)
    (hc : Bornology.IsBounded {x | ∀ i, 0 ≤ g i x}) :
    Convex.IsPolytope {x | ∀ i, 0 ≤ g i x} := by
  refine isPolytope_iff_isConvexPolyhedron_and_isBounded.2 ⟨?_, hc⟩
  let g' : κ → E →ᴬ[ℝ] ℝ := fun i => ⟨-g i, (-g i).continuous_of_finiteDimensional⟩
  have h : {x | ∀ i, 0 ≤ g i x} = {x | ∀ i, g' i x ≤ 0} := by
    ext x
    refine forall_congr' fun i => ?_
    change 0 ≤ g i x ↔ -(g i x) ≤ 0
    rw [neg_nonpos]
  rw [h]
  exact TauCeti.isConvexPolyhedron_setOf_forall g'

section Triangulation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- `d + 1` affinely independent points of a space of dimension `d` as an affine basis. -/
def basisOfIndependent {v : Fin (finrank ℝ E + 1) → E} (hv : AffineIndependent ℝ v) :
    AffineBasis (Fin (finrank ℝ E + 1)) ℝ E :=
  ⟨v, hv, hv.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩

@[simp] theorem coe_basisOfIndependent {v : Fin (finrank ℝ E + 1) → E}
    (hv : AffineIndependent ℝ v) : ⇑(basisOfIndependent hv) = v := rfl

/-- **Triangulation of a compact polyhedron**: a compact set with interior points that is given by
`m` inequalities is a union of at most `C(2 ^ m, d + 1)` simplices with disjoint interiors, for
`d = dim E`. -/
theorem exists_disjoint_simplices_of_isCompact {κ : Type*} [Finite κ] (g : κ → E →ᵃ[ℝ] ℝ)
    (hc : IsCompact {x | ∀ i, 0 ≤ g i x}) (hi : (interior {x | ∀ i, 0 ≤ g i x}).Nonempty) :
    ∃ ℬ : Finset (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E),
      ℬ.card ≤ (2 ^ Nat.card κ).choose (finrank ℝ E + 1) ∧
        ⋃ b ∈ ℬ, convexHull ℝ (range b) = {x | ∀ i, 0 ≤ g i x} ∧
          (ℬ : Set (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E)).PairwiseDisjoint
            fun b => interior (convexHull ℝ (range b)) := by
  classical
  set P := {x | ∀ i, 0 ≤ g i x} with hPdef
  have hP : Convex.IsPolytope P := isPolytope_setOf_nonneg g hc.isBounded
  have hd : Convex.affineDim P = finrank ℝ E := by
    refine (affineSpan_eq_top_iff (hi.mono interior_subset)).1 ?_
    exact affineSpan_eq_top_of_nonempty_interior (hi.mono (interior_mono (subset_convexHull ℝ P)))
  let _ : LinearOrder E := linearOrderOfSTO (WellOrderingRel (α := E))
  have hr : HasUniqueBottoms (id : E → E) P := hasUniqueBottoms_of_injOn (injOn_id _)
  have hfin := finite_isBottomVertexSimplex (id : E → E) hP (finrank ℝ E)
  let 𝒮 := hfin.toFinset
  have h𝒮 : ∀ v ∈ 𝒮, IsBottomVertexSimplex (id : E → E) (finrank ℝ E) P v := fun v hv =>
    hfin.mem_toFinset.1 hv
  let ℬ := 𝒮.attach.image fun v => basisOfIndependent (h𝒮 v.1 v.2).affineIndependent
  have hℬ : ∀ b ∈ ℬ, IsBottomVertexSimplex (id : E → E) (finrank ℝ E) P b := by
    intro b hb
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hb
    exact h𝒮 v.1 v.2
  have hV := hP.extremePoints_finite
  refine ⟨ℬ, ?_, Subset.antisymm ?_ ?_, fun b hb c hc hbc => ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_attach]
    have h1 : 𝒮.card ≤ (hV.toFinset.powersetCard (finrank ℝ E + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun v => Finset.univ.image v) (fun v hv => ?_) ?_
      · have hv := h𝒮 v hv
        refine Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨fun x hx => ?_, ?_⟩)
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
          exact hV.mem_toFinset.2 (hv.mem i)
        · rw [Finset.card_image_of_injective _ hv.affineIndependent.injective]
          simp
      · intro v hv w hw h
        refine (h𝒮 v hv).eq_of_range_eq hr hP (Convex.isFace_self P) (Convex.isFace_self P)
          (h𝒮 w hw) ?_
        simpa using congrArg (fun s : Finset E => (s : Set E)) h
    refine h1.trans ?_
    rw [Finset.card_powersetCard]
    refine Nat.choose_le_choose _ ?_
    have h2 := encard_extremePoints_le g
    rw [← hPdef, hV.encard_eq_coe_toFinset_card] at h2
    exact_mod_cast h2
  · refine iUnion₂_subset fun b hb => convexHull_min ?_ hP.convex
    rintro _ ⟨i, rfl⟩
    exact (hℬ b hb).mem_self i
  · intro x hx
    obtain ⟨v, hv, hxv⟩ := exists_isBottomVertexSimplex (id : E → E) hP hd hx
    have hv' : v ∈ 𝒮 := hfin.mem_toFinset.2 hv
    exact mem_iUnion₂.2 ⟨_, Finset.mem_image.2 ⟨⟨v, hv'⟩, Finset.mem_attach _ _, rfl⟩, hxv⟩
  · exact (hℬ b hb).disjoint_interior hr hP rfl (hℬ c hc)
      fun h => hbc (DFunLike.coe_injective h)

/-- The intersection of two simplices with a common interior point is a union of at most
`refinementConstant d` simplices with disjoint interiors. -/
theorem exists_disjoint_simplices_inter_pair (b c : AffineBasis (Fin (finrank ℝ E + 1)) ℝ E)
    (h : (interior (convexHull ℝ (range b) ∩ convexHull ℝ (range c))).Nonempty) :
    ∃ ℬ : Finset (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E),
      ℬ.card ≤ refinementConstant (finrank ℝ E) ∧
        ⋃ f ∈ ℬ, convexHull ℝ (range f) = convexHull ℝ (range b) ∩ convexHull ℝ (range c) ∧
          (ℬ : Set (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E)).PairwiseDisjoint
            fun f => interior (convexHull ℝ (range f)) := by
  have h1 : convexHull ℝ (range b) ∩ convexHull ℝ (range c) =
      {x | ∀ i, 0 ≤ (Sum.elim b.coord c.coord) i x} := by
    rw [b.convexHull_eq_nonneg_coord, c.convexHull_eq_nonneg_coord]
    ext x
    simp [Sum.forall]
  have hc := (isCompact_simplex b).inter (isCompact_simplex c)
  rw [h1] at h hc ⊢
  obtain ⟨ℬ, h2, h3⟩ := exists_disjoint_simplices_of_isCompact _ hc h
  refine ⟨ℬ, h2.trans (le_of_eq ?_), h3⟩
  rw [Nat.card_sum, Nat.card_fin, refinementConstant, ← two_mul, pow_mul]
  norm_num

end Triangulation

/-- **Cuttings of optimal order with disjoint interiors.** Under (C0)–(C3), if the simplices of
every `S ⊆ V` cover `Y ⊆ closure (interior Y)` and have disjoint interiors, then for `r ≥ 1` the set
`Y` is covered by at most `K r ^ k` simplices with disjoint interiors, each of which is met in its
interior by at most `|V| / r` of the sets `H i`, `i ∈ V`. -/
theorem exists_disjoint_simplices_card_le_of_scheme (d m k : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E], finrank ℝ E = d → ∀ {α : Type v} {R : Type w} [DecidableEq α]
      (𝒯 : RegionScheme α R), 𝒯.DefinedByAtMost m → 𝒯.SizeAtMost A k →
      ∀ (H : α → Set E) (V : Finset α) (β : R → AffineBasis (Fin (finrank ℝ E + 1)) ℝ E)
        (Y : Set E),
      Y ⊆ closure (interior Y) →
      (∀ S ⊆ V, Y ⊆ ⋃ Δ ∈ 𝒯.regions S, convexHull ℝ (range (β Δ))) →
      (∀ S ⊆ V, (𝒯.regions S : Set R).PairwiseDisjoint
        fun Δ => interior (convexHull ℝ (range (β Δ)))) →
      (∀ Δ ∈ 𝒯.allRegions V, ∀ i ∈ V, (H i ∩ interior (convexHull ℝ (range (β Δ)))).Nonempty →
        i ∈ 𝒯.conflict Δ) →
      ∀ r : ℝ, 1 ≤ r → ∃ ℱ : Finset (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E),
        (ℱ.card : ℝ) ≤ K * r ^ k ∧ Y ⊆ ⋃ f ∈ ℱ, convexHull ℝ (range f) ∧
        (∀ f ∈ ℱ, ((meetingInterior H V (convexHull ℝ (range f))).card : ℝ) ≤ V.card / r) ∧
        (ℱ : Set (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E)).PairwiseDisjoint
          fun f => interior (convexHull ℝ (range f)) := by
  obtain ⟨K, hK, h⟩ := RegionScheme.exists_two_level_sample.{v, w} m k hA
  have hN : 0 < refinementConstant d :=
    Nat.choose_pos (Nat.lt_pow_self (by norm_num : 1 < 4)).le
  refine ⟨refinementConstant d * K, mul_pos (by exact_mod_cast hN) hK, ?_⟩
  intro E _ _ _ hd α R _ 𝒯 h0 h3 H V β Y hY hcov hdis hconf r hr
  classical
  obtain ⟨S, hS, S', hS', h1, h2⟩ := h 𝒯 h0 h3 V r hr
  have hV : ∀ Δ, S' Δ ⊆ V := fun Δ => (hS' Δ).trans Finset.inter_subset_right
  have hΔ : ∀ Δ ∈ 𝒯.regions S, Δ ∈ 𝒯.allRegions V := fun Δ h =>
    RegionScheme.mem_allRegions.2 ⟨S, hS, h⟩
  have hΓ : ∀ Δ, ∀ Γ ∈ 𝒯.regions (S' Δ), Γ ∈ 𝒯.allRegions V := fun Δ Γ h =>
    RegionScheme.mem_allRegions.2 ⟨S' Δ, hV Δ, h⟩
  let F : R × R → Set E := fun q => convexHull ℝ (range (β q.1)) ∩ convexHull ℝ (range (β q.2))
  have hsub : ∀ q : R × R, ∃ ℬ : Finset (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E),
      ℬ.card ≤ refinementConstant d ∧ (∀ f ∈ ℬ, convexHull ℝ (range f) ⊆ F q) ∧
        ((interior (F q)).Nonempty → F q ⊆ ⋃ f ∈ ℬ, convexHull ℝ (range f)) ∧
        (ℬ : Set (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E)).PairwiseDisjoint
          fun f => interior (convexHull ℝ (range f)) := by
    intro q
    by_cases hi : (interior (F q)).Nonempty
    · obtain ⟨ℬ, h4, h5, h6⟩ := exists_disjoint_simplices_inter_pair (β q.1) (β q.2) hi
      exact ⟨ℬ, hd ▸ h4, fun f hf => (subset_biUnion_of_mem
        (u := fun f : AffineBasis _ ℝ E => convexHull ℝ (range f)) hf).trans h5.subset,
        fun _ => h5.symm.subset, h6⟩
    · exact ⟨∅, by simp, by simp, fun h => absurd h hi, by simp⟩
  choose ℬ h4 h5 h6 h6' using hsub
  let I : Finset (R × R) :=
    (𝒯.regions S).biUnion fun Δ => (𝒯.regions (S' Δ)).image fun Γ => (Δ, Γ)
  have hI : ∀ q ∈ I, q.1 ∈ 𝒯.regions S ∧ q.2 ∈ 𝒯.regions (S' q.1) := by
    intro q hq
    obtain ⟨Δ, h7, hq⟩ := Finset.mem_biUnion.1 hq
    obtain ⟨Γ, h8, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨h7, h8⟩
  refine ⟨I.biUnion ℬ, ?_, ?_, fun f hf => ?_, fun f hf f' hf' hne => ?_⟩
  · have h7 : I.card ≤ ∑ Δ ∈ 𝒯.regions S, (𝒯.regions (S' Δ)).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
    have h8 : (I.card : ℝ) ≤ K * r ^ k :=
      le_trans (by exact_mod_cast h7) h1
    calc ((I.biUnion ℬ).card : ℝ) ≤ I.card * refinementConstant d := by
          exact_mod_cast Finset.card_biUnion_le_card_mul _ _ _ fun q _ => h4 q
      _ ≤ K * r ^ k * refinementConstant d :=
          mul_le_mul_of_nonneg_right h8 (Nat.cast_nonneg _)
      _ = _ := by ring
  · have h7 : Y ⊆ ⋃ q ∈ I, F q := by
      intro y hy
      obtain ⟨Δ, h8, hyΔ⟩ := mem_iUnion₂.1 (hcov S hS hy)
      obtain ⟨Γ, h9, hyΓ⟩ := mem_iUnion₂.1 (hcov (S' Δ) (hV Δ) hy)
      exact mem_iUnion₂.2 ⟨(Δ, Γ), Finset.mem_biUnion.2
        ⟨Δ, h8, Finset.mem_image_of_mem _ h9⟩, hyΔ, hyΓ⟩
    have h8 := subset_biUnion_of_interior_nonempty hY I
      (fun q _ => ((isCompact_simplex _).inter (isCompact_simplex _)).isClosed) h7
    intro y hy
    obtain ⟨q, ⟨hq, hi⟩, hyq⟩ := mem_iUnion₂.1 (h8 hy)
    obtain ⟨f, hf, hyf⟩ := mem_iUnion₂.1 (h6 q hi hyq)
    exact mem_iUnion₂.2 ⟨f, Finset.mem_biUnion.2 ⟨q, hq, hf⟩, hyf⟩
  · obtain ⟨q, hq, hf⟩ := Finset.mem_biUnion.1 hf
    obtain ⟨h7, h8⟩ := hI q hq
    refine le_trans ?_ (h2 q.1 h7 q.2 h8)
    refine Nat.cast_le.2 (Finset.card_le_card fun i hi => ?_)
    obtain ⟨hiV, hi⟩ := mem_meetingInterior.1 hi
    have h9 := h5 q f hf
    exact Finset.mem_inter.2 ⟨Finset.mem_inter.2
      ⟨hconf q.1 (hΔ _ h7) i hiV (hi.mono (inter_subset_inter_right _
        (interior_mono (h9.trans inter_subset_left)))),
      hconf q.2 (hΓ _ _ h8) i hiV (hi.mono (inter_subset_inter_right _
        (interior_mono (h9.trans inter_subset_right))))⟩, hiV⟩
  · obtain ⟨q, hq, hf⟩ := Finset.mem_biUnion.1 hf
    obtain ⟨q', hq', hf'⟩ := Finset.mem_biUnion.1 hf'
    obtain ⟨h7, h8⟩ := hI q hq
    obtain ⟨h7', h8'⟩ := hI q' hq'
    have h9 := h5 q f hf
    have h9' := h5 q' f' hf'
    by_cases hqq : q.1 = q'.1
    · by_cases hqq' : q.2 = q'.2
      · obtain rfl : q = q' := Prod.ext hqq hqq'
        exact h6' q hf hf' hne
      · rw [← hqq] at h8'
        exact (hdis _ (hV _) h8 h8' hqq').mono (interior_mono (h9.trans inter_subset_right))
          (interior_mono (h9'.trans inter_subset_right))
    · exact (hdis S hS h7 h7' hqq).mono (interior_mono (h9.trans inter_subset_left))
        (interior_mono (h9'.trans inter_subset_left))

end TopComb.Cuttings
