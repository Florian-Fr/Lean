module

public import TopComb.EuclideanTelescopes.Engulfing
public import TopComb.EuclideanTelescopes.Radial
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Increasing unions of open cells

* `TopComb.nonempty_homeomorph_of_forall_compact_subset_cell`: a `σ`-compact Hausdorff space in
  which every compact set lies in an open subset homeomorphic to `ℝⁿ` is homeomorphic to `ℝⁿ`.
* `TopComb.nonempty_homeomorph_of_monotone_union`: **Brown's theorem**, an increasing union of open
  `n`-cells is an open `n`-cell.
* `TopComb.nonempty_onePoint_homeomorph_of_two_cells`: a compact Hausdorff space which is the union
  of two proper open subsets homeomorphic to `ℝⁿ` is the one-point compactification of `ℝⁿ`, hence
  an `n`-sphere (`TopComb.nonempty_homeomorph_sphere_of_two_cells`).

The first two results are due to M. Brown, *The monotone union of open `n`-cells is an open
`n`-cell*, Proc. Amer. Math. Soc. 12 (1961).
-/

@[expose] public section

open Set Topology Filter Metric

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y]

/-- **Engulfing a compact set by an open cell.** Let `φ` and `χ` be open embeddings of `ℝⁿ` such
that the image of `χ` contains the compact set `C` and the image under `φ` of the ball of radius
`r + 1`. Then there is an open embedding of `ℝⁿ` which agrees with `φ` on the ball of radius `r`
and whose image contains `C`. -/
theorem exists_isOpenEmbedding_eqOn_closedBall {φ χ : E → Y} (hφ : IsOpenEmbedding φ)
    (hχ : IsOpenEmbedding χ) {r : ℝ} (hr : 0 < r) {C : Set Y} (hC : IsCompact C)
    (hCχ : C ⊆ range χ) (hφχ : φ '' closedBall 0 (r + 1) ⊆ range χ) :
    ∃ f : E → Y, IsOpenEmbedding f ∧ EqOn f φ (closedBall 0 r) ∧ C ⊆ range f := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  -- normalize `χ` so that `χ 0 = φ 0`
  obtain ⟨q, hq⟩ : φ 0 ∈ range χ := hφχ ⟨0, by simp [add_nonneg hr.le zero_le_one], rfl⟩
  obtain ⟨χ, hχ, hχ0, hr'⟩ : ∃ χ' : E → Y, IsOpenEmbedding χ' ∧ χ' 0 = φ 0 ∧ range χ' = range χ :=
    ⟨χ ∘ Homeomorph.addRight q, hχ.comp (Homeomorph.addRight q).isOpenEmbedding,
      by simp [hq], by rw [range_comp, (Homeomorph.addRight q).surjective.range_eq, image_univ]⟩
  rw [← hr'] at hCχ hφχ
  let C' := C ∪ φ '' closedBall 0 (r + 1)
  have hC' : IsCompact C' := hC.union ((isCompact_closedBall _ _).image hφ.continuous)
  have hC'χ : C' ⊆ range χ := union_subset hCχ hφχ
  obtain ⟨r', hr'⟩ : ∃ r', χ ⁻¹' C' ⊆ closedBall 0 r' := by
    have h : IsCompact (χ ⁻¹' C') := by
      rwa [hχ.isInducing.isCompact_iff, image_preimage_eq_of_subset hC'χ]
    exact h.isBounded.subset_closedBall 0
  obtain ⟨e, he, heφ⟩ : ∃ e > 0, ball 0 e ⊆ χ ⁻¹' range φ :=
    Metric.isOpen_iff.1 (hφ.isOpen_range.preimage hχ.continuous) 0 ⟨0, hχ0.symm⟩
  obtain ⟨g, ⟨d, hd, hgd⟩, ⟨R, hR⟩, hge⟩ := exists_radial_squeeze_rel (E := E) he r'
  obtain ⟨ε₁, hε₁, hεd⟩ : ∃ ε > 0, ball 0 ε ⊆ φ ⁻¹' (χ '' ball 0 d) :=
    Metric.isOpen_iff.1 ((hχ.isOpenMap _ isOpen_ball).preimage hφ.continuous) 0
      ⟨0, mem_ball_self hd, hχ0⟩
  let ε := min (1 / 2) (ε₁ / (2 * r))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hεr : ε * r < ε₁ := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le).trans_lt ?_
    rw [show ε₁ / (2 * r) * r = ε₁ / 2 by field_simp]
    linarith
  obtain ⟨k, hk1, hk2, hk3⟩ := exists_radial_squeeze (E := E) hr (lt_add_one r) hε hε1
  obtain ⟨σ, hσ1, -⟩ := exists_homeomorph_extend hχ g (isCompact_closedBall 0 R) fun x hx =>
    hR x (by simpa using (not_le.1 fun h => hx (mem_closedBall_zero_iff.2 h)).le)
  obtain ⟨β, hβ1, hβ2⟩ := exists_homeomorph_extend hφ k (isCompact_closedBall 0 (r + 1))
    fun x hx => hk2 x (by simpa using (not_le.1 fun h => hx (mem_closedBall_zero_iff.2 h)).le)
  let Θ := β.trans (σ.trans β.symm)
  have hΘ (y) : Θ y = β.symm (σ (β y)) := rfl
  refine ⟨Θ.symm ∘ φ, Θ.symm.isOpenEmbedding.comp hφ, fun x hx => ?_, fun y hy => ?_⟩
  · rw [Function.comp_apply, Homeomorph.symm_apply_eq, hΘ, eq_comm, Homeomorph.symm_apply_eq,
      hβ1, hk1 x (mem_closedBall_zero_iff.1 hx)]
    obtain ⟨z, hz, hzx⟩ := @hεd (ε • x) (mem_ball_zero_iff.2 (by
      rw [norm_smul, Real.norm_of_nonneg hε.le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx) hε.le).trans_lt hεr))
    rw [← hzx, hσ1, hgd z (mem_ball_zero_iff.1 hz).le]
  · have h1 : β y ∈ C' := by
      by_cases h : y ∈ φ '' closedBall 0 (r + 1)
      · obtain ⟨x, hx, rfl⟩ := h
        rw [hβ1]
        exact .inr ⟨k x, mem_closedBall_zero_iff.2 ((hk3 x).trans (mem_closedBall_zero_iff.1 hx)),
          rfl⟩
      · rw [hβ2 y h]
        exact .inl hy
    obtain ⟨z, hz⟩ := hC'χ h1
    have h2 : ‖g z‖ < e := hge z (mem_closedBall_zero_iff.1 (hr' (by rwa [mem_preimage, hz])))
    obtain ⟨v, hv⟩ := heφ (mem_ball_zero_iff.2 h2)
    refine ⟨k.symm v, ?_⟩
    rw [Function.comp_apply, Homeomorph.symm_apply_eq, hΘ, ← hz, hσ1, ← hv, eq_comm,
      Homeomorph.symm_apply_eq, hβ1, k.apply_symm_apply]

/-- **Brown's theorem, in terms of compact sets**: a `σ`-compact Hausdorff space in which every
compact set lies in the image of an open embedding of `ℝⁿ` is homeomorphic to `ℝⁿ`. -/
theorem nonempty_homeomorph_of_forall_compact_subset_cell [SigmaCompactSpace Y]
    (h : ∀ C : Set Y, IsCompact C → ∃ φ : E → Y, IsOpenEmbedding φ ∧ C ⊆ range φ) :
    Nonempty (E ≃ₜ Y) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨φ₀, hφ₀, -⟩ := h ∅ isCompact_empty
  refine nonempty_homeomorph_of_engulfing (P := {f | IsOpenEmbedding f}) ⟨φ₀, hφ₀⟩
    (fun f hf => hf) fun φ hφ K hK C hC => ?_
  obtain ⟨r, hr, hKr⟩ : ∃ r > 0, K ⊆ closedBall 0 r := by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    exact ⟨max r 1, lt_max_of_lt_right one_pos, hr.trans (closedBall_subset_closedBall
      (le_max_left _ _))⟩
  obtain ⟨χ, hχ, hCχ⟩ := h (C ∪ φ '' closedBall 0 (r + 1))
    (hC.union ((isCompact_closedBall _ _).image hφ.continuous))
  obtain ⟨f, hf, hfφ, hCf⟩ := exists_isOpenEmbedding_eqOn_closedBall hφ hχ hr hC
    (subset_union_left.trans hCχ) (subset_union_right.trans hCχ)
  exact ⟨f, hf, hfφ.mono hKr, hCf⟩

/-- **Brown's theorem**: an increasing union of open `n`-cells is an open `n`-cell. -/
theorem nonempty_homeomorph_of_monotone_union {U : ℕ → Set Y} (hU : Monotone U)
    (ho : ∀ n, IsOpen (U n)) (hE : ∀ n, Nonempty (E ≃ₜ U n)) (hun : ⋃ n, U n = univ) :
    Nonempty (E ≃ₜ Y) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : SigmaCompactSpace Y := by
    refine isSigmaCompact_univ_iff.1 (hun ▸ isSigmaCompact_iUnion _ fun n => ?_)
    obtain ⟨e⟩ := hE n
    have h : U n = range (Subtype.val ∘ e) := by
      rw [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]
    rw [h]
    exact isSigmaCompact_range (continuous_subtype_val.comp e.continuous)
  refine nonempty_homeomorph_of_forall_compact_subset_cell fun C hC => ?_
  obtain ⟨n, hn⟩ := hC.elim_directed_cover U ho (hun ▸ subset_univ C) hU.directed_le
  obtain ⟨e⟩ := hE n
  refine ⟨Subtype.val ∘ e, (ho n).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, ?_⟩
  rwa [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]

/-- **The complement of a point in a union of two open cells.** Let the compact Hausdorff space `Y`
be the union of the images of two open embeddings `φ`, `ψ` of `ℝⁿ`, and let `p` be a point which is
not in the image of `ψ`. Then `Y ∖ {p}` is homeomorphic to `ℝⁿ`. -/
theorem nonempty_homeomorph_compl_singleton_of_two_cells [CompactSpace Y] {φ ψ : E → Y}
    (hφ : IsOpenEmbedding φ) (hψ : IsOpenEmbedding ψ) (hun : range φ ∪ range ψ = univ) {p : Y}
    (hp : p ∉ range ψ) : Nonempty (E ≃ₜ ({p}ᶜ : Set Y)) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  -- normalize `φ 0 = p`
  obtain ⟨q, hq⟩ : p ∈ range φ := ((hun ▸ mem_univ p : p ∈ range φ ∪ range ψ)).resolve_right hp
  obtain ⟨φ, hφ, hφ0, hr'⟩ : ∃ φ' : E → Y, IsOpenEmbedding φ' ∧ φ' 0 = p ∧ range φ' = range φ :=
    ⟨φ ∘ Homeomorph.addRight q, hφ.comp (Homeomorph.addRight q).isOpenEmbedding,
      by simp [hq], by rw [range_comp, (Homeomorph.addRight q).surjective.range_eq, image_univ]⟩
  rw [← hr'] at hun
  have hσ : SigmaCompactSpace ({p}ᶜ : Set Y) := by
    have h : IsSigmaCompact ({p}ᶜ : Set Y) := by
      have h1 : ({p}ᶜ : Set Y) = (range φ)ᶜ ∪ ⋃ n : ℕ, φ '' (closedBall 0 n ∩
          (ball 0 (1 / (n + 1 : ℝ)))ᶜ) := by
        ext y
        by_cases hy : y ∈ range φ
        · obtain ⟨x, rfl⟩ := hy
          simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_range_self, not_true_eq_false,
            false_or, mem_iUnion, hφ.injective.mem_set_image, ← hφ0, hφ.injective.eq_iff]
          constructor
          · intro hx
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hx)
            obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
            refine ⟨max n m, ?_, ?_⟩
            · rw [mem_closedBall_zero_iff]
              exact hm.trans (Nat.cast_le.2 (le_max_right _ _))
            · rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
              refine le_trans ?_ hn.le
              have : (n : ℝ) ≤ (max n m : ℕ) := Nat.cast_le.2 (le_max_left _ _)
              gcongr
          · rintro ⟨n, -, hn⟩ rfl
            exact hn (mem_ball_self (by positivity))
        · have : y ≠ p := fun h => hy ⟨0, hφ0.trans h.symm⟩
          simp [hy, this]
      rw [h1]
      rw [union_eq_iUnion]
      refine isSigmaCompact_iUnion _ (Bool.forall_bool.2 ⟨isSigmaCompact_iUnion_of_isCompact _
        fun n => ?_, hφ.isOpen_range.isClosed_compl.isCompact.isSigmaCompact⟩)
      exact ((isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl).image hφ.continuous
    exact isSigmaCompact_iff_sigmaCompactSpace.1 h
  refine nonempty_homeomorph_of_forall_compact_subset_cell fun C hC => ?_
  have hC' : IsCompact (Subtype.val '' C) := hC.image continuous_subtype_val
  have hpC : p ∉ Subtype.val '' C := by
    rintro ⟨x, -, hx⟩
    exact x.2 hx
  -- a ball around `p` in the first cell which does not meet `C`
  obtain ⟨e, he, heC⟩ : ∃ e > 0, ball 0 e ⊆ φ ⁻¹' (Subtype.val '' C)ᶜ :=
    Metric.isOpen_iff.1 (hC'.isClosed.isOpen_compl.preimage hφ.continuous) 0 (by
      rwa [mem_preimage, hφ0])
  -- the complement of the second cell is compact in the first cell
  have hψφ : (range ψ)ᶜ ⊆ range φ := fun y hy =>
    ((hun ▸ mem_univ y : y ∈ range φ ∪ range ψ)).resolve_right hy
  obtain ⟨r, hr⟩ : ∃ r, φ ⁻¹' (range ψ)ᶜ ⊆ closedBall 0 r := by
    have h : IsCompact (φ ⁻¹' (range ψ)ᶜ) := by
      rw [hφ.isInducing.isCompact_iff, image_preimage_eq_of_subset hψφ]
      exact hψ.isOpen_range.isClosed_compl.isCompact
    exact h.isBounded.subset_closedBall 0
  obtain ⟨g, ⟨d, hd, hgd⟩, ⟨R, hR⟩, hge⟩ := exists_radial_squeeze_rel (E := E) he r
  obtain ⟨Θ, hΘ1, -⟩ := exists_homeomorph_extend hφ g (isCompact_closedBall 0 R) fun x hx =>
    hR x (by simpa using (not_le.1 fun h => hx (mem_closedBall_zero_iff.2 h)).le)
  have hΘp : Θ p = p := by rw [← hφ0, hΘ1, hgd 0 (by simp [hd.le])]
  have hval : IsOpenEmbedding (Subtype.val : ({p}ᶜ : Set Y) → Y) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  have hmem (x : E) : Θ (ψ x) ∈ ({p}ᶜ : Set Y) := fun h =>
    hp ⟨x, Θ.injective ((mem_singleton_iff.1 h).trans hΘp.symm)⟩
  refine ⟨fun x => ⟨Θ (ψ x), hmem x⟩,
    IsOpenEmbedding.of_comp _ hval (Θ.isOpenEmbedding.comp hψ), fun y hy => ?_⟩
  obtain ⟨z, hz⟩ := Θ.surjective y
  have hzψ : z ∈ range ψ := by
    by_contra hz'
    obtain ⟨x, rfl⟩ := hψφ hz'
    have h1 := heC (mem_ball_zero_iff.2 (hge x (mem_closedBall_zero_iff.1 (hr hz'))))
    exact h1 ⟨y, hy, by rw [← hΘ1, hz]⟩
  obtain ⟨x, rfl⟩ := hzψ
  exact ⟨x, Subtype.ext hz⟩

/-- **A union of two open cells is a sphere.** A compact Hausdorff space which is the union of two
open subsets homeomorphic to `ℝⁿ`, the second one proper, is homeomorphic to the one-point
compactification of `ℝⁿ`. -/
theorem nonempty_onePoint_homeomorph_of_two_cells [CompactSpace Y] {φ ψ : E → Y}
    (hφ : IsOpenEmbedding φ) (hψ : IsOpenEmbedding ψ) (hun : range φ ∪ range ψ = univ)
    (hne : range ψ ≠ univ) : Nonempty (OnePoint E ≃ₜ Y) := by
  obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem _).1 hne
  obtain ⟨e⟩ := nonempty_homeomorph_compl_singleton_of_two_cells hφ hψ hun hp
  refine ⟨OnePoint.equivOfIsEmbeddingOfRangeEq p (Subtype.val ∘ e)
    (IsEmbedding.subtypeVal.comp e.isEmbedding) ?_⟩
  rw [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]

/-- **A union of two open cells is a sphere**: a compact Hausdorff space which is the union of two
open subsets homeomorphic to `ℝⁿ`, the second one proper, is homeomorphic to `Sⁿ`. -/
theorem nonempty_homeomorph_sphere_of_two_cells [CompactSpace Y] {φ ψ : E → Y}
    (hφ : IsOpenEmbedding φ) (hψ : IsOpenEmbedding ψ) (hun : range φ ∪ range ψ = univ)
    (hne : range ψ ≠ univ) {n : ℕ} (hn : Module.finrank ℝ E = n) :
    Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ Y) := by
  obtain ⟨e⟩ := nonempty_onePoint_homeomorph_of_two_cells hφ hψ hun hne
  exact ⟨(onePointEquivSphereOfFinrankEq (by simp [hn])).symm.trans e⟩

end TopComb
