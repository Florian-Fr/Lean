module

public import TopComb.CubeColorings.RadialChains
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TopComb.CubeColorings.ConeSections

/-!
# The boundary of radial chains

Let `R` be a finite set of vectors that spans a real vector space of finite dimension. This module
contains the properties of the radial chains `R[v_0, …, v_j]` of elements of `R` that are used for
the chain map of H. Wu and N. Yang, arXiv:2607.19276, Section 5.4.

## Main results

* `TopComb.CubeColorings.cellBoundary_radialChain`: equation (6) of arXiv:2607.19276 (Corollary
  5.5). If `0` is not in the convex hull of the vectors, then the boundary of the radial chain is
  the sum of the radial chains of the families that are obtained by leaving out one vector.
* `TopComb.CubeColorings.radialChain_ne_zero_iff`: a radial chain is not zero if and only if the
  vectors are linearly independent.
* `TopComb.CubeColorings.sum_radialChain`: the radial chain of one vector has the augmentation `1`.
-/

@[expose] public section

open Module Set Filter
open scoped TopComb.SignVector Topology

namespace TopComb.CubeColorings

open AffineArrangement SignVector

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {j : ℕ}

/-- Points of the positive cone of linearly independent vectors in terms of the coefficients. -/
theorem sum_smul_mem_hull_iff {κ : Type*} [Fintype κ] {v : κ → V} (hli : LinearIndependent ℝ v)
    {c : κ → ℝ} : ∑ i, c i • v i ∈ PointedCone.hull ℝ (range v) ↔ ∀ i, 0 ≤ c i := by
  rw [mem_hull_range_iff]
  refine ⟨fun ⟨d, hd, h⟩ => ?_, fun h => ⟨c, h, rfl⟩⟩
  have : d = c := by
    have h1 := Fintype.linearIndependent_iff.1 hli (fun i => d i - c i)
      (by simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self])
    exact funext fun i => sub_eq_zero.1 (h1 i)
  exact this ▸ hd

private theorem sum_add_smul {κ : Type*} [Fintype κ] [DecidableEq κ] (v : κ → V) (c : κ → ℝ) (m : κ)
    (ε : ℝ) : ∑ i, c i • v i + ε • v m = ∑ i, (c i + if i = m then ε else 0) • v i := by
  simp [add_smul, Finset.sum_add_distrib, ite_smul]

variable [FiniteDimensional ℝ V] {R : Set V} [Finite R]

/-- **The boundary of a radial chain of linearly independent vectors** (equation (6) of
arXiv:2607.19276 in this case, with `j + 1` in place of `j`). -/
theorem cellBoundary_radialChain_of_linearIndependent (hR : Submodule.span ℝ R = ⊤)
    {v : Fin (j + 2) → V} (hv : ∀ i, v i ∈ R) (hli : LinearIndependent ℝ v) :
    cellBoundary (coordForms R) j (radialChain (coordForms R) v) =
      ∑ i : Fin (j + 2), radialChain (coordForms R) (v ∘ i.succAbove) := by
  classical
  funext ⟨τ, hτ⟩
  obtain ⟨t, rfl⟩ := exists_faceOf_eq τ
  have hrv := range_subset_iff.2 hv
  have hrhs : ∑ i : Fin (j + 2), radialChain (coordForms R) (v ∘ i.succAbove) ⟨faceOf _ t, hτ⟩ =
      ∑ i : Fin (j + 2), if t ∈ PointedCone.hull ℝ (range (v ∘ i.succAbove)) then 1 else 0 :=
    Finset.sum_congr rfl fun i _ => radialChain_apply_faceOf hR (fun k => hv _) hτ
  rw [cellBoundary_apply, Finset.sum_apply, hrhs]
  clear hrhs
  by_cases ht : t ∈ PointedCone.hull ℝ (range v)
  swap
  · -- the point `t` is outside the cone
    rw [Finset.sum_eq_zero fun i _ => ite_eq_right fun h => ht
      (Submodule.span_mono (range_comp_subset_range _ _) h)]
    refine Finset.sum_eq_zero fun ⟨σ, hσ⟩ hτσ => ite_eq_right fun h => ht (h.2 ?_)
    exact mem_signCone.2 (Finset.mem_filter.1 hτσ).2
  obtain ⟨c, hc, hct⟩ := mem_hull_range_iff.1 ht
  replace hτ : finrank ℝ (faceSubspace (coordForms R)
    (signVector (centralForms (coordForms R)) t)) = j + 1 := hτ
  -- the vector `v m` for a coefficient `c m` that is zero, or else outside the span of the cell
  have hspan : finrank ℝ (Submodule.span ℝ (range v)) = j + 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  obtain ⟨m, hm, hm0⟩ : ∃ m, v m ∉ faceSubspace (coordForms R)
      (signVector (centralForms (coordForms R)) t) ∧ ∀ i, c i = 0 → i = m := by
    by_cases h0 : ∃ m, c m = 0
    · obtain ⟨m, hm⟩ := h0
      refine ⟨m, fun h => ?_, fun i hi => eq_of_sum_smul_eq hR hv hτ hct hi hm⟩
      have h1 : t ∈ Submodule.span ℝ (v '' {m}ᶜ) := by
        rw [← hct]
        refine Submodule.sum_mem _ fun i _ => ?_
        by_cases hi : i = m
        · rw [hi, hm, zero_smul]
          exact zero_mem _
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      exact hli.notMem_span_image (s := {m}ᶜ) (x := m) (by simp)
        (faceSubspace_le_span hR ((image_subset_range _ _).trans hrv) h1 h)
    · by_contra! h1
      have h2 : Submodule.span ℝ (range v) ≤ _ := Submodule.span_le.2 (range_subset_iff.2 fun m =>
        by_contra fun h => (h1 m h).elim fun i hi => h0 ⟨i, hi.1⟩)
      have h3 := Submodule.finrank_mono h2
      omega
  have hvS : v m ∈ Submodule.span ℝ (range v) := Submodule.subset_span ⟨m, rfl⟩
  have htS : t ∈ Submodule.span ℝ (range v) := PointedCone.hull_le_span ℝ _ ht
  -- a small number `ε`, smaller than `c m` if `c m` is not zero
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, c m ≠ 0 → ε ≤ c m := by
    by_cases h : c m = 0
    · simp [h]
    · filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds ((hc m).lt_of_ne' h))] with ε hε _ using hε
  obtain ⟨ε, ⟨hne, hε⟩, hεc, hε0⟩ := ((exists_two_sides (l := coordForms R)
    (fun x hx y hy => mem_span_of_conforms hR hrv hx (hy ▸ Conforms.refl _)) htS
    (hspan.trans (by rw [hτ])) hvS hm).and (hsmall.and self_mem_nhdsWithin)).exists
  replace hε0 : 0 < ε := hε0
  have h1 := ((hε _).2 (Or.inl rfl)).2
  have h2 := ((hε _).2 (Or.inr rfl)).2
  let ρ₁ : ArrangementCell (coordForms R) (j + 1) := ⟨faceOf _ (t + ε • v m), by rw [h1, hspan]⟩
  let ρ₂ : ArrangementCell (coordForms R) (j + 1) := ⟨faceOf _ (t - ε • v m), by rw [h2, hspan]⟩
  have hsum : ∑ σ : ArrangementCell (coordForms R) (j + 1) with faceOf _ t ≤ σ.1,
      radialChain (coordForms R) v σ =
        radialChain (coordForms R) v ρ₁ + radialChain (coordForms R) v ρ₂ := by
    rw [← Finset.sum_pair fun h => hne (congrArg Subtype.val h)]
    refine (Finset.sum_subset (fun σ hσ => ?_) fun σ hσ hσ' => ?_).symm
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.1 hσ with rfl | h
      · exact ((hε _).2 (Or.inl rfl)).1
      · rw [Finset.mem_singleton.1 h]
        exact ((hε _).2 (Or.inr rfl)).1
    · refine ite_eq_right fun h => hσ' ?_
      have h3 : faceSubspace (coordForms R) σ.1.signs ≤ Submodule.span ℝ (range v) := by
        obtain ⟨s, hs⟩ := exists_faceOf_eq σ.1
        rw [← hs]
        refine faceSubspace_le_span hR hrv (PointedCone.hull_le_span ℝ _ (h.2 ?_))
        rw [← hs]
        exact mem_signCone_self s
      have h4 := (hε σ.1).1 ⟨(Finset.mem_filter.1 hσ).2,
        Submodule.eq_of_le_of_finrank_eq h3 (by rw [σ.2, hspan])⟩
      simpa [ρ₁, ρ₂, Subtype.ext_iff] using h4
  rw [hsum, radialChain_apply_faceOf hR hv, radialChain_apply_faceOf hR hv]
  have h3 : t + ε • v m ∈ PointedCone.hull ℝ (range v) := by
    rw [← hct, sum_add_smul, sum_smul_mem_hull_iff hli]
    intro i
    split_ifs <;> linarith [hc i]
  have h4 : t - ε • v m ∈ PointedCone.hull ℝ (range v) ↔ c m ≠ 0 := by
    rw [sub_eq_add_neg, ← neg_smul, ← hct, sum_add_smul, sum_smul_mem_hull_iff hli]
    constructor
    · intro h h0
      have := h m
      rw [ite_eq_left rfl, h0] at this
      linarith
    · intro h i
      split_ifs with him
      · rw [him]
        linarith [hεc h]
      · linarith [hc i]
  have h5 : ∀ i : Fin (j + 2), t ∈ PointedCone.hull ℝ (range (v ∘ i.succAbove)) ↔
      i = m ∧ c m = 0 := by
    intro i
    rw [mem_hull_succAbove_iff]
    constructor
    · rintro ⟨d, -, hd, hi⟩
      have h6 := Fintype.linearIndependent_iff.1 hli (fun i => d i - c i)
        (by simp only [sub_smul, Finset.sum_sub_distrib, hd, hct, sub_self]) i
      rw [hi, zero_sub, neg_eq_zero] at h6
      obtain rfl := hm0 i h6
      exact ⟨rfl, h6⟩
    · rintro ⟨rfl, h6⟩
      exact ⟨c, hc, hct, h6⟩
  simp only [h5, h3, h4, ite_true]
  by_cases h0 : c m = 0
  · simp [h0]
  · simp only [h0, and_false, ite_false, Finset.sum_const_zero, ne_eq, not_false_eq_true, ite_true]
    rfl

/-- **The boundary of a radial chain** (equation (6), Corollary 5.5 of arXiv:2607.19276, with `j +
1` in place of `j`, for the chains of the fan). Let `v_0, …, v_{j+1}` be elements of the finite set
`R` such that `0` is not in their convex hull. Then the boundary of their radial chain is the sum of
the radial chains of the families that are obtained by leaving out one vector. -/
theorem cellBoundary_radialChain (hR : Submodule.span ℝ R = ⊤) {v : Fin (j + 2) → V}
    (hv : ∀ i, v i ∈ R) (h0 : 0 ∉ convexHull ℝ (range v)) :
    cellBoundary (coordForms R) j (radialChain (coordForms R) v) =
      ∑ i : Fin (j + 2), radialChain (coordForms R) (v ∘ i.succAbove) := by
  by_cases hli : LinearIndependent ℝ v
  · exact cellBoundary_radialChain_of_linearIndependent hR hv hli
  · rw [radialChain_of_not_linearIndependent hli, map_zero,
      sum_radialChain_succAbove_eq_zero hR hv hli h0]

/-- The positive cone of linearly independent elements of `R` contains a cone of the fan with the
same span. -/
theorem exists_finrank_faceSubspace_eq (hR : Submodule.span ℝ R = ⊤) {n : ℕ} {v : Fin n → V}
    (hv : ∀ i, v i ∈ R) (hli : LinearIndependent ℝ v) :
    ∃ x ∈ PointedCone.hull ℝ (range v), finrank ℝ (faceSubspace (coordForms R)
      (faceOf (centralForms (coordForms R)) x).signs) = n := by
  classical
  have hspan : finrank ℝ (Submodule.span ℝ (range v)) = n := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hle : ∀ c : Fin n → ℝ, faceSubspace (coordForms R)
      (signVector (centralForms (coordForms R)) (∑ i, c i • v i)) ≤ Submodule.span ℝ (range v) :=
    fun c => faceSubspace_le_span hR (range_subset_iff.2 hv)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have key : ∀ k ≤ n, ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ k ≤ finrank ℝ (faceSubspace (coordForms R)
      (signVector (centralForms (coordForms R)) (∑ i, c i • v i))) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨0, fun _ => le_rfl, Nat.zero_le _⟩
    | succ k ih =>
      intro hk
      obtain ⟨c, hc, hkc⟩ := ih (by omega)
      rcases hkc.lt_or_eq with h | h
      · exact ⟨c, hc, h⟩
      obtain ⟨m, hm⟩ : ∃ m, v m ∉ faceSubspace (coordForms R)
          (signVector (centralForms (coordForms R)) (∑ i, c i • v i)) := by
        by_contra! h1
        have h2 := Submodule.finrank_mono (Submodule.span_le.2 (range_subset_iff.2 h1))
        omega
      obtain ⟨ε, hε, hε0⟩ := ((eventually_signVector_add_smul (coordForms R) (∑ i, c i • v i)
        (v m)).and self_mem_nhdsWithin).exists
      replace hε0 : 0 < ε := hε0
      rw [sum_add_smul] at hε
      refine ⟨fun i => c i + if i = m then ε else 0, fun i => ?_, ?_⟩
      rotate_left
      · rw [h, hε]
        refine finrank_lt_of_mem (faceSubspace_mono (conforms_comp _ _)) (u := v m)
          (fun i hi => ?_) hm
        exact signVector_eq_zero_iff.1 (comp_eq_zero_iff.1 hi).2
      · dsimp only
        split_ifs <;> linarith [hc i]
  obtain ⟨c, hc, h⟩ := key n le_rfl
  refine ⟨_, mem_hull_range_iff.2 ⟨c, hc, rfl⟩, le_antisymm ?_ h⟩
  exact (Submodule.finrank_mono (hle c)).trans hspan.le

/-- **Radial chains that are not zero**: the radial chain of elements of `R` is not zero if and only
if the elements are linearly independent. -/
theorem radialChain_ne_zero_iff (hR : Submodule.span ℝ R = ⊤) {v : Fin (j + 1) → V}
    (hv : ∀ i, v i ∈ R) : radialChain (coordForms R) v ≠ 0 ↔ LinearIndependent ℝ v := by
  classical
  refine ⟨fun h => by_contra fun h' => h (radialChain_of_not_linearIndependent h'), fun h h' => ?_⟩
  obtain ⟨x, hx, hd⟩ := exists_finrank_faceSubspace_eq hR hv h
  have h1 := congrFun h' ⟨faceOf _ x, hd⟩
  rw [radialChain_apply_faceOf hR hv, ite_eq_left hx] at h1
  exact one_ne_zero h1

/-- **The augmentation of a radial chain**: the radial chain of one vector is one cell of dimension
`0`. -/
theorem sum_radialChain (hR : Submodule.span ℝ R = ⊤) {v : Fin 1 → V} (hv : v 0 ∈ R)
    (h0 : v 0 ≠ 0) : ∑ σ, radialChain (coordForms R) v σ = 1 := by
  classical
  have hv' : ∀ i, v i ∈ R := fun i => by rwa [Subsingleton.elim i 0]
  have hli : LinearIndependent ℝ v := linearIndependent_unique_iff.2 h0
  obtain ⟨x, hx, hd⟩ := exists_finrank_faceSubspace_eq hR hv' hli
  -- the points of the cone other than `0` lie in one cell
  have key : ∀ y ∈ PointedCone.hull ℝ (range v), finrank ℝ (faceSubspace (coordForms R)
      (signVector (centralForms (coordForms R)) y)) = 1 →
      signVector (centralForms (coordForms R)) y =
        signVector (centralForms (coordForms R)) (v 0) := by
    intro y hy hy1
    obtain ⟨c, hc, rfl⟩ := mem_hull_range_iff.1 hy
    rw [Fin.sum_univ_one] at hy1 ⊢
    refine signVector_smul ((hc 0).lt_of_ne' fun h => ?_) _
    have h2 : signVector (centralForms (coordForms R)) (c 0 • v 0) = 0 :=
      funext fun i => signVector_eq_zero_iff.2 (by simp [h])
    rw [h2, faceSubspace_zero (hasTrivialKernel_coordForms hR), finrank_bot] at hy1
    omega
  rw [Finset.sum_eq_single ⟨faceOf _ x, hd⟩, radialChain_apply_faceOf hR hv', ite_eq_left hx]
  · rintro ⟨σ, hσ⟩ - hne
    obtain ⟨y, rfl⟩ := exists_faceOf_eq σ
    rw [radialChain_apply_faceOf hR hv']
    refine ite_eq_right fun hy => hne (Subtype.ext (Face.ext ?_))
    exact (key y hy hσ).trans (key x hx hd).symm
  · exact fun h => absurd (Finset.mem_univ _) h

end TopComb.CubeColorings
