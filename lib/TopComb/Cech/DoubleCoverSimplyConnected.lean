module

public import TopComb.Cech.DoubleCoverTrivial
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Double covers of simply connected spaces and of complements of subspaces

* `Cech.IsSheetData.bundleCore`: the double cover described by sheet data on `X`, as a fibre
  bundle with fibre `ZMod 2`; its continuous sections are the sections of the sheet data.
* `Cech.trivialDoubleCoversOn_univ_of_simplyConnected`: a simply connected, locally path-connected
  space has no nontrivial double covers (the identity lifts to the cover).
* `Cech.trivialDoubleCoversOn_of_starConvex`: open star-shaped subsets of real normed spaces.
* `Cech.trivialDoubleCoversOn_compl_submodule`: the complement of a subspace of codimension at
  least `3` in a finite-dimensional real normed space.
-/

open Set Filter Topology Module

namespace TopComb.Cech

section SimplyConnected

variable {X : Type*} [TopologicalSpace X] {t : X → X → ZMod 2}

/-- The points near which the sheets through `x` and through nearby points differ by
constants. -/
def sheetDomain (t : X → X → ZMod 2) (x : X) : Set X :=
  interior {y | ∀ᶠ z in 𝓝 y, t x z - t y z = t x y - t y y}

theorem IsSheetData.mem_sheetDomain (ht : IsSheetData univ t) (x : X) : x ∈ sheetDomain t x :=
  mem_interior_iff_mem_nhds.2 (ht x (mem_univ x))

/-- **The double cover of sheet data**: the fibre bundle over `X` with fibre `ZMod 2` whose
coordinate change from the sheets at `i` to the sheets at `j` is the difference `t i x - t j x`. -/
def IsSheetData.bundleCore (ht : IsSheetData univ t) : FiberBundleCore X X (ZMod 2) where
  baseSet := sheetDomain t
  isOpen_baseSet _ := isOpen_interior
  indexAt := id
  mem_baseSet_at := ht.mem_sheetDomain
  coordChange i j x v := v + (t i x - t j x)
  coordChange_self i x _ v := by rw [sub_self, add_zero]
  continuousOn_coordChange i j := by
    rintro ⟨x, v⟩ ⟨⟨hi, hj⟩, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hi' : ∀ᶠ y in 𝓝 x, t i y - t x y = t i x - t x x :=
      interior_subset (s := {y | ∀ᶠ z in 𝓝 y, t i z - t y z = t i y - t y y}) hi
    have hj' : ∀ᶠ y in 𝓝 x, t j y - t x y = t j x - t x x :=
      interior_subset (s := {y | ∀ᶠ z in 𝓝 y, t j z - t y z = t j y - t y y}) hj
    have h : ∀ᶠ y in 𝓝 x, t i y - t j y = t i x - t j x := by
      filter_upwards [hi', hj'] with y h1 h2
      linear_combination h1 - h2
    have hv : ∀ᶠ w in 𝓝 v, w = v := by rw [nhds_discrete]; exact rfl
    rw [ContinuousAt, nhds_discrete (ZMod 2), tendsto_pure, nhds_prod_eq]
    filter_upwards [h.prod_mk hv] with p hp
    rw [hp.1, hp.2]
  coordChange_comp i j k x _ v := by ring

/-- **Simply connected spaces have no nontrivial double covers.** -/
theorem trivialDoubleCoversOn_univ_of_simplyConnected (X : Type*) [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] :
    TrivialDoubleCoversOn (univ : Set X) := by
  intro t ht
  let Z := ht.bundleCore
  have hcov : IsCoveringMap (Bundle.TotalSpace.proj : Bundle.TotalSpace (ZMod 2) Z.Fiber → X) :=
    FiberBundle.isCoveringMap
  let x₀ : X := Classical.arbitrary X
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id X) x₀
    (⟨x₀, (0 : ZMod 2)⟩ : Bundle.TotalSpace (ZMod 2) Z.Fiber) rfl
  have hF' : ∀ x, (F x).proj = x := fun x => congrFun hF x
  let f : X → ZMod 2 := fun x => (F x).snd
  refine ⟨fun x => f x - t x x, fun x _ => ?_⟩
  have hc : ContinuousAt (fun y => (Z.localTriv x (F y)).2) x := by
    refine continuousAt_snd.comp (ContinuousAt.comp ?_ F.continuous.continuousAt)
    refine (Z.localTriv x).continuousAt ?_
    rw [FiberBundleCore.mem_localTriv_source, hF']
    exact ht.mem_sheetDomain x
  rw [ContinuousAt, nhds_discrete (ZMod 2), tendsto_pure] at hc
  have key : ∀ y, (Z.localTriv x (F y)).2 = f y + (t y y - t x y) := fun y => by
    rw [FiberBundleCore.localTriv_apply]
    change f y + (t (F y).proj (F y).proj - t x (F y).proj) = _
    rw [hF' y]
  filter_upwards [hc] with y hy
  rw [key, key] at hy
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination hy + (t x y - t y y) * h2

end SimplyConnected

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Open star-shaped sets have no nontrivial double covers.** -/
theorem trivialDoubleCoversOn_of_starConvex {S : Set E} (hS : IsOpen S) {x : E} (hx : x ∈ S)
    (h : StarConvex ℝ x S) : TrivialDoubleCoversOn S := by
  have := h.contractibleSpace ⟨x, hx⟩
  have : LocallyPathConnectedSpace E := inferInstance
  have := hS.locallyPathConnectedSpace
  have h1 := (trivialDoubleCoversOn_univ_of_simplyConnected S).image hS.isOpenEmbedding_subtypeVal
  rwa [image_univ, Subtype.range_coe] at h1

/-- **Complements of subspaces of codimension at least three have no nontrivial double covers**:
for `u ∉ S`, the complement of `S` is the union of the complements of the closed half-spaces
`S + ℝ≥0 u` and `S - ℝ≥0 u`, which are star-shaped, and their intersection is the complement of
`S + ℝ u`, which is connected. -/
theorem trivialDoubleCoversOn_compl_submodule [FiniteDimensional ℝ E] {S : Submodule ℝ E}
    (hS : finrank ℝ S + 3 ≤
    finrank ℝ E) :
    TrivialDoubleCoversOn ((S : Set E)ᶜ) := by
  obtain ⟨u, hu⟩ : ∃ u, u ∉ S := by
    by_contra h
    push Not at h
    have : S = ⊤ := eq_top_iff.2 fun x _ => h x
    rw [this, finrank_top] at hS
    omega
  obtain ⟨f₀, hf₀, hSf⟩ := S.exists_le_ker_of_notMem hu
  let f : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ((f₀ u)⁻¹ • f₀)
  have hfu : f u = 1 := by
    change (f₀ u)⁻¹ • f₀ u = 1
    rw [smul_eq_mul, inv_mul_cancel₀ hf₀]
  have hfS : ∀ s ∈ S, f s = 0 := fun s hs => by
    change (f₀ u)⁻¹ • f₀ s = 0
    rw [LinearMap.mem_ker.1 (hSf hs), smul_zero]
  set T := S ⊔ Submodule.span ℝ {u}
  have huT : u ∈ T := Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
  have hTS : ∀ x ∈ T, f x = 0 → x ∈ S := fun x hx hfx => by
    obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [map_add, hfS s hs, map_smul, hfu, zero_add, smul_eq_mul, mul_one] at hfx
    rwa [hfx, zero_smul, add_zero]
  have hTo : IsOpen ((T : Set E)ᶜ) := T.isClosed_of_finiteDimensional.isOpen_compl
  have hTf : ∀ ε : ℝ, IsOpen ((T : Set E)ᶜ ∪ {x | 0 < ε * f x}) := fun ε =>
    hTo.union (isOpen_lt continuous_const (continuous_const.mul f.continuous))
  -- complements of closed half-spaces of `T` are star-shaped
  have half : ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      TrivialDoubleCoversOn ((T : Set E)ᶜ ∪ {x | 0 < ε * f x}) := by
    intro ε hε
    have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hfε : ε * f (ε • u) = 1 := by rw [map_smul, hfu, smul_eq_mul, mul_one, hεε]
    refine trivialDoubleCoversOn_of_starConvex (x := ε • u)
      (hTf ε) (Or.inr (by rw [mem_ofPred_eq, hfε]; exact one_pos)) ?_
    rintro x (hx | hx) a b ha hb hab
    · rcases hb.eq_or_lt with rfl | hb
      · right
        rw [add_zero] at hab
        rw [hab, zero_smul, add_zero, one_smul, mem_ofPred_eq, hfε]
        exact one_pos
      · left
        intro h
        refine hx ?_
        have h1 : b • x ∈ T := by
          have := T.sub_mem h (T.smul_mem a (T.smul_mem ε huT))
          rwa [add_sub_cancel_left] at this
        have := T.smul_mem b⁻¹ h1
        rwa [smul_smul, inv_mul_cancel₀ hb.ne', one_smul] at this
    · right
      have h1 : ε * f (a • ε • u + b • x) = a + b * (ε * f x) := by
        rw [map_add, map_smul f a, map_smul f b, smul_eq_mul, smul_eq_mul]
        linear_combination a * hfε
      rw [mem_ofPred_eq, h1]
      rcases ha.eq_or_lt with rfl | ha
      · rw [zero_add] at hab
        rw [hab, zero_add, one_mul]
        exact hx
      · exact add_pos_of_pos_of_nonneg ha (mul_nonneg hb (le_of_lt hx))
  have hU := TrivialDoubleCoversOn.union (hTf 1) (hTf (-1)) ?_ (half 1 (Or.inl rfl))
    (half (-1) (Or.inr rfl))
  · convert hU using 1
    ext x
    simp only [mem_compl_iff, SetLike.mem_coe, one_mul, neg_mul, Left.neg_pos_iff, mem_union,
      mem_ofPred_eq]
    constructor
    · intro hx
      by_cases hxT : x ∈ T
      · rcases lt_trichotomy (f x) 0 with h | h | h
        · exact Or.inr (Or.inr h)
        · exact absurd (hTS x hxT h) hx
        · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl hxT)
    · rintro ((h | h) | (h | h)) hx
      · exact h (Submodule.mem_sup_left hx)
      · rw [hfS x hx] at h; exact lt_irrefl _ h
      · exact h (Submodule.mem_sup_left hx)
      · rw [hfS x hx] at h; exact lt_irrefl _ h
  · have h1 : ((T : Set E)ᶜ ∪ {x | 0 < 1 * f x}) ∩ ((T : Set E)ᶜ ∪ {x | 0 < -1 * f x}) =
        (T : Set E)ᶜ := by
      rw [← union_inter_distrib_left, union_eq_left]
      rintro x ⟨h1, h2⟩
      rw [mem_ofPred_eq] at h1 h2
      linarith
    rw [h1]
    refine (isConnected_compl_of_one_lt_codim ?_).isPreconnected
    rw [← finrank_eq_rank]
    have h2 := T.finrank_quotient_add_finrank
    have h3 : finrank ℝ T ≤ finrank ℝ S + 1 :=
      (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
        (Nat.add_le_add_left (by simpa using finrank_span_le_card (R := ℝ) ({u} : Set E)) _)
    exact_mod_cast (by omega : 1 < finrank ℝ (E ⧸ T))

end Normed

end TopComb.Cech
