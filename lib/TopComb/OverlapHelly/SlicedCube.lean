module

public import PaperLib.Topology.Dimension.CoveringDimension
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
public import Mathlib.Topology.UnitInterval
import TopComb.Dimension.EpsilonMaps
import TopComb.Dimension.NerveMap
import TopComb.MetricVolume.CubeFaces
import TopComb.OverlapHelly.DominanceWeight
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact

/-!
# Fibers of maps of a cube that meet all slices of one direction

Let `f` be a continuous map from a cube of dimension `d + 1` to a Hausdorff space `Y` of covering
dimension at most `d`. Then some fiber of `f` meets all the slices `xᵢ = t` of one direction `i`.

* `exists_fiber_meets_slices_of_isCompact`: the theorem for the cube `[0, 1]^(d+1)`, where only the
  compact subsets of `Y` need to have dimension at most `d`.
* `exists_fiber_meets_slices`: the theorem for the cube `[a, b]^(d+1)`.
* `hasCoveringDimLE_of_isCompact`, `hasCoveringDimLE_of_isCompact_realization`: the assumption on
  the compact subsets holds for Hausdorff spaces of covering dimension at most `d` and for
  realizations of simplicial complexes of dimension at most `d`, which can be infinite.
* `exists_fiber_meets_integer_slices`: the theorem for maps to a simplicial complex, the cube
  `[1, n]^(d+1)` and its slices `xᵢ = j` with `j ∈ {1, …, n}`. This is Theorem 5 of A. F. Holmsen,
  A. Hubard, *Overlap-Helly theorems*, arXiv:2609.10023.

Suppose that every point `y` has a neighborhood `U` and numbers `a₀, …, a_d` such that no point `x`
with `f x ∈ U` has `xᵢ = aᵢ` for some `i`. Take a partition of unity of which at most `d + 1`
functions are nonzero at every point, and subdivide barycentrically: the sets of indices of positive
`dominanceWeight` form a chain, and there is at most one of each cardinality `i + 1 ≤ d + 1`.
The sum of the weights of the sets with `i + 1` elements, with the sign of `xᵢ - aᵢ`, is the `i`-th
coordinate of a continuous map from the cube to `ℝ^(d+1)`. This map has no zero, which contradicts
the theorem of Poincaré and Miranda.
-/

@[expose] public section

open Set Topology unitInterval
open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TopComb.OverlapHelly

variable {Y : Type*} [TopologicalSpace Y] {d : ℕ}

private theorem exists_fiber_meets_slices_aux [CompactSpace Y] [T2Space Y]
    (hY : HasCoveringDimLE Y d) {f : (Fin (d + 1) → I) → Y} (hf : Continuous f) :
    ∃ (i : Fin (d + 1)) (y : Y), ∀ t : I, ∃ x, x i = t ∧ f x = y := by
  classical
  by_contra! h
  choose a ha using h
  let U : Y → Set Y := fun z => ⋂ i, (f '' {x | x i = a i z})ᶜ
  have hUo : ∀ z, IsOpen (U z) := fun z => isOpen_iInter_of_finite fun i =>
    (((isClosed_eq (continuous_apply i) continuous_const).isCompact.image hf).isClosed).isOpen_compl
  have hzU : ∀ z, z ∈ U z := fun z => mem_iInter.2 fun i => by
    rintro ⟨x, hx, hxz⟩
    exact ha i z x hx hxz
  have hU : ∀ {z x} (i : Fin (d + 1)), f x ∈ U z → x i ≠ a i z := fun {z x} i hx h =>
    mem_iInter.1 hx i ⟨x, h, rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    fun z _ => mem_iUnion.2 ⟨z, hzU z⟩
  obtain ⟨ρ, hρ, hcard⟩ := exists_partitionOfUnity_card_finsupport_le hY (fun z : t => U z)
    (fun z => hUo z) (univ_subset_iff.1 fun y hy => by simpa using ht hy)
  have hρU : ∀ {z : t} {y : Y}, 0 < ρ z y → y ∈ U z := fun {z y} h =>
    hρ z (subset_tsupport _ h.ne')
  have hpos : ∀ y, ∃ z, 0 < ρ z y := fun y => ρ.exists_pos (mem_univ y)
  have : Nonempty t := ⟨(hpos (f 0)).choose⟩
  have hr : ∀ S : Finset t, ∃ z, S.Nonempty → z ∈ S := fun S => by
    by_cases hS : S.Nonempty
    · exact ⟨hS.choose, fun _ => hS.choose_spec⟩
    · exact ⟨Classical.arbitrary _, fun h => (hS h).elim⟩
  choose r hr using hr
  let w : Finset t → (Fin (d + 1) → I) → ℝ := fun S x => dominanceWeight (fun z => ρ z (f x)) S
  have hwc : ∀ S, Continuous (w S) := fun S => (continuous_dominanceWeight S).comp
    (continuous_pi fun z => (ρ z).continuous.comp hf)
  have hw0 : ∀ S x, 0 ≤ w S x := fun S x => dominanceWeight_nonneg _ _
  have hwz : ∀ {S : Finset t} {x} (i : Fin (d + 1)), S.Nonempty → x i = a i (r S) → w S x = 0 := by
    intro S x i hS hx
    by_contra hne
    exact hU i (hρU ((dominanceWeight_pos_iff.1 ((hw0 S x).lt_of_ne' hne)).1 _ (hr S hS))) hx
  let A : Fin (d + 1) → Finset (Finset t) := fun i => Finset.univ.filter fun S => S.card = i + 1
  have hA : ∀ {i S}, S ∈ A i → S.Nonempty := fun {i S} hS =>
    Finset.card_pos.1 ((Finset.mem_filter.1 hS).2 ▸ Nat.succ_pos _)
  let h : (Fin (d + 1) → I) → Fin (d + 1) → ℝ := fun x i =>
    ∑ S ∈ A i, if a i (r S) ≤ x i then w S x else -w S x
  have hh : Continuous h := continuous_pi fun i => continuous_finsetSum _ fun S hS =>
    (hwc S).if_le (hwc S).neg continuous_const (continuous_apply i) fun x hx => by
      rw [hwz i (hA hS) hx.symm, neg_zero]
  obtain ⟨x, hx⟩ := MetricVolume.exists_eq_of_le_on_faces (y := 0) hh
    (fun i x hx => Finset.sum_nonpos fun S hS => by
      split_ifs with h1
      · exact (hwz i (hA hS) (by rw [hx] at h1 ⊢; exact (le_antisymm h1 nonneg').symm)).le
      · exact neg_nonpos.2 (hw0 S x))
    (fun i x hx => Finset.sum_nonneg fun S _ => by
      rw [ite_eq_left (hx ▸ le_one')]
      exact hw0 S x)
  -- the set of the positive coordinates has positive weight
  let S₀ : Finset t := Finset.univ.filter fun z => 0 < ρ z (f x)
  have hS₀ : 0 < w S₀ x := dominanceWeight_support_pos (fun z => ρ.nonneg z _) fun z => by simp [S₀]
  have h1 : 0 < S₀.card := by
    obtain ⟨z, hz⟩ := hpos (f x)
    exact Finset.card_pos.2 ⟨z, by simp [S₀, hz]⟩
  have h2 : S₀.card ≤ d + 1 := (Finset.card_le_card fun z hz =>
    (ρ.mem_finsupport _).2 (Finset.mem_filter.1 hz).2.ne').trans (hcard (f x))
  let i : Fin (d + 1) := ⟨S₀.card - 1, by omega⟩
  have hi : S₀ ∈ A i := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp only [i]; omega⟩
  have h3 : h x i = if a i (r S₀) ≤ x i then w S₀ x else -w S₀ x := by
    refine Finset.sum_eq_single S₀ (fun S hS hne => ?_) fun h => (h hi).elim
    have hSx : w S x = 0 := by
      by_contra h0
      have hc : S.card = S₀.card :=
        (Finset.mem_filter.1 hS).2.trans (Finset.mem_filter.1 hi).2.symm
      rcases subset_or_subset_of_dominanceWeight_pos ((hw0 S x).lt_of_ne' h0) hS₀ with hs | hs
      · exact hne (Finset.eq_of_subset_of_card_le hs hc.ge)
      · exact hne (Finset.eq_of_subset_of_card_le hs hc.le).symm
    rw [hSx, neg_zero, ite_self]
  rw [hx, Pi.zero_apply] at h3
  split_ifs at h3 <;> linarith

/-- **Fibers that meet all slices of one direction.** Let `Y` be a Hausdorff space whose compact
subsets have covering dimension at most `d`. For every continuous map `f` from the cube
`[0, 1]^(d+1)` to `Y` there are a direction `i` and a point `y` such that the fiber of `y` meets
every slice `xᵢ = t`. -/
theorem exists_fiber_meets_slices_of_isCompact [T2Space Y]
    (hY : ∀ K : Set Y, IsCompact K → HasCoveringDimLE K d) {f : (Fin (d + 1) → I) → Y}
    (hf : Continuous f) : ∃ (i : Fin (d + 1)) (y : Y), ∀ t : I, ∃ x, x i = t ∧ f x = y := by
  have hc := isCompact_range hf
  have := isCompact_iff_compactSpace.1 hc
  obtain ⟨i, y, h⟩ := exists_fiber_meets_slices_aux (hY _ hc)
    (hf.codRestrict fun x => mem_range_self x)
  refine ⟨i, y, fun t => ?_⟩
  obtain ⟨x, hx, hxy⟩ := h t
  exact ⟨x, hx, congrArg Subtype.val hxy⟩

/-- **Fibers that meet all slices of one direction**, for the cube `[a, b]^(d+1)`. Let `Y` be a
Hausdorff space whose compact subsets have covering dimension at most `d`. For every continuous map
`f` from the cube to `Y` there are a direction `i` and a point `y` such that the fiber of `y` meets
every slice `xᵢ = t`. -/
theorem exists_fiber_meets_slices [T2Space Y]
    (hY : ∀ K : Set Y, IsCompact K → HasCoveringDimLE K d) {a b : ℝ} (hab : a ≤ b)
    {f : (Fin (d + 1) → Icc a b) → Y} (hf : Continuous f) :
    ∃ (i : Fin (d + 1)) (y : Y), ∀ t : Icc a b, ∃ x, x i = t ∧ f x = y := by
  let φ : I → Icc a b := fun s => ⟨a + s * (b - a), by
    have h1 := s.2.1
    have h2 := s.2.2
    constructor <;> nlinarith⟩
  have hφ : Continuous φ := by fun_prop
  have hsurj : Function.Surjective φ := by
    intro t
    rcases hab.eq_or_lt with rfl | hlt
    · exact ⟨0, Subtype.ext (le_antisymm (by simpa [φ] using t.2.1) (by simpa [φ] using t.2.2))⟩
    · have hb : 0 < b - a := sub_pos.2 hlt
      refine ⟨⟨(t - a) / (b - a), div_nonneg (sub_nonneg.2 t.2.1) hb.le,
        (div_le_one hb).2 (sub_le_sub_right t.2.2 a)⟩, Subtype.ext ?_⟩
      simp only [φ]
      field_simp
      ring
  obtain ⟨i, y, h⟩ := exists_fiber_meets_slices_of_isCompact hY
    (f := fun x => f fun j => φ (x j)) (by fun_prop)
  refine ⟨i, y, fun t => ?_⟩
  obtain ⟨s, rfl⟩ := hsurj t
  obtain ⟨x, rfl, hy⟩ := h s
  exact ⟨_, rfl, hy⟩

/-- Compact subsets of a Hausdorff space of covering dimension at most `d` have covering dimension
at most `d`. -/
theorem hasCoveringDimLE_of_isCompact [T2Space Y] (hY : HasCoveringDimLE Y d) (K : Set Y)
    (hK : IsCompact K) : HasCoveringDimLE K d :=
  hK.isClosed.isClosedEmbedding_subtypeVal.hasCoveringDimLE hY

/-- Compact subsets of the realization of a simplicial complex of dimension at most `d` have
covering dimension at most `d`. The complex can be infinite. -/
theorem hasCoveringDimLE_of_isCompact_realization {V : Type*} {L : AbstractSimplicialComplex V}
    (hL : L.dimension ≤ d) (K : Set L.Realization) (hK : IsCompact K) : HasCoveringDimLE K d := by
  classical
  obtain ⟨A, hA⟩ := exists_finset_support_subset_of_isCompact hK
  have := isCompact_iff_compactSpace.1 hK
  let g : K → A → ℝ := fun x v => x.1.1 v
  have hg : Continuous g := continuous_pi fun v =>
    (continuous_apply v.1).comp ((continuous_realization_coe L).comp continuous_subtype_val)
  have hinj : Function.Injective g := by
    refine fun x y hxy => Subtype.ext (Subtype.ext (Finsupp.ext fun v => ?_))
    by_cases hv : v ∈ A
    · exact congrFun hxy ⟨v, hv⟩
    · rw [Finsupp.notMem_support_iff.1 fun h => hv (hA _ x.2 h),
        Finsupp.notMem_support_iff.1 fun h => hv (hA _ y.2 h)]
  let T : Set (Finset (A → ℝ)) :=
    (fun s : Finset A => s.image fun v => Pi.single v 1) '' {s | s.card ≤ d + 1}
  have hd : HasCoveringDimLE (range g) d := by
    refine hasCoveringDimLE_simplices (T := T) ((Set.toFinite _).image _) ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact Finset.card_image_le.trans hs
    · rintro _ ⟨x, rfl⟩
      have h1 := dimension_le_iff.mp hL _ (support_mem L x.1)
      have h2 : x.1.1.support.card - 1 ≤ d := by exact_mod_cast h1
      refine mem_iUnion₂.mpr ⟨_, ⟨Finset.univ.filter fun v : A => x.1.1 v ≠ 0, ?_, rfl⟩, ?_⟩
      · refine (Finset.card_le_card_of_injOn (t := x.1.1.support) Subtype.val (fun v hv => ?_)
          Subtype.val_injective.injOn).trans (by omega)
        exact Finsupp.mem_support_iff.2 (Finset.mem_filter.1 hv).2
      · have h3 : g x = ∑ v ∈ Finset.univ.filter fun v : A => x.1.1 v ≠ 0,
            x.1.1 v • (Pi.single v 1 : A → ℝ) := by
          funext w
          by_cases hw : x.1.1 w = 0 <;>
          simp [Finset.sum_apply, Pi.single_apply, g, hw]
        rw [h3]
        refine (convex_convexHull ℝ _).sum_mem (fun v _ => Realization.nonneg L x.1 v) ?_
          fun v hv => subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv))
        rw [← Realization.sum_eq_one L x.1, Finsupp.sum_of_support_subset _ (hA _ x.2) _ (by simp),
          Finset.sum_filter_ne_zero, Finset.sum_coe_sort A fun v => x.1.1 v]
  exact (hg.isClosedEmbedding hinj).isEmbedding.codRestrict (range g) (fun x => mem_range_self x)
    |>.hasCoveringDimLE hd

/-- **The overlap theorem for the sliced cube** (Theorem 5 of A. F. Holmsen, A. Hubard,
arXiv:2609.10023). Let `L` be a simplicial complex of dimension at most `d`, and let `n ≥ 1`. For
every continuous map `f` from the cube `[1, n]^(d+1)` to `|L|` there are a direction `i` and a point
`y` such that the fiber of `y` meets the slices `xᵢ = j` for `j = 1, …, n`. -/
theorem exists_fiber_meets_integer_slices {V : Type*} {L : AbstractSimplicialComplex V}
    (hL : L.dimension ≤ d) {n : ℕ} (hn : 1 ≤ n) {f : (Fin (d + 1) → Icc (1 : ℝ) n) → L.Realization}
    (hf : Continuous f) : ∃ (i : Fin (d + 1)) (y : L.Realization),
      ∀ j ∈ Finset.Icc 1 n, ∃ x, (x i : ℝ) = j ∧ f x = y := by
  obtain ⟨i, y, h⟩ := exists_fiber_meets_slices (hasCoveringDimLE_of_isCompact_realization hL)
    (by exact_mod_cast hn) hf
  refine ⟨i, y, fun j hj => ?_⟩
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
  obtain ⟨x, hx, hy⟩ := h ⟨j, by exact_mod_cast h1, by exact_mod_cast h2⟩
  exact ⟨x, congrArg Subtype.val hx, hy⟩

end TopComb.OverlapHelly
