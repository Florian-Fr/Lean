module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.Algebra.Module.Basic
public import TopComb.OverlapHelly.SlicedCube
public import TopComb.Prescribable.Defs
import TopComb.Prescribable.Complex
import TopComb.PLApprox.Map

/-!
# The colorful Helly theorem for fibers of maps

Let `F₀, …, F_d` be finite families of convex sets in a real topological vector space `E` such that
every choice of one member of each family has a common point, and let `f` be a continuous map from
`E` to a space `Y` of dimension at most `d`. Then some fiber of `f` meets all members of one of the
families. If `f` is a linear map to `ℝ^d`, this is the colorful Helly theorem for the images of the
sets.

* `exists_fiber_meets_family_of_continuousOn`: the theorem for a Hausdorff space `Y` whose compact
  subsets have covering dimension at most `d`, and a map that is defined on a convex set.
* `exists_fiber_meets_family`: the theorem for maps to a simplicial complex. This is Theorem 1 of
  A. F. Holmsen, A. Hubard, *Overlap-Helly theorems*, arXiv:2609.10023.
* `exists_fiber_meets_forall_of_continuousOn`, `exists_fiber_meets_forall`: the case of equal
  families, which generalizes Helly's theorem. The second statement is Corollary 2 of the paper.
* `exists_forall_mem_image_face`: Karasev's topological central point theorem as a consequence. It
  is also proved in `TopComb.Dimension.CentralPoint` in a different way.

The sets need not be compact. For the proof let `p_a` be a common point of the sets chosen by `a`.
Interpolation of the points `p_a` gives a map from a cube to `E` that sends the slice of the cube
with the number `j` in the direction `i` to the `j`-th member of the family `Fᵢ`. The theorem on
fibers that meet all slices of one direction of a cube applies to the composition with `f`.
-/

@[expose] public section

open Set Topology Finset
open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TopComb.OverlapHelly

variable {Y : Type*} [TopologicalSpace Y] {d : ℕ}
  {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E]

/-- **Interpolation.** Let `C i j` be convex sets, for `i` in a finite set and `j` in a finite set
`κ i`, such that every choice `a` of one set for every `i` has a common point. Then there are a map
`g` from a cube to `E` and numbers `t i j` such that `g x ∈ C i j` if `x i = t i j`. If the sets
are contained in a convex set `D`, the image of `g` is contained in `D`. -/
theorem exists_continuous_mem_of_eq {ι : Type*} [Finite ι] {κ : ι → Type*} [∀ i, Finite (κ i)]
    [∀ i, Nonempty (κ i)] [Nonempty ι] {C : ∀ i, κ i → Set E} (hC : ∀ i j, Convex ℝ (C i j))
    {D : Set E} (hD : Convex ℝ D) (hCD : ∀ i j, C i j ⊆ D)
    (hne : ∀ a : ∀ i, κ i, (⋂ i, C i (a i)).Nonempty) :
    ∃ (t : ∀ i, κ i → unitInterval) (g : (ι → unitInterval) → E), Continuous g ∧ (∀ x, g x ∈ D) ∧
      ∀ i j x, x i = t i j → g x ∈ C i j := by
  classical
  have := Fintype.ofFinite ι
  have := fun i => Fintype.ofFinite (κ i)
  choose p hp using hne
  have hp : ∀ a i, p a ∈ C i (a i) := fun a => mem_iInter.1 (hp a)
  have : Infinite unitInterval := (Set.Icc_infinite zero_lt_one).to_subtype
  have ht : ∀ i, ∃ t : κ i → unitInterval, Function.Injective t := fun i =>
    ⟨_, ((Infinite.natEmbedding unitInterval).injective.comp Fin.val_injective).comp
      (Fintype.equivFin (κ i)).injective⟩
  choose t ht using ht
  let u : ∀ i, κ i → unitInterval → ℝ := fun i j s => ∏ j' ∈ univ.erase j, |(s : ℝ) - t i j'|
  have hu0 : ∀ i j s, 0 ≤ u i j s := fun i j s => prod_nonneg fun _ _ => abs_nonneg _
  have huz : ∀ i {j j'}, j ≠ j' → u i j (t i j') = 0 := fun i j j' h =>
    prod_eq_zero (mem_erase.2 ⟨h.symm, mem_univ _⟩) (by simp)
  have hupos : ∀ i s, ∃ j, 0 < u i j s := fun i s => by
    by_cases h : ∃ j, s = t i j
    · obtain ⟨j, rfl⟩ := h
      refine ⟨j, prod_pos fun j' hj' => abs_pos.2 (sub_ne_zero.2 fun h => ?_)⟩
      exact (mem_erase.1 hj').1 (ht i (Subtype.ext h)).symm
    · push Not at h
      exact ⟨Classical.arbitrary _, prod_pos fun j' _ => abs_pos.2 (sub_ne_zero.2 fun h' =>
        h j' (Subtype.ext h'))⟩
  let W : (∀ i, κ i) → (ι → unitInterval) → ℝ := fun a x => ∏ i, u i (a i) (x i)
  have hW0 : ∀ a x, 0 ≤ W a x := fun a x => prod_nonneg fun i _ => hu0 _ _ _
  have hWc : ∀ a, Continuous (W a) := fun a => by fun_prop
  have hWpos : ∀ x, 0 < ∑ a, W a x := fun x => by
    choose a ha using fun i => hupos i (x i)
    exact sum_pos' (fun a _ => hW0 a x) ⟨a, mem_univ _, prod_pos fun i _ => ha i⟩
  refine ⟨t, fun x => univ.centerMass (fun a => W a x) p, ?_, fun x => ?_, fun i j x hx => ?_⟩
  · unfold Finset.centerMass
    exact ((continuous_finsetSum _ fun a _ => hWc a).inv₀ fun x => (hWpos x).ne').smul
      (continuous_finsetSum _ fun a _ => (hWc a).smul continuous_const)
  · exact hD.centerMass_mem (fun a _ => hW0 a x) (hWpos x)
      fun a _ => hCD _ _ (hp a (Classical.arbitrary ι))
  · beta_reduce
    rw [← centerMass_filter_ne_zero]
    refine (hC i j).centerMass_mem (fun a _ => hW0 a x) ?_ fun a ha => ?_
    · rw [sum_filter_ne_zero]
      exact hWpos x
    · have hai : a i = j := by
        by_contra h
        exact (mem_filter.1 ha).2 (prod_eq_zero (mem_univ i) (by rw [hx]; exact huz i h))
      exact hai ▸ hp a i

/-- **The colorful Helly theorem for fibers of maps**, for a map on a convex set. Let `Y` be a
Hausdorff space whose compact subsets have covering dimension at most `d`. Let `C i j`, for
`i = 0, …, d` and `j` in a finite set `κ i`, be convex subsets of a convex set `D` such that every
choice of one set for every `i` has a common point. For every map `f` to `Y` that is continuous on
`D` there are `i` and `y` such that the fiber of `y` meets `C i j` for all `j`. -/
theorem exists_fiber_meets_family_of_continuousOn [T2Space Y]
    (hY : ∀ K : Set Y, IsCompact K → HasCoveringDimLE K d) {κ : Fin (d + 1) → Type*}
    [∀ i, Finite (κ i)] {C : ∀ i, κ i → Set E} (hC : ∀ i j, Convex ℝ (C i j))
    (hne : ∀ a : ∀ i, κ i, (⋂ i, C i (a i)).Nonempty) {D : Set E} (hD : Convex ℝ D)
    (hCD : ∀ i j, C i j ⊆ D) {f : E → Y} (hf : ContinuousOn f D) :
    ∃ (i : Fin (d + 1)) (y : Y), ∀ j, ∃ x ∈ C i j, f x = y := by
  by_cases h : ∃ i, IsEmpty (κ i)
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, f 0, fun j => (hi.false j).elim⟩
  · push Not at h
    obtain ⟨t, g, hg, hgD, hgC⟩ := exists_continuous_mem_of_eq hC hD hCD hne
    obtain ⟨i, y, hy⟩ := exists_fiber_meets_slices_of_isCompact hY (hf.comp_continuous hg hgD)
    refine ⟨i, y, fun j => ?_⟩
    obtain ⟨x, hx, hxy⟩ := hy (t i j)
    exact ⟨g x, hgC i j x hx, hxy⟩

/-- **The colorful Helly theorem for fibers of maps** (Theorem 1 of A. F. Holmsen, A. Hubard,
arXiv:2609.10023). Let `C i j`, for `i = 0, …, d` and `j` in a finite set `κ i`, be convex sets in a
real topological vector space `E` such that every choice of one set for every `i` has a common
point. Let `L` be a simplicial complex of dimension at most `d`. For every continuous map `f` from
`E` to `|L|` there are `i` and `y` such that the fiber of `y` meets `C i j` for all `j`. -/
theorem exists_fiber_meets_family {V : Type*} {L : AbstractSimplicialComplex V}
    (hL : L.dimension ≤ d) {κ : Fin (d + 1) → Type*} [∀ i, Finite (κ i)] {C : ∀ i, κ i → Set E}
    (hC : ∀ i j, Convex ℝ (C i j)) (hne : ∀ a : ∀ i, κ i, (⋂ i, C i (a i)).Nonempty)
    {f : E → L.Realization} (hf : Continuous f) :
    ∃ (i : Fin (d + 1)) (y : L.Realization), ∀ j, ∃ x ∈ C i j, f x = y :=
  exists_fiber_meets_family_of_continuousOn (hasCoveringDimLE_of_isCompact_realization hL) hC hne
    convex_univ (fun _ _ => Set.subset_univ _) hf.continuousOn

/-- **Helly's theorem for fibers of maps**, for a map on a convex set. Let `Y` be a Hausdorff space
whose compact subsets have covering dimension at most `d`. Let `C j` be finitely many convex subsets
of a convex set `D` such that every `d + 1` or fewer of them have a common point. For every map `f`
to `Y` that is continuous on `D` some fiber of `f` meets all the sets `C j`. -/
theorem exists_fiber_meets_forall_of_continuousOn [T2Space Y]
    (hY : ∀ K : Set Y, IsCompact K → HasCoveringDimLE K d) {κ : Type*} [Finite κ]
    {C : κ → Set E} (hC : ∀ j, Convex ℝ (C j))
    (hne : ∀ s : Finset κ, s.card ≤ d + 1 → (⋂ j ∈ s, C j).Nonempty) {D : Set E}
    (hD : Convex ℝ D) (hCD : ∀ j, C j ⊆ D) {f : E → Y} (hf : ContinuousOn f D) :
    ∃ y : Y, ∀ j, ∃ x ∈ C j, f x = y := by
  classical
  obtain ⟨-, y, h⟩ := exists_fiber_meets_family_of_continuousOn (κ := fun _ : Fin (d + 1) => κ)
    hY (C := fun _ => C) (fun _ => hC) (fun a => (hne (univ.image a)
      (card_image_le.trans (by simp))).mono fun x hx => mem_iInter.2 fun i =>
        mem_iInter₂.1 hx _ (mem_image_of_mem a (mem_univ i))) hD (fun _ => hCD) hf
  exact ⟨y, h⟩

/-- **Helly's theorem for fibers of maps** (Corollary 2 of A. F. Holmsen, A. Hubard,
arXiv:2609.10023). Let `C j` be finitely many convex sets in a real topological vector space `E`
such that every `d + 1` or fewer of them have a common point. Let `L` be a simplicial complex of
dimension at most `d`. For every continuous map `f` from `E` to `|L|` some fiber of `f` meets all
the sets `C j`. -/
theorem exists_fiber_meets_forall {V : Type*} {L : AbstractSimplicialComplex V}
    (hL : L.dimension ≤ d) {κ : Type*} [Finite κ] {C : κ → Set E} (hC : ∀ j, Convex ℝ (C j))
    (hne : ∀ s : Finset κ, s.card ≤ d + 1 → (⋂ j ∈ s, C j).Nonempty) {f : E → L.Realization}
    (hf : Continuous f) : ∃ y : L.Realization, ∀ j, ∃ x ∈ C j, f x = y :=
  exists_fiber_meets_forall_of_continuousOn (hasCoveringDimLE_of_isCompact_realization hL) hC hne
    convex_univ (fun _ => Set.subset_univ _) hf.continuousOn

/-- **The topological central point theorem** of R. N. Karasev as a consequence of Helly's theorem
for fibers of maps (a remark in Section 1.2 of A. F. Holmsen, A. Hubard, arXiv:2609.10023). Let `Y`
be a Hausdorff space whose compact subsets have covering dimension at most `d`. For every continuous
map `f` from the simplex of dimension `N = (d + 1)(k - 1)` to `Y` the images of the faces of
dimension `d (k - 1)` have a common point. -/
theorem exists_forall_mem_image_face [T2Space Y]
    (hY : ∀ K : Set Y, IsCompact K → HasCoveringDimLE K d) {k N : ℕ} (hN : N = (d + 1) * (k - 1))
    {f : (Fin (N + 1) → ℝ) → Y} (hf : ContinuousOn f (Simplex N)) :
    ∃ y : Y, ∀ σ : Finset (Fin (N + 1)), σ.card = d * (k - 1) + 1 → y ∈ f '' face σ := by
  classical
  have hS : Simplex N = face univ := Set.Subset.antisymm
    (fun x hx => ⟨hx, Finset.subset_univ _⟩) (face_subset_Simplex _)
  have hne : ∀ s : Finset {σ : Finset (Fin (N + 1)) // σ.card = d * (k - 1) + 1},
      s.card ≤ d + 1 → (⋂ σ ∈ s, face σ.1).Nonempty := by
    intro s hs
    -- the complements of `d + 1` faces do not cover the vertices
    have h1 : (s.biUnion fun σ => σ.1ᶜ).card < (univ : Finset (Fin (N + 1))).card := by
      refine (card_biUnion_le_card_mul s _ (k - 1) fun σ _ => ?_).trans_lt ?_
      · rw [card_compl, σ.2, Fintype.card_fin, hN, add_mul, one_mul]
        omega
      · rw [card_univ, Fintype.card_fin]
        exact Nat.lt_succ_of_le ((Nat.mul_le_mul_right _ hs).trans_eq hN.symm)
    obtain ⟨v, -, hv⟩ := exists_mem_notMem_of_card_lt_card h1
    obtain ⟨x, hx⟩ := face_nonempty (singleton_nonempty v)
    refine ⟨x, mem_iInter₂.2 fun σ hσ => ⟨hx.1, hx.2.trans (singleton_subset_iff.2 ?_)⟩⟩
    by_contra h
    exact hv (mem_biUnion.2 ⟨σ, hσ, mem_compl.2 h⟩)
  obtain ⟨y, hy⟩ := exists_fiber_meets_forall_of_continuousOn hY
    (fun σ : {σ : Finset (Fin (N + 1)) // σ.card = d * (k - 1) + 1} => PLApprox.convex_face σ.1)
    hne (hS ▸ PLApprox.convex_face univ) (fun σ => face_subset_Simplex _) hf
  exact ⟨y, fun σ hσ => hy ⟨σ, hσ⟩⟩

end TopComb.OverlapHelly
