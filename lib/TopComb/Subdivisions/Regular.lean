module

public import TopComb.Subdivisions.Basic

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Regular subdivisions

Let `a : ι → E` be a finite point configuration and `h : ι → ℝ` a vector of heights. The lower faces
of the lifted points `(a i, h i)` are given by the affine functions `ℓ` with `ℓ (a i) ≤ h i` for all
`i`; the corresponding cell is the set of the labels `i` with `ℓ (a i) = h i`.

* `regularSubdivision a h`: these cells form a polyhedral subdivision of the configuration.
* `lowerHull a h x`: the least height `∑ w i * h i` of a convex combination of the lifted points
  above the point `x`. `cost_eq_lowerHull_iff`: a convex combination has the least height if and
  only if its points lie in a cell of the regular subdivision.
* `le_regularSubdivision_iff`: a subdivision refines the regular subdivision for `h` if and only if
  `h` and the lower hull agree on every cell.
* `lowerHull_add_eq_iff`: the lower hull is superadditive in the heights, with equality if and only
  if the regular subdivision of the sum refines both regular subdivisions.
* `eventually_regularSubdivision_le`: heights close to `h` give refinements.
* `dense_isTriangulation`: generic heights give triangulations.
* `exists_isTriangulation_le_regularSubdivision`: **every regular subdivision has a refinement that
  is a regular triangulation**.
* `Subdivision.refineBy`, `Subdivision.exists_isTriangulation_le`, `Subdivision.isMin_iff`: every
  subdivision has a refinement that is a triangulation, and the triangulations are the minimal
  subdivisions.

## References

* J. De Loera, J. Rambau, F. Santos, *Triangulations. Structures for algorithms and applications*.
* I. Gelfand, M. Kapranov, A. Zelevinsky, *Discriminants, resultants and multidimensional
  determinants*.
-/

@[expose] public section

open Finset Topology
open Set (range mem_image_of_mem)

namespace TopComb.Subdivisions

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a : ι → E} {w w' h k : ι → ℝ} {x : E} {C D F : Finset ι}

theorem exists_isRep_tight_cell (h : ι → ℝ) (hx : x ∈ convexHull ℝ (a '' (C : Set ι))) :
    ∃ (ℓ : E →ᵃ[ℝ] ℝ) (w : ι → ℝ), (∀ i ∈ C, ℓ (a i) ≤ h i) ∧ IsRep a w x ∧
      ∀ i, w i ≠ 0 → i ∈ C ∧ ℓ (a i) = h i := by
  classical
  obtain ⟨w₀, hw₀, hC⟩ := mem_convexHull_image_iff.1 hx
  have hx' : x ∈ convexHull ℝ (range fun i : C => a i) := by
    have : range (fun i : C => a i) = a '' (C : Set ι) := by ext; simp
    rwa [this]
  obtain ⟨ℓ, w, hℓ, hw, hwℓ⟩ := exists_isRep_tight (fun i : C => h i) hx'
  let W : ι → ℝ := fun i => if h : i ∈ C then w ⟨i, h⟩ else 0
  have hW (i : C) : W i = w i := by simp [W]
  have hW0 : ∀ i ∉ C, W i = 0 := fun i hi => by simp [W, hi]
  refine ⟨ℓ, W, fun i hi => hℓ ⟨i, hi⟩, ⟨fun i => ?_, ?_, ?_⟩, fun i hi => ?_⟩
  · by_cases hi : i ∈ C
    · exact (hw.nonneg ⟨i, hi⟩).trans_eq (hW ⟨i, hi⟩).symm
    · rw [hW0 i hi]
  · rw [← sum_attach_cell W hW0, ← hw.sum_eq]
    exact sum_congr rfl fun i _ => hW i
  · rw [← sum_attach_cell (fun i => W i • a i) fun i hi => by simp [hW0 i hi], ← hw.sum_smul]
    exact sum_congr rfl fun i _ => by rw [hW i]
  · by_cases hiC : i ∈ C
    · exact ⟨hiC, hwℓ ⟨i, hiC⟩ (by rwa [← hW ⟨i, hiC⟩])⟩
    · exact (hi (hW0 i hiC)).elim

/-- Small multiples of an affine function can be subtracted from an affine function below the
heights; the contact set becomes a face. -/
private theorem exists_tilt {ℓ : E →ᵃ[ℝ] ℝ} (hℓ : ∀ i ∈ C, ℓ (a i) ≤ h i)
    (hD : ∀ i, i ∈ D ↔ i ∈ C ∧ ℓ (a i) = h i) (hF : IsCellFace a D F) :
    ∃ m : E →ᵃ[ℝ] ℝ, (∀ i ∈ C, m (a i) ≤ h i) ∧ ∀ i, i ∈ F ↔ i ∈ C ∧ m (a i) = h i := by
  obtain ⟨m, hm, hmF⟩ := hF
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ℓ (a i) < h i → ℓ (a i) - ε * m (a i) < h i := by
    refine nhdsWithin_le_nhds (Filter.eventually_all.2 fun i => ?_)
    by_cases hi : ℓ (a i) < h i
    · have hc : ContinuousAt (fun ε : ℝ => ℓ (a i) - ε * m (a i)) 0 := by fun_prop
      filter_upwards [hc.eventually_lt_const (by simpa using hi)] with ε hε _ using hε
    · exact Filter.Eventually.of_forall fun ε h' => (hi h').elim
  obtain ⟨ε, hε, hε0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε0
  have hval (i : ι) : (ℓ - ε • m) (a i) = ℓ (a i) - ε * m (a i) := rfl
  refine ⟨ℓ - ε • m, fun i hi => ?_, fun i => ?_⟩
  · rw [hval]
    rcases (hℓ i hi).lt_or_eq with h' | h'
    · exact (hε i h').le
    · have := mul_nonneg hε0.le (hm i ((hD i).2 ⟨hi, h'⟩))
      linarith
  · rw [hval, hmF, hD]
    constructor
    · rintro ⟨⟨hi, h1⟩, h2⟩
      exact ⟨hi, by rw [h1, h2]; ring⟩
    · rintro ⟨hi, h1⟩
      rcases (hℓ i hi).lt_or_eq with h' | h'
      · exact ((hε i h').ne h1).elim
      · refine ⟨⟨hi, h'⟩, ?_⟩
        rw [h'] at h1
        have : ε * m (a i) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hε0.ne'

variable [FiniteDimensional ℝ E]

/-- **The regular subdivision** of a point configuration for the heights `h`: the cells are the
nonempty contact sets of the affine functions below the heights, the lower faces of the lifted
configuration. -/
def regularSubdivision (a : ι → E) (h : ι → ℝ) : Subdivision a where
  cells := {C | C.Nonempty ∧ ∃ ℓ : E →ᵃ[ℝ] ℝ, (∀ i, ℓ (a i) ≤ h i) ∧ ∀ i, i ∈ C ↔ ℓ (a i) = h i}
  nonempty hC := hC.1
  mem_of_isCellFace := by
    rintro C F ⟨-, ℓ, hℓ, hC⟩ hF hne
    obtain ⟨m, hm, hmF⟩ := exists_tilt (C := univ) (fun i _ => hℓ i) (by simpa using hC) hF
    exact ⟨hne, m, fun i => hm i (mem_univ i), by simpa using hmF⟩
  exists_mem := by
    classical
    intro x hx
    obtain ⟨ℓ, w, hℓ, hw, hwℓ⟩ := exists_isRep_tight h hx
    obtain ⟨i, hi⟩ := hw.exists_ne_zero
    exact ⟨({i | ℓ (a i) = h i} : Finset ι), ⟨⟨i, by simpa using hwℓ i hi⟩, ℓ, hℓ, by simp⟩,
      mem_convexHull_image_iff.2 ⟨w, hw, by simpa using hwℓ⟩⟩
  disjoint := by
    have key {C D : Finset ι} {ℓ m : E →ᵃ[ℝ] ℝ} (hℓ : ∀ i, ℓ (a i) ≤ h i)
        (hC : ∀ i, i ∈ C ↔ ℓ (a i) = h i) (hm : ∀ i, m (a i) ≤ h i)
        (hD : ∀ i, i ∈ D ↔ m (a i) = h i) {x : E} {w w' : ι → ℝ} (hw : IsRep a w x)
        (hwC : ∀ i, w i ≠ 0 ↔ i ∈ C) (hw' : IsRep a w' x) (hwD : ∀ i, w' i ≠ 0 ↔ i ∈ D) :
        C ⊆ D := by
      intro i hi
      have h1 := (hw.cost_eq_iff fun i _ => hℓ i).2 fun i hi => (hC i).1 ((hwC i).1 hi)
      have h2 := (hw'.cost_eq_iff fun i _ => hm i).2 fun i hi => (hD i).1 ((hwD i).1 hi)
      have h3 := hw'.le_cost (h := h) (ℓ := ℓ) fun i _ => hℓ i
      have h4 := hw.le_cost (h := h) (ℓ := m) fun i _ => hm i
      exact (hD i).2 ((hw.cost_eq_iff fun i _ => hm i).1 (by linarith) i ((hwC i).2 hi))
    rintro C D ⟨-, ℓ, hℓ, hC⟩ ⟨-, m, hm, hD⟩ hne
    refine Set.disjoint_left.2 fun x hx hx' => hne ?_
    obtain ⟨w, hw, hwC⟩ := mem_intrinsicInterior_convexHull_iff.1 hx
    obtain ⟨w', hw', hwD⟩ := mem_intrinsicInterior_convexHull_iff.1 hx'
    exact (key hℓ hC hm hD hw hwC hw' hwD).antisymm (key hm hD hℓ hC hw' hwD hw hwC)

theorem mem_regularSubdivision_iff : C ∈ (regularSubdivision a h).cells ↔
    C.Nonempty ∧ ∃ ℓ : E →ᵃ[ℝ] ℝ, (∀ i, ℓ (a i) ≤ h i) ∧ ∀ i, i ∈ C ↔ ℓ (a i) = h i := Iff.rfl

/-- A subdivision is regular if it is the regular subdivision for some heights. -/
def Subdivision.IsRegular (S : Subdivision a) : Prop := ∃ h, regularSubdivision a h = S

theorem isRegular_regularSubdivision (a : ι → E) (h : ι → ℝ) :
    (regularSubdivision a h).IsRegular := ⟨h, rfl⟩

/-! ### The lower hull -/

/-- The lower hull of the lifted configuration: the least height of a convex combination above `x`.
-/
noncomputable def lowerHull (a : ι → E) (h : ι → ℝ) (x : E) : ℝ :=
  sInf ((fun w => ∑ i, w i * h i) '' {w | IsRep a w x})

omit [FiniteDimensional ℝ E] in
theorem lowerHull_eq_of_tight (hw : IsRep a w x) {ℓ : E →ᵃ[ℝ] ℝ} (hℓ : ∀ i, ℓ (a i) ≤ h i)
    (hwℓ : ∀ i, w i ≠ 0 → ℓ (a i) = h i) : lowerHull a h x = ℓ x := by
  refine IsLeast.csInf_eq ⟨⟨w, hw, (hw.cost_eq_iff fun i _ => hℓ i).2 hwℓ⟩, ?_⟩
  rintro _ ⟨w', hw', rfl⟩
  exact hw'.le_cost fun i _ => hℓ i

omit [FiniteDimensional ℝ E] in
theorem lowerHull_le (hw : IsRep a w x) : lowerHull a h x ≤ ∑ i, w i * h i := by
  obtain ⟨ℓ, v, hℓ, hv, hvℓ⟩ := exists_isRep_tight h (mem_convexHull_range_iff.2 ⟨w, hw⟩)
  rw [lowerHull_eq_of_tight hv hℓ hvℓ]
  exact hw.le_cost fun i _ => hℓ i

omit [FiniteDimensional ℝ E] in
/-- An affine function below the heights lies below the lower hull. -/
theorem le_lowerHull (hx : x ∈ convexHull ℝ (range a)) {ℓ : E →ᵃ[ℝ] ℝ} (hℓ : ∀ i, ℓ (a i) ≤ h i) :
    ℓ x ≤ lowerHull a h x := by
  obtain ⟨m, v, hm, hv, hvm⟩ := exists_isRep_tight h hx
  rw [lowerHull_eq_of_tight hv hm hvm, ← (hv.cost_eq_iff fun i _ => hm i).2 hvm]
  exact hv.le_cost fun i _ => hℓ i

/-- **A convex combination of the lifted points has the least height if and only if its points lie
in a cell of the regular subdivision.** -/
theorem cost_eq_lowerHull_iff (hw : IsRep a w x) :
    ∑ i, w i * h i = lowerHull a h x ↔
      ∃ C ∈ (regularSubdivision a h).cells, ∀ i, w i ≠ 0 → i ∈ C := by
  classical
  constructor
  · intro H
    obtain ⟨ℓ, v, hℓ, hv, hvℓ⟩ := exists_isRep_tight h (mem_convexHull_range_iff.2 ⟨w, hw⟩)
    rw [lowerHull_eq_of_tight hv hℓ hvℓ] at H
    have hwℓ := (hw.cost_eq_iff fun i _ => hℓ i).1 H
    obtain ⟨i, hi⟩ := hw.exists_ne_zero
    exact ⟨({i | ℓ (a i) = h i} : Finset ι), ⟨⟨i, by simpa using hwℓ i hi⟩, ℓ, hℓ, by simp⟩,
      by simpa using hwℓ⟩
  · rintro ⟨C, ⟨-, ℓ, hℓ, hC⟩, hwC⟩
    have hwℓ : ∀ i, w i ≠ 0 → ℓ (a i) = h i := fun i hi => (hC i).1 (hwC i hi)
    rw [lowerHull_eq_of_tight hw hℓ hwℓ, (hw.cost_eq_iff fun i _ => hℓ i).2 hwℓ]

/-- A subdivision refines the regular subdivision for the heights `h` if and only if on every cell
the convex combinations of the heights are the lower hull. -/
theorem le_regularSubdivision_iff {S : Subdivision a} : S ≤ regularSubdivision a h ↔
    ∀ C ∈ S.cells, ∀ x w, IsRep a w x → (∀ i, w i ≠ 0 → i ∈ C) →
      ∑ i, w i * h i = lowerHull a h x := by
  constructor
  · intro H C hC x w hw hwC
    obtain ⟨D, hD, hCD⟩ := H C hC
    exact (cost_eq_lowerHull_iff hw).2 ⟨D, hD, fun i hi => hCD (hwC i hi)⟩
  · intro H C hC
    obtain ⟨x, w, hw, hwC⟩ := exists_isRep_pos a (S.nonempty hC)
    obtain ⟨D, hD, hwD⟩ := (cost_eq_lowerHull_iff hw).1 (H C hC x w hw fun i => (hwC i).1)
    exact ⟨D, hD, fun i hi => hwD i ((hwC i).2 hi)⟩

theorem lowerHull_add_le (hx : x ∈ convexHull ℝ (range a)) :
    lowerHull a h x + lowerHull a k x ≤ lowerHull a (h + k) x := by
  obtain ⟨C, hC, w, hw, hwC⟩ := (regularSubdivision a (h + k)).exists_isRep hx
  rw [← (cost_eq_lowerHull_iff hw).2 ⟨C, hC, hwC⟩]
  simp only [Pi.add_apply, mul_add, sum_add_distrib]
  exact add_le_add (lowerHull_le hw) (lowerHull_le hw)

/-- **The lower hull is additive if and only if there is a common refinement**: the regular
subdivision of the sum of the heights refines both regular subdivisions. -/
theorem lowerHull_add_eq_iff :
    (∀ x ∈ convexHull ℝ (range a), lowerHull a (h + k) x = lowerHull a h x + lowerHull a k x) ↔
      regularSubdivision a (h + k) ≤ regularSubdivision a h ∧
        regularSubdivision a (h + k) ≤ regularSubdivision a k := by
  have hadd (w : ι → ℝ) : ∑ i, w i * (h + k) i = ∑ i, w i * h i + ∑ i, w i * k i := by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  constructor
  · intro H
    rw [le_regularSubdivision_iff, le_regularSubdivision_iff, ← forall₂_and]
    intro C hC
    refine ⟨fun x w hw hwC => ?_, fun x w hw hwC => ?_⟩ <;>
    · have h1 := (cost_eq_lowerHull_iff hw).2 ⟨C, hC, hwC⟩
      rw [H x (mem_convexHull_range_iff.2 ⟨w, hw⟩), hadd] at h1
      have h2 := lowerHull_le (h := h) hw
      have h3 := lowerHull_le (h := k) hw
      linarith
  · rintro ⟨h1, h2⟩ x hx
    obtain ⟨C, hC, w, hw, hwC⟩ := (regularSubdivision a (h + k)).exists_isRep hx
    rw [← (cost_eq_lowerHull_iff hw).2 ⟨C, hC, hwC⟩, hadd,
      le_regularSubdivision_iff.1 h1 C hC x w hw hwC, le_regularSubdivision_iff.1 h2 C hC x w hw hwC]

/-- Multiplication of the heights by a positive number and addition of an affine function do not
change the regular subdivision. -/
theorem regularSubdivision_smul_add {c : ℝ} (hc : 0 < c) (h : ι → ℝ) (m : E →ᵃ[ℝ] ℝ) :
    regularSubdivision a (fun i => c * h i + m (a i)) = regularSubdivision a h := by
  ext C
  rw [mem_regularSubdivision_iff, mem_regularSubdivision_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨ℓ, hℓ, hC⟩
    have hval (i : ι) : (c⁻¹ • (ℓ - m)) (a i) = c⁻¹ * (ℓ (a i) - m (a i)) := rfl
    refine ⟨c⁻¹ • (ℓ - m), fun i => ?_, fun i => ?_⟩
    · rw [hval, inv_mul_le_iff₀ hc]; linarith [hℓ i]
    · rw [hval, hC, inv_mul_eq_iff_eq_mul₀ hc.ne', sub_eq_iff_eq_add]
  · rintro ⟨ℓ, hℓ, hC⟩
    have hval (i : ι) : (c • ℓ + m) (a i) = c * ℓ (a i) + m (a i) := rfl
    refine ⟨c • ℓ + m, fun i => ?_, fun i => ?_⟩
    · rw [hval]; have := mul_le_mul_of_nonneg_left (hℓ i) hc.le; linarith
    · rw [hval, hC, add_left_inj, mul_right_inj' hc.ne']

theorem regularSubdivision_smul {c : ℝ} (hc : 0 < c) (h : ι → ℝ) :
    regularSubdivision a (c • h) = regularSubdivision a h := by
  rw [← regularSubdivision_smul_add hc h 0]
  congr 1; ext i; simp

/-! ### The trivial subdivision -/

/-- The trivial subdivision: its cells are the nonempty faces of the configuration. It is the
regular subdivision for the heights `0`, and the largest subdivision. -/
instance : OrderTop (Subdivision a) where
  top := regularSubdivision a 0
  le_top S C hC := ⟨univ, ⟨(S.nonempty hC).mono (subset_univ C), 0, by simp, by simp⟩, subset_univ C⟩

theorem regularSubdivision_zero : regularSubdivision a 0 = ⊤ := rfl

theorem mem_cells_top_iff : C ∈ (⊤ : Subdivision a).cells ↔ C.Nonempty ∧ IsCellFace a univ C := by
  rw [← regularSubdivision_zero, mem_regularSubdivision_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨ℓ, hℓ, hC⟩
    refine ⟨-ℓ, fun i _ => ?_, fun i => ?_⟩
    · simpa using hℓ i
    · simpa using hC i
  · rintro ⟨ℓ, hℓ, hC⟩
    refine ⟨-ℓ, fun i => ?_, fun i => ?_⟩
    · simpa using hℓ i
    · simpa using hC i

theorem isRegular_top : (⊤ : Subdivision a).IsRegular := ⟨0, rfl⟩

/-- The regular subdivision is trivial if and only if the heights are the values of an affine
function. -/
theorem regularSubdivision_eq_top_iff [Nonempty ι] :
    regularSubdivision a h = ⊤ ↔ ∃ ℓ : E →ᵃ[ℝ] ℝ, ∀ i, ℓ (a i) = h i := by
  constructor
  · intro H
    have : univ ∈ (regularSubdivision a h).cells := by
      rw [H, mem_cells_top_iff]
      exact ⟨univ_nonempty, IsCellFace.refl a univ⟩
    obtain ⟨-, ℓ, -, hC⟩ := this
    exact ⟨ℓ, fun i => (hC i).1 (mem_univ i)⟩
  · rintro ⟨ℓ, hℓ⟩
    rw [← regularSubdivision_zero, ← regularSubdivision_smul_add one_pos 0 ℓ]
    congr 1; ext i; simp [hℓ]

/-! ### Generic heights -/

/-- Heights that are close to `h` give refinements of the regular subdivision for `h`. -/
theorem eventually_regularSubdivision_le (a : ι → E) (h : ι → ℝ) :
    ∀ᶠ k in 𝓝 h, regularSubdivision a k ≤ regularSubdivision a h := by
  have key : ∀ᶠ k in 𝓝 h, ∀ C : Finset ι, C ∈ (regularSubdivision a k).cells →
      ∃ D ∈ (regularSubdivision a h).cells, C ⊆ D := by
    refine Filter.eventually_all.2 fun C => ?_
    by_cases hC : ∃ D ∈ (regularSubdivision a h).cells, C ⊆ D
    · exact Filter.Eventually.of_forall fun k _ => hC
    by_cases hne : C.Nonempty
    swap
    · exact Filter.Eventually.of_forall fun k hk => (hne hk.1).elim
    obtain ⟨x, w, hw, hwC⟩ := exists_isRep_pos a hne
    obtain ⟨D, hD, v, hv, hvD⟩ :=
      (regularSubdivision a h).exists_isRep (mem_convexHull_range_iff.2 ⟨w, hw⟩)
    have hlt : ∑ i, v i * h i < ∑ i, w i * h i := by
      rw [(cost_eq_lowerHull_iff hv).2 ⟨D, hD, hvD⟩]
      refine lt_of_le_of_ne (lowerHull_le hw) fun H => hC ?_
      obtain ⟨D, hD, hwD⟩ := (cost_eq_lowerHull_iff hw).1 H.symm
      exact ⟨D, hD, fun i hi => hwD i ((hwC i).2 hi)⟩
    have hopen : IsOpen {k : ι → ℝ | ∑ i, v i * k i < ∑ i, w i * k i} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    filter_upwards [hopen.mem_nhds hlt] with k hk hkC
    have h1 := (cost_eq_lowerHull_iff hw).2 ⟨C, hkC, fun i => (hwC i).1⟩
    exact absurd (h1.trans_le (lowerHull_le hv)) (not_le.2 hk)
  exact key

/-- An affine dependence of the points with labels in `C`. -/
def IsDependence (a : ι → E) (C : Finset ι) (z : ι → ℝ) : Prop :=
  ∑ i, z i = 0 ∧ ∑ i, z i • a i = 0 ∧ ∀ i, z i ≠ 0 → i ∈ C

omit [FiniteDimensional ℝ E] in
theorem IsDependence.sum_mul_eq_zero {z : ι → ℝ} (hz : IsDependence a C z) {ℓ : E →ᵃ[ℝ] ℝ}
    (hℓ : ∀ i ∈ C, ℓ (a i) = h i) : ∑ i, z i * h i = 0 := by
  have hlin (y : E) : ℓ y = ℓ.linear y + ℓ 0 := by
    have := ℓ.map_vadd 0 y
    simpa using this
  have : ∑ i, z i * h i = ∑ i, z i * ℓ (a i) := by
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : z i = 0
    · simp [hi]
    · rw [hℓ i (hz.2.2 i hi)]
  rw [this]
  simp_rw [hlin (a _), mul_add, sum_add_distrib, ← sum_mul, hz.1, zero_mul, add_zero, ← smul_eq_mul,
    ← map_smul, ← map_sum, hz.2.1, map_zero]

omit [FiniteDimensional ℝ E] in
theorem affineIndependent_cell_iff :
    AffineIndependent ℝ (fun i : C => a i) ↔ ∀ z, IsDependence a C z → z = 0 := by
  classical
  constructor
  · intro H z hz
    have h0 : ∀ i ∉ C, z i = 0 := fun i hi => not_not.1 (mt (hz.2.2 i) hi)
    have := affineIndependent_iff.1 H univ (fun i => z i)
      ((sum_attach_cell z h0).trans hz.1)
      ((sum_attach_cell (fun i => z i • a i) fun i hi => by simp [h0 i hi]).trans hz.2.1)
    ext i
    by_cases hi : i ∈ C
    · exact this ⟨i, hi⟩ (mem_univ _)
    · exact h0 i hi
  · intro H
    rw [affineIndependent_iff_of_fintype]
    intro z hz0 hz i
    rw [univ.weightedVSub_eq_linear_combination hz0] at hz
    let W : ι → ℝ := fun i => if h : i ∈ C then z ⟨i, h⟩ else 0
    have hW (i : C) : W i = z i := by simp [W]
    have hW0 : ∀ i ∉ C, W i = 0 := fun i hi => by simp [W, hi]
    have := H W ⟨?_, ?_, fun i hi => not_not.1 (mt (hW0 i) hi)⟩
    · rw [← hW i, this, Pi.zero_apply]
    · rw [← sum_attach_cell W hW0, ← hz0]
      exact sum_congr rfl fun i _ => hW i
    · rw [← sum_attach_cell (fun i => W i • a i) fun i hi => by simp [hW0 i hi], ← hz]
      exact sum_congr rfl fun i _ => by rw [hW i]

omit [FiniteDimensional ℝ E] in
/-- For the heights in a dense set, an affine function agrees with the heights at the points of `C`
only if these points are affinely independent. -/
theorem dense_generic (a : ι → E) : Dense {h : ι → ℝ | ∀ (C : Finset ι) (ℓ : E →ᵃ[ℝ] ℝ),
    (∀ i ∈ C, ℓ (a i) = h i) → AffineIndependent ℝ fun i : C => a i} := by
  classical
  -- a dependence for every dependent set
  have hz (C : {C : Finset ι // ¬AffineIndependent ℝ fun i : C => a i}) :
      ∃ z, IsDependence a C.1 z ∧ z ≠ 0 := by
    have := C.2
    rw [affineIndependent_cell_iff] at this
    push Not at this
    exact this
  choose z hz hz0 using hz
  have hopen (C) : IsOpen {h : ι → ℝ | ∑ i, z C i * h i ≠ 0} :=
    isOpen_ne_fun (by fun_prop) (by fun_prop)
  have hdense (C) : Dense {h : ι → ℝ | ∑ i, z C i * h i ≠ 0} := by
    let p : Submodule ℝ (ι → ℝ) := LinearMap.ker (∑ i, z C i • LinearMap.proj (R := ℝ)
        (φ := fun _ => ℝ) i)
    have hp (h : ι → ℝ) : h ∈ p ↔ ∑ i, z C i * h i = 0 := by simp [p]
    have hset : {h : ι → ℝ | ∑ i, z C i * h i ≠ 0} = (p : Set (ι → ℝ))ᶜ := by
      ext h
      simp [hp]
    rw [hset, ← interior_eq_empty_iff_dense_compl]
    by_contra H
    have htop := p.eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.2 H)
    have h0 : z C ∈ p := htop ▸ Submodule.mem_top
    rw [hp, sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _] at h0
    exact hz0 C (funext fun i => mul_self_eq_zero.1 (h0 i (mem_univ i)))
  refine (dense_iInter_of_isOpen hopen hdense).mono fun h hh C ℓ hℓ => ?_
  by_contra hC
  exact Set.mem_iInter.1 hh ⟨C, hC⟩ ((hz ⟨C, hC⟩).sum_mul_eq_zero hℓ)

/-- **Generic heights give triangulations.** -/
theorem dense_isTriangulation (a : ι → E) :
    Dense {h : ι → ℝ | (regularSubdivision a h).IsTriangulation} :=
  (dense_generic a).mono fun h hh C ⟨_, ℓ, _, hC⟩ => by
    rw [Set.mem_ofPred_eq] at hh
    exact hh C ℓ fun i hi => (hC i).1 hi

/-- **Every regular subdivision has a refinement that is a regular triangulation.** The heights can
be chosen in every neighborhood of the given heights. -/
theorem exists_isTriangulation_le_regularSubdivision (a : ι → E) (h : ι → ℝ) {U : Set (ι → ℝ)}
    (hU : U ∈ 𝓝 h) : ∃ k ∈ U, (regularSubdivision a k).IsTriangulation ∧
      regularSubdivision a k ≤ regularSubdivision a h := by
  obtain ⟨V, hV, hVo, hhV⟩ := mem_nhds_iff.1
    (Filter.inter_mem hU (eventually_regularSubdivision_le a h))
  obtain ⟨k, hk, hkT⟩ := (dense_isTriangulation a).exists_mem_open hVo ⟨h, hhV⟩
  exact ⟨k, (hV hkT).1, hk, (hV hkT).2⟩

/-- The refinement order of the regular subdivisions is determined by the triangulations: `h` gives
a refinement of the regular subdivision for `k` if all regular triangulations that refine the first
subdivision refine the second one. -/
theorem regularSubdivision_le_iff_forall :
    regularSubdivision a h ≤ regularSubdivision a k ↔ ∀ T : Subdivision a, T.IsRegular →
      T.IsTriangulation → T ≤ regularSubdivision a h → T ≤ regularSubdivision a k := by
  refine ⟨fun H T _ _ hT => hT.trans H, fun H => ?_⟩
  -- a triangulation for heights close to `h - ε • k`, with a small positive `ε`
  have hc : Filter.Tendsto (fun ε : ℝ => h - ε • k) (𝓝[>] 0) (𝓝 h) := by
    have : ContinuousAt (fun ε : ℝ => h - ε • k) 0 := by fun_prop
    simpa [ContinuousAt] using this.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε, hε0⟩ :=
    ((hc.eventually (eventually_regularSubdivision_le a h)).and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε0
  obtain ⟨m, -, hm, hle⟩ :=
    exists_isTriangulation_le_regularSubdivision a (h - ε • k) Filter.univ_mem
  have hk := H _ ⟨m, rfl⟩ hm (hle.trans hε)
  rw [← regularSubdivision_smul hε0 k] at hk ⊢
  have hsum : h - ε • k + ε • k = h := sub_add_cancel h (ε • k)
  have key : regularSubdivision a (h - ε • k + ε • k) ≤ regularSubdivision a (ε • k) := by
    refine (lowerHull_add_eq_iff.1 fun x hx => ?_).2
    obtain ⟨C, hC, w, hw, hwC⟩ := (regularSubdivision a m).exists_isRep hx
    rw [hsum, ← le_regularSubdivision_iff.1 hle C hC x w hw hwC,
      ← le_regularSubdivision_iff.1 hk C hC x w hw hwC,
      ← le_regularSubdivision_iff.1 (hle.trans hε) C hC x w hw hwC, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_add, ← Pi.add_apply, hsum]
  rwa [hsum] at key

/-- Every point configuration has a regular triangulation. -/
theorem exists_isRegular_isTriangulation (a : ι → E) :
    ∃ T : Subdivision a, T.IsRegular ∧ T.IsTriangulation := by
  obtain ⟨k, -, hk, -⟩ := exists_isTriangulation_le_regularSubdivision a 0 Filter.univ_mem
  exact ⟨_, ⟨k, rfl⟩, hk⟩

namespace Subdivision

/-- The refinement of a subdivision by heights: every cell is replaced by the regular subdivision of
its points. -/
def refineBy (S : Subdivision a) (h : ι → ℝ) : Subdivision a where
  cells := {F | F.Nonempty ∧ ∃ C ∈ S.cells, ∃ ℓ : E →ᵃ[ℝ] ℝ, (∀ i ∈ C, ℓ (a i) ≤ h i) ∧
    ∀ i, i ∈ F ↔ i ∈ C ∧ ℓ (a i) = h i}
  nonempty hF := hF.1
  mem_of_isCellFace := by
    rintro D F ⟨-, C, hC, ℓ, hℓ, hD⟩ hF hne
    exact ⟨hne, C, hC, exists_tilt hℓ hD hF⟩
  exists_mem := by
    classical
    intro x hx
    obtain ⟨C, hC, hxC⟩ := S.exists_mem hx
    obtain ⟨ℓ, w, hℓ, hw, hwℓ⟩ := exists_isRep_tight_cell h hxC
    obtain ⟨i, hi⟩ := hw.exists_ne_zero
    exact ⟨({i | i ∈ C ∧ ℓ (a i) = h i} : Finset ι), ⟨⟨i, by simpa using hwℓ i hi⟩, C, hC, ℓ, hℓ,
      by simp⟩, mem_convexHull_image_iff.2 ⟨w, hw, by simpa using hwℓ⟩⟩
  disjoint := by
    have key {C D F G : Finset ι} (hC : C ∈ S.cells) (hD : D ∈ S.cells) {ℓ m : E →ᵃ[ℝ] ℝ}
        (hℓ : ∀ i ∈ C, ℓ (a i) ≤ h i) (hF : ∀ i, i ∈ F ↔ i ∈ C ∧ ℓ (a i) = h i)
        (hm : ∀ i ∈ D, m (a i) ≤ h i) (hG : ∀ i, i ∈ G ↔ i ∈ D ∧ m (a i) = h i)
        {x : E} {w w' : ι → ℝ} (hw : IsRep a w x)
        (hwF : ∀ i, w i ≠ 0 ↔ i ∈ F) (hw' : IsRep a w' x) (hwG : ∀ i, w' i ≠ 0 ↔ i ∈ G) :
        F ⊆ G := by
      have hwC : ∀ i, w i ≠ 0 → i ∈ C := fun i hi => ((hF i).1 ((hwF i).1 hi)).1
      have hwD' : ∀ i, w' i ≠ 0 → i ∈ D := fun i hi => ((hG i).1 ((hwG i).1 hi)).1
      -- both representations use only points of the cell that carries `x`
      obtain ⟨B, v, hB, hv, hvB⟩ := exists_carrier (mem_convexHull_image_iff.2 ⟨w, hw, hwC⟩)
      have hne : B.Nonempty := by
        obtain ⟨i, hi⟩ := hv.exists_ne_zero
        exact ⟨i, (hvB i).1 hi⟩
      have hBS := S.mem_of_isCellFace hC hB hne
      have hB' := isCellFace_of_isRep hBS hD hv hvB hw' hwD'
      have hwD : ∀ i, w i ≠ 0 → i ∈ D := fun i hi =>
        hB'.subset (hB.mem_of_isRep hv (fun i => (hvB i).1) hw hwC i hi)
      have hwC' : ∀ i, w' i ≠ 0 → i ∈ C := fun i hi =>
        hB.subset (hB'.mem_of_isRep hv (fun i => (hvB i).1) hw' hwD' i hi)
      intro i hi
      have h1 := (hw.cost_eq_iff fun i hi => hℓ i (hwC i hi)).2 fun i hi =>
        ((hF i).1 ((hwF i).1 hi)).2
      have h2 := (hw'.cost_eq_iff fun i hi => hm i (hwD' i hi)).2 fun i hi =>
        ((hG i).1 ((hwG i).1 hi)).2
      have h3 := hw'.le_cost fun i hi => hℓ i (hwC' i hi)
      have h4 := hw.le_cost fun i hi => hm i (hwD i hi)
      have hi' := (hwF i).2 hi
      exact (hG i).2 ⟨hwD i hi',
        (hw.cost_eq_iff fun i hi => hm i (hwD i hi)).1 (by linarith) i hi'⟩
    rintro F G ⟨-, C, hC, ℓ, hℓ, hF⟩ ⟨-, D, hD, m, hm, hG⟩ hne
    refine Set.disjoint_left.2 fun x hx hx' => hne ?_
    obtain ⟨w, hw, hwF⟩ := mem_intrinsicInterior_convexHull_iff.1 hx
    obtain ⟨w', hw', hwG⟩ := mem_intrinsicInterior_convexHull_iff.1 hx'
    exact (key hC hD hℓ hF hm hG hw hwF hw' hwG).antisymm (key hD hC hm hG hℓ hF hw' hwG hw hwF)

theorem refineBy_le (S : Subdivision a) (h : ι → ℝ) : S.refineBy h ≤ S := by
  rintro F ⟨-, C, hC, ℓ, -, hF⟩
  exact ⟨C, hC, fun i hi => ((hF i).1 hi).1⟩

/-- **Every subdivision has a refinement that is a triangulation.** -/
theorem exists_isTriangulation_le (S : Subdivision a) :
    ∃ T : Subdivision a, T.IsTriangulation ∧ T ≤ S := by
  obtain ⟨h, hh⟩ := (dense_generic a).nonempty
  exact ⟨S.refineBy h, fun F ⟨_, _, _, ℓ, _, hF⟩ => hh F ℓ fun i hi => ((hF i).1 hi).2,
    S.refineBy_le h⟩

/-- **The triangulations are the minimal subdivisions.** -/
theorem isMin_iff {S : Subdivision a} : IsMin S ↔ S.IsTriangulation := by
  refine ⟨fun h => ?_, IsTriangulation.isMin⟩
  obtain ⟨T, hT, hTS⟩ := S.exists_isTriangulation_le
  rwa [h.eq_of_le hTS] at hT

end Subdivision

end TopComb.Subdivisions
