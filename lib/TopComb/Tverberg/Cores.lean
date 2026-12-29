module

public import TopComb.Dimension.FiberCover
public import TopComb.FairDivision.Surjectivity
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section

/-!
# Tverberg cores: the case of one part

The `t`-th core of a continuous map of a simplex consists of those values that
belong to the image of every codimension-`t` face. If the image has covering
dimension at most `k`, and the simplex has dimension at least `t(k+1)`, the core
is nonempty. The proof uses the fiber-cover refinement and surjectivity of a
face-preserving map, following Theorem 5 of P. Soberón, *Tverberg cores and Kalai's
cascade conjecture*, arXiv:2605.21305v2 (Karasev's theorem).
-/

noncomputable section

open Set Finset
open scoped BigOperators

namespace TopComb

open FairDivision

/-- A point of the image of a simplex with covering dimension at most `k`
survives deletion of any `t` vertices, provided the simplex has dimension at
least `t(k+1)`. This is Theorem 5 of arXiv:2605.21305v2. -/
theorem exists_onePart_core {n k t : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (f : C(simplex (Fin (n + 1)), Y)) (hdim : CoveringDimLE (Set.range f) k)
    (hn : t * (k + 1) ≤ n) :
    ∃ y : Y, ∀ A : Finset (Fin (n + 1)), A.card ≤ t →
      ∃ x : simplex (Fin (n + 1)), f x = y ∧ ∀ i ∈ A, (x : Fin (n + 1) → ℝ) i = 0 := by
  classical
  let X := simplex (Fin (n + 1))
  have : CompactSpace X := isCompact_iff_compactSpace.mp (compact_simplex _)
  let ρ : X → Set.range f := fun x => ⟨f x, x, rfl⟩
  have hρ : Continuous ρ := f.continuous.subtype_mk _
  let O : Fin (n + 1) → Set X := fun i => {x | 0 < (x : Fin (n + 1) → ℝ) i}
  have hO : ∀ i, IsOpen (O i) := fun i =>
    isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
  by_contra! hno
  have hcover : ∀ y : Set.range f, ∃ A : Finset (Fin (n + 1)), A.card ≤ t ∧
      ρ ⁻¹' {y} ⊆ ⋃ i ∈ A, O i := by
    intro y
    obtain ⟨A, hA, hmiss⟩ := hno y.1
    refine ⟨A, hA, fun x hx => ?_⟩
    have heq : f x = y.1 := congrArg Subtype.val hx
    obtain ⟨i, hi, hne⟩ := hmiss x heq
    exact mem_iUnion₂.mpr ⟨i, hi, lt_of_le_of_ne (x.2.1 i) (Ne.symm hne)⟩
  obtain ⟨κ, hκ, W, l, hWo, hWc, hWsub, hWord, _⟩ :=
    exists_refinement_of_fiber_cover hρ hdim O hO hcover
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ W hWo (by rw [hWc])
  let g₀ (x : X) (i : Fin (n + 1)) : ℝ :=
    ∑ j : κ, if l j = i then φ j x else 0
  let g (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
    if hx : x ∈ X then g₀ ⟨x, hx⟩ i else 0
  have hg₀c : Continuous g₀ := continuous_pi fun i =>
    continuous_finsetSum _ fun j _ => by
      by_cases h : l j = i
      · simpa only [h, ↓reduceIte] using (φ j).continuous
      · simpa only [h, ↓reduceIte] using (continuous_const (y := (0 : ℝ)) :
          Continuous fun _ : X => (0 : ℝ))
  have hgg (x : X) : g x.1 = g₀ x := by
    funext i
    simp only [g, x.2, ↓reduceDIte]
  have hgc : ContinuousOn g X := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : X.domRestrict g = g₀ := funext hgg
    rw [heq]
    exact hg₀c
  have hsum (x : X) : ∑ i, g₀ x i = 1 := by
    simp only [g₀]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, finsum_eq_sum_of_fintype]
      using φ.sum_eq_one (mem_univ x)
  have hgmap : MapsTo g X X := by
    intro x hx
    rw [show g x = g₀ ⟨x, hx⟩ from hgg ⟨x, hx⟩]
    refine ⟨fun i => Finset.sum_nonneg fun j _ => ?_, hsum ⟨x, hx⟩⟩
    split_ifs with h
    · exact φ.nonneg _ _
    · exact le_rfl
  have hgface : ∀ x ∈ X, ∀ i, x i = 0 → g x i = 0 := by
    intro x hx i hi
    rw [show g x = g₀ ⟨x, hx⟩ from hgg ⟨x, hx⟩]
    apply Finset.sum_eq_zero
    intro j _
    split_ifs with h
    · by_contra hne
      have hmem := hWsub j (hφ j (subset_tsupport _ hne))
      change 0 < x (l j) at hmem
      rw [h, hi] at hmem
      exact lt_irrefl _ hmem
    · rfl
  obtain ⟨x, hx, hgx⟩ := simplex_surjective hgc hgmap hgface
    (barycenter_mem (ι := Fin (n + 1)))
  let x₀ : X := ⟨x, hx⟩
  have hpositive (i : Fin (n + 1)) : g₀ x₀ i ≠ 0 := by
    rw [← hgg x₀, show g x₀.1 = barycenter _ from hgx]
    unfold barycenter
    exact inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero (α := Fin (n + 1)))
  have hlabels (i : Fin (n + 1)) : ∃ j : κ, x₀ ∈ W j ∧ l j = i := by
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hpositive i)
    by_cases h : l j = i
    · have hne : φ j x₀ ≠ 0 := by simpa only [h, ↓reduceIte] using hj
      exact ⟨j, hφ j (subset_tsupport _ hne), h⟩
    · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at hj
  choose j hj using hlabels
  have hinj : Function.Injective j := fun i i' heq => by
    rw [← (hj i).2, ← (hj i').2, heq]
  have hcard : (n + 1 : ℕ∞) ≤ {j | x₀ ∈ W j}.encard := by
    have h := Set.encard_le_encard_of_injOn (f := j)
      (s := (univ : Set (Fin (n + 1)))) (t := {j | x₀ ∈ W j})
      (fun i _ => (hj i).1) hinj.injOn
    simpa using h
  have hle : n + 1 ≤ t * (k + 1) := by exact_mod_cast hcard.trans (hWord x₀)
  omega

end TopComb
