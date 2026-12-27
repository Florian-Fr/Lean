module

public import Mathlib.Analysis.Convex.Independent
public import TopComb.Convex.GeneralPositionBisection
public import TopComb.OrderTypes.SeparatedSets
import Mathlib.Analysis.InnerProductSpace.Dual
import TopComb.OrderTypes.PositiveFractionErdosSzekeres
import TopComb.OrderTypes.SameTypeLemma

/-!
# Chapter 9: The same-type lemma

J. Matoušek, *Lectures on Discrete Geometry*, Section 9.3, pp. 217–220.

`HasSameTypeTransversals Y` means that all transversals `y i ∈ Y i` of the sets `Y i` have the same
order type. General position of a finite set in `ℝ^d` means that any at most `d + 1` of its points
are affinely independent. For several sets `X i` it is assumed for their union, and the sets are
disjoint.
-/

public section

open Finset Function TopComb TopComb.OrderTypes TopComb.Transversal
open scoped RealInnerProductSpace

namespace LecturesOnDiscreteGeometry

variable {d : ℕ}

/-- **Same-type transversals** (p. 217). The sets `Y 1, …, Y m` have same-type transversals if and
only if for any two transversals `y`, `y'` and all indices `i 0 < ⋯ < i d` the points `y (i j)` and
the points `y' (i j)` have the same orientation. -/
theorem page_217_same_type {m : ℕ} (Y : Fin m → Finset (EuclideanSpace ℝ (Fin d))) :
    HasSameTypeTransversals (fun i => (Y i : Set (EuclideanSpace ℝ (Fin d)))) ↔
      ∀ y y' : Fin m → EuclideanSpace ℝ (Fin d), (∀ i, y i ∈ Y i) → (∀ i, y' i ∈ Y i) →
        ∀ i : Fin (d + 1) → Fin m, StrictMono i → orientation (y ∘ i) = orientation (y' ∘ i) :=
  forall₂_congr fun _ _ => forall₂_congr fun _ _ => orderType_eq_iff_strictMono

/-- **Theorem 9.3.1** (p. 217), the same-type lemma. For all `d` and `m` there is a constant
`c = c(d, m) > 0` such that all disjoint finite sets `X 1, …, X m` in `ℝ^d` whose union is in
general position contain subsets `Y i ⊆ X i` with same-type transversals and `|Y i| ≥ c |X i|`. One
can take `c = 2^(-(2^d - 1) C(m - 1, d))`; for `m = d + 1` this is `2^(-(2^d - 1))`. -/
theorem theorem_9_3_1 (d m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c = ((2 : ℝ) ^ ((2 ^ d - 1) * (m - 1).choose d))⁻¹ ∧
      ∀ X : Fin m → Finset (EuclideanSpace ℝ (Fin d)), (Pairwise fun i j => Disjoint (X i) (X j)) →
        InGeneralPosition (univ.biUnion X) →
          ∃ Y : Fin m → Finset (EuclideanSpace ℝ (Fin d)), (∀ i, Y i ⊆ X i) ∧
            HasSameTypeTransversals (fun i => (Y i : Set (EuclideanSpace ℝ (Fin d)))) ∧
              ∀ i, c * #(X i) ≤ #(Y i) := by
  refine ⟨_, by positivity, rfl, fun X hd hX => ?_⟩
  obtain ⟨Y, h1, h2, h3⟩ := exists_subset_hasSameTypeTransversals hd hX
  refine ⟨Y, h1, h3, fun i => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  have h := h2 i
  rw [Fintype.card_fin] at h
  exact_mod_cast h

/-- **Subsets of a given size** (p. 217). For all `d`, `m` and `s` there is a number `N` such that
all disjoint sets `X 1, …, X m` of at least `N` points in `ℝ^d` whose union is in general position
contain subsets `Y i ⊆ X i` of `s` points with same-type transversals. In the book this is a
consequence of Theorem 9.2.2; here it follows from Theorem 9.3.1. -/
theorem page_217_subsets (d m s : ℕ) :
    ∃ N : ℕ, ∀ X : Fin m → Finset (EuclideanSpace ℝ (Fin d)),
      (Pairwise fun i j => Disjoint (X i) (X j)) → InGeneralPosition (univ.biUnion X) →
        (∀ i, N ≤ #(X i)) → ∃ Y : Fin m → Finset (EuclideanSpace ℝ (Fin d)),
          (∀ i, Y i ⊆ X i ∧ #(Y i) = s) ∧
            HasSameTypeTransversals fun i => (Y i : Set (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨2 ^ ((2 ^ d - 1) * (m - 1).choose d) * s, fun X hd hX hN => ?_⟩
  obtain ⟨Y, h1, h2, h3⟩ := exists_subset_hasSameTypeTransversals hd hX
  have h4 : ∀ i, s ≤ #(Y i) := fun i => by
    have h := (hN i).trans (h2 i)
    rw [Fintype.card_fin] at h
    exact Nat.le_of_mul_le_mul_left h (by positivity)
  choose Z hZ hZs using fun i => exists_subset_card_eq (h4 i)
  exact ⟨Z, fun i => ⟨(hZ i).trans (h1 i), hZs i⟩, h3.mono fun i => coe_subset.2 (hZ i)⟩

/-- **Lemma 9.3.2** (p. 218). Let `C 0, …, C d` be nonempty compact convex sets in `ℝ^d`. No
hyperplane meets all of them if and only if for every set `I` of indices with `I ≠ ∅` and `Iᶜ ≠ ∅` a
hyperplane separates the sets `C i`, `i ∈ I`, strictly from the sets `C i`, `i ∉ I`. -/
theorem lemma_9_3_2 {C : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin d))}
    (hconv : ∀ i, Convex ℝ (C i)) (hcomp : ∀ i, IsCompact (C i)) (hne : ∀ i, (C i).Nonempty) :
    (¬ ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ ∃ c : ℝ, ∀ i, ∃ x ∈ C i, ⟪u, x⟫ = c) ↔
      ∀ I : Set (Fin (d + 1)), I.Nonempty → Iᶜ.Nonempty →
        ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ ∃ c : ℝ,
          (∀ i ∈ I, ∀ x ∈ C i, ⟪u, x⟫ < c) ∧ ∀ i ∉ I, ∀ x ∈ C i, c < ⟪u, x⟫ := by
  have key : (¬ ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ ∃ c : ℝ, ∀ i, ∃ x ∈ C i, ⟪u, x⟫ = c) ↔
      ∀ p : Fin (d + 1) → EuclideanSpace ℝ (Fin d), (∀ i, p i ∈ C i) → AffineIndependent ℝ p := by
    rw [forall_transversal_affineIndependent_iff]
    simp only [not_exists, not_and]
  rw [key]
  constructor
  · rintro h I ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨f, c, h1, h2⟩ := exists_separated_of_forall_affineIndependent hconv hcomp hne h I
    have hf : ∀ x, ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f, x⟫ = f x :=
      fun x => InnerProductSpace.toDual_symm_apply
    refine ⟨(InnerProductSpace.toDual ℝ _).symm f, fun h0 => ?_, c, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hne i
      obtain ⟨y, hy⟩ := hne j
      have h3 := h1 i hi x hx
      have h4 := h2 j hj y hy
      rw [← hf, h0, inner_zero_left] at h3 h4
      exact lt_asymm h3 h4
    · simpa only [hf] using h1
    · simpa only [hf] using h2
  · intro h p hp
    refine affineIndependent_of_forall_separated (fun I hI hI' => ?_) hp
    obtain ⟨u, -, c, h1⟩ := h I hI hI'
    exact ⟨innerₛₗ ℝ u, c, h1⟩

/-- **Lemma 9.3.2, separation implies that no hyperplane meets all sets** (p. 218). This implication
holds for arbitrary sets `C 0, …, C d` in `ℝ^d`. -/
theorem lemma_9_3_2_separated {C : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin d))}
    (h : ∀ I : Set (Fin (d + 1)), I.Nonempty → Iᶜ.Nonempty →
      ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ ∃ c : ℝ,
        (∀ i ∈ I, ∀ x ∈ C i, ⟪u, x⟫ < c) ∧ ∀ i ∉ I, ∀ x ∈ C i, c < ⟪u, x⟫) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ ∃ c : ℝ, ∀ i, ∃ x ∈ C i, ⟪u, x⟫ = c := by
  rintro ⟨u, hu, c, hc⟩
  refine forall_transversal_affineIndependent_iff.1 (fun p hp => ?_) u hu c hc
  refine affineIndependent_of_forall_separated (fun I hI hI' => ?_) hp
  obtain ⟨u, -, c, h1⟩ := h I hI hI'
  exact ⟨innerₛₗ ℝ u, c, h1⟩

/-- **Lemma 9.3.2, same-type transversals** (p. 218). If no hyperplane meets the convex hulls of all
of the finite sets `X 0, …, X d` in `ℝ^d`, then these sets have same-type transversals. -/
theorem lemma_9_3_2_same_type {X : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d))}
    (h : ¬ ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ ∃ c : ℝ,
      ∀ i, ∃ x ∈ convexHull ℝ (X i : Set (EuclideanSpace ℝ (Fin d))), ⟪u, x⟫ = c) :
    HasSameTypeTransversals fun i => (X i : Set (EuclideanSpace ℝ (Fin d))) :=
  hasSameTypeTransversals_of_forall_affineIndependent
    (forall_transversal_affineIndependent_iff.2 fun u hu c hc => h ⟨u, hu, c, hc⟩)

/-- **Lemma 9.3.2 needs compact sets** (p. 218). In `ℝ^1` no hyperplane, that is, no point, belongs
to both of the convex sets `(-∞, 0]` and `(0, ∞)`, but no hyperplane separates them strictly. -/
theorem lemma_9_3_2_not_compact :
    ∃ C D : Set (EuclideanSpace ℝ (Fin 1)), Convex ℝ C ∧ Convex ℝ D ∧ C.Nonempty ∧ D.Nonempty ∧
      (¬ ∃ u : EuclideanSpace ℝ (Fin 1), u ≠ 0 ∧ ∃ c : ℝ,
        (∃ x ∈ C, ⟪u, x⟫ = c) ∧ ∃ x ∈ D, ⟪u, x⟫ = c) ∧
      ¬ ∃ (u : EuclideanSpace ℝ (Fin 1)) (c : ℝ),
        (∀ x ∈ C, ⟪u, x⟫ < c) ∧ ∀ x ∈ D, c < ⟪u, x⟫ := by
  have hin : ∀ u x : EuclideanSpace ℝ (Fin 1), ⟪u, x⟫ = u 0 * x 0 := fun u x => by
    simp [PiLp.inner_apply, mul_comm]
  have hlin : IsLinearMap ℝ fun x : EuclideanSpace ℝ (Fin 1) => x 0 :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨{x | x 0 ≤ 0}, {x | 0 < x 0}, convex_halfSpace_le hlin 0, convex_halfSpace_gt hlin 0,
    ⟨0, by simp⟩, ⟨!₂[1], by simp⟩, ?_, ?_⟩
  · rintro ⟨u, hu, c, ⟨x, hx, hxc⟩, y, hy, hyc⟩
    have hu0 : u 0 ≠ 0 := fun h => hu (by
      ext i
      rw [Subsingleton.elim i 0, h]
      rfl)
    rw [hin] at hxc hyc
    have h1 : x 0 = y 0 := mul_left_cancel₀ hu0 (hxc.trans hyc.symm)
    have hx' : x 0 ≤ 0 := hx
    have hy' : 0 < y 0 := hy
    linarith
  · rintro ⟨u, c, h1, h2⟩
    have hc : 0 < c := by simpa using h1 0 (by simp)
    have h3 := h2 (!₂[1]) (by simp)
    rw [hin] at h3
    have hu : 0 < u 0 := by
      have h4 : c < u 0 := by simpa using h3
      linarith
    have h4 := h2 (!₂[c / u 0]) (by simpa using div_pos hc hu)
    rw [hin] at h4
    have h5 : u 0 * (c / u 0) = c := by field_simp
    have h6 : c < u 0 * (c / u 0) := h4
    linarith

/-- **Theorem 9.3.3** (p. 220), the positive-fraction Erdős–Szekeres theorem. For every `k` there
are a constant `c = c(k) > 0` and a number `n` such that every set `X` of at least `n` points in the
plane, no three of them on a line, contains `k` disjoint subsets `Y i` with `|Y i| ≥ c |X|` such
that every transversal of the sets `Y i` is convex independent. One can take
`n = C(2k - 4, k - 2) + 1`, as in the Erdős–Szekeres theorem, and `1 / c = 2 n 2^(3 C(n - 1, 2))`.
The book assumes `k ≥ 4`; here `k ≥ 2`. -/
theorem theorem_9_3_3 {k : ℕ} (hk : 2 ≤ k) :
    ∃ (n : ℕ) (c : ℝ), 0 < c ∧ n = (2 * k - 4).choose (k - 2) + 1 ∧
      c = (2 * n * 2 ^ (3 * (n - 1).choose 2) : ℝ)⁻¹ ∧
      ∀ X : Finset (EuclideanSpace ℝ (Fin 2)),
        (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) → n ≤ #X →
          ∃ Y : Fin k → Finset (EuclideanSpace ℝ (Fin 2)), (∀ i, Y i ⊆ X) ∧
            (Pairwise fun i j => Disjoint (Y i) (Y j)) ∧ (∀ i, c * #X ≤ #(Y i)) ∧
              ∀ y : Fin k → EuclideanSpace ℝ (Fin 2), (∀ i, y i ∈ Y i) → ConvexIndependent ℝ y := by
  refine ⟨_, _, by positivity, rfl, rfl, fun X hX hn => ?_⟩
  obtain ⟨Y, h1, h2, h3, h4⟩ := exists_disjoint_subsets_convexIndependent hk rfl
    (inGeneralPosition_plane_iff.2 hX) hn
  refine ⟨Y, h1, h2, fun i => ?_, h4⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  exact_mod_cast h3 i

end LecturesOnDiscreteGeometry
