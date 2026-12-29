module

public import TopComb.BorsukUlamOpenClosedCovers
public import PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Kneser's conjecture from points in general position on the sphere

This is the proof of J. E. Greene. Let the `n`-element subsets of a set with `2n + k` elements be
divided into `k + 1` classes. Place the elements on the sphere `S^{k+1}` such that no `k + 2` of
them lie on a great `k`-sphere; no other property of the points is needed. Let `U i` be the set of
centers `a` of open hemispheres `H(a)` that contain a member of the class `i`. The `U i` are open,
and the complement `F` of their union is closed. These are `k + 2` sets that cover `S^{k+1}`, each
of them open or closed, so one of them contains two antipodal points `a` and `-a`
(`TopComb.BorsukUlam.exists_antipodal_mem_of_open_or_closed`).

* It is not `F`: otherwise `H(a)` and `H(-a)` contain at most `n - 1` points each, and at least
  `k + 2` points lie on the great sphere between them.
* If it is `U i`, then `H(a)` and `H(-a)` contain members of the class `i`, which are disjoint.

## Main results

* `TopComb.sphericalMomentPoint`, `TopComb.card_inner_sphericalMomentPoint_eq_zero_le`: the
  normalized points `(1, t, …, t^d)` of the moment curve are in general position: a great sphere of
  `S^d` contains at most `d` of them.
* `TopComb.exists_disjoint_eq_of_generalPosition`: Kneser's conjecture in terms of classes.
* `TopComb.chromaticNumber_kneserGraph_of_generalPosition`: the Kneser graph of the `n`-element
  subsets of a set with `2n + k` elements has chromatic number `k + 2`.

## Reference

* J. E. Greene, *A new short proof of Kneser's conjecture*, Amer. Math. Monthly 109 (2002),
  918–920.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Examples
open scoped RealInnerProductSpace

namespace TopComb

/-! ### Points in general position -/

/-- The point `(1, t, t², …, t^d)` of the moment curve in `ℝ^{d+1}`. -/
def sphericalMomentVec (d : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun j ↦ t ^ (j : ℕ)

theorem sphericalMomentVec_ne_zero (d : ℕ) (t : ℝ) : sphericalMomentVec d t ≠ 0 := fun h ↦ by
  simpa [sphericalMomentVec] using congrArg (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ x 0) h

/-- The point `(1, t, …, t^d)`, normalized to a point of the sphere `S^d`. -/
def sphericalMomentPoint (d : ℕ) (t : ℝ) : Sphere d :=
  ⟨‖sphericalMomentVec d t‖⁻¹ • sphericalMomentVec d t, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (sphericalMomentVec_ne_zero d t))]⟩

/-- The normalized points of the moment curve are in general position: for `a ≠ 0`, at most `d` of
the points `sphericalMomentPoint d t`, `t ∈ T`, lie on the great sphere `{x | ⟪a, x⟫ = 0}` of
`S^d`. -/
theorem card_inner_sphericalMomentPoint_eq_zero_le {d : ℕ} {a : EuclideanSpace ℝ (Fin (d + 1))}
    (ha : a ≠ 0) (T : Finset ℝ) : #{t ∈ T | ⟪a, (sphericalMomentPoint d t).1⟫ = 0} ≤ d := by
  let p : Polynomial ℝ := ∑ j : Fin (d + 1), Polynomial.monomial (j : ℕ) (a j)
  have hcoeff (j : Fin (d + 1)) : p.coeff j = a j := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [sum_eq_single j (fun i _ h ↦ Finsupp.single_eq_of_ne (Fin.val_ne_of_ne h.symm))
      (fun h ↦ (h (mem_univ j)).elim), Finsupp.single_eq_same]
  have hp : p ≠ 0 := fun h ↦ ha (by ext j; rw [← hcoeff j, h]; simp)
  have hdeg : p.natDegree ≤ d := Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 j.2)
  refine (card_le_card fun t ht ↦ ?_).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' p).trans hdeg))
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def]
  have h := (mem_filter.1 ht).2
  simp only [sphericalMomentPoint, inner_smul_right, mul_eq_zero, inv_eq_zero, norm_eq_zero,
    sphericalMomentVec_ne_zero, false_or] at h
  rw [← h, EuclideanSpace.inner_eq_star_dotProduct]
  simp [p, sphericalMomentVec, Polynomial.eval_finsetSum, dotProduct, mul_comm]

/-- There are `N` points on `S^d` in general position: every great sphere contains at most `d` of
them. -/
theorem exists_generalPosition_sphere (d N : ℕ) : ∃ x : Fin N → Sphere d,
    ∀ a : EuclideanSpace ℝ (Fin (d + 1)), a ≠ 0 → #{i | ⟪a, (x i).1⟫ = 0} ≤ d := by
  refine ⟨fun i ↦ sphericalMomentPoint d i, fun a ha ↦ ?_⟩
  let e : Fin N ↪ ℝ := ⟨fun i ↦ (i : ℝ), fun i j h ↦ Fin.ext (Nat.cast_injective h)⟩
  refine le_trans ?_ (card_inner_sphericalMomentPoint_eq_zero_le ha (univ.map e))
  rw [← card_map e]
  refine card_le_card fun t ht ↦ ?_
  obtain ⟨i, hi, rfl⟩ := mem_map.1 ht
  exact mem_filter.2 ⟨mem_map_of_mem e (mem_univ i), (mem_filter.1 hi).2⟩

/-! ### The sets of the cover -/

/-- The set `U` of the centers of the open hemispheres of `S^d` that contain a member of the family
`𝒜` of index sets of the points `x i`. -/
def hemisphereCenters {ι : Type*} {d : ℕ} (x : ι → Sphere d) (𝒜 : Set (Finset ι)) :
    Set (Sphere d) :=
  {a | ∃ A ∈ 𝒜, ∀ i ∈ A, 0 < ⟪a.1, (x i).1⟫}

theorem isOpen_hemisphereCenters {ι : Type*} {d : ℕ} (x : ι → Sphere d) (𝒜 : Set (Finset ι)) :
    IsOpen (hemisphereCenters x 𝒜) := by
  have h : hemisphereCenters x 𝒜 = ⋃ A ∈ 𝒜, ⋂ i ∈ A, {a | 0 < ⟪a.1, (x i).1⟫} := by
    ext a
    simp [hemisphereCenters]
  rw [h]
  exact isOpen_biUnion fun A _ ↦ isOpen_biInter_finset fun i _ ↦
    isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)

/-- If at most `k + 1` of `2n + k` points lie on the great sphere with center `a`, then one of the
two open hemispheres with centers `a` and `-a` contains at least `n` of the points. -/
theorem le_card_hemisphere_or {n k d : ℕ} {x : Fin (2 * n + k) → Sphere d} {a : Sphere d}
    (hx : #{i | ⟪a.1, (x i).1⟫ = 0} ≤ k + 1) :
    n ≤ #{i | 0 < ⟪a.1, (x i).1⟫} ∨ n ≤ #{i | 0 < ⟪(-a).1, (x i).1⟫} := by
  by_contra! h
  have hcov : (univ : Finset (Fin (2 * n + k))) =
      (univ.filter (fun i ↦ 0 < ⟪a.1, (x i).1⟫) ∪ univ.filter fun i ↦ 0 < ⟪(-a).1, (x i).1⟫) ∪
        univ.filter fun i ↦ ⟪a.1, (x i).1⟫ = 0 := (eq_univ_of_forall fun i ↦ by
    simp only [mem_union, mem_filter, mem_univ, true_and, coe_neg_sphere, inner_neg_left,
      Left.neg_pos_iff]
    rcases lt_trichotomy ⟪a.1, (x i).1⟫ 0 with h | h | h <;> simp [h]).symm
  have h1 := (card_union_le _ _).trans' (congrArg card hcov).le
  have h2 := card_union_le (univ.filter fun i ↦ 0 < ⟪a.1, (x i).1⟫)
    (univ.filter fun i ↦ 0 < ⟪(-a).1, (x i).1⟫)
  rw [card_univ, Fintype.card_fin] at h1
  omega

/-! ### Kneser's conjecture -/

/-- **Kneser's conjecture** (L. Lovász), the Theorem of J. E. Greene, *A new short proof of Kneser's
conjecture* (2002), with the proof of the paper: if the `n`-element subsets of a set with `2n + k`
elements are divided into `k + 1` classes, then one of the classes contains two disjoint subsets. -/
theorem exists_disjoint_eq_of_generalPosition {n k : ℕ}
    (c : {A : Finset (Fin (2 * n + k)) // #A = n} → Fin (k + 1)) :
    ∃ A B, Disjoint A.1 B.1 ∧ c A = c B := by
  obtain ⟨x, hx⟩ := exists_generalPosition_sphere (k + 1) (2 * n + k)
  let U (i : Fin (k + 1)) : Set (Sphere (k + 1)) := hemisphereCenters x {A | ∃ h, c ⟨A, h⟩ = i}
  have hU (i) : IsOpen (U i) := isOpen_hemisphereCenters x _
  let F : Set (Sphere (k + 1)) := (⋃ i, U i)ᶜ
  have hne (a : Sphere (k + 1)) : a.1 ≠ 0 := fun h ↦ by
    simpa [h] using mem_sphere_zero_iff_norm.1 a.2
  -- a point whose hemisphere contains `n` of the points is in some `U i`
  have hmem (a : Sphere (k + 1)) (ha : n ≤ #{i | 0 < ⟪a.1, (x i).1⟫}) : a ∉ F := fun haF ↦ by
    obtain ⟨A, hA, hAn⟩ := exists_subset_card_eq ha
    exact haF (Set.mem_iUnion.2 ⟨c ⟨A, hAn⟩, A, ⟨hAn, rfl⟩, fun i hi ↦ (mem_filter.1 (hA hi)).2⟩)
  obtain ⟨j, a, ha, ha'⟩ := BorsukUlam.exists_antipodal_mem_of_open_or_closed
    (Fin.cons F U : Fin (k + 1 + 1) → Set (Sphere (k + 1)))
    (Fin.cases (.inr (isOpen_iUnion hU).isClosed_compl) fun i ↦ .inl (by simpa using hU i))
    (Set.eq_univ_of_forall fun a ↦ by
      rcases em (a ∈ ⋃ i, U i) with h | h
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
        exact Set.mem_iUnion.2 ⟨i.succ, by simpa using hi⟩
      · exact Set.mem_iUnion.2 ⟨0, h⟩)
  induction j using Fin.cases with
  | zero =>
    rw [Fin.cons_zero] at ha ha'
    exact ((le_card_hemisphere_or (hx a.1 (hne a))).elim (hmem a · ha) (hmem (-a) · ha')).elim
  | succ i =>
    rw [Fin.cons_succ] at ha ha'
    obtain ⟨A, ⟨hAn, hA⟩, haA⟩ := ha
    obtain ⟨B, ⟨hBn, hB⟩, haB⟩ := ha'
    refine ⟨⟨A, hAn⟩, ⟨B, hBn⟩, disjoint_left.2 fun l hl hl' ↦ ?_, hA.trans hB.symm⟩
    have h1 := haA l hl
    have h2 := haB l hl'
    rw [coe_neg_sphere, inner_neg_left] at h2
    linarith

/-- **Kneser's conjecture for the chromatic number**: for `n ≥ 1` the Kneser graph of the
`n`-element subsets of a set with `2n + k` elements has chromatic number `k + 2`. The lower bound is
the Theorem of J. E. Greene, *A new short proof of Kneser's conjecture* (2002), with the proof of
the paper. -/
theorem chromaticNumber_kneserGraph_of_generalPosition {n k : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.kneserGraph (Fin (2 * n + k)) n).chromaticNumber = (k + 2 : ℕ) := by
  refine le_antisymm ?_ ?_
  · have h := SimpleGraph.colorable_kneserGraph_fin hn (Nat.le_add_right (2 * n) k)
    rw [Nat.add_sub_cancel_left] at h
    exact h.chromaticNumber_le
  · by_contra h
    obtain ⟨C⟩ : (SimpleGraph.kneserGraph (Fin (2 * n + k)) n).Colorable (k + 1) :=
      SimpleGraph.chromaticNumber_le_iff_colorable.1
        (Order.le_of_lt_add_one (by exact_mod_cast not_le.1 h))
    obtain ⟨A, B, hAB, h⟩ := exists_disjoint_eq_of_generalPosition C
    exact C.valid ((SimpleGraph.kneserGraph_adj_iff_disjoint hn A B).2 hAB) h

end TopComb
