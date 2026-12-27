module

public import TopComb.Convex.GeneralPositionBisection
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Hyperplanes that bisect sets of odd size

Let `A₁, …, A_d ⊆ ℝ^d` be disjoint finite sets of odd size whose union is in general position. A
hyperplane that bisects all of them contains exactly one point of each set, and it is the affine
hull of these `d` points (`TopComb.Transversal.existsUnique_mem_of_bisecting`,
`TopComb.Transversal.hyperplane_eq_affineSpan_of_bisecting`). Hence there are only finitely many
such hyperplanes (`TopComb.Transversal.finite_bisecting_hyperplanes`), and by the ham sandwich
theorem there is at least one if `d ≥ 1`.

A hyperplane bisects `A` if each of its open sides contains at most `|A|/2` points of `A`; for a set
of odd size some point lies on the hyperplane, by parity.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 1.4.
-/

public section

open Finset Module
open scoped RealInnerProductSpace

namespace TopComb.Transversal

variable {d : ℕ}

/-- A hyperplane contains at most `d` points of a finite set in general position. -/
theorem InGeneralPosition.card_hyperplane_le {U : Finset (Pt d)} (hU : InGeneralPosition U)
    {u : Pt d} (hu : u ≠ 0) (c : ℝ) : #{x ∈ U | ⟪u, x⟫ = c} ≤ d := by
  by_contra! h
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
  exact not_forall_inner_eq_of_affineIndependent hcard
    (hU S (hS.trans (filter_subset _ _)) hcard.le) hu c fun x hx => (mem_filter.1 (hS hx)).2

/-- A hyperplane that bisects a finite set of odd size contains a point of the set. -/
theorem filter_inner_eq_nonempty_of_odd {A : Finset (Pt d)} (hA : Odd #A) {u : Pt d} {c : ℝ}
    (h1 : 2 * #{x ∈ A | c < ⟪u, x⟫} ≤ #A) (h2 : 2 * #{x ∈ A | ⟪u, x⟫ < c} ≤ #A) :
    {x ∈ A | ⟪u, x⟫ = c}.Nonempty := by
  rw [← card_pos]
  have := card_sides_add A u c
  obtain ⟨k, hk⟩ := hA
  omega

variable {A : Fin d → Finset (Pt d)} {u : Pt d} {c : ℝ}

private theorem card_filter_eq_one (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hodd : ∀ i, Odd #(A i)) (hgp : InGeneralPosition (univ.biUnion A)) (hu : u ≠ 0)
    (hb : ∀ i, 2 * #{x ∈ A i | c < ⟪u, x⟫} ≤ #(A i) ∧ 2 * #{x ∈ A i | ⟪u, x⟫ < c} ≤ #(A i)) :
    (∀ i, #{x ∈ A i | ⟪u, x⟫ = c} = 1) ∧ #{x ∈ univ.biUnion A | ⟪u, x⟫ = c} = d := by
  have hsum : #{x ∈ univ.biUnion A | ⟪u, x⟫ = c} = ∑ i, #{x ∈ A i | ⟪u, x⟫ = c} := by
    rw [filter_biUnion, card_biUnion]
    exact fun i _ j _ hij => disjoint_filter_filter (hdisj hij)
  have hge : ∀ i ∈ univ, 1 ≤ #{x ∈ A i | ⟪u, x⟫ = c} := fun i _ =>
    card_pos.2 (filter_inner_eq_nonempty_of_odd (hodd i) (hb i).1 (hb i).2)
  have hle := hgp.card_hyperplane_le hu c
  rw [hsum] at hle ⊢
  have h1 : ∑ _i : Fin d, 1 = d := by simp
  have h2 : ∑ _i : Fin d, 1 ≤ ∑ i, #{x ∈ A i | ⟪u, x⟫ = c} := sum_le_sum hge
  have h3 := (sum_eq_sum_iff_of_le hge).1 (by omega)
  exact ⟨fun i => (h3 i (mem_univ i)).symm, by omega⟩

/-- A hyperplane that bisects `d` disjoint sets of odd size in `ℝ^d` with union in general position
contains exactly one point of each set. -/
theorem existsUnique_mem_of_bisecting (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hodd : ∀ i, Odd #(A i)) (hgp : InGeneralPosition (univ.biUnion A)) (hu : u ≠ 0)
    (hb : ∀ i, 2 * #{x ∈ A i | c < ⟪u, x⟫} ≤ #(A i) ∧ 2 * #{x ∈ A i | ⟪u, x⟫ < c} ≤ #(A i))
    (i : Fin d) : ∃! x, x ∈ A i ∧ ⟪u, x⟫ = c := by
  obtain ⟨x, hx⟩ := card_eq_one.1 ((card_filter_eq_one hdisj hodd hgp hu hb).1 i)
  have h : ∀ y, y ∈ A i ∧ ⟪u, y⟫ = c ↔ y = x := fun y => by
    simpa using Finset.ext_iff.1 hx y
  exact ⟨x, (h x).2 rfl, fun y hy => (h y).1 hy⟩

/-- A hyperplane that bisects `d` disjoint sets of odd size in `ℝ^d` with union in general position
is the affine hull of the points of these sets that it contains. -/
theorem hyperplane_eq_affineSpan_of_bisecting
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hodd : ∀ i, Odd #(A i)) (hgp : InGeneralPosition (univ.biUnion A)) (hu : u ≠ 0)
    (hb : ∀ i, 2 * #{x ∈ A i | c < ⟪u, x⟫} ≤ #(A i) ∧ 2 * #{x ∈ A i | ⟪u, x⟫ < c} ≤ #(A i)) :
    {x | ⟪u, x⟫ = c} =
      (affineSpan ℝ (({x ∈ univ.biUnion A | ⟪u, x⟫ = c} : Finset (Pt d)) : Set (Pt d)) :
        Set (Pt d)) := by
  set P : Finset (Pt d) := {x ∈ univ.biUnion A | ⟪u, x⟫ = c} with hP
  have hcard : #P = d := (card_filter_eq_one hdisj hodd hgp hu hb).2
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · exact absurd (Subsingleton.elim u 0) hu
    · exact h
  obtain ⟨p, hp⟩ := card_pos.1 (hcard ▸ hd)
  have hpc : ⟪u, p⟫ = c := (mem_filter.1 hp).2
  let H : AffineSubspace ℝ (Pt d) := AffineSubspace.mk' p (ℝ ∙ u)ᗮ
  have hH : ∀ x, x ∈ H ↔ ⟪u, x⟫ = c := fun x => by
    rw [AffineSubspace.mem_mk', Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub,
      inner_sub_right, hpc, sub_eq_zero]
  have hle : affineSpan ℝ (P : Set (Pt d)) ≤ H :=
    affineSpan_le.2 fun x hx => (hH x).2 (mem_filter.1 hx).2
  have hind : AffineIndependent ℝ ((↑) : P → Pt d) :=
    hgp P (filter_subset _ _) (by omega)
  have hdir : (affineSpan ℝ (P : Set (Pt d))).direction = H.direction := by
    refine Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) ?_
    have h1 : finrank ℝ (vectorSpan ℝ (P : Set (Pt d))) = d - 1 := by
      have he : Set.range ((↑) : P → Pt d) = (P : Set (Pt d)) := Subtype.range_coe
      exact (congrArg (fun S : Set (Pt d) => finrank ℝ (vectorSpan ℝ S)) he).symm.trans
        (hind.finrank_vectorSpan (n := d - 1) (by rw [Fintype.card_coe]; omega))
    have h3 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton hu, finrank_euclideanSpace_fin] at h3
    rw [direction_affineSpan, h1, AffineSubspace.direction_mk']
    omega
  rw [AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir
    ⟨p, subset_affineSpan ℝ _ (mem_coe.2 hp)⟩ hle]
  ext x
  exact (hH x).symm

/-- **There are only finitely many hyperplanes that bisect `d` disjoint sets of odd size** in `ℝ^d`,
if the union of the sets is in general position. -/
theorem finite_bisecting_hyperplanes (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hodd : ∀ i, Odd #(A i)) (hgp : InGeneralPosition (univ.biUnion A)) :
    {H : Set (Pt d) | ∃ (u : Pt d) (c : ℝ), u ≠ 0 ∧ H = {x | ⟪u, x⟫ = c} ∧
      ∀ i, 2 * #{x ∈ A i | c < ⟪u, x⟫} ≤ #(A i) ∧
        2 * #{x ∈ A i | ⟪u, x⟫ < c} ≤ #(A i)}.Finite := by
  refine ((finite_toSet (univ.biUnion A).powerset).image
    fun P : Finset (Pt d) => (affineSpan ℝ (P : Set (Pt d)) : Set (Pt d))).subset ?_
  rintro _ ⟨u, c, hu, rfl, hb⟩
  exact ⟨_, mem_coe.2 (mem_powerset.2 (filter_subset _ _)),
    (hyperplane_eq_affineSpan_of_bisecting hdisj hodd hgp hu hb).symm⟩

end TopComb.Transversal
