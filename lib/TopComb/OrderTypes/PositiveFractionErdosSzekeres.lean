module

public import Mathlib.Analysis.Convex.Independent
public import PaperLib.Topology.Dimension.GeneralPosition
public import TopComb.OrderTypes.SameTypeLemma
import TopComb.Convex.RainbowPartition
import TopComb.Incidences.ErdosSzekeres
import TopComb.OrderTypes.ConvexPosition

/-!
# The positive-fraction Erdős–Szekeres theorem

Let `k ≥ 2` and `n = C(2k - 4, k - 2) + 1`. Every set of at least `n` points in general position in
the plane contains `k` disjoint subsets, each with a positive fraction of the points that depends
only on `k`, such that every transversal of the `k` subsets is convex independent.

The set is divided into `n` parts of the same size, up to less than `n` points that are left out. By
the same-type lemma the parts contain subsets of proportional size with same-type transversals. The
theorem of Erdős and Szekeres is applied to one transversal and gives `k` of the parts. Convex
independence depends only on the order type, so it holds for all transversals of these parts.

## Main results

* `TopComb.OrderTypes.inGeneralPosition_plane_iff`: a finite set in the plane is in general position
  if and only if no three of its points are collinear.
* `TopComb.OrderTypes.exists_disjoint_subsets_convexIndependent`: **the positive-fraction
  Erdős–Szekeres theorem** of I. Bárány and P. Valtr, with an explicit constant.

## References

* I. Bárány, P. Valtr, *A positive fraction Erdős–Szekeres theorem*, Discrete Comput. Geom. 19
  (1998), 335–342.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Theorem 9.3.3.
-/

public section

noncomputable section

open Finset Function

namespace TopComb.OrderTypes

open TopComb.Transversal

variable {ι : Type*} {d : ℕ}

/-- Different points of a set in general position form a family in general position. -/
theorem inGeneralPosition_of_injective {X : Finset (Pt d)} (hX : InGeneralPosition X)
    {y : ι → Pt d} (hy : Injective y) (hyX : ∀ i, y i ∈ X) :
    EuclideanSpace.InGeneralPosition y := by
  classical
  intro s hs
  let f : s ↪ s.image y :=
    ⟨fun i => ⟨y i, mem_image_of_mem y i.2⟩,
      fun i j hij => Subtype.ext (hy (congrArg Subtype.val hij))⟩
  have h1 := (hX (s.image y) (image_subset_iff.2 fun i _ => hyX i)
    (card_image_le.trans hs)).comp_embedding f
  exact h1

/-- **General position in the plane**: any at most three points of a finite set are affinely
independent if and only if no three points of the set are collinear. -/
theorem inGeneralPosition_plane_iff {X : Finset (Pt 2)} : InGeneralPosition X ↔
    ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z} := by
  classical
  constructor
  · intro h x hx y hy z hz hxy hxz hyz
    have h1 := inGeneralPosition_of_injective h (y := ![x, y, z])
      (injective_iff_pairwise_ne.2 fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp_all [Function.onFun, eq_comm])
      fun i => by fin_cases i <;> simp [hx, hy, hz]
    rw [← affineIndependent_iff_not_collinear_set]
    exact affineIndependent_comp_of_inGeneralPosition h1 (g := id) injective_id (by simp)
  · intro h S hS hcard
    have hcard' : #S ≤ 3 := hcard
    interval_cases hS' : #S
    · have : IsEmpty S := isEmpty_coe_sort.2 (card_eq_zero.1 hS')
      exact affineIndependent_of_subsingleton ℝ _
    · obtain ⟨x, rfl⟩ := card_eq_one.1 hS'
      have : Subsingleton ({x} : Finset (Pt 2)) :=
        ⟨fun a b => Subtype.ext ((mem_singleton.1 a.2).trans (mem_singleton.1 b.2).symm)⟩
      exact affineIndependent_of_subsingleton ℝ _
    · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hS'
      have h1 := (affineIndependent_of_ne ℝ hxy).range
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty] at h1
      exact h1.mono fun a ha => by simpa [or_comm] using ha
    · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 hS'
      have h1 := (affineIndependent_iff_not_collinear_set.2
        (h x (hS (by simp)) y (hS (by simp)) z (hS (by simp)) hxy hxz hyz)).range
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
        Set.union_empty] at h1
      exact h1.mono fun a ha => by simpa [or_comm, or_left_comm] using ha

/-- **The positive-fraction Erdős–Szekeres theorem** (I. Bárány and P. Valtr). Let `k ≥ 2` and
`n = C(2k - 4, k - 2) + 1`. Every set `X` of at least `n` points in general position in the plane
contains `k` disjoint subsets `Y i` with `|Y i| ≥ c |X|`, where `1 / c = 2 n 2^(3 C(n - 1, 2))`,
such that every transversal of the sets `Y i` is convex independent. -/
theorem exists_disjoint_subsets_convexIndependent {k n : ℕ} (hk : 2 ≤ k)
    (hn : n = (2 * k - 4).choose (k - 2) + 1) {X : Finset (Pt 2)} (hX : InGeneralPosition X)
    (hnX : n ≤ #X) : ∃ Y : Fin k → Finset (Pt 2), (∀ i, Y i ⊆ X) ∧ Pairwise (Disjoint on Y) ∧
      (∀ i, #X ≤ 2 * n * 2 ^ (3 * (n - 1).choose 2) * #(Y i)) ∧
        ∀ y : Fin k → Pt 2, (∀ i, y i ∈ Y i) → ConvexIndependent ℝ y := by
  classical
  have hn0 : 0 < n := by omega
  set q := #X / n with hq
  have hq0 : 0 < q := Nat.div_pos hnX hn0
  -- `n` disjoint subsets with `q` points
  obtain ⟨f⟩ : Nonempty (Fin n × Fin q ↪ X) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]
    exact Nat.mul_div_le _ _)
  let P : Fin n → Finset (Pt 2) := fun i => univ.image fun j => (f (i, j) : Pt 2)
  have hP : ∀ i, #(P i) = q := fun i => by
    rw [card_image_of_injective, card_univ, Fintype.card_fin]
    intro j j' h
    exact (Prod.ext_iff.1 (f.injective (Subtype.ext h))).2
  have hPX : ∀ i, P i ⊆ X := fun i => image_subset_iff.2 fun j _ => (f (i, j)).2
  have hPd : Pairwise (Disjoint on P) := fun i i' hii => disjoint_left.2 fun x hx hx' => by
    obtain ⟨j, -, rfl⟩ := mem_image.1 hx
    obtain ⟨j', -, h⟩ := mem_image.1 hx'
    exact hii (Prod.ext_iff.1 (f.injective (Subtype.ext h))).1.symm
  -- subsets with same-type transversals
  obtain ⟨Z, hZ, hcard, hsame⟩ := exists_subset_hasSameTypeTransversals hPd
    (hX.mono (biUnion_subset.2 fun i _ => hPX i))
  simp only [hP, Fintype.card_fin] at hcard
  have hZne : ∀ i, (Z i).Nonempty := fun i => card_pos.1 (Nat.pos_of_ne_zero fun h => by
    have := hcard i
    rw [h, mul_zero] at this
    omega)
  have hZd : Pairwise (Disjoint on Z) := fun i j hij =>
    disjoint_of_subset_left (hZ i) (disjoint_of_subset_right (hZ j) (hPd hij))
  have hinj : ∀ y : Fin n → Pt 2, (∀ i, y i ∈ Z i) → Injective y := fun y hy i j hij => by
    by_contra h
    exact disjoint_left.1 (hZd h) (hy i) (hij ▸ hy j)
  have hZX : ∀ i, Z i ⊆ X := fun i => (hZ i).trans (hPX i)
  -- the Erdős–Szekeres theorem for one transversal
  choose z hz using hZne
  have hzX : univ.image z ⊆ X := image_subset_iff.2 fun i _ => hZX i (hz i)
  obtain ⟨S, hS, hSk, hSc⟩ := Incidences.erdos_szekeres hk (univ.image z)
    (inGeneralPosition_plane_iff.1 (hX.mono hzX))
    (by rw [card_image_of_injective _ (hinj z hz), card_univ, Fintype.card_fin]; omega)
  let e : Fin k ≃ S := (S.equivFinOfCardEq hSk).symm
  choose t _ ht using fun i => mem_image.1 (hS (e i).2)
  have hzt : z ∘ t = fun i => (e i : Pt 2) := funext ht
  have htinj : Injective t := Injective.of_comp (f := z) (by
    rw [hzt]
    exact Subtype.val_injective.comp e.injective)
  have hzc : ConvexIndependent ℝ (z ∘ t) := by
    rw [hzt]
    exact hSc.comp_embedding e.toEmbedding
  have hq2 : #X ≤ 2 * n * q := by
    have h1 := Nat.lt_div_mul_add (a := #X) hn0
    rw [← hq] at h1
    nlinarith
  refine ⟨fun i => Z (t i), fun i => hZX _, fun i j hij => hZd (htinj.ne hij), fun i => ?_,
    fun y hy => ?_⟩
  · rw [mul_assoc (2 * n)]
    exact hq2.trans (Nat.mul_le_mul_left _ (hcard (t i)))
  · have h1 := (hsame.comp (fun i => coe_nonempty.2 ⟨z i, hz i⟩) htinj)
      (y := z ∘ t) (y' := y) (fun i => hz (t i)) hy
    have h2 : ∀ w : Fin k → Pt 2, (∀ i, w i ∈ Z (t i)) → EuclideanSpace.InGeneralPosition w :=
      fun w hw => inGeneralPosition_of_injective hX (fun i j hij => by
        by_contra h
        exact disjoint_left.1 (hZd (htinj.ne h)) (hw i) (hij ▸ hw j)) fun i => hZX _ (hw i)
    exact (convexIndependent_iff_of_orderType_eq_of_inGeneralPosition h1
      (h2 _ fun i => hz (t i)) (h2 y hy)).1 hzc

end TopComb.OrderTypes
