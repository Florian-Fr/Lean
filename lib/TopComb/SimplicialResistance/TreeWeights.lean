module

public import TopComb.SimplicialResistance.Simplices
public import TopComb.CriticalGroups.Order

/-!
# Weighted spanning trees and reduced Laplacians

Definition 10.10 of arXiv:2511.10749v2. A tree of positive dimension is
represented by its top faces, as in `TopComb.Laplacian.IsSpanningTree`.
For dimension `d = k + 1`, the root rows for the boundary in dimension `d`
come from a tree of dimension `k`, a single vertex when `k = 0`.
-/

@[expose] public section

noncomputable section

open Finset Matrix TopComb.Laplacian
open TopComb.SetChain (RedHom facesFin mem_facesFin bd)

namespace TopComb.SimplicialResistance

variable {V : Type*} [Fintype V] [LinearOrder V] {K : Set (Finset V)}
  (W : FaceWeight K) {k : ℕ} {U : Finset (Finset V)}

/-- The summand in Equation (55), in dimension `k + 1`. -/
def treeWeight (k : ℕ) (T : Finset (Finset V)) : ℝ :=
  (∏ t ∈ T, W t) * (Nat.card (RedHom ℤ (skeletonWith K T k) k) : ℝ) ^ 2

/-- Definition 10.10, including the degree-zero convention. -/
def weightedTrees : ℕ → ℝ
  | 0 => ∑ s ∈ facesFin K 1, W s
  | k + 1 => ∑ T ∈ spanningTrees K k, treeWeight W k T

omit [Fintype V] in
theorem treeWeight_pos {T : Finset (Finset V)} (h : IsSpanningTree K T k) :
    0 < treeWeight W k T := by
  have := h.finite
  exact mul_pos (prod_pos fun t ht => W.pos (h.subset t ht).1)
    (pow_pos (Nat.cast_pos.mpr Nat.card_pos) _)

theorem weightedTrees_pos (h : Finite (RedHom ℤ K k)) : 0 < weightedTrees W (k+1) := by
  obtain ⟨T,hT⟩ := exists_isSpanningTree h
  exact Finset.sum_pos' (fun _ h' => (treeWeight_pos W (mem_spanningTrees.mp h')).le)
    ⟨T,mem_spanningTrees.mpr hT,treeWeight_pos W hT⟩

/-- Vanishing of the reduced Betti number in degree `k - 1`, with nonempty
vertex set in degree `-1`. -/
def LowerFinite (K : Set (Finset V)) : ℕ → Prop
  | 0 => ∃ v, {v} ∈ K
  | k + 1 => Finite (RedHom ℤ K k)

/-- Order of the lower homology group, with value one in degree `-1`. -/
def lowerOrder (K : Set (Finset V)) : ℕ → ℕ
  | 0 => 1
  | k + 1 => Nat.card (RedHom ℤ K k)

omit [Fintype V] in
theorem LowerFinite.pos (h : LowerFinite K k) : 0 < lowerOrder K k := by
  cases k with
  | zero => exact one_pos
  | succ k =>
    have : Finite (RedHom ℤ K k) := h
    exact Nat.card_pos

theorem LowerFinite.trees_pos (h : LowerFinite K k) : 0 < weightedTrees W k := by
  cases k with
  | zero =>
    obtain ⟨v,hv⟩ := h
    exact Finset.sum_pos' (fun _ hs => (W.pos (mem_facesFin.mp hs).1).le)
      ⟨{v},mem_facesFin.mpr ⟨hv,card_singleton _⟩,W.pos hv⟩
  | succ k => exact weightedTrees_pos W h

/-- The rows omitted for the reduced Laplacian. -/
def Root (K : Set (Finset V)) (U : Finset (Finset V)) : ℕ → Prop
  | 0 => ∃ v, {v} ∈ K ∧ U = {{v}}
  | k + 1 => IsSpanningTree K U k

omit [Fintype V] in
theorem Root.subset (h : Root K U k) :
    ∀ u ∈ U, u ∈ SetChain.faces K (k+1) := by
  cases k with
  | zero =>
    obtain ⟨v,hv,rfl⟩ := h
    intro u hu
    rw [mem_singleton.mp hu]
    exact ⟨hv,card_singleton _⟩
  | succ k => exact (show IsSpanningTree K U k from h).subset

omit [Fintype V] in
theorem Root.independent (h : Root K U k) :
    ∀ z : Finset V →₀ ℤ, (∀ s, z s ≠ 0 → s ∈ U) → bd ℤ z = 0 → z = 0 := by
  cases k with
  | zero =>
    obtain ⟨v,_,rfl⟩ := h
    exact fun _ => eq_zero_of_singleton
  | succ k => exact (show IsSpanningTree K U k from h).eq_zero

theorem Root.torsion_ne (h : Root K U k) (hK : IsLowerSet K) : relTorsion K U k ≠ 0 := by
  cases k with
  | zero =>
    obtain ⟨v,_,rfl⟩ := h
    rw [relTorsion_singleton]
    exact one_ne_zero
  | succ k =>
    change IsSpanningTree K U k at h
    have := h.finite
    intro he
    have hh := relTorsion_mul_card hK h.subset
    rw [he,zero_mul] at hh
    exact Nat.card_pos.ne hh

theorem LowerFinite.exists_root (h : LowerFinite K k) : ∃ U, Root K U k := by
  cases k with
  | zero =>
    obtain ⟨v,hv⟩ := h
    exact ⟨{{v}},v,hv,rfl⟩
  | succ k => exact exists_isSpanningTree (S := K) (k := k) h

theorem Root.det_reduced (h : Root K U k) :
    (reducedLaplacian ℝ K U k W).det =
      (relTorsion K U k : ℝ) ^ 2 * weightedTrees W (k+1) :=
  det_reducedLaplacian ℝ W.isLowerSet h.subset h.independent W

theorem Root.det_pos (h : Root K U k) (ht : Finite (RedHom ℤ K k)) :
    0 < (reducedLaplacian ℝ K U k W).det := by
  rw [h.det_reduced W]
  exact mul_pos (sq_pos_of_ne_zero (Nat.cast_ne_zero.mpr (h.torsion_ne W.isLowerSet)))
    (weightedTrees_pos W ht)

/-- Summing the reduced determinants with the omitted-row weights gives
the product of the two tree sums, up to the lower torsion factor. -/
theorem Root.sum_reduced (h : Root K U k) :
    (lowerOrder K k : ℝ) ^ 2 *
      (∑ A ∈ (facesFin K (k+1)).powersetCard U.card,
        (∏ a ∈ A, W a) * (reducedLaplacian ℝ K A k W).det) =
      weightedTrees W k * weightedTrees W (k+1) := by
  cases k with
  | zero =>
    obtain ⟨v,hv,rfl⟩ := h
    rw [lowerOrder, Nat.cast_one, one_pow, one_mul, card_singleton, powersetCard_one,
      sum_map, weightedTrees, Finset.sum_mul]
    refine sum_congr rfl fun s hs => ?_
    obtain ⟨hs,hsc⟩ := mem_facesFin.mp hs
    obtain ⟨u,rfl⟩ := card_eq_one.mp hsc
    have hr : Root K {{u}} 0 := ⟨u,hs,rfl⟩
    change (∏ a ∈ ({{u}} : Finset (Finset V)), W a) *
      (reducedLaplacian ℝ K {{u}} 0 W).det = _
    rw [prod_singleton, hr.det_reduced W, relTorsion_singleton, Nat.cast_one, one_pow, one_mul]
  | succ k =>
    change IsSpanningTree K U k at h
    have ht : spanningTrees K k ⊆ (facesFin K (k+1+1)).powersetCard U.card := by
      intro A ha
      rw [mem_spanningTrees] at ha
      exact mem_powersetCard.mpr ⟨fun a h' => mem_facesFin.mpr (ha.subset a h'),
        (h.card_le W.isLowerSet ha.subset ha.eq_zero).antisymm
          (ha.card_le W.isLowerSet h.subset h.eq_zero)⟩
    rw [lowerOrder, weightedTrees, Finset.sum_mul, Finset.mul_sum]
    symm
    refine (sum_congr rfl fun A ha => ?_).trans (sum_subset ht fun A ha hn => ?_)
    · rw [mem_spanningTrees] at ha
      rw [mul_left_comm ((Nat.card (RedHom ℤ K k) : ℝ) ^ 2),
        simplicial_matrix_tree ℝ W.isLowerSet ha.subset ha.eq_zero W]
      exact mul_assoc _ _ _
    · obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
      have hA : ∀ a ∈ A, a ∈ K ∧ a.card = k+2 := fun _ h' => mem_facesFin.mp (hs h')
      by_cases hi : ∀ z : Finset V →₀ ℤ, (∀ a, z a ≠ 0 → a ∈ A) → bd ℤ z = 0 → z = 0
      · have hz : Nat.card (RedHom ℤ (skeletonWith K A k) k) = 0 := by
          by_contra he
          exact hn (mem_spanningTrees.mpr ⟨hA,hi,Nat.finite_of_card_ne_zero he⟩)
        rw [mul_left_comm ((Nat.card (RedHom ℤ K k) : ℝ) ^ 2),
          simplicial_matrix_tree ℝ W.isLowerSet hA hi W, hz,
          Nat.cast_zero, zero_pow two_ne_zero, zero_mul, mul_zero]
      · push Not at hi
        obtain ⟨z,hz,hb,hnz⟩ := hi
        have hs' : U ⊆ facesFin K (k+1+1) := fun _ h' => mem_facesFin.mpr (h.subset _ h')
        rw [det_reducedLaplacian_eq_zero ℝ W.isLowerSet hs hs' hc h.eq_zero hz hb hnz,
          mul_zero, mul_zero]

end TopComb.SimplicialResistance
