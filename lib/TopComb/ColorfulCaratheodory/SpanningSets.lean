module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Combinatorics.Matroid.Closure
public import Mathlib.Combinatorics.Matroid.Rank.ENat
import TopComb.Convex.VeryColorfulCaratheodory

/-!
# The matroid colorful Carathéodory theorem with spanning sets

Let `A v`, `v ∈ V`, be finitely many vectors in a real vector space of dimension `d`, and let `M` be
a matroid on `V`. If `0 ∈ conv A(U)` for every spanning set `U` of `M` whose complement has rank at
most `d`, then `0 ∈ conv A(I)` for some independent set `I`
(`TopComb.exists_indep_zero_mem_convexHull_of_spanning`). This is Theorem 1.5 of arXiv:2607.06172,
which goes back to Corollary 1.4 of G. Kalai and R. Meshulam, *A topological colorful Helly theorem*
(2005).

The proof is direct. Choose a basis `B` such that the point `z` of `conv A(B)` closest to `0` has
minimal norm, and suppose `z ≠ 0`. By Carathéodory's theorem `z` is a positive combination of
affinely independent vectors `A v`, `v ∈ S`, with `S ⊆ B`. They lie on the hyperplane
`⟪z, ·⟫ = |z|²`, so they are linearly independent and `|S| ≤ d`. The set `U` of the elements that
are in `B` or not in the closure of `S` is spanning, and its complement lies in the closure of `S`.
So `0 ∈ conv A(U)`, and there is `y ∈ U` with `⟪z, A y⟫ < |z|²`. As `z` is the closest point of
`conv A(B)`, the element `y` is not in `B`, hence not in the closure of `S`, and there is a basis
that contains `S` and `y`. The convex hull of its vectors contains a point closer to `0` than `z`.

## References

* P. V. M. Blagojević, R. N. Karasev, B. Zsigri, *Cone and constrained colorful Carathéodory
  theorems*, arXiv:2607.06172.
* G. Kalai, R. Meshulam, *A topological colorful Helly theorem*, Adv. Math. 191 (2005), 305–311.
-/

@[expose] public section

noncomputable section

open Module Set
open scoped RealInnerProductSpace

namespace TopComb

/-- The theorem in a Euclidean space. -/
private theorem exists_indep_zero_mem_aux {V E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Finite V] (A : V → E) (M : Matroid V)
    (h : ∀ U, M.Spanning U → M.eRk (M.E \ U) ≤ finrank ℝ E → (0 : E) ∈ convexHull ℝ (A '' U)) :
    ∃ I : Set V, M.Indep I ∧ (0 : E) ∈ convexHull ℝ (A '' I) := by
  -- the closest point of the hulls of the bases
  let T : Set E := ⋃ B ∈ {B | M.IsBase B}, convexHull ℝ (A '' B)
  have hT : IsCompact T := (Set.toFinite _).isCompact_biUnion fun B _ =>
    (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
  have hTne : T.Nonempty := by
    obtain ⟨B, hB⟩ := M.exists_isBase
    have h1 : B.Nonempty := by
      by_contra hBe
      rw [not_nonempty_iff_eq_empty] at hBe
      subst hBe
      have h2 := h ∅ hB.spanning (by
        rw [sdiff_empty, M.eRk_ground, ← hB.encard_eq_eRank]
        simp)
      simp at h2
    exact ((h1.image A).convexHull).mono fun x hx => mem_iUnion₂.2 ⟨B, hB, hx⟩
  obtain ⟨z, hzT, hmin⟩ := hT.exists_isMinOn hTne continuous_norm.continuousOn
  obtain ⟨B, hB, hzB⟩ := mem_iUnion₂.1 hzT
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨B, hB.indep, hzB⟩
  exfalso
  have hpos : 0 < ‖z‖ ^ 2 := by positivity
  have hinner : ∀ B', M.IsBase B' → z ∈ convexHull ℝ (A '' B') → ∀ x ∈ B', ‖z‖ ^ 2 ≤ ⟪z, A x⟫ :=
    fun B' hB' hzB' x hx => VeryColorful.sq_le_inner_of_forall_norm_le (convex_convexHull ℝ _) hzB'
      (fun y hy => hmin (mem_iUnion₂.2 ⟨B', hB', hy⟩)) (subset_convexHull ℝ _ ⟨x, hx, rfl⟩)
  -- the carrier of `z`
  obtain ⟨κ, _, p, w, hpB, hind, hw, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hzB
  choose b hbB hbp using fun k => hpB (mem_range_self k)
  have hpz : ∀ k, ⟪z, p k⟫ = ‖z‖ ^ 2 := by
    have h1 : ∀ k, 0 ≤ ⟪z, p k⟫ - ‖z‖ ^ 2 := fun k => by
      have := hinner B hB hzB (b k) (hbB k)
      rw [hbp] at this
      linarith
    have h2 : ∑ k, w k * (⟪z, p k⟫ - ‖z‖ ^ 2) = 0 := by
      have h3 : ∑ k, w k * ⟪z, p k⟫ = ‖z‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        conv_rhs => rw [← hwz, inner_sum]
        rw [hwz]
        exact Finset.sum_congr rfl fun k _ => (real_inner_smul_right _ _ _).symm
      simp only [mul_sub, Finset.sum_sub_distrib, h3, ← Finset.sum_mul, hw1, one_mul, sub_self]
    intro k
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hw k).le (h1 k)).1 h2 k
      (Finset.mem_univ k)
    have := (mul_eq_zero.1 h3).resolve_left (hw k).ne'
    linarith
  have hlin : LinearIndependent ℝ p := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : ∑ k, c k = 0 := by
      have h2 : ∑ k, c k * ⟪z, p k⟫ = 0 := by
        simp only [← real_inner_smul_right, ← inner_sum, hc, inner_zero_right]
      simp only [hpz, ← Finset.sum_mul] at h2
      exact (mul_eq_zero.1 h2).resolve_right hpos.ne'
    exact fun k => (affineIndependent_iff.1 hind) Finset.univ c h1 hc k (Finset.mem_univ k)
  let S : Set V := range b
  have hSB : S ⊆ B := range_subset_iff.2 hbB
  have hSrk : M.eRk (M.closure S) ≤ finrank ℝ E := by
    rw [M.eRk_closure_eq]
    refine (M.eRk_le_encard S).trans ?_
    rw [show S = b '' univ from image_univ.symm]
    refine (encard_image_le b univ).trans ?_
    rw [encard_univ, ENat.card_eq_coe_fintype_card]
    exact_mod_cast hlin.fintype_card_le_finrank
  have hzS : z ∈ convexHull ℝ (A '' S) := by
    rw [← hwz]
    exact (convex_convexHull ℝ _).sum_mem (fun k _ => (hw k).le) hw1 fun k _ =>
      subset_convexHull ℝ _ ⟨b k, mem_range_self k, hbp k⟩
  -- the spanning set
  let U : Set V := B ∪ (M.E \ M.closure S)
  have hU := h U (hB.spanning.superset subset_union_left
    (union_subset hB.subset_ground sdiff_subset))
    ((M.eRk_mono fun x hx => by
      by_contra hxS
      exact hx.2 (.inr ⟨hx.1, hxS⟩)).trans hSrk)
  obtain ⟨y, hyU, hy⟩ : ∃ y ∈ U, ⟪z, A y⟫ < ‖z‖ ^ 2 := by
    by_contra! hcon
    have h1 : convexHull ℝ (A '' U) ⊆ {x | ‖z‖ ^ 2 ≤ ⟪z, x⟫} := by
      refine convexHull_min ?_ (convex_halfSpace_ge (innerₛₗ ℝ z).isLinear _)
      rintro _ ⟨y, hy, rfl⟩
      exact hcon y hy
    have h2 := h1 hU
    rw [mem_ofPred_eq, inner_zero_right] at h2
    linarith
  have hyB : y ∉ B := fun hyB => absurd (hinner B hB hzB y hyB) (not_le.2 hy)
  obtain ⟨hyE, hyS⟩ := hyU.resolve_left hyB
  have hins : M.Indep (insert y S) :=
    ((hB.indep.subset hSB).insert_indep_iff_of_notMem fun h => hyB (hSB h)).2 ⟨hyE, hyS⟩
  obtain ⟨B', hB', hB'S⟩ := hins.exists_isBase_superset
  exact absurd (hinner B' hB' (convexHull_mono (image_mono ((subset_insert y S).trans hB'S)) hzS) y
    (hB'S (mem_insert y S))) (not_le.2 hy)

/-- **The colorful Carathéodory theorem of Kalai and Meshulam for matroids** (Theorem 1.5 of
arXiv:2607.06172; G. Kalai, R. Meshulam, *A topological colorful Helly theorem* (2005)). Let `A v`,
`v ∈ V`, be finitely many vectors in a real vector space of dimension `d`, and let `M` be a matroid
on a subset of `V`. If `0` is in the convex hull of `A(U)` for every spanning set `U` of `M` whose
complement has rank at most `d`, then `0` is in the convex hull of `A(I)` for some independent set
`I`. -/
theorem exists_indep_zero_mem_convexHull_of_spanning {V E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Finite V] (A : V → E) (M : Matroid V)
    (h : ∀ U, M.Spanning U → M.eRk (M.E \ U) ≤ finrank ℝ E → (0 : E) ∈ convexHull ℝ (A '' U)) :
    ∃ I : Set V, M.Indep I ∧ (0 : E) ∈ convexHull ℝ (A '' I) := by
  let e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := LinearEquiv.ofFinrankEq _ _ (by simp)
  have he : ∀ U : Set V, (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) ∈
      convexHull ℝ ((fun v => e (A v)) '' U) ↔ (0 : E) ∈ convexHull ℝ (A '' U) := fun U => by
    have h1 : (fun v => e (A v)) '' U = e.toLinearMap '' (A '' U) := by
      rw [image_image]
      rfl
    rw [h1, ← LinearMap.image_convexHull, ← map_zero e.toLinearMap]
    exact e.injective.mem_set_image
  obtain ⟨I, hI, hI0⟩ := exists_indep_zero_mem_aux (fun v => e (A v)) M fun U hU hr =>
    (he U).2 (h U hU (by simpa using hr))
  exact ⟨I, hI, (he I).1 hI0⟩

end TopComb
