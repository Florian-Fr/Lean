module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TopComb.MatroidGeometry.PartitionMatroid
import TopComb.ColorfulCaratheodory.SpanningSets
import TopComb.ColorfulCaratheodory.Vectors
import TopComb.Convex.VeryColorfulCaratheodory
import TopComb.MatroidGeometry.BasisCoverings

/-!
# Colorful Carathéodory theorems with bases and cocircuits of a matroid

Let `M` be a matroid on a finite set and `A v` vectors in a real vector space of dimension `d`. The
theorems give a base `B` of `M` such that `0 ∈ conv A(B)`.

* `exists_isBase_zero_mem_convexHull_of_isCocircuit`: **it suffices that `0 ∈ conv A(B ∪ C)` for all
  bases `B` and all cocircuits `C` of `M`**, if the rank of `M` is at least `d + 1`. This is a form
  of the theorem of Kalai and Meshulam, see `TopComb.ColorfulCaratheodory.SpanningSets`. The
  condition on the rank cannot be omitted, see
  `TopComb.TropicalConvexity.exists_matroid_forall_isBase_notMem_convexHull`.
* `exists_isBase_mem_zero_mem_convexHull_of_spanning`: **let `0 ∈ conv A(S)` for every spanning set
  `S` whose complement has rank at most `d`. Then for every element `e` that is not a loop there is
  a base `B` with `e ∈ B` and `0 ∈ conv A(B)`.** The version for bases and cocircuits is
  `exists_isBase_mem_zero_mem_convexHull_of_isCocircuit`.
* `exists_isBase_zero_mem_convexHull_of_two_le_encard_inter`: if the rank is at least `d + 1`, it
  suffices that `0 ∈ conv A(S)` for every set `S` that meets every base in at least two elements.
* `exists_colorful_zero_mem_convexHull_of_union_transversal`: the case of partition matroids, a
  strong form of the colorful Carathéodory theorem of Bárány.

## Proof of the theorem with a prescribed element

Replace `A e` by a small positive multiple. This does not change which sets have `0` in the convex
hull of their vectors, and the vector of `e` is closer to `0` than the convex hull of every set `S`
with `0 ∉ conv A(S)`. Suppose that `0 ∉ conv A(B)` for all bases `B` that contain `e`, and choose
such a base `B` where the point `z` of `conv A(B)` closest to `0` has minimal norm. Write `z` as a
convex combination of linearly independent vectors of a set `S ⊆ B`. As `z` is closer to `0` than
the convex hull of every set without `e`, the set `S` contains `e`. So the exchange of the proof of
`exists_indep_zero_mem_convexHull_of_spanning`, which does not change `S`, does not remove `e`.

## References

* G. Loho, R. Sanyal, *Tropical Carathéodory with Matroids*, arXiv:1912.11262.
* G. Kalai, R. Meshulam, *A topological colorful Helly theorem*, Adv. Math. 191 (2005), 305–311.
* I. Bárány, *A generalization of Carathéodory's theorem*, Discrete Math. 40 (1982), 141–152.
-/

@[expose] public section

noncomputable section

open Module Set TopComb.MatroidGeometry
open scoped RealInnerProductSpace

namespace TopComb

variable {V E : Type*}

/-! ### A prescribed element -/

/-- Multiples with positive factors do not change if `0` is in the convex hull. -/
private theorem zero_mem_convexHull_smul [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [Finite V] (A : V → E) (c : V → ℝ) (hc : ∀ v, 0 < c v) {S : Set V}
    (h : (0 : E) ∈ convexHull ℝ (A '' S)) :
    (0 : E) ∈ convexHull ℝ ((fun v => c v • A v) '' S) := by
  obtain ⟨s, rfl⟩ := (toFinite S).exists_finset_coe
  by_contra h0
  obtain ⟨φ, hφ⟩ := (zero_notMem_convexHull_iff _ s).1 h0
  refine (zero_notMem_convexHull_iff A s).2 ⟨φ, fun v hv => ?_⟩ h
  have h1 := hφ v hv
  rw [map_smul, smul_eq_mul] at h1
  exact pos_of_mul_pos_right h1 (hc v).le

/-- There is a positive lower bound for the distance of `0` to all convex hulls that do not contain
`0`. -/
private theorem exists_pos_forall_le_norm [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite V]
    (A : V → E) : ∃ δ > 0, ∀ S : Set V, (0 : E) ∉ convexHull ℝ (A '' S) →
      ∀ x ∈ convexHull ℝ (A '' S), δ ≤ ‖x‖ := by
  have h1 : ∀ S : Set V, ∃ δ > 0, (0 : E) ∉ convexHull ℝ (A '' S) →
      ∀ x ∈ convexHull ℝ (A '' S), δ ≤ ‖x‖ := fun S => by
    by_cases h : (0 : E) ∈ convexHull ℝ (A '' S)
    · exact ⟨1, one_pos, fun h0 => absurd h h0⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (((toFinite S).image A).isCompact_convexHull
      (𝕜 := ℝ)).isClosed.isOpen_compl 0 h
    refine ⟨δ, hδ, fun _ x hx => ?_⟩
    by_contra! hlt
    exact hball (mem_ball_zero_iff.2 hlt) hx
  choose δ hδ h using h1
  obtain ⟨S₀, hS₀⟩ := Finite.exists_min δ
  exact ⟨δ S₀, hδ S₀, fun S hS x hx => (hS₀ S).trans (h S hS x hx)⟩

/-- The theorem in a Euclidean space, if the vector of `e` is short. -/
private theorem exists_isBase_mem_aux [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite V] (A : V → E) (M : Matroid V) {e : V} (he : M.IsNonloop e)
    (hshort : ∀ S : Set V, e ∉ S → (0 : E) ∉ convexHull ℝ (A '' S) →
      ∀ x ∈ convexHull ℝ (A '' S), ‖A e‖ < ‖x‖)
    (h : ∀ S, M.Spanning S → M.eRk (M.E \ S) ≤ finrank ℝ E → (0 : E) ∈ convexHull ℝ (A '' S)) :
    ∃ B : Set V, M.IsBase B ∧ e ∈ B ∧ (0 : E) ∈ convexHull ℝ (A '' B) := by
  by_contra! hcon
  -- the closest point of the hulls of the bases that contain `e`
  let T : Set E := ⋃ B ∈ {B | M.IsBase B ∧ e ∈ B}, convexHull ℝ (A '' B)
  have hT : IsCompact T := (Set.toFinite _).isCompact_biUnion fun B _ =>
    (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
  have hTe : ∀ B, M.IsBase B → e ∈ B → A e ∈ convexHull ℝ (A '' B) := fun B _ heB =>
    subset_convexHull ℝ _ ⟨e, heB, rfl⟩
  have hTne : T.Nonempty := by
    obtain ⟨B, hB, heB⟩ := he.exists_mem_isBase
    exact ⟨A e, mem_iUnion₂.2 ⟨B, ⟨hB, heB⟩, hTe B hB heB⟩⟩
  obtain ⟨z, hzT, hmin⟩ := hT.exists_isMinOn hTne continuous_norm.continuousOn
  obtain ⟨B, ⟨hB, heB⟩, hzB⟩ := mem_iUnion₂.1 hzT
  have hz : z ≠ 0 := fun h0 => hcon B hB heB (h0 ▸ hzB)
  have hpos : 0 < ‖z‖ ^ 2 := by positivity
  have hinner : ∀ B', M.IsBase B' → e ∈ B' → z ∈ convexHull ℝ (A '' B') →
      ∀ x ∈ B', ‖z‖ ^ 2 ≤ ⟪z, A x⟫ :=
    fun B' hB' heB' hzB' x hx => VeryColorful.sq_le_inner_of_forall_norm_le (convex_convexHull ℝ _)
      hzB' (fun y hy => hmin (mem_iUnion₂.2 ⟨B', ⟨hB', heB'⟩, hy⟩))
      (subset_convexHull ℝ _ ⟨x, hx, rfl⟩)
  -- the carrier of `z`
  obtain ⟨κ, _, p, w, hpB, hind, hw, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hzB
  choose b hbB hbp using fun k => hpB (mem_range_self k)
  have hpz : ∀ k, ⟪z, p k⟫ = ‖z‖ ^ 2 := by
    have h1 : ∀ k, 0 ≤ ⟪z, p k⟫ - ‖z‖ ^ 2 := fun k => by
      have := hinner B hB heB hzB (b k) (hbB k)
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
  -- the carrier contains `e`
  have heS : e ∈ S := by
    by_contra heS
    have h1 := hshort S heS (fun h0 => hcon B hB heB (convexHull_mono (image_mono hSB) h0)) z hzS
    exact absurd (hmin (mem_iUnion₂.2 ⟨B, ⟨hB, heB⟩, hTe B hB heB⟩)) (not_le.2 h1)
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
  have hyB : y ∉ B := fun hyB => absurd (hinner B hB heB hzB y hyB) (not_le.2 hy)
  obtain ⟨hyE, hyS⟩ := hyU.resolve_left hyB
  have hins : M.Indep (insert y S) :=
    ((hB.indep.subset hSB).insert_indep_iff_of_notMem fun h => hyB (hSB h)).2 ⟨hyE, hyS⟩
  obtain ⟨B', hB', hB'S⟩ := hins.exists_isBase_superset
  have hSB' := (subset_insert y S).trans hB'S
  exact absurd (hinner B' hB' (hSB' heS) (convexHull_mono (image_mono hSB') hzS) y
    (hB'S (mem_insert y S))) (not_le.2 hy)

variable [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- **The colorful Carathéodory theorem for matroids with a prescribed element** (Corollary 2.3 of
arXiv:1912.11262). Let `A v`, `v ∈ V`, be finitely many vectors in a real vector space of dimension
`d`, and let `M` be a matroid on a subset of `V`. If `0` is in the convex hull of `A(S)` for every
spanning set `S` of `M` whose complement has rank at most `d`, then for every element `e` that is
not a loop there is a base `B` with `e ∈ B` such that `0` is in the convex hull of `A(B)`. -/
theorem exists_isBase_mem_zero_mem_convexHull_of_spanning [Finite V] (A : V → E) (M : Matroid V)
    (h : ∀ S, M.Spanning S → M.eRk (M.E \ S) ≤ finrank ℝ E → (0 : E) ∈ convexHull ℝ (A '' S))
    {e : V} (he : M.IsNonloop e) :
    ∃ B : Set V, M.IsBase B ∧ e ∈ B ∧ (0 : E) ∈ convexHull ℝ (A '' B) := by
  classical
  let L : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := LinearEquiv.ofFinrankEq _ _ (by simp)
  have hL : ∀ S : Set V, (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) ∈
      convexHull ℝ ((fun v => L (A v)) '' S) ↔ (0 : E) ∈ convexHull ℝ (A '' S) := fun S => by
    have h1 : (fun v => L (A v)) '' S = L.toLinearMap '' (A '' S) := by
      rw [image_image]
      rfl
    rw [h1, ← LinearMap.image_convexHull, ← map_zero L.toLinearMap]
    exact L.injective.mem_set_image
  -- a short multiple of the vector of `e`
  obtain ⟨δ, hδ, hδS⟩ := exists_pos_forall_le_norm fun v => L (A v)
  let t : ℝ := δ / (‖L (A e)‖ + 1)
  have ht : 0 < t := by positivity
  have hte : ‖t • L (A e)‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg (L (A e))]
  let c : V → ℝ := fun v => if v = e then t else 1
  have hc : ∀ v, 0 < c v := fun v => by
    simp only [c]
    split_ifs
    exacts [ht, one_pos]
  have hce : c e = t := by simp [c]
  obtain ⟨B, hB, heB, h0⟩ := exists_isBase_mem_aux (fun v => c v • L (A v)) M he
    (fun S heS hS x hx => by
      have h1 : (fun v => c v • L (A v)) '' S = (fun v => L (A v)) '' S :=
        image_congr fun v hv => by
          have hve : v ≠ e := fun h => heS (h ▸ hv)
          simp [c, hve]
      rw [h1] at hS hx
      rw [hce]
      exact hte.trans_le (hδS S hS x hx))
    fun S hS hr => zero_mem_convexHull_smul _ c hc ((hL S).2 (h S hS (by simpa using hr)))
  refine ⟨B, hB, heB, (hL B).1 ?_⟩
  have h1 := zero_mem_convexHull_smul _ (fun v => (c v)⁻¹) (fun v => inv_pos.2 (hc v)) h0
  simpa only [smul_smul, inv_mul_cancel₀ (hc _).ne', one_smul] using h1

/-! ### Bases and cocircuits -/

omit [FiniteDimensional ℝ E] in
/-- The condition for bases and cocircuits implies the condition for spanning sets. -/
private theorem mem_of_union_isCocircuit {A : V → E} {M : Matroid V}
    (hr : finrank ℝ E + 1 ≤ M.eRank)
    (h : ∀ B C, M.IsBase B → M.IsCocircuit C → (0 : E) ∈ convexHull ℝ (A '' (B ∪ C)))
    (S : Set V) (hS : M.Spanning S) (hSr : M.eRk (M.E \ S) ≤ finrank ℝ E) :
    (0 : E) ∈ convexHull ℝ (A '' S) := by
  obtain ⟨B, C, hB, hC, hsub⟩ := exists_isBase_union_isCocircuit_subset hS
    (hSr.trans_lt (((ENat.lt_add_one_iff (ENat.natCast_ne_top _)).2 le_rfl).trans_le hr))
  exact convexHull_mono (image_mono hsub) (h B C hB hC)

/-- **The theorem of Kalai and Meshulam for bases and cocircuits** (Theorem 2.1 of
arXiv:1912.11262). Let `A v`, `v ∈ V`, be finitely many vectors in a real vector space of dimension
`d`, and let `M` be a matroid of rank at least `d + 1` on a subset of `V`. If `0` is in the convex
hull of `A(B ∪ C)` for all bases `B` and all cocircuits `C` of `M`, then `0` is in the convex hull
of `A(B)` for some base `B`. -/
theorem exists_isBase_zero_mem_convexHull_of_isCocircuit [Finite V] (A : V → E) (M : Matroid V)
    (hr : finrank ℝ E + 1 ≤ M.eRank)
    (h : ∀ B C, M.IsBase B → M.IsCocircuit C → (0 : E) ∈ convexHull ℝ (A '' (B ∪ C))) :
    ∃ B : Set V, M.IsBase B ∧ (0 : E) ∈ convexHull ℝ (A '' B) := by
  obtain ⟨I, hI, h0⟩ := exists_indep_zero_mem_convexHull_of_spanning A M
    (mem_of_union_isCocircuit hr h)
  obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
  exact ⟨B, hB, convexHull_mono (image_mono hIB) h0⟩

/-- **The theorem of Kalai and Meshulam for bases and cocircuits with a prescribed element**
(Corollary 2.3 of arXiv:1912.11262). Let `A v`, `v ∈ V`, be finitely many vectors in a real vector
space of dimension `d`, and let `M` be a matroid of rank at least `d + 1` on a subset of `V`. If `0`
is in the convex hull of `A(B ∪ C)` for all bases `B` and all cocircuits `C` of `M`, then for every
element `e` that is not a loop there is a base `B` with `e ∈ B` such that `0` is in the convex hull
of `A(B)`. -/
theorem exists_isBase_mem_zero_mem_convexHull_of_isCocircuit [Finite V] (A : V → E) (M : Matroid V)
    (hr : finrank ℝ E + 1 ≤ M.eRank)
    (h : ∀ B C, M.IsBase B → M.IsCocircuit C → (0 : E) ∈ convexHull ℝ (A '' (B ∪ C)))
    {e : V} (he : M.IsNonloop e) :
    ∃ B : Set V, M.IsBase B ∧ e ∈ B ∧ (0 : E) ∈ convexHull ℝ (A '' B) :=
  exists_isBase_mem_zero_mem_convexHull_of_spanning A M (mem_of_union_isCocircuit hr h) he

/-- **The theorem for sets that meet every base in two elements** (Corollary 2.10 of
arXiv:1912.11262, from a theorem of A. F. Holmsen). Let `A v`, `v ∈ V`, be finitely many vectors in
a real vector space of dimension `d`, and let `M` be a matroid of rank at least `d + 1` on a subset
of `V`. If `0` is in the convex hull of `A(S)` for every set `S` that meets every base of `M` in at
least two elements, then `0` is in the convex hull of `A(B)` for some base `B`. -/
theorem exists_isBase_zero_mem_convexHull_of_two_le_encard_inter [Finite V] (A : V → E)
    (M : Matroid V) (hr : finrank ℝ E + 1 ≤ M.eRank)
    (h : ∀ S ⊆ M.E, (∀ B, M.IsBase B → 2 ≤ (S ∩ B).encard) → (0 : E) ∈ convexHull ℝ (A '' S)) :
    ∃ B : Set V, M.IsBase B ∧ (0 : E) ∈ convexHull ℝ (A '' B) := by
  obtain ⟨I, hI, h0⟩ := exists_indep_zero_mem_convexHull A M
    (((ENat.lt_add_one_iff (ENat.natCast_ne_top _)).2 le_rfl).trans_le hr) fun U hU hUr => by
      refine h U hU fun B hB => ?_
      by_contra! hlt
      have h1 : (B \ U).encard < finrank ℝ E :=
        ((hB.indep.sdiff U).encard_le_eRk_of_subset
          (sdiff_subset_sdiff_left hB.subset_ground)).trans_lt hUr
      have h2 : B.encard = (B \ U).encard + (U ∩ B).encard := by
        rw [inter_comm, encard_sdiff_add_encard_inter]
      rw [← hB.encard_eq_eRank, h2] at hr
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h1.ne_top
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hlt.ne_top
      rw [← hm] at h1 hr
      rw [← hn] at hlt hr
      norm_cast at h1 hlt hr
      omega
  obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
  exact ⟨B, hB, convexHull_mono (image_mono hIB) h0⟩

/-! ### Color classes -/

/-- **A strong form of the colorful Carathéodory theorem** (Section 2.1 of arXiv:1912.11262). Let
`C i`, `i ∈ κ`, be at least `d + 1` nonempty finite sets in a real vector space of dimension `d`. If
`0` is in the convex hull of `C i` and the points `u j`, `j ≠ i`, for all `i` and all choices of
`u j ∈ C j`, then there are points `u i ∈ C i` such that `0` is in the convex hull of the points
`u i`. This is `exists_isBase_zero_mem_convexHull_of_isCocircuit` for partition matroids. -/
theorem exists_colorful_zero_mem_convexHull_of_union_transversal {κ : Type*} [Fintype κ]
    (hκ : finrank ℝ E + 1 ≤ Fintype.card κ) {C : κ → Set E} (hfin : ∀ i, (C i).Finite)
    (hne : ∀ i, (C i).Nonempty)
    (h : ∀ i, ∀ u : κ → E, (∀ j, u j ∈ C j) → (0 : E) ∈ convexHull ℝ (C i ∪ u '' {i}ᶜ)) :
    ∃ u : κ → E, (∀ i, u i ∈ C i) ∧ (0 : E) ∈ convexHull ℝ (range u) := by
  have : ∀ i, Finite (C i) := fun i => (hfin i).to_subtype
  have hf : (Sigma.fst : (Σ i, C i) → κ).Surjective := fun i =>
    let ⟨x, hx⟩ := hne i
    ⟨⟨i, x, hx⟩, rfl⟩
  have key : ∀ B, (partitionMatroid (Sigma.fst : (Σ i, C i) → κ)).IsBase B →
      ∃ u : κ → E, (∀ i, u i ∈ C i) ∧ (fun x : Σ i, C i => (x.2 : E)) '' B = range u := by
    intro B hB
    obtain ⟨g, hg, rfl⟩ := (isBase_partitionMatroid_iff_exists hf).1 hB
    have h : ∀ (x : Σ i, C i) (i : κ), x.1 = i → (x.2 : E) ∈ C i := by
      rintro x _ rfl
      exact x.2.2
    exact ⟨fun i => (g i).2, fun i => h _ i (hg i), (range_comp _ _).symm⟩
  obtain ⟨B, hB, h0⟩ := exists_isBase_zero_mem_convexHull_of_isCocircuit
    (fun x : Σ i, C i => (x.2 : E)) (partitionMatroid (Sigma.fst : (Σ i, C i) → κ))
    (by rw [eRank_partitionMatroid hf, ENat.card_eq_coe_fintype_card]
        exact_mod_cast hκ) fun B K hB hK => by
      obtain ⟨i, rfl⟩ := (isCocircuit_partitionMatroid_iff hf).1 hK
      obtain ⟨u, hu, hBu⟩ := key B hB
      refine convexHull_mono ?_ (h i u hu)
      rw [image_union, hBu, union_comm]
      refine union_subset_union (image_subset_range _ _) fun x hx => ?_
      exact ⟨⟨i, x, hx⟩, rfl, rfl⟩
  obtain ⟨u, hu, hBu⟩ := key B hB
  exact ⟨u, hu, hBu ▸ h0⟩

end TopComb
