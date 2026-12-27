module

public import TopComb.Polytopes.InteriorPoints
public import TopComb.Polytopes.FacetRepresentation
public import TopComb.Polytopes.SimpleForms
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

/-!
# The bottom-vertex triangulation of a polytope

Let the vertices of a polytope `P` be ordered by the values of a function `r` in a linear order, for
example by their height, with ties broken lexicographically. The bottom-vertex triangulation of a
point is the point itself. For a polytope `P` of positive dimension with the lowest vertex `v` it
consists of the cones with apex `v` over the simplices of the triangulations of the facets of `P`
that do not contain `v`.

A simplex of dimension `n` is given by its vertices `v 0, …, v n`: the point `v n` is the lowest
vertex of `P`, `v (n - 1)` is the lowest vertex of a facet of `P`, and so on.

## Main definitions

* `IsBottomVertex r P v`: `v` is a vertex of `P` with the least value of `r`.
* `IsBottomVertexSimplex r n P v`: `v` is a simplex of the bottom-vertex triangulation of the
  `n`-dimensional polytope `P`.
* `HasUniqueBottoms r P`: every face of `P` has at most one lowest vertex.

## Main results

* `exists_isBottomVertexSimplex`: **the simplices cover the polytope**.
* `IsBottomVertexSimplex.convexHull_inter`: **two simplices intersect in the convex hull of their
  common vertices**, so that the triangulation is a simplicial complex.
* `IsBottomVertexSimplex.eq_of_range_eq`, `IsBottomVertexSimplex.disjoint_interior`: a simplex is
  determined by the set of its vertices, and different simplices have disjoint interiors.
* `ncard_isBottomVertexSimplex_le`: **a simple polytope of dimension `d` with `f₀` vertices has at
  most `d! f₀` simplices in its bottom-vertex triangulation**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  p. 160 and Exercise 6.5.4.
* K. L. Clarkson, *A randomized algorithm for closest-point queries*, SIAM J. Comput. 17 (1988).
-/

open Set Convex Module
open scoped Nat

namespace TopComb.Polytopes

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder W]
  {r : E → W} {P Q F : Set E} {m n : ℕ}

/-- `v` is a vertex of `P` at which the function `r` is minimal among the vertices of `P`. -/
def IsBottomVertex (r : E → W) (P : Set E) (v : E) : Prop :=
  v ∈ P.extremePoints ℝ ∧ ∀ u ∈ P.extremePoints ℝ, r v ≤ r u

/-- **The simplices of the bottom-vertex triangulation** of a polytope `P` of dimension `n`: a point
is triangulated by itself, and for `n ≥ 1` the simplices are the cones with the lowest vertex `v n`
of `P` as apex over the simplices of the facets of `P` that do not contain `v n`. -/
def IsBottomVertexSimplex (r : E → W) : (n : ℕ) → Set E → (Fin (n + 1) → E) → Prop
  | 0, P, v => P = {v 0}
  | n + 1, P, v => IsBottomVertex r P (v (Fin.last (n + 1))) ∧
      ∃ F, IsFacet P F ∧ v (Fin.last (n + 1)) ∉ F ∧ IsBottomVertexSimplex r n F (Fin.init v)

/-- Every face of `P` has at most one lowest vertex. This holds if `r` is injective on the vertices
of `P`. -/
def HasUniqueBottoms (r : E → W) (P : Set E) : Prop :=
  ∀ F, IsFace P F → ∀ v w, IsBottomVertex r F v → IsBottomVertex r F w → v = w

theorem hasUniqueBottoms_of_injOn (h : InjOn r (P.extremePoints ℝ)) : HasUniqueBottoms r P := by
  intro F hF v w hv hw
  have hsub : F.extremePoints ℝ ⊆ P.extremePoints ℝ := by
    rw [hF.extremePoints_eq]
    exact inter_subset_left
  exact h (hsub hv.1) (hsub hw.1) (le_antisymm (hv.2 w hw.1) (hw.2 v hv.1))

private theorem fin_eq_last_zero (i : Fin (0 + 1)) : i = Fin.last 0 := Fin.ext (by
  have := i.2
  simp only [Fin.val_last]
  omega)

theorem HasUniqueBottoms.of_isFace [FiniteDimensional ℝ E] (h : HasUniqueBottoms r P)
    (hP : IsPolytope P) (hF : IsFace P F) : HasUniqueBottoms r F :=
  fun G hG => h G (IsFace.trans hP hF hG)

theorem IsBottomVertexSimplex.isBottomVertex_last {v : Fin (n + 1) → E}
    (h : IsBottomVertexSimplex r n P v) : IsBottomVertex r P (v (Fin.last n)) := by
  cases n with
  | zero =>
    have h : P = {v 0} := h
    subst h
    simp [IsBottomVertex]
  | succ n => exact h.1

theorem IsBottomVertexSimplex.mem {v : Fin (n + 1) → E} (h : IsBottomVertexSimplex r n P v)
    (i : Fin (n + 1)) : v i ∈ P.extremePoints ℝ := by
  induction n generalizing P with
  | zero =>
    rw [fin_eq_last_zero i]
    exact h.isBottomVertex_last.1
  | succ n ih =>
    refine Fin.lastCases h.1.1 (fun i => ?_) i
    obtain ⟨-, F, hF, -, hv⟩ := h
    have h1 := ih hv i
    rw [hF.1.extremePoints_eq] at h1
    exact h1.1

theorem IsBottomVertexSimplex.mem_self {v : Fin (n + 1) → E} (h : IsBottomVertexSimplex r n P v)
    (i : Fin (n + 1)) : v i ∈ P :=
  extremePoints_subset (h.mem i)

theorem IsBottomVertexSimplex.affineDim_eq {v : Fin (n + 1) → E}
    (h : IsBottomVertexSimplex r n P v) : affineDim P = n := by
  induction n generalizing P with
  | zero => rw [show P = {v 0} from h, affineDim_singleton]
  | succ n ih =>
    obtain ⟨-, F, hF, -, hv⟩ := h
    rw [← hF.2.2.2, ih hv]

/-- A family is affinely independent if this holds without the last point, and the last point is not
in the affine span of the others. -/
theorem affineIndependent_of_init {v : Fin (n + 2) → E} (h : AffineIndependent ℝ (Fin.init v))
    (h1 : v (Fin.last (n + 1)) ∉ affineSpan ℝ (range (Fin.init v))) : AffineIndependent ℝ v := by
  refine AffineIndependent.affineIndependent_of_notMem_span (i := Fin.last (n + 1)) ?_ ?_
  · let e : {y : Fin (n + 2) // y ≠ Fin.last (n + 1)} ↪ Fin (n + 1) :=
      ⟨fun y => y.1.castPred y.2, fun a b hab => Subtype.ext (Fin.castPred_inj.1 hab)⟩
    convert h.comp_embedding e using 1
    ext y
    change v y = v (y.1.castPred y.2).castSucc
    rw [Fin.castSucc_castPred]
  · convert h1 using 3
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.castPred hi, by simp [Fin.init]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.castSucc, (Fin.castSucc_lt_last i).ne, rfl⟩

/-- **The simplices are nondegenerate.** -/
theorem IsBottomVertexSimplex.affineIndependent {v : Fin (n + 1) → E}
    (h : IsBottomVertexSimplex r n P v) : AffineIndependent ℝ v := by
  induction n generalizing P with
  | zero =>
    have : Subsingleton (Fin (0 + 1)) :=
      ⟨fun i j => (fin_eq_last_zero i).trans (fin_eq_last_zero j).symm⟩
    exact affineIndependent_of_subsingleton ℝ v
  | succ n ih =>
    have hP := h.mem_self (Fin.last _)
    obtain ⟨-, F, hF, hvF, hv⟩ := h
    refine affineIndependent_of_init (ih hv) fun h1 => hvF ?_
    rw [← inter_affineSpan_eq hF.1]
    refine ⟨hP, affineSpan_mono ℝ ?_ h1⟩
    rintro _ ⟨i, rfl⟩
    exact hv.mem_self i

/-! ### The simplices cover the polytope -/

section Cover

variable [FiniteDimensional ℝ E]

/-- The ray from a point `v` of a polytope through another point `y` leaves the polytope in a facet
that does not contain `v`. -/
theorem exists_isFacet_mem_segment (hP : IsPolytope P) {v y : E} (hv : v ∈ P) (hy : y ∈ P)
    (hvy : y ≠ v) : ∃ F, IsFacet P F ∧ v ∉ F ∧ ∃ z ∈ F, y ∈ segment ℝ v z := by
  obtain ⟨-, hfin, l, c, hl, hPl⟩ := isPolytope_iff_facet_inequalities.1 hP
  let f : ℝ → E := fun t => v + t • (y - v)
  have hf : Continuous f := by fun_prop
  have hcl : IsClosed (f ⁻¹' P) := hP.isCompact.isClosed.preimage hf
  have hbdd : Bornology.IsBounded (f ⁻¹' P) := by
    obtain ⟨R, hR⟩ := hP.isBounded.exists_norm_le
    have hpos : 0 < ‖y - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hvy)
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := (R + ‖v‖) / ‖y - v‖)).subset ?_
    intro t ht
    rw [mem_closedBall_zero_iff, le_div_iff₀ hpos, ← norm_smul]
    have h1 := hR _ ht
    have h2 : t • (y - v) = f t - v := by simp [f]
    rw [h2]
    exact (norm_sub_le _ _).trans (by linarith)
  have h1 : (1 : ℝ) ∈ f ⁻¹' P := by simpa [f] using hy
  obtain ⟨T, hT, hmax⟩ := (Metric.isCompact_of_isClosed_isBounded hcl hbdd).exists_isMaxOn
    ⟨1, h1⟩ continuousOn_id
  have hT1 : 1 ≤ T := hmax h1
  by_contra! hcon
  have hz : ∀ H : {H // IsFacet P H}, f T ∈ H.1 → v ∈ H.1 := fun H hH => by
    by_contra hvH
    refine hcon H.1 H.2 hvH (f T) hH ⟨1 - T⁻¹, T⁻¹, ?_, by positivity, by ring, ?_⟩
    · rw [sub_nonneg]
      exact inv_le_one_of_one_le₀ hT1
    · simp only [f, smul_add, smul_smul, inv_mul_cancel₀ (by linarith : T ≠ 0), one_smul]
      module
  have hlin : ∀ H t, l H (f t) = l H v + t * (l H y - l H v) := fun H t => by simp [f]
  have hle : ∀ H, l H (f T) ≤ c H := fun H => by
    have h2 := hT
    rw [mem_preimage, hPl] at h2
    exact h2.2 H
  have hev : ∀ᶠ t in nhds T, ∀ H, l H (f t) ≤ c H := by
    have : Finite {H // IsFacet P H} := hfin
    refine Filter.eventually_all.2 fun H => ?_
    rcases (hle H).lt_or_eq with h2 | h2
    · have h3 : Continuous fun t => l H (f t) := (l H).continuous.comp hf
      exact (h3.tendsto T).eventually_le_const h2
    · refine Filter.Eventually.of_forall fun t => ?_
      have h4 : f T ∈ H.1 := by
        rw [hl H]
        exact ⟨hT, h2⟩
      have h5 := hz H h4
      rw [hl H] at h5
      have h6 := h5.2
      rw [hlin, h6] at h2 ⊢
      have h7 : l H y - c H = 0 := by
        have h8 : T * (l H y - c H) = 0 := by linarith
        exact (mul_eq_zero.1 h8).resolve_left (by linarith)
      rw [h7, mul_zero, add_zero]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have h9 : T + ε / 2 ∈ f ⁻¹' P := by
    rw [mem_preimage, hPl]
    refine ⟨?_, hball (by simp [abs_of_pos hε, hε])⟩
    have h10 := AffineMap.lineMap_mem (Q := affineSpan ℝ P) (T + ε / 2)
      (subset_affineSpan ℝ P hv) (subset_affineSpan ℝ P hy)
    rwa [AffineMap.lineMap_apply_module', add_comm] at h10
  have h11 : T + ε / 2 ≤ T := hmax h9
  linarith

omit [FiniteDimensional ℝ E] in
theorem exists_isBottomVertex (r : E → W) (hP : IsPolytope P) (hne : P.Nonempty) :
    ∃ v, IsBottomVertex r P v := by
  obtain ⟨u, hu, -⟩ := exists_vertex_max hP hne 0
  obtain ⟨v, hv, h⟩ := exists_min_image _ r hP.extremePoints_finite ⟨u, hu⟩
  exact ⟨v, hv, h⟩

/-- **The simplices of the bottom-vertex triangulation cover the polytope.** -/
theorem exists_isBottomVertexSimplex (r : E → W) (hP : IsPolytope P) (hn : affineDim P = n) {x : E}
    (hx : x ∈ P) : ∃ v, IsBottomVertexSimplex r n P v ∧ x ∈ convexHull ℝ (range v) := by
  induction n generalizing P x with
  | zero =>
    refine ⟨fun _ => x, ?_, subset_convexHull ℝ _ ⟨0, rfl⟩⟩
    exact (affineDim_eq_zero_iff_subsingleton.1 hn).eq_singleton_of_mem hx
  | succ n ih =>
    obtain ⟨v, hv⟩ := exists_isBottomVertex r hP ⟨x, hx⟩
    have hvP : v ∈ P := extremePoints_subset hv.1
    obtain ⟨y, hy, hyv, hxy⟩ : ∃ y ∈ P, y ≠ v ∧ x ∈ segment ℝ v y := by
      by_cases hxv : x = v
      · obtain ⟨y, hy, hyv⟩ : ∃ y ∈ P, y ≠ v := by
          by_contra! h
          have h1 : P = {v} := Subset.antisymm h (singleton_subset_iff.2 hvP)
          rw [h1, affineDim_singleton] at hn
          omega
        exact ⟨y, hy, hyv, hxv ▸ left_mem_segment ℝ v y⟩
      · exact ⟨x, hx, hxv, right_mem_segment ℝ v x⟩
    obtain ⟨F, hF, hvF, z, hz, hyz⟩ := exists_isFacet_mem_segment hP hvP hy hyv
    obtain ⟨w, hw, hzw⟩ := ih (hP.of_isFace hF.1) (by have := hF.2.2.2; omega) hz
    refine ⟨Fin.snoc (α := fun _ => E) w v, ⟨?_, F, hF, ?_, ?_⟩, ?_⟩
    · rwa [Fin.snoc_last]
    · rwa [Fin.snoc_last]
    · rwa [Fin.init_snoc]
    · have hc := convex_convexHull ℝ (range (Fin.snoc (α := fun _ => E) w v : Fin (n + 2) → E))
      have h1 : v ∈ convexHull ℝ (range (Fin.snoc (α := fun _ => E) w v : Fin (n + 2) → E)) :=
        subset_convexHull ℝ _ ⟨Fin.last _, Fin.snoc_last _ _⟩
      have h2 : z ∈ convexHull ℝ (range (Fin.snoc (α := fun _ => E) w v : Fin (n + 2) → E)) := by
        refine convexHull_mono ?_ hzw
        rintro _ ⟨i, rfl⟩
        exact ⟨i.castSucc, Fin.snoc_castSucc _ _ i⟩
      exact hc.segment_subset h1 (hc.segment_subset h1 h2 hyz) hxy

end Cover

/-! ### Different simplices -/

/-- A vertex with a positive weight in a combination of points of `P` that lies in a face belongs to
this face. -/
private theorem mem_of_sum_eq (hQ : IsFace P Q) {ι κ : Type*} [Fintype ι] [Fintype κ] {v : ι → E}
    {w : κ → E} (hv : ∀ i, v i ∈ P) (hw : ∀ j, w j ∈ Q) {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (h1 : ∑ i, a i = ∑ j, b j) (h2 : ∑ i, a i • v i = ∑ j, b j • w j) {i : ι} (hi : 0 < a i)
    [Nonempty κ] : v i ∈ Q := by
  obtain ⟨l, c, hl, rfl⟩ := exists_functional_of_isFace hQ ⟨_, hw (Classical.arbitrary κ)⟩
  refine ⟨hv i, ?_⟩
  have h3 : ∑ i, a i * (c - l (v i)) = 0 := by
    have h4 := congrArg l h2
    simp only [map_sum, map_smul, smul_eq_mul] at h4
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [h4, ← Finset.sum_mul, h1, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun j _ => by rw [(hw j).2, sub_self]
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (ha i) (sub_nonneg.2 (hl _ (hv i)))).1 h3 i (Finset.mem_univ i)
  have := (mul_eq_zero.1 h5).resolve_left hi.ne'
  linarith

open scoped Classical in
/-- **Uniqueness of the representation**: two representations of a point by simplices of the
bottom-vertex triangulations of faces of `P` give the same weight to every point. -/
theorem IsBottomVertexSimplex.sum_ite_eq [FiniteDimensional ℝ E] (hr : HasUniqueBottoms r P)
    {Q Q' : Set E} (hQ : IsFace P Q) (hQ' : IsFace P Q') (hPp : IsPolytope P)
    {v : Fin (m + 1) → E} {w : Fin (n + 1) → E} (hv : IsBottomVertexSimplex r m Q v)
    (hw : IsBottomVertexSimplex r n Q' w) {a : Fin (m + 1) → ℝ} {b : Fin (n + 1) → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (h1 : ∑ i, a i = ∑ j, b j)
    (h2 : ∑ i, a i • v i = ∑ j, b j • w j) (x : E) :
    (∑ i, if v i = x then a i else 0) = ∑ j, if w j = x then b j else 0 := by
  induction hN : m + n using Nat.strong_induction_on generalizing m n Q Q' with
  | _ N ih =>
  -- the case in which the last weight on one side is zero
  have key : ∀ {m n : ℕ} {Q Q' : Set E}, m + n = N → IsFace P Q → IsFace P Q' →
      ∀ {v : Fin (m + 1) → E} {w : Fin (n + 1) → E}, IsBottomVertexSimplex r m Q v →
      IsBottomVertexSimplex r n Q' w → ∀ {a : Fin (m + 1) → ℝ} {b : Fin (n + 1) → ℝ},
      (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) → ∑ i, a i = ∑ j, b j →
      ∑ i, a i • v i = ∑ j, b j • w j → a (Fin.last m) = 0 →
      (∑ i, if v i = x then a i else 0) = ∑ j, if w j = x then b j else 0 := by
    intro m n Q Q' hN hQ hQ' v w hv hw a b ha hb h1 h2 h0
    cases m with
    | zero =>
      have h3 : ∀ i, a i = 0 := fun i => by rwa [fin_eq_last_zero i]
      have h4 : ∀ j, b j = 0 := by
        simp only [h3, Finset.sum_const_zero] at h1
        exact fun j => (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hb j).1 h1.symm j
          (Finset.mem_univ j)
      simp [h3, h4]
    | succ m =>
      obtain ⟨-, F, hF, -, hv'⟩ := hv
      have h3 := ih (m + n) (by omega) (IsFace.trans hPp hQ hF.1) hQ' hv' hw
        (a := Fin.init a) (b := b) (fun i => ha _) hb
        (by rw [← h1, Fin.sum_univ_castSucc a, h0, add_zero]; rfl)
        (by rw [← h2, Fin.sum_univ_castSucc (fun i => a i • v i), h0, zero_smul, add_zero]; rfl) rfl
      rw [← h3, Fin.sum_univ_castSucc, h0, ite_self, add_zero]
      rfl
  by_cases ha0 : a (Fin.last m) = 0
  · exact key hN hQ hQ' hv hw ha hb h1 h2 ha0
  by_cases hb0 : b (Fin.last n) = 0
  · exact (key (by omega) hQ' hQ hw hv hb ha h1.symm h2.symm hb0).symm
  have ha1 := (ha (Fin.last m)).lt_of_ne' ha0
  have hb1 := (hb (Fin.last n)).lt_of_ne' hb0
  -- both apices are the lowest vertex of the same face
  have hvQ' : v (Fin.last m) ∈ Q' :=
    mem_of_sum_eq hQ' (fun i => hQ.subset (hv.mem_self i)) hw.mem_self ha h1 h2 ha1
  have hwQ : w (Fin.last n) ∈ Q :=
    mem_of_sum_eq hQ (fun i => hQ'.subset (hw.mem_self i)) hv.mem_self hb h1.symm h2.symm hb1
  have hvb := hv.isBottomVertex_last
  have hwb := hw.isBottomVertex_last
  have hve : v (Fin.last m) ∈ Q'.extremePoints ℝ := by
    have h3 := hvb.1
    rw [hQ.extremePoints_eq] at h3
    rw [hQ'.extremePoints_eq]
    exact ⟨h3.1, hvQ'⟩
  have hwe : w (Fin.last n) ∈ Q.extremePoints ℝ := by
    have h3 := hwb.1
    rw [hQ'.extremePoints_eq] at h3
    rw [hQ.extremePoints_eq]
    exact ⟨h3.1, hwQ⟩
  have hvw : v (Fin.last m) = w (Fin.last n) := hr Q hQ _ _ hvb
    ⟨hwe, fun u hu => (hwb.2 _ hve).trans (hvb.2 u hu)⟩
  -- the common part of the weights of the apex is removed
  set c := min (a (Fin.last m)) (b (Fin.last n)) with hc
  let a' : Fin (m + 1) → ℝ := fun i => a i - if i = Fin.last m then c else 0
  let b' : Fin (n + 1) → ℝ := fun j => b j - if j = Fin.last n then c else 0
  have ha' : ∀ i, 0 ≤ a' i := fun i => by
    by_cases hi : i = Fin.last m
    · subst hi
      simp [a', hc]
    · simp [a', hi, ha i]
  have hb' : ∀ i, 0 ≤ b' i := fun i => by
    by_cases hi : i = Fin.last n
    · subst hi
      simp [b', hc]
    · simp [b', hi, hb i]
  have h1' : ∑ i, a' i = ∑ j, b' j := by simp [a', b', h1]
  have h2' : ∑ i, a' i • v i = ∑ j, b' j • w j := by
    simp [a', b', sub_smul, Finset.sum_sub_distrib, h2, ite_smul, hvw]
  have h3 : (∑ i, if v i = x then a' i else 0) = ∑ j, if w j = x then b' j else 0 := by
    rcases min_choice (a (Fin.last m)) (b (Fin.last n)) with h | h
    · exact key hN hQ hQ' hv hw ha' hb' h1' h2' (by simp [a', hc, h])
    · exact (key (by omega) hQ' hQ hw hv hb' ha' h1'.symm h2'.symm (by simp [b', hc, h])).symm
  have h4 : ∀ {k : ℕ} (u : Fin (k + 1) → E) (d : Fin (k + 1) → ℝ),
      (∑ i, if u i = x then d i - (if i = Fin.last k then c else 0) else 0) =
        (∑ i, if u i = x then d i else 0) - if u (Fin.last k) = x then c else 0 := by
    intro k u d
    have h5 : ∀ i, (if u i = x then d i - (if i = Fin.last k then c else 0) else 0) =
        (if u i = x then d i else 0) -
          if i = Fin.last k then (if u (Fin.last k) = x then c else 0) else 0 := fun i => by
      by_cases hi : i = Fin.last k
      · subst hi
        by_cases hx : u (Fin.last k) = x <;> simp [hx]
      · simp [hi]
    rw [Finset.sum_congr rfl fun i _ => h5 i, Finset.sum_sub_distrib]
    simp
  have h6 := h4 v a
  have h7 := h4 w b
  rw [hvw] at h6
  linarith

section Intersections

variable [FiniteDimensional ℝ E] {v w : Fin (n + 1) → E}

omit [FiniteDimensional ℝ E] in
theorem mem_convexHull_range_iff_exists {ι : Type*} [Fintype ι] {v : ι → E} {x : E} :
    x ∈ convexHull ℝ (range v) ↔
      ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 ∧ ∑ i, a i • v i = x := by
  rw [convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s, a, ha, ha1, rfl⟩
    classical
    refine ⟨fun i => if i ∈ s then a i else 0, fun i => ?_, by simpa using ha1, ?_⟩
    · by_cases h : i ∈ s
      · simpa [h] using ha i h
      · simp [h]
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ ha1]
      simp [ite_smul]
  · rintro ⟨a, ha, ha1, rfl⟩
    exact ⟨Finset.univ, a, fun i _ => ha i, ha1,
      Finset.affineCombination_eq_linear_combination _ _ _ ha1⟩

/-- **Two simplices of the bottom-vertex triangulations of faces of `P` intersect in the convex hull
of their common vertices.** So the simplices and their faces form a simplicial complex. -/
theorem IsBottomVertexSimplex.convexHull_inter (hr : HasUniqueBottoms r P)
    (hPp : IsPolytope P) {Q Q' : Set E} (hQ : IsFace P Q) (hQ' : IsFace P Q')
    {v : Fin (m + 1) → E} {w : Fin (n + 1) → E} (hv : IsBottomVertexSimplex r m Q v)
    (hw : IsBottomVertexSimplex r n Q' w) :
    convexHull ℝ (range v) ∩ convexHull ℝ (range w) = convexHull ℝ (range v ∩ range w) := by
  classical
  refine Subset.antisymm ?_ (subset_inter (convexHull_mono inter_subset_left)
    (convexHull_mono inter_subset_right))
  rintro x ⟨hx, hx'⟩
  obtain ⟨a, ha, ha1, hax⟩ := mem_convexHull_range_iff_exists.1 hx
  obtain ⟨b, hb, hb1, hbx⟩ := mem_convexHull_range_iff_exists.1 hx'
  have key := hv.sum_ite_eq hr hQ hQ' hPp hw ha hb (ha1.trans hb1.symm) (hax.trans hbx.symm)
  rw [← hax, ← Finset.sum_filter_of_ne (p := fun i => 0 < a i) fun i _ hi =>
    (ha i).lt_of_ne' fun h => hi (by rw [h, zero_smul])]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => ha i) ?_ fun i hi => ?_
  · rw [Finset.sum_filter_of_ne fun i _ hi => (ha i).lt_of_ne' hi, ha1]
  · refine subset_convexHull ℝ _ ⟨⟨i, rfl⟩, ?_⟩
    have h1 : 0 < ∑ j, if v j = v i then a j else 0 :=
      Finset.sum_pos' (fun j _ => by split_ifs <;> simp [ha j])
        ⟨i, Finset.mem_univ i, by simpa using (Finset.mem_filter.1 hi).2⟩
    rw [key] at h1
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1.ne'
    exact ⟨j, by by_contra h; exact hj (ite_eq_right h)⟩

/-- The height decreases strictly from the vertex `v 0` to the vertex `v n`. -/
theorem IsBottomVertexSimplex.strictAnti (hr : HasUniqueBottoms r P) (hPp : IsPolytope P)
    (hQ : IsFace P Q) (hv : IsBottomVertexSimplex r n Q v) : StrictAnti (r ∘ v) := by
  induction n generalizing Q with
  | zero => exact fun i j h => absurd ((fin_eq_last_zero i).trans (fin_eq_last_zero j).symm) h.ne
  | succ n ih =>
    have hmem := hv.mem
    have hinj := hv.affineIndependent.injective
    obtain ⟨hb, F, hF, -, hv'⟩ := hv
    have h1 := ih (IsFace.trans hPp hQ hF.1) hv'
    rw [Fin.strictAnti_iff_succ_lt]
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine (hb.2 _ (hmem _)).lt_of_ne fun h => ?_
      have h2 : v (Fin.last n).succ = v (Fin.last n).castSucc :=
        hr Q hQ _ _ hb ⟨hmem _, fun u hu => h ▸ hb.2 u hu⟩
      exact (Fin.castSucc_lt_last (Fin.last n)).ne' (hinj h2)
    · have h2 := Fin.strictAnti_iff_succ_lt.1 h1 i
      simpa [Fin.init] using h2

/-- **A simplex is determined by the set of its vertices.** -/
theorem IsBottomVertexSimplex.eq_of_range_eq (hr : HasUniqueBottoms r P) (hPp : IsPolytope P)
    {Q Q' : Set E} (hQ : IsFace P Q) (hQ' : IsFace P Q') (hv : IsBottomVertexSimplex r n Q v)
    (hw : IsBottomVertexSimplex r n Q' w) (h : range v = range w) : v = w := by
  have h1 := hv.strictAnti hr hPp hQ
  have h2 := hw.strictAnti hr hPp hQ'
  have h0 : range (r ∘ v) = range (r ∘ w) := by rw [range_comp, range_comp, h]
  have h3 : r ∘ v = r ∘ w :=
    (h1.range_inj_of_wellFoundedGT h2).1 h0
  funext i
  obtain ⟨j, hj⟩ : v i ∈ range w := h ▸ mem_range_self i
  have h4 : (r ∘ w) j = (r ∘ w) i := (congrArg r hj).trans (congrFun h3 i)
  rw [← hj, h2.injective h4]

/-- The points of the interior of a simplex have positive coordinates. -/
theorem exists_pos_of_mem_interior (hv : AffineIndependent ℝ v) (hn : finrank ℝ E = n)
    {x : E} (hx : x ∈ interior (convexHull ℝ (range v))) :
    ∃ a : Fin (n + 1) → ℝ, (∀ i, 0 < a i) ∧ ∑ i, a i = 1 ∧ ∑ i, a i • v i = x := by
  let b : AffineBasis (Fin (n + 1)) ℝ E :=
    ⟨v, hv, hv.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [hn])⟩
  have h1 : x ∈ interior (convexHull ℝ (range b)) := hx
  rw [b.interior_convexHull] at h1
  exact ⟨fun i => b.coord i x, h1, b.sum_coord_apply_eq_one x, b.linear_combination_coord_eq_self x⟩

/-- **Different simplices have disjoint interiors.** -/
theorem IsBottomVertexSimplex.disjoint_interior
    (hr : HasUniqueBottoms r P) (hPp : IsPolytope P) (hn : finrank ℝ E = n)
    (hv : IsBottomVertexSimplex r n P v) (hw : IsBottomVertexSimplex r n P w) (h : v ≠ w) :
    Disjoint (interior (convexHull ℝ (range v))) (interior (convexHull ℝ (range w))) := by
  classical
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨a, ha, ha1, hax⟩ := exists_pos_of_mem_interior hv.affineIndependent hn hx
  obtain ⟨b, hb, hb1, hbx⟩ := exists_pos_of_mem_interior hw.affineIndependent hn hx'
  have hP := isFace_self P
  have key := hv.sum_ite_eq hr hP hP hPp hw (fun i => (ha i).le) (fun i => (hb i).le)
    (ha1.trans hb1.symm) (hax.trans hbx.symm)
  refine h (hv.eq_of_range_eq hr hPp hP hP hw (Subset.antisymm ?_ ?_))
  · rintro _ ⟨i, rfl⟩
    have h1 : 0 < ∑ j, if v j = v i then a j else 0 :=
      Finset.sum_pos' (fun j _ => by split_ifs <;> simp [(ha j).le])
        ⟨i, Finset.mem_univ i, by simpa using ha i⟩
    rw [key] at h1
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1.ne'
    exact ⟨j, by by_contra h; exact hj (ite_eq_right h)⟩
  · rintro _ ⟨i, rfl⟩
    have h1 : 0 < ∑ j, if w j = w i then b j else 0 :=
      Finset.sum_pos' (fun j _ => by split_ifs <;> simp [(hb j).le])
        ⟨i, Finset.mem_univ i, by simpa using hb i⟩
    rw [← key] at h1
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1.ne'
    exact ⟨j, by by_contra h; exact hj (ite_eq_right h)⟩

end Intersections

/-! ### The number of simplices -/

theorem finite_isBottomVertexSimplex (r : E → W) (hP : IsPolytope P) (n : ℕ) :
    {v | IsBottomVertexSimplex r n P v}.Finite :=
  (Set.Finite.pi' fun _ : Fin (n + 1) => hP.extremePoints_finite).subset fun _ hv => hv.mem

variable [FiniteDimensional ℝ E]

/-- In a simple polytope of dimension `d` the numbers of the vertices of the facets add up to `d`
times the number of all vertices. -/
theorem sum_ncard_extremePoints_facets (hP : IsPolytope P) (hs : IsSimple P) :
    ∑ F ∈ (finite_facets hP).toFinset, (F.extremePoints ℝ).ncard =
      affineDim P * (P.extremePoints ℝ).ncard := by
  classical
  let V := hP.extremePoints_finite.toFinset
  let 𝓕 := (finite_facets hP).toFinset
  have h1 : ∀ F ∈ 𝓕, (F.extremePoints ℝ).ncard = (V.filter fun v => v ∈ F).card := fun F hF => by
    have hF : IsFacet P F := (finite_facets hP).mem_toFinset.1 hF
    rw [← ncard_coe_finset]
    congr 1
    ext v
    rw [hF.1.extremePoints_eq]
    simp [V]
  have h2 : ∀ v ∈ V, (𝓕.filter fun F => v ∈ F).card = affineDim P := fun v hv => by
    have hv : v ∈ P.extremePoints ℝ := hP.extremePoints_finite.mem_toFinset.1 hv
    rw [← (isSimpleVertex_iff_ncard_facets hP hv).1 (hs.isSimpleVertex hv), ← ncard_coe_finset]
    congr 1
    ext F
    simp [𝓕]
  have h3 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := 𝓕) (t := V)
    fun F v => v ∈ F
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h3
  rw [Finset.sum_congr rfl h1, h3, Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm,
    ncard_eq_toFinset_card _ hP.extremePoints_finite]

/-- **The bottom-vertex triangulation of a simple polytope** of dimension `d` with `f₀` vertices has
at most `d! f₀` simplices (J. Matoušek, *Lectures on Discrete Geometry*, Exercise 6.5.4). -/
theorem ncard_isBottomVertexSimplex_le (hP : IsPolytope P) (hr : HasUniqueBottoms r P)
    (hs : IsSimple P) (hn : affineDim P = n) :
    {v | IsBottomVertexSimplex r n P v}.ncard ≤ n ! * (P.extremePoints ℝ).ncard := by
  classical
  induction n generalizing P with
  | zero =>
    rcases P.eq_empty_or_nonempty with rfl | hne
    · have : {v : Fin (0 + 1) → E | IsBottomVertexSimplex r 0 ∅ v} = ∅ :=
        eq_empty_of_forall_notMem fun v hv => (singleton_nonempty (v 0)).ne_empty hv.symm
      simp [this]
    · obtain ⟨p, hp⟩ := hne
      have h1 : P = {p} := (affineDim_eq_zero_iff_subsingleton.1 hn).eq_singleton_of_mem hp
      have h2 : {v : Fin (0 + 1) → E | IsBottomVertexSimplex r 0 P v} ⊆ {fun _ => p} := by
        intro v hv
        have hv : P = {v 0} := hv
        rw [h1, singleton_eq_singleton_iff] at hv
        rw [mem_singleton_iff, hv]
        funext i
        rw [fin_eq_last_zero i]
        rfl
      calc _ ≤ ({fun _ => p} : Set (Fin (0 + 1) → E)).ncard := ncard_le_ncard h2 (toFinite _)
        _ = _ := by simp [h1]
  | succ n ih =>
    have hne : P.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.1 h, affineDim_empty] at hn
      omega
    obtain ⟨p, hp⟩ := exists_isBottomVertex r hP hne
    have h1 : {v | IsBottomVertexSimplex r (n + 1) P v} ⊆
        ⋃ F ∈ (finite_facets hP).toFinset,
          (fun w => (Fin.snoc (α := fun _ => E) w p : Fin (n + 2) → E)) ''
            {w | IsBottomVertexSimplex r n F w} := by
      intro v hv
      obtain ⟨hb, F, hF, -, hw⟩ := id hv
      refine mem_iUnion₂.2 ⟨F, (finite_facets hP).mem_toFinset.2 hF, Fin.init v, hw, ?_⟩
      rw [hr P (isFace_self P) p _ hp hb]
      exact Fin.snoc_init_self v
    have h2 : ∀ F ∈ (finite_facets hP).toFinset,
        ((fun w => (Fin.snoc (α := fun _ => E) w p : Fin (n + 2) → E)) ''
          {w | IsBottomVertexSimplex r n F w}).ncard ≤ n ! * (F.extremePoints ℝ).ncard := by
      intro F hF
      have hF : IsFacet P F := (finite_facets hP).mem_toFinset.1 hF
      have hFP := hP.of_isFace hF.1
      exact (ncard_image_le (finite_isBottomVertexSimplex r hFP n)).trans
        (ih hFP (hr.of_isFace hP hF.1) (hs.of_isFace hP hF.1) (by have := hF.2.2.2; omega))
    have hfin : ∀ F ∈ (finite_facets hP).toFinset,
        ((fun w => (Fin.snoc (α := fun _ => E) w p : Fin (n + 2) → E)) ''
          {w | IsBottomVertexSimplex r n F w}).Finite := fun F hF =>
      (finite_isBottomVertexSimplex r
        (hP.of_isFace ((finite_facets hP).mem_toFinset.1 hF).1) n).image _
    calc _ ≤ _ := ncard_le_ncard h1 ((finite_facets hP).toFinset.finite_toSet.biUnion hfin)
      _ ≤ ∑ F ∈ (finite_facets hP).toFinset, _ := Finset.set_ncard_biUnion_le _ _
      _ ≤ ∑ F ∈ (finite_facets hP).toFinset, n ! * (F.extremePoints ℝ).ncard :=
        Finset.sum_le_sum h2
      _ = (n + 1)! * (P.extremePoints ℝ).ncard := by
        rw [← Finset.mul_sum, sum_ncard_extremePoints_facets hP hs, hn, Nat.factorial_succ]
        ring

end TopComb.Polytopes
