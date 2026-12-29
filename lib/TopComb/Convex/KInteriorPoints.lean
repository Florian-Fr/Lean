module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TauCeti.Analysis.Convex.OpenSimplex
public import TopComb.Convex.SteinitzInterior

/-!
# The theorem of Bonnice and Klee

Let `C` be a subset of a real normed space. A point `x` is a *`k`-interior point* of `C` if it is in
the relative interior of the convex hull of some `k + 1` affinely independent points of `C`
(`TopComb.IsKInteriorPoint`).

* `TopComb.IsKInteriorPoint.exists_card_le`: **the theorem of Bonnice and Klee**. In a
  `d`-dimensional space every `k`-interior point of `conv X` is a `k`-interior point of `conv Y`
  for a subset `Y` of `X` with at most `max (2 k) (d + 1)` points.
* `TopComb.isKInteriorPoint_zero_iff`: for `k = 0` these are the points of `C`, and the theorem is
  Carathéodory's theorem.
* `TopComb.isKInteriorPoint_finrank_iff`: for `k = d` and convex `C` these are the interior points
  of `C`, and the theorem is Steinitz' theorem.

For the proof let `x` be the origin. The origin is a `k`-interior point of `conv Y` for a finite set
`Y` if and only if some linear combination of a nonempty subset `Z` of `Y` with positive
coefficients is zero and `Z` spans a space of dimension at least `k`. Call `Z` minimal if in
addition `Z` has one point more than the dimension of its span. If there is a minimal set of
dimension at least `k`, it has at most `d + 1` points. Otherwise let `m < k` be the largest
dimension of a minimal set. Start with a minimal set of dimension `m`. As long as the dimension is
less than `k`, enlarge the set `Y` by a point `z` of `X` outside of its span and by points that
represent, modulo the span of `Y`, a negative multiple of `z` as a positive combination of linearly
independent vectors. If these are `n + 1` points, then the dimension grows by `n ≥ 1`, and `n ≤ m`
by the choice of `m`. So `|Y| ≤ 2 dim Y - m + 1` holds in each step, and the last set has at most
`2 k` points.

## References

* W. Bonnice, V. L. Klee, *The generation of convex hulls*, Math. Ann. 152 (1963), 1–29.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 1.2.
-/

@[expose] public section

open Filter Finset Module Set
open scoped Pointwise Topology

namespace TopComb

section Algebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The dimension of the span of a finite set. -/
private noncomputable abbrev rk (Y : Finset E) : ℕ := finrank ℝ (Submodule.span ℝ (Y : Set E))

/-- A nonempty finite set of vectors for which some linear combination with positive coefficients is
zero. -/
private def PosDep (Y : Finset E) : Prop :=
  Y.Nonempty ∧ ∃ c : E → ℝ, (∀ v ∈ Y, 0 < c v) ∧ ∑ v ∈ Y, c v • v = 0

/-- Every vector in the span is a combination with positive coefficients. -/
private theorem PosDep.exists_pos {Y : Finset E} (hY : PosDep Y) {u : E}
    (hu : u ∈ Submodule.span ℝ (Y : Set E)) :
    ∃ a : E → ℝ, (∀ v ∈ Y, 0 < a v) ∧ ∑ v ∈ Y, a v • v = u := by
  obtain ⟨-, c, hc, hc0⟩ := hY
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hu
  let M := ∑ v ∈ Y, |f v| / c v + 1
  refine ⟨fun v => f v + M * c v, fun v hv => ?_, ?_⟩
  · have h1 : |f v| / c v ≤ ∑ v ∈ Y, |f v| / c v :=
      single_le_sum (f := fun v => |f v| / c v) (fun w hw => div_nonneg (abs_nonneg _) (hc w hw).le)
        hv
    have h2 : |f v| < M * c v := (div_lt_iff₀ (hc v hv)).1 (h1.trans_lt (lt_add_one _))
    have h3 := neg_abs_le (f v)
    beta_reduce
    linarith
  · simp only [add_smul, sum_add_distrib, mul_smul, ← smul_sum, hc0, smul_zero, add_zero, hf]

/-- Combinations with positive coefficients of two sets add up to one of the union. -/
private theorem exists_pos_union [DecidableEq E] {Y Z : Finset E} {a b : E → ℝ}
    (ha : ∀ v ∈ Y, 0 < a v) (hb : ∀ v ∈ Z, 0 < b v) :
    ∃ c : E → ℝ, (∀ v ∈ Y ∪ Z, 0 < c v) ∧
      ∑ v ∈ Y ∪ Z, c v • v = ∑ v ∈ Y, a v • v + ∑ v ∈ Z, b v • v := by
  refine ⟨fun v => (if v ∈ Y then a v else 0) + if v ∈ Z then b v else 0, fun v hv => ?_, ?_⟩
  · by_cases h1 : v ∈ Y <;> by_cases h2 : v ∈ Z
    · simpa [h1, h2] using add_pos (ha v h1) (hb v h2)
    · simpa [h1, h2] using ha v h1
    · simpa [h1, h2] using hb v h2
    · simp [h1, h2] at hv
  · simp only [add_smul, sum_add_distrib, ite_smul, zero_smul, sum_ite_mem]
    rw [Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]

/-- **Carathéodory's theorem for cones**, for the images of vectors under a linear map. -/
private theorem exists_linearIndepOn_map {F : Type*} [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F)
    (S : Finset E) {c : E → ℝ} (hc : ∀ v ∈ S, 0 < c v) :
    ∃ T ⊆ S, LinearIndepOn ℝ f (T : Set E) ∧ ∃ c' : E → ℝ, (∀ v ∈ T, 0 < c' v) ∧
      ∑ v ∈ T, c' v • f v = ∑ v ∈ S, c v • f v := by
  classical
  obtain ⟨G, hGS, hG, g, hg, hsum⟩ := exists_linearIndepOn_conic_combination (S.image f)
    (fun w => ∑ v ∈ S with f v = w, c v) fun w _ =>
      sum_nonneg fun v hv => (hc v (Finset.mem_filter.1 hv).1).le
  obtain ⟨T, hTS, hinj, rfl⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (S : Set E) G
    fun w hw => by simpa using hGS hw
  refine ⟨T, by exact_mod_cast hTS, ?_, fun v => g (f v),
    fun v hv => hg _ (Finset.mem_image_of_mem f hv), ?_⟩
  · rw [Finset.coe_image] at hG
    exact (linearIndepOn_iff_image hinj).2 hG
  · rw [sum_image hinj] at hsum
    rw [hsum]
    simp only [sum_smul]
    rw [← sum_fiberwise_of_maps_to (s := S) (t := S.image f) (g := f)
      fun v hv => Finset.mem_image_of_mem f hv]
    exact sum_congr rfl fun w _ => sum_congr rfl fun v hv => by rw [(Finset.mem_filter.1 hv).2]

private theorem card_le_rk {T Y : Finset E} (hT : LinearIndepOn ℝ id (T : Set E))
    (h : (T : Set E) ⊆ Submodule.span ℝ (Y : Set E)) : #T ≤ rk Y := by
  rw [← finrank_span_finset_eq_card hT]
  exact Submodule.finrank_mono (Submodule.span_le.2 h)

private theorem exists_basis_subset (Y : Finset E) :
    ∃ B ⊆ Y, LinearIndepOn ℝ id (B : Set E) ∧ #B = rk Y := by
  classical
  obtain ⟨b, hbY, hspan, hb⟩ := exists_linearIndependent ℝ (Y : Set E)
  have hfin : b.Finite := Y.finite_toSet.subset hbY
  refine ⟨hfin.toFinset, fun v hv => by exact_mod_cast hbY (hfin.mem_toFinset.1 hv), ?_, ?_⟩
  · rw [hfin.coe_toFinset]
    exact hb
  · have h : LinearIndepOn ℝ id ((hfin.toFinset : Finset E) : Set E) := by
      rw [hfin.coe_toFinset]
      exact hb
    rw [← finrank_span_finset_eq_card h, hfin.coe_toFinset, hspan]

/-- A set with a positive dependence contains a minimal one. -/
private theorem PosDep.exists_minimal {Z : Finset E} (hZ : PosDep Z) :
    ∃ C ⊆ Z, PosDep C ∧ #C ≤ rk C + 1 := by
  classical
  obtain ⟨⟨z, hz⟩, c, hc, hc0⟩ := hZ
  obtain ⟨T, hTZ, hT, a, ha, hsum⟩ := exists_linearIndepOn_conic_combination (Z.erase z) c
    fun v hv => (hc v (Finset.mem_of_mem_erase hv)).le
  have hzT : z ∉ T := fun h => Finset.notMem_erase z Z (hTZ h)
  refine ⟨insert z T, Finset.insert_subset hz (hTZ.trans (Finset.erase_subset _ _)),
    ⟨Finset.insert_nonempty _ _, ?_⟩, ?_⟩
  · obtain ⟨e, he, hesum⟩ := exists_pos_union (Y := {z}) (Z := T) (a := c) (b := a)
      (fun v hv => by rw [Finset.mem_singleton.1 hv]; exact hc z hz) ha
    refine ⟨e, he, ?_⟩
    rw [Finset.insert_eq, hesum, hsum, sum_singleton, add_sum_erase _ (fun v => c v • v) hz, hc0]
  · rw [Finset.card_insert_of_notMem hzT]
    exact Nat.succ_le_succ (card_le_rk hT (Submodule.subset_span.trans
      (Submodule.span_mono (by simp))))

/-- **Enlarging a set with a positive dependence.** If all minimal sets in `Z` have dimension at
most `m`, and `Y` does not span the space spanned by `Z`, then `n + 1` points of `Z`, for some
`1 ≤ n ≤ m`, increase the dimension of `Y` by at least `n`. -/
private theorem exists_enlargement [DecidableEq E] {Y Z : Finset E} {m : ℕ} (hY : PosDep Y)
    (hZ : PosDep Z) (hYZ : Y ⊆ Z) (hm : ∀ C ⊆ Z, PosDep C → #C ≤ rk C + 1 → rk C ≤ m)
    (hlt : rk Y < rk Z) :
    ∃ T ⊆ Z, ∃ n, 1 ≤ n ∧ n ≤ m ∧ #T = n + 1 ∧ PosDep (Y ∪ T) ∧ rk Y + n ≤ rk (Y ∪ T) := by
  obtain ⟨-, c, hc, hc0⟩ := hZ
  set W := Submodule.span ℝ (Y : Set E) with hW
  -- a point outside of the span
  obtain ⟨z, hz, hzW⟩ : ∃ z ∈ Z, z ∉ W := by
    by_contra! h
    exact absurd (Submodule.finrank_mono (Submodule.span_le.2 fun v hv => h v hv)) (not_le.2 hlt)
  -- points for a negative multiple of it, modulo the span
  obtain ⟨T, hTZ, hT, a, ha, hsum⟩ := exists_linearIndepOn_map W.mkQ (Z.erase z) (c := c)
    fun v hv => hc v (Finset.mem_of_mem_erase hv)
  have hzT : z ∉ T := fun h => Finset.notMem_erase z Z (hTZ h)
  obtain ⟨e, he, hesum⟩ := exists_pos_union (Y := {z}) (Z := T) (a := c) (b := a)
    (fun v hv => by rw [Finset.mem_singleton.1 hv]; exact hc z hz) ha
  rw [sum_singleton] at hesum
  have hw : c z • z + ∑ v ∈ T, a v • v ∈ W := by
    rw [← W.ker_mkQ, LinearMap.mem_ker, map_add, map_smul, map_sum]
    simp only [map_smul]
    rw [hsum, add_sum_erase _ (fun v => c v • W.mkQ v) hz]
    simp only [← map_smul]
    rw [← map_sum, hc0, map_zero]
  have hne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.1 h, sum_empty, add_zero] at hw
    exact hzW ((W.smul_mem_iff (hc z hz).ne').1 hw)
  have hTW : ∀ v ∈ T, v ∉ W := fun v hv hvW =>
    hT.ne_zero hv ((Submodule.Quotient.mk_eq_zero W).2 hvW)
  -- independent sets in the span stay independent
  have hindep : ∀ B : Finset E, (B : Set E) ⊆ W → LinearIndepOn ℝ id (B : Set E) →
      LinearIndepOn ℝ id ((B ∪ T : Finset E) : Set E) ∧ #(B ∪ T) = #B + #T := fun B hBW hB => by
    refine ⟨?_, Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun v hv hvT =>
      hTW v hvT (hBW hv))⟩
    rw [Finset.coe_union]
    exact LinearIndepOn.union_id_of_quotient hBW hB hT
  refine ⟨insert z T, Finset.insert_subset hz (hTZ.trans (Finset.erase_subset _ _)), #T,
    hne.card_pos, ?_, Finset.card_insert_of_notMem hzT, ⟨hY.1.mono Finset.subset_union_left, ?_⟩,
    ?_⟩
  · -- a minimal set of dimension at least `#T`
    obtain ⟨g, hg, hgsum⟩ := hY.exists_pos (neg_mem hw)
    obtain ⟨B, hBY, hB, b, hb, hbsum⟩ := exists_linearIndepOn_conic_combination Y g
      fun v hv => (hg v hv).le
    have hBW : (B : Set E) ⊆ W := (Finset.coe_subset.2 hBY).trans Submodule.subset_span
    obtain ⟨h1, h2⟩ := hindep B hBW hB
    have h3 := card_le_rk (Y := B ∪ insert z T) h1 (Submodule.subset_span.trans
      (Submodule.span_mono (Finset.coe_subset.2 (Finset.union_subset_union_right
        (Finset.subset_insert z T)))))
    refine le_trans (by omega) (hm (B ∪ insert z T) (Finset.union_subset (hBY.trans hYZ)
      (Finset.insert_subset hz (hTZ.trans (Finset.erase_subset _ _)))) ⟨?_, ?_⟩ ?_)
    · exact (Finset.insert_nonempty z T).mono Finset.subset_union_right
    · obtain ⟨f, hf, hfsum⟩ := exists_pos_union hb he
      refine ⟨f, hf, ?_⟩
      rw [Finset.insert_eq, hfsum, hesum, hbsum, hgsum, neg_add_cancel]
    · have h4 := Finset.card_union_le B (insert z T)
      have h5 := Finset.card_insert_le z T
      omega
  · obtain ⟨g, hg, hgsum⟩ := hY.exists_pos (neg_mem hw)
    obtain ⟨f, hf, hfsum⟩ := exists_pos_union hg he
    refine ⟨f, hf, ?_⟩
    rw [Finset.insert_eq, hfsum, hesum, hgsum, neg_add_cancel]
  · obtain ⟨B, hBY, hB, hBc⟩ := exists_basis_subset Y
    obtain ⟨h1, h2⟩ := hindep B ((Finset.coe_subset.2 hBY).trans Submodule.subset_span) hB
    have h3 := card_le_rk (Y := Y ∪ insert z T) h1 (Submodule.subset_span.trans
      (Submodule.span_mono (Finset.coe_subset.2 (Finset.union_subset_union hBY
        (Finset.subset_insert z T)))))
    omega

/-- The theorem of Bonnice and Klee for positive dependences. -/
private theorem PosDep.exists_card_le [FiniteDimensional ℝ E] {Z : Finset E} (hZ : PosDep Z) {k : ℕ}
    (hk : k ≤ rk Z) : ∃ Y ⊆ Z, PosDep Y ∧ k ≤ rk Y ∧ #Y ≤ max (2 * k) (finrank ℝ E + 1) := by
  classical
  by_cases h : ∃ C ⊆ Z, PosDep C ∧ #C ≤ rk C + 1 ∧ k ≤ rk C
  · obtain ⟨C, hCZ, hC, hCc, hCk⟩ := h
    exact ⟨C, hCZ, hC, hCk, le_max_of_le_right
      (hCc.trans (Nat.succ_le_succ (Submodule.finrank_le _)))⟩
  push Not at h
  -- a minimal set of the largest dimension
  obtain ⟨C, hC, hmax⟩ := ({C ∈ Z.powerset | PosDep C ∧ #C ≤ rk C + 1} : Finset _).exists_max_image
    rk (by
      obtain ⟨C, hCZ, hC, hCc⟩ := hZ.exists_minimal
      exact ⟨C, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hCZ, hC, hCc⟩⟩)
  obtain ⟨hCZ, hCd, hCc⟩ := Finset.mem_filter.1 hC
  rw [Finset.mem_powerset] at hCZ
  have hm : ∀ D ⊆ Z, PosDep D → #D ≤ rk D + 1 → rk D ≤ rk C := fun D hDZ hD hDc =>
    hmax D (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hDZ, hD, hDc⟩)
  have key : ∀ N, ∀ Y ⊆ Z, PosDep Y → #Y + rk C ≤ 2 * rk Y + 1 → k - rk Y = N → rk Y < k →
      ∃ Y ⊆ Z, PosDep Y ∧ k ≤ rk Y ∧ #Y ≤ 2 * k := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro Y hYZ hY hYc hN hYk
      obtain ⟨T, hTZ, n, hn1, hnm, hTc, hYT, hrk⟩ := exists_enlargement hY hZ hYZ hm
        (hYk.trans_le hk)
      have hcard := Finset.card_union_le Y T
      by_cases hlt : rk (Y ∪ T) < k
      · exact ih _ (by omega) (Y ∪ T) (Finset.union_subset hYZ hTZ) hYT (by omega) rfl hlt
      · exact ⟨Y ∪ T, Finset.union_subset hYZ hTZ, hYT, not_lt.1 hlt, by omega⟩
  obtain ⟨Y, hYZ, hY, hYk, hYc⟩ := key _ C hCZ hCd (by omega) rfl (h C hCZ hCd hCc)
  exact ⟨Y, hYZ, hY, hYk, le_max_of_le_left hYc⟩

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point `x` is a *`k`-interior point* of `C` if it is in the relative interior of the convex
hull of some `k + 1` affinely independent points of `C`. -/
def IsKInteriorPoint (k : ℕ) (C : Set E) (x : E) : Prop :=
  ∃ p : Fin (k + 1) → E, AffineIndependent ℝ p ∧ (∀ i, p i ∈ C) ∧
    x ∈ intrinsicInterior ℝ (convexHull ℝ (range p))

/-- A `k`-interior point is a combination of `k + 1` affinely independent points with positive
coefficients. -/
theorem isKInteriorPoint_iff_exists_sum {k : ℕ} {C : Set E} {x : E} :
    IsKInteriorPoint k C x ↔ ∃ (p : Fin (k + 1) → E) (w : Fin (k + 1) → ℝ), AffineIndependent ℝ p ∧
      (∀ i, p i ∈ C) ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • p i = x := by
  refine exists_congr fun p => ⟨fun ⟨hp, hC, hx⟩ => ?_, fun ⟨w, hp, hC, hw, hw1, hx⟩ =>
    ⟨hp, hC, hp.mem_intrinsicInterior_convexHull_iff.2 ⟨w, hw, hw1, ?_⟩⟩⟩
  · obtain ⟨w, hw, hw1, hx⟩ := hp.mem_intrinsicInterior_convexHull_iff.1 hx
    exact ⟨w, hp, hC, hw, hw1, by
      rw [← hx, Finset.affineCombination_eq_linear_combination _ _ _ hw1]⟩
  · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, hx]

/-- Translations of `k`-interior points. -/
theorem IsKInteriorPoint.vadd {k : ℕ} {C : Set E} {x : E} (h : IsKInteriorPoint k C x) (t : E) :
    IsKInteriorPoint k (t +ᵥ C) (t + x) := by
  obtain ⟨p, w, hp, hC, hw, hw1, hx⟩ := isKInteriorPoint_iff_exists_sum.1 h
  refine isKInteriorPoint_iff_exists_sum.2 ⟨fun i => t + p i, w, hp.vadd (v := t), fun i =>
    ⟨p i, hC i, rfl⟩, hw, hw1, ?_⟩
  simp only [smul_add, sum_add_distrib, ← sum_smul, hw1, one_smul, hx]

theorem IsKInteriorPoint.mono {k : ℕ} {C D : Set E} {x : E} (h : IsKInteriorPoint k C x)
    (hCD : C ⊆ D) : IsKInteriorPoint k D x :=
  let ⟨p, hp, hC, hx⟩ := h
  ⟨p, hp, fun i => hCD (hC i), hx⟩

/-- The `0`-interior points of a set are its points. -/
theorem isKInteriorPoint_zero_iff {C : Set E} {x : E} : IsKInteriorPoint 0 C x ↔ x ∈ C := by
  rw [isKInteriorPoint_iff_exists_sum]
  constructor
  · rintro ⟨p, w, -, hC, -, hw1, rfl⟩
    rw [Fin.sum_univ_one] at hw1 ⊢
    rw [hw1, one_smul]
    exact hC _
  · intro hx
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    exact ⟨fun _ => x, fun _ => 1, affineIndependent_of_subsingleton ℝ _, fun _ => hx,
      fun _ => one_pos, by simp, by simp⟩

/-- A positive dependence in `X` from a representation of the origin as a `k`-interior point. -/
private theorem IsKInteriorPoint.exists_posDep {k : ℕ} {X : Set E}
    (h : IsKInteriorPoint k (convexHull ℝ X) 0) :
    ∃ Z : Finset E, (Z : Set E) ⊆ X ∧ PosDep Z ∧ k ≤ rk Z := by
  classical
  obtain ⟨p, w, hp, hC, hw, -, hx⟩ := isKInteriorPoint_iff_exists_sum.1 h
  -- the points as combinations with positive coefficients
  have hrep : ∀ i, ∃ (S : Finset E) (a : E → ℝ), (S : Set E) ⊆ X ∧ S.Nonempty ∧
      (∀ v ∈ S, 0 < a v) ∧ ∑ v ∈ S, a v • v = p i := fun i => by
    have h1 := hC i
    rw [convexHull_eq_union_convexHull_finite_subsets] at h1
    obtain ⟨S, hSX, hS⟩ := mem_iUnion₂.1 h1
    obtain ⟨a, ha, ha1, hsum⟩ := Finset.mem_convexHull'.1 hS
    refine ⟨{v ∈ S | a v ≠ 0}, a, fun v hv => hSX (Finset.mem_filter.1 hv).1, ?_, fun v hv => ?_,
      ?_⟩
    · by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      rw [← sum_filter_ne_zero, h0, sum_empty] at ha1
      exact zero_ne_one ha1
    · obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hv
      exact (ha v h2).lt_of_ne' h3
    · rw [← hsum]
      exact sum_filter_of_ne fun v _ h2 h3 => h2 (by rw [h3, zero_smul])
  choose S a hSX hSne ha hsum using hrep
  let Z := univ.biUnion S
  have hSZ : ∀ i, S i ⊆ Z := fun i => Finset.subset_biUnion_of_mem S (Finset.mem_univ i)
  refine ⟨Z, fun v hv => ?_, ⟨(hSne 0).mono (hSZ 0), fun v => ∑ i, if v ∈ S i then w i * a i v
    else 0, fun v hv => ?_, ?_⟩, ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hv)
    exact hSX i hi
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hv
    refine sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · split_ifs with hj
      · exact (mul_pos (hw j) (ha j v hj)).le
      · exact le_rfl
    · simpa [hi] using mul_pos (hw i) (ha i v hi)
  · simp only [sum_smul, ite_smul, zero_smul]
    rw [sum_comm]
    refine Eq.trans ?_ hx
    refine sum_congr rfl fun i _ => ?_
    rw [sum_ite_mem, Finset.inter_eq_right.2 (hSZ i), ← hsum i, smul_sum]
    exact sum_congr rfl fun v _ => mul_smul _ _ _
  · have h1 := AffineIndependent.finrank_vectorSpan hp (n := k) (by simp)
    rw [← h1]
    refine Submodule.finrank_mono ?_
    have h2 : ∀ i, p i ∈ Submodule.span ℝ (Z : Set E) := fun i => by
      rw [← hsum i]
      exact sum_mem fun v hv => Submodule.smul_mem _ _ (Submodule.subset_span (hSZ i hv))
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact sub_mem (h2 i) (h2 j)

/-- If a set contains positive multiples of all vectors in the span of `k` linearly independent
vectors, then the origin is a `k`-interior point. -/
private theorem isKInteriorPoint_zero_of_forall_exists_smul_mem {k : ℕ} {v : Fin k → E}
    (hv : LinearIndependent ℝ v) {C : Set E}
    (hC : ∀ u ∈ Submodule.span ℝ (range v), ∃ δ : ℝ, 0 < δ ∧ δ • u ∈ C) :
    IsKInteriorPoint k C 0 := by
  have hvC : ∀ i, v i ∈ Submodule.span ℝ (range v) := fun i =>
    Submodule.subset_span (mem_range_self i)
  obtain ⟨δ₀, hδ₀, h0⟩ := hC (-∑ i, v i) (neg_mem (sum_mem fun i _ => hvC i))
  choose δ hδ hδC using fun i => hC (v i) (hvC i)
  let p : Fin (k + 1) → E := Fin.cons (δ₀ • -∑ i, v i) fun i => δ i • v i
  let w : Fin (k + 1) → ℝ := Fin.cons δ₀⁻¹ fun i => (δ i)⁻¹
  have hw : ∀ i, 0 < w i := Fin.cases (inv_pos.2 hδ₀) fun i => inv_pos.2 (hδ i)
  have hwpos : 0 < ∑ i, w i := sum_pos (fun i _ => hw i) univ_nonempty
  have hwsum : ∑ i, w i • p i = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [w, p, Fin.cons_zero, Fin.cons_succ, smul_smul, inv_mul_cancel₀ hδ₀.ne',
      inv_mul_cancel₀ (hδ _).ne', one_smul]
    exact neg_add_cancel _
  refine isKInteriorPoint_iff_exists_sum.2 ⟨p, fun i => (∑ i, w i)⁻¹ * w i, ?_,
    Fin.cases h0 hδC, fun i => mul_pos (inv_pos.2 hwpos) (hw i), ?_, ?_⟩
  · rw [affineIndependent_iff_of_fintype]
    intro μ hμ hμp
    rw [univ.weightedVSub_eq_linear_combination hμ, Fin.sum_univ_succ] at hμp
    simp only [p, Fin.cons_zero, Fin.cons_succ, smul_smul] at hμp
    have h1 : ∑ i, (μ i.succ * δ i - μ 0 * δ₀) • v i = 0 := by
      rw [← hμp]
      simp only [sub_smul, sum_sub_distrib, ← smul_sum, smul_neg]
      abel
    have h2 : ∀ i : Fin k, μ i.succ = μ 0 * (δ₀ / δ i) := fun i => by
      have h3 := Fintype.linearIndependent_iff.1 hv _ h1 i
      rw [← mul_div_assoc, eq_div_iff (hδ i).ne']
      linarith
    have h4 : μ 0 * (1 + ∑ i, δ₀ / δ i) = 0 := by
      rw [Fin.sum_univ_succ] at hμ
      rw [← hμ, mul_add, mul_one, mul_sum]
      simp only [h2]
    have h5 : μ 0 = 0 := (mul_eq_zero.1 h4).resolve_right
      (add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => (div_pos hδ₀ (hδ i)).le)).ne'
    exact Fin.cases h5 fun i => by rw [h2, h5, zero_mul]
  · rw [← mul_sum, inv_mul_cancel₀ hwpos.ne']
  · simp only [mul_smul, ← smul_sum, hwsum, smul_zero]

/-- The origin is a `k`-interior point of the convex hull of a set with a positive dependence. -/
private theorem PosDep.isKInteriorPoint {Y : Finset E} (hY : PosDep Y) {k : ℕ} (hk : k ≤ rk Y) :
    IsKInteriorPoint k (convexHull ℝ (Y : Set E)) 0 := by
  obtain ⟨B, hBY, hB, hBc⟩ := exists_basis_subset Y
  obtain ⟨T, hTB, hTc⟩ := Finset.exists_subset_card_eq (hk.trans hBc.ge)
  let e : Fin k ≃ T := (finCongr hTc.symm).trans T.equivFin.symm
  have hv : LinearIndependent ℝ fun i => (e i : E) :=
    (show LinearIndependent ℝ fun x : T => (x : E) from
      hB.mono (Finset.coe_subset.2 hTB)).comp e e.injective
  refine isKInteriorPoint_zero_of_forall_exists_smul_mem hv fun u hu => ?_
  obtain ⟨a, ha, hsum⟩ := hY.exists_pos (Submodule.span_mono (range_subset_iff.2 fun i =>
    hBY (hTB (e i).2)) hu)
  have hpos : 0 < ∑ x ∈ Y, a x := sum_pos ha hY.1
  refine ⟨(∑ x ∈ Y, a x)⁻¹, inv_pos.2 hpos, ?_⟩
  rw [← hsum]
  exact Finset.centerMass_mem_convexHull Y (fun x hx => (ha x hx).le) hpos fun x hx => hx

variable [FiniteDimensional ℝ E]

/-- **The theorem of Bonnice and Klee**: in a `d`-dimensional real normed space every `k`-interior
point of the convex hull of `X` is a `k`-interior point of the convex hull of a subset `Y` of `X`
with at most `max (2 k) (d + 1)` points. -/
theorem IsKInteriorPoint.exists_card_le {k : ℕ} {X : Set E} {x : E}
    (h : IsKInteriorPoint k (convexHull ℝ X) x) :
    ∃ Y : Finset E, (Y : Set E) ⊆ X ∧ #Y ≤ max (2 * k) (finrank ℝ E + 1) ∧
      IsKInteriorPoint k (convexHull ℝ (Y : Set E)) x := by
  classical
  have h0 := h.vadd (-x)
  rw [← convexHull_vadd, neg_add_cancel] at h0
  obtain ⟨Z, hZX, hZ, hk⟩ := h0.exists_posDep
  obtain ⟨Y, hYZ, hY, hYk, hYc⟩ := hZ.exists_card_le hk
  refine ⟨Y.image fun t => x + t, ?_, Finset.card_image_le.trans hYc, ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨s, hs, rfl⟩ := hZX (hYZ ht)
    simpa using hs
  · rw [Finset.coe_image]
    change IsKInteriorPoint k (convexHull ℝ (x +ᵥ (Y : Set E))) x
    have h1 := (hY.isKInteriorPoint hYk).vadd x
    rwa [← convexHull_vadd, add_zero] at h1

/-- In a `d`-dimensional space the `d`-interior points of a convex set are its interior points. -/
theorem isKInteriorPoint_finrank_iff {C : Set E} (hC : Convex ℝ C) {x : E} :
    IsKInteriorPoint (finrank ℝ E) C x ↔ x ∈ interior C := by
  constructor
  · rintro ⟨p, hp, hpC, hx⟩
    obtain ⟨w, hw, hw1, rfl⟩ := hp.mem_intrinsicInterior_convexHull_iff.1 hx
    let b : AffineBasis (Fin (finrank ℝ E + 1)) ℝ E :=
      ⟨p, hp, (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one hp).2 (by simp)⟩
    refine interior_mono (convexHull_min (range_subset_iff.2 hpC) hC) ?_
    change univ.affineCombination ℝ b w ∈ interior (convexHull ℝ (range b))
    rw [b.interior_convexHull]
    intro i
    rw [b.coord_apply_combination_of_mem (Finset.mem_univ i) hw1]
    exact hw i
  · intro hx
    have h0 : -x +ᵥ C ∈ 𝓝 (0 : E) := by
      have h1 := vadd_mem_nhds_vadd (-x) (mem_interior_iff_mem_nhds.1 hx)
      rwa [vadd_eq_add, neg_add_cancel] at h1
    have h1 := (isKInteriorPoint_zero_of_forall_exists_smul_mem (finBasis ℝ E).linearIndependent
      (C := -x +ᵥ C) fun u _ => ?_).vadd x
    · rwa [add_zero, vadd_vadd, add_neg_cancel, zero_vadd] at h1
    · have h2 : Tendsto (fun δ : ℝ => δ • u) (𝓝[>] 0) (𝓝 0) := by
        have h3 : Tendsto (fun δ : ℝ => δ • u) (𝓝 0) (𝓝 ((0 : ℝ) • u)) :=
          (continuous_id.smul continuous_const).tendsto 0
        rw [zero_smul] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      obtain ⟨δ, hδ, hδ0⟩ := ((h2.eventually h0).and self_mem_nhdsWithin).exists
      exact ⟨δ, hδ0, hδ⟩

end TopComb
