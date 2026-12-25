module

public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import TopComb.Tverberg.VanKampenFlores

@[expose] public section

/-!
# Twelve points in three-space form three intersecting tetrahedra

`exists_three_tetrahedra` is the theorem of J. R. Reay, *Twelve general position points always form
three intersecting tetrahedra*, Discrete Math. 28 (1979), 193–199: if no four of twelve points of
`ℝ³` lie in a plane, the points can be split into three sets of four points such that the three
tetrahedra have a common interior point.

The generalized van Kampen–Flores theorem for `r = d = 3` gives, for eleven of the points, a point
`x` in three disjoint simplices with at most three vertices each. As no four points are coplanar,
the simplices are three triangles, or two triangles and one segment. The other points are
distributed so that some direction `w` points from `x` into the interior of each tetrahedron
(`eventually_mem_interior`). The directions are found with a linear functional for the plane of
every triangle (`exists_normal`).
-/

noncomputable section

open Finset Filter Topology Module

namespace TopComb

namespace TwelvePoints

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- No four of the points `p j` lie in a plane: every four of them are affinely independent. -/
def NoFourCoplanar (p : Fin m → E) : Prop :=
  ∀ S : Finset (Fin m), #S = 4 → AffineIndependent ℝ fun j : S => p j

/-- Four of the points form an affine basis of a three-dimensional space. -/
theorem exists_affineBasis [FiniteDimensional ℝ E] (hE : finrank ℝ E = 3) {p : Fin m → E}
    (hp : NoFourCoplanar p) {S : Finset (Fin m)} (hS : #S = 4) :
    ∃ b : AffineBasis S ℝ E, ∀ j : S, b j = p j :=
  ⟨⟨fun j => p j, hp S hS, (hp S hS).affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by
    rw [Fintype.card_coe, hS, hE])⟩, fun _ => rfl⟩

/-- Every point is an affine combination of four of the points. -/
theorem exists_combination [FiniteDimensional ℝ E] (hE : finrank ℝ E = 3) {p : Fin m → E}
    (hp : NoFourCoplanar p) {S : Finset (Fin m)} (hS : #S = 4) (y : E) :
    ∃ c : Fin m → ℝ, ∑ j ∈ S, c j = 1 ∧ ∑ j ∈ S, c j • p j = y := by
  classical
  obtain ⟨b, hb⟩ := exists_affineBasis hE hp hS
  refine ⟨fun j => if h : j ∈ S then b.coord ⟨j, h⟩ y else 0, ?_, ?_⟩
  · rw [← sum_coe_sort]
    simpa using b.sum_coord_apply_eq_one y
  · rw [← sum_coe_sort]
    simpa [hb] using b.linear_combination_coord_eq_self y

/-- An affine relation between at most four of the points is trivial. -/
theorem eq_zero_of_relation {p : Fin m → E} (hp : NoFourCoplanar p) (hm : 4 ≤ m)
    {S : Finset (Fin m)} (hS : #S ≤ 4) {c : Fin m → ℝ} (h0 : ∑ j ∈ S, c j = 0)
    (h : ∑ j ∈ S, c j • p j = 0) : ∀ j ∈ S, c j = 0 := by
  classical
  obtain ⟨S', hSS', -, hS'⟩ := exists_subsuperset_card_eq (subset_univ S) hS (by simpa using hm)
  have hc : ∀ j ∈ S', j ∉ S → (if j ∈ S then c j else 0) = 0 := fun j _ hj => ite_eq_right hj
  have hind := affineIndependent_iff.1 (hp S' hS') univ
    (fun j => if (j : Fin m) ∈ S then c j else 0)
    (by
      rw [sum_coe_sort S' fun j => if j ∈ S then c j else 0, ← sum_subset hSS' hc,
        sum_congr rfl fun j hj => ite_eq_left hj, h0])
    (by
      rw [sum_coe_sort S' fun j => (if j ∈ S then c j else 0) • p j,
        ← sum_subset hSS' fun j hj hj' => by rw [hc j hj hj', zero_smul],
        sum_congr rfl fun j hj => by rw [ite_eq_left hj], h])
  intro j hj
  simpa [hj] using hind ⟨j, hSS' hj⟩ (mem_univ _)

/-- Combinations of four of the points with positive weights are interior points of the
tetrahedron. -/
theorem mem_interior_of_pos [FiniteDimensional ℝ E] (hE : finrank ℝ E = 3) {p : Fin m → E}
    (hp : NoFourCoplanar p) {S : Finset (Fin m)} (hS : #S = 4) {c : Fin m → ℝ}
    (h1 : ∑ j ∈ S, c j = 1) (hc : ∀ j ∈ S, 0 < c j) :
    ∑ j ∈ S, c j • p j ∈ interior (convexHull ℝ (p '' ↑S)) := by
  obtain ⟨b, hb⟩ := exists_affineBasis hE hp hS
  have hr : p '' ↑S = Set.range b := by
    ext y
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, hb _⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, j.2, (hb j).symm⟩
  rw [hr, b.interior_convexHull]
  intro j
  have h1' : ∑ j : S, c j = 1 := by rw [sum_coe_sort S c, h1]
  have hy : ∑ j ∈ S, c j • p j = univ.affineCombination ℝ b fun j : S => c j := by
    rw [affineCombination_eq_linear_combination _ _ _ h1', ← sum_coe_sort]
    exact sum_congr rfl fun j _ => by rw [hb]
  rw [hy, b.coord_apply_combination_of_mem (mem_univ j) h1']
  exact hc j j.2

/-- Let `x` be a point of the relative interior of the simplex with vertices in `F`. A direction
that is a combination of the vectors `p j - x`, `j ∈ S ⊇ F`, with positive coefficients for `j ∉ F`
points from `x` into the interior of the tetrahedron with vertices in `S`. -/
theorem eventually_mem_interior [FiniteDimensional ℝ E] (hE : finrank ℝ E = 3) {p : Fin m → E}
    (hp : NoFourCoplanar p) {S : Finset (Fin m)} (hS : #S = 4) {u c : Fin m → ℝ}
    (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∑ j ∈ S, u j = 1) (hc : ∀ j ∈ S, u j = 0 → 0 < c j) {x w : E}
    (hx : ∑ j ∈ S, u j • p j = x) (hw : ∑ j ∈ S, c j • (p j - x) = w) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, x + ε • w ∈ interior (convexHull ℝ (p '' ↑S)) := by
  set C := ∑ j ∈ S, c j with hC
  have hpos : ∀ j ∈ S, ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < (1 - ε * C) * u j + ε * c j := by
    intro j hj
    rcases (hu0 j).eq_or_lt with h | h
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [← h, mul_zero, zero_add]
      exact mul_pos hε (hc j hj h.symm)
    · have hcont : Continuous fun ε : ℝ => (1 - ε * C) * u j + ε * c j := by fun_prop
      refine nhdsWithin_le_nhds ((hcont.tendsto 0).eventually (lt_mem_nhds ?_))
      simpa using h
  filter_upwards [(eventually_all_finset S).2 hpos] with ε hε
  have h1 : ∑ j ∈ S, ((1 - ε * C) * u j + ε * c j) = 1 := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hu1, ← hC]
    ring
  have h2 : ∑ j ∈ S, ((1 - ε * C) * u j + ε * c j) • p j = x + ε • w := by
    simp only [add_smul, mul_smul, sum_add_distrib, ← smul_sum]
    rw [hx, ← hw]
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, ← hC, sub_smul, one_smul, mul_smul]
    abel
  rw [← h2]
  exact mem_interior_of_pos hE hp hS h1 hε

/-- **The plane of a triangle.** For a point `x` of the plane of three of the points, some linear
functional vanishes on `p j - x` exactly for these three points. -/
theorem exists_normal [FiniteDimensional ℝ E] (hE : finrank ℝ E = 3) {p : Fin m → E}
    (hp : NoFourCoplanar p) (hm : 4 ≤ m) {F : Finset (Fin m)} (hF : #F = 3) {u : Fin m → ℝ}
    (hu1 : ∑ j ∈ F, u j = 1) {x : E} (hx : ∑ j ∈ F, u j • p j = x) :
    ∃ n : E →ₗ[ℝ] ℝ, (∀ j ∈ F, n (p j - x) = 0) ∧ ∀ q ∉ F, n (p q - x) ≠ 0 := by
  classical
  obtain ⟨q, hq⟩ : ∃ q, q ∉ F := by
    by_contra h
    push Not at h
    have := card_le_card (fun j _ => h j : (univ : Finset (Fin m)) ⊆ F)
    rw [card_univ, Fintype.card_fin] at this
    omega
  have hS : #(insert q F) = 4 := by rw [card_insert_of_notMem hq, hF]
  obtain ⟨b, hb⟩ := exists_affineBasis hE hp hS
  let q' : (insert q F : Finset (Fin m)) := ⟨q, mem_insert_self _ _⟩
  have hn : ∀ y z, (b.coord q').linear (y - z) = b.coord q' y - b.coord q' z := fun y z =>
    (b.coord q').linear_apply_vsub y z
  have hF0 : ∀ j ∈ F, b.coord q' (p j) = 0 := fun j hj => by
    rw [← hb ⟨j, mem_insert_of_mem hj⟩]
    refine b.coord_apply_ne fun h => hq ?_
    rw [show q = j from congrArg Subtype.val h]
    exact hj
  have hx0 : b.coord q' x = 0 := by
    have h : ∑ j ∈ F, u j • (p j - x) = 0 := by
      simp only [smul_sub, sum_sub_distrib, ← sum_smul, hu1, one_smul, hx, sub_self]
    have h' := congrArg (b.coord q').linear h
    simp only [map_sum, map_smul, map_zero, hn, smul_eq_mul] at h'
    rw [sum_congr rfl fun j hj => by rw [hF0 j hj, zero_sub], ← sum_mul, hu1, one_mul,
      neg_eq_zero] at h'
    exact h'
  refine ⟨(b.coord q').linear, fun j hj => by rw [hn, hF0 j hj, hx0, sub_zero], fun s hs h => ?_⟩
  rw [hn, hx0, sub_zero] at h
  have h1 := b.sum_coord_apply_eq_one (p s)
  have h2 := b.linear_combination_coord_eq_self (p s)
  -- `p s` is an affine combination of the points in `F`
  let c : Fin m → ℝ := fun j => if hj : j ∈ insert q F then b.coord ⟨j, hj⟩ (p s) else 0
  have hcq : c q = 0 := by
    change (if hj : q ∈ insert q F then b.coord ⟨q, hj⟩ (p s) else 0) = 0
    rw [dite_eq_left (mem_insert_self q F)]
    exact h
  have h1' : ∑ j ∈ F, c j = 1 := by
    rw [← h1, ← zero_add (∑ j ∈ F, c j), ← hcq, ← sum_insert hq, ← sum_coe_sort]
    exact sum_congr rfl fun j _ => by simp only [c, j.2, dite_true]
  have h2' : ∑ j ∈ F, c j • p j = p s := by
    rw [← h2, ← zero_add (∑ j ∈ F, c j • p j), ← zero_smul ℝ (p q), ← hcq,
      ← sum_insert (f := fun j => c j • p j) hq, ← sum_coe_sort]
    exact sum_congr rfl fun j _ => by simp only [c, j.2, dite_true, hb]
  have hup : ∀ j ∈ F, Function.update c s (-1) j = c j := fun j hj =>
    Function.update_of_ne (fun h' : j = s => hs (h' ▸ hj)) _ _
  have hrel := eq_zero_of_relation hp hm (S := insert s F) (c := Function.update c s (-1))
    (by rw [card_insert_of_notMem hs, hF])
    (by rw [sum_insert hs, Function.update_self, sum_congr rfl hup, h1', neg_add_cancel])
    (by
      rw [sum_insert hs, Function.update_self, sum_congr rfl fun j hj => by rw [hup j hj], h2',
        neg_one_smul, neg_add_cancel])
    s (mem_insert_self _ _)
  rw [Function.update_self] at hrel
  norm_num at hrel

/-- A direction on the side of `q` of the plane of a triangle points into the tetrahedron that is
spanned by the triangle and `q`. -/
theorem eventually_mem_interior_insert [FiniteDimensional ℝ E] (hE : finrank ℝ E = 3)
    {p : Fin m → E} (hp : NoFourCoplanar p) {F : Finset (Fin m)} (hF : #F = 3) {u : Fin m → ℝ}
    (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∑ j ∈ F, u j = 1) (hupos : ∀ j ∈ F, u j ≠ 0)
    (hu : ∀ j ∉ F, u j = 0) {x : E} (hx : ∑ j ∈ F, u j • p j = x) {n : E →ₗ[ℝ] ℝ}
    (hn : ∀ j ∈ F, n (p j - x) = 0) {q : Fin m} (hq : q ∉ F) {w : E}
    (hw : 0 < n w * n (p q - x)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, x + ε • w ∈ interior (convexHull ℝ (p '' ↑(insert q F))) := by
  have hS : #(insert q F) = 4 := by rw [card_insert_of_notMem hq, hF]
  obtain ⟨c, hc1, hc⟩ := exists_combination hE hp hS (x + w)
  have hcw : ∑ j ∈ insert q F, c j • (p j - x) = w := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hc1, one_smul, hc, add_sub_cancel_left]
  refine eventually_mem_interior hE hp hS hu0 (c := c) ?_ (fun j hj h => ?_) ?_ hcw
  · rw [sum_insert hq, hu q hq, hu1, zero_add]
  · rcases mem_insert.1 hj with rfl | hj
    · have h1 : n w = c j * n (p j - x) := by
        rw [← hcw, map_sum, sum_insert hq, sum_eq_zero fun i hi => by
          rw [map_smul, hn i hi, smul_zero], add_zero, map_smul, smul_eq_mul]
      rw [h1, mul_assoc] at hw
      exact pos_of_mul_pos_left hw (mul_self_nonneg _)
    · exact absurd h (hupos j hj)
  · rw [sum_insert hq, hu q hq, zero_smul, zero_add, hx]

/-- Finitely many linear functionals take all tuples of values, or are linearly dependent. -/
theorem surjective_or_exists_relation {ι : Type*} [Fintype ι] (n : ι → E →ₗ[ℝ] ℝ) :
    Function.Surjective (fun w i => n i w) ∨ ∃ a : ι → ℝ, a ≠ 0 ∧ ∀ w, ∑ i, a i * n i w = 0 := by
  classical
  by_cases h : LinearMap.range (LinearMap.pi n) = ⊤
  · exact Or.inl (LinearMap.range_eq_top.1 h)
  · obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    have hfs : ∀ y, f y = ∑ i, f (Pi.single i 1) * y i := fun y => by
      conv_lhs => rw [← Finset.univ_sum_single y, map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    refine Or.inr ⟨fun i => f (Pi.single i 1), fun h0 => hf0 (LinearMap.ext fun y => ?_),
      fun w => ?_⟩
    · rw [hfs y]
      exact sum_eq_zero fun i _ => by rw [congrFun h0 i, Pi.zero_apply, zero_mul]
    · rw [← hfs fun i => n i w]
      exact hf ⟨w, rfl⟩

/-- A `3 × 3` matrix of signs without constant columns has a transversal that is not constant. -/
theorem exists_perm_not_constant {α : Type*} (M : Fin 3 → Fin 3 → α)
    (hM : ∀ j, ¬ (M 0 j = M 1 j ∧ M 1 j = M 2 j)) :
    ∃ σ : Equiv.Perm (Fin 3), ¬ (M 0 (σ 0) = M 1 (σ 1) ∧ M 1 (σ 1) = M 2 (σ 2)) := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ : M 0 0 = M 1 1 ∧ M 1 1 = M 2 2 := h 1
  obtain ⟨h3, h4⟩ : M 0 1 = M 1 0 ∧ M 1 0 = M 2 2 := h (Equiv.swap 0 1)
  obtain ⟨h5, h6⟩ : M 0 0 = M 1 2 ∧ M 1 2 = M 2 1 := h (Equiv.swap 1 2)
  exact hM 1 ⟨h3.trans (h4.trans h2.symm), h1.symm.trans (h5.trans h6)⟩

/-- **Three triangles.** Let `n i` be three linear functionals and `y i j` three vectors such that
`n i (y j) ≠ 0`, no two of the functionals being proportional. Then the vectors can be permuted so
that some `w` is on the side of `y (σ i)` for every `n i`. -/
theorem exists_direction_triangles (n : Fin 3 → E →ₗ[ℝ] ℝ) (y : Fin 3 → E)
    (hy : ∀ i j, n i (y j) ≠ 0)
    (hn : ∀ i i', i ≠ i' → ∃ v, n i v = 0 ∧ n i' v ≠ 0) :
    ∃ σ : Equiv.Perm (Fin 3), ∃ w, ∀ i, 0 < n i w * n i (y (σ i)) := by
  rcases surjective_or_exists_relation n with h | ⟨a, ha, hrel⟩
  · obtain ⟨w, hw⟩ := h fun i => n i (y i)
    refine ⟨1, w, fun i => ?_⟩
    rw [show n i w = n i (y i) from congrFun hw i]
    exact mul_self_pos.2 (hy i i)
  simp only [Fin.sum_univ_three] at hrel
  -- all coefficients of the relation are different from zero
  have ha' : ∀ i, a i ≠ 0 := by
    have aux : ∀ i j k : Fin 3, i ≠ j → (∀ w, a i * n i w + a j * n j w + a k * n k w = 0) →
        a i = 0 → a j = 0 ∧ a k = 0 ∨ j = k := by
      intro i j k _ h hi
      by_cases hjk : j = k
      · exact Or.inr hjk
      refine Or.inl ⟨?_, ?_⟩
      · obtain ⟨v, hv, hv'⟩ := hn k j (Ne.symm hjk)
        have := h v
        rw [hi, hv, mul_zero, zero_mul, zero_add, add_zero] at this
        exact (mul_eq_zero.1 this).resolve_right hv'
      · obtain ⟨v, hv, hv'⟩ := hn j k hjk
        have := h v
        rw [hi, hv, mul_zero, zero_mul, zero_add, zero_add] at this
        exact (mul_eq_zero.1 this).resolve_right hv'
    intro i hi
    refine ha (funext fun j => ?_)
    have h0 := aux 0 1 2 (by decide) hrel
    have h1 := aux 1 0 2 (by decide) fun w => by linarith [hrel w]
    have h2 := aux 2 0 1 (by decide) fun w => by linarith [hrel w]
    simp only [show (1 : Fin 3) ≠ 2 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (0 : Fin 3) ≠ 1 by decide, or_false] at h0 h1 h2
    fin_cases i <;> fin_cases j <;>
      first
        | exact hi
        | exact (h0 hi).1
        | exact (h0 hi).2
        | exact (h1 hi).1
        | exact (h1 hi).2
        | exact (h2 hi).1
        | exact (h2 hi).2
  -- signs
  have hne : ∀ i j, a i * n i (y j) ≠ 0 := fun i j => mul_ne_zero (ha' i) (hy i j)
  obtain ⟨σ, hσ⟩ := exists_perm_not_constant (fun i j => decide (0 < a i * n i (y j))) (by
    intro j ⟨h1, h2⟩
    have hs := hrel (y j)
    simp only [decide_eq_decide] at h1 h2
    rcases (hne 0 j).lt_or_gt with h | h
    · have h1' := (hne 1 j).lt_or_gt.resolve_right fun h' => lt_asymm h (h1.2 h')
      have h2' := (hne 2 j).lt_or_gt.resolve_right fun h' => lt_asymm h1' (h2.2 h')
      linarith
    · linarith [h1.1 h, h2.1 (h1.1 h)])
  simp only [decide_eq_decide] at hσ
  -- the first two functionals take all pairs of values
  have hsurj : ∀ s t : ℝ, ∃ w, a 0 * n 0 w = s ∧ a 1 * n 1 w = t := by
    intro s t
    obtain ⟨v, hv, hv'⟩ := hn 0 1 (by decide)
    obtain ⟨v', hv0, hv0'⟩ := hn 1 0 (by decide)
    refine ⟨(s / (a 0 * n 0 v')) • v' + (t / (a 1 * n 1 v)) • v, ?_, ?_⟩
    · rw [map_add, map_smul, map_smul, hv, smul_zero, add_zero, smul_eq_mul]
      field_simp [ha' 0]
    · rw [map_add, map_smul, map_smul, hv0, smul_zero, zero_add, smul_eq_mul]
      field_simp [ha' 1]
  suffices H : ∃ w, ∀ i, 0 < (a i * n i w) * (a i * n i (y (σ i))) by
    obtain ⟨w, hw⟩ := H
    refine ⟨σ, w, fun i => ?_⟩
    have h1 := hw i
    rw [show a i * n i w * (a i * n i (y (σ i))) = a i ^ 2 * (n i w * n i (y (σ i))) by ring] at h1
    exact pos_of_mul_pos_right h1 (sq_nonneg _)
  set e : Fin 3 → ℝ := fun i => a i * n i (y (σ i)) with he
  have hw3 : ∀ s t : ℝ, 0 < s * e 0 → 0 < t * e 1 → 0 < (-s - t) * e 2 →
      ∃ w, ∀ i, 0 < (a i * n i w) * (a i * n i (y (σ i))) := by
    intro s t h0 h1 h2
    obtain ⟨w, hw0, hw1⟩ := hsurj s t
    have hw2 : a 2 * n 2 w = -s - t := by linarith [hrel w]
    refine ⟨w, fun i => ?_⟩
    fin_cases i
    · change 0 < a 0 * n 0 w * e 0
      rwa [hw0]
    · change 0 < a 1 * n 1 w * e 1
      rwa [hw1]
    · change 0 < a 2 * n 2 w * e 2
      rwa [hw2]
  have hσ' : ¬ ((0 < e 0 ↔ 0 < e 1) ∧ (0 < e 1 ↔ 0 < e 2)) := hσ
  have he0 : ∀ i, e i < 0 ∨ 0 < e i := fun i => (hne i (σ i)).lt_or_gt
  rcases he0 0 with h0 | h0 <;> rcases he0 1 with h1 | h1 <;> rcases he0 2 with h2 | h2
  · exact absurd ⟨iff_of_false h0.not_gt h1.not_gt, iff_of_false h1.not_gt h2.not_gt⟩ hσ'
  · exact hw3 (-1) (-1) (by linarith) (by linarith) (by linarith)
  · exact hw3 (-1) 2 (by linarith) (by linarith) (by linarith)
  · exact hw3 (-2) 1 (by linarith) (by linarith) (by linarith)
  · exact hw3 2 (-1) (by linarith) (by linarith) (by linarith)
  · exact hw3 1 (-2) (by linarith) (by linarith) (by linarith)
  · exact hw3 1 1 (by linarith) (by linarith) (by linarith)
  · exact absurd ⟨iff_of_true h0 h1, iff_of_true h1 h2⟩ hσ'

/-- **One segment and two triangles.** Let `v` be a direction in neither of two planes with normals
`n₁` and `n₂`, and let `y j` be four vectors outside the planes. Then the vectors can be numbered so
that some `w = t v + y₀ + y₁` is on the side of `y₂` of the first and on the side of `y₃` of the
second plane. -/
theorem exists_direction_segment (n₁ n₂ : E →ₗ[ℝ] ℝ) {v : E} (h₁ : n₁ v ≠ 0) (h₂ : n₂ v ≠ 0)
    (y : Fin 4 → E) (hy₁ : ∀ j, n₁ (y j) ≠ 0) (hy₂ : ∀ j, n₂ (y j) ≠ 0) :
    ∃ σ : Equiv.Perm (Fin 4), ∃ t : ℝ,
      0 < n₁ (t • v + y (σ 0) + y (σ 1)) * n₁ (y (σ 2)) ∧
      0 < n₂ (t • v + y (σ 0) + y (σ 1)) * n₂ (y (σ 3)) := by
  have hlarge : ∀ a b : ℝ, 0 < a → ∀ᶠ T : ℝ in atTop, 0 < T * a + b := fun a b ha =>
    (tendsto_atTop_add_const_right _ b (tendsto_id.atTop_mul_const ha)).eventually_gt_atTop 0
  by_cases h : ∃ c d, c ≠ d ∧ (0 < n₁ v * n₁ (y c) ↔ 0 < n₂ v * n₂ (y d))
  · obtain ⟨c, d, hcd, hiff⟩ := h
    obtain ⟨σ, rfl, rfl⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 2 = c ∧ σ 3 = d := by
      have hne : (2 : Fin 4) ≠ Equiv.swap 2 c d := fun h => by
        exact hcd ((Equiv.swap 2 c).injective ((Equiv.swap_apply_right 2 c).trans h))
      refine ⟨(Equiv.swap 2 c) * (Equiv.swap 3 (Equiv.swap 2 c d)), ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp : (2 : Fin 4) ≠ 3) hne,
          Equiv.swap_apply_left]
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]
    -- a large multiple of `s v`
    obtain ⟨s, hs1, hs2⟩ : ∃ s : ℝ, 0 < s * (n₁ v * n₁ (y (σ 2))) ∧
        0 < s * (n₂ v * n₂ (y (σ 3))) := by
      by_cases hp : 0 < n₁ v * n₁ (y (σ 2))
      · exact ⟨1, by rwa [one_mul], by rw [one_mul]; exact hiff.1 hp⟩
      · have h1 := lt_of_le_of_ne (not_lt.1 hp) (mul_ne_zero h₁ (hy₁ _))
        have h2 := lt_of_le_of_ne (not_lt.1 fun h => hp (hiff.2 h)) (mul_ne_zero h₂ (hy₂ _))
        exact ⟨-1, by linarith, by linarith⟩
    obtain ⟨T, hT1, hT2⟩ := ((hlarge _ ((n₁ (y (σ 0)) + n₁ (y (σ 1))) * n₁ (y (σ 2))) hs1).and
      (hlarge _ ((n₂ (y (σ 0)) + n₂ (y (σ 1))) * n₂ (y (σ 3))) hs2)).exists
    refine ⟨σ, T * s, ?_, ?_⟩
    · simp only [map_add, map_smul, smul_eq_mul]
      linarith
    · simp only [map_add, map_smul, smul_eq_mul]
      linarith
  · have h' : ∀ c d, c ≠ d → ¬ (0 < n₁ v * n₁ (y c) ↔ 0 < n₂ v * n₂ (y d)) :=
      fun c d hcd hi => h ⟨c, d, hcd, hi⟩
    -- all four vectors are on the same side of each plane
    have hsame : ∀ (n : E →ₗ[ℝ] ℝ), n v ≠ 0 → (∀ j, n (y j) ≠ 0) → ∀ a b,
        (0 < n v * n (y a) ↔ 0 < n v * n (y b)) → 0 < n (y a) * n (y b) := by
      intro n hv hy a b hab
      have h1 : 0 < (n v * n (y a)) * (n v * n (y b)) := by
        rcases (mul_ne_zero hv (hy a)).lt_or_gt with h | h
        · exact mul_pos_of_neg_of_neg h (lt_of_le_of_ne
            (not_lt.1 fun h' => h.not_gt (hab.2 h')) (mul_ne_zero hv (hy b)))
        · exact mul_pos h (hab.1 h)
      rw [show n v * n (y a) * (n v * n (y b)) = n v ^ 2 * (n (y a) * n (y b)) by ring] at h1
      exact pos_of_mul_pos_right h1 (sq_nonneg _)
    have h02 : ∀ a b : Fin 4, a ≠ 3 → b ≠ 3 →
        (0 < n₁ v * n₁ (y a) ↔ 0 < n₁ v * n₁ (y b)) := fun a b ha hb => by
      have h1 := h' a 3 ha
      have h2 := h' b 3 hb
      tauto
    have h03 : ∀ a b : Fin 4, a ≠ 2 → b ≠ 2 →
        (0 < n₂ v * n₂ (y a) ↔ 0 < n₂ v * n₂ (y b)) := fun a b ha hb => by
      have h1 := h' 2 a ha.symm
      have h2 := h' 2 b hb.symm
      tauto
    refine ⟨1, 0, ?_, ?_⟩
    · simp only [zero_smul, zero_add, map_add, add_mul, Equiv.Perm.one_apply]
      exact add_pos (hsame n₁ h₁ hy₁ _ _ (h02 0 2 (by decide) (by decide)))
        (hsame n₁ h₁ hy₁ _ _ (h02 1 2 (by decide) (by decide)))
    · simp only [zero_smul, zero_add, map_add, add_mul, Equiv.Perm.one_apply]
      exact add_pos (hsame n₂ h₂ hy₂ _ _ (h03 0 3 (by decide) (by decide)))
        (hsame n₂ h₂ hy₂ _ _ (h03 1 3 (by decide) (by decide)))

/-- A point of three simplices with vertices among twelve points, given by its weights. -/
structure CommonPoint (p : Fin 12 → E) (u : Fin 3 → Fin 12 → ℝ) (x : E) : Prop where
  nonneg : ∀ i j, 0 ≤ u i j
  sum_eq : ∀ i, ∑ j, u i j = 1
  eq : ∀ i, ∑ j, u i j • p j = x
  disj : ∀ i i', i ≠ i' → Disjoint (supp (u i)) (supp (u i'))
  card : ∀ i, #(supp (u i)) ≤ 3

section CommonPoint

variable {p : Fin 12 → E} {u : Fin 3 → Fin 12 → ℝ} {x : E}

/-- The conclusion of the theorem: three disjoint tetrahedra with a common interior point. -/
def HasTetrahedra (p : Fin 12 → E) : Prop :=
  ∃ G : Fin 3 → Finset (Fin 12), (∀ i, #(G i) = 4) ∧ (∀ i i', i ≠ i' → Disjoint (G i) (G i')) ∧
    (⋂ i, interior (convexHull ℝ (p '' ↑(G i)))).Nonempty

theorem CommonPoint.sum_of_subset (h : CommonPoint p u x) (i : Fin 3) {S : Finset (Fin 12)}
    (hS : supp (u i) ⊆ S) : ∑ j ∈ S, u i j = 1 ∧ ∑ j ∈ S, u i j • p j = x := by
  have h0 : ∀ j ∈ (univ : Finset (Fin 12)), j ∉ S → u i j = 0 := fun j _ hj =>
    notMem_supp.1 fun hj' => hj (hS hj')
  rw [← h.sum_eq i, ← h.eq i]
  exact ⟨sum_subset (subset_univ _) h0, sum_subset (subset_univ _) fun j hj hj' => by
    rw [h0 j hj hj', zero_smul]⟩

/-- Two of the simplices have at least five vertices together. -/
theorem CommonPoint.five_le (h : CommonPoint p u x) (hp : NoFourCoplanar p) {i i' : Fin 3}
    (hi : i ≠ i') : 5 ≤ #(supp (u i)) + #(supp (u i')) := by
  classical
  by_contra hlt
  have h1 := h.sum_of_subset i (subset_union_left (s₂ := supp (u i')))
  have h2 := h.sum_of_subset i' (subset_union_right (s₁ := supp (u i)))
  have hrel := eq_zero_of_relation hp (by norm_num) (S := supp (u i) ∪ supp (u i'))
    (c := fun j => u i j - u i' j) ((card_union_le _ _).trans (by omega))
    (by rw [sum_sub_distrib, h1.1, h2.1, sub_self])
    (by simp only [sub_smul, sum_sub_distrib]; rw [h1.2, h2.2, sub_self])
  obtain ⟨j, hj⟩ : (supp (u i)).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he
    have := h.sum_of_subset i (S := ∅) (by rw [he])
    simp at this
  have h0 : u i' j = 0 := notMem_supp.1 fun hj' => disjoint_left.1 (h.disj i i' hi) hj hj'
  have := hrel j (mem_union_left _ hj)
  rw [h0, sub_zero] at this
  exact mem_supp.1 hj this

/-- Tetrahedra into whose interiors a common direction points have a common interior point. -/
theorem hasTetrahedra_of_eventually {w : E} (G : Fin 3 → Finset (Fin 12)) (hG : ∀ i, #(G i) = 4)
    (hd : ∀ i i', i ≠ i' → Disjoint (G i) (G i'))
    (h : ∀ i, ∀ᶠ ε : ℝ in 𝓝[>] 0, x + ε • w ∈ interior (convexHull ℝ (p '' ↑(G i)))) :
    HasTetrahedra p := by
  obtain ⟨ε, hε⟩ := (eventually_all.2 h).exists
  exact ⟨G, hG, hd, _, Set.mem_iInter.2 hε⟩

/-- Three triangles with a common point. -/
theorem CommonPoint.hasTetrahedra_of_triangles [FiniteDimensional ℝ E] (hE : finrank ℝ E = 3)
    (h : CommonPoint p u x) (hp : NoFourCoplanar p) (h3 : ∀ i, #(supp (u i)) = 3) :
    HasTetrahedra p := by
  classical
  have hN := fun i => exists_normal hE hp (by norm_num) (h3 i) (h.sum_of_subset i subset_rfl).1
    (h.sum_of_subset i subset_rfl).2
  choose n hn0 hn using hN
  set R : Finset (Fin 12) := (univ.biUnion fun i => supp (u i))ᶜ with hR
  have hRc : #R = 3 := by
    rw [hR, card_compl, card_biUnion fun i _ i' _ hi => h.disj i i' hi,
      sum_congr rfl fun i _ => h3 i]
    simp
  let q := R.orderEmbOfFin hRc
  have hq : ∀ j i, q j ∉ supp (u i) := fun j i hj =>
    mem_compl.1 (R.orderEmbOfFin_mem hRc j) (mem_biUnion.2 ⟨i, mem_univ _, hj⟩)
  obtain ⟨σ, w, hw⟩ := exists_direction_triangles n (fun j => p (q j) - x)
    (fun i j => hn i _ (hq j i)) (fun i i' hi => by
      obtain ⟨j, hj⟩ := card_pos.1 (by rw [h3 i]; norm_num : 0 < #(supp (u i)))
      exact ⟨p j - x, hn0 i j hj, hn i' j (disjoint_left.1 (h.disj i i' hi) hj)⟩)
  refine hasTetrahedra_of_eventually (x := x) (w := w) (fun i => insert (q (σ i)) (supp (u i)))
    (fun i => by rw [card_insert_of_notMem (hq _ _), h3 i]) (fun i i' hi => ?_) fun i =>
    eventually_mem_interior_insert hE hp (h3 i) (h.nonneg i) (h.sum_of_subset i subset_rfl).1
      (fun j hj => mem_supp.1 hj) (fun j hj => notMem_supp.1 hj) (h.sum_of_subset i subset_rfl).2
      (hn0 i) (hq _ _) (hw i)
  rw [disjoint_insert_left, disjoint_insert_right, mem_insert, not_or]
  exact ⟨⟨fun h => hi (σ.injective (q.injective h)), hq _ _⟩, hq _ _, h.disj i i' hi⟩

/-- A segment and two triangles with a common point. -/
theorem CommonPoint.hasTetrahedra_of_segment [FiniteDimensional ℝ E] (hE : finrank ℝ E = 3)
    (h : CommonPoint p u x) (hp : NoFourCoplanar p) (h0 : #(supp (u 0)) = 2)
    (h1 : #(supp (u 1)) = 3) (h2 : #(supp (u 2)) = 3) : HasTetrahedra p := by
  classical
  obtain ⟨n₁, hn₁0, hn₁⟩ := exists_normal hE hp (by norm_num) h1 (h.sum_of_subset 1 subset_rfl).1
    (h.sum_of_subset 1 subset_rfl).2
  obtain ⟨n₂, hn₂0, hn₂⟩ := exists_normal hE hp (by norm_num) h2 (h.sum_of_subset 2 subset_rfl).1
    (h.sum_of_subset 2 subset_rfl).2
  set R : Finset (Fin 12) := (univ.biUnion fun i => supp (u i))ᶜ with hR
  have hRc : #R = 4 := by
    rw [hR, card_compl, card_biUnion fun i _ i' _ hi => h.disj i i' hi, Fin.sum_univ_three, h0, h1,
      h2]
    simp
  let q := R.orderEmbOfFin hRc
  have hq : ∀ j i, q j ∉ supp (u i) := fun j i hj =>
    mem_compl.1 (R.orderEmbOfFin_mem hRc j) (mem_biUnion.2 ⟨i, mem_univ _, hj⟩)
  obtain ⟨a, ha⟩ := card_pos.1 (by rw [h0]; norm_num : 0 < #(supp (u 0)))
  obtain ⟨σ, t, hw1, hw2⟩ := exists_direction_segment n₁ n₂ (v := p a - x)
    (hn₁ a (disjoint_left.1 (h.disj 0 1 (by decide)) ha))
    (hn₂ a (disjoint_left.1 (h.disj 0 2 (by decide)) ha)) (fun j => p (q j) - x)
    (fun j => hn₁ _ (hq j 1)) fun j => hn₂ _ (hq j 2)
  have hne : ∀ {i j}, i ≠ j → q (σ i) ≠ q (σ j) := fun hij h => hij (σ.injective (q.injective h))
  have hqa : ∀ j, q j ≠ a := fun j h => hq j 0 (h ▸ ha)
  have hni : ∀ {i j k}, i ≠ j → q (σ i) ∉ insert (q (σ j)) (supp (u k)) := fun hij => by
    rw [mem_insert, not_or]
    exact ⟨hne hij, hq _ _⟩
  have hnot : q (σ 0) ∉ insert (q (σ 1)) (supp (u 0)) := hni (by decide)
  refine hasTetrahedra_of_eventually (x := x)
    (w := t • (p a - x) + (p (q (σ 0)) - x) + (p (q (σ 1)) - x))
    ![insert (q (σ 0)) (insert (q (σ 1)) (supp (u 0))), insert (q (σ 2)) (supp (u 1)),
      insert (q (σ 3)) (supp (u 2))] ?_ ?_ ?_
  · intro i
    fin_cases i
    · change #(insert (q (σ 0)) (insert (q (σ 1)) (supp (u 0)))) = 4
      rw [card_insert_of_notMem hnot, card_insert_of_notMem (hq _ _), h0]
    · change #(insert (q (σ 2)) (supp (u 1))) = 4
      rw [card_insert_of_notMem (hq _ _), h1]
    · change #(insert (q (σ 3)) (supp (u 2))) = 4
      rw [card_insert_of_notMem (hq _ _), h2]
  · have d01 : Disjoint (insert (q (σ 0)) (insert (q (σ 1)) (supp (u 0))))
        (insert (q (σ 2)) (supp (u 1))) := by
      rw [disjoint_insert_left, disjoint_insert_left, disjoint_insert_right]
      exact ⟨hni (by decide), hni (by decide), hq _ _, h.disj 0 1 (by decide)⟩
    have d02 : Disjoint (insert (q (σ 0)) (insert (q (σ 1)) (supp (u 0))))
        (insert (q (σ 3)) (supp (u 2))) := by
      rw [disjoint_insert_left, disjoint_insert_left, disjoint_insert_right]
      exact ⟨hni (by decide), hni (by decide), hq _ _, h.disj 0 2 (by decide)⟩
    have d12 : Disjoint (insert (q (σ 2)) (supp (u 1))) (insert (q (σ 3)) (supp (u 2))) := by
      rw [disjoint_insert_left, disjoint_insert_right]
      exact ⟨hni (by decide), hq _ _, h.disj 1 2 (by decide)⟩
    intro i i' hi
    fin_cases i <;> fin_cases i' <;>
      first
        | exact absurd rfl hi
        | exact d01
        | exact d01.symm
        | exact d02
        | exact d02.symm
        | exact d12
        | exact d12.symm
  · intro i
    fin_cases i
    · have hS : #(insert (q (σ 0)) (insert (q (σ 1)) (supp (u 0)))) = 4 := by
        rw [card_insert_of_notMem hnot, card_insert_of_notMem (hq _ _), h0]
      have hsub : supp (u 0) ⊆ insert (q (σ 0)) (insert (q (σ 1)) (supp (u 0))) :=
        (subset_insert _ _).trans (subset_insert _ _)
      have hs := h.sum_of_subset 0 hsub
      refine eventually_mem_interior hE hp hS (h.nonneg 0) hs.1
        (c := fun j => (if j = a then t else 0) + (if j = q (σ 0) then 1 else 0) +
          if j = q (σ 1) then 1 else 0) (fun j hj hj0 => ?_) hs.2 ?_
      · have hja : j ≠ a := fun h' => mem_supp.1 ha (h' ▸ hj0)
        rcases mem_insert.1 hj with rfl | hj
        · simp [hja, hne (show (0 : Fin 4) ≠ 1 by decide)]
        rcases mem_insert.1 hj with rfl | hj
        · simp [hja, hne (show (1 : Fin 4) ≠ 0 by decide)]
        · exact absurd hj0 (mem_supp.1 hj)
      · simp only [add_smul, sum_add_distrib, ite_smul, zero_smul, one_smul, sum_ite_eq',
          hsub ha, mem_insert_self, mem_insert_of_mem, ite_true]
    · exact eventually_mem_interior_insert hE hp h1 (h.nonneg 1) (h.sum_of_subset 1 subset_rfl).1
        (fun j hj => mem_supp.1 hj) (fun j hj => notMem_supp.1 hj)
        (h.sum_of_subset 1 subset_rfl).2 hn₁0 (hq _ _) hw1
    · exact eventually_mem_interior_insert hE hp h2 (h.nonneg 2) (h.sum_of_subset 2 subset_rfl).1
        (fun j hj => mem_supp.1 hj) (fun j hj => notMem_supp.1 hj)
        (h.sum_of_subset 2 subset_rfl).2 hn₂0 (hq _ _) hw2

theorem CommonPoint.hasTetrahedra [FiniteDimensional ℝ E] (hE : finrank ℝ E = 3)
    (h : CommonPoint p u x) (hp : NoFourCoplanar p) : HasTetrahedra p := by
  by_cases h3 : ∀ i, #(supp (u i)) = 3
  · exact h.hasTetrahedra_of_triangles hE hp h3
  push Not at h3
  obtain ⟨i, hi⟩ := h3
  have hother : ∀ i', i' ≠ i → #(supp (u i')) = 3 ∧ #(supp (u i)) = 2 := fun i' hi' => by
    have h1 := h.five_le hp hi'
    have h2 := h.card i
    have h3 := h.card i'
    omega
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 i
  have hτ : τ 0 = i := Equiv.swap_apply_left _ _
  have hτ' : ∀ j, j ≠ 0 → τ j ≠ i := fun j hj h' => hj (τ.injective (h'.trans hτ.symm))
  have h' : CommonPoint p (u ∘ τ) x := ⟨fun i => h.nonneg _, fun i => h.sum_eq _, fun i => h.eq _,
    fun i i' hi => h.disj _ _ fun h => hi (τ.injective h), fun i => h.card _⟩
  refine h'.hasTetrahedra_of_segment hE hp ?_ (hother _ (hτ' 1 (by decide))).1
    (hother _ (hτ' 2 (by decide))).1
  change #(supp (u (τ 0))) = 2
  rw [hτ]
  exact (hother _ (hτ' 1 (by decide))).2

end CommonPoint

end TwelvePoints

open TwelvePoints

/-- **Twelve general position points always form three intersecting tetrahedra** (J. R. Reay,
Discrete Math. 28 (1979), 193–199). If no four of twelve points of `ℝ³` lie in a plane, the points
can be split into three sets of four points whose convex hulls have a common interior point. -/
theorem exists_three_tetrahedra (p : Fin 12 → Fin 3 → ℝ)
    (hp : ∀ S : Finset (Fin 12), #S = 4 → AffineIndependent ℝ fun j : S => p j) :
    ∃ G : Fin 3 → Finset (Fin 12), (∀ i, #(G i) = 4) ∧ (∀ i i', i ≠ i' → Disjoint (G i) (G i')) ∧
      (⋂ i, interior (convexHull ℝ (p '' ↑(G i)))).Nonempty := by
  obtain ⟨σ, hσ, x, hx⟩ := van_kampen_flores_general (r := 3) (d := 3) (k := 2)
    Nat.prime_three.isPrimePow (by norm_num) (affMap (N := 10) fun j : Fin 11 => p j.castSucc)
    (continuous_affMap _).continuousOn
  choose z hz hzx using hx
  let u : Fin 3 → Fin 12 → ℝ := fun i => Fin.snoc (α := fun _ => ℝ) (z i) 0
  have hcast : ∀ i (j : Fin 11), u i j.castSucc = z i j := fun i j =>
    Fin.snoc_castSucc (α := _) _ _ _
  have hlast : ∀ i, u i (Fin.last 11) = 0 := fun i => Fin.snoc_last (α := fun _ => ℝ) _ _
  have hsupp : ∀ i, ∀ j ∈ supp (u i), ∃ j' ∈ σ i, j = j'.castSucc := fun i j => by
    refine Fin.lastCases (fun h => absurd (hlast i) (mem_supp.1 h)) (fun j h => ?_) j
    have h' := mem_supp.1 h
    rw [hcast] at h'
    exact ⟨j, (hz i).2 (mem_supp.2 h'), rfl⟩
  refine CommonPoint.hasTetrahedra (u := u) (x := x) (by simp)
    ⟨fun i j => ?_, fun i => ?_, fun i => ?_, fun i i' hi => ?_, fun i => ?_⟩ hp
  · refine Fin.lastCases (hlast i).ge (fun j => ?_) j
    rw [hcast]
    exact (hz i).1.1 j
  · rw [Fin.sum_univ_castSucc, hlast, add_zero, sum_congr rfl fun j _ => hcast i j]
    exact (hz i).1.2
  · rw [Fin.sum_univ_castSucc, hlast, zero_smul, add_zero, ← hzx i]
    exact sum_congr rfl fun j _ => by rw [hcast]
  · refine disjoint_left.2 fun j hj hj' => ?_
    obtain ⟨j₁, h₁, rfl⟩ := hsupp i j hj
    obtain ⟨j₂, h₂, h⟩ := hsupp i' _ hj'
    rw [Fin.castSucc_injective _ h] at h₁
    exact disjoint_left.1 (hσ.2 i i' hi) h₁ h₂
  · refine (card_le_card fun j hj => ?_).trans ((card_image_le (s := σ i) (f := Fin.castSucc)).trans
      (hσ.1 i).2)
    obtain ⟨j', h, rfl⟩ := hsupp i j hj
    exact mem_image_of_mem _ h

end TopComb
