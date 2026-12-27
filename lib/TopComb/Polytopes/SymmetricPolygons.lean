module

public import TopComb.Polytopes.CentralSymmetry
public import TopComb.Polytopes.FaceFigures
public import TopComb.Polytopes.PolygonTypes
public import TopComb.Polytopes.ZonotopeCells

/-!
# Centrally symmetric polygons are zonotopes

* `Polytopes.exists_symmetric_labelling`: the vertices of a polygon with the center `c` can be
  numbered cyclically in such a way that `x (i + p) = 2 • c - x i`.
* `Polytopes.symmetric_polygon_eq_zonotope`: **a centrally symmetric polygon with these vertices is
  the zonotope of the vectors `(x (i + 1) - x i) / 2`, `i < p`.**

The proof of the second result compares support functions: a linear form decreases along the
vertices from a vertex where it is largest to the opposite vertex, because a local maximum on the
vertices is a maximum.

* `Polytopes.exists_zonotope_eq_of_isCenter`: every centrally symmetric polygon is a zonotope.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Example 7.14.
-/

@[expose] public section

open Set Module Convex

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {p : ℕ} {x : ℕ → E}
  {c : E}

/-- The sequence `x` runs cyclically through the vertices of the polygon `P` with the center `c`:
there are `2 * p` vertices, consecutive ones are joined by an edge, and `x (i + p)` is opposite to
`x i`. -/
structure IsSymmetricLabelling (P : Set E) (c : E) (p : ℕ) (x : ℕ → E) : Prop where
  /-- The values are the vertices. -/
  range_eq : range x = P.extremePoints ℝ
  /-- Two values agree if and only if the indices are congruent modulo `2 * p`. -/
  eq_iff : ∀ i j, x i = x j ↔ i ≡ j [MOD 2 * p]
  /-- Consecutive vertices are joined by an edge. -/
  isFace : ∀ i, IsFace P (segment ℝ (x i) (x (i + 1)))
  /-- The vertices `x i` and `x (i + p)` are opposite. -/
  add_half : ∀ i, x (i + p) = c + c - x i

private theorem nonempty_of_affineDim_eq_two (hd : affineDim P = 2) : P.Nonempty := by
  by_contra hP
  rw [not_nonempty_iff_eq_empty.1 hP, affineDim_def, vectorSpan_empty, finrank_bot] at hd
  omega

namespace IsSymmetricLabelling

/-- The numbering may start at any vertex. -/
theorem shift (h : IsSymmetricLabelling P c p x) (hp : p ≠ 0) (k : ℕ) :
    IsSymmetricLabelling P c p fun i => x (k + i) where
  range_eq := by
    rw [← h.range_eq]
    refine Subset.antisymm (range_subset_iff.2 fun i => ⟨_, rfl⟩) ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨i + (2 * p - 1) * k, (h.eq_iff _ _).2 ?_⟩
    have h1 : k + (i + (2 * p - 1) * k) = i + 2 * p * k := by
      obtain ⟨q, hq⟩ : ∃ q, 2 * p = q + 1 := ⟨2 * p - 1, by omega⟩
      rw [hq, Nat.add_sub_cancel]
      ring
    rw [h1]
    exact Nat.modEq_iff_dvd.2 ⟨-k, by push_cast; ring⟩
  eq_iff i j := (h.eq_iff _ _).trans ⟨Nat.ModEq.add_left_cancel' k, Nat.ModEq.add_left k⟩
  isFace i := h.isFace (k + i)
  add_half i := by rw [← add_assoc, h.add_half]

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem mem_extremePoints (h : IsSymmetricLabelling P c p x) (i : ℕ) :
    x i ∈ P.extremePoints ℝ := h.range_eq ▸ mem_range_self i

theorem two_le (h : IsSymmetricLabelling P c p x) (hP : IsPolytope P) (hd : affineDim P = 2) :
    2 ≤ p := by
  have hne : P.Nonempty := nonempty_of_affineDim_eq_two hd
  have h1 := affineDim_lt_ncard_extremePoints hP hne
  by_contra! hp
  have hp0 : p ≠ 0 := by
    rintro rfl
    have h2 : (P.extremePoints ℝ) ⊆ {x 0} := by
      rw [← h.range_eq]
      rintro _ ⟨i, rfl⟩
      have h3 := h.add_half i
      have h4 := h.add_half 0
      rw [add_zero, eq_sub_iff_add_eq, ← two_smul ℝ] at h3 h4
      exact smul_right_injective E (two_ne_zero (α := ℝ)) (h3.trans h4.symm)
    have h3 := ncard_le_ncard h2
    rw [ncard_singleton] at h3
    omega
  obtain rfl : p = 1 := by omega
  have h2 : (P.extremePoints ℝ) ⊆ {x 0, x 1} := by
    rw [← h.range_eq]
    rintro _ ⟨i, rfl⟩
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · exact Or.inl ((h.eq_iff _ _).2 hi)
    · exact Or.inr ((h.eq_iff _ _).2 hi)
  have h3 := (ncard_le_ncard h2).trans (ncard_insert_le _ _)
  rw [ncard_singleton] at h3
  omega

/-- The neighbors of a vertex are the vertices before and after it. -/
theorem neighbors_eq (h : IsSymmetricLabelling P c p x) (hP : IsPolytope P) (hd : affineDim P = 2)
    (i : ℕ) : neighbors P (x (i + 1)) = {x i, x (i + 2)} := by
  have hp := h.two_le hP hd
  have h1 : ∀ j k, j < 2 * p → k < 2 * p → j ≠ k → ¬(i + j ≡ i + k [MOD 2 * p]) :=
    fun j k hj hk hjk hh => hjk ((Nat.ModEq.add_left_cancel' i hh).eq_of_lt_of_lt hj hk)
  have h01 : x i ≠ x (i + 1) := fun hh => h1 0 1 (by omega) (by omega) (by omega)
    ((h.eq_iff _ _).1 hh)
  have h12 : x (i + 1) ≠ x (i + 2) := fun hh => h1 1 2 (by omega) (by omega) (by omega)
    ((h.eq_iff _ _).1 hh)
  have h02 : x i ≠ x (i + 2) := fun hh => h1 0 2 (by omega) (by omega) (by omega)
    ((h.eq_iff _ _).1 hh)
  have hsub : {x i, x (i + 2)} ⊆ neighbors P (x (i + 1)) := by
    rintro _ (rfl | rfl)
    · exact ⟨h.mem_extremePoints _, h01, segment_symm ℝ (x i) _ ▸ h.isFace i⟩
    · exact ⟨h.mem_extremePoints _, h12.symm, h.isFace (i + 1)⟩
  refine (eq_of_subset_of_ncard_le hsub ?_ (finite_neighbors hP _)).symm
  rw [ncard_pair h02, isSimple_of_affineDim_le_two hP hd.le _ (h.mem_extremePoints _), hd]

end IsSymmetricLabelling

variable [FiniteDimensional ℝ E]

/-- Two vertices of a polygon at which a linear form takes its largest value are joined by an edge,
if the form is not constant on the polygon. -/
theorem mem_neighbors_of_forall_le (hP : IsPolytope P) (hd : affineDim P = 2) {φ : E →ₗ[ℝ] ℝ}
    {v w y : E} (hv : v ∈ P.extremePoints ℝ) (hw : w ∈ P.extremePoints ℝ) (hne : w ≠ v)
    (hmax : ∀ z ∈ P, φ z ≤ φ v) (hvw : φ w = φ v) (hy : y ∈ P) (hlt : φ y < φ v) :
    w ∈ neighbors P v := by
  set F : Set E := {z ∈ P | ∀ y ∈ P, φ y ≤ φ z} with hF
  have hFP : IsFace P F := fun _ => ⟨LinearMap.toContinuousLinearMap φ, rfl⟩
  have hvF : v ∈ F := ⟨hv.1, hmax⟩
  have hwF : w ∈ F := ⟨hw.1, fun z hz => hvw ▸ hmax z hz⟩
  have hFne : F ≠ P := fun h => by
    have h1 : y ∈ F := h ▸ hy
    exact hlt.not_ge (h1.2 v hv.1)
  have h1 := affineDim_lt_of_isFace_ne hP.convex hFP ⟨v, hvF⟩ hFne
  have h2 : 0 < affineDim F := by
    rw [affineDim]
    have h3 := vsub_mem_vectorSpan ℝ hwF hvF
    refine finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, h3⟩, fun h => hne ?_⟩
    exact sub_eq_zero.1 (congrArg Subtype.val h)
  have hE : IsEdge P F := isEdge_iff.2 ⟨hFP, ⟨v, hvF⟩, by omega⟩
  obtain ⟨u, hu, hFu⟩ := exists_eq_segment hP hv hE hvF
  have h3 : w ∈ F.extremePoints ℝ := (mem_extremePoints_face hFP).2 ⟨hw, hwF⟩
  rw [hFu, ← convexHull_pair] at h3
  rcases extremePoints_convexHull_subset h3 with h4 | h4
  · exact absurd h4 hne
  · rw [mem_singleton_iff] at h4
    exact h4 ▸ hu

/-- A linear form that is largest at the vertex `x 0` decreases along the vertices up to the
opposite vertex. -/
theorem IsSymmetricLabelling.antitone (h : IsSymmetricLabelling P c p x) (hP : IsPolytope P)
    (hd : affineDim P = 2) {φ : E →ₗ[ℝ] ℝ} (hmax : ∀ z ∈ P, φ z ≤ φ (x 0)) {i : ℕ} (hi : i < p) :
    φ (x (i + 1)) ≤ φ (x i) := by
  have hp := h.two_le hP hd
  have hmem : ∀ i, x i ∈ P := fun i => (h.mem_extremePoints i).1
  by_contra! hlt
  have key : ∀ k, i + k + 1 ≤ p → φ (x (i + k)) < φ (x (i + k + 1)) := by
    intro k
    induction k with
    | zero => exact fun _ => hlt
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      rcases (hmax _ (hmem (i + k + 1))).lt_or_eq with h2 | h2
      · obtain ⟨w, hw, h3⟩ := exists_adj_lt hP (h.mem_extremePoints _) φ (hmem 0) h2
        rw [h.neighbors_eq hP hd] at hw
        rcases hw with rfl | rfl
        · exact absurd h1 h3.not_gt
        · exact h3
      · exfalso
        have h0 : i + k ≠ 0 := fun h0 => by
          rw [h0] at h1
          exact h1.not_ge (hmax _ (hmem _))
        have h5 : ∀ j, j ≡ 0 [MOD 2 * p] → x j = x 0 := fun j hj => (h.eq_iff _ _).2 hj
        have h6 : x (2 * p - 1 + 1) = x 0 := h5 _ (by
          rw [Nat.sub_add_cancel (by omega)]
          exact Nat.modEq_zero_iff_dvd.2 dvd_rfl)
        have h7 : x (2 * p - 1 + 2) = x 1 := (h.eq_iff _ _).2 (by
          have : 2 * p - 1 + 2 = 2 * p + 1 := by omega
          rw [this]
          exact Nat.modEq_iff_dvd.2 ⟨-1, by push_cast; ring⟩)
        have h8 := mem_neighbors_of_forall_le hP hd (h.mem_extremePoints 0)
          (h.mem_extremePoints (i + k + 1)) (fun hh => by
            have := ((h.eq_iff _ _).1 hh).eq_of_lt_of_lt (by omega) (by omega)
            omega) hmax h2 (hmem (i + k)) (h2 ▸ h1)
        rw [← h6, h.neighbors_eq hP hd, h7] at h8
        rcases h8 with h8 | h8
        · have := ((h.eq_iff _ _).1 h8).eq_of_lt_of_lt (by omega) (by omega)
          omega
        · have := ((h.eq_iff _ _).1 h8).eq_of_lt_of_lt (by omega) (by omega)
          omega
  have h1 := key (p - 1 - i) (by omega)
  have h2 : i + (p - 1 - i) + 1 = 0 + p := by omega
  have h3 : φ (x (i + (p - 1 - i) + p)) ≤ φ (x 0) := hmax _ (hmem _)
  rw [h2, h.add_half, map_sub] at h1
  rw [h.add_half, map_sub] at h3
  linarith

/-- The half-sum of the lengths of the steps of a linear form along half of the vertices. -/
theorem IsSymmetricLabelling.sum_abs (h : IsSymmetricLabelling P c p x) (hP : IsPolytope P)
    (hd : affineDim P = 2) (φ : E →ₗ[ℝ] ℝ) :
    ∃ y ∈ P, φ c + ∑ i ∈ Finset.range p, |φ ((2⁻¹ : ℝ) • (x (i + 1) - x i))| = φ y := by
  have hp := h.two_le hP hd
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ : ∃ y ∈ range x, ∀ z ∈ P, φ z ≤ φ y := by
    have hne : P.Nonempty := nonempty_of_affineDim_eq_two hd
    obtain ⟨y, hy, hmax⟩ := exists_vertex_max hP hne (LinearMap.toContinuousLinearMap φ)
    exact ⟨y, h.range_eq ▸ hy, hmax⟩
  have hs := h.shift (by omega) k
  have hshift : ∀ k, ∑ i ∈ Finset.range p, |φ (x (k + i + 1)) - φ (x (k + i))| =
      ∑ i ∈ Finset.range p, |φ (x (i + 1)) - φ (x i)| := by
    intro k
    induction k with
    | zero => simp only [zero_add]
    | succ k ih =>
      rw [← ih]
      have h1 := Finset.sum_range_succ (fun i => |φ (x (k + i + 1)) - φ (x (k + i))|) p
      have h2 := Finset.sum_range_succ' (fun i => |φ (x (k + i + 1)) - φ (x (k + i))|) p
      have h3 : |φ (x (k + p + 1)) - φ (x (k + p))| = |φ (x (k + 0 + 1)) - φ (x (k + 0))| := by
        rw [add_right_comm k p 1, h.add_half, h.add_half, add_zero, map_sub, map_sub,
          sub_sub_sub_cancel_left, abs_sub_comm]
      have h4 : ∀ i, k + 1 + i = k + (i + 1) := fun i => by ring
      simp only [h4]
      linarith
  have h1 : ∀ n ≤ p, ∑ i ∈ Finset.range n, |φ (x (k + i + 1)) - φ (x (k + i))| =
      φ (x k) - φ (x (k + n)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have h2 : φ (x (k + n + 1)) ≤ φ (x (k + n)) := hs.antitone hP hd hk (i := n) (by omega)
      rw [Finset.sum_range_succ, ih (by omega), abs_of_nonpos (by linarith), ← add_assoc]
      ring
  refine ⟨x k, (h.mem_extremePoints k).1, ?_⟩
  have h2 : ∀ i, |φ ((2⁻¹ : ℝ) • (x (i + 1) - x i))| = 2⁻¹ * |φ (x (i + 1)) - φ (x i)| :=
    fun i => by
      rw [map_smul, smul_eq_mul, map_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  simp only [h2]
  rw [← Finset.mul_sum, ← hshift k, h1 p le_rfl, h.add_half, map_sub, map_add]
  ring

/-- **Centrally symmetric polygons are zonotopes.** If `x` runs cyclically through the vertices of a
polygon with the center `c` and `x (i + p)` is opposite to `x i`, then the polygon is the sum of `c`
and the segments with the end points `± (x (i + 1) - x i) / 2`, `i < p` (G. M. Ziegler, *Lectures on
Polytopes*, Example 7.14). -/
theorem symmetric_polygon_eq_zonotope (h : IsSymmetricLabelling P c p x) (hP : IsPolytope P)
    (hd : affineDim P = 2) :
    P = zonotopeCell (fun i : Fin p => (2⁻¹ : ℝ) • (x (i + 1) - x i)) c 0 := by
  have hp := h.two_le hP hd
  have hZ := isPolytope_zonotopeCell (fun i : Fin p => (2⁻¹ : ℝ) • (x (i + 1) - x i)) c 0
  refine Subset.antisymm ?_ fun y hy => ?_
  · rw [hP.convexHull_extremePoints, ← h.range_eq]
    refine convexHull_min ?_ hZ.convex
    have htel : ∀ (f : ℕ → E) (a b : ℕ), a ≤ b →
        ∑ i ∈ Finset.Ico a b, (f (i + 1) - f i) = f b - f a := fun f a b hab =>
      Finset.sum_Ico_sub f hab
    have h1 : ∀ k ≤ p, x k ∈ zonotopeCell (fun i : Fin p => (2⁻¹ : ℝ) • (x (i + 1) - x i)) c 0 := by
      intro k hk
      refine ⟨fun i => if (i : ℕ) < k then 1 else -1, fun i => ?_, fun i hi => absurd rfl hi, ?_⟩
      · dsimp only
        split_ifs <;> norm_num
      · rw [Fin.sum_univ_eq_sum_range (fun i => (if i < k then (1 : ℝ) else -1) •
          (2⁻¹ : ℝ) • (x (i + 1) - x i)) p, Finset.range_eq_Ico,
          ← Finset.sum_Ico_consecutive _ (Nat.zero_le k) hk,
          Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_Ico.1 hi).2, one_smul],
          Finset.sum_congr (s₁ := Finset.Ico k p) rfl fun i hi => by
            rw [ite_eq_right (Finset.mem_Ico.1 hi).1.not_gt, neg_one_smul],
          Finset.sum_neg_distrib, ← Finset.smul_sum, ← Finset.smul_sum, htel x _ _ (Nat.zero_le k),
          htel x _ _ hk]
        have h2 : x p = c + c - x 0 := by
          have := h.add_half 0
          rwa [zero_add] at this
        rw [h2]
        module
    have h2 : ∀ k, x (k % (2 * p)) = x k := fun k => (h.eq_iff _ _).2 (Nat.mod_modEq k _)
    rintro _ ⟨k, rfl⟩
    rw [← h2]
    have h3 := Nat.mod_lt k (by omega : 0 < 2 * p)
    rcases le_total (k % (2 * p)) p with h4 | h4
    · exact h1 _ h4
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' h4
      rw [hj, h.add_half]
      have h5 := sub_mem_zonotopeCell (h1 j (by omega))
      simpa [two_smul] using h5
  · by_contra hyP
    obtain ⟨φ, u, h1, h2⟩ := geometric_hahn_banach_closed_point hP.convex hP.isCompact.isClosed hyP
    obtain ⟨w, hw, h3⟩ := h.sum_abs hP hd φ.toLinearMap
    have h4 := apply_le_of_mem_zonotope (φ := φ.toLinearMap) hy
    rw [Fin.sum_univ_eq_sum_range (fun i => |φ.toLinearMap ((2⁻¹ : ℝ) • (x (i + 1) - x i))|) p,
      h3] at h4
    exact (h2.trans_le h4).not_gt (h1 w hw)

/-! ### Labellings of centrally symmetric polygons -/

omit [FiniteDimensional ℝ E] in
/-- The center of a polygon does not lie on a proper face. -/
private theorem notMem_of_isCenter (hc : IsCenter P c) {F : Set E} (hF : IsFace P F)
    (hFP : F ≠ P) : c ∉ F := by
  intro hcF
  refine hFP (hF.subset.antisymm fun y hy => ?_)
  obtain ⟨φ, rfl⟩ := hF ⟨c, hcF⟩
  have h1 := hcF.2 _ (isCenter_iff.1 hc y hy)
  rw [map_sub, map_add] at h1
  exact ⟨hy, fun z hz => (hcF.2 z hz).trans (by linarith)⟩

/-- **The vertices of a centrally symmetric polygon** can be numbered cyclically in such a way that
opposite vertices have the distance `p`; in particular their number `2 * p` is even. -/
theorem exists_symmetric_labelling (hP : IsPolytope P) (hd : affineDim P = 2) (hc : IsCenter P c) :
    ∃ p x, IsSymmetricLabelling P c p x := by
  obtain ⟨m, w, hinj, hrange, hadj⟩ := exists_cyclic_labelling hP hd
  let n := m + 3
  let v : ZMod n → E := w
  have hv : Function.Injective v := hinj
  have hrange' : range v = P.extremePoints ℝ := hrange
  have hadj' : ∀ i j : ZMod n, i ≠ j → (IsFace P (segment ℝ (v i) (v j)) ↔ j = i + 1 ∨ i = j + 1) :=
    hadj
  have h3 : ∀ k : ℕ, 0 < k → k < n → ((k : ℕ) : ZMod n) ≠ 0 := fun k h0 hk h => by
    have := Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff k n).1 h)
    omega
  have h1' : (1 : ZMod n) ≠ 0 := by simpa using h3 1 (by omega) (by omega)
  have h2' : (2 : ZMod n) ≠ 0 := by simpa using h3 2 (by omega) (by omega)
  -- the reflection at the center
  let R : E ≃ᵃ[ℝ] E := AffineEquiv.pointReflection ℝ c
  have hR : ∀ y, R y = c + c - y := fun y => by
    change c - y + c = _
    abel
  have hRP : R '' P = P := by
    refine Subset.antisymm ?_ fun y hy => ⟨c + c - y, isCenter_iff.1 hc y hy, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      rw [hR]
      exact isCenter_iff.1 hc y hy
    · rw [hR, sub_sub_cancel]
  have hRface : ∀ F, IsFace P F → IsFace P (R '' F) := fun F hF => by
    have := TopComb.Polytope.isFace_image_of_injective hP hF R.toAffineMap R.injective
    rwa [show R.toAffineMap '' P = P from hRP] at this
  have hRext : ∀ i, ∃ j, v j = c + c - v i := fun i => by
    have h1 : IsFace P (R '' {v i}) := hRface _
      ((isFace_singleton_iff hP).2 (hrange' ▸ mem_range_self i))
    rw [image_singleton, isFace_singleton_iff hP, ← hrange', hR] at h1
    exact h1
  choose τ hτ using hRext
  have hττ : ∀ i, τ (τ i) = i := fun i => hv (by rw [hτ, hτ, sub_sub_cancel])
  have hne : ∀ i, τ i ≠ i := by
    intro i hi
    have h1 := hτ i
    rw [hi, eq_sub_iff_add_eq, ← two_smul ℝ, ← two_smul ℝ] at h1
    have h2 : v i = c := smul_right_injective E (two_ne_zero (α := ℝ)) h1
    refine notMem_of_isCenter hc ((isFace_singleton_iff hP).2 (hrange' ▸ mem_range_self i))
      (fun h => ?_) (h2 ▸ rfl : c ∈ ({v i} : Set E))
    rw [← h, affineDim, vectorSpan_singleton, finrank_bot] at hd
    omega
  have hstep : ∀ i, τ (i + 1) = τ i + 1 ∨ τ i = τ (i + 1) + 1 := by
    intro i
    have h1 : i ≠ i + 1 := fun h => h1' (by simpa using h)
    have h2 := hRface _ ((hadj' i (i + 1) h1).2 (Or.inl rfl))
    have h4 : R '' segment ℝ (v i) (v (i + 1)) = segment ℝ (v (τ i)) (v (τ (i + 1))) := by
      rw [show (R '' segment ℝ (v i) (v (i + 1))) =
        R.toAffineMap '' segment ℝ (v i) (v (i + 1)) from rfl, image_segment, hτ, hτ, ← hR, ← hR]
      rfl
    rw [h4] at h2
    exact (hadj' _ _ fun h => h1 ((hττ i).symm.trans ((congrArg τ h).trans (hττ _)))).1 h2
  have hback : ∀ i, τ (i + 1 + 1) ≠ τ i := fun i h => h2' (by
    have h1 : i + 1 + 1 = i := by rw [← hττ (i + 1 + 1), h, hττ]
    linear_combination h1)
  -- the reflection preserves the orientation, since no vertex and no edge is mapped to itself
  have hrot : τ 1 = τ 0 + 1 := by
    have h01 := hstep 0
    rw [zero_add] at h01
    refine h01.resolve_right fun h0 => ?_
    have hrev : ∀ k : ℕ, τ k = τ 0 - k ∧ τ ((k : ZMod n) + 1) = τ 0 - k - 1 := by
      intro k
      induction k with
      | zero => simpa using eq_sub_of_add_eq h0.symm
      | succ k ih =>
        push_cast
        refine ⟨by rw [ih.2]; ring, ?_⟩
        rcases hstep (k + 1) with h | h
        · refine absurd ?_ (hback k)
          rw [h, ih.2, ih.1]
          ring
        · rw [ih.2] at h
          linear_combination -h
    have hrev' : ∀ i : ZMod n, τ i = τ 0 - i := fun i => by
      have := (hrev i.val).1
      rwa [ZMod.natCast_zmod_val] at this
    obtain ⟨a, ha⟩ : ∃ a : ℕ, ((a : ℕ) : ZMod n) = τ 0 := ⟨(τ 0).val, ZMod.natCast_zmod_val _⟩
    rcases Nat.even_or_odd' a with ⟨b, hb | hb⟩
    · refine hne b ?_
      rw [hrev', ← ha, hb]
      push_cast
      ring
    · have h1 : τ (b : ZMod n) = b + 1 := by
        rw [hrev', ← ha, hb]
        push_cast
        ring
      have h4 : (b : ZMod n) ≠ b + 1 := fun h => h1' (by simpa using h)
      refine notMem_of_isCenter hc ((hadj' _ _ h4).2 (Or.inl rfl)) (fun h => ?_) (?_ : c ∈ _)
      · have h5 : affineDim P ≤ 1 := by
          rw [← h, ← convexHull_pair, TopComb.Polytope.affineDim_convexHull]
          exact collinear_iff_finrank_le_one.1 (collinear_pair ℝ _ _)
        omega
      · rw [← h1, hτ, segment_eq_image']
        refine ⟨2⁻¹, ⟨by norm_num, by norm_num⟩, ?_⟩
        dsimp only
        module
  have hτ' : ∀ k : ℕ, τ k = τ 0 + k ∧ τ ((k : ZMod n) + 1) = τ 0 + k + 1 := by
    intro k
    induction k with
    | zero => simpa using hrot
    | succ k ih =>
      push_cast
      refine ⟨by rw [ih.2]; ring, ?_⟩
      rcases hstep (k + 1) with h | h
      · rw [h, ih.2]
        ring
      · refine absurd ?_ (hback k)
        rw [ih.2] at h
        rw [ih.1]
        linear_combination -h
  -- the rotation number
  set a := (τ 0).val with ha
  have ha' : ((a : ℕ) : ZMod n) = τ 0 := ZMod.natCast_zmod_val _
  have han : a < n := ZMod.val_lt _
  have ha0 : a ≠ 0 := fun h => hne 0 (by rw [← ha', h, Nat.cast_zero])
  have h2a : n = 2 * a := by
    have h4 := (hτ' a).1
    rw [ha', hττ, ← ha', eq_comm, ← Nat.cast_add, ZMod.natCast_eq_zero_iff] at h4
    obtain ⟨q, hq⟩ := h4
    have h5 : q < 2 := by
      by_contra! h6
      have := Nat.mul_le_mul_left n h6
      omega
    have h6 : q ≠ 0 := by
      rintro rfl
      omega
    obtain rfl : q = 1 := by omega
    omega
  refine ⟨a, fun i => v (i : ZMod n), ?_, fun i j => ?_, fun i => ?_, fun i => ?_⟩
  · rw [← hrange']
    exact Subset.antisymm (range_subset_iff.2 fun i => ⟨_, rfl⟩)
      (range_subset_iff.2 fun i => ⟨i.val, congrArg v (ZMod.natCast_zmod_val i)⟩)
  · rw [hv.eq_iff, ZMod.natCast_eq_natCast_iff, h2a]
  · rw [Nat.cast_succ]
    exact (hadj' _ _ fun h => h1' (by simpa using h)).2 (Or.inl rfl)
  · rw [← hτ, (hτ' i).1, Nat.cast_add, ha', add_comm]

/-- **Every centrally symmetric polygon is a zonotope** (G. M. Ziegler, *Lectures on Polytopes*,
Example 7.14). -/
theorem exists_zonotope_eq_of_isCenter (hP : IsPolytope P) (hd : affineDim P = 2)
    (hc : IsCenter P c) : ∃ (p : ℕ) (v : Fin p → E), P = zonotopeCell v c 0 := by
  obtain ⟨p, x, h⟩ := exists_symmetric_labelling hP hd hc
  exact ⟨p, _, symmetric_polygon_eq_zonotope h hP hd⟩

end TopComb.Polytopes
