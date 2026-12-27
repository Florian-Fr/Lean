module

public import TopComb.Subdivisions.Lawson
public import TopComb.VoronoiDiagrams.QuadrilateralAngles

/-!
# The angles and the circumradii of the Delaunay triangulation

Let `a` be a finite family of different points that span the plane, such that the Delaunay
subdivision is a triangulation. Among all triangulations that use all points, the Delaunay
triangulation has the greatest smallest angle and the smallest greatest circumradius.

A flip is improving if it lowers the function that interpolates the heights `‖a i‖ ^ 2`. Improving
flips lead from every triangulation that uses all points to the Delaunay triangulation, and an
improving flip replaces the triangles `PQR`, `PQS` by `RSP`, `RSQ`, where `S` lies outside of the
circle through `P, Q, R`. So the statements are reduced to a quadrilateral.

## Main definitions

* `triangleAngles T`: the angles of the triangles of `T`.
* `circumradii T`: the circumradii of the triangles of `T`.

## Main results

* `exists_quadrilateral_of_isFlip`: the triangles of an improving flip.
* `delaunay_induction`: induction along improving flips.
* `exists_angle_le_of_mem_delaunay`: every angle of the Delaunay triangulation is at least as large
  as some angle of `T`.
* `exists_circumradius_ge_of_mem_delaunay`: every circumradius of the Delaunay triangulation is at
  most as large as some circumradius of `T`.
* `exists_isLeast_triangleAngles_le`: **the Delaunay triangulation maximizes the smallest angle**.
* `exists_isGreatest_circumradii_le`: **the Delaunay triangulation minimizes the greatest
  circumradius**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 5.7, Bibliography and remarks.
* C. Lawson, *Transforming triangulations* (1972).
-/

@[expose] public section

open Finset Module EuclideanGeometry TopComb.Subdivisions TopComb.Subdivisions.Subdivision
open Set (range)
open scoped RealInnerProductSpace

namespace TopComb.VoronoiDiagrams

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a : ι → E} {C : Finset ι} {T T' : Subdivision a} {ρ θ : ℝ}

/-- The angles of the triangles of a triangulation. -/
def triangleAngles (T : Subdivision a) : Set ℝ :=
  {θ | ∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ (∃ C ∈ T.cells, ∀ l, l ∈ C ↔ l = i ∨ l = j ∨ l = k) ∧
    ∠ (a i) (a j) (a k) = θ}

/-- The circumradii of the triangles of a triangulation: the radii of the circles through the three
vertices. -/
def circumradii (T : Subdivision a) : Set ℝ :=
  {ρ | ∃ C ∈ T.cells, C.card = 3 ∧ ∃ c, ∀ i ∈ C, dist (a i) c = ρ}

/-- For affinely independent points the Gram determinant of the sides is positive. -/
private theorem gram_pos {P R S : ι} (hC : AffineIndependent ℝ fun i : C => a i) (hP : P ∈ C)
    (hR : R ∈ C) (hS : S ∈ C) (hPR : P ≠ R) (hPS : P ≠ S) (hRS : R ≠ S) :
    0 < ‖a R - a P‖ ^ 2 * ‖a S - a P‖ ^ 2 - ⟪a R - a P, a S - a P⟫ ^ 2 := by
  classical
  obtain ⟨u, hu⟩ : ∃ u, a R - a P = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, a S - a P = v := ⟨_, rfl⟩
  rw [hu, hv]
  have h0 : ⟪u, v⟫ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    have := abs_real_inner_le_norm u v
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  refine sub_pos.2 (h0.lt_of_ne fun h => ?_)
  -- in the case of equality there is a dependence of the points
  have h1 : ‖u‖ ^ 2 • v - ⟪u, v⟫ • u = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, norm_smul, norm_smul,
      inner_smul_left, inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, real_inner_comm u v]
    simp only [conj_trivial]
    linear_combination (-‖u‖ ^ 2) * h
  let y : ι → ℝ := Pi.single S (‖u‖ ^ 2) - Pi.single R ⟪u, v⟫ + Pi.single P (⟪u, v⟫ - ‖u‖ ^ 2)
  have hy : IsDependence a C y := by
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · simp [y, sum_add_distrib]
    · have h2 : ∑ i, y i • a i = ‖u‖ ^ 2 • a S - ⟪u, v⟫ • a R + (⟪u, v⟫ - ‖u‖ ^ 2) • a P := by
        simp [y, add_smul, sub_smul, sum_add_distrib, Pi.single_apply, ite_smul]
      rw [h2, ← h1, ← hu, ← hv]
      module
    · by_contra hiC
      have h2 : i ≠ S := fun h => hiC (h ▸ hS)
      have h3 : i ≠ R := fun h => hiC (h ▸ hR)
      have h4 : i ≠ P := fun h => hiC (h ▸ hP)
      exact hi (by simp [y, h2, h3, h4])
  have h2 := congrFun (affineIndependent_cell_iff.1 hC y hy) S
  have h3 : ‖u‖ ^ 2 = 0 := by simpa [y, hRS.symm, hPS.symm] using h2
  have h4 : a R = a P := by
    rwa [sq_eq_zero_iff, norm_eq_zero, ← hu, sub_eq_zero] at h3
  have h5 := hC.injective (a₁ := ⟨R, hR⟩) (a₂ := ⟨P, hP⟩) h4
  exact hPR (congrArg Subtype.val h5).symm

variable [FiniteDimensional ℝ E]

/-- **The triangles of an improving flip.** Let `T'` be obtained from `T` by a flip, let both use
all points, and let the interpolation of the squares of the norms decrease at some point. A triangle
of `T'` that is not a triangle of `T` has vertices `P, R, S` such that `PQR` and `PQS` are triangles
of `T` for some `Q`; the points are the vertices of a convex quadrilateral with the diagonals `PQ`
and `RS`, and `Q` lies outside of the circle through `P, R, S`. -/
theorem exists_quadrilateral_of_isFlip [DecidableEq ι] (hd : finrank ℝ E = 2) (h : IsFlip T T')
    (hfull : ∀ i, {i} ∈ T.cells) (hfull' : ∀ i, {i} ∈ T'.cells)
    (hlow : ∃ x ∈ convexHull ℝ (range a),
      T'.interpolation (fun i => ‖a i‖ ^ 2) x < T.interpolation (fun i => ‖a i‖ ^ 2) x)
    (hC : C ∈ T'.cells) (hC3 : #C = 3) (hCT : C ∉ T.cells) :
    ∃ P Q R S : ι, P ≠ Q ∧ P ≠ R ∧ P ≠ S ∧ Q ≠ R ∧ Q ≠ S ∧ R ≠ S ∧ C = {P, R, S} ∧
      {P, Q, R} ∈ T.cells ∧ {P, Q, S} ∈ T.cells ∧ ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
        a Q - a P = α • (a R - a P) + β • (a S - a P) ∧
        α * ‖a R - a P‖ ^ 2 + β * ‖a S - a P‖ ^ 2 < ‖a Q - a P‖ ^ 2 := by
  obtain ⟨X, z, hX, rfl, rfl⟩ := h
  have hzsum := hX.mem_dependences.1
  have hzsmul := hX.mem_dependences.2
  -- the heights are negative on the circuit
  have hneg : ∑ i, z i * ‖a i‖ ^ 2 < 0 := by
    obtain ⟨x, hx, hlt⟩ := hlow
    obtain ⟨c, hc0, hc⟩ := hX.exists_coords_sub hx
    have h1 : (X.refineBy (-z)).interpolation (fun i => ‖a i‖ ^ 2) x -
        (X.refineBy z).interpolation (fun i => ‖a i‖ ^ 2) x = c * ∑ i, z i * ‖a i‖ ^ 2 := by
      rw [interpolation, interpolation, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have h2 := congrFun hc i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2
      rw [← sub_mul, h2, mul_assoc]
    by_contra h2
    have := mul_nonneg hc0 (not_lt.1 h2)
    linarith
  -- the signs of the circuit
  obtain ⟨-, ⟨D, hD, hCD⟩, Q, hQ, hQC⟩ := hX.mem_refineBy_neg_iff.1 hC
  have hpos : ∀ i, 0 < z i → i ∈ C := fun i hi => by
    by_contra hiC
    exact hCT (hX.mem_refineBy_self_iff.2 ⟨card_pos.1 (by omega), ⟨D, hD, hCD⟩, i, hi, hiC⟩)
  have hzD := hX.subset_of_pos_subset hD fun i hi => hCD (hpos i hi)
  have hQCD : insert Q C ⊆ D := insert_subset (hzD Q hQ.ne) hCD
  have hsupp : ∀ i, z i ≠ 0 → i ∈ insert Q C := by
    have h1 : ¬ AffineIndependent ℝ fun i : (insert Q C : Finset ι) => a i := fun h1 => by
      have h2 := h1.card_le_finrank_succ
      have h3 := (vectorSpan ℝ (range fun i : (insert Q C : Finset ι) => a i)).finrank_le
      rw [Fintype.card_coe, card_insert_of_notMem hQC] at h2
      omega
    rw [affineIndependent_cell_iff] at h1
    push Not at h1
    obtain ⟨y, hy, hy0⟩ := h1
    obtain ⟨c, rfl⟩ := hX.eq_smul hD ⟨hy.1, hy.2.1, fun i hi => hQCD (hy.2.2 i hi)⟩
    have hc : c ≠ 0 := fun h => hy0 (by rw [h, zero_smul])
    exact fun i hi => hy.2.2 i (mul_ne_zero hc hi)
  obtain ⟨-, -, P, hP, hPQ⟩ := hX.mem_refineBy_neg_iff.1 (hfull' Q)
  obtain ⟨R, hR⟩ := exists_pos_of_mem_dependences hX.mem_dependences hX.ne_zero
  obtain ⟨-, -, S, hS, hSR⟩ := hX.mem_refineBy_self_iff.1 (hfull R)
  rw [mem_singleton] at hPQ hSR
  replace hPQ : P ≠ Q := hPQ
  replace hSR : S ≠ R := hSR
  have hPC : P ∈ C := (mem_insert.1 (hsupp P hP.ne)).resolve_left hPQ
  have hPR : P ≠ R := fun h => by rw [h] at hP; linarith
  have hPS : P ≠ S := fun h => by rw [h] at hP; linarith
  have hQR : Q ≠ R := fun h => by rw [h] at hQ; linarith
  have hQS : Q ≠ S := fun h => by rw [h] at hQ; linarith
  have hCeq : C = {P, R, S} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨hPC, hpos R hR, hpos S hS⟩
    · rw [hC3, card_eq_three.2 ⟨P, R, S, hPR, hPS, hSR.symm, rfl⟩]
  have hRD := hCD (hpos R hR)
  have hSD := hCD (hpos S hS)
  have hPD := hCD hPC
  have hQD := hzD Q hQ.ne
  refine ⟨P, Q, R, S, hPQ, hPR, hPS, hQR, hQS, hSR.symm, hCeq, ?_, ?_, z R / -z Q, z S / -z Q,
    div_pos hR (by linarith), div_pos hS (by linarith), ?_, ?_⟩
  · refine hX.mem_refineBy_self_iff.2 ⟨insert_nonempty _ _, ⟨D, hD, ?_⟩, S, hS, ?_⟩
    · simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨hPD, hQD, hRD⟩
    · simp [hPS.symm, hQS.symm, hSR]
  · refine hX.mem_refineBy_self_iff.2 ⟨insert_nonempty _ _, ⟨D, hD, ?_⟩, R, hR, ?_⟩
    · simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨hPD, hQD, hSD⟩
    · simp [hPR.symm, hQR.symm, hSR.symm]
  · have h1 : ∑ i, z i • (a i - a P) = 0 := by
      simp only [smul_sub, sum_sub_distrib, ← sum_smul]
      rw [hzsum, show ∑ i, z i • a i = 0 from hzsmul, zero_smul, sub_zero]
    have h2 : ∑ i, z i • (a i - a P) = ∑ i ∈ {Q, R, S}, z i • (a i - a P) := by
      refine (sum_subset (subset_univ _) fun i _ hi => ?_).symm
      by_cases hiP : i = P
      · rw [hiP, sub_self, smul_zero]
      · have h3 : z i = 0 := not_not.1 fun h => by
          have := hsupp i h
          rw [hCeq] at this
          simp only [mem_insert, mem_singleton] at this hi
          tauto
        rw [h3, zero_smul]
    rw [h2, sum_insert (by simp [hQR, hQS]), sum_insert (by simp [hSR.symm]), sum_singleton] at h1
    have hQ0 : -z Q ≠ 0 := by linarith
    have h3 : -z Q • (a Q - a P) = z R • (a R - a P) + z S • (a S - a P) := by
      rw [neg_smul, neg_eq_iff_add_eq_zero]
      exact h1
    rw [← inv_smul_smul₀ hQ0 (a Q - a P), h3, smul_add, smul_smul, smul_smul, div_eq_inv_mul,
      div_eq_inv_mul]
  · have h1 : ∑ i, z i * ‖a i - a P‖ ^ 2 = ∑ i, z i * ‖a i‖ ^ 2 := by
      have h2 : ∑ i, z i * ⟪a i, a P⟫ = 0 := by
        have : ⟪∑ i, z i • a i, a P⟫ = 0 := by
          rw [show ∑ i, z i • a i = 0 from hzsmul, inner_zero_left]
        rw [sum_inner] at this
        simpa only [inner_smul_left, conj_trivial] using this
      have h3 : ∀ i, z i * ‖a i - a P‖ ^ 2 =
          z i * ‖a i‖ ^ 2 - 2 * (z i * ⟪a i, a P⟫) + z i * ‖a P‖ ^ 2 := fun i => by
        rw [norm_sub_sq_real]
        ring
      simp only [h3, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
      rw [h2, hzsum]
      ring
    have h2 : ∑ i, z i * ‖a i - a P‖ ^ 2 = ∑ i ∈ {Q, R, S}, z i * ‖a i - a P‖ ^ 2 := by
      refine (sum_subset (subset_univ _) fun i _ hi => ?_).symm
      by_cases hiP : i = P
      · simp [hiP]
      · have h3 : z i = 0 := not_not.1 fun h => by
          have := hsupp i h
          rw [hCeq] at this
          simp only [mem_insert, mem_singleton] at this hi
          tauto
        rw [h3, zero_mul]
    rw [h2, sum_insert (by simp [hQR, hQS]), sum_insert (by simp [hSR.symm]), sum_singleton] at h1
    have hQ0 : 0 < -z Q := by linarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_lt_iff₀ hQ0]
    linarith

/-- **Induction along improving flips.** A property that holds for the Delaunay triangulation, and
that holds for `T` if it holds for a triangulation that arises from `T` by an improving flip, holds
for all triangulations that use all points. -/
theorem delaunay_induction (hd : finrank ℝ E = 2) (ha : Function.Injective a)
    (hspan : affineSpan ℝ (range a) = ⊤) (hreg : (delaunaySubdivision a).IsTriangulation)
    {Q : Subdivision a → Prop} (h0 : Q (delaunaySubdivision a))
    (hQ : ∀ T T' : Subdivision a, IsFlip T T' → (∀ i, {i} ∈ T.cells) → (∀ i, {i} ∈ T'.cells) →
      (∃ x ∈ convexHull ℝ (range a),
        T'.interpolation (fun i => ‖a i‖ ^ 2) x < T.interpolation (fun i => ‖a i‖ ^ 2) x) →
      Q T' → Q T)
    (hT : T.IsTriangulation) (hfull : ∀ i, {i} ∈ T.cells) : Q T := by
  classical
  let r : Subdivision a → Subdivision a → Prop := fun T' T =>
    (∀ x ∈ convexHull ℝ (range a),
      T'.interpolation (fun i => ‖a i‖ ^ 2) x ≤ T.interpolation (fun i => ‖a i‖ ^ 2) x) ∧
      ∃ x ∈ convexHull ℝ (range a),
        T'.interpolation (fun i => ‖a i‖ ^ 2) x < T.interpolation (fun i => ‖a i‖ ^ 2) x
  have : IsTrans (Subdivision a) r := ⟨fun T₁ T₂ T₃ h₁ h₂ => ⟨fun x hx => (h₁.1 x hx).trans
      (h₂.1 x hx), by
    obtain ⟨x, hx, h3⟩ := h₁.2
    exact ⟨x, hx, h3.trans_le (h₂.1 x hx)⟩⟩⟩
  have : Std.Irrefl r := ⟨fun T h => by
    obtain ⟨x, -, h3⟩ := h.2
    exact lt_irrefl _ h3⟩
  have hwf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  induction T using hwf.induction with
  | _ T ih =>
    by_cases hl : T.IsLocallyRegular fun i => ‖a i‖ ^ 2
    · rw [hreg.eq_of_le (le_regularSubdivision_of_isLocallyRegular hd hspan hT hfull hl)]
      exact h0
    · obtain ⟨T', hflip, hv, hlow⟩ := exists_isFlip_of_not_isLocallyRegular hd hT
        (singleton_mem_delaunaySubdivision ha) hl
      have hfull' : ∀ i, {i} ∈ T'.cells := fun i => hv i (hfull i)
      exact hQ T T' hflip hfull hfull' hlow.2 (ih T' hlow hflip.symm.isTriangulation hfull')

/-! ### Angles -/

/-- After an improving flip every angle is at least as large as some angle before the flip. -/
theorem exists_angle_le_of_isFlip (hd : finrank ℝ E = 2) (h : IsFlip T T')
    (hfull : ∀ i, {i} ∈ T.cells) (hfull' : ∀ i, {i} ∈ T'.cells)
    (hlow : ∃ x ∈ convexHull ℝ (range a),
      T'.interpolation (fun i => ‖a i‖ ^ 2) x < T.interpolation (fun i => ‖a i‖ ^ 2) x)
    (hθ : θ ∈ triangleAngles T') : ∃ θ' ∈ triangleAngles T, θ' ≤ θ := by
  classical
  obtain ⟨i, j, k, hij, hjk, hik, ⟨C, hC, hCm⟩, rfl⟩ := hθ
  by_cases hCT : C ∈ T.cells
  · exact ⟨_, ⟨i, j, k, hij, hjk, hik, ⟨C, hCT, hCm⟩, rfl⟩, le_rfl⟩
  have hC3 : #C = 3 := card_eq_three.2 ⟨i, j, k, hij, hik, hjk, by ext l; simp [hCm]⟩
  obtain ⟨P, Q, R, S, hPQ, hPR, hPS, hQR, hQS, hRS, hCeq, h1, h2, α, β, hα, hβ, hw, hlt⟩ :=
    exists_quadrilateral_of_isFlip hd h hfull hfull' hlow hC hC3 hCT
  have hP : P ∈ C := by simp [hCeq]
  have hR : R ∈ C := by simp [hCeq]
  have hS : S ∈ C := by simp [hCeq]
  have hg := gram_pos (h.symm.isTriangulation C hC) hP hR hS hPR hPS hRS
  have hg' : 0 < ‖a S - a P‖ ^ 2 * ‖a R - a P‖ ^ 2 - ⟪a S - a P, a R - a P⟫ ^ 2 := by
    rwa [real_inner_comm, mul_comm]
  -- the three angles of the triangle
  have hvP : ∃ θ' ∈ triangleAngles T, θ' ≤ ∠ (a R) (a P) (a S) :=
    ⟨∠ (a R) (a P) (a Q), ⟨R, P, Q, hPR.symm, hPQ, hQR.symm,
      ⟨_, h1, fun l => by simp only [mem_insert, mem_singleton]; tauto⟩, rfl⟩,
      angle_diagonal_le hg hα hβ hw⟩
  have hvS : ∃ θ' ∈ triangleAngles T, θ' ≤ ∠ (a P) (a S) (a R) := by
    refine ⟨∠ (a P) (a Q) (a R), ⟨P, Q, R, hPQ, hQR, hPR,
      ⟨_, h1, fun l => by simp only [mem_insert, mem_singleton]⟩, rfl⟩, ?_⟩
    have := angle_apex_le hg hβ hw hlt
    rwa [neg_sub, neg_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at this
  have hvR : ∃ θ' ∈ triangleAngles T, θ' ≤ ∠ (a P) (a R) (a S) := by
    refine ⟨∠ (a P) (a Q) (a S), ⟨P, Q, S, hPQ, hQS, hPS,
      ⟨_, h2, fun l => by simp only [mem_insert, mem_singleton]⟩, rfl⟩, ?_⟩
    have := angle_apex_le hg' hα (hw.trans (add_comm _ _)) (by linarith)
    rwa [neg_sub, neg_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at this
  have hi := (hCm i).2 (.inl rfl)
  have hj := (hCm j).2 (.inr (.inl rfl))
  have hk := (hCm k).2 (.inr (.inr rfl))
  rw [hCeq] at hi hj hk
  simp only [mem_insert, mem_singleton] at hi hj hk
  rcases hj with rfl | rfl | rfl <;> rcases hi with rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl <;> first
      | exact absurd rfl hij
      | exact absurd rfl hjk
      | exact absurd rfl hik
      | assumption
      | rwa [EuclideanGeometry.angle_comm]

/-- **Every angle of the Delaunay triangulation is at least as large as some angle of `T`**, for
every triangulation `T` that uses all points. -/
theorem exists_angle_le_of_mem_delaunay (hd : finrank ℝ E = 2) (ha : Function.Injective a)
    (hspan : affineSpan ℝ (range a) = ⊤) (hreg : (delaunaySubdivision a).IsTriangulation)
    (hT : T.IsTriangulation) (hfull : ∀ i, {i} ∈ T.cells)
    (hθ : θ ∈ triangleAngles (delaunaySubdivision a)) : ∃ θ' ∈ triangleAngles T, θ' ≤ θ := by
  refine delaunay_induction (Q := fun T => ∃ θ' ∈ triangleAngles T, θ' ≤ θ) hd ha hspan hreg
    ⟨θ, hθ, le_rfl⟩ (fun T T' h h1 h2 h3 ⟨θ', h4, h5⟩ => ?_) hT hfull
  obtain ⟨θ'', h6, h7⟩ := exists_angle_le_of_isFlip hd h h1 h2 h3 h4
  exact ⟨θ'', h6, h7.trans h5⟩

omit [FiniteDimensional ℝ E] in
theorem finite_triangleAngles (T : Subdivision a) : (triangleAngles T).Finite := by
  refine (Set.finite_range fun s : ι × ι × ι => ∠ (a s.1) (a s.2.1) (a s.2.2)).subset ?_
  rintro _ ⟨i, j, k, -, -, -, -, rfl⟩
  exact ⟨(i, j, k), rfl⟩

private theorem exists_triangle (hd : finrank ℝ E = 2) (hspan : affineSpan ℝ (range a) = ⊤)
    (hT : T.IsTriangulation) : ∃ C ∈ T.cells, #C = 3 := by
  have hne : (range a).Nonempty := by
    rw [← affineSpan_nonempty ℝ, hspan]
    exact ⟨0, trivial⟩
  obtain ⟨x, hx⟩ := hne.convexHull (𝕜 := ℝ)
  obtain ⟨C, hC, -⟩ := T.exists_mem hx
  obtain ⟨D, hD, -, hD3⟩ := exists_card_eq_three hd hspan hT hC
  exact ⟨D, hD, hD3⟩

theorem triangleAngles_nonempty (hd : finrank ℝ E = 2) (hspan : affineSpan ℝ (range a) = ⊤)
    (hT : T.IsTriangulation) : (triangleAngles T).Nonempty := by
  classical
  obtain ⟨C, hC, hC3⟩ := exists_triangle hd hspan hT
  obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := card_eq_three.1 hC3
  exact ⟨_, i, j, k, hij, hjk, hik, ⟨_, hC, fun l => by simp⟩, rfl⟩

/-- **The Delaunay triangulation maximizes the smallest angle** (J. Matoušek, *Lectures on Discrete
Geometry*, p. 120) among all triangulations that use all points. -/
theorem exists_isLeast_triangleAngles_le (hd : finrank ℝ E = 2) (ha : Function.Injective a)
    (hspan : affineSpan ℝ (range a) = ⊤) (hreg : (delaunaySubdivision a).IsTriangulation)
    (hT : T.IsTriangulation) (hfull : ∀ i, {i} ∈ T.cells) :
    ∃ θ θ', IsLeast (triangleAngles T) θ ∧ IsLeast (triangleAngles (delaunaySubdivision a)) θ' ∧
      θ ≤ θ' := by
  obtain ⟨θ, hθ, h1⟩ := (finite_triangleAngles T).exists_minimalFor id _
    (triangleAngles_nonempty hd hspan hT)
  obtain ⟨θ', hθ', h2⟩ := (finite_triangleAngles (delaunaySubdivision a)).exists_minimalFor id _
    (triangleAngles_nonempty hd hspan hreg)
  have h1' : IsLeast (triangleAngles T) θ :=
    ⟨hθ, fun x hx => (le_total θ x).elim id fun h => h1 hx h⟩
  refine ⟨θ, θ', h1', ⟨hθ', fun x hx => (le_total θ' x).elim id fun h => h2 hx h⟩, ?_⟩
  obtain ⟨θ'', h3, h4⟩ := exists_angle_le_of_mem_delaunay hd ha hspan hreg hT hfull hθ'
  exact (h1'.2 h3).trans h4

/-! ### Circumradii -/

omit [FiniteDimensional ℝ E] in
/-- Three affinely independent points lie on a circle. -/
private theorem exists_mem_circumradii (hT : T.IsTriangulation) (hC : C ∈ T.cells) (hC3 : #C = 3) :
    ∃ c ρ, ∀ i ∈ C, dist (a i) c = ρ := by
  classical
  obtain ⟨P, R, S, hPR, hPS, hRS, rfl⟩ := card_eq_three.1 hC3
  obtain ⟨c, h1, h2⟩ := exists_circumcenter
    (gram_pos (hT _ hC) (by simp) (by simp) (by simp) hPR hPS hRS)
  refine ⟨a P + c, ‖c‖, fun i hi => ?_⟩
  simp only [mem_insert, mem_singleton] at hi
  rw [dist_eq_norm, ← sub_sub]
  rcases hi with rfl | rfl | rfl
  · simp
  · exact h1
  · exact h2

/-- Every circumradius after an improving flip is at most some circumradius before the flip. -/
theorem exists_circumradius_ge_of_isFlip (hd : finrank ℝ E = 2) (h : IsFlip T T')
    (hfull : ∀ i, {i} ∈ T.cells) (hfull' : ∀ i, {i} ∈ T'.cells)
    (hlow : ∃ x ∈ convexHull ℝ (range a),
      T'.interpolation (fun i => ‖a i‖ ^ 2) x < T.interpolation (fun i => ‖a i‖ ^ 2) x)
    (hρ : ρ ∈ circumradii T') : ∃ ρ' ∈ circumradii T, ρ ≤ ρ' := by
  classical
  obtain ⟨C, hC, hC3, c, hc⟩ := hρ
  by_cases hCT : C ∈ T.cells
  · exact ⟨ρ, ⟨C, hCT, hC3, c, hc⟩, le_rfl⟩
  obtain ⟨P, Q, R, S, hPQ, hPR, hPS, hQR, hQS, hRS, hCeq, h1, h2, α, β, hα, hβ, hw, hlt⟩ :=
    exists_quadrilateral_of_isFlip hd h hfull hfull' hlow hC hC3 hCT
  have hP : P ∈ C := by simp [hCeq]
  have hR : R ∈ C := by simp [hCeq]
  have hS : S ∈ C := by simp [hCeq]
  have hg := gram_pos (h.symm.isTriangulation C hC) hP hR hS hPR hPS hRS
  have h13 : #({P, Q, R} : Finset ι) = 3 := card_eq_three.2 ⟨P, Q, R, hPQ, hPR, hQR, rfl⟩
  have h23 : #({P, Q, S} : Finset ι) = 3 := card_eq_three.2 ⟨P, Q, S, hPQ, hPS, hQS, rfl⟩
  obtain ⟨c₁, ρ₁, hc₁⟩ := exists_mem_circumradii h.isTriangulation h1 h13
  obtain ⟨c₂, ρ₂, hc₂⟩ := exists_mem_circumradii h.isTriangulation h2 h23
  have key : ∀ (i : ι) (c : E) (ρ : ℝ), dist (a i) c = ρ → ‖a i - a P - (c - a P)‖ = ρ :=
    fun i c ρ h => by rw [sub_sub_sub_cancel_right, ← dist_eq_norm, h]
  have key' : ∀ (c : E) (ρ : ℝ), dist (a P) c = ρ → ‖c - a P‖ = ρ :=
    fun c ρ h => by rw [← dist_eq_norm, dist_comm, h]
  rcases circumradius_le_or_le hd hg hα hβ hw hlt (key' _ _ (hc P hP)) (key _ _ _ (hc R hR))
    (key _ _ _ (hc S hS)) (key' _ _ (hc₁ P (by simp))) (key _ _ _ (hc₁ R (by simp)))
    (key _ _ _ (hc₁ Q (by simp))) (key' _ _ (hc₂ P (by simp))) (key _ _ _ (hc₂ S (by simp)))
    (key _ _ _ (hc₂ Q (by simp))) with h3 | h3
  · exact ⟨ρ₁, ⟨_, h1, h13, c₁, hc₁⟩, h3⟩
  · exact ⟨ρ₂, ⟨_, h2, h23, c₂, hc₂⟩, h3⟩

/-- **Every circumradius of the Delaunay triangulation is at most some circumradius of `T`**, for
every triangulation `T` that uses all points. -/
theorem exists_circumradius_ge_of_mem_delaunay (hd : finrank ℝ E = 2) (ha : Function.Injective a)
    (hspan : affineSpan ℝ (range a) = ⊤) (hreg : (delaunaySubdivision a).IsTriangulation)
    (hT : T.IsTriangulation) (hfull : ∀ i, {i} ∈ T.cells)
    (hρ : ρ ∈ circumradii (delaunaySubdivision a)) : ∃ ρ' ∈ circumradii T, ρ ≤ ρ' := by
  refine delaunay_induction (Q := fun T => ∃ ρ' ∈ circumradii T, ρ ≤ ρ') hd ha hspan hreg
    ⟨ρ, hρ, le_rfl⟩ (fun T T' h h1 h2 h3 ⟨ρ', h4, h5⟩ => ?_) hT hfull
  obtain ⟨ρ'', h6, h7⟩ := exists_circumradius_ge_of_isFlip hd h h1 h2 h3 h4
  exact ⟨ρ'', h6, h5.trans h7⟩

omit [FiniteDimensional ℝ E] in
theorem finite_circumradii (hd : finrank ℝ E = 2) (hT : T.IsTriangulation) :
    (circumradii T).Finite := by
  classical
  have h1 : circumradii T ⊆ ⋃ C ∈ {C | C ∈ T.cells ∧ #C = 3},
      {ρ | ∃ c, ∀ i ∈ C, dist (a i) c = ρ} := by
    rintro ρ ⟨C, hC, hC3, hc⟩
    exact Set.mem_iUnion₂.2 ⟨C, ⟨hC, hC3⟩, hc⟩
  refine ((Set.toFinite _).biUnion fun C hC => Set.Subsingleton.finite ?_).subset h1
  rintro ρ ⟨c, hc⟩ ρ' ⟨c', hc'⟩
  obtain ⟨P, R, S, hPR, hPS, hRS, hCeq⟩ := card_eq_three.1 hC.2
  have hP : P ∈ C := by simp [hCeq]
  have hR : R ∈ C := by simp [hCeq]
  have hS : S ∈ C := by simp [hCeq]
  have hg := gram_pos (hT C hC.1) hP hR hS hPR hPS hRS
  have key : ∀ (c : E) (ρ : ℝ), (∀ i ∈ C, dist (a i) c = ρ) → 4 * ρ ^ 2 *
      (‖a R - a P‖ ^ 2 * ‖a S - a P‖ ^ 2 - ⟪a R - a P, a S - a P⟫ ^ 2) =
        ‖a R - a P‖ ^ 2 * (‖a S - a P‖ ^ 2 * ‖a R - a P - (a S - a P)‖ ^ 2) := fun c ρ hc => by
    refine four_mul_sq_circumradius (c := c - a P) hd hg ?_ ?_ ?_
    · rw [← dist_eq_norm, dist_comm, hc P hP]
    · rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hc R hR]
    · rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hc S hS]
  have h2 := mul_right_cancel₀ hg.ne' ((key c ρ hc).trans (key c' ρ' hc').symm)
  refine (sq_eq_sq₀ (hc P hP ▸ dist_nonneg) (hc' P hP ▸ dist_nonneg)).1 ?_
  linarith

theorem circumradii_nonempty (hd : finrank ℝ E = 2) (hspan : affineSpan ℝ (range a) = ⊤)
    (hT : T.IsTriangulation) : (circumradii T).Nonempty := by
  obtain ⟨C, hC, hC3⟩ := exists_triangle hd hspan hT
  obtain ⟨c, ρ, h⟩ := exists_mem_circumradii hT hC hC3
  exact ⟨ρ, C, hC, hC3, c, h⟩

/-- **The Delaunay triangulation minimizes the greatest circumradius** (J. Matoušek, *Lectures on
Discrete Geometry*, p. 120) among all triangulations that use all points. -/
theorem exists_isGreatest_circumradii_le (hd : finrank ℝ E = 2) (ha : Function.Injective a)
    (hspan : affineSpan ℝ (range a) = ⊤) (hreg : (delaunaySubdivision a).IsTriangulation)
    (hT : T.IsTriangulation) (hfull : ∀ i, {i} ∈ T.cells) :
    ∃ ρ ρ', IsGreatest (circumradii T) ρ ∧ IsGreatest (circumradii (delaunaySubdivision a)) ρ' ∧
      ρ' ≤ ρ := by
  obtain ⟨ρ, hρ, h1⟩ := (finite_circumradii hd hT).exists_maximalFor id _
    (circumradii_nonempty hd hspan hT)
  obtain ⟨ρ', hρ', h2⟩ := (finite_circumradii hd hreg).exists_maximalFor id _
    (circumradii_nonempty hd hspan hreg)
  have h1' : IsGreatest (circumradii T) ρ :=
    ⟨hρ, fun x hx => (le_total x ρ).elim id fun h => h1 hx h⟩
  refine ⟨ρ, ρ', h1', ⟨hρ', fun x hx => (le_total x ρ').elim id fun h => h2 hx h⟩, ?_⟩
  obtain ⟨ρ'', h3, h4⟩ := exists_circumradius_ge_of_mem_delaunay hd ha hspan hreg hT hfull hρ'
  exact h4.trans (h1'.2 h3)

end TopComb.VoronoiDiagrams
