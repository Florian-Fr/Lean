module

public import TopComb.AlexandrovCones.Overview
public import TopComb.AlexandrovDirections.Overview
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Spheres in Alexandrov spaces of curvature at least one

Let `Y` be an Alexandrov space of curvature at least `1`, or a space of two points at distance `π`,
and let `(x i, y i)`, `i < n`, be pairs of points with `dist (x i) (y i) = π`. If the matrix of the
numbers `cos (dist (x i) (x j))` (`cosMatrix`) is regular, then `Y` contains an isometric copy of
the unit sphere of `ℝⁿ` with the angular metric (`exists_isometry_angSphere`), and `Y` is isometric
to this sphere if the dimension of `Y` is smaller than `n` (`nonempty_isometryEquiv_angSphere`). In
particular this holds if the pairs are orthogonal: all distances of points of different pairs are
`π / 2` (`nonempty_isometryEquiv_of_orthogonal`).

If every point of `Y` has a point at distance `π` and `Y` has the dimension `n`, then `Y` is
isometric to the unit sphere of `ℝⁿ⁺¹` (`nonempty_isometryEquiv_of_forall_exists_dist_eq_pi`).

All statements follow by induction from the theorem that an Alexandrov space of curvature at least
`1` with two points at distance `π` is the suspension of an Alexandrov space of curvature at least
`1` or of two points at distance `π`.

See D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Exercise 10.4.5, Lemma
10.9.10 and Exercise 10.9.11.
-/

@[expose] public section

open Real Set Metric TopComb.LengthSpaces TopComb.AlexandrovSpaces TopComb.AlexandrovCones
open TopComb.Discontinuity TopComb.MetricCones TopComb.MetricCones.KCone
open TopComb.AlexandrovDirections
open scoped ENNReal Matrix

namespace TopComb.AlexandrovRegularPoints

universe u

/-- The suspension of the unit sphere of `ℝⁿ` is isometric to the unit sphere of `ℝⁿ⁺¹`. For `n = 0`
it consists of the two poles. -/
theorem nonempty_kCone_angSphere_equiv (n : ℕ) :
    Nonempty (KCone 1 (AngSphere (EuclideanSpace ℝ (Fin n))) ≃ᵢ
      AngSphere (EuclideanSpace ℝ (Fin (n + 1)))) := by
  have h : Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) = n + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin n))).finrank_eq,
      Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin, add_comm]
  exact ⟨(sphereEquiv _).trans
    (AngSphere.mapEquiv ((stdOrthonormalBasis ℝ _).reindex (finCongr h)).repr)⟩

variable {Y : Type u} [MetricSpace Y]

theorem dist_le_pi_of_isAlexandrov_or (h : IsAlexandrov 1 Y ∨ IsAntipodalPair Y) (x y : Y) :
    dist x y ≤ π := by
  rcases h with h | h
  · simpa using h.sqrt_mul_dist_le x y
  · rcases eq_or_ne x y with rfl | hxy
    · simp [pi_pos.le]
    · exact (h.dist_eq_pi hxy).le

/-- The distances to two points at distance `π` have the sum `π`. -/
theorem dist_add_dist_eq_pi_of_or (h : IsAlexandrov 1 Y ∨ IsAntipodalPair Y) {p q : Y}
    (hpq : dist p q = π) (z : Y) : dist p z + dist q z = π := by
  rcases h with h | h
  · rw [dist_comm q, TopComb.AlexandrovCones.dist_add_dist_eq_pi hpq]
  · have hne : p ≠ q := fun h' => pi_ne_zero (hpq.symm.trans (h' ▸ dist_self p))
    rcases eq_or_ne p z with rfl | hz
    · rw [dist_self, dist_comm, hpq, zero_add]
    · rcases eq_or_ne q z with rfl | hz'
      · rw [dist_self, hpq, add_zero]
      · obtain ⟨a, b, -, h⟩ := h
        rcases h p with rfl | rfl <;> rcases h q with rfl | rfl <;> rcases h z with rfl | rfl <;>
          simp_all

/-- The matrix of the cosines of the distances of finitely many points. -/
noncomputable def cosMatrix {ι : Type*} (x : ι → Y) : Matrix ι ι ℝ :=
  .of fun i j => cos (dist (x i) (x j))

@[simp] theorem cosMatrix_apply {ι : Type*} (x : ι → Y) (i j : ι) :
    cosMatrix x i j = cos (dist (x i) (x j)) := rfl

/-- If the matrix of the cosines is regular, then the first point has distances different from `0`
and `π` to the other points. -/
private theorem sin_dist_ne_zero (h : IsAlexandrov 1 Y ∨ IsAntipodalPair Y) {n : ℕ}
    {x : Fin (n + 1) → Y} (hdet : (cosMatrix x).det ≠ 0) (i : Fin n) :
    sin (dist (x 0) (x i.succ)) ≠ 0 := by
  intro hs
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ z, cos (dist (x i.succ) z) = c * cos (dist (x 0) z) := by
    have h1 := dist_le_pi_of_isAlexandrov_or h (x 0) (x i.succ)
    rcases (dist_nonneg (x := x 0) (y := x i.succ)).eq_or_lt with h0 | h0
    · exact ⟨1, fun z => by rw [dist_eq_zero.1 h0.symm, one_mul]⟩
    · have h2 : dist (x 0) (x i.succ) = π := h1.eq_or_lt.resolve_right
        fun h2 => (sin_pos_of_pos_of_lt_pi h0 h2).ne' hs
      refine ⟨-1, fun z => ?_⟩
      have h3 := dist_add_dist_eq_pi_of_or h h2 z
      rw [show dist (x i.succ) z = π - dist (x 0) z by linarith, cos_pi_sub, neg_one_mul]
  refine hdet (Matrix.exists_vecMul_eq_zero_iff.1
    ⟨Pi.single i.succ 1 - c • Pi.single 0 1, fun h0 => ?_, ?_⟩)
  · simpa [Fin.succ_ne_zero] using congrFun h0 i.succ
  · ext j
    simp [Matrix.sub_vecMul, Matrix.smul_vecMul, hc]

/-- **Polar coordinates** in a suspension: if `p` and `q` have the distance `π`, then every point
`z` has a projection `ξ z` to the equator, and the distances are given by the spherical law of
cosines. -/
theorem exists_projection_equator [IsAlexandrov 1 Y] {p q : Y} (hpq : dist p q = π) :
    ∃ ξ : Y → equator p q, ∀ z w, cos (dist z w) = cos (dist p z) * cos (dist p w) +
      sin (dist p z) * sin (dist p w) * cos (dist (ξ z) (ξ w)) := by
  obtain ⟨e, he, -, -⟩ := exists_kCone_equator_equiv hpq
  have : Nonempty (equator p q) := (nonempty_equator hpq).to_subtype
  have hE := isAlexandrov_or_isAntipodalPair_equator hpq
  have h1 : ∀ z, ∃ ξ : equator p q, e (mk 1 (dist p z) ξ) = z := fun z => by
    obtain ⟨ξ, h⟩ := exists_eq_mk (e.symm z)
    refine ⟨ξ, ?_⟩
    have h2 : dist p z = radius (e.symm z) := by
      conv_lhs => rw [← he, ← e.symm.dist_eq, e.symm_apply_apply, dist_apex_left]
    rw [h2, ← h, e.apply_symm_apply]
  choose ξ hξ using h1
  have h2 : ∀ z, dist p z ∈ Icc 0 π := fun z =>
    ⟨dist_nonneg, dist_le_pi_of_isAlexandrov_or (.inl ‹_›) _ _⟩
  refine ⟨ξ, fun z w => ?_⟩
  conv_lhs => rw [← hξ z, ← hξ w, e.dist_eq, cos_dist_mk_mk (h2 z) (h2 w),
    angDist_eq_dist (dist_le_pi_of_isAlexandrov_or hE _ _)]

private theorem cos_eq_neg_one {t : ℝ} (h0 : 0 ≤ t) (hπ : t ≤ π) (h : cos t = -1) : t = π :=
  injOn_cos ⟨h0, hπ⟩ ⟨pi_pos.le, le_rfl⟩ (h.trans cos_pi.symm)

private theorem exists_isometry_aux (n : ℕ) : ∀ (Y : Type u) [MetricSpace Y],
    IsAlexandrov 1 Y ∨ IsAntipodalPair Y → ∀ x y : Fin n → Y, (∀ i, dist (x i) (y i) = π) →
      (cosMatrix x).det ≠ 0 → (∃ f : AngSphere (EuclideanSpace ℝ (Fin n)) → Y, Isometry f) ∧
        (dimH (univ : Set Y) < n → Nonempty (Y ≃ᵢ AngSphere (EuclideanSpace ℝ (Fin n)))) := by
  induction n with
  | zero =>
    intro Y _ _ _ _ _ _
    have : IsEmpty (AngSphere (EuclideanSpace ℝ (Fin 0))) :=
      ⟨fun x => x.coe_ne_zero (Subsingleton.elim _ _)⟩
    exact ⟨⟨isEmptyElim, fun x => isEmptyElim x⟩, fun h => absurd h (by simp)⟩
  | succ n ih =>
    intro Y _ h x y hxy hdet
    have hsin := sin_dist_ne_zero h hdet
    rcases h with h | h
    · obtain ⟨e, -⟩ := exists_kCone_equator_equiv (hxy 0)
      have : Nonempty (equator (x 0) (y 0)) := (nonempty_equator (hxy 0)).to_subtype
      have hE := isAlexandrov_or_isAntipodalPair_equator (hxy 0)
      obtain ⟨ξ, hξ⟩ := exists_projection_equator (hxy 0)
      obtain ⟨σ⟩ := nonempty_kCone_angSphere_equiv n
      have h1 : ∀ i : Fin n, dist (ξ (x i.succ)) (ξ (y i.succ)) = π := fun i => by
        refine cos_eq_neg_one dist_nonneg (dist_le_pi_of_isAlexandrov_or hE _ _) ?_
        have h2 := hξ (x i.succ) (y i.succ)
        have h3 := dist_add_dist_eq_pi_of_or (.inl h) (hxy i.succ) (x 0)
        rw [hxy, cos_pi, show dist (x 0) (y i.succ) = π - dist (x 0) (x i.succ) by
          rw [dist_comm (x 0), dist_comm (x 0)]; linarith, cos_pi_sub, sin_pi_sub] at h2
        refine mul_left_cancel₀ (mul_ne_zero (hsin i) (hsin i)) ?_
        linear_combination -h2 + sin_sq_add_cos_sq (dist (x 0) (x i.succ))
      have h2 : (cosMatrix fun i : Fin n => ξ (x i.succ)).det ≠ 0 := by
        intro h0
        obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
        refine hdet (Matrix.exists_mulVec_eq_zero_iff.1
          ⟨Fin.cons (-∑ j, cos (dist (x 0) (x j.succ)) * (w j / sin (dist (x 0) (x j.succ))))
            fun j => w j / sin (dist (x 0) (x j.succ)), fun hv => hw0 ?_, ?_⟩)
        · ext j
          simpa [hsin j] using congrFun hv j.succ
        · ext i
          refine Fin.cases ?_ (fun i => ?_) i
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
          · have h3 := congrFun hw i
            simp only [Matrix.mulVec, dotProduct, cosMatrix_apply, Pi.zero_apply] at h3
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, cosMatrix_apply,
              Fin.cons_zero, Fin.cons_succ, Pi.zero_apply]
            rw [mul_neg, Finset.mul_sum, neg_add_eq_sub, ← Finset.sum_sub_distrib,
              ← mul_zero (sin (dist (x 0) (x i.succ))), ← h3, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hξ (x i.succ) (x j.succ), dist_comm (x i.succ) (x 0)]
            field_simp [hsin j]
            ring
      obtain ⟨⟨f, hf⟩, hd⟩ := ih (equator (x 0) (y 0)) hE _ _ h1 h2
      refine ⟨⟨e ∘ KCone.map f (fun a b => (hf.angDist_eq a b).le) ∘ σ.symm,
        e.isometry.comp ((isometry_map hf.angDist_eq).comp σ.symm.isometry)⟩, fun hdim => ?_⟩
      obtain ⟨g⟩ := hd (by
        have h3 := e.isometry.dimH_image univ
        rw [image_univ, e.surjective.range_eq] at h3
        have h4 : dimH (univ : Set (KCone 1 (equator (x 0) (y 0)))) =
            dimH (univ : Set (equator (x 0) (y 0))) + 1 := by
          rcases hE with hE | hE
          · exact dimH_kCone _ _
          · rw [hE.dimH_kCone, hE.dimH_eq_zero, zero_add]
        rw [h3, h4, Nat.cast_succ] at hdim
        exact lt_of_add_lt_add_right hdim)
      exact ⟨e.symm.trans ((KCone.congr 1 g.toEquiv g.isometry.angDist_eq).trans σ)⟩
    · obtain rfl : n = 0 := by
        by_contra hn
        have h1 := hsin ⟨0, Nat.pos_of_ne_zero hn⟩
        rcases eq_or_ne (x 0) (x (Fin.succ ⟨0, Nat.pos_of_ne_zero hn⟩)) with h2 | h2
        · exact h1 (by rw [← h2, dist_self, sin_zero])
        · exact h1 (by rw [h.dist_eq_pi h2, sin_pi])
      obtain ⟨g⟩ := h.nonempty_equiv isAntipodalPair_angSphere_one
      exact ⟨⟨g.symm, g.symm.isometry⟩, fun _ => ⟨g⟩⟩

/-- **Spheres in spaces of curvature at least one**: if an Alexandrov space of curvature at least
`1`, or a pair of points at distance `π`, contains `n` pairs of points `(x i, y i)` at distance `π`
such that the matrix of the numbers `cos (dist (x i) (x j))` is regular, then it contains an
isometric copy of the unit sphere of `ℝⁿ` with the angular metric (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Exercise 10.9.11). -/
theorem exists_isometry_angSphere (h : IsAlexandrov 1 Y ∨ IsAntipodalPair Y) {n : ℕ}
    {x y : Fin n → Y} (hxy : ∀ i, dist (x i) (y i) = π) (hdet : (cosMatrix x).det ≠ 0) :
    ∃ f : AngSphere (EuclideanSpace ℝ (Fin n)) → Y, Isometry f :=
  (exists_isometry_aux n Y h x y hxy hdet).1

/-- **Recognition of the sphere**: if the space in `exists_isometry_angSphere` has a dimension
smaller than `n`, then it is isometric to the unit sphere of `ℝⁿ` (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Exercise 10.9.11). -/
theorem nonempty_isometryEquiv_angSphere (h : IsAlexandrov 1 Y ∨ IsAntipodalPair Y) {n : ℕ}
    (hdim : dimH (univ : Set Y) < n) {x y : Fin n → Y} (hxy : ∀ i, dist (x i) (y i) = π)
    (hdet : (cosMatrix x).det ≠ 0) :
    Nonempty (Y ≃ᵢ AngSphere (EuclideanSpace ℝ (Fin n))) :=
  (exists_isometry_aux n Y h x y hxy hdet).2 hdim

/-- **Rigidity for orthogonal pairs** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Lemma 10.9.10): an Alexandrov space of curvature at least `1`, or a pair of points
at distance `π`, of dimension smaller than `n`, with `n` pairs of points at distance `π` such that
the first points of different pairs have distance `π / 2`, is isometric to the unit sphere of
`ℝⁿ`. -/
theorem nonempty_isometryEquiv_of_orthogonal (h : IsAlexandrov 1 Y ∨ IsAntipodalPair Y) {n : ℕ}
    (hdim : dimH (univ : Set Y) < n) {x y : Fin n → Y} (hxy : ∀ i, dist (x i) (y i) = π)
    (hx : ∀ i j, i ≠ j → dist (x i) (x j) = π / 2) :
    Nonempty (Y ≃ᵢ AngSphere (EuclideanSpace ℝ (Fin n))) := by
  refine nonempty_isometryEquiv_angSphere h hdim hxy ?_
  have h1 : cosMatrix x = 1 := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hx i j hij, hij]
  simp [h1]

/-! ### Every point has an antipode -/

private theorem antipodes_aux (n : ℕ) : ∀ (Y : Type u) [MetricSpace Y] [Nonempty Y],
    IsAlexandrov 1 Y ∨ IsAntipodalPair Y → dimH (univ : Set Y) = n →
      (∀ p : Y, ∃ q, dist p q = π) →
        Nonempty (Y ≃ᵢ AngSphere (EuclideanSpace ℝ (Fin (n + 1)))) := by
  induction n with
  | zero =>
    intro Y _ _ h hdim hY
    obtain ⟨p, q, hpq⟩ : ∃ p q : Y, dist p q = π := ⟨_, hY (Classical.arbitrary Y)⟩
    rcases h with h | h
    · have := h.subsingleton_of_dimH_eq_zero (by simpa using hdim)
      exact absurd (hpq.symm.trans (Subsingleton.elim p q ▸ dist_self p)) pi_ne_zero
    · exact h.nonempty_equiv isAntipodalPair_angSphere_one
  | succ n ih =>
    intro Y _ _ h hdim hY
    obtain ⟨p, q, hpq⟩ : ∃ p q : Y, dist p q = π := ⟨_, hY (Classical.arbitrary Y)⟩
    rcases h with h | h
    · obtain ⟨e, -⟩ := exists_kCone_equator_equiv hpq
      have : Nonempty (equator p q) := (nonempty_equator hpq).to_subtype
      have hE := isAlexandrov_or_isAntipodalPair_equator hpq
      obtain ⟨σ⟩ := nonempty_kCone_angSphere_equiv (n + 1)
      obtain ⟨g⟩ := ih (equator p q) hE (by
        have h3 := e.isometry.dimH_image univ
        rw [image_univ, e.surjective.range_eq] at h3
        have h4 : dimH (univ : Set (KCone 1 (equator p q))) =
            dimH (univ : Set (equator p q)) + 1 := by
          rcases hE with hE | hE
          · exact dimH_kCone _ _
          · rw [hE.dimH_kCone, hE.dimH_eq_zero, zero_add]
        rw [h3, h4, Nat.cast_succ] at hdim
        exact (ENNReal.add_left_inj ENNReal.one_ne_top).1 hdim) fun z => by
        obtain ⟨w, hw⟩ := hY z
        have h1 := dist_add_dist_eq_pi_of_or (.inl h) hw p
        have h2 := dist_add_dist_eq_pi_of_or (.inl h) hw q
        rw [dist_comm (z : Y), z.2.1] at h1
        rw [dist_comm (z : Y), z.2.2] at h2
        exact ⟨⟨w, by rw [dist_comm]; linarith, by rw [dist_comm]; linarith⟩, hw⟩
      exact ⟨e.symm.trans ((KCone.congr 1 g.toEquiv g.isometry.angDist_eq).trans σ)⟩
    · rw [h.dimH_eq_zero] at hdim
      exact absurd hdim.symm (by exact_mod_cast n.succ_ne_zero)

/-- **Spaces in which every point has an antipode**: a nonempty Alexandrov space of curvature at
least `1`, or a pair of points at distance `π`, of dimension `n`, in which every point has a point
at distance `π`, is isometric to the unit sphere of `ℝⁿ⁺¹` with the angular metric (compare D.
Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 10.4.5). -/
theorem nonempty_isometryEquiv_of_forall_exists_dist_eq_pi [Nonempty Y]
    (h : IsAlexandrov 1 Y ∨ IsAntipodalPair Y) {n : ℕ} (hdim : dimH (univ : Set Y) = n)
    (hY : ∀ p : Y, ∃ q, dist p q = π) :
    Nonempty (Y ≃ᵢ AngSphere (EuclideanSpace ℝ (Fin (n + 1)))) :=
  antipodes_aux n Y h hdim hY

end TopComb.AlexandrovRegularPoints
