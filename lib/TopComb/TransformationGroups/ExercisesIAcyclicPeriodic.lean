module

public import TopComb.Dimension.ManifoldDimension
public import TopComb.Dimension.PaperLib
public import TopComb.TransformationGroups.ExercisesIInverseLimits
public import TopComb.TransformationGroups.ExercisesIPeriodicMaps
public import TopComb.TransformationGroups.LargeFiniteSubgroups

/-!
# Theorem I.8.2: periodic homeomorphisms of acyclic spaces without fixed points

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Theorem I.8.2
(p. 60): if `r > 1` is not a prime power, there are a compact Hausdorff space `X` of covering
dimension at most `3`, acyclic in integral Čech cohomology, and a homeomorphism of `X` of period `r`
without fixed points (`exists_acyclic_periodic_homeomorph`).

As in the book `X` is the inverse limit of copies of `S³` along an equivariant map
`h : S³ → S³` which is homotopic to a constant, where `r = p q` with coprime `p, q > 1` and `T` acts
on `S³ ⊆ ℂ²` by `T(z, w) = (a z, b w)` for roots of unity `a` and `b` of orders `p` and `q`. The
circle `w = 0` is the fixed set of `T^p` and hence invariant under `h`. So there are points of `X`
with all entries on this circle, and `T^j = 1` on `X` implies that `p` divides `j`; in the same way
`q` divides `j`.
-/

@[expose] public section

noncomputable section

open Set Metric Module

namespace TopComb

/-- The homeomorphism of the inverse limit given by a homeomorphism which commutes with the maps of
the sequence. -/
def inverseLimitHomeomorph {Y : Type*} [TopologicalSpace Y] {g : Y → Y} (e : Y ≃ₜ Y)
    (he : ∀ y, g (e y) = e (g y)) : inverseLimit g ≃ₜ inverseLimit g where
  toFun x := ⟨fun i => e (x.1 i), fun i => (congrArg e (x.2 i)).trans (he _).symm⟩
  invFun x := ⟨fun i => e.symm (x.1 i), fun i => by
    change e.symm (x.1 i) = g (e.symm (x.1 (i + 1)))
    rw [x.2 i, Homeomorph.symm_apply_eq, ← he, Homeomorph.apply_symm_apply]⟩
  left_inv x := Subtype.ext (funext fun i => e.symm_apply_apply _)
  right_inv x := Subtype.ext (funext fun i => e.apply_symm_apply _)
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i => e.continuous.comp
    ((continuous_apply i).comp continuous_subtype_val)) _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun i => e.symm.continuous.comp
    ((continuous_apply i).comp continuous_subtype_val)) _

theorem inverseLimitHomeomorph_pow_apply {Y : Type*} [TopologicalSpace Y] {g : Y → Y}
    (e : Y ≃ₜ Y) (he : ∀ y, g (e y) = e (g y)) (n : ℕ) (x : inverseLimit g) (i : ℕ) :
    ((inverseLimitHomeomorph e he ^ n) x).1 i = e^[n] (x.1 i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Function.iterate_succ_apply', ← ih]
    rfl

section Sphere

/-- The diagonal action of an element of the torus on `S³`. -/
def diagonalSphere (a : Fin 2 → Circle) :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 where
  toFun := sphereIsometry (diagonalIsometry _ a)
  invFun := sphereIsometry (diagonalIsometry _ a).symm
  left_inv _ := Subtype.ext ((diagonalIsometry _ a).symm_apply_apply _)
  right_inv _ := Subtype.ext ((diagonalIsometry _ a).apply_symm_apply _)
  continuous_toFun := ((diagonalIsometry _ a).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((diagonalIsometry _ a).symm.continuous.comp continuous_subtype_val).subtype_mk _

variable (a : Fin 2 → Circle)

theorem diagonalSphere_iterate_apply (n : ℕ) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (i : Fin 2) : ((diagonalSphere a)^[n] x).1 i = (a i ^ n : Circle) * x.1 i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine (diagonalIsometry_apply a _ i).trans ?_
    rw [ih, pow_succ', Circle.coe_mul, mul_assoc]

/-- A point of the sphere has a nonzero coordinate. -/
theorem exists_apply_ne_zero (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : ∃ i, x.1 i ≠ 0 := by
  by_contra! h
  have h0 : x.1 = 0 := by
    ext i
    exact h i
  exact ne_zero_of_mem_unit_sphere x h0

/-- If `aᵢ ≠ 1` for all `i`, there are no fixed points on the sphere. -/
theorem diagonalSphere_apply_ne (ha : ∀ i, a i ≠ 1) (x) : diagonalSphere a x ≠ x := by
  intro h
  obtain ⟨i, hi⟩ := exists_apply_ne_zero x
  have h1 : (a i : ℂ) * x.1 i = x.1 i :=
    (diagonalIsometry_apply a x.1 i).symm.trans (congrArg (fun y => y.1 i) h)
  exact ha i (Circle.ext ((mul_eq_right₀ hi).1 h1))

variable {a} {h : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
  sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)}

/-- **The period on the inverse limit.** Let `c, d` be the two coordinates and let `m` be such that
`a_c^m = 1 ≠ a_d^m`. If the `j`-th power of the diagonal map is the identity on the entries of the
points of the inverse limit, then `a_c^j = 1`. -/
theorem pow_eq_one_of_forall_inverseLimit (heq : ∀ x, h (diagonalSphere a x) =
    diagonalSphere a (h x)) {c d : Fin 2} (hcd : ∀ i, i = c ∨ i = d) {m : ℕ} (hc : a c ^ m = 1)
    (hd : a d ^ m ≠ 1) {j : ℕ}
    (hj : ∀ x ∈ inverseLimit h, ∀ i, (diagonalSphere a)^[j] (x i) = x i) : a c ^ j = 1 := by
  -- the circle on which the coordinate `d` vanishes is the fixed set of the `m`-th power
  let A : Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) := {x | x.1 d = 0}
  have hA (x) (hx : x ∈ A) : h x ∈ A := by
    have h1 : (diagonalSphere a)^[m] x = x := by
      refine Subtype.ext (PiLp.ext fun i => ?_)
      rw [diagonalSphere_iterate_apply]
      rcases hcd i with rfl | rfl
      · rw [hc, Circle.coe_one, one_mul]
      · rw [show x.1 i = 0 from hx, mul_zero]
    have h2 : (diagonalSphere a)^[m] (h x) = h x := by
      have h3 : Function.Semiconj h (diagonalSphere a) (diagonalSphere a) := heq
      rw [← h3.iterate_right m x, h1]
    have h4 := congrArg (fun y => y.1 d) h2
    simp only [diagonalSphere_iterate_apply] at h4
    by_contra hne
    exact hd (Circle.ext ((mul_eq_right₀ hne).1 h4))
  have hAc : IsClosed A := by
    refine isClosed_eq ?_ continuous_const
    fun_prop
  have : CompactSpace A := isCompact_iff_compactSpace.1 hAc.isCompact
  have : Nonempty A := by
    have hdc : d ≠ c := fun hdc => hd (hdc ▸ hc)
    exact ⟨⟨⟨EuclideanSpace.single c 1, by simp⟩, by simp [A, hdc]⟩⟩
  let hA' : A → A := fun x => ⟨h x, hA x x.2⟩
  obtain ⟨y, hy⟩ := nonempty_inverseLimit (g := hA')
    ((h.continuous.comp continuous_subtype_val).subtype_mk _)
  have h1 := hj (fun i => (y i).1) (fun i => congrArg Subtype.val (hy i)) 0
  have h2 := congrArg (fun y => y.1 c) h1
  simp only [diagonalSphere_iterate_apply] at h2
  obtain ⟨i, hi⟩ := exists_apply_ne_zero (y 0).1
  rcases hcd i with rfl | rfl
  · exact Circle.ext ((mul_eq_right₀ hi).1 h2)
  · exact (hi (y 0).2).elim

end Sphere

/-- An integer `r > 1` which is not a prime power is a product of coprime integers `> 1`. -/
theorem exists_coprime_mul_of_not_isPrimePow {r : ℕ} (hr : 1 < r) (h : ¬ IsPrimePow r) :
    ∃ p q : ℕ, 1 < p ∧ 1 < q ∧ p.Coprime q ∧ p * q = r := by
  have hl := Nat.minFac_prime hr.ne'
  obtain ⟨e, m, hm, hr'⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : r ≠ 0) r.minFac hl.ne_one
  have he : e ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hr'
    exact hm (hr' ▸ r.minFac_dvd)
  have hm1 : m ≠ 1 := by
    rintro rfl
    rw [mul_one] at hr'
    exact h (hr' ▸ hl.isPrimePow.pow he)
  have hm0 : m ≠ 0 := by
    rintro rfl
    omega
  exact ⟨_, m, Nat.one_lt_pow he hl.one_lt, by omega,
    ((Nat.Prime.coprime_iff_not_dvd hl).2 hm).pow_left e, hr'.symm⟩

/-- **Theorem I.8.2** (Bredon, *Introduction to Compact Transformation Groups*, p. 60): if `r > 1`
is not a prime power, there is a compact Hausdorff space `X` of covering dimension at most `3` which
is acyclic in integral Čech cohomology and has a homeomorphism `T` of period `r` without fixed
points. -/
theorem exists_acyclic_periodic_homeomorph {r : ℕ} (hr : 1 < r) (hnp : ¬ IsPrimePow r) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X),
      Cech.IsAcyclic X ∧ coveringDim X ≤ 3 ∧ ∃ T : X ≃ₜ X, orderOf T = r ∧ ∀ x, T x ≠ x := by
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := exists_coprime_mul_of_not_isPrimePow hr hnp
  obtain ⟨α, hα⟩ := exists_orderOf_circle_eq (Nat.zero_lt_of_lt hp)
  obtain ⟨β, hβ⟩ := exists_orderOf_circle_eq (Nat.zero_lt_of_lt hq)
  let a : Fin 2 → Circle := ![α, β]
  have ha0 : orderOf (a 0) = p := hα
  have ha1 : orderOf (a 1) = q := hβ
  have ha (i) : a i ≠ 1 := by
    intro h
    fin_cases i
    · exact hp.ne' (ha0.symm.trans (orderOf_eq_one_iff.2 h))
    · exact hq.ne' (ha1.symm.trans (orderOf_eq_one_iff.2 h))
  obtain ⟨h, heq, hnull⟩ := exists_equivariant_nullhomotopic hpq (Nat.zero_lt_of_lt hp)
    (Nat.zero_lt_of_lt hq) a ha0 ha1
  let T := inverseLimitHomeomorph (g := h) (diagonalSphere a) heq
  refine ⟨inverseLimit h, inferInstance,
    isCompact_iff_compactSpace.1 (isClosed_inverseLimit h.continuous).isCompact, inferInstance,
    Cech.isAcyclic_inverseLimit_sphere h hnull, ?_, T, ?_, fun x hx => ?_⟩
  · have hf : finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 3 + 1 := by
      rw [← finrank_mul_finrank ℝ ℂ, finrank_euclideanSpace_fin, Complex.finrank_real_complex]
    have : Fact (finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 3 + 1) := ⟨hf⟩
    have : Nonempty (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
      ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    have h1 : coveringDim (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) = 3 :=
      (coveringDim_eq_of_chartedSpace (E := EuclideanSpace ℝ (Fin 3))).trans
        (by rw [finrank_euclideanSpace_fin]; rfl)
    have h2 := coveringDimLE_iff_hasCoveringDimLE.2 (coveringDim_le_iff.1 h1.le)
    exact coveringDim_le_iff.2 (coveringDimLE_iff_hasCoveringDimLE.1
      (coveringDimLE_inverseLimit h.continuous h2))
  · refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) (hpq.mul_dvd_of_dvd_of_dvd ?_ ?_)
    · refine Homeomorph.ext fun x => Subtype.ext (funext fun i => ?_)
      refine (inverseLimitHomeomorph_pow_apply (g := h) (diagonalSphere a) heq _ x i).trans ?_
      refine Subtype.ext (PiLp.ext fun l => ?_)
      rw [diagonalSphere_iterate_apply]
      have h1 : a l ^ (p * q) = 1 := by
        fin_cases l
        · exact orderOf_dvd_iff_pow_eq_one.1 (ha0 ▸ dvd_mul_right p q)
        · exact orderOf_dvd_iff_pow_eq_one.1 (ha1 ▸ dvd_mul_left q p)
      rw [h1, Circle.coe_one, one_mul]
      rfl
    all_goals
      have hj (x) (hx : x ∈ inverseLimit h) (i : ℕ) :
          (diagonalSphere a)^[orderOf T] (x i) = x i := by
        rw [← inverseLimitHomeomorph_pow_apply (g := h) _ heq _ ⟨x, hx⟩ i,
          show inverseLimitHomeomorph (g := h) (diagonalSphere a) heq ^ orderOf T = 1 from
            pow_orderOf_eq_one T]
        rfl
    · refine ha0 ▸ orderOf_dvd_of_pow_eq_one (pow_eq_one_of_forall_inverseLimit heq (c := 0)
        (d := 1) (fun i => by fin_cases i <;> simp) (m := p) (ha0 ▸ pow_orderOf_eq_one _)
        (fun h1 => ?_) hj)
      have h2 := orderOf_dvd_of_pow_eq_one h1
      rw [ha1] at h2
      exact hq.ne' (Nat.eq_one_of_dvd_coprimes hpq h2 dvd_rfl)
    · refine ha1 ▸ orderOf_dvd_of_pow_eq_one (pow_eq_one_of_forall_inverseLimit heq (c := 1)
        (d := 0) (fun i => by fin_cases i <;> simp) (m := q) (ha1 ▸ pow_orderOf_eq_one _)
        (fun h1 => ?_) hj)
      have h2 := orderOf_dvd_of_pow_eq_one h1
      rw [ha0] at h2
      exact hp.ne' (Nat.eq_one_of_dvd_coprimes hpq dvd_rfl h2)
  · exact diagonalSphere_apply_ne a ha (x.1 0) (congrFun (congrArg Subtype.val hx) 0)

end TopComb
