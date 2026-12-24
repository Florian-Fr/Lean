module

public import TopComb.TransformationGroups.CircleDegrees.RadialMaps
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The degree of direct sums and of power maps

* `TopComb.RadialMap.degree_prod`: the degree of a direct sum of radial maps is the product of the
  degrees, if both spaces have real dimension at least `2`.
* `TopComb.RadialMap.pow`, `TopComb.RadialMap.degree_pow`: the radial map `z ↦ |z| (z / |z|)ᵗ` of
  `ℂ` and its degree `t`.
* `TopComb.RadialMap.pows`: the radial map of `ℂⁿ` which is `z ↦ |z| (z / |z|)ᵗ` with exponent `tᵢ`
  on the `i`-th coordinate.
* `TopComb.RadialMap.degree_prod_pows`: the degree of `f ⊕ pows t` is the degree of `f` times the
  product of the exponents. For exponents `kᵢ` this is the degree of the join of `f` with the
  equivariant map `⊕ V(1) → ⊕ V(kᵢ)` of representations of the circle.
-/

@[expose] public section

noncomputable section

open Metric Module TauCeti

namespace TopComb

namespace RadialMap

section Prod

variable {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']

/-- An isometry with a Euclidean space, for a chosen dimension. -/
private def coordIsometry {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ} (h : finrank ℝ V = n) : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((stdOrthonormalBasis ℝ V).reindex (finCongr h)).repr

/-- Join coordinates on a direct sum. -/
private def joinCoord {a b : ℕ} (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (a + 1)))
    (e' : E' ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (b + 1))) :
    WithLp 2 (E × E') ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (a + b + 1 + 1)) where
  toLinearEquiv := ((WithLp.linearEquiv 2 ℝ (E × E')).trans
    (e.toLinearEquiv.prodCongr e'.toLinearEquiv)).trans (SphereJoin.split a b).symm.toLinearEquiv
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [SphereJoin.split_norm_sq a b, WithLp.prod_norm_sq_eq_of_L2]
    have h : SphereJoin.split a b ((SphereJoin.split a b).symm (e x.fst, e' x.snd)) =
        (e x.fst, e' x.snd) := (SphereJoin.split a b).apply_symm_apply _
    change ‖(SphereJoin.split a b ((SphereJoin.split a b).symm (e x.fst, e' x.snd))).1‖ ^ 2 +
      ‖(SphereJoin.split a b ((SphereJoin.split a b).symm (e x.fst, e' x.snd))).2‖ ^ 2 = _
    rw [h, e.norm_map, e'.norm_map]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
private theorem split_joinCoord {a b : ℕ} (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (a + 1)))
    (e' : E' ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (b + 1))) (x : WithLp 2 (E × E')) :
    SphereJoin.split a b (joinCoord e e' x) = (e x.fst, e' x.snd) :=
  (SphereJoin.split a b).apply_symm_apply _

/-- **The degree of a direct sum** of radial maps of spaces of real dimension at least `2` is the
product of the degrees. -/
theorem degree_prod (h : 2 ≤ finrank ℝ E) (h' : 2 ≤ finrank ℝ E') (f : RadialMap E E)
    (f' : RadialMap E' E') : (f.prod f').degree = f.degree * f'.degree := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : Nontrivial E' := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨a, ha⟩ : ∃ a, finrank ℝ E = a + 1 + 1 := ⟨finrank ℝ E - 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, finrank ℝ E' = b + 1 + 1 := ⟨finrank ℝ E' - 2, by omega⟩
  let e := coordIsometry ha
  let e' := coordIsometry hb
  let g := ((ofIsometry e).comp f).comp (ofIsometry e.symm)
  let g' := ((ofIsometry e').comp f').comp (ofIsometry e'.symm)
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (a + 1 + 1))) = a + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (b + 1 + 1))) = b + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (a + 1 + (b + 1) + 1 + 1))) =
    a + 1 + (b + 1) + 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨o, ho⟩ := exists_orientation (V := EuclideanSpace ℝ (Fin (a + 1 + 1))) (m := a)
  obtain ⟨p, hp⟩ := exists_orientation (V := EuclideanSpace ℝ (Fin (b + 1 + 1))) (m := b)
  obtain ⟨q, hq⟩ := exists_orientation
    (V := EuclideanSpace ℝ (Fin (a + 1 + (b + 1) + 1 + 1))) (m := a + 1 + (b + 1))
  have h1 : g.degree = f.degree := degree_conj e f g fun x ↦ by simp [g]
  have h2 : g'.degree = f'.degree := degree_conj e' f' g' fun x ↦ by simp [g']
  have h3 := EquivHopf.degree_sphereJoinMap g.sphereMap g'.sphereMap (Nat.succ_pos a)
    (Nat.succ_pos b) o p q
  rw [← hq, ← ho, ← hp, ← degree_eq_sphereDegree, ← degree_eq_sphereDegree,
    ← degree_ofSphereMap] at h3
  rw [← h1, ← h2]
  refine Eq.trans (Eq.symm ?_) h3
  let J := joinCoord e e'
  refine degree_conj J _ _ fun x ↦ ?_
  rcases eq_zero_or_exists_eq_smul_coe_sphere x with rfl | ⟨r, hr, x, rfl⟩
  · simp
  rw [J.map_smul, map_smul _ hr.le, map_smul _ hr.le, J.map_smul]
  congr 1
  obtain ⟨⟨u, v, t⟩, hy⟩ := SphereJoin.map_surjective (a + 1) (b + 1) ((ofIsometry J).sphereMap x)
  have hx : J x = SphereJoin.map (u, v, t) := (congrArg Subtype.val hy).symm
  rw [hx, ofSphereMap_coe, EquivHopf.sphereJoinMap_apply]
  apply (SphereJoin.split (a + 1) (b + 1)).injective
  have hs := congrArg (SphereJoin.split (a + 1) (b + 1)) hx
  rw [split_joinCoord] at hs ⊢
  change _ = SphereJoin.split (a + 1) (b + 1) ((SphereJoin.split (a + 1) (b + 1)).symm
      (Real.sqrt (1 - t.val) • u.val, Real.sqrt t.val • v.val)) at hs
  change SphereJoin.split (a + 1) (b + 1) ((SphereJoin.split (a + 1) (b + 1)).symm
      (Real.sqrt (1 - t.val) • g u, Real.sqrt t.val • g' v)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply] at hs ⊢
  have hu : Real.sqrt (1 - t.val) • u.val = e (x : WithLp 2 (E × E')).fst :=
    (congrArg Prod.fst hs).symm
  have hv : Real.sqrt t.val • v.val = e' (x : WithLp 2 (E × E')).snd := (congrArg Prod.snd hs).symm
  rw [← map_smul _ (Real.sqrt_nonneg _), ← map_smul _ (Real.sqrt_nonneg _), hu, hv]
  simp [g, g']

/-- The degree of a direct sum with a map of the space `0`. -/
theorem degree_prod_of_subsingleton [Subsingleton E] (f : RadialMap E E) (f' : RadialMap E' E') :
    (f.prod f').degree = f'.degree := by
  let e : E' ≃ₗᵢ[ℝ] WithLp 2 (E × E') :=
    { toFun := fun x ↦ WithLp.toLp 2 (0, x)
      invFun := fun x ↦ x.snd
      map_add' := fun x y ↦ congrArg (fun z ↦ WithLp.toLp 2 (z, x + y)) (Subsingleton.elim _ _)
      map_smul' := fun c x ↦ congrArg (fun z ↦ WithLp.toLp 2 (z, c • x)) (Subsingleton.elim _ _)
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ congrArg (fun z ↦ WithLp.toLp 2 (z, x.snd)) (Subsingleton.elim _ _)
      norm_map' := fun x ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        refine (WithLp.prod_norm_sq_eq_of_L2 _).trans ?_
        change ‖(0 : E)‖ ^ 2 + ‖x‖ ^ 2 = _
        simp }
  exact degree_conj e f' _ fun x ↦
    congrArg (fun z ↦ WithLp.toLp 2 (z, f' x)) (Subsingleton.elim _ _)

end Prod

section Pow

/-- The radial extension `z ↦ |z| (z / |z|)ᵗ` of the power map of the unit circle. -/
def pow (t : ℤ) : RadialMap ℂ ℂ :=
  ofSphereMap (E := ℂ) (F := ℂ) ⟨fun z : Circle ↦ z ^ t, continuous_zpow t⟩

/-- On the unit circle the radial extension of the power map is `z ↦ zᵗ`. -/
theorem pow_coe (t : ℤ) (z : Circle) : pow t (z : ℂ) = (z : ℂ) ^ t :=
  (ofSphereMap_coe (E := ℂ) (F := ℂ) _ z).trans (Circle.coe_zpow z t)

/-- `(w z)⁽ᵗ⁾ = wᵗ z⁽ᵗ⁾` for `|w| = 1`. -/
theorem pow_mul (t : ℤ) (w : Circle) (z : ℂ) : pow t (w * z) = (w : ℂ) ^ t * pow t z := by
  rcases eq_zero_or_exists_eq_smul_coe_sphere z with rfl | ⟨r, hr, u, rfl⟩
  · simp
  · rw [mul_smul_comm, map_smul _ hr.le, map_smul _ hr.le, mul_smul_comm]
    have key (v : Circle) : pow t ((w : ℂ) * v) = (w : ℂ) ^ t * pow t v := by
      rw [← Circle.coe_mul, pow_coe, pow_coe, Circle.coe_mul, mul_zpow]
    exact congrArg _ (key u)

/-- The radial extension of the power map vanishes only at `0`. -/
theorem pow_eq_zero_iff (t : ℤ) (z : ℂ) : pow t z = 0 ↔ z = 0 := by
  rw [← norm_eq_zero, norm_map, norm_eq_zero]

/-- The power map with exponent `t` has degree `t`. -/
@[simp]
theorem degree_pow (t : ℤ) : (pow t).degree = t := by
  have : Fact (finrank ℝ ℂ = 0 + 1 + 1) := ⟨Complex.finrank_real_complex⟩
  obtain ⟨o, ho⟩ := exists_orientation (V := ℂ) (m := 0)
  rw [pow, degree_ofSphereMap, ho]
  exact EquivHopf.degree_circle_zpow o t

/-- The radial map of `ℂⁿ` given by the power maps with exponents `tᵢ` on the coordinates. -/
def pows {ι : Type*} [Fintype ι] (t : ι → ℤ) :
    RadialMap (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι) where
  toFun x := WithLp.toLp 2 fun i ↦ pow (t i) (x i)
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ (pow (t i)).continuous.comp (by fun_prop))
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp
  map_smul' c hc x := by
    ext i
    exact (pow (t i)).map_smul hc (x i)

/-- The coordinates of the sum of power maps. -/
@[simp]
theorem pows_apply {ι : Type*} [Fintype ι] (t : ι → ℤ) (x : EuclideanSpace ℂ ι) (i : ι) :
    pows t x i = pow (t i) (x i) := rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The coordinates of `E ⊕ ℂⁿ⁺¹` as those of `(E ⊕ ℂ) ⊕ ℂⁿ`. -/
def consIsometry (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) :
    WithLp 2 (E × EuclideanSpace ℂ (Fin (n + 1))) ≃ₗᵢ[ℝ]
      WithLp 2 (WithLp 2 (E × ℂ) × EuclideanSpace ℂ (Fin n)) where
  toFun x := WithLp.toLp 2 (WithLp.toLp 2 (x.fst, x.snd 0), WithLp.toLp 2 fun i ↦ x.snd i.succ)
  invFun y := WithLp.toLp 2 (y.fst.fst, WithLp.toLp 2 (Fin.cons y.fst.snd fun i ↦ y.snd i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    refine congrArg (fun y ↦ WithLp.toLp 2 (x.fst, y)) ?_
    ext i
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> rfl
  right_inv _ := rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    refine (WithLp.prod_norm_sq_eq_of_L2 _).trans ?_
    refine Eq.trans ?_ (WithLp.prod_norm_sq_eq_of_L2 x).symm
    refine (congrArg₂ (· + ·) (WithLp.prod_norm_sq_eq_of_L2 _)
      (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 fun i : Fin n ↦ x.snd i.succ))).trans ?_
    rw [EuclideanSpace.norm_sq_eq x.snd, Fin.sum_univ_succ, ← add_assoc]
    rfl

/-- **The degree of a join with power maps.** For a radial map `f` of a space `E` which is `0` or
has real dimension at least `2`, the degree of `f ⊕ pows t` is the degree of `f` times the product
of the `tᵢ`. -/
theorem degree_prod_pows (h : finrank ℝ E ≠ 1) (f : RadialMap E E) {n : ℕ} (t : Fin n → ℤ) :
    (f.prod (pows t)).degree = f.degree * ∏ i, t i := by
  induction n generalizing E with
  | zero =>
    let e : E ≃ₗᵢ[ℝ] WithLp 2 (E × EuclideanSpace ℂ (Fin 0)) :=
      { toFun := fun x ↦ WithLp.toLp 2 (x, 0)
        invFun := fun x ↦ x.fst
        map_add' := fun x y ↦ congrArg (fun z ↦ WithLp.toLp 2 (x + y, z)) (Subsingleton.elim _ _)
        map_smul' := fun c x ↦ congrArg (fun z ↦ WithLp.toLp 2 (c • x, z)) (Subsingleton.elim _ _)
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ congrArg (fun z ↦ WithLp.toLp 2 (x.fst, z)) (Subsingleton.elim _ _)
        norm_map' := fun x ↦ by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
          refine (WithLp.prod_norm_sq_eq_of_L2 _).trans ?_
          change ‖x‖ ^ 2 + ‖(0 : EuclideanSpace ℂ (Fin 0))‖ ^ 2 = _
          simp }
    rw [degree_conj e f _ fun x ↦
      congrArg (fun z ↦ WithLp.toLp 2 (f x, z)) (Subsingleton.elim _ _)]
    simp
  | succ n ih =>
    have h2 : finrank ℝ (WithLp 2 (E × ℂ)) ≠ 1 := by
      rw [(WithLp.linearEquiv 2 ℝ (E × ℂ)).finrank_eq, finrank_prod, Complex.finrank_real_complex]
      omega
    have h0 : (f.prod (pow (t 0))).degree = f.degree * t 0 := by
      rcases subsingleton_or_nontrivial E with hE | hE
      · rw [degree_prod_of_subsingleton, degree_of_subsingleton f, one_mul, degree_pow]
      · have := finrank_pos (R := ℝ) (M := E)
        rw [degree_prod (by omega) Complex.finrank_real_complex.ge, degree_pow]
    rw [Fin.prod_univ_succ, ← mul_assoc, ← h0, ← ih h2 (f.prod (pow (t 0))) fun i ↦ t i.succ]
    exact (degree_conj (consIsometry E n) _ _ fun x ↦ rfl).symm

end Pow

end RadialMap

end TopComb
