module

public import TopComb.ChernClasses.Twist

/-!
# The Chern classes of the conjugate bundle

Let `E` and `F` be complex vector bundles of rank `r` over `X`, given as families of projections. A
*conjugation* `Conjugation E F` is a continuous family of injective conjugate linear maps
`E_x → F_x`. It identifies `F` with the conjugate bundle of `E`.

* `Conjugation.evenChern_eq`, `Conjugation.chernClass_eq`: `c_i(F) = (-1)^i c_i(E)`;
* `conjugate J`: the conjugate bundle of `E ⊆ X × V`, for a conjugate linear isometry `J : V → W`,
  with  `HasRank.chernClass_conjugate`;
* `Conjugation.two_smul_chernClass`: if `E` has a conjugation onto itself, for example if `E` is the
  complexification of a real vector bundle, then `2 c_i(E) = 0` for odd `i`; the classes `c_i(E)`
  with rational coefficients vanish for odd `i` (`Conjugation.chernClass_eq_zero`).

The map `P(E) → P(F)` pulls the class `x` back to `-x`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module Polynomial Topology
open scoped ComplexConjugate InnerProductSpace

namespace TopComb

/-- The polynomials `T^r + (terms of degree < r)` are preserved by `p ↦ (-1)^r p(-T)`. -/
theorem IsMonicOfRank.comp_neg_X {R : Type*} [CommRing R] {r : ℕ} {p : R[X]}
    (hp : IsMonicOfRank r p) : IsMonicOfRank r ((-1) ^ r * p.comp (-Polynomial.X)) := by
  have h : (-1) ^ r * p.comp (-Polynomial.X) - Polynomial.X ^ r =
      C ((-1) ^ r) * (p - Polynomial.X ^ r).comp (-Polynomial.X) := by
    rw [sub_comp, X_pow_comp, C_pow, C_neg, C_1, mul_sub, ← mul_pow, neg_one_mul, neg_neg]
  rw [IsMonicOfRank, h, ← smul_eq_C_mul]
  exact (degree_smul_le _ _).trans_lt (degree_comp_neg_X.trans_lt hp)

/-- The coefficients of `p(-T)`. -/
theorem coeff_comp_neg_X {R : Type*} [CommRing R] (p : R[X]) (k : ℕ) :
    (p.comp (-Polynomial.X)).coeff k = (-1) ^ k * p.coeff k := by
  rw [show (-Polynomial.X : R[X]) = C (-1) * Polynomial.X by rw [C_neg, C_1, neg_one_mul],
    comp_C_mul_X_coeff, mul_comm]

namespace ComplexProjectionBundle

variable {X V W : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **A conjugation**: a continuous family of injective conjugate linear maps `E_x → F_x`. For
bundles of the same rank it identifies `F` with the conjugate bundle of `E`. -/
structure Conjugation (E : ComplexProjectionBundle X V) (F : ComplexProjectionBundle X W) where
  /-- The conjugate linear map over a point. -/
  op : X → V →ₗ⋆[ℂ] W
  /-- The family is continuous. -/
  continuous_op : Continuous fun z : X × V ↦ op z.1 z.2
  /-- The maps preserve the fibres. -/
  mem : ∀ x, ∀ v ∈ E.fiber x, op x v ∈ F.fiber x
  /-- The maps are injective on the fibres. -/
  inj : ∀ x, ∀ v ∈ E.fiber x, op x v = 0 → v = 0

namespace Conjugation

variable {E : ComplexProjectionBundle X V} {F : ComplexProjectionBundle X W} (φ : Conjugation E F)

theorem op_vec_ne_zero (z : E.Sph) : φ.op z.pt z.vec ≠ 0 := fun h ↦
  z.vec_ne_zero (φ.inj _ _ z.vec_mem h)

/-- The map of the unit sphere bundles, `(x, v) ↦ (x, φ v / ‖φ v‖)`. -/
def sphMap : C(E.Sph, F.Sph) where
  toFun z := .of z.pt (unitVector (φ.op z.pt z.vec))
    ((F.fiber _).smul_mem _ (φ.mem _ _ z.vec_mem)) (norm_unitVec (φ.op_vec_ne_zero z))
  continuous_toFun := Sph.continuous_iff.2 ⟨Sph.continuous_pt,
    continuous_unitVec (φ.continuous_op.comp (Sph.continuous_pt.prodMk Sph.continuous_vec))
      φ.op_vec_ne_zero⟩

theorem sphMap_smul (a : Circle) (z : E.Sph) : φ.sphMap (a • z) = a⁻¹ • φ.sphMap z := by
  refine Sph.ext rfl (Eq.trans (congrArg unitVector ?_) (unitVec_circle_smul a⁻¹ _))
  rw [Circle.coe_inv_eq_conj]
  exact (φ.op z.pt).map_smulₛₗ (a : ℂ) z.vec

/-- The map `P(E) → P(F)` of the projective bundles. -/
def projMap : C(E.Projective, F.Projective) :=
  E.isOrbitMap_line.lift (F.line.comp φ.sphMap) fun a z ↦
    (congrArg F.line (φ.sphMap_smul a z)).trans (F.isOrbitMap_line.map_smul _ _)

theorem projMap_line (z : E.Sph) : φ.projMap (E.line z) = F.line (φ.sphMap z) :=
  E.isOrbitMap_line.lift_apply _ _ z

theorem toBase_projMap : F.toBase.comp φ.projMap = E.toBase := by
  ext y
  obtain ⟨z, rfl⟩ := E.isOrbitMap_line.surjective y
  refine (congrArg F.toBase (φ.projMap_line z)).trans ((F.toBase_line _).trans ?_)
  exact (E.toBase_line z).symm

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (K : Type) [CommRing K]

/-- The map `P(E) → P(F)` pulls the class `x` back to `-x`. -/
theorem cohomologyMap_projMap :
    cohomologyMap (TopCat.ofHom φ.projMap) 2 (F.taut K) = -E.taut K :=
  cohomologyMap_orbitClass_inv K E.isOrbitMap_line _ E.toJoin_smul F.isOrbitMap_line _
    F.toJoin_smul φ.sphMap φ.projMap φ.projMap_line φ.sphMap_smul

variable {r : ℕ} (hr : E.HasRank r) (hF : F.HasRank r)

include φ in
/-- **The Chern polynomials of conjugate bundles**: `C_E(T) = (-1)^r C_F(-T)`. -/
theorem chernPoly_eq :
    hr.chernPoly K = (-1) ^ r * (hF.chernPoly K).comp (-Polynomial.X) := by
  let s := TopCat.ofHom φ.projMap
  have h₁ : (evenMap (K := K) s).toRingHom.comp (F.evenBase K) = E.evenBase K := by
    refine RingHom.ext fun a ↦ ?_
    refine (evenMap_comp s (TopCat.ofHom F.toBase) a).symm.trans ?_
    exact congrArg (fun f ↦ evenMap (TopCat.ofHom f) a) φ.toBase_projMap
  have h₂ : (evenMap (K := K) s).toRingHom (F.evenTaut K) = -E.evenTaut K :=
    (evenMap_evenClass s even_two _).trans ((congrArg _ (φ.cohomologyMap_projMap K)).trans
      (map_neg _ _))
  refine (hr.eq_chernPoly (hF.isMonicOfRank_chernPoly K).comp_neg_X ?_).symm
  rw [eval₂_mul, eval₂_comp, eval₂_neg, eval₂_X, ← h₂, ← h₁, ← hom_eval₂]
  exact (congrArg _ ((congrArg _ (hF.eval_chernPoly K)).trans (map_zero _))).trans (mul_zero _)

include φ in
/-- **The Chern classes of the conjugate bundle** in the even cohomology. -/
theorem evenChern_eq (i : ℕ) : hF.evenChern K i = (-1) ^ i * hr.evenChern K i := by
  rcases lt_or_ge r i with hi | hi
  · rw [hF.evenChern_of_lt K hi, hr.evenChern_of_lt K hi, mul_zero]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    have h : (-1 : (EvenCohomology K (TopCat.of X))[X]) ^ (i + j) = C ((-1) ^ (i + j)) := by
      rw [C_pow, C_neg, C_1]
    rw [← hr.coeff_chernPoly K hi, φ.chernPoly_eq K hr hF, h, coeff_C_mul, coeff_comp_neg_X,
      hF.coeff_chernPoly K hi, Nat.add_sub_cancel_left, ← mul_assoc, ← mul_assoc, ← pow_add,
      ← pow_add, show i + (i + j) + j = 2 * (i + j) by ring, pow_mul, neg_one_sq, one_pow, one_mul]

include φ in
/-- **The Chern classes of the conjugate bundle** are `c_i(F) = (-1)^i c_i(E)`. -/
theorem chernClass_eq (i : ℕ) :
    hF.chernClass K i = (-1 : ℤ) ^ i • hr.chernClass K i := by
  refine evenClass_injective (even_two_mul i) ((φ.evenChern_eq K hr hF i).trans ?_)
  rcases Nat.even_or_odd i with hi | hi
  · rw [hi.neg_one_pow, hi.neg_one_pow, one_mul, one_smul]
    rfl
  · rw [hi.neg_one_pow, hi.neg_one_pow, neg_one_mul, neg_one_smul, map_neg]
    rfl

/-- **Bundles with a conjugation onto themselves**, for example complexifications of real vector
bundles: `2 c_i(E) = 0` for odd `i`. -/
theorem two_smul_chernClass (ψ : Conjugation E E) {i : ℕ} (hi : Odd i) :
    (2 : ℤ) • hr.chernClass K i = 0 := by
  have h := ψ.chernClass_eq K hr hr i
  rw [hi.neg_one_pow, neg_one_smul] at h
  rw [two_smul]
  exact add_eq_zero_iff_eq_neg.2 h

/-- If two is invertible in `K`, the classes `c_i(E)`, `i` odd, of a bundle with a conjugation onto
itself vanish. -/
theorem chernClass_eq_zero (ψ : Conjugation E E) (h2 : IsUnit (2 : K)) {i : ℕ} (hi : Odd i) :
    hr.chernClass K i = 0 := by
  have h := ψ.two_smul_chernClass K hr hi
  rw [two_smul, ← two_smul K] at h
  exact h2.smul_eq_zero.1 h

end Conjugation

/-! ### The conjugate bundle -/

section Conj

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
   (E : ComplexProjectionBundle X V) (J : V ≃ₗᵢ⋆[ℂ] W)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- A conjugate linear isometry conjugates the inner product. -/
theorem inner_conjIsometry (v w : V) : ⟪J v, J w⟫_ℂ = ⟪w, v⟫_ℂ := by
  have h₁ : ‖J v + J w‖ = ‖w + v‖ := by rw [← map_add, J.norm_map, add_comm]
  have h₂ : ‖J v - J w‖ = ‖w - v‖ := by rw [← map_sub, J.norm_map, norm_sub_rev]
  have hI (u : V) : J (Complex.I • u) = -(Complex.I • J u) := by
    rw [J.map_smulₛₗ, Complex.conj_I, neg_smul]
  have h₃ : ‖J v - Complex.I • J w‖ = ‖w - Complex.I • v‖ := by
    rw [show J v - Complex.I • J w = J (Complex.I • (w - Complex.I • v)) by
      simp [smul_smul, sub_eq_add_neg, add_comm, hI], J.norm_map, norm_smul, Complex.norm_I,
      one_mul]
  have h₄ : ‖J v + Complex.I • J w‖ = ‖w + Complex.I • v‖ := by
    rw [show J v + Complex.I • J w = J (-Complex.I • (w + Complex.I • v)) by
      simp [smul_smul, add_comm, hI], J.norm_map, norm_smul, norm_neg, Complex.norm_I, one_mul]
  rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
  simp only [RCLike.I_to_complex, h₁, h₂, h₃, h₄]

/-- **The conjugate bundle** of `E ⊆ X × V`, for a conjugate linear isometry `J : V → W`: the
fibres are `J(E_x)`. -/
def conjugate : ComplexProjectionBundle X W where
  pr := ⟨fun x ↦ LinearMap.toContinuousLinearMap (𝕜 := ℂ)
    { toFun := fun w ↦ J (E.pr x (J.symm w))
      map_add' := fun v w ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun c w ↦ by
        rw [map_smulₛₗ, map_smul, map_smulₛₗ, RingHom.id_apply]
        exact congrArg (· • _) (Complex.conj_conj c) },
    continuous_clm_apply.2 fun w ↦
      J.continuous.comp (E.pr.continuous.clm_apply continuous_const)⟩
  idem x w := by
    change J (E.pr x (J.symm (J (E.pr x (J.symm w))))) = _
    rw [J.symm_apply_apply, E.idem]
    rfl
  symm x v w := by
    change ⟪J (E.pr x (J.symm v)), w⟫_ℂ = ⟪v, J (E.pr x (J.symm w))⟫_ℂ
    rw [← J.apply_symm_apply w, ← J.apply_symm_apply v, inner_conjIsometry, inner_conjIsometry,
      J.symm_apply_apply, J.symm_apply_apply, E.symm]

/-- The conjugation `J : E → conj E`. -/
def conjugation : Conjugation E (E.conjugate J) where
  op _ := J.toLinearEquiv.toLinearMap
  continuous_op := J.continuous.comp continuous_snd
  mem x v hv := (mem_fiber _).2 (by
    change J (E.pr x (J.symm (J v))) = J v
    rw [J.symm_apply_apply, E.mem_fiber.1 hv])
  inj _ v _ h := J.map_eq_zero_iff.1 h

variable {E} in
omit [FiniteDimensional ℂ V] in
theorem HasRank.conjugate {r : ℕ} (hr : E.HasRank r) : (E.conjugate J).HasRank r := fun x ↦ by
  have h (w : W) : w ∈ (E.conjugate J).fiber x ↔ J.symm w ∈ E.fiber x := by
    rw [mem_fiber, mem_fiber, ← J.injective.eq_iff, J.apply_symm_apply]
    rfl
  let j : E.fiber x ≃+ (E.conjugate J).fiber x :=
    { toFun := fun v ↦ ⟨J v, (h _).2 ((J.symm_apply_apply v.1).symm ▸ v.2)⟩
      invFun := fun w ↦ ⟨J.symm w, (h _).1 w.2⟩
      left_inv := fun v ↦ Subtype.ext (J.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (J.apply_symm_apply w.1)
      map_add' := fun v w ↦ Subtype.ext (map_add J v.1 w.1) }
  have h' := rank_eq_of_equiv_equiv (starRingEnd ℂ) j (starRingAut (R := ℂ)).bijective
    fun c v ↦ Subtype.ext (J.map_smulₛₗ c v.1)
  exact (congrArg Cardinal.toNat h').symm.trans (hr x)

variable {E} in
/-- **The Chern classes of the conjugate bundle**: `c_i(conj E) = (-1)^i c_i(E)`. -/
theorem HasRank.chernClass_conjugate {r : ℕ} (hr : E.HasRank r) (K : Type) [CommRing K] (i : ℕ) :
    (hr.conjugate J).chernClass K i = (-1 : ℤ) ^ i • hr.chernClass K i :=
  (E.conjugation J).chernClass_eq K hr (hr.conjugate J) i

end Conj

end ComplexProjectionBundle

end TopComb
