module

public import TopComb.KTheory.StructuredIndex.CliffordModules
public import TopComb.KTheory.StructuredIndex.TrivialActionFamilies
public import TopComb.KTheory.StructuredIndex.PoleSpheres

/-!
# The symmetric families of the Clifford modules

Let `C(t, x)` be the operators of a Clifford module of rank `2k`. The idempotents
`(1 + C(t, x)) / 2` for the points `(t, x)` of the unit sphere of `ℝ × ℂ²ᵏ` form a symmetric family
over the one-point compactification of `ℂ²ᵏ`, for each action of the group of order two by signs on
pairs of coordinates (`TopComb.CliffordModule.family`).

For the action by signs on all coordinates, the coefficient of the Bott class has the character `-1`
at the involution (`TopComb.CliffordModule.character_family`). The character at the neutral element
does not depend on the action. Hence the character at the involution is odd for each action
(`TopComb.CliffordModule.exists_odd_character`).

`TopComb.exists_four_mul_character` is the divisibility for the equivariant maps between the spheres
that follows from these families.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Module
open scoped Classical OnePoint ComplexConjugate

namespace TopComb

open EquivariantThom BurnsideRing EquivariantStable ExteriorCharacters PoleSphere

namespace SignedSpace

variable {a n : ℕ}

instance : ProperSpace (SignedSpace a n) := FiniteDimensional.proper ℂ _

/-- The point of the unit sphere of `ℝ × ℂⁿ` that corresponds to a point of the one-point
compactification of `ℂⁿ`. -/
def unitVec (y : OnePoint (SignedSpace a n)) : ℝ × SignedSpace a n :=
  (radius (onePointHomeomorph (SignedSpace a n) y).coords)⁻¹ •
    (onePointHomeomorph (SignedSpace a n) y).coords

theorem radius_pos {V : Type*} [NormedAddCommGroup V] {p : ℝ × V} (hp : p ≠ 0) : 0 < radius p := by
  refine Real.sqrt_pos.2 ?_
  by_cases h : p.1 = 0
  · have h' : p.2 ≠ 0 := fun h' ↦ hp (Prod.ext h h')
    have := norm_pos_iff.2 h'
    positivity
  · positivity

theorem unitVec_sq (y : OnePoint (SignedSpace a n)) :
    (unitVec y).1 ^ 2 + ‖(unitVec y).2‖ ^ 2 = 1 := by
  have h := radius_pos (onePointHomeomorph (SignedSpace a n) y).coords_ne_zero
  have h1 : radius (unitVec y) = 1 := by
    rw [unitVec, radius_smul (inv_nonneg.2 h.le), inv_mul_cancel₀ h.ne']
  exact (Real.sqrt_eq_one).1 h1

theorem continuous_unitVec : Continuous (unitVec : OnePoint (SignedSpace a n) → _) := by
  have h : Continuous fun y : OnePoint (SignedSpace a n) ↦
      (onePointHomeomorph (SignedSpace a n) y).coords :=
    continuous_coords.comp (onePointHomeomorph (SignedSpace a n)).continuous
  exact ((continuous_radius.comp h).inv₀ fun y ↦ (radius_pos (coords_ne_zero _)).ne').smul h

theorem unitVec_coe (v : SignedSpace a n) :
    unitVec (v : OnePoint (SignedSpace a n)) = (‖v‖ ^ 2 + 1)⁻¹ • stereoVec v := by
  have h : ‖stereoVec v‖ ≠ 0 := norm_ne_zero_iff.2 (stereoVec_ne_zero v)
  have h1 : (onePointHomeomorph (SignedSpace a n) (v : OnePoint (SignedSpace a n))).coords =
      ‖stereoVec v‖⁻¹ • stereoVec v := coords_normalize (stereoVec_ne_zero v)
  rw [unitVec, h1, radius_smul (inv_nonneg.2 (norm_nonneg _)), radius_stereoVec, smul_smul,
    mul_inv, inv_inv, mul_right_comm, mul_inv_cancel₀ h, one_mul]

theorem unitVec_infty : unitVec (∞ : OnePoint (SignedSpace a n)) = (1, 0) := by
  rw [unitVec, onePointHomeomorph_infty, coords_plusPole]
  simp [radius]

theorem unitVec_zero : unitVec ((0 : SignedSpace a n) : OnePoint (SignedSpace a n)) = (-1, 0) := by
  rw [unitVec, onePointHomeomorph_zero, coords_minusPole]
  simp [radius]

theorem unitVec_smul (g : TwoGroup) (y : OnePoint (SignedSpace a n)) :
    unitVec (g • y) = ((unitVec y).1, g • (unitVec y).2) := by
  induction y using OnePoint.rec with
  | infty =>
    refine Eq.trans (b := unitVec (∞ : OnePoint (SignedSpace a n))) rfl ?_
    rw [unitVec_infty, smul_zero]
  | coe v =>
    refine Eq.trans (b := unitVec ((g • v : SignedSpace a n) : OnePoint (SignedSpace a n))) rfl ?_
    have h : ‖g • v‖ = ‖v‖ := by
      simpa only [smul_zero, dist_zero_right] using dist_smul g v 0
    rw [unitVec_coe, unitVec_coe, stereoVec, h]
    refine Prod.ext rfl ?_
    change (‖v‖ ^ 2 + 1)⁻¹ • (2 : ℝ) • g • v = g • (‖v‖ ^ 2 + 1)⁻¹ • (2 : ℝ) • v
    refine ext fun i ↦ ?_
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), coord_twoGroup_smul, coord_smul]
    ring

/-- The coordinates of a vector, extended by zero. -/
def full (v : SignedSpace a n) (i : ℕ) : ℂ := if h : i < n then v.coord ⟨i, h⟩ else 0

theorem full_smul (g : TwoGroup) (v : SignedSpace a n) :
    full (g • v) = fun i ↦ ((coordSign a g i : ℤ) : ℂ) * full v i := by
  funext i
  unfold full
  split_ifs
  · rfl
  · rw [mul_zero]

theorem full_zero : full (0 : SignedSpace a n) = 0 := by
  funext i
  unfold full
  split_ifs <;> rfl

theorem continuous_full : Continuous (full : SignedSpace a n → ℕ → ℂ) := by
  refine continuous_pi fun i ↦ ?_
  unfold full
  split_ifs
  · exact (continuous_apply _).comp (PiLp.continuous_ofLp 2 fun _ : Fin n ↦ ℂ)
  · exact continuous_const

theorem sum_normSq_full (v : SignedSpace a n) :
    ∑ i ∈ Finset.range n, Complex.normSq (full v i) = ‖v‖ ^ 2 := by
  rw [Finset.sum_range, norm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.normSq_eq_norm_sq, full, dite_eq_left i.2]

end SignedSpace

open SignedSpace

namespace CliffordModule

variable {k : ℕ} {ε : ℂ} (M : CliffordModule k ε) {a : ℕ}

/-- The operator of the Clifford module at a point of the sphere. -/
def sphereOp (y : OnePoint (SignedSpace a (2 * k))) : M.space →ₗ[ℂ] M.space :=
  M.op (unitVec y).1 (full (unitVec y).2)

theorem sphereOp_sphereOp (y : OnePoint (SignedSpace a (2 * k))) (v : M.space) :
    M.sphereOp y (M.sphereOp y v) = v := by
  rw [sphereOp, M.op_op, sum_normSq_full, unitVec_sq, Complex.ofReal_one, one_smul]

/-- The idempotent `(1 + C) / 2`. -/
def sphereIdem (y : OnePoint (SignedSpace a (2 * k))) : M.space →L[ℂ] M.space :=
  LinearMap.toContinuousLinearMap ((2 : ℂ)⁻¹ • (LinearMap.id + M.sphereOp y))

theorem sphereIdem_apply (y : OnePoint (SignedSpace a (2 * k))) (v : M.space) :
    M.sphereIdem y v = (2 : ℂ)⁻¹ • (v + M.sphereOp y v) := rfl

theorem continuous_struct : Continuous M.struct := by
  have : FiniteDimensional ℝ M.space := FiniteDimensional.complexToReal _
  let f : M.space →ₗ[ℝ] M.space :=
    { toFun := M.struct
      map_add' := map_add _
      map_smul' r v := by
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smulₛₗ,
          RCLike.real_smul_eq_coe_smul (K := ℂ)]
        exact congrArg (· • M.struct v) (Complex.conj_ofReal r) }
  exact f.continuous_of_finiteDimensional

theorem coordSign_pairs (ha : Even a) (g : TwoGroup) (j : ℕ) :
    coordSign a g (2 * j + 1) = coordSign a g (2 * j) := by
  obtain ⟨b, rfl⟩ := ha
  unfold coordSign
  split_ifs <;> first | rfl | omega

/-- **The symmetric family of a Clifford module**, for the action by signs on the coordinates with
the numbers `i ≥ a`, where `a` is even. -/
def family (ha : Even a) : SymmetricFamily (OnePoint (SignedSpace a (2 * k))) ε where
  space := M.space
  invol := LinearMap.toContinuousLinearMap (M.invol (coordSign a TwoGroup.gen))
  struct := ⟨M.struct, M.continuous_struct⟩
  idem := M.sphereIdem
  invol_invol := M.invol_invol _
  struct_struct := M.struct_struct
  struct_invol := M.struct_invol _
  continuous_idem := by
    refine continuous_clm_apply.2 fun v ↦ ?_
    have h := (M.continuous_op v).comp ((continuous_fst.comp continuous_unitVec).prodMk
      (continuous_full.comp (continuous_snd.comp (continuous_unitVec (a := a) (n := 2 * k)))))
    exact (continuous_const.add h).const_smul _
  idem_idem y v := by
    rw [sphereIdem_apply, sphereIdem_apply, map_smul, map_add, sphereOp_sphereOp]
    module
  idem_gen_smul y v := by
    have h := M.op_invol _ (coordSign_pairs ha TwoGroup.gen) (unitVec y).1 (full (unitVec y).2) v
    rw [← full_smul] at h
    change (2 : ℂ)⁻¹ • (_ + M.op (unitVec (TwoGroup.gen • y)).1
      (full (unitVec (TwoGroup.gen • y)).2) (M.invol _ v)) =
        M.invol _ ((2 : ℂ)⁻¹ • (v + M.op (unitVec y).1 (full (unitVec y).2) v))
    rw [unitVec_smul, h, map_smul, map_add]
    rfl
  struct_idem y v := by
    have h : conj (2 : ℂ) = 2 := map_ofNat _ 2
    change M.struct ((2 : ℂ)⁻¹ • (v + M.op _ _ v)) =
      (2 : ℂ)⁻¹ • (M.struct v + M.op _ _ (M.struct v))
    rw [map_smulₛₗ, map_add, M.struct_op, map_inv₀, h]

/-- For the action by signs on all coordinates, the coefficient of the family has the character `-1`
at the involution. -/
theorem character_family : atElement ℂ TwoGroup.gen (bottCoeff (SplitK0.of
    (M.family (a := 0) Even.zero).bundle :
      ContinuousK TwoGroup (OnePoint (SignedSpace 0 (2 * k))))) = -1 := by
  let A := M.family (a := 0) Even.zero
  let γ := M.invol (coordSign 0 TwoGroup.gen)
  have hγ : (fun _ ↦ -1 : ℕ → ℤˣ) = coordSign 0 TwoGroup.gen := by
    funext i
    simp [coordSign, TwoGroup.sign_gen]
  have hγ2 (v) : γ (γ v) = v := M.invol_invol _ v
  have h' : TwoGroup.gen • (∞ : OnePoint (SignedSpace 0 (2 * k))) = ∞ := rfl
  have h := fixedCharacter_origin_sub TwoGroup.gen (smul_origin _) h'
    (SplitK0.of A.bundle : ContinuousK TwoGroup (OnePoint (SignedSpace 0 (2 * k))))
  rw [A.fixedCharacter_bundle, A.fixedCharacter_bundle, character_lambda_gen] at h
  have h1 (t : ℝ) (y : OnePoint (SignedSpace 0 (2 * k))) (hy : unitVec y = (t, 0)) :
      A.fixedTrace y = (2 : ℂ)⁻¹ * (LinearMap.trace ℂ M.space γ + t * 4 ^ k) := by
    have h2 : A.invol.toLinearMap ∘ₗ (A.idem y).toLinearMap =
        (2 : ℂ)⁻¹ • (γ + (t : ℂ) • LinearMap.id) := LinearMap.ext fun (v : M.space) ↦ by
      change γ ((2 : ℂ)⁻¹ • (v + M.op (unitVec y).1 (full (unitVec y).2) v)) = _
      rw [hy, full_zero, M.op_zero, hγ, map_smul, map_add]
      change (2 : ℂ)⁻¹ • (γ v + γ ((t : ℂ) • γ v)) = _
      rw [map_smul, hγ2]
      rfl
    have h3 : LinearMap.trace ℂ M.space ((2 : ℂ)⁻¹ • (γ + (t : ℂ) • LinearMap.id)) =
        (2 : ℂ)⁻¹ * (LinearMap.trace ℂ M.space γ + t * 4 ^ k) := by
      rw [map_smul, map_add, map_smul, LinearMap.trace_id, M.finrank_space, smul_eq_mul,
        smul_eq_mul]
      push_cast
      rfl
    exact (congrArg (LinearMap.trace ℂ M.space) h2).trans h3
  rw [h1 (-1) _ unitVec_zero, h1 1 _ unitVec_infty, pow_mul] at h
  have h3 : ((2 : ℂ) ^ 2) ^ k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ two_ne_zero)
  refine mul_right_cancel₀ h3 (h.symm.trans ?_)
  norm_num
  ring

/-- The identity of `ℂⁿ` from the trivial action to the action by signs. -/
def fromTrivial (a n : ℕ) : SignedSpace n n ≃ₗᵢ[ℂ] SignedSpace a n :=
  LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin n))

theorem fromTrivial_smul (a : ℕ) {n : ℕ} (g : TwoGroup) (v : SignedSpace n n) :
    fromTrivial a n (g • v) = (1 : TwoGroup →* TwoGroup) g • fromTrivial a n v := by
  rw [SignedSpace.smul_eq le_rfl, MonoidHom.one_apply, one_smul]

/-- The character of the coefficient at the neutral element does not depend on the action. -/
theorem character_one_family (ha : Even a) :
    atElement ℂ 1 (bottCoeff (SplitK0.of (M.family ha).bundle :
      ContinuousK TwoGroup (OnePoint (SignedSpace a (2 * k))))) =
    atElement ℂ 1 (bottCoeff (SplitK0.of (M.family (a := 0) Even.zero).bundle :
      ContinuousK TwoGroup (OnePoint (SignedSpace 0 (2 * k))))) := by
  let σ : Representation ℂ TwoGroup M.space := 1
  let e : OnePoint (SignedSpace (2 * k) (2 * k)) → M.space →L[ℂ] M.space := M.sphereIdem
  let T := M.family (a := 2 * k) (even_two_mul k)
  have hg (g : TwoGroup) (y) (v : M.space) : e (g • y) (σ g v) = σ g (e y v) := by
    rw [smul_onePoint_eq le_rfl]
    rfl
  have key (b : ℕ) (hb : Even b) : atElement ℂ 1 (bottCoeff (SplitK0.of (M.family hb).bundle :
      ContinuousK TwoGroup (OnePoint (SignedSpace b (2 * k))))) =
      atElement ℂ 1 (bottCoeff (SplitK0.of (opBundle σ e T.continuous_idem T.idem_idem hg) :
        ContinuousK TwoGroup (OnePoint (SignedSpace (2 * k) (2 * k))))) := by
    let f := isoSphereHom (φ := (1 : TwoGroup →* TwoGroup)) (fromTrivial b (2 * k))
      (fromTrivial_smul b)
    have hf : Continuous f := continuous_isoSphereMap (fromTrivial b (2 * k))
    have h := bottCoeff_resK (fromTrivial b (2 * k)) (fromTrivial_smul b)
      (SplitK0.of (M.family hb).bundle : ContinuousK TwoGroup (OnePoint (SignedSpace b (2 * k))))
    have h1 := congrArg (atElement ℂ 1) h
    rw [atElement_res, map_one] at h1
    refine h1.symm.trans (congrArg (fun ξ ↦ atElement ℂ 1 (bottCoeff ξ)) ?_)
    have he (y : OnePoint (SignedSpace (2 * k) (2 * k))) : (M.family hb).idem (f y) = e y := by
      induction y using OnePoint.rec with
      | infty => rfl
      | coe v => rfl
    refine (resK_opBundle (φ := (1 : TwoGroup →* TwoGroup)) (ρ := (M.family hb).rep) (σ := σ)
      (fun h v ↦ by rw [MonoidHom.one_apply, map_one]; rfl) f hf
      (hc := (M.family hb).continuous_idem) (hi := (M.family hb).idem_idem)
      (hg := (M.family hb).idem_smul) (hg' := fun g y v ↦ by
        rw [smul_onePoint_eq le_rfl]; rfl)).trans ?_
    exact of_opBundle_congr LinearMap.id LinearMap.id (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun y v ↦ DFunLike.congr_fun (he y) v) (fun y v ↦ (DFunLike.congr_fun (he y) v).symm)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  exact (key a ha).trans (key 0 Even.zero).symm

/-- **The coefficients of the families of the Clifford modules** have odd characters at the
involution. -/
theorem exists_odd_character (ha : Even a) : ∃ m : ℤ, Odd m ∧
    atElement ℂ TwoGroup.gen (bottCoeff (SplitK0.of (M.family ha).bundle :
      ContinuousK TwoGroup (OnePoint (SignedSpace a (2 * k))))) = m := by
  obtain ⟨p, q, h1, h2⟩ := TwoGroup.exists_characters (bottCoeff (SplitK0.of (M.family ha).bundle :
    ContinuousK TwoGroup (OnePoint (SignedSpace a (2 * k)))))
  obtain ⟨p', q', h1', h2'⟩ := TwoGroup.exists_characters (bottCoeff (SplitK0.of
    (M.family (a := 0) Even.zero).bundle :
      ContinuousK TwoGroup (OnePoint (SignedSpace 0 (2 * k)))))
  have h3 := M.character_one_family ha
  rw [h1, h1'] at h3
  rw [M.character_family] at h2'
  have h4 : p + q = p' + q' := by exact_mod_cast h3
  have h5 : -1 = p' - q' := by exact_mod_cast h2'
  exact ⟨p - q, ⟨q' - 1 - q, by omega⟩, by rw [h2]; push_cast; rfl⟩

end CliffordModule

/-! ### The degrees of equivariant maps -/

/-- **The quaternionic index of an equivariant map.** Let `f : S^V → S^W` be an equivariant map for
the sums `V` and `W` of `ℂ²` with the trivial action and of `m + 1` and `m` copies of `ℂ²` with the
involution `y ↦ -y`. If the element `a(f)` of the representation ring with `f^* b_W = a(f) b_V` has
the character `0` at the neutral element, then its character at the involution is divisible by
four. -/
theorem exists_four_mul_character (m : ℕ)
    (f : OnePoint (SignedSpace 2 (2 + 2 * (m + 1))) →[TwoGroup]
      OnePoint (SignedSpace 2 (2 * (m + 1)))) (hf : Continuous f)
    (h : atElement ℂ 1 (bottCoeff (pullContinuousK f hf
      (repBottK TwoGroup (SignedSpace 2 (2 * (m + 1)))))) = 0) :
    ∃ t : ℤ, atElement ℂ TwoGroup.gen (bottCoeff (pullContinuousK f hf
      (repBottK TwoGroup (SignedSpace 2 (2 * (m + 1)))))) = 4 * t := by
  let A := (CliffordModule.ofRank (m + 1)).family (a := 2) even_two
  obtain ⟨u, hu, hu'⟩ := (CliffordModule.ofRank (m + 1)).exists_odd_character (a := 2) even_two
  obtain ⟨δ, hδ⟩ := evenBott_signedSpace (m + 1) (A.pull f hf)
  have hp : (SplitK0.of (A.pull f hf).bundle :
      ContinuousK TwoGroup (OnePoint (SignedSpace 2 (2 + 2 * (m + 1))))) =
      pullContinuousK f hf (SplitK0.of A.bundle) :=
    (pull_opBundle A.rep A.idem _ _ _ f hf).symm
  rw [hp, bottCoeff_pull] at hδ
  generalize bottCoeff (pullContinuousK f hf
    (repBottK TwoGroup (SignedSpace 2 (2 * (m + 1))))) = a at h hδ ⊢
  obtain ⟨p, q, h1, h2⟩ := TwoGroup.exists_characters δ
  obtain ⟨p', q', -, h2'⟩ := TwoGroup.exists_characters a
  have h3 := congrArg (atElement ℂ 1) hδ
  have h4 := congrArg (atElement ℂ TwoGroup.gen) hδ
  rw [map_mul, map_mul, map_ofNat, h, mul_zero, h1] at h3
  rw [map_mul, map_mul, map_ofNat, hu', h2, h2'] at h4
  have h5 : 0 = 2 * (p + q) := by exact_mod_cast h3
  have h6 : u * (p' - q') = 2 * (p - q) := by exact_mod_cast h4
  have h7 : (4 : ℤ) ∣ u * (p' - q') := ⟨p, by omega⟩
  have h8 : IsCoprime (4 : ℤ) u := by
    obtain ⟨c, rfl⟩ := hu
    exact ⟨-(c ^ 2 + c), 2 * c + 1, by ring⟩
  obtain ⟨t, ht⟩ := h8.dvd_of_dvd_mul_left h7
  exact ⟨t, by rw [h2']; exact_mod_cast ht⟩

end TopComb
