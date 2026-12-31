module

public import TopComb.KTheory.StructuredIndex.SignedSpaces

/-!
# Symmetric families over spaces with trivial action

Let `A` be a symmetric family over a space on which the group of order two acts trivially. The
involution commutes with the idempotents, and the class of `A` is `[A₊] + σ [A₋]` for symmetric
families `A₊` and `A₋` of the same type with the identity as the involution
(`TopComb.SymmetricFamily.of_bundle_eq_add`).

Let the action on `ℂⁿ` be trivial. A symmetric family `e` over `Sⁿ` with the identity as the
involution defines the symmetric family `e(y) ⊕ e(-y)` over the sphere of `ℂⁿ` with the action by
signs, where the involution exchanges the summands (`TopComb.SymmetricFamily.double`). Hence the
divisibility of the coefficients for the action by signs implies the divisibility for the trivial
action (`TopComb.EvenBott.trivial_action`).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Module
open scoped Classical OnePoint ComplexConjugate

namespace TopComb

open EquivariantThom BurnsideRing EquivariantStable ExteriorCharacters

namespace SymmetricFamily

section Parts

variable {X : Type*} [TopologicalSpace X] [MulAction TwoGroup X] {ε : ℂ}
  (A : SymmetricFamily X ε) (hX : ∀ x : X, TwoGroup.gen • x = x)

/-- The idempotent `(1 + s γ) / 2` for a sign `s`. -/
def signProj (s : ℤˣ) : A.space →L[ℂ] A.space :=
  (2 : ℂ)⁻¹ • (.id ℂ A.space + ((s : ℤ) : ℂ) • A.invol)

theorem signProj_apply (s : ℤˣ) (v : A.space) :
    A.signProj s v = (2 : ℂ)⁻¹ • (v + ((s : ℤ) : ℂ) • A.invol v) := rfl

theorem signProj_invol (s : ℤˣ) (v : A.space) :
    A.signProj s (A.invol v) = ((s : ℤ) : ℂ) • A.signProj s v := by
  rw [signProj_apply, signProj_apply, invol_invol]
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp [add_comm]
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    module

theorem invol_signProj (s : ℤˣ) (v : A.space) :
    A.invol (A.signProj s v) = ((s : ℤ) : ℂ) • A.signProj s v := by
  rw [← signProj_invol, signProj_apply, signProj_apply, map_smul, map_add, map_smul]

theorem signProj_signProj (s : ℤˣ) (v : A.space) :
    A.signProj s (A.signProj s v) = A.signProj s v := by
  conv_lhs => rw [signProj_apply, invol_signProj, smul_smul]
  have h : ((s : ℤ) : ℂ) * ((s : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  rw [h]
  module

theorem signProj_neg (s : ℤˣ) (v : A.space) : A.signProj s (A.signProj (-s) v) = 0 := by
  conv_lhs => rw [signProj_apply, invol_signProj, smul_smul]
  have h : ((s : ℤ) : ℂ) * (((-s : ℤˣ) : ℤ) : ℂ) = -1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  rw [h, neg_one_smul, add_neg_cancel, smul_zero]

theorem signProj_add (v : A.space) : A.signProj 1 v + A.signProj (-1) v = v := by
  simp only [signProj_apply, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  module

theorem struct_signProj (s : ℤˣ) (v : A.space) :
    A.struct (A.signProj s v) = A.signProj s (A.struct v) := by
  rw [signProj_apply, signProj_apply, map_smulₛₗ, map_add, map_smulₛₗ, struct_invol]
  have h : conj (2 : ℂ) = 2 := map_ofNat _ 2
  simp [h]

include hX in
theorem signProj_idem (s : ℤˣ) (x : X) (v : A.space) :
    A.signProj s (A.idem x v) = A.idem x (A.signProj s v) := by
  have h := A.idem_gen_smul x v
  rw [hX] at h
  rw [signProj_apply, signProj_apply, map_smul, map_add, map_smul, h]

/-- The part of a symmetric family over a space with trivial action on which the involution is the
sign `s`, with the identity as the involution. -/
def signPart (s : ℤˣ) : SymmetricFamily X ε where
  space := A.space
  invol := .id ℂ A.space
  struct := A.struct
  idem x := (A.idem x).comp (A.signProj s)
  invol_invol _ := rfl
  struct_struct := A.struct_struct
  struct_invol _ := rfl
  continuous_idem := A.continuous_idem.clm_comp continuous_const
  idem_idem x v := by
    change A.idem x (A.signProj s (A.idem x (A.signProj s v))) = A.idem x (A.signProj s v)
    rw [A.signProj_idem hX, A.idem_idem, A.signProj_signProj]
  idem_gen_smul x v := by rw [hX]; rfl
  struct_idem x v := by
    change A.struct (A.idem x (A.signProj s v)) = A.idem x (A.signProj s (A.struct v))
    rw [struct_idem, struct_signProj]

theorem signPart_invol (s : ℤˣ) (v : (A.signPart hX s).space) : (A.signPart hX s).invol v = v := rfl

theorem rep_of_invol (h : ∀ v, A.invol v = v) (g : TwoGroup) (v : A.space) : A.rep g v = v := by
  rcases g.eq_one_or with rfl | rfl
  · rw [map_one]
    rfl
  · rw [rep_gen, h]

theorem of_bundle_eq_add : (SplitK0.of A.bundle : ContinuousK TwoGroup X) =
    SplitK0.of (A.signPart hX 1).bundle +
      TwoGroup.signClass • (SplitK0.of (A.signPart hX (-1)).bundle : ContinuousK TwoGroup X) := by
  let e (s : ℤˣ) (x : X) : A.space →L[ℂ] A.space := (A.signPart hX s).idem x
  have he (s : ℤˣ) (x v) : e s x v = A.idem x (A.signProj s v) := rfl
  have hg (s : ℤˣ) (g : TwoGroup) (x : X) (v : A.space) :
      e s (g • x) (A.rep g v) = A.rep g (e s x v) := by
    rw [he, he, ← A.idem_smul]
    congr 1
    rcases g.eq_one_or with rfl | rfl
    · rw [map_one]
      rfl
    · rw [rep_gen, rep_gen, signProj_invol, invol_signProj]
  let P := A.signPart hX 1
  let N := A.signPart hX (-1)
  have hP (g : TwoGroup) (v : A.space) : P.rep g v = v := P.rep_of_invol (fun _ ↦ rfl) g v
  have hN (g : TwoGroup) (v : A.space) : N.rep g v = v := N.rep_of_invol (fun _ ↦ rfl) g v
  have hN' (g : TwoGroup) (v : A.space) : charTwist TwoGroup.signChar N.rep g v =
      TwoGroup.signChar g • v := congrArg (TwoGroup.signChar g • ·) (hN g v)
  have h1 (s : ℤˣ) (g : TwoGroup) (v : A.space) : A.signProj s (A.rep g v) =
      (if g = 1 then (1 : ℂ) else ((s : ℤ) : ℂ)) • A.signProj s v := by
    rcases g.eq_one_or with rfl | rfl
    · rw [map_one, ite_eq_left rfl, one_smul]
      rfl
    · rw [rep_gen, signProj_invol, ite_eq_right TwoGroup.gen_ne_one]
  have h1' (s : ℤˣ) (g : TwoGroup) (v : A.space) : A.rep g (A.signProj s v) =
      (if g = 1 then (1 : ℂ) else ((s : ℤ) : ℂ)) • A.signProj s v := by
    rcases g.eq_one_or with rfl | rfl
    · rw [map_one, ite_eq_left rfl, one_smul]
      rfl
    · rw [rep_gen, invol_signProj, ite_eq_right TwoGroup.gen_ne_one]
  have h2 (s : ℤˣ) (x : X) (v : A.space) : A.signProj s (e s x v) = e s x (A.signProj s v) :=
    A.signProj_idem hX s x _
  have h3 (s : ℤˣ) (x : X) (v : A.space) : A.signProj s (A.signProj s (e s x v)) = e s x v := by
    rw [signProj_signProj, h2, he, he, signProj_signProj]
  have h4 (g : TwoGroup) : (if g = 1 then (1 : ℂ) else (((1 : ℤˣ) : ℤ) : ℂ)) = 1 := by
    split_ifs <;> simp
  have h5 (g : TwoGroup) : (if g = 1 then (1 : ℂ) else (((-1 : ℤˣ) : ℤ) : ℂ)) =
      TwoGroup.signChar g := by
    rcases g.eq_one_or with rfl | rfl
    · rw [ite_eq_left rfl, map_one]
    · rw [ite_eq_right TwoGroup.gen_ne_one, TwoGroup.signChar_gen]
      simp
  have h6 : (SplitK0.of A.bundle : ContinuousK TwoGroup X) =
      SplitK0.of (opBundle A.rep (e 1) P.continuous_idem P.idem_idem (hg 1)) +
        SplitK0.of (opBundle A.rep (e (-1)) N.continuous_idem N.idem_idem (hg (-1))) := by
    refine of_opBundle_add A.rep _ _ _ _ _ _ _ _ _ _ _ _ (fun x v ↦ ?_) (fun x v ↦ ?_) fun x v ↦ ?_
    · rw [he, he, A.signProj_idem hX]
      have h := A.signProj_neg (-1) v
      rw [neg_neg] at h
      rw [h, map_zero, map_zero]
    · rw [he, he, A.signProj_idem hX, A.signProj_neg, map_zero, map_zero]
    · rw [he, he, ← map_add, signProj_add]
  rw [h6]
  congr 1
  · refine of_opBundle_congr (A.signProj 1).toLinearMap (A.signProj 1).toLinearMap (fun g v ↦ ?_)
      (fun g v ↦ ?_) (h2 1) (h2 1) (h3 1) (h3 1)
    · refine (h1 1 g v).trans ?_
      rw [h4, one_smul]
      exact (hP g _).symm
    · refine Eq.trans ?_ (h1' 1 g v).symm
      rw [h4, one_smul]
      exact congrArg (A.signProj 1) (hP g v)
  · refine Eq.trans ?_ (of_opBundle_twist TwoGroup.signChar (ρ := N.rep)
      (σ := charTwist TwoGroup.signChar N.rep) (fun _ _ ↦ rfl) (e := N.idem)
      (hc := N.continuous_idem) (hi := N.idem_idem) (hg := N.idem_smul) (hg' := fun g x v ↦ by
        refine (congrArg (N.idem (g • x)) (hN' g v)).trans ?_
        refine Eq.trans ?_ (hN' g (N.idem x v)).symm
        refine (map_smul (N.idem (g • x)) (TwoGroup.signChar g) v).trans ?_
        refine congrArg (TwoGroup.signChar g • ·) ?_
        exact (congrArg (N.idem (g • x)) (hN g v).symm).trans ((N.idem_smul g x v).trans
          (hN g _))))
    refine of_opBundle_congr (A.signProj (-1)).toLinearMap (A.signProj (-1)).toLinearMap
      (fun g v ↦ ?_) (fun g v ↦ ?_) (h2 (-1)) (h2 (-1)) (h3 (-1)) (h3 (-1))
    · refine (h1 (-1) g v).trans ?_
      rw [h5]
      exact (hN' g _).symm
    · refine Eq.trans ?_ (h1' (-1) g v).symm
      rw [h5]
      exact (congrArg (A.signProj (-1)) (hN' g v)).trans (map_smul (A.signProj (-1)) _ v)

end Parts

/-! ### The double -/

section Double

variable {n : ℕ} {ε : ℂ}

/-- The identity of `Sⁿ`, from the action by signs to the trivial action. -/
def forgetSign (n : ℕ) : OnePoint (SignedSpace 0 n) → OnePoint (SignedSpace n n) := fun x ↦ x

theorem continuous_forgetSign (n : ℕ) : Continuous (forgetSign n) := continuous_id

variable (A : SymmetricFamily (OnePoint (SignedSpace n n)) ε)

/-- The idempotents `e(y) ⊕ e(-y)`. -/
def doubleIdem (y : OnePoint (SignedSpace 0 n)) : (A.space × A.space) →L[ℂ] (A.space × A.space) :=
  (A.idem (forgetSign n y)).prodMap (A.idem (forgetSign n (TwoGroup.gen • y)))

theorem doubleIdem_apply (y : OnePoint (SignedSpace 0 n)) (v : A.space × A.space) :
    A.doubleIdem y v =
      (A.idem (forgetSign n y) v.1, A.idem (forgetSign n (TwoGroup.gen • y)) v.2) :=
  rfl

theorem gen_smul_gen_smul {X : Type*} [MulAction TwoGroup X] (y : X) :
    TwoGroup.gen • TwoGroup.gen • y = y := by
  rw [smul_smul, TwoGroup.gen_mul_gen, one_smul]

theorem continuous_gen_smul :
    Continuous fun y : OnePoint (SignedSpace 0 n) ↦ TwoGroup.gen • y := by
  have : ContinuousConstSMul TwoGroup (SignedSpace 0 n) := continuousConstSMul_rep
  have : ProperSpace (SignedSpace 0 n) := FiniteDimensional.proper ℂ _
  have := continuousConstSMul_onePoint (G := TwoGroup) (SignedSpace 0 n)
  exact continuous_const_smul _

/-- **The double of a symmetric family** over the sphere of `ℂⁿ` with the trivial action: the family
`e(y) ⊕ e(-y)` over the sphere of `ℂⁿ` with the action by signs. The involution exchanges the
summands. -/
def double : SymmetricFamily (OnePoint (SignedSpace 0 n)) ε where
  space := A.space × A.space
  invol := (ContinuousLinearMap.snd ℂ A.space A.space).prod (.fst ℂ A.space A.space)
  struct := { toFun v := (A.struct v.1, A.struct v.2)
              map_add' v w := Prod.ext (map_add _ _ _) (map_add _ _ _)
              map_smul' c v := Prod.ext (map_smulₛₗ _ _ _) (map_smulₛₗ _ _ _)
              cont := (A.struct.continuous.comp continuous_fst).prodMk
                (A.struct.continuous.comp continuous_snd) }
  idem := A.doubleIdem
  invol_invol _ := rfl
  struct_struct v := Prod.ext (A.struct_struct _) (A.struct_struct _)
  struct_invol _ := rfl
  continuous_idem := by
    refine continuous_clm_apply.2 fun v ↦ ?_
    exact (((A.continuous_idem.comp (continuous_forgetSign n)).clm_apply continuous_const).prodMk
      ((A.continuous_idem.comp ((continuous_forgetSign n).comp continuous_gen_smul)).clm_apply
        continuous_const))
  idem_idem y v := Prod.ext (A.idem_idem _ _) (A.idem_idem _ _)
  idem_gen_smul y v := by
    refine Prod.ext rfl ?_
    change A.idem (forgetSign n (TwoGroup.gen • TwoGroup.gen • y)) v.1 = _
    rw [gen_smul_gen_smul]
    rfl
  struct_idem y v := Prod.ext (A.struct_idem _ _) (A.struct_idem _ _)

theorem fixedTrace_double (y : OnePoint (SignedSpace 0 n)) : A.double.fixedTrace y = 0 := by
  let a : A.space →ₗ[ℂ] A.space := (A.idem (forgetSign n y)).toLinearMap
  let b : A.space →ₗ[ℂ] A.space := (A.idem (forgetSign n (TwoGroup.gen • y))).toLinearMap
  have h : A.double.invol.toLinearMap ∘ₗ (A.double.idem y).toLinearMap =
      LinearMap.inl ℂ A.space A.space ∘ₗ (b ∘ₗ LinearMap.snd ℂ A.space A.space) +
        LinearMap.inr ℂ A.space A.space ∘ₗ (a ∘ₗ LinearMap.fst ℂ A.space A.space) :=
    LinearMap.ext fun v ↦ Prod.ext (add_zero _).symm (zero_add _).symm
  have h1 : (b ∘ₗ LinearMap.snd ℂ A.space A.space) ∘ₗ LinearMap.inl ℂ A.space A.space = 0 :=
    LinearMap.ext fun v ↦ map_zero b
  have h2 : (a ∘ₗ LinearMap.fst ℂ A.space A.space) ∘ₗ LinearMap.inr ℂ A.space A.space = 0 :=
    LinearMap.ext fun v ↦ map_zero a
  refine (congrArg (LinearMap.trace ℂ (A.space × A.space)) h).trans ?_
  rw [map_add, LinearMap.trace_comp_comm' (b ∘ₗ LinearMap.snd ℂ A.space A.space),
    LinearMap.trace_comp_comm' (a ∘ₗ LinearMap.fst ℂ A.space A.space), h1, h2, map_zero, add_zero]

/-- The identity of `ℂⁿ` from the trivial action to the action by signs. -/
def toSigned (n : ℕ) : SignedSpace n n ≃ₗᵢ[ℂ] SignedSpace 0 n :=
  LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin n))

theorem toSigned_smul (g : TwoGroup) (v : SignedSpace n n) :
    toSigned n (g • v) = (1 : TwoGroup →* TwoGroup) g • toSigned n v := by
  rw [SignedSpace.smul_eq le_rfl, MonoidHom.one_apply, one_smul]

/-- The map `y ↦ -y` of the sphere of `ℂⁿ` with the trivial action. -/
def negSphere (n : ℕ) : OnePoint (SignedSpace n n) →[TwoGroup] OnePoint (SignedSpace n n) :=
  linSphereHom (LinearEquiv.neg ℂ) fun g v ↦ (smul_neg g v).symm

theorem continuous_negSphere (n : ℕ) : Continuous (negSphere n) := continuous_linSphereHom _ _

theorem forgetSign_toSigned (y : OnePoint (SignedSpace n n)) :
    forgetSign n (isoSphereMap (toSigned n) y) = y := by
  induction y using OnePoint.rec with
  | infty => rfl
  | coe v => rfl

theorem forgetSign_gen_smul (y : OnePoint (SignedSpace n n)) :
    forgetSign n (TwoGroup.gen • isoSphereMap (toSigned n) y) = negSphere n y := by
  induction y using OnePoint.rec with
  | infty => rfl
  | coe v =>
    refine congrArg (fun w : SignedSpace n n ↦ (w : OnePoint (SignedSpace n n))) ?_
    refine SignedSpace.ext fun i ↦ ?_
    change ((SignedSpace.coordSign 0 TwoGroup.gen i : ℤ) : ℂ) * v.coord i = -v.coord i
    simp [SignedSpace.coordSign, TwoGroup.sign_gen]

/-- The coefficient of the double, without the action, is twice the coefficient. -/
theorem res_bottCoeff_double (hA : ∀ v, A.invol v = v) :
    repRingRes ℂ (1 : TwoGroup →* TwoGroup) (bottCoeff (SplitK0.of A.double.bundle :
      ContinuousK TwoGroup (OnePoint (SignedSpace 0 n)))) =
      2 * bottCoeff (SplitK0.of A.bundle : ContinuousK TwoGroup (OnePoint (SignedSpace n n))) := by
  let ξ : ContinuousK TwoGroup (OnePoint (SignedSpace n n)) := SplitK0.of A.bundle
  let f := isoSphereHom (φ := (1 : TwoGroup →* TwoGroup)) (toSigned n) toSigned_smul
  have hf : Continuous f := continuous_isoSphereMap (toSigned n)
  have hT (g : TwoGroup) (y : OnePoint (SignedSpace n n)) : g • y = y :=
    SignedSpace.smul_onePoint_eq le_rfl g y
  have h0 : bottCoeff (pullContinuousK (negSphere n) (continuous_negSphere n) ξ) = bottCoeff ξ := by
    have h : pullContinuousK (negSphere n) (continuous_negSphere n)
      (repBottK TwoGroup (SignedSpace n n)) = _ := pull_linSphereHom_repBottK _ _
    rw [bottCoeff_pull, h, bottCoeff_repBottK, mul_one]
  rw [← bottCoeff_resK (toSigned n) toSigned_smul, two_mul]
  conv_rhs => enter [2]; rw [← h0]
  rw [← map_add]
  refine congrArg bottCoeff ?_
  let σ : Representation ℂ TwoGroup (A.space × A.space) := 1
  let e₁ (y : OnePoint (SignedSpace n n)) : (A.space × A.space) →L[ℂ] (A.space × A.space) :=
    (A.idem y).prodMap 0
  let e₂ (y : OnePoint (SignedSpace n n)) : (A.space × A.space) →L[ℂ] (A.space × A.space) :=
    (0 : A.space →L[ℂ] A.space).prodMap (A.idem (negSphere n y))
  have hc₁ : Continuous e₁ := continuous_clm_apply.2 fun v ↦
    (A.continuous_idem.clm_apply continuous_const).prodMk continuous_const
  have hc₂ : Continuous e₂ := continuous_clm_apply.2 fun v ↦ continuous_const.prodMk
    ((A.continuous_idem.comp (continuous_negSphere n)).clm_apply continuous_const)
  have hd (y : OnePoint (SignedSpace n n)) (v : A.space × A.space) : A.double.idem (f y) v =
      (A.idem y v.1, A.idem (negSphere n y) v.2) :=
    Prod.ext (congrArg (fun z ↦ A.idem z v.1) (forgetSign_toSigned y))
      (congrArg (fun z ↦ A.idem z v.2) (forgetSign_gen_smul y))
  have h1 := resK_opBundle (φ := (1 : TwoGroup →* TwoGroup)) (ρ := A.double.rep) (σ := σ)
    (fun h v ↦ by rw [MonoidHom.one_apply, map_one]; rfl) f hf (hc := A.double.continuous_idem)
    (hi := A.double.idem_idem) (hg := A.double.idem_smul) (hg' := fun h y v ↦ by rw [hT]; rfl)
  refine h1.trans ?_
  have hi₁ (y v) : e₁ y (e₁ y v) = e₁ y v := Prod.ext (A.idem_idem _ _) rfl
  have hi₂ (y v) : e₂ y (e₂ y v) = e₂ y v := Prod.ext rfl (A.idem_idem _ _)
  have hg₁ (g : TwoGroup) (y v) : e₁ (g • y) (σ g v) = σ g (e₁ y v) := by rw [hT]; rfl
  have hg₂ (g : TwoGroup) (y v) : e₂ (g • y) (σ g v) = σ g (e₂ y v) := by rw [hT]; rfl
  refine (of_opBundle_add σ _ e₁ e₂ _ hc₁ hc₂ _ hi₁ hi₂ _ hg₁ hg₂
    (fun y v ↦ Prod.ext rfl (map_zero (A.idem (negSphere n y))))
    (fun y v ↦ Prod.ext (map_zero (A.idem y)) rfl)
    fun y v ↦ (hd y v).trans (Prod.ext (add_zero _).symm (zero_add _).symm)).trans ?_
  refine congrArg₂ (· + ·) ?_ ?_
  · refine of_opBundle_congr (LinearMap.fst ℂ A.space A.space) (LinearMap.inl ℂ A.space A.space)
      (fun g v ↦ (A.rep_of_invol hA g _).symm) (fun g v ↦ ?_) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    exact congrArg (LinearMap.inl ℂ A.space A.space) (A.rep_of_invol hA g v)
  · refine Eq.trans ?_ (pull_opBundle A.rep A.idem _ _ _ (negSphere n)
      (continuous_negSphere n)).symm
    refine of_opBundle_congr (LinearMap.snd ℂ A.space A.space) (LinearMap.inr ℂ A.space A.space)
      (fun g v ↦ (A.rep_of_invol hA g _).symm) (fun g v ↦ ?_) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    exact congrArg (LinearMap.inr ℂ A.space A.space) (A.rep_of_invol hA g v)

end Double

end SymmetricFamily

/-- The character of a restriction. -/
theorem atElement_res {G H : Type} [Group G] [Group H] (φ : H →* G) (h : H) (r : repRing ℂ G) :
    atElement ℂ h (repRingRes ℂ φ r) = atElement ℂ (φ h) r := by
  suffices h1 : (atElement ℂ h).comp (repRingRes ℂ φ) = atElement ℂ (φ h) from
    DFunLike.congr_fun h1 r
  refine SplitK0.ringHom_ext fun V ↦ ?_
  rw [RingHom.comp_apply, repRingRes_of, atElement_of, atElement_of]
  rfl

/-- The divisibility for the families with the identity as the involution. -/
theorem EvenBott.two_dvd_of_invol {n : ℕ} {ε : ℂ} (h : EvenBott (SignedSpace 0 n) ε)
    (A : SymmetricFamily (OnePoint (SignedSpace n n)) ε) (hA : ∀ v, A.invol v = v) :
    2 ∣ bottCoeff (SplitK0.of A.bundle : ContinuousK TwoGroup (OnePoint (SignedSpace n n))) := by
  obtain ⟨δ, hδ⟩ := h A.double
  have h1 := A.res_bottCoeff_double hA
  have h' : TwoGroup.gen • (∞ : OnePoint (SignedSpace 0 n)) = ∞ := rfl
  have h2 := fixedCharacter_origin_sub TwoGroup.gen (SignedSpace.smul_origin _) h'
    (SplitK0.of A.double.bundle : ContinuousK TwoGroup (OnePoint (SignedSpace 0 n)))
  rw [A.double.fixedCharacter_bundle, A.double.fixedCharacter_bundle, A.fixedTrace_double,
    A.fixedTrace_double, sub_zero, SignedSpace.character_lambda_gen, hδ, map_mul, map_ofNat] at h2
  rw [hδ] at h1
  obtain ⟨p, q, h3, h4⟩ := TwoGroup.exists_characters δ
  have h5 : (p : ℂ) - q = 0 := by
    have h6 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
    have h7 := (mul_eq_zero.1 h2.symm).resolve_right h6
    rw [h4] at h7
    exact (mul_eq_zero.1 h7).resolve_left two_ne_zero
  have h8 (g : TwoGroup) : atElement ℂ g (bottCoeff (SplitK0.of A.bundle :
      ContinuousK TwoGroup (OnePoint (SignedSpace n n)))) = p + q := by
    have h9 := congrArg (atElement ℂ g) h1
    rw [atElement_res, map_mul, map_mul, map_ofNat, map_ofNat, MonoidHom.one_apply, h3] at h9
    exact (mul_left_cancel₀ two_ne_zero h9).symm
  refine TwoGroup.two_dvd (p := p) (q := 0) ((h8 1).trans ?_) ((h8 _).trans ?_) <;>
    · push_cast
      linear_combination -h5

/-- **The trivial action.** If the coefficients of the symmetric families of type `ε` over the
sphere of `ℂⁿ` with the action by signs are twice elements of the representation ring, then this
holds for the sphere of `ℂⁿ` with the trivial action. -/
theorem EvenBott.trivial_action {n : ℕ} {ε : ℂ} (h : EvenBott (SignedSpace 0 n) ε) :
    EvenBott (SignedSpace n n) ε := fun A ↦ by
  rw [A.of_bundle_eq_add (SignedSpace.smul_onePoint_eq le_rfl _), map_add, map_smul, smul_eq_mul]
  exact dvd_add (h.two_dvd_of_invol _ fun _ ↦ rfl)
    (dvd_mul_of_dvd_right (h.two_dvd_of_invol _ fun _ ↦ rfl) _)

/-- The coefficients of the symmetric families of type `1` over the sphere of `ℂ²` with the trivial
action are twice elements of the representation ring. -/
theorem evenBott_trivial_two : EvenBott (SignedSpace 2 2) 1 :=
  evenBott_signedSpace_two.trivial_action

/-- **The coefficients of the symmetric families** of type `(-1)ᵏ` over the sphere of the sum of
`ℂ²` with the trivial action and `k` copies of `ℂ²` with the involution `y ↦ -y` are twice elements
of the representation ring. -/
theorem evenBott_signedSpace (k : ℕ) : EvenBott (SignedSpace 2 (2 + 2 * k)) ((-1) ^ k) := by
  simpa using evenBott_trivial_two.signedSpace_iterate le_rfl (.inl rfl) k

end TopComb
