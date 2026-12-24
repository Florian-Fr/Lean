module

public import TopComb.EquivariantHomotopy.DegreeCongruences.BottNaturality
public import TopComb.EquivariantHomotopy.DegreeCongruences.FixedPointCharacters

/-!
# The coefficients given by the Bott classes

Let `V` and `W` be unitary representations of a finite group `G` and let `F : V → W` be an
equivariant radial map. The one-point compactification gives an equivariant map `F⁺ : S^V → S^W`.
The pullback of the Bott class `b_W` has restriction zero to the point at infinity, and therefore
`(F⁺)^* b_W = a_F b_V` for a unique `a_F ∈ R(G)` (`TopComb.UnitaryRep.bottCoefficient`). The
naturality of the Bott classes gives the properties of a system of coefficients
(`TopComb.UnitaryRep.bottCoefficients`).

It follows that the fixed point degrees of an equivariant map of unit spheres of unitary
representations are given by an element of the representation ring
(`TopComb.UnitaryRep.RadialCoefficients.degreeEquation`).

Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (5.1)–(5.7), pp. 133–135.
-/

@[expose] public section

noncomputable section

open TauCeti Topology Filter Module
open scoped OnePoint

namespace TopComb.UnitaryRep

open BurnsideRing EquivariantThom ExteriorCharacters

/-! ### The space of a unitary representation with its action -/

section Space

variable {G H : Type*} [Group G] [Group H] {V W : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The space `V` with the action of `G` given by `ρ`. -/
def RepSpace (_ρ : G →* (V ≃ₗᵢ[ℂ] V)) : Type := V

variable (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (σ : G →* (W ≃ₗᵢ[ℂ] W))

instance : NormedAddCommGroup (RepSpace ρ) := inferInstanceAs (NormedAddCommGroup V)

instance : InnerProductSpace ℂ (RepSpace ρ) := inferInstanceAs (InnerProductSpace ℂ V)

instance [FiniteDimensional ℂ V] : FiniteDimensional ℂ (RepSpace ρ) :=
  inferInstanceAs (FiniteDimensional ℂ V)

instance : DistribMulAction G (RepSpace ρ) where
  smul g v := ρ g v
  one_smul v := DFunLike.congr_fun (map_one ρ) v
  mul_smul g h v := DFunLike.congr_fun (map_mul ρ g h) v
  smul_zero g := map_zero (ρ g)
  smul_add g := map_add (ρ g)

instance : SMulCommClass G ℂ (RepSpace ρ) := ⟨fun g c v ↦ map_smul (ρ g) c v⟩

instance : IsIsometricSMul G (RepSpace ρ) := ⟨fun g ↦ (ρ g).isometry⟩

/-- An isometry as an isometry of the spaces with action. -/
def repIso (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (σ : H →* (W ≃ₗᵢ[ℂ] W)) (e : V ≃ₗᵢ[ℂ] W) :
    RepSpace ρ ≃ₗᵢ[ℂ] RepSpace σ := e

end Space

/-! ### The one-point compactification of radial maps -/

section Compactification

variable {T : Type*} [TopologicalSpace T] {V W : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- A continuous family of radial maps defines a continuous family of maps of the one-point
compactifications. -/
theorem continuous_onePointMap_prod (h : T → RadialMap V W)
    (hc : Continuous fun p : T × V ↦ h p.1 p.2) :
    Continuous fun p : T × OnePoint V ↦ OnePoint.map (h p.1) p.2 := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  refine continuous_iff_continuousAt.2 ?_
  rintro ⟨t, x⟩
  induction x using OnePoint.rec with
  | infty =>
    change Tendsto _ _ (𝓝 (∞ : OnePoint W))
    rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro K ⟨-, hK⟩
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    have h1 : ((fun v : V ↦ (v : OnePoint V)) '' Metric.closedBall 0 R)ᶜ ∈
        𝓝 (∞ : OnePoint V) :=
      (OnePoint.isOpen_compl_image_coe.2 ⟨Metric.isClosed_closedBall,
        isCompact_closedBall 0 R⟩).mem_nhds (OnePoint.infty_notMem_image_coe)
    filter_upwards [(continuous_snd.tendsto (t, (∞ : OnePoint V))).eventually h1] with p hp
    obtain ⟨s, y⟩ := p
    induction y using OnePoint.rec with
    | infty => exact .inr rfl
    | coe v =>
      refine .inl ⟨h s v, fun h2 ↦ hp ⟨v, ?_, rfl⟩, rfl⟩
      rw [mem_closedBall_zero_iff, ← (h s).norm_map]
      exact hR _ h2
  | coe v =>
    have ho : IsOpenEmbedding (Prod.map id (fun v : V ↦ (v : OnePoint V)) : T × V → _) :=
      IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    exact (ho.continuousAt_iff (g := fun p : T × OnePoint V ↦ OnePoint.map (h p.1) p.2)
      (x := (t, v))).1 (OnePoint.continuous_coe.comp hc).continuousAt

theorem continuous_onePointMap (F : RadialMap V W) : Continuous (OnePoint.map F) :=
  (continuous_onePointMap_prod (T := Unit) (fun _ ↦ F)
    (F.continuous_toFun.comp continuous_snd)).comp
      (Continuous.prodMk (f := fun _ : OnePoint V ↦ ()) continuous_const continuous_id)

variable {G : Type*} [Group G] (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (σ : G →* (W ≃ₗᵢ[ℂ] W))

/-- The equivariant map `S^V → S^W` given by an equivariant radial map. -/
def onePointHom (F : RadialMap V W) (hF : ∀ g v, F (ρ g v) = σ g (F v)) :
    OnePoint (RepSpace ρ) →[G] OnePoint (RepSpace σ) := ⟨OnePoint.map F, fun g x ↦ by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe v => exact congrArg (fun v : W ↦ (v : OnePoint W)) (hF g v)⟩

theorem continuous_onePointHom (F : RadialMap V W) (hF : ∀ g v, F (ρ g v) = σ g (F v)) :
    Continuous (onePointHom ρ σ F hF) := continuous_onePointMap F

end Compactification

/-! ### The coefficients -/

section Coefficients

variable {G H : Type} [Group G] [Finite G] [Group H] [Finite H] {V W X : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [FiniteDimensional ℂ X] (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (σ : G →* (W ≃ₗᵢ[ℂ] W))
  (τ : G →* (X ≃ₗᵢ[ℂ] X))

theorem exists_bottCoefficient (F : RadialMap V W) (hF : ∀ g v, F (ρ g v) = σ g (F v)) :
    ∃ r : repRing ℂ G, pullContinuousK (onePointHom ρ σ F hF) (continuous_onePointHom ρ σ F hF)
      (repBottK G (RepSpace σ)) = r • repBottK G (RepSpace ρ) := by
  refine exists_smul_repBottK_eq ?_
  exact (pullContinuousK_comp (constInfty (RepSpace ρ) _) continuous_const (onePointHom ρ σ F hF)
    (continuous_onePointHom ρ σ F hF) _).symm.trans (pull_infty_repBottK _)

/-- **The coefficient** `a_F ∈ R(G)` of an equivariant radial map `F : V → W`, the element with
`F^* b_W = a_F b_V`. -/
def bottCoefficient (F : RadialMap V W) (hF : ∀ g v, F (ρ g v) = σ g (F v)) : repRing ℂ G :=
  (exists_bottCoefficient ρ σ F hF).choose

theorem pull_repBottK (F : RadialMap V W) (hF : ∀ g v, F (ρ g v) = σ g (F v)) :
    pullContinuousK (onePointHom ρ σ F hF) (continuous_onePointHom ρ σ F hF)
      (repBottK G (RepSpace σ)) = bottCoefficient ρ σ F hF • repBottK G (RepSpace ρ) :=
  (exists_bottCoefficient ρ σ F hF).choose_spec

variable {ρ σ} in
theorem bottCoefficient_eq {F : RadialMap V W} {hF : ∀ g v, F (ρ g v) = σ g (F v)}
    {r : repRing ℂ G} (h : pullContinuousK (onePointHom ρ σ F hF) (continuous_onePointHom ρ σ F hF)
      (repBottK G (RepSpace σ)) = r • repBottK G (RepSpace ρ)) : bottCoefficient ρ σ F hF = r :=
  smul_repBottK_injective ((pull_repBottK ρ σ F hF).symm.trans h)

/-- **The restriction to the origin**: `a_F λ₋₁(V) = λ₋₁(W)`. -/
theorem bottCoefficient_mul_lambda (F : RadialMap V W) (hF : ∀ g v, F (ρ g v) = σ g (F v)) :
    bottCoefficient ρ σ F hF * lambda (repObj G (RepSpace ρ)) = lambda (repObj G (RepSpace σ)) := by
  let Y := TrivialGSpace G PUnit.{1}
  refine productBundleK_injective_of_fixed (X := Y) PUnit.unit (fun _ ↦ rfl) ?_
  have h := congrArg (pullContinuousK (constZero (RepSpace ρ) Y) continuous_const)
    (pull_repBottK ρ σ F hF)
  rw [Algebra.smul_def, map_mul, pull_origin_repBottK] at h
  rw [map_mul, ← pull_origin_repBottK (V := RepSpace σ)]
  refine Eq.trans (congrArg (· * _) (pullContinuousK_productBundleK _ _ _).symm)
    (h.symm.trans ?_)
  have h1 : (onePointHom ρ σ F hF).comp (constZero (RepSpace ρ) Y) = constZero (RepSpace σ) Y :=
    MulActionHom.ext fun _ ↦ congrArg (fun v : W ↦ (v : OnePoint W)) F.map_zero
  refine (pullContinuousK_comp (constZero (RepSpace ρ) Y) continuous_const (onePointHom ρ σ F hF)
    (continuous_onePointHom ρ σ F hF) _).symm.trans ?_
  simp only [h1]

theorem character_bottCoefficient_mul_det (F : RadialMap V W)
    (hF : ∀ g v, F (ρ g v) = σ g (F v)) (g : G) :
    repRingCharacter ℂ G (bottCoefficient ρ σ F hF) g * LinearMap.det (1 - toRep ρ g) =
      LinearMap.det (1 - toRep σ g) := by
  have h := congrArg (fun a ↦ repRingCharacter ℂ G a g) (bottCoefficient_mul_lambda ρ σ F hF)
  simp only [map_mul, Pi.mul_apply, character_lambda] at h
  exact h

theorem bottCoefficient_comp (F : RadialMap V W) (hF : ∀ g v, F (ρ g v) = σ g (F v))
    (F' : RadialMap W X) (hF' : ∀ g v, F' (σ g v) = τ g (F' v))
    (h : ∀ g v, F'.comp F (ρ g v) = τ g (F'.comp F v)) :
    bottCoefficient ρ τ (F'.comp F) h = bottCoefficient σ τ F' hF' * bottCoefficient ρ σ F hF := by
  refine bottCoefficient_eq ?_
  have h1 : onePointHom ρ τ (F'.comp F) h = (onePointHom σ τ F' hF').comp (onePointHom ρ σ F hF) :=
    MulActionHom.ext fun x ↦ by
      induction x using OnePoint.rec with
      | infty => rfl
      | coe v => rfl
  simp only [h1]
  refine (pullContinuousK_comp (onePointHom ρ σ F hF) (continuous_onePointHom ρ σ F hF)
    (onePointHom σ τ F' hF') (continuous_onePointHom σ τ F' hF') _).trans ?_
  rw [pull_repBottK, Algebra.smul_def, map_mul, pull_repBottK, mul_smul]
  exact (congrArg (· * _) (pullContinuousK_productBundleK _ _ _)).trans (Algebra.smul_def _ _).symm

/-- Homotopy invariance. -/
theorem bottCoefficient_homotopic (h : unitInterval → RadialMap V W)
    (hc : Continuous fun p : unitInterval × V ↦ h p.1 p.2)
    (hh : ∀ t g v, h t (ρ g v) = σ g (h t v)) :
    bottCoefficient ρ σ (h 0) (hh 0) = bottCoefficient ρ σ (h 1) (hh 1) := by
  have h1 : Continuous fun p : unitInterval × OnePoint (RepSpace ρ) ↦
      onePointHom ρ σ (h p.1) (hh p.1) p.2 := continuous_onePointMap_prod h hc
  refine bottCoefficient_eq (Eq.trans ?_ (pull_repBottK ρ σ (h 1) (hh 1)))
  exact DFunLike.congr_fun (pullContinuousK_homotopy (fun t ↦ onePointHom ρ σ (h t) (hh t))
    h1 0 1) _

/-- The coefficient of an isometry is `1`. -/
theorem bottCoefficient_isometry (e : V ≃ₗᵢ[ℂ] W)
    (he : ∀ g v, RadialMap.ofIsometry (realIsometry e) (ρ g v) =
      σ g (RadialMap.ofIsometry (realIsometry e) v)) :
    bottCoefficient ρ σ (RadialMap.ofIsometry (realIsometry e)) he = 1 := by
  refine bottCoefficient_eq ?_
  rw [one_smul, ← resK_repBottK (φ := MonoidHom.id G) (repIso ρ σ e) he]
  exact (resK_id (onePointHom ρ σ _ he) (continuous_onePointHom ρ σ _ he) _ _ (fun _ ↦ rfl) _).symm

/-- Naturality in the group. -/
theorem bottCoefficient_res (F : RadialMap V W) (hF : ∀ g v, F (ρ g v) = σ g (F v)) (φ : H →* G) :
    bottCoefficient (ρ.comp φ) (σ.comp φ) F (fun h ↦ hF (φ h)) =
      repRingRes ℂ φ (bottCoefficient ρ σ F hF) := by
  refine bottCoefficient_eq ?_
  let e := repIso (ρ.comp φ) ρ (.refl ℂ V)
  let e' := repIso (σ.comp φ) σ (.refl ℂ W)
  have he (h : H) (v : RepSpace (ρ.comp φ)) : e (h • v) = φ h • e v := rfl
  have he' (h : H) (v : RepSpace (σ.comp φ)) : e' (h • v) = φ h • e' v := rfl
  let k : OnePoint (RepSpace (ρ.comp φ)) →ₑ[φ] OnePoint (RepSpace σ) :=
    ⟨OnePoint.map F, fun h x ↦ (onePointHom ρ σ F hF).map_smul' (φ h) x⟩
  have hk : Continuous k := continuous_onePointMap F
  let i : OnePoint (RepSpace (ρ.comp φ)) →ₑ[MonoidHom.id H] OnePoint (RepSpace (σ.comp φ)) :=
    onePointHom (ρ.comp φ) (σ.comp φ) F (fun h ↦ hF (φ h))
  have hi : Continuous i := continuous_onePointMap F
  let j : OnePoint (RepSpace ρ) →ₑ[MonoidHom.id G] OnePoint (RepSpace σ) := onePointHom ρ σ F hF
  have hj : Continuous j := continuous_onePointMap F
  have hr : resK (isoSphereHom e he) (continuous_isoSphereMap e)
      (pullContinuousK (onePointHom ρ σ F hF) (continuous_onePointHom ρ σ F hF)
        (repBottK G (RepSpace σ))) =
      repRingRes ℂ φ (bottCoefficient ρ σ F hF) • repBottK H (RepSpace (ρ.comp φ)) := by
    rw [pull_repBottK]
    exact (resK_smul _ _ _ _).trans (congrArg (_ • ·) (resK_repBottK e he))
  refine Eq.trans ?_ hr
  rw [← resK_repBottK e' he']
  refine (resK_id (onePointHom (ρ.comp φ) (σ.comp φ) F _) (continuous_onePointHom _ _ F _) i hi
    (fun _ ↦ rfl) _).symm.trans ?_
  refine (resK_resK (isoSphereHom e' he') (continuous_isoSphereMap e') i hi k hk (fun _ ↦ rfl)
    (fun x ↦ ?_) _).trans ?_
  · induction x using OnePoint.rec with
    | infty => rfl
    | coe v => rfl
  refine (resK_resK j hj (isoSphereHom e he) (continuous_isoSphereMap e) k hk (fun _ ↦ rfl)
    (fun x ↦ ?_) _).symm.trans ?_
  · induction x using OnePoint.rec with
    | infty => rfl
    | coe v => rfl
  exact congrArg _ (resK_id (onePointHom ρ σ F hF) (continuous_onePointHom ρ σ F hF) j hj
    (fun _ ↦ rfl) _)

end Coefficients

/-- **The coefficients given by the Bott classes.** -/
def bottCoefficients : RadialCoefficients where
  coeff ρ σ F hF := bottCoefficient ρ σ F hF
  coeff_det ρ σ F hF g := character_bottCoefficient_mul_det ρ σ F hF g
  coeff_comp ρ σ τ F hF F' hF' h := bottCoefficient_comp ρ σ τ F hF F' hF' h
  coeff_res ρ σ F hF φ := bottCoefficient_res ρ σ F hF φ
  coeff_homotopic ρ σ h hc hh := bottCoefficient_homotopic ρ σ h hc hh
  coeff_isometry ρ σ e he := bottCoefficient_isometry ρ σ e he

end TopComb.UnitaryRep
