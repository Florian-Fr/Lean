module

public import TopComb.KTheory.StructuredIndex.HopfMultiplicity
public import TopComb.KTheory.StructuredIndex.PeriodicityStep

/-!
# Periodicity for the coefficients of symmetric families

Let `V` be a unitary representation of the group of order two. `TopComb.EvenBott V ε` is the
statement that the coefficient of the Bott class `b_V` in the class of each symmetric family of type
`ε` over `S^V` is twice an element of the representation ring.

* `TopComb.EvenBott.periodicity`: the statement for `V` and `-ε` implies the statement for
  `V ⊕ U` and `ε`, where `U = ℂ²` has the involution `y ↦ -y`.

For the proof a family over `S^{V ⊕ U}` is pulled back to the product of `S^V` and the space of
lines of `ℂ⁴` along the quaternionic Hopf map. The index in odd degree `n` is given by a symmetric
family of type `-ε` over `S^V`, and `r a_n = (n + 2) a` for the coefficients `a` and `a_n` of the
family and of the index, where `r` is the coefficient of the quaternionic Hopf bundle.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Filter Module
open scoped Classical OnePoint

namespace TopComb

open EquivariantThom BurnsideRing EquivariantStable Quantization ConjSymmetry HopfSpace PoleSphere
  UnitSphere ExteriorCharacters

instance : IsIsometricSMul TwoGroup SignSpace where
  isometry_smul g := Isometry.of_dist_eq fun v w ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub]
    exact norm_units_smul g.sign _

namespace HopfSpace

/-! ### The coefficient of the quaternionic Hopf bundle -/

/-- The Hopf map with values in the one-point compactification of `ℂ²`. -/
def hopfOnePoint : ProjSpace HopfSpace →[TwoGroup] OnePoint SignSpace := toOnePoint.comp hopfMap

theorem continuous_hopfOnePoint : Continuous hopfOnePoint :=
  continuous_toOnePoint.comp continuous_hopfMap

/-- The homeomorphism of the one-point compactification of `ℂ²` with the sphere. -/
def sphereHom : OnePoint SignSpace →[TwoGroup] PoleSphere SignSpace := fromOnePoint

theorem continuous_sphereHom : Continuous sphereHom := continuous_fromOnePoint

/-- The quaternionic Hopf bundle on the one-point compactification of `ℂ²`. -/
def hopfSphereClass : ContinuousK TwoGroup (OnePoint SignSpace) :=
  pullContinuousK sphereHom continuous_sphereHom hopfClass

theorem sphereHom_hopfOnePoint (y : ProjSpace HopfSpace) :
    sphereHom (hopfOnePoint y) = hopfMap y :=
  (onePointHomeomorph SignSpace).apply_symm_apply _

/-- The class `p*(H - H_∞)` is the multiple of the pullback of the Bott class by the coefficient of
the quaternionic Hopf bundle. -/
theorem hopfLineClass_eq_smul : hopfLineClass = bottCoeff hopfSphereClass •
    pullContinuousK hopfOnePoint continuous_hopfOnePoint (repBottK TwoGroup SignSpace) := by
  rw [← pull_smul, bottCoeff_smul_repBottK, map_sub, hopfLineClass_eq]
  refine congrArg₂ (· - ·) ?_ ?_
  · exact (pull_pull sphereHom_hopfOnePoint _).symm
  · refine Eq.symm ((congrArg _ (pull_pull (k := constPlus (OnePoint SignSpace) SignSpace)
      (hk := continuous_constPlus _ _) (fun _ ↦ rfl) hopfClass)).trans ?_)
    exact pull_pull (fun _ ↦ rfl) _

/-- The character of the Euler class of `ℂ²` at the involution. -/
theorem character_lambda_signSpace :
    atElement ℂ TwoGroup.gen (lambda (repObj TwoGroup SignSpace)) = 4 := by
  refine (character_lambda _ _).trans ?_
  have h : (1 : SignSpace →ₗ[ℂ] SignSpace) - DistribSMul.toLinearMap ℂ SignSpace TwoGroup.gen =
      (2 : ℂ) • LinearMap.id := LinearMap.ext fun v ↦ by
    change v - TwoGroup.gen • v = (2 : ℂ) • v
    rw [SignSpace.twoGroup_smul, TwoGroup.sign_gen, Units.neg_smul, one_smul, two_smul]
    abel
  refine (congrArg LinearMap.det h).trans ?_
  have h1 : finrank ℂ SignSpace = 2 := finrank_euclideanSpace_fin
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, h1]
  norm_num

/-- The character of the coefficient of the quaternionic Hopf bundle is `-1` at the involution. -/
theorem character_bottCoeff_hopfSphereClass :
    atElement ℂ TwoGroup.gen (bottCoeff hopfSphereClass) = -1 := by
  have h0 : TwoGroup.gen • ((0 : SignSpace) : OnePoint SignSpace) = ((0 : SignSpace) : _) :=
    congrArg (fun v : SignSpace ↦ (v : OnePoint SignSpace)) (smul_zero TwoGroup.gen)
  have h' : TwoGroup.gen • (∞ : OnePoint SignSpace) = ∞ := rfl
  have h := fixedCharacter_origin_sub TwoGroup.gen h0 h' hopfSphereClass
  rw [character_lambda_signSpace] at h
  have h4 (x) (hx : TwoGroup.gen • x = x) := fixedCharacter_pull TwoGroup.gen x hx sphereHom
    continuous_sphereHom hopfClass
  have h5 := (congrArg₂ (· - ·) (h4 _ h0) (h4 _ h')).symm.trans h
  have h1 (x y : PoleSphere SignSpace) (hx : TwoGroup.gen • x = x) (hy : TwoGroup.gen • y = y)
      (hxy : x = y) : fixedCharacter TwoGroup.gen x hx hopfClass =
        fixedCharacter TwoGroup.gen y hy hopfClass := by
    subst hxy
    rfl
  have h2 : poleDifference hopfClass = _ := poleDifference_hopfClass
  have h3 := h5.symm.trans ((congrArg₂ (· - ·)
    (h1 _ _ _ (twoGroup_smul_minusPole _) onePointHomeomorph_zero)
    (h1 _ _ _ (twoGroup_smul_plusPole _) onePointHomeomorph_infty)).trans h2)
  refine mul_right_cancel₀ (b := (4 : ℂ)) (by norm_num) (h3.trans (by norm_num))

end HopfSpace

/-! ### Even coefficients -/

section Even

variable (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction TwoGroup V] [SMulCommClass TwoGroup ℂ V] [IsIsometricSMul TwoGroup V]

/-- For each symmetric family of type `ε` over `S^V` the coefficient of the Bott class is twice an
element of the representation ring. -/
def EvenBott (ε : ℂ) : Prop :=
  ∀ A : SymmetricFamily (OnePoint V) ε,
    (2 : repRing ℂ TwoGroup) ∣ bottCoeff (SplitK0.of A.bundle : ContinuousK TwoGroup (OnePoint V))

end Even

section Step

variable {V W : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction TwoGroup V] [SMulCommClass TwoGroup ℂ V] [IsIsometricSMul TwoGroup V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  [DistribMulAction TwoGroup W] [SMulCommClass TwoGroup ℂ W] [IsIsometricSMul TwoGroup W]
  (φ : (SignSpace × V) ≃ₗ[ℂ] W) (hφ : ∀ (g : TwoGroup) p, φ (g • p) = g • φ p)

/-- The map `S^V × P(ℂ⁴) → S^V × S^U → S^{V ⊕ U}` given by the Hopf map. -/
def hopfSmash : OnePoint V × ProjSpace HopfSpace →[TwoGroup] OnePoint W where
  toFun z := sphereSumHom φ hφ (z.1, hopfOnePoint z.2)
  map_smul' g z := by
    refine (congrArg (fun q ↦ sphereSumHom φ hφ (g • z.1, q))
      (map_smul hopfOnePoint g z.2)).trans ?_
    exact map_smul (sphereSumHom φ hφ) g (z.1, hopfOnePoint z.2)

omit [FiniteDimensional ℂ W] [IsIsometricSMul TwoGroup V] [IsIsometricSMul TwoGroup W]
  [SMulCommClass TwoGroup ℂ V] [SMulCommClass TwoGroup ℂ W] in
theorem continuous_hopfSmash : Continuous (hopfSmash φ hφ) :=
  (continuous_sphereSumHom φ hφ).comp
    (continuous_fst.prodMk (continuous_hopfOnePoint.comp continuous_snd))

theorem pull_hopfSmash_repBottK :
    pullContinuousK (hopfSmash φ hφ) (continuous_hopfSmash φ hφ) (repBottK TwoGroup W) =
      pullContinuousK (baseFst TwoGroup (OnePoint V) (ProjSpace HopfSpace)) continuous_baseFst
          (repBottK TwoGroup V) *
        pullContinuousK (baseSnd TwoGroup (OnePoint V) (ProjSpace HopfSpace)) continuous_baseSnd
          (pullContinuousK hopfOnePoint continuous_hopfOnePoint (repBottK TwoGroup SignSpace)) := by
  let q : OnePoint V × ProjSpace HopfSpace →[TwoGroup] OnePoint V × OnePoint SignSpace :=
    ⟨fun z ↦ (z.1, hopfOnePoint z.2), fun g z ↦ Prod.ext rfl (map_smul hopfOnePoint g z.2)⟩
  have hq : Continuous q :=
    continuous_fst.prodMk (continuous_hopfOnePoint.comp continuous_snd)
  refine (pull_pull (f := q) (hf := hq) (g := sphereSumHom φ hφ)
    (hg := continuous_sphereSumHom φ hφ) (fun _ ↦ rfl) (repBottK TwoGroup W)).symm.trans ?_
  rw [pull_sphereSumHom_repBottK, map_mul]
  refine congrArg₂ (· * ·) (pull_pull (fun _ ↦ rfl) _) ?_
  exact pull_square (f := q) (hf := hq) (g := baseSnd TwoGroup (OnePoint V) (OnePoint SignSpace))
    (hg := continuous_baseSnd) (f' := baseSnd TwoGroup (OnePoint V) (ProjSpace HopfSpace))
    (hf' := continuous_baseSnd) (g' := hopfOnePoint) (hg' := continuous_hopfOnePoint)
    (fun _ ↦ rfl) _

/-- The index is linear over the representation ring. -/
theorem indexK_smul {X : Type*} [TopologicalSpace X] [MulAction TwoGroup X] [CompactSpace X]
    (r : repRing ℂ TwoGroup) (a : ContinuousK TwoGroup (X × ProjSpace HopfSpace)) :
    indexK (UnitSphere HopfSpace) (r • a) =
      ((productBundleK TwoGroup X r : ContinuousK TwoGroup X) : Germ (atTop : Filter ℕ) _) *
        indexK (UnitSphere HopfSpace) a := by
  rw [← EquivariantThom.indexK_mul, Algebra.smul_def, pullContinuousK_productBundleK]
  rfl

/-- The index of a class on the space of the lines is constant in the parameter. -/
theorem indexK_baseSnd {X : Type*} [TopologicalSpace X] [MulAction TwoGroup X] [CompactSpace X]
    (p : X →[TwoGroup] PUnit.{1}) (hp : Continuous p)
    (ζ : ContinuousK TwoGroup (ProjSpace HopfSpace)) :
    indexK (UnitSphere HopfSpace) (pullContinuousK (baseSnd TwoGroup X (ProjSpace HopfSpace))
      continuous_baseSnd ζ) = (pointIndex ζ).map (pullContinuousK p hp) := by
  refine Eq.trans ?_ (EquivariantThom.indexK_pull p hp _)
  exact congrArg _ (pull_pull (fun _ ↦ rfl) ζ).symm

/-- **The coefficient of the index.** Let `F_n` be the index sequence of the pullback of a class `ξ`
on `S^{V ⊕ U}` to `S^V × P(ℂ⁴)`. For large odd `n` the product of the coefficient of `F_n` with the
coefficient of the quaternionic Hopf bundle is `n + 2` times the coefficient of `ξ`. -/
theorem bottCoeff_index (ξ : ContinuousK TwoGroup (OnePoint W))
    (F : ℕ → ContinuousK TwoGroup (OnePoint V))
    (hF : indexK (UnitSphere HopfSpace) (pullContinuousK (hopfSmash φ hφ)
      (continuous_hopfSmash φ hφ) ξ) = (F : Germ (atTop : Filter ℕ) _)) :
    ∀ᶠ n in atTop, Odd n → bottCoeff hopfSphereClass * bottCoeff (F n) =
      bottCoeff ξ * ((n + 2 : ℕ) : repRing ℂ TwoGroup) := by
  let r := bottCoeff hopfSphereClass
  let u := bottCoeff ξ
  let k : OnePoint V →[TwoGroup] OnePoint V := constInfty V (OnePoint V)
  have hk : Continuous k := continuous_constInfty V _
  let ψ := pullContinuousK (hopfSmash φ hφ) (continuous_hopfSmash φ hφ)
  let κ := pullContinuousK (EquivariantThom.prodMap (ProjSpace HopfSpace) k)
    (continuous_prodMap k hk)
  let β := pullContinuousK (baseFst TwoGroup (OnePoint V) (ProjSpace HopfSpace)) continuous_baseFst
    (repBottK TwoGroup V)
  let σ := pullContinuousK (baseSnd TwoGroup (OnePoint V) (ProjSpace HopfSpace)) continuous_baseSnd
  -- the part of the class that depends on the parameter
  have h1 : r • (ψ ξ - κ (ψ ξ)) =
      pullContinuousK (baseFst TwoGroup (OnePoint V) (ProjSpace HopfSpace)) continuous_baseFst
        (u • repBottK TwoGroup V) * σ hopfLineClass := by
    have h2 : κ (ψ ξ) = ψ (pullContinuousK (constInfty W (OnePoint W))
        (continuous_constInfty W _) ξ) :=
      pull_square (f := EquivariantThom.prodMap (ProjSpace HopfSpace) k)
        (hf := continuous_prodMap k hk) (g := hopfSmash φ hφ) (hg := continuous_hopfSmash φ hφ)
        (f' := hopfSmash φ hφ) (hf' := continuous_hopfSmash φ hφ)
        (g' := constInfty W (OnePoint W)) (hg' := continuous_constInfty W _)
        (fun z ↦ sphereAdd_infty_right _ (hopfOnePoint z.2)) ξ
    rw [h2, ← map_sub, ← bottCoeff_smul_repBottK]
    have h3 : ψ (u • repBottK TwoGroup W) = u • (β * σ (pullContinuousK hopfOnePoint
        continuous_hopfOnePoint (repBottK TwoGroup SignSpace))) :=
      (pull_smul _ _ _ _).trans (congrArg _ (pull_hopfSmash_repBottK φ hφ))
    refine (congrArg (r • ·) h3).trans ?_
    rw [hopfLineClass_eq_smul, pull_smul]
    refine Eq.trans ?_ (congrArg (_ * ·) (pull_smul _ _ _ _).symm)
    simp only [Algebra.smul_def]
    ring
  let p : OnePoint V →[TwoGroup] PUnit.{1} := ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩
  have hp : Continuous p := continuous_const
  obtain ⟨a, ha, ha'⟩ := exists_pointIndex_hopfLineClass
  have h4 := congrArg (indexK (UnitSphere HopfSpace)) h1
  rw [indexK_smul, EquivariantThom.indexK_mul, indexK_baseSnd p hp, map_sub,
    EquivariantThom.indexK_pull k hk, hF, ha] at h4
  have h5 : ∀ᶠ n in atTop, productBundleK TwoGroup (OnePoint V) r *
      (F n - pullContinuousK k hk (F n)) =
        (u • repBottK TwoGroup V) * pullContinuousK p hp (a n) := Germ.coe_eq.1 h4
  filter_upwards [h5] with n hn hodd
  rw [ha' n hodd, map_natCast, ← bottCoeff_smul_repBottK] at hn
  refine smul_repBottK_injective (V := V) (Eq.trans ?_ (hn.trans ?_))
  · dsimp only
    rw [mul_smul]
    exact Algebra.smul_def _ _
  · dsimp only
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast]
    ring

omit [DistribMulAction TwoGroup V] [SMulCommClass TwoGroup ℂ V] [IsIsometricSMul TwoGroup V]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] in
/-- The bundle of the index family is the index bundle. -/
theorem of_bundle_indexFamily {X : Type*} [TopologicalSpace X] [MulAction TwoGroup X]
    [CompactSpace X] {ε : ℂ} (A : SymmetricFamily (X × ProjSpace HopfSpace) ε)
    (hA : ∀ x s, A.idem (x, proj (symmetry.toHomeomorph s)) = A.idem (x, proj s))
    (hε : ε = 1 ∨ ε = -1) {n : ℕ} {δ : ℝ}
    (hδ : ∀ x, ‖idemCommutator (UnitSphere HopfSpace) A.bundle n x‖ ≤ δ)
    (hs : 100 * idemBound (UnitSphere HopfSpace) A.bundle ^ 11 * δ ≤ 1) :
    (SplitK0.of (A.indexFamily symmetry symmetry_smul hA hε hδ hs).bundle :
      ContinuousK TwoGroup X) = SplitK0.of (polyBundle hδ hs) := by
  let B := A.indexFamily symmetry symmetry_smul hA hε hδ hs
  let V := polyRep (UnitSphere HopfSpace) A.bundle.ambient n
  have h1 (g : TwoGroup) : B.rep g = V.ρ g := by
    rcases g.eq_one_or with rfl | rfl
    · rw [map_one, map_one]
      rfl
    · exact LinearMap.ext B.rep_gen
  have h2 (x : X) : ofOp (B.idem x) ≫ ofOp (B.idem x) = ofOp (B.idem x) :=
    FGModuleCat.hom_ext (LinearMap.ext (B.idem_idem x))
  have h3 : MatrixContinuous fun x ↦ ofOp (B.idem x) := matrixContinuous_ofOp B.continuous_idem
  have h4 (g : TwoGroup) (x : X) (v : B.space) : B.idem (g • x) (V.ρ g v) = V.ρ g (B.idem x v) := by
    rw [← h1]
    exact B.idem_smul g x v
  obtain ⟨i⟩ := nonempty_iso_of_ambientFun (E := B.bundle) (F := polyBundle hδ hs)
    (fun x ↦ ofOp (B.idem x)) (fun x ↦ ofOp (B.idem x))
    (fun g x ↦ FGModuleCat.hom_ext (LinearMap.ext fun v ↦ by
      change B.idem (g • x) (B.rep g v) = V.ρ g (B.idem x v)
      rw [h1]
      exact h4 g x v))
    (fun g x ↦ FGModuleCat.hom_ext (LinearMap.ext fun v ↦ by
      change B.idem (g • x) (V.ρ g v) = B.rep g (B.idem x v)
      rw [h1]
      exact h4 g x v)) h3 h3
    (fun x ↦ (h2 x).trans (idemFun_opBundle _ _ _ _ _ x).symm)
    fun x ↦ (h2 x).trans (idemFun_polyBundle hδ hs x).symm
  exact SplitK0.of_congr i

include φ hφ in
/-- **Periodicity.** If the coefficients of the symmetric families of type `-ε` over `S^V` are
twice elements of the representation ring, then this holds for the symmetric families of type `ε`
over `S^{V ⊕ U}`, where `U = ℂ²` has the involution `y ↦ -y`. -/
theorem EvenBott.periodicity {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (h : EvenBott V (-ε)) :
    EvenBott W ε := by
  intro A
  let ξ : ContinuousK TwoGroup (OnePoint W) := SplitK0.of A.bundle
  let B := A.pull (hopfSmash φ hφ) (continuous_hopfSmash φ hφ)
  obtain ⟨F, hF, hF'⟩ := exists_isIndex_polyBundle (UnitSphere HopfSpace) B.bundle
  have hB (x : OnePoint V) (s : UnitSphere HopfSpace) :
      B.idem (x, proj (symmetry.toHomeomorph s)) = B.idem (x, proj s) :=
    congrArg (fun q ↦ A.idem (sphereSumHom φ hφ (x, toOnePoint q))) (hopfMap_quat s)
  have h1 : pullContinuousK (hopfSmash φ hφ) (continuous_hopfSmash φ hφ) ξ =
      (SplitK0.of B.bundle : ContinuousK TwoGroup (OnePoint V × ProjSpace HopfSpace)) :=
    pull_opBundle A.rep A.idem _ _ _ _ _
  have h2 := bottCoeff_index φ hφ ξ (fun n ↦ SplitK0.of (F n)) (by
    rw [h1, EquivariantThom.indexK_of hF]
    rfl)
  obtain ⟨n, ⟨hn, δ, hδ, hs, hFn⟩, hodd⟩ :=
    ((h2.and hF').and_frequently Nat.frequently_odd).exists
  have h5 : (-1 : ℂ) ^ n * ε = -ε := by rw [hodd.neg_one_pow, neg_one_mul]
  obtain ⟨z, hz⟩ := (h5.symm ▸ h : EvenBott V ((-1) ^ n * ε))
    (B.indexFamily symmetry symmetry_smul hB hε hδ hs)
  have h6 := hn hodd
  rw [hFn, ← of_bundle_indexFamily B hB hε hδ hs, hz] at h6
  obtain ⟨k, hk⟩ := hodd
  refine ⟨bottCoeff hopfSphereClass * z - bottCoeff ξ * (k + 1), ?_⟩
  rw [hk] at h6
  push_cast at h6
  linear_combination -h6

end Step

end TopComb
