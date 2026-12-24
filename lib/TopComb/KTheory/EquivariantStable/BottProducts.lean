module

public import TopComb.EquivariantHomotopy.DegreeCongruences.BottNaturality
public import TopComb.EquivariantHomotopy.Stable.SphereSum
public import TopComb.KTheory.EquivariantPairs.CyclicDecomposition
public import TopComb.KTheory.EquivariantStable.ScalarExtensions

/-!
# Bott classes of isomorphic representations and of direct sums

Let `b_V ∈ K_G(S^V)` be the Bott class of a unitary representation `V` of a finite group `G`.

* `TopComb.EquivariantStable.pull_linSphereHom_repBottK`: if `e : V → W` is a linear isomorphism of
  unitary representations which commutes with the action, then `e^* b_W = b_V`. The map `e` need not
  be an isometry. In particular `b_V` does not depend on the invariant inner product.
* `TopComb.EquivariantStable.pull_sphereSumHom_repBottK`: the Bott classes are multiplicative. For
  `U ⊕ V ≅ W` the pullback of `b_W` to `S^V × S^U` is `b_V × b_U`.

In both cases the pullback is a multiple `r b_V`, respectively `r (b_V × b_U)`, with `r ∈ R(G)`. The
restriction to the origin gives `r λ₋₁(W) = λ₋₁(W)`. This equation also holds for the group
`G × ℤ/m`, where `ℤ/m` acts through scalars, and the elements `r` are compatible with the
restriction to `G`. Hence `r = 1` by `TopComb.EquivariantStable.eq_one_of_scalarExt`.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV, Section 10, p. 291, and
G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §3.
-/

@[expose] public section

noncomputable section

open TauCeti Topology Module
open scoped OnePoint

namespace TopComb.EquivariantStable

open BurnsideRing EquivariantThom ExteriorCharacters

universe u v

/-! ### Compositions of pullbacks -/

section Pull

variable {G : Type*} [Group G] {X Y Y' Z : Type*} [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace Y'] [MulAction G Y'] [TopologicalSpace Z]
  [MulAction G Z] {f : X →[G] Y} {hf : Continuous f} {g : Y →[G] Z} {hg : Continuous g}

/-- The pullbacks along equal maps agree. -/
theorem pull_congr {g' : Y →[G] Z} {hg' : Continuous g'} (h : ∀ y, g y = g' y)
    (z : ContinuousK G Z) : pullContinuousK g hg z = pullContinuousK g' hg' z := by
  obtain rfl : g = g' := MulActionHom.ext h
  rfl

/-- A composition of pullbacks, for any map which agrees with the composite. -/
theorem pull_pull {k : X →[G] Z} {hk : Continuous k} (h : ∀ x, g (f x) = k x)
    (z : ContinuousK G Z) : pullContinuousK f hf (pullContinuousK g hg z) =
      pullContinuousK k hk z :=
  (pullContinuousK_comp f hf g hg z).symm.trans (pull_congr h z)

/-- The pullbacks along the two sides of a commutative square agree. -/
theorem pull_square {f' : X →[G] Y'} {hf' : Continuous f'} {g' : Y' →[G] Z} {hg' : Continuous g'}
    (h : ∀ x, g (f x) = g' (f' x)) (z : ContinuousK G Z) :
    pullContinuousK f hf (pullContinuousK g hg z) =
      pullContinuousK f' hf' (pullContinuousK g' hg' z) :=
  (pull_pull (k := g'.comp f') (hk := hg'.comp hf') h z).trans
    (pullContinuousK_comp f' hf' g' hg' z)

end Pull

/-! ### Maps of representation spheres -/

section Maps

variable {G : Type u} [Group G] {U V W : Type}
  [NormedAddCommGroup U] [NormedSpace ℂ U] [DistribMulAction G U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [DistribMulAction G V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [DistribMulAction G W]

/-- The equivariant map `S^V → S^W` of a linear isomorphism `V → W` which commutes with the
action. -/
def linSphereHom (e : V ≃ₗ[ℂ] W) (he : ∀ (g : G) v, e (g • v) = g • e v) :
    OnePoint V →[G] OnePoint W := ⟨OnePoint.map e, fun g x ↦ by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe v => exact congrArg (fun w : W ↦ (w : OnePoint W)) (he g v)⟩

theorem continuous_linSphereHom [FiniteDimensional ℂ V] (e : V ≃ₗ[ℂ] W)
    (he : ∀ (g : G) v, e (g • v) = g • e v) :
    Continuous (linSphereHom e he) :=
  e.toContinuousLinearEquiv.toHomeomorph.onePointCongr.continuous

variable (φ : (U × V) ≃ₗ[ℂ] W)

/-- The equivariant map `S^V × S^U → S^W`, `(v, u) ↦ φ(u, v)`, of an isomorphism `φ : U ⊕ V → W`. -/
def sphereSumHom (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) :
    OnePoint V × OnePoint U →[G] OnePoint W :=
  ⟨fun p ↦ sphereAdd (φ.restrictScalars ℝ) p.swap,
    fun g p ↦ sphereAdd_smul (φ.restrictScalars ℝ) hφ g p.swap⟩

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
  (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)

theorem continuous_sphereSumHom : Continuous (sphereSumHom φ hφ) :=
  (continuous_sphereAdd (φ.restrictScalars ℝ)).comp continuous_swap

end Maps

variable {G : Type u} [Group G] {U V W : Type}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction G U]
  [SMulCommClass G ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [DistribMulAction G W]
  [SMulCommClass G ℂ W]

/-! ### Euler classes -/

section Euler

variable [Finite G]

/-- Isomorphic representations have the same Euler class. -/
theorem lambda_repObj_congr (e : V ≃ₗ[ℂ] W) (he : ∀ (g : G) v, e (g • v) = g • e v) :
    lambda (repObj G V) = lambda (repObj G W) := by
  refine repRingCharacter_injective (funext fun g ↦ ?_)
  rw [character_lambda, character_lambda]
  refine (LinearMap.det_conj _ e).symm.trans (congrArg _ (LinearMap.ext fun w ↦ ?_))
  change e (e.symm w - g • e.symm w) = w - g • w
  rw [map_sub, he, e.apply_symm_apply]

/-- The Euler class of a direct sum is the product of the Euler classes. -/
theorem lambda_repObj_sum (φ : (U × V) ≃ₗ[ℂ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) :
    lambda (repObj G W) = lambda (repObj G U) * lambda (repObj G V) := by
  refine repRingCharacter_injective (funext fun g ↦ ?_)
  rw [map_mul, Pi.mul_apply, character_lambda, character_lambda, character_lambda]
  refine Eq.trans ?_ (LinearMap.det_prodMap _ _)
  refine (LinearMap.det_conj _ φ.symm).symm.trans (congrArg _ (LinearMap.ext fun p ↦ ?_))
  change φ.symm (φ p - g • φ p) = (p.1 - g • p.1, p.2 - g • p.2)
  rw [map_sub, ← hφ, φ.symm_apply_apply, φ.symm_apply_apply]
  rfl

end Euler

/-! ### Linear isomorphisms -/

section Linear

/-- A linear isomorphism is linear for the larger group `G × ℤ/m`. -/
def scalarExtEquiv (m : ℕ) (e : V ≃ₗ[ℂ] W) : ScalarExt m V ≃ₗ[ℂ] ScalarExt m W := e

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem scalarExtEquiv_smul (m : ℕ) [NeZero m] (e : V ≃ₗ[ℂ] W)
    (he : ∀ (g : G) v, e (g • v) = g • e v) (a : G × CyclicGroup m) (v : ScalarExt m V) :
    scalarExtEquiv m e (a • v) = a • scalarExtEquiv m e v :=
  (map_smul e (scalarChar m a.2 : ℂ) (a.1 • (show V from v))).trans (congrArg _ (he a.1 v))

variable [Finite G] [IsIsometricSMul G V] [IsIsometricSMul G W]

theorem exists_linSphereHom_coeff (e : V ≃ₗ[ℂ] W) (he : ∀ (g : G) v, e (g • v) = g • e v) :
    ∃ r : repRing ℂ G, pullContinuousK (linSphereHom e he) (continuous_linSphereHom e he)
      (repBottK G W) = r • repBottK G V ∧ r * lambda (repObj G W) = lambda (repObj G W) := by
  obtain ⟨r, hr⟩ := exists_smul_repBottK_eq (G := G) (V := V)
    (u := pullContinuousK (linSphereHom e he) (continuous_linSphereHom e he) (repBottK G W))
    ((pullContinuousK_comp (constInfty V _) continuous_const (linSphereHom e he)
      (continuous_linSphereHom e he) _).symm.trans (pull_infty_repBottK _))
  refine ⟨r, hr, ?_⟩
  let X := TrivialGSpace G PUnit.{1}
  refine productBundleK_injective_of_fixed (X := X) PUnit.unit (fun _ ↦ rfl) ?_
  have h := congrArg (pullContinuousK (constZero V X) continuous_const) hr
  rw [Algebra.smul_def, map_mul, pull_origin_repBottK, lambda_repObj_congr e he] at h
  rw [map_mul]
  refine Eq.trans (congrArg (· * _) (pullContinuousK_productBundleK _ _ _).symm)
    (h.symm.trans ?_)
  have h1 : (linSphereHom e he).comp (constZero V X) = constZero W X :=
    MulActionHom.ext fun _ ↦ congrArg (fun w : W ↦ (w : OnePoint W)) (map_zero e)
  refine (pullContinuousK_comp (constZero V X) continuous_const (linSphereHom e he)
    (continuous_linSphereHom e he) _).symm.trans ?_
  simp only [h1]
  exact pull_origin_repBottK _

/-- **Naturality of the Bott classes for linear isomorphisms**: if `e : V → W` is a linear
isomorphism of unitary representations which commutes with the action of `G`, then the pullback of
`b_W` along `S^V → S^W` is `b_V`. For the identity of `V` with two invariant inner products this
says that `b_V` does not depend on the inner product. -/
theorem pull_linSphereHom_repBottK (e : V ≃ₗ[ℂ] W) (he : ∀ (g : G) v, e (g • v) = g • e v) :
    pullContinuousK (linSphereHom e he) (continuous_linSphereHom e he) (repBottK G W) =
      repBottK G V := by
  obtain ⟨r, hr, -⟩ := exists_linSphereHom_coeff e he
  suffices h : r = 1 by rw [hr, h, one_smul]
  refine eq_one_of_scalarExt W fun k ↦ ?_
  let m := k * Nat.card G + 1
  let e' := scalarExtEquiv m e
  have he' := scalarExtEquiv_smul m e he
  obtain ⟨s, hs, h1⟩ := exists_linSphereHom_coeff e' he'
  refine ⟨s, smul_repBottK_injective (V := V) ?_, h1⟩
  let iV := isoSphereHom (φ := MonoidHom.inl G (CyclicGroup m)) (ScalarExt.equiv m V)
    (ScalarExt.equiv_smul m V)
  let iW := isoSphereHom (φ := MonoidHom.inl G (CyclicGroup m)) (ScalarExt.equiv m W)
    (ScalarExt.equiv_smul m W)
  have hV : Continuous iV := continuous_isoSphereMap (ScalarExt.equiv m V)
  have hW : Continuous iW := continuous_isoSphereMap (ScalarExt.equiv m W)
  let j : OnePoint V →ₑ[MonoidHom.inl G (CyclicGroup m)] OnePoint (ScalarExt m W) :=
    ⟨fun x ↦ iW (linSphereHom e he x), fun g x ↦ by rw [map_smul, map_smulₛₗ]⟩
  have hj : Continuous j := hW.comp (continuous_linSphereHom e he)
  have h2 := congrArg (resK iV hV) hs
  rw [resK_smul, resK_repBottK, resK_pullContinuousK iV hV (linSphereHom e' he')
    (continuous_linSphereHom e' he') j hj (fun x ↦ by cases x <;> rfl),
    ← pullContinuousK_resK iW hW (linSphereHom e he) (continuous_linSphereHom e he) j hj
      (fun _ ↦ rfl), resK_repBottK, hr] at h2
  exact h2.symm

end Linear

/-! ### Direct sums -/

section Sum

variable (φ : (U × V) ≃ₗ[ℂ] W)

variable (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)

/-- The isomorphism of a direct sum for the larger group `G × ℤ/m`. -/
def scalarExtSum (m : ℕ) : (ScalarExt m U × ScalarExt m V) ≃ₗ[ℂ] ScalarExt m W := φ

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
include hφ in
theorem scalarExtSum_smul (m : ℕ) [NeZero m] (a : G × CyclicGroup m)
    (p : ScalarExt m U × ScalarExt m V) : scalarExtSum φ m (a • p) = a • scalarExtSum φ m p :=
  (map_smul φ (scalarChar m a.2 : ℂ) (a.1 • (show U × V from p))).trans (congrArg _ (hφ a.1 p))

variable [Finite G] [IsIsometricSMul G U] [IsIsometricSMul G V] [IsIsometricSMul G W]

theorem smul_thomProd_repBottK_injective :
    Function.Injective fun r : repRing ℂ G ↦ r • thomProd G U (OnePoint V) (repBottK G V) := by
  intro r s h
  refine smul_repBottK_injective (V := V) (thomProd_injective (G := G) U ?_)
  rw [map_smul, map_smul]
  exact h

theorem exists_sphereSumHom_coeff : ∃ r : repRing ℂ G,
    pullContinuousK (sphereSumHom φ hφ) (continuous_sphereSumHom φ hφ) (repBottK G W) =
        r • thomProd G U (OnePoint V) (repBottK G V) ∧
      r * lambda (repObj G W) = lambda (repObj G W) := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have : ContinuousConstSMul G V := continuousConstSMul_rep
  have := continuousConstSMul_onePoint (G := G) V
  let X := TrivialGSpace G PUnit.{1}
  let f : X →[G] OnePoint V := constInfty V X
  have hf : Continuous f := continuous_const
  let c := pullContinuousK (sphereSumHom φ hφ) (continuous_sphereSumHom φ hφ) (repBottK G W)
  -- the restrictions to `S^V × ∞` and to `∞ × S^U` are zero
  have h1 : pullContinuousK (inftyIncl U (OnePoint V)) (continuous_inftyIncl U (OnePoint V)) c =
      0 := by
    refine (pullContinuousK_comp (inftyIncl U (OnePoint V)) (continuous_inftyIncl U (OnePoint V))
      (sphereSumHom φ hφ) (continuous_sphereSumHom φ hφ) _).symm.trans ?_
    exact pull_infty_repBottK (V := W) (OnePoint V)
  have h2 : pullContinuousK (prodMap (OnePoint U) f) (continuous_prodMap f hf) c = 0 := by
    refine (pullContinuousK_comp (prodMap (OnePoint U) f) (continuous_prodMap f hf)
      (sphereSumHom φ hφ) (continuous_sphereSumHom φ hφ) _).symm.trans ?_
    have h : (sphereSumHom φ hφ).comp (prodMap (OnePoint U) f) = constInfty W (X × OnePoint U) :=
      MulActionHom.ext fun p ↦ sphereAdd_infty_right _ p.2
    simp only [h]
    exact pull_infty_repBottK (V := W) (X × OnePoint U)
  obtain ⟨a, ha⟩ := exists_thomProd_eq (V := U) h1
  rw [← ha, pull_prodMap_thomProd U f hf] at h2
  obtain ⟨r, rfl⟩ := exists_smul_repBottK_eq (V := V)
    (thomProd_injective U (h2.trans (map_zero _).symm))
  rw [map_smul] at ha
  refine ⟨r, ha.symm, ?_⟩
  -- the restriction to the origin
  refine productBundleK_injective_of_fixed (X := X) PUnit.unit (fun _ ↦ rfl) ?_
  have h := congrArg (fun z ↦ pullContinuousK (constZero V X) continuous_const
    (pullContinuousK (EquivariantThom.zeroIncl U (OnePoint V))
      (EquivariantThom.continuous_zeroIncl U) z)) ha
  simp only [Algebra.smul_def, map_mul] at h
  rw [pull_zeroIncl_thomProd, Algebra.smul_def, map_mul, pull_origin_repBottK] at h
  suffices h4 : productBundleK G X r * (productBundleK G X (lambda (repObj G U)) *
      productBundleK G X (lambda (repObj G V))) = productBundleK G X (lambda (repObj G W)) by
    rwa [← map_mul, ← lambda_repObj_sum φ hφ, ← map_mul] at h4
  refine Eq.trans (congrArg₂ (· * ·) ?_ (congrArg (· * _) ?_)) (h.trans ?_)
  · refine ((congrArg _ (pullContinuousK_productBundleK _ _ r)).trans ?_).symm
    exact pullContinuousK_productBundleK _ _ r
  · exact (pullContinuousK_productBundleK _ _ _).symm
  · refine (pullContinuousK_comp _ _ _ _ _).symm.trans ((pullContinuousK_comp _ _ _ _ _).symm.trans
      ?_)
    have h3 : (sphereSumHom φ hφ).comp ((EquivariantThom.zeroIncl U (OnePoint V)).comp
        (constZero V X)) = constZero W X :=
      MulActionHom.ext fun _ ↦ congrArg (fun w : W ↦ (w : OnePoint W)) (map_zero φ)
    simp only [h3]
    exact pull_origin_repBottK _

/-- **The Bott classes are multiplicative**: for an isomorphism `φ : U ⊕ V → W` of representations,
where `W` is unitary, the pullback of `b_W` along `S^V × S^U → S^W`, `(v, u) ↦ φ(u, v)`, is the
external product `b_V × b_U`. -/
theorem pull_sphereSumHom_repBottK :
    pullContinuousK (sphereSumHom φ hφ) (continuous_sphereSumHom φ hφ) (repBottK G W) =
      pullContinuousK (baseFst G (OnePoint V) (OnePoint U)) continuous_baseFst (repBottK G V) *
        pullContinuousK (baseSnd G (OnePoint V) (OnePoint U)) continuous_baseSnd
          (repBottK G U) := by
  obtain ⟨r, hr, -⟩ := exists_sphereSumHom_coeff φ hφ
  suffices h : r = 1 by
    rw [hr, h, one_smul]
    rfl
  refine eq_one_of_scalarExt W fun k ↦ ?_
  let m := k * Nat.card G + 1
  let φ' := scalarExtSum φ m
  have hφ' := scalarExtSum_smul φ hφ m
  obtain ⟨s, hs, h1⟩ := exists_sphereSumHom_coeff φ' hφ'
  refine ⟨s, smul_thomProd_repBottK_injective (U := U) (V := V) ?_, h1⟩
  let iU := isoSphereHom (φ := MonoidHom.inl G (CyclicGroup m)) (ScalarExt.equiv m U)
    (ScalarExt.equiv_smul m U)
  let iV := isoSphereHom (φ := MonoidHom.inl G (CyclicGroup m)) (ScalarExt.equiv m V)
    (ScalarExt.equiv_smul m V)
  let iW := isoSphereHom (φ := MonoidHom.inl G (CyclicGroup m)) (ScalarExt.equiv m W)
    (ScalarExt.equiv_smul m W)
  have hU : Continuous iU := continuous_isoSphereMap (ScalarExt.equiv m U)
  have hV : Continuous iV := continuous_isoSphereMap (ScalarExt.equiv m V)
  have hW : Continuous iW := continuous_isoSphereMap (ScalarExt.equiv m W)
  let i : OnePoint V × OnePoint U →ₑ[MonoidHom.inl G (CyclicGroup m)]
      OnePoint (ScalarExt m V) × OnePoint (ScalarExt m U) :=
    ⟨fun p ↦ (iV p.1, iU p.2), fun g p ↦ Prod.ext (map_smulₛₗ iV g p.1) (map_smulₛₗ iU g p.2)⟩
  have hi : Continuous i := (hV.comp continuous_fst).prodMk (hU.comp continuous_snd)
  let j : OnePoint V × OnePoint U →ₑ[MonoidHom.inl G (CyclicGroup m)] OnePoint (ScalarExt m W) :=
    ⟨fun x ↦ iW (sphereSumHom φ hφ x), fun g x ↦ by rw [map_smul, map_smulₛₗ]⟩
  have hj : Continuous j := hW.comp (continuous_sphereSumHom φ hφ)
  let i1 : OnePoint V × OnePoint U →ₑ[MonoidHom.inl G (CyclicGroup m)] OnePoint (ScalarExt m V) :=
    ⟨fun p ↦ iV p.1, fun g p ↦ map_smulₛₗ iV g p.1⟩
  let i2 : OnePoint V × OnePoint U →ₑ[MonoidHom.inl G (CyclicGroup m)] OnePoint (ScalarExt m U) :=
    ⟨fun p ↦ iU p.2, fun g p ↦ map_smulₛₗ iU g p.2⟩
  have hi1 : Continuous i1 := hV.comp continuous_fst
  have hi2 : Continuous i2 := hU.comp continuous_snd
  have h2 := congrArg (resK i hi) hs
  rw [resK_smul, thomProd_apply, map_mul, repThomClass,
    resK_pullContinuousK i hi (baseFst _ _ _) continuous_baseFst i1 hi1 (fun _ ↦ rfl),
    resK_pullContinuousK i hi (baseSnd _ _ _) continuous_baseSnd i2 hi2 (fun _ ↦ rfl),
    ← pullContinuousK_resK iV hV (baseFst G _ _) continuous_baseFst i1 hi1 (fun _ ↦ rfl),
    ← pullContinuousK_resK iU hU (baseSnd G _ _) continuous_baseSnd i2 hi2 (fun _ ↦ rfl),
    resK_pullContinuousK i hi (sphereSumHom φ' hφ') (continuous_sphereSumHom φ' hφ') j hj
      (fun p ↦ by obtain ⟨p, q⟩ := p; cases p <;> cases q <;> rfl),
    ← pullContinuousK_resK iW hW (sphereSumHom φ hφ) (continuous_sphereSumHom φ hφ) j hj
      (fun _ ↦ rfl), resK_repBottK, resK_repBottK, resK_repBottK, hr] at h2
  exact h2.symm

end Sum

end TopComb.EquivariantStable
