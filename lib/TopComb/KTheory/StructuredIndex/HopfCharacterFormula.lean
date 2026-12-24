module

public import TopComb.KTheory.StructuredIndex.HopfBundle

/-!
# The characters of the index of the pullback along the Hopf map

Let `p : P(W) → S` be the equivariant quaternionic Hopf map, where `W = ℂ⁴` with the involution
`g = diag(1, 1, -1, -1)`, and `S` is the sphere for `ℂ²` with the involution `y ↦ -y`. For a class
`ξ` in `K_G(S)` the characters at `g` of the index bundles of `p*(ξ - ξ_∞)` define a germ
`TopComb.HopfSpace.hopfCharacter ξ` of sequences of complex numbers. Here `ξ_∞` is the pullback of
`ξ` along the constant map to the pole `(1, 0)`.

* `TopComb.HopfSpace.hopfCharacter_hopfClass`: the character for the quaternionic Hopf bundle. For
  odd `n` it is `n + 2`.
* `TopComb.HopfSpace.hopfCharacter_mul_poleDifference`: for each class `ξ` the character is
  determined by the difference of the characters of `ξ` at the poles.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Filter
open scoped Classical ComplexConjugate InnerProductSpace

namespace TopComb.HopfSpace

open EquivariantThom UnitSphere BurnsideRing ContinuousBundle PoleSphere EquivariantStable
  ExteriorCharacters

/-! ### The character of an index over the point -/

theorem gen_smul_unit : TwoGroup.gen • PUnit.unit.{1} = PUnit.unit := rfl

/-- The character at `g` of the index over the point of a class on the space of the lines. -/
def lineCharacter : ContinuousK TwoGroup (ProjSpace HopfSpace) →+ Germ (atTop : Filter ℕ) ℂ where
  toFun ζ := (indexK (UnitSphere HopfSpace)
    (pullContinuousK (baseSnd TwoGroup PUnit.{1} (ProjSpace HopfSpace)) continuous_baseSnd ζ)).map
      (fixedCharacter TwoGroup.gen PUnit.unit gen_smul_unit)
  map_zero' := by
    rw [map_zero, map_zero]
    exact congrArg (Germ.ofFun (l := (atTop : Filter ℕ))) (funext fun _ ↦ map_zero _)
  map_add' a b := by
    rw [map_add, map_add]
    generalize indexK (UnitSphere HopfSpace)
      (pullContinuousK (baseSnd TwoGroup PUnit.{1} _) _ a) = a'
    generalize indexK (UnitSphere HopfSpace)
      (pullContinuousK (baseSnd TwoGroup PUnit.{1} _) _ b) = b'
    induction a' using Germ.inductionOn with | _ a
    induction b' using Germ.inductionOn with | _ b
    exact congrArg (Germ.ofFun (l := (atTop : Filter ℕ))) (funext fun n ↦ map_add _ (a n) (b n))

theorem lineCharacter_apply (ζ : ContinuousK TwoGroup (ProjSpace HopfSpace)) :
    lineCharacter ζ = (indexK (UnitSphere HopfSpace)
      (pullContinuousK (baseSnd TwoGroup PUnit.{1} (ProjSpace HopfSpace)) continuous_baseSnd ζ)).map
        (fixedCharacter TwoGroup.gen PUnit.unit gen_smul_unit) := rfl

theorem lineCharacter_smul (r : repRing ℂ TwoGroup)
    (ζ : ContinuousK TwoGroup (ProjSpace HopfSpace)) :
    lineCharacter (r • ζ) =
      ((atElement ℂ TwoGroup.gen r : ℂ) : Germ (atTop : Filter ℕ) ℂ) * lineCharacter ζ := by
  have h1 : pullContinuousK (baseSnd TwoGroup PUnit.{1} (ProjSpace HopfSpace)) continuous_baseSnd
      (r • ζ) =
      pullContinuousK (baseFst TwoGroup PUnit.{1} (ProjSpace HopfSpace)) continuous_baseFst
        (productBundleK TwoGroup PUnit.{1} r) *
          pullContinuousK (baseSnd TwoGroup PUnit.{1} (ProjSpace HopfSpace))
            continuous_baseSnd ζ := by
    rw [Algebra.smul_def, map_mul, pullContinuousK_productBundleK]
    exact congrArg (· * _) (pullContinuousK_productBundleK _ _ r)
  rw [lineCharacter_apply, lineCharacter_apply, h1, EquivariantThom.indexK_mul]
  generalize indexK (UnitSphere HopfSpace) (pullContinuousK (baseSnd TwoGroup PUnit.{1} _) _ ζ) = a
  induction a using Germ.inductionOn with | _ a
  refine congrArg (Germ.ofFun (l := (atTop : Filter ℕ))) (funext fun n ↦ ?_)
  change fixedCharacter _ _ _ (productBundleK TwoGroup PUnit.{1} r * a n) = _ * _
  rw [map_mul, fixedCharacter_productBundleK]
  rfl

/-- The character for an index which is a sequence of polynomial representations. -/
theorem lineCharacter_of_index {ζ : ContinuousK TwoGroup (ProjSpace HopfSpace)} {m : ℕ → ℕ}
    (h : indexK (UnitSphere HopfSpace)
      (pullContinuousK (baseSnd TwoGroup PUnit.{1} (ProjSpace HopfSpace)) continuous_baseSnd ζ) =
        bundleGerm fun n ↦ (trivial TwoGroup PUnit.{1}).obj
          (scalarRep TwoGroup (UnitSphere HopfSpace) (m n))) :
    lineCharacter ζ =
      ((fun n ↦ (polyCharacter (m n) : ℂ) : ℕ → ℂ) : Germ (atTop : Filter ℕ) ℂ) := by
  rw [lineCharacter_apply, h]
  refine congrArg (Germ.ofFun (l := (atTop : Filter ℕ))) (funext fun n ↦ ?_)
  change fixedCharacter _ _ _ (SplitK0.of ((trivial TwoGroup PUnit.{1}).obj _)) = _
  rw [← productBundleK_of, fixedCharacter_productBundleK, atElement_of, character_polynomials]

/-! ### Classes on the sphere for `ℂ²` -/

/-- The constant map to the pole `(1, 0)`. -/
def constPlus (X : Type*) [MulAction TwoGroup X] (E : Type*) [NormedAddCommGroup E] :
    X →[TwoGroup] PoleSphere E :=
  ⟨fun _ ↦ plusPole E, fun g _ ↦ (twoGroup_smul_plusPole g).symm⟩

theorem continuous_constPlus (X : Type*) [TopologicalSpace X] [MulAction TwoGroup X] (E : Type*)
    [NormedAddCommGroup E] : Continuous (constPlus X E) := continuous_const (y := plusPole E)

/-- The difference of the characters at `g` of a class over the poles `(-1, 0)` and `(1, 0)`. -/
def poleDifference {E : Type*} [NormedAddCommGroup E] (ξ : ContinuousK TwoGroup (PoleSphere E)) :
    ℂ :=
  fixedCharacter TwoGroup.gen (minusPole E) (twoGroup_smul_minusPole _) ξ -
    fixedCharacter TwoGroup.gen (plusPole E) (twoGroup_smul_plusPole _) ξ

/-- The difference of a class and the pullback of its restriction to the pole `(1, 0)`. -/
def reduced (ξ : ContinuousK TwoGroup (PoleSphere SignSpace)) :
    ContinuousK TwoGroup (PoleSphere SignSpace) :=
  ξ - pullContinuousK (constPlus (PoleSphere SignSpace) SignSpace) (continuous_constPlus _ _) ξ

/-- **The character of the index of `p*(ξ - ξ_∞)`**, where `p` is the Hopf map. -/
def hopfCharacter (ξ : ContinuousK TwoGroup (PoleSphere SignSpace)) : Germ (atTop : Filter ℕ) ℂ :=
  lineCharacter (pullContinuousK hopfMap continuous_hopfMap (reduced ξ))

theorem fixedCharacter_minusPole_reduced (ξ : ContinuousK TwoGroup (PoleSphere SignSpace)) :
    fixedCharacter TwoGroup.gen (minusPole SignSpace) (twoGroup_smul_minusPole _) (reduced ξ) =
      poleDifference ξ := by
  rw [reduced, map_sub]
  exact congrArg (_ - ·) (fixedCharacter_pull TwoGroup.gen (minusPole SignSpace)
    (twoGroup_smul_minusPole _) (constPlus (PoleSphere SignSpace) SignSpace)
    (continuous_constPlus _ _) ξ)

theorem hopfCharacter_eq (ξ : ContinuousK TwoGroup (PoleSphere SignSpace)) :
    hopfCharacter ξ = lineCharacter (pullContinuousK hopfMap continuous_hopfMap ξ) -
      lineCharacter (pullContinuousK (constPlus (ProjSpace HopfSpace) SignSpace)

      (continuous_constPlus _ _) ξ) := by
  rw [hopfCharacter, reduced, map_sub, map_sub]
  congr 2
  exact (pullContinuousK_comp hopfMap continuous_hopfMap
    (constPlus (PoleSphere SignSpace) SignSpace)
      (continuous_constPlus _ _) ξ).symm

/-! ### The quaternionic Hopf bundle -/

theorem coe_basis_smul (g : TwoGroup) {i : Fin 4} (hi : (i : ℕ) < 2) : g • basis i = basis i := by
  rw [smul_basis, weight, ite_eq_left hi, one_smul]

/-- The basis vectors as points of the unit sphere. -/
def basisPoint (i : Fin 4) : UnitSphere HopfSpace := UnitSphere.mk (basis i) (basis.norm_eq_one i)

theorem hopfProj_plusPole (w : HopfSpace) :
    hopfProj (plusPole SignSpace) w =
      lineProjection (basisPoint 0) w + lineProjection (basisPoint 1) w := by
  have h1 : radius (plusPole SignSpace).coords = 1 := by simp [radius, coords_plusPole]
  rw [hopfProj, quatProj_apply, h1, lineProjection_apply, lineProjection_apply]
  have h2 (i : Fin 4) : ⟪(basisPoint i : HopfSpace), w⟫_ℂ = w.coord i := by
    change ⟪basis i, w⟫_ℂ = _
    rw [inner_eq]
    simp [coord_basis]
  rw [h2, h2]
  ext i
  change _ = (w.coord 0 • basis 0 + w.coord 1 • basis 1).coord i
  simp only [coord_add, coord_smul, coord_basis, coord_blockOp]
  have h3 : (0 : SignSpace).fst = 0 := rfl
  have h4 : (0 : SignSpace).snd = 0 := rfl
  fin_cases i <;> simp [blockFun, coords_plusPole, h3, h4] <;> ring

theorem pull_constPlus_hopfClass :
    pullContinuousK (constPlus (ProjSpace HopfSpace) SignSpace) (continuous_constPlus _ _)
        hopfClass =
      (SphereField.const (basisPoint 0) fun g ↦
          UnitSphere.ext (coe_basis_smul g (by norm_num))).lineClass +
        (SphereField.const (basisPoint 1) fun g ↦
          UnitSphere.ext (coe_basis_smul g (by norm_num))).lineClass := by
  have h (i j : Fin 4) (h : j ≠ i) (w : HopfSpace) :
      lineProjection (basisPoint j) (lineProjection (basisPoint i) w) = 0 := by
    have h1 : ⟪(basisPoint j : HopfSpace), (basisPoint i : HopfSpace)⟫_ℂ = 0 :=
      basis.inner_eq_zero h
    rw [lineProjection_apply, lineProjection_apply, inner_smul_right, h1, mul_zero, zero_smul]
  rw [hopfClass, pull_opBundle]
  refine of_opBundle_add hopfRho _ _ _ _ _ _ _ _ _ _ _ _ (fun y w ↦ ?_) (fun y w ↦ ?_)
    fun y w ↦ ?_
  · obtain ⟨s, rfl⟩ := ProjSpace.mk_surjective y
    exact h 0 1 (by norm_num) w
  · obtain ⟨s, rfl⟩ := ProjSpace.mk_surjective y
    exact h 1 0 (by norm_num) w
  · obtain ⟨s, rfl⟩ := ProjSpace.mk_surjective y
    exact hopfProj_plusPole w

/-- **The character of the index for the quaternionic Hopf bundle** is the second difference of the
characters of the homogeneous polynomials. -/
theorem hopfCharacter_hopfClass : hopfCharacter hopfClass =
    ((fun n ↦ (polyCharacter (n + 1) + polyCharacter (n - 1) - 2 * polyCharacter n : ℂ) : ℕ → ℂ) :
      Germ (atTop : Filter ℕ) ℂ) := by
  rw [hopfCharacter_eq, pull_hopfClass, pull_constPlus_hopfClass, map_add, map_add,
    lineCharacter_of_index SphereField.indexK_self, lineCharacter_of_index SphereField.indexK_quat,
    lineCharacter_of_index (m := id) (SphereField.indexK_const _ _),
    lineCharacter_of_index (m := id) (SphereField.indexK_const _ _)]
  refine congrArg (Germ.ofFun (l := (atTop : Filter ℕ))) (funext fun n ↦ ?_)
  change _ + _ - (_ + _) = _
  rw [two_mul]
  rfl

theorem trace_hopfRho_hopfProj (ε : ℝ) (hε : |ε| = 1) :
    LinearMap.trace ℂ HopfSpace (hopfRho TwoGroup.gen ∘ₗ (quatProj (ε, 0)).toLinearMap) =
      2 * ε := by
  have h1 : radius (ε, (0 : SignSpace)) = 1 := by
    simp [radius, Real.sqrt_sq_eq_abs, hε]
  rw [LinearMap.trace_eq_sum_inner _ basis]
  have h2 (i : Fin 4) (w : HopfSpace) : ⟪basis i, w⟫_ℂ = w.coord i := by
    rw [inner_eq]
    simp [coord_basis]
  have h3 : (0 : SignSpace).fst = 0 := rfl
  have h4 : (0 : SignSpace).snd = 0 := rfl
  have h5 (i : Fin 4) : weight TwoGroup.gen i = if (i : ℕ) < 2 then 1 else -1 := by
    simp [weight, TwoGroup.sign_gen]
  have h6 (i : Fin 4) : ⟪basis i, (hopfRho TwoGroup.gen ∘ₗ (quatProj (ε, 0)).toLinearMap)
      (basis i)⟫_ℂ = weight TwoGroup.gen i * (2⁻¹ * (1 + blockFun (ε, 0) (basis i) i)) := by
    change ⟪basis i, TwoGroup.gen • quatProj (ε, 0) (basis i)⟫_ℂ = _
    rw [h2, coord_units_smul, quatProj_apply, coord_smul, coord_add, coord_smul, coord_blockOp,
      coord_basis, ite_eq_left rfl, h1]
    simp
  simp only [h6, Fin.sum_univ_four, h5]
  simp [blockFun, coord_basis, h3, h4]
  ring

/-- The difference of the characters of the quaternionic Hopf bundle at the poles is `-4`. -/
theorem poleDifference_hopfClass : poleDifference hopfClass = -4 := by
  rw [poleDifference, hopfClass, fixedCharacter_opBundle, fixedCharacter_opBundle]
  have h1 := trace_hopfRho_hopfProj (-1) (by simp)
  have h2 := trace_hopfRho_hopfProj 1 (by simp)
  refine (congrArg₂ (· - ·) h1 h2).trans ?_
  push_cast
  norm_num

/-! ### Comparison of classes -/

/-- The homeomorphism of the one-point compactification of `ℂ²` with the sphere as an equivariant
map. -/
def fromOnePoint : OnePoint SignSpace.rep →[TwoGroup] PoleSphere SignSpace where
  toFun := onePointHomeomorph SignSpace
  map_smul' g v := by
    induction v using OnePoint.rec with
    | infty => exact (smul_plusPole g.sign).symm
    | coe v => exact onePointHomeomorph_coe_smul g.sign v

/-- The inverse of `TopComb.HopfSpace.fromOnePoint`. -/
def toOnePoint : PoleSphere SignSpace →[TwoGroup] OnePoint SignSpace.rep where
  toFun := (onePointHomeomorph SignSpace).symm
  map_smul' g q := by
    obtain ⟨v, rfl⟩ := (onePointHomeomorph SignSpace).surjective q
    refine (onePointHomeomorph SignSpace).injective ?_
    rw [Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
    exact (fromOnePoint.map_smul g v).symm

theorem continuous_fromOnePoint : Continuous fromOnePoint :=
  (onePointHomeomorph SignSpace).continuous

theorem continuous_toOnePoint : Continuous toOnePoint :=
  (onePointHomeomorph SignSpace).symm.continuous

/-- A class with restriction zero to the pole `(1, 0)` is a multiple of the Bott class. -/
theorem exists_reduced_eq (ξ : ContinuousK TwoGroup (PoleSphere SignSpace)) :
    ∃ r : repRing ℂ TwoGroup, reduced ξ =
      r • pullContinuousK toOnePoint continuous_toOnePoint (complexBottK SignSpace.rep) := by
  obtain ⟨r, hr⟩ := exists_smul_complexBottK_eq (V := SignSpace.rep)
    (u := pullContinuousK fromOnePoint continuous_fromOnePoint (reduced ξ)) (by
      refine (pullContinuousK_comp (constInfty SignSpace.rep (TrivialGSpace TwoGroup PUnit.{1}))
        continuous_const fromOnePoint continuous_fromOnePoint (reduced ξ)).symm.trans ?_
      rw [reduced, map_sub]
      refine sub_eq_zero.2 ?_
      exact pullContinuousK_comp (fromOnePoint.comp
        (constInfty SignSpace.rep (TrivialGSpace TwoGroup PUnit.{1})))
          (continuous_fromOnePoint.comp continuous_const)
            (constPlus (PoleSphere SignSpace) SignSpace) (continuous_constPlus _ _) ξ)
  refine ⟨r, ?_⟩
  rw [← pull_smul, ← hr, ← pullContinuousK_comp]
  have h : fromOnePoint.comp toOnePoint = MulActionHom.id TwoGroup :=
    MulActionHom.ext fun q ↦ (onePointHomeomorph SignSpace).apply_symm_apply q
  simp only [h]
  exact (pullContinuousK_id _).symm

/-- **The character of the index is determined by the difference of the characters at the poles.**
-/
theorem hopfCharacter_mul_poleDifference (ξ η : ContinuousK TwoGroup (PoleSphere SignSpace)) :
    ((poleDifference η : ℂ) : Germ (atTop : Filter ℕ) ℂ) * hopfCharacter ξ =
      ((poleDifference ξ : ℂ) : Germ (atTop : Filter ℕ) ℂ) * hopfCharacter η := by
  obtain ⟨r, hr⟩ := exists_reduced_eq ξ
  obtain ⟨t, ht⟩ := exists_reduced_eq η
  rw [← fixedCharacter_minusPole_reduced ξ, ← fixedCharacter_minusPole_reduced η, hopfCharacter,
    hopfCharacter, hr, ht, pull_smul, pull_smul, lineCharacter_smul, lineCharacter_smul,
    fixedCharacter_smul, fixedCharacter_smul]
  generalize lineCharacter _ = a
  generalize fixedCharacter TwoGroup.gen (minusPole SignSpace) _ _ = b
  induction a using Germ.inductionOn with | _ a
  refine congrArg (Germ.ofFun (l := (atTop : Filter ℕ))) (funext fun n ↦ ?_)
  change _ * b * (_ * a n) = _ * b * (_ * a n)
  ring

/-- **The character of the index for a class `ξ`.** For large odd `n` the product of the character
with `-4` is `n + 2` times the difference of the characters of `ξ` at the poles. -/
theorem neg_four_mul_hopfCharacter (ξ : ContinuousK TwoGroup (PoleSphere SignSpace)) (a : ℕ → ℂ)
    (ha : hopfCharacter ξ = (a : Germ (atTop : Filter ℕ) ℂ)) :
    ∀ᶠ n in atTop, Odd n → -4 * a n = poleDifference ξ * (n + 2) := by
  have h := hopfCharacter_mul_poleDifference ξ hopfClass
  rw [ha, hopfCharacter_hopfClass, poleDifference_hopfClass] at h
  have h1 : ∀ᶠ n in atTop, -4 * a n =
      poleDifference ξ * (polyCharacter (n + 1) + polyCharacter (n - 1) - 2 * polyCharacter n) :=
    Germ.coe_eq.1 h
  filter_upwards [h1] with n hn hodd
  rw [hn]
  have h2 := polyCharacter_second_difference hodd
  congr 1
  exact_mod_cast h2

end TopComb.HopfSpace
