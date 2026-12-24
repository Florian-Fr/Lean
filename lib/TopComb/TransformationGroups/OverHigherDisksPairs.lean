module

public import TopComb.TransformationGroups.OverHigherDisksUnitary
public import TopComb.TransformationGroups.OverHigherDisksExhaust
public import TopComb.TransformationGroups.SecondClassificationSections
public import TauCeti.AlgebraicTopology.FundamentalGroup.Product
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.HigherHomotopy

/-!
# `π₃(U(2)) ≅ ℤ` and `[D³, S²; U(2), U(1) × U(1)] ≅ π₃(U(2))`

For Exercise V.9 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 295. `U(2)` is homeomorphic to `S¹ × SU(2)`, so the class of `S³ ≅ SU(2) ⊆ U(2)` generates
`π₃(U(2)) ≅ ℤ` freely (`TopComb.homotopyGroupUnitaryTwoEquiv`).

The maps of pairs `(D³, S²) → (U(2), U(1) × U(1))`, `U(1) × U(1)` the diagonal matrices, are up to
homotopy of pairs the powers of `D³ → D³/S² ≅ S³ ≅ SU(2)`
(`TopComb.bijective_ballPowerClass`). So `[D³, S²; U(2), U(1) × U(1)] ≅ π₃(U(2))`
(`TopComb.pairClassesUnitaryEquiv`): this is the set `[X, B; N, S]` of Corollary V.7.3 for
`X = D³`, `N = U(2)`, `S = U(1) × U(1)`.
-/

@[expose] public section

noncomputable section

open Set Metric Function Matrix Module Topology TauCeti unitInterval

namespace TopComb

open scoped Topology.Homotopy

/-- The disk `D³`. -/
local notation "𝔻³" => closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The sphere `S²`. -/
local notation "𝕊²" => sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1

/-! ### `U(2)`, `SU(2)` and the diagonal matrices -/

/-- **The subgroup `U(1) × U(1)` of diagonal matrices** in `U(2)`. -/
def diagonalTorus : Subgroup (unitaryGroup (Fin 2) ℂ) where
  carrier := {g | g.1 0 1 = 0 ∧ g.1 1 0 = 0}
  one_mem' := ⟨by simp, by simp⟩
  mul_mem' {g h} hg hh := by
    refine ⟨?_, ?_⟩
    · change (g.1 * h.1) 0 1 = 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, hg.1, hh.1, mul_zero, zero_mul, add_zero]
    · change (g.1 * h.1) 1 0 = 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, hg.2, hh.2, mul_zero, zero_mul, add_zero]
  inv_mem' {g} hg := by
    refine ⟨?_, ?_⟩
    · change g.1ᴴ 0 1 = 0
      rw [conjTranspose_apply, hg.2, star_zero]
    · change g.1ᴴ 1 0 = 0
      rw [conjTranspose_apply, hg.1, star_zero]

theorem mem_diagonalTorus_iff {g : unitaryGroup (Fin 2) ℂ} :
    g ∈ diagonalTorus ↔ g.1 0 1 = 0 ∧ g.1 1 0 = 0 :=
  Iff.rfl

/-- The inclusion `SU(2) → U(2)`. -/
def specialToUnitary : specialUnitaryGroup (Fin 2) ℂ →* unitaryGroup (Fin 2) ℂ where
  toFun u := ⟨u.1, (mem_specialUnitaryGroup_iff.1 u.2).1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem coe_specialToUnitary (u : specialUnitaryGroup (Fin 2) ℂ) : (specialToUnitary u).1 = u.1 :=
  rfl

theorem continuous_specialToUnitary : Continuous specialToUnitary :=
  continuous_subtype_val.subtype_mk _

theorem continuous_circle_coe : Continuous fun z : Circle => (z : ℂ) :=
  continuous_subtype_val (p := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ)

theorem circle_mul_star (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  rw [Complex.star_def, Complex.mul_conj', Circle.norm_coe]
  norm_num

/-- The diagonal matrix `diag(z, w)` for `z, w ∈ S¹`. -/
def torusMatrix (p : Circle × Circle) : unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal ![(p.1 : ℂ), (p.2 : ℂ)], by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    funext i
    fin_cases i
    · exact circle_mul_star p.1
    · exact circle_mul_star p.2⟩

theorem coe_torusMatrix (p : Circle × Circle) :
    (torusMatrix p).1 = Matrix.diagonal ![(p.1 : ℂ), (p.2 : ℂ)] :=
  rfl

theorem continuous_torusMatrix : Continuous torusMatrix := by
  refine Continuous.subtype_mk (Continuous.matrix_diagonal (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact continuous_circle_coe.comp continuous_fst
  · exact continuous_circle_coe.comp continuous_snd

theorem torusMatrix_mem (p : Circle × Circle) : torusMatrix p ∈ diagonalTorus := by
  rw [mem_diagonalTorus_iff, coe_torusMatrix]
  exact ⟨diagonal_apply_ne _ (by decide), diagonal_apply_ne _ (by decide)⟩

theorem torusMatrix_mul (p q : Circle × Circle) :
    torusMatrix p * torusMatrix q = torusMatrix (p * q) := by
  apply Subtype.ext
  change (torusMatrix p).1 * (torusMatrix q).1 = _
  rw [coe_torusMatrix, coe_torusMatrix, coe_torusMatrix, diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem torusMatrix_one : torusMatrix 1 = 1 := by
  apply Subtype.ext
  rw [coe_torusMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem det_torusMatrix (p : Circle × Circle) : (torusMatrix p).1.det = p.1 * p.2 := by
  rw [coe_torusMatrix, det_diagonal, Fin.prod_univ_two]
  rfl

theorem norm_det_unitary (u : unitaryGroup (Fin 2) ℂ) : ‖u.1.det‖ = 1 := by
  have h := congrArg Matrix.det (mem_unitaryGroup_iff'.1 u.2)
  rw [star_eq_conjTranspose, det_mul, det_conjTranspose, det_one, Complex.star_def,
    Complex.conj_mul'] at h
  have h2 : ‖u.1.det‖ ^ 2 = 1 := by exact_mod_cast h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- The determinant `U(2) → S¹`. -/
def unitaryDet : C(unitaryGroup (Fin 2) ℂ, Circle) :=
  ⟨fun u => ⟨u.1.det, mem_sphere_zero_iff_norm.2 (norm_det_unitary u)⟩,
    continuous_subtype_val.matrix_det.subtype_mk _⟩

theorem coe_unitaryDet (u : unitaryGroup (Fin 2) ℂ) : (unitaryDet u : ℂ) = u.1.det :=
  rfl

theorem unitaryDet_specialToUnitary (v : specialUnitaryGroup (Fin 2) ℂ) :
    unitaryDet (specialToUnitary v) = 1 :=
  Circle.ext (mem_specialUnitaryGroup_iff.1 v.2).2

theorem unitaryDet_torusMatrix_mul (p : Circle × Circle) (u : unitaryGroup (Fin 2) ℂ) :
    unitaryDet (torusMatrix p * u) = p.1 * p.2 * unitaryDet u := by
  apply Circle.ext
  rw [coe_unitaryDet, Circle.coe_mul, Circle.coe_mul, coe_unitaryDet, ← det_torusMatrix]
  exact det_mul _ _

/-- **The retraction `U(2) → SU(2)`**, `u ↦ diag(det u⁻¹, 1) u`. -/
def unitaryRetraction : C(unitaryGroup (Fin 2) ℂ, specialUnitaryGroup (Fin 2) ℂ) :=
  ⟨fun u => ⟨(torusMatrix ((unitaryDet u)⁻¹, 1) * u).1, mem_specialUnitaryGroup_iff.2
      ⟨(torusMatrix ((unitaryDet u)⁻¹, 1) * u).2, by
        have h2 : unitaryDet (torusMatrix ((unitaryDet u)⁻¹, 1) * u) = 1 := by
          rw [unitaryDet_torusMatrix_mul, mul_one, inv_mul_cancel]
        exact congrArg (fun z : Circle => (z : ℂ)) h2⟩⟩,
    (continuous_subtype_val.comp ((continuous_torusMatrix.comp
      (unitaryDet.continuous.inv.prodMk continuous_const)).mul continuous_id)).subtype_mk _⟩

theorem specialToUnitary_unitaryRetraction (u : unitaryGroup (Fin 2) ℂ) :
    specialToUnitary (unitaryRetraction u) = torusMatrix ((unitaryDet u)⁻¹, 1) * u :=
  rfl

theorem unitaryRetraction_specialToUnitary (v : specialUnitaryGroup (Fin 2) ℂ) :
    unitaryRetraction (specialToUnitary v) = v := by
  apply Subtype.ext
  change (torusMatrix ((unitaryDet (specialToUnitary v))⁻¹, 1) * specialToUnitary v).1 = v.1
  rw [unitaryDet_specialToUnitary, inv_one]
  change (torusMatrix 1 * specialToUnitary v).1 = v.1
  rw [torusMatrix_one, one_mul, coe_specialToUnitary]

/-- **`U(2) ≅ S¹ × SU(2)`**, `u ↦ (det u, diag(det u⁻¹, 1) u)`. -/
def unitaryTwoHomeomorph :
    unitaryGroup (Fin 2) ℂ ≃ₜ Circle × specialUnitaryGroup (Fin 2) ℂ where
  toFun u := (unitaryDet u, unitaryRetraction u)
  invFun p := torusMatrix (p.1, 1) * specialToUnitary p.2
  left_inv u := by
    change torusMatrix (unitaryDet u, 1) * specialToUnitary (unitaryRetraction u) = u
    rw [specialToUnitary_unitaryRetraction, ← mul_assoc, torusMatrix_mul, Prod.mk_mul_mk,
      mul_inv_cancel, one_mul]
    exact (congrArg (· * u) torusMatrix_one).trans (one_mul u)
  right_inv p := by
    have h : unitaryDet (torusMatrix (p.1, 1) * specialToUnitary p.2) = p.1 := by
      rw [unitaryDet_torusMatrix_mul, unitaryDet_specialToUnitary, mul_one, mul_one]
    refine Prod.ext h (Subtype.ext ?_)
    change (torusMatrix ((unitaryDet _)⁻¹, 1) * (torusMatrix (p.1, 1) * _)).1 = p.2.1
    rw [h, ← mul_assoc, torusMatrix_mul, Prod.mk_mul_mk, inv_mul_cancel, one_mul]
    exact congrArg Subtype.val ((congrArg (· * specialToUnitary p.2) torusMatrix_one).trans
      (one_mul _))
  continuous_toFun := unitaryDet.continuous.prodMk unitaryRetraction.continuous
  continuous_invFun := (continuous_torusMatrix.comp (continuous_fst.prodMk continuous_const)).mul
    (continuous_specialToUnitary.comp continuous_snd)

/-! ### `π₃(U(2)) ≅ ℤ` -/

/-- The inclusion `SU(2) → U(2)` as a map. -/
def specialToUnitaryMap : C(specialUnitaryGroup (Fin 2) ℂ, unitaryGroup (Fin 2) ℂ) :=
  ⟨specialToUnitary, continuous_specialToUnitary⟩

/-- The class of `S³ ≅ SU(2) ⊆ U(2)` in `π₃(U(2), 1)`. -/
def unitaryGenerator : HomotopyGroup (Fin (1 + 2)) (unitaryGroup (Fin 2) ℂ) 1 :=
  HomotopyGroup.map specialToUnitaryMap (map_one specialToUnitary) (cubeClass cubeSU)

/-- **`SU(2) → U(2)` induces an isomorphism of `π₃`.** -/
theorem bijective_map_specialToUnitary : Bijective
    (HomotopyGroup.map (N := Fin (1 + 2)) specialToUnitaryMap (map_one specialToUnitary)) := by
  have hr : unitaryRetraction 1 = 1 :=
    (congrArg _ (map_one specialToUnitary).symm).trans (unitaryRetraction_specialToUnitary 1)
  have hleft : LeftInverse (HomotopyGroup.map (N := Fin (1 + 2)) unitaryRetraction hr)
      (HomotopyGroup.map specialToUnitaryMap (map_one specialToUnitary)) := fun a =>
    HomotopyGroup.map_map_of_comp_eq_id _ _ _ _
      (ContinuousMap.ext unitaryRetraction_specialToUnitary) a
  have hinj : Injective (HomotopyGroup.map (N := Fin (1 + 2)) unitaryRetraction hr) := by
    have h1 : unitaryTwoHomeomorph 1 = ((1, 1) : Circle × specialUnitaryGroup (Fin 2) ℂ) :=
      Prod.ext ((congrArg _ (map_one specialToUnitary).symm).trans
        (unitaryDet_specialToUnitary 1)) hr
    intro a b hab
    apply (HomotopyGroup.homeomorphEquivOfEq (N := Fin (1 + 2)) unitaryTwoHomeomorph h1).injective
    apply (HomotopyGroup.prodEquiv (N := Fin (1 + 2)) (1 : Circle)
      (1 : specialUnitaryGroup (Fin 2) ℂ)).injective
    refine Prod.ext ?_ ?_
    · have : Nontrivial (Fin (1 + 2)) := ⟨0, 1, by decide⟩
      exact Subsingleton.elim (α := HomotopyGroup (Fin (1 + 2)) Circle 1) _ _
    · rw [HomotopyGroup.prodEquiv_apply, HomotopyGroup.prodEquiv_apply]
      change HomotopyGroup.map _ _ (HomotopyGroup.map _ _ a) =
        HomotopyGroup.map _ _ (HomotopyGroup.map _ _ b)
      rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
      exact hab
  exact ⟨hleft.injective, fun a => ⟨_, hinj (hleft _)⟩⟩

/-- **`π₃(U(2)) ≅ ℤ`**: `d ↦ [S³ ≅ SU(2) ⊆ U(2)]^d` is bijective. -/
theorem bijective_unitaryGenerator_zpow : Bijective fun d : ℤ => unitaryGenerator ^ d := by
  have h : (fun d : ℤ => unitaryGenerator ^ d) =
      HomotopyGroup.map (N := Fin (1 + 2)) specialToUnitaryMap (map_one specialToUnitary) ∘
        fun d : ℤ => cubeClass cubeSU ^ d := by
    funext d
    exact (map_zpow (HomotopyGroup.mapHom (N := Fin (1 + 2)) specialToUnitaryMap
      (map_one specialToUnitary)) (cubeClass cubeSU) d).symm
  rw [h]
  exact bijective_map_specialToUnitary.comp bijective_zmultiplesHom_cubeSU

/-- **The isomorphism `ℤ ≅ π₃(U(2), 1)`**, `d ↦ [S³ ≅ SU(2) ⊆ U(2)]^d`. -/
def homotopyGroupUnitaryTwoEquiv :
    Multiplicative ℤ ≃* HomotopyGroup (Fin 3) (unitaryGroup (Fin 2) ℂ) 1 :=
  MulEquiv.ofBijective (zpowersHom _ unitaryGenerator) bijective_unitaryGenerator_zpow

theorem homotopyGroupUnitaryTwoEquiv_ofAdd (d : ℤ) :
    homotopyGroupUnitaryTwoEquiv (Multiplicative.ofAdd d) = unitaryGenerator ^ d :=
  rfl

/-! ### `[D³, S²; U(2), U(1) × U(1)] ≅ π₃(U(2))` -/

section Pairs

/-- The boundary `S²` of `D³`. -/
def ballBoundary : Set 𝔻³ :=
  {x | ‖x.1‖ = 1}

/-- The inclusion `S² → D³`. -/
def sphereToBall : C(𝕊², 𝔻³) :=
  ⟨fun b => ⟨b.1, sphere_subset_closedBall b.2⟩, continuous_subtype_val.subtype_mk _⟩

theorem norm_sphereToBall (b : 𝕊²) : ‖(sphereToBall b).1‖ = 1 :=
  mem_sphere_zero_iff_norm.1 b.2

theorem exists_sphereToBall_eq {x : 𝔻³} (hx : ‖x.1‖ = 1) : ∃ b, sphereToBall b = x :=
  ⟨⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩, rfl⟩

theorem isClosedEmbedding_sphereToBall : IsClosedEmbedding sphereToBall :=
  sphereToBall.continuous.isClosedEmbedding fun _ _ h =>
    Subtype.ext (congrArg (fun x : 𝔻³ => x.1) h)

/-- A map to `S¹` from a simply connected, locally path connected space is `e^{ia}`. -/
theorem exists_circle_lift {J : Type*} [TopologicalSpace J] [SimplyConnectedSpace J]
    [LocallyPathConnectedSpace J] (c : C(J, Circle)) :
    ∃ a : C(J, ℝ), ∀ x, Circle.exp (a x) = c x := by
  obtain ⟨x₀⟩ : Nonempty J := inferInstance
  obtain ⟨a₀, ha₀⟩ := Circle.exp_surjective (c x₀)
  obtain ⟨a, ⟨-, ha⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts c x₀ a₀ ha₀
  exact ⟨a, congrFun ha⟩

/-- A diagonal unitary matrix is `diag(z, w)` with `z, w ∈ S¹`. -/
theorem exists_torusMatrix_eq {J : Type*} [TopologicalSpace J]
    (F : C(J, unitaryGroup (Fin 2) ℂ)) (hF : ∀ x, F x ∈ diagonalTorus) :
    ∃ c : C(J, Circle × Circle), ∀ x, F x = torusMatrix (c x) := by
  have hn : ∀ x, ‖(F x).1 0 0‖ = 1 ∧ ‖(F x).1 1 1‖ = 1 := fun x => by
    have h := mem_unitaryGroup_iff.1 (F x).2
    obtain ⟨h1, h2⟩ := mem_diagonalTorus_iff.1 (hF x)
    have h3 := congrFun (congrFun h 0) 0
    have h4 := congrFun (congrFun h 1) 1
    rw [star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      conjTranspose_apply, one_apply_eq, Complex.star_def, Complex.mul_conj'] at h3 h4
    rw [h1, zero_mul, add_zero] at h3
    rw [h2, norm_zero, Complex.ofReal_zero, zero_pow two_ne_zero, zero_add,
      Complex.mul_conj'] at h4
    have h3' : ‖(F x).1 0 0‖ ^ 2 = 1 := by exact_mod_cast h3
    have h4' : ‖(F x).1 1 1‖ ^ 2 = 1 := by exact_mod_cast h4
    exact ⟨(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3',
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h4'⟩
  have hc : ∀ i, Continuous fun x => (F x).1 i i := fun i =>
    (continuous_subtype_val.comp F.continuous).matrix_elem i i
  refine ⟨⟨fun x => (⟨(F x).1 0 0, mem_sphere_zero_iff_norm.2 (hn x).1⟩,
    ⟨(F x).1 1 1, mem_sphere_zero_iff_norm.2 (hn x).2⟩), ((hc 0).subtype_mk _).prodMk
      ((hc 1).subtype_mk _)⟩, fun x => Subtype.ext ?_⟩
  obtain ⟨h1, h2⟩ := mem_diagonalTorus_iff.1 (hF x)
  rw [coe_torusMatrix]
  ext i j
  fin_cases i <;> fin_cases j
  · exact (diagonal_apply_eq _ _).symm
  · exact h1.trans (diagonal_apply_ne _ (by decide)).symm
  · exact h2.trans (diagonal_apply_ne _ (by decide)).symm
  · exact (diagonal_apply_eq _ _).symm

/-- `diag(e^{ia}, e^{ib})`. -/
def expTorus (p : ℝ × ℝ) : unitaryGroup (Fin 2) ℂ :=
  torusMatrix (Circle.exp p.1, Circle.exp p.2)

theorem continuous_expTorus : Continuous expTorus :=
  continuous_torusMatrix.comp ((Circle.exp.continuous.comp continuous_fst).prodMk
    (Circle.exp.continuous.comp continuous_snd))

theorem expTorus_mem (p : ℝ × ℝ) : expTorus p ∈ diagonalTorus :=
  torusMatrix_mem _

theorem expTorus_zero : expTorus (0, 0) = 1 := by
  rw [expTorus, Circle.exp_zero]
  exact torusMatrix_one

theorem expTorus_mul_neg (a b : ℝ) : expTorus (a, b) * expTorus (-a, -b) = 1 := by
  rw [expTorus, expTorus, torusMatrix_mul, Prod.mk_mul_mk, ← Circle.exp_add, ← Circle.exp_add,
    add_neg_cancel, add_neg_cancel, Circle.exp_zero]
  exact torusMatrix_one

/-- A map `F : J → U(2)` with diagonal values is `diag(e^{ia}, e^{ib})`, for a simply connected and
locally path connected space `J`. -/
theorem exists_expTorus_eq {J : Type*} [TopologicalSpace J] [SimplyConnectedSpace J]
    [LocallyPathConnectedSpace J] (F : C(J, unitaryGroup (Fin 2) ℂ))
    (hF : ∀ x, F x ∈ diagonalTorus) :
    ∃ a b : C(J, ℝ), ∀ x, F x = expTorus (a x, b x) := by
  obtain ⟨c, hc⟩ := exists_torusMatrix_eq F hF
  obtain ⟨a, ha⟩ := exists_circle_lift (ContinuousMap.fst.comp c)
  obtain ⟨b, hb⟩ := exists_circle_lift (ContinuousMap.snd.comp c)
  refine ⟨a, b, fun x => ?_⟩
  rw [hc, expTorus]
  exact congrArg torusMatrix (Prod.ext (ha x).symm (hb x).symm)

/-- Pairs `(D³, S²) → (U(2), U(1) × U(1))`. -/
abbrev BallPairMap : Type :=
  PairMap 𝔻³ (unitaryGroup (Fin 2) ℂ) (ballBoundary)
    (diagonalTorus : Set (unitaryGroup (Fin 2) ℂ))

/-- **`[D³, S²; U(2), U(1) × U(1)]`.** -/
abbrev BallPairClasses : Type :=
  PairClasses 𝔻³ (unitaryGroup (Fin 2) ℂ) (ballBoundary)
    (diagonalTorus : Set (unitaryGroup (Fin 2) ℂ))

/-- The map `(D³, S²) → (U(2), 1)`, the `d`-th power of `D³ → D³/S² ≅ S³ ≅ SU(2) ⊆ U(2)`. -/
def ballPower (d : ℤ) : BallPairMap :=
  ⟨⟨fun x => specialToUnitary (sphereSU (ballPinch x) ^ d), continuous_specialToUnitary.comp
      ((continuous_zpow d).comp (sphereSU.continuous.comp ballPinch.continuous))⟩,
    fun x hx => by
      change specialToUnitary (sphereSU (ballPinch x) ^ d) ∈ diagonalTorus
      rw [ballPinch_of_norm_eq_one hx, sphereSU_northPole, _root_.one_zpow, map_one]
      exact one_mem _⟩

theorem ballPower_apply (d : ℤ) (x : 𝔻³) :
    (ballPower d).1 x = specialToUnitary (sphereSU (ballPinch x) ^ d) :=
  rfl

theorem ballPower_of_norm_eq_one (d : ℤ) {x : 𝔻³} (hx : ‖x.1‖ = 1) : (ballPower d).1 x = 1 := by
  rw [ballPower_apply, ballPinch_of_norm_eq_one hx, sphereSU_northPole, _root_.one_zpow, map_one]

/-- A homotopy of pairs from its values. -/
theorem ballPair_homotopic {f f' : BallPairMap} (F : C(I × 𝔻³, unitaryGroup (Fin 2) ℂ))
    (h0 : ∀ x, F (0, x) = f.1 x) (h1 : ∀ x, F (1, x) = f'.1 x)
    (hS : ∀ t x, ‖x.1‖ = 1 → F (t, x) ∈ diagonalTorus) :
    ContinuousMap.HomotopicWith f.1 f'.1 fun h => MapsTo h ballBoundary
      (diagonalTorus : Set (unitaryGroup (Fin 2) ℂ)) :=
  ⟨⟨⟨F, h0, h1⟩, fun t x hx => hS t x hx⟩⟩

/-- **Every map of pairs `(D³, S²) → (U(2), U(1) × U(1))` is homotopic to a power of
`D³ → D³/S² ≅ SU(2)`.** -/
theorem exists_homotopic_ballPower (f : BallPairMap) :
    ∃ d : ℤ, ContinuousMap.HomotopicWith f.1 (ballPower d).1 fun h => MapsTo h ballBoundary
      (diagonalTorus : Set (unitaryGroup (Fin 2) ℂ)) := by
  have : SimplyConnectedSpace 𝕊² := simplyConnectedSpace_euclideanSphere le_rfl
  have : LocallyPathConnectedSpace 𝕊² := locallyPathConnectedSpace_euclideanSphere 2
  have : ContractibleSpace 𝔻³ :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : LocallyPathConnectedSpace 𝔻³ := (convex_closedBall _ _).locallyPathConnectedSpace
  obtain ⟨a, b, hab⟩ := exists_expTorus_eq (f.1.comp sphereToBall)
    fun x => f.2 (norm_sphereToBall x)
  obtain ⟨A, hA⟩ := ContinuousMap.exists_extension isClosedEmbedding_sphereToBall a
  obtain ⟨B, hB⟩ := ContinuousMap.exists_extension isClosedEmbedding_sphereToBall b
  let F₁ : C(I × 𝔻³, unitaryGroup (Fin 2) ℂ) :=
    ⟨fun p => f.1 p.2 * expTorus (-(p.1.1 * A p.2), -(p.1.1 * B p.2)),
      (f.1.continuous.comp continuous_snd).mul (continuous_expTorus.comp (by fun_prop))⟩
  have hF₁ : ∀ t x, F₁ (t, x) = f.1 x * expTorus (-(t.1 * A x), -(t.1 * B x)) := fun _ _ => rfl
  have hF₁S : ∀ x : 𝔻³, ‖x.1‖ = 1 → F₁ (1, x) = 1 := fun x hx => by
    obtain ⟨y, rfl⟩ := exists_sphereToBall_eq hx
    have h1 : A (sphereToBall y) = a y := ContinuousMap.congr_fun hA y
    have h2 : B (sphereToBall y) = b y := ContinuousMap.congr_fun hB y
    have h3 : f.1 (sphereToBall y) = expTorus (a y, b y) := hab y
    rw [hF₁, Icc.coe_one, one_mul, one_mul, h1, h2, h3, expTorus_mul_neg]
  let f₁ : BallPairMap := ⟨⟨fun x => F₁ (1, x), by fun_prop⟩, fun x hx => by
    change F₁ (1, x) ∈ diagonalTorus
    rw [hF₁S x hx]
    exact one_mem _⟩
  have h1 : ContinuousMap.HomotopicWith f.1 f₁.1 fun h => MapsTo h ballBoundary
      (diagonalTorus : Set (unitaryGroup (Fin 2) ℂ)) := by
    refine ballPair_homotopic F₁ (fun x => ?_) (fun x => rfl)
      fun t x hx => mul_mem (f.2 hx) (expTorus_mem _)
    rw [hF₁, Icc.coe_zero, zero_mul, zero_mul, neg_zero, expTorus_zero, mul_one]
  obtain ⟨c, hc⟩ := exists_circle_lift (unitaryDet.comp f₁.1)
  have hc' : ∀ x, Circle.exp (c x) = unitaryDet (F₁ (1, x)) := hc
  let F₂ : C(I × 𝔻³, unitaryGroup (Fin 2) ℂ) :=
    ⟨fun p => torusMatrix (Circle.exp (-(p.1.1 * c p.2)), 1) * F₁ (1, p.2),
      (continuous_torusMatrix.comp ((Circle.exp.continuous.comp (by fun_prop)).prodMk
        continuous_const)).mul (by fun_prop)⟩
  have hF₂ : ∀ t x, F₂ (t, x) = torusMatrix (Circle.exp (-(t.1 * c x)), 1) * F₁ (1, x) :=
    fun _ _ => rfl
  have hF₂' : ∀ x, F₂ (1, x) = specialToUnitary (unitaryRetraction (F₁ (1, x))) := fun x => by
    rw [hF₂, Icc.coe_one, one_mul, Circle.exp_neg, hc', specialToUnitary_unitaryRetraction]
  let u : C(𝔻³, specialUnitaryGroup (Fin 2) ℂ) :=
    unitaryRetraction.comp ⟨fun x => F₁ (1, x), by fun_prop⟩
  have hu : ∀ x : 𝔻³, ‖x.1‖ = 1 → u x = 1 := fun x hx => by
    change unitaryRetraction (F₁ (1, x)) = 1
    rw [hF₁S x hx, ← map_one specialToUnitary, unitaryRetraction_specialToUnitary]
  let f₂ : BallPairMap := ⟨specialToUnitaryMap.comp u, fun x hx => by
    change specialToUnitary (u x) ∈ diagonalTorus
    rw [hu x hx, map_one]
    exact one_mem _⟩
  have h2 : ContinuousMap.HomotopicWith f₁.1 f₂.1 fun h => MapsTo h ballBoundary
      (diagonalTorus : Set (unitaryGroup (Fin 2) ℂ)) := by
    refine ballPair_homotopic F₂ (fun x => ?_) hF₂' fun t x hx =>
      mul_mem (torusMatrix_mem _) (f₁.2 hx)
    rw [hF₂, Icc.coe_zero, zero_mul, neg_zero, Circle.exp_zero]
    exact (congrArg (· * F₁ (1, x)) torusMatrix_one).trans (one_mul _)
  obtain ⟨d, H, H0, H1, HS⟩ := exists_homotopy_ballSU_zpow u hu
  refine ⟨d, (h1.trans h2).trans (ballPair_homotopic (specialToUnitaryMap.comp H)
    (fun x => congrArg specialToUnitary (H0 x)) (fun x => congrArg specialToUnitary (H1 x))
    fun t x hx => ?_)⟩
  change specialToUnitary (H (t, x)) ∈ diagonalTorus
  rw [HS t x hx, map_one]
  exact one_mem _

/-- **Extension of phases**: a map `a : S² × I → ℝ` with `e^{ia} = 1` on `S² × {0, 1}` extends to
`D³ × I` with `e^{iA} = 1` on `D³ × {0, 1}`. -/
theorem exists_phase_extension (a : C(I × 𝕊², ℝ)) (h0 : ∀ b, Circle.exp (a (0, b)) = 1)
    (h1 : ∀ b, Circle.exp (a (1, b)) = 1) :
    ∃ A : C(I × 𝔻³, ℝ), (∀ t b, A (t, sphereToBall b) = a (t, b)) ∧
      (∀ x, Circle.exp (A (0, x)) = 1) ∧ ∀ x, Circle.exp (A (1, x)) = 1 := by
  have : SimplyConnectedSpace 𝕊² := simplyConnectedSpace_euclideanSphere le_rfl
  let b₀ : 𝕊² := TauCeti.sphereNorthPole 2
  have hconst : ∀ t : I, (∀ b, Circle.exp (a (t, b)) = 1) → ∀ b, a (t, b) = a (t, b₀) :=
    fun t ht b => Circle.isCoveringMap_exp.const_of_comp (g := fun b => a (t, b)) (by fun_prop)
      (fun b b' => (ht b).trans (ht b').symm) b b₀
  obtain ⟨E, hE⟩ := ContinuousMap.exists_extension (X₁ := I × 𝕊²) (X := I × 𝔻³)
    (e := Prod.map id sphereToBall)
    (IsClosedEmbedding.id.prodMap isClosedEmbedding_sphereToBall) a
  have hE' : ∀ t b, E (t, sphereToBall b) = a (t, b) := fun t b => ContinuousMap.congr_fun hE (t, b)
  refine ⟨⟨fun p => E p - ((1 - p.1.1) * (E (0, p.2) - a (0, b₀)) +
    p.1.1 * (E (1, p.2) - a (1, b₀))), by fun_prop⟩, fun t b => ?_, fun x => ?_, fun x => ?_⟩
  · change E (t, sphereToBall b) - ((1 - t.1) * (E (0, sphereToBall b) - a (0, b₀)) +
      t.1 * (E (1, sphereToBall b) - a (1, b₀))) = _
    rw [hE', hE', hE', hconst 0 h0 b, hconst 1 h1 b]
    ring
  · change Circle.exp (E (0, x) - ((1 - (0 : I).1) * (E (0, x) - a (0, b₀)) +
      (0 : I).1 * (E (1, x) - a (1, b₀)))) = 1
    rw [Icc.coe_zero, ← h0 b₀]
    congr 1
    ring
  · change Circle.exp (E (1, x) - ((1 - (1 : I).1) * (E (0, x) - a (0, b₀)) +
      (1 : I).1 * (E (1, x) - a (1, b₀)))) = 1
    rw [Icc.coe_one, ← h1 b₀]
    congr 1
    ring

/-- **Distinct powers are not homotopic**: if the `d`-th and the `d'`-th power of
`D³ → D³/S² ≅ SU(2)` are homotopic as maps of pairs `(D³, S²) → (U(2), U(1) × U(1))`, then
`d = d'`. -/
theorem eq_of_homotopic_ballPower {d d' : ℤ}
    (h : ContinuousMap.HomotopicWith (ballPower d).1 (ballPower d').1 fun h => MapsTo h ballBoundary
      (diagonalTorus : Set (unitaryGroup (Fin 2) ℂ))) : d = d' := by
  obtain ⟨K⟩ := h
  have : SimplyConnectedSpace 𝕊² := simplyConnectedSpace_euclideanSphere le_rfl
  have : LocallyPathConnectedSpace 𝕊² := locallyPathConnectedSpace_euclideanSphere 2
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : SimplyConnectedSpace (I × 𝕊²) := inferInstance
  have hK0 : ∀ x, K (0, x) = (ballPower d).1 x := K.apply_zero
  have hK1 : ∀ x, K (1, x) = (ballPower d').1 x := K.apply_one
  have hKS : ∀ t x, ‖x.1‖ = 1 → K (t, x) ∈ diagonalTorus := fun t x hx => K.prop' t hx
  -- the phases on the boundary
  obtain ⟨c, hc⟩ := exists_torusMatrix_eq
    (K.toHomotopy.toContinuousMap.comp (ContinuousMap.prodMap (ContinuousMap.id I) sphereToBall))
    fun p => hKS p.1 _ (norm_sphereToBall p.2)
  have hc' : ∀ t b, K (t, sphereToBall b) = torusMatrix (c (t, b)) := fun t b => hc (t, b)
  have hinj : ∀ q : Circle × Circle, torusMatrix q = 1 → q = 1 := fun q hq => by
    have h1 := congrArg Subtype.val hq
    rw [coe_torusMatrix] at h1
    have h2 := congrFun (congrFun h1 0) 0
    have h3 := congrFun (congrFun h1 1) 1
    rw [diagonal_apply_eq] at h2 h3
    exact Prod.ext (Circle.ext h2) (Circle.ext h3)
  have hc0 : ∀ b, c (0, b) = 1 := fun b => hinj _ (by
    rw [← hc', hK0, ballPower_of_norm_eq_one _ (norm_sphereToBall b)])
  have hc1 : ∀ b, c (1, b) = 1 := fun b => hinj _ (by
    rw [← hc', hK1, ballPower_of_norm_eq_one _ (norm_sphereToBall b)])
  obtain ⟨a, ha⟩ := exists_circle_lift (ContinuousMap.fst.comp c)
  obtain ⟨b, hb⟩ := exists_circle_lift (ContinuousMap.snd.comp c)
  obtain ⟨A, hA, hA0, hA1⟩ := exists_phase_extension a
    (fun y => (ha (0, y)).trans (congrArg Prod.fst (hc0 y)))
    (fun y => (ha (1, y)).trans (congrArg Prod.fst (hc1 y)))
  obtain ⟨B, hB, hB0, hB1⟩ := exists_phase_extension b
    (fun y => (hb (0, y)).trans (congrArg Prod.snd (hc0 y)))
    (fun y => (hb (1, y)).trans (congrArg Prod.snd (hc1 y)))
  -- the homotopy with values in `SU(2)`, equal to `1` on the boundary
  have hKc : Continuous K := K.toHomotopy.continuous
  let L : C(I × 𝔻³, specialUnitaryGroup (Fin 2) ℂ) :=
    unitaryRetraction.comp ⟨fun p => K p * expTorus (-A p, -B p),
      hKc.mul (continuous_expTorus.comp (by fun_prop))⟩
  have hL : ∀ p, L p = unitaryRetraction (K p * expTorus (-A p, -B p)) := fun _ => rfl
  have hone : ∀ t x, Circle.exp (A (t, x)) = 1 → Circle.exp (B (t, x)) = 1 →
      expTorus (-A (t, x), -B (t, x)) = 1 := fun t x h1 h2 => by
    rw [expTorus, Circle.exp_neg, Circle.exp_neg, h1, h2, inv_one]
    exact torusMatrix_one
  have hL0 : ∀ x, L (0, x) = sphereSU (ballPinch x) ^ d := fun x => by
    rw [hL, hone 0 x (hA0 x) (hB0 x), mul_one, hK0, ballPower_apply,
      unitaryRetraction_specialToUnitary]
  have hL1 : ∀ x, L (1, x) = sphereSU (ballPinch x) ^ d' := fun x => by
    rw [hL, hone 1 x (hA1 x) (hB1 x), mul_one, hK1, ballPower_apply,
      unitaryRetraction_specialToUnitary]
  have hLS : ∀ t x, ‖x.1‖ = 1 → L (t, x) = 1 := fun t x hx => by
    obtain ⟨y, rfl⟩ := exists_sphereToBall_eq hx
    have h1 : K (t, sphereToBall y) = expTorus (a (t, y), b (t, y)) := by
      rw [hc', expTorus]
      exact congrArg torusMatrix (Prod.ext (ha (t, y)).symm (hb (t, y)).symm)
    rw [hL, hA, hB, h1, expTorus_mul_neg, ← map_one specialToUnitary,
      unitaryRetraction_specialToUnitary]
  -- the homotopy on `S³`
  let q : C(I × 𝔻³, I × sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :=
    ContinuousMap.prodMap (ContinuousMap.id I) ballPinch
  have hq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous
    (surjective_id.prodMap surjective_ballPinch)
  have hf : FactorsThrough L q := fun p p' h => by
    have h1 : p.1 = p'.1 := (Prod.ext_iff.1 h).1
    have h2 : ballPinch p.2 = ballPinch p'.2 := (Prod.ext_iff.1 h).2
    rcases ballPinch_eq_iff h2 with h3 | ⟨h3, h3'⟩
    · exact congrArg L (Prod.ext h1 h3)
    · exact (hLS p.1 p.2 h3).trans (hLS p'.1 p'.2 h3').symm
  let J := hq.lift L hf
  have hJ : ∀ t x, J (t, ballPinch x) = L (t, x) := fun t x =>
    ContinuousMap.congr_fun (hq.lift_comp L hf) (t, x)
  have hJ0 : ∀ y, J (0, y) = sphereSU y ^ d := fun y => by
    obtain ⟨x, rfl⟩ := surjective_ballPinch y
    rw [hJ, hL0]
  have hJ1 : ∀ y, J (1, y) = sphereSU y ^ d' := fun y => by
    obtain ⟨x, rfl⟩ := surjective_ballPinch y
    rw [hJ, hL1]
  have hJN : ∀ t, J (t, TauCeti.sphereNorthPole 3) = 1 := fun t => by
    have hb : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
    rw [← ballPinch_of_norm_eq_one (x := ⟨_, mem_closedBall_zero_iff.2 hb.le⟩) hb, hJ]
    exact hLS t _ hb
  have hcube : cubeClass (genLoopZpow cubeSU d) = cubeClass (genLoopZpow cubeSU d') := by
    refine Quotient.sound ⟨⟨⟨J.comp (ContinuousMap.prodMap (ContinuousMap.id I) (cubeToSphere 3)),
      fun z => ?_, fun z => ?_⟩, fun t z hz => ?_⟩⟩
    · exact hJ0 _
    · exact hJ1 _
    · change J (t, cubeToSphere 3 z) = (cubeSU z) ^ d
      rw [cubeToSphere_eq_sphereNorthPole_iff.2 hz, hJN, show cubeSU z = 1 from cubeSU.2 z hz,
        _root_.one_zpow]
  rw [← homotopyGroup_mk_zpow, ← homotopyGroup_mk_zpow] at hcube
  exact bijective_zmultiplesHom_cubeSU.1 hcube

/-- The class of the `d`-th power of `D³ → D³/S² ≅ SU(2)` in `[D³, S²; U(2), U(1) × U(1)]`. -/
def ballPowerClass (d : ℤ) : BallPairClasses :=
  Quotient.mk _ (ballPower d)

/-- **`ℤ ≅ [D³, S²; U(2), U(1) × U(1)]`**, `d ↦ [D³ → D³/S² ≅ SU(2) ⊆ U(2)]^d`. -/
theorem bijective_ballPowerClass : Bijective ballPowerClass := by
  refine ⟨fun d d' h => eq_of_homotopic_ballPower (Quotient.exact h), fun a => ?_⟩
  induction a using Quotient.inductionOn with
  | h f =>
  obtain ⟨d, hd⟩ := exists_homotopic_ballPower f
  exact ⟨d, Quotient.sound hd.symm⟩

/-- **`π₃(U(2)) ≅ [D³, S²; U(2), U(1) × U(1)]`**: the class `[S³ ≅ SU(2) ⊆ U(2)]^d` corresponds to
the class of the `d`-th power of `D³ → D³/S² ≅ S³ ≅ SU(2) ⊆ U(2)`. -/
def pairClassesUnitaryEquiv :
    HomotopyGroup (Fin 3) (unitaryGroup (Fin 2) ℂ) 1 ≃ BallPairClasses :=
  (homotopyGroupUnitaryTwoEquiv.symm.toEquiv.trans Multiplicative.toAdd).trans
    (Equiv.ofBijective _ bijective_ballPowerClass)

theorem pairClassesUnitaryEquiv_zpow (d : ℤ) :
    pairClassesUnitaryEquiv (unitaryGenerator ^ d) = ballPowerClass d := by
  rw [← homotopyGroupUnitaryTwoEquiv_ofAdd]
  exact congrArg ballPowerClass (congrArg Multiplicative.toAdd
    (homotopyGroupUnitaryTwoEquiv.symm_apply_apply _))

end Pairs

end TopComb
