module

public import TopComb.TransformationGroups.ExercisesVOneMonodromyRegular

/-!
# Exercise V.1: `π₀Γ(η|B₁)` for the twisted regular bundle

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Exercise V.1 (p. 293). For the twisted principal bundle `P₁` over `X₁`, the bundle
`η|B₁ = (N ⧸ S) ×_N P₁|B₁` over `B = S² × S¹` has exactly two classes of sections up to
homotopy through sections.

Over the double cover `(y, u) ↦ (y, u²)` of `B`, `P₁|B₁` has the section
`p₀(y, u) = ((c(y, u), 1))` (`TopComb.twistedTopPoint`), with `p₀(y, -u) = m p₀(y, u)` for the
reflection `m`. A section `τ` of `η|B₁` is `τ(y, u²) = [F(y, u), p₀(y, u)]` for a map
`F : S² × S¹ → N ⧸ S` with `F(y, -u) = m F(y, u)`; in the coordinate `N ⧸ S ≅ S¹`, `m` acts by
`z ↦ z⁻¹` (`TopComb.planeLineCoord_flipClass_smul`). Lifting to `S² × ℝ → ℝ`, such a map is
`e^{iπj} e^{iw}` with `w(y, -u) = -w(y, u)`, homotopic through such maps to the constant
`e^{iπj} = ± 1` (`TopComb.exists_antiLift`).

* `TopComb.twistedConstSection`: the sections `τ₊`, `τ₋` with `planeLineCoord ∘ F` constant `1`,
  `-1`;
* `TopComb.sectionClasses_twisted_eq`: every class in `π₀Γ(η|B₁)` is that of `τ₊` or `τ₋`;
* `TopComb.twistedModel`, `TopComb.equivalent_or_of_regularBundleTwisted`: the models
  `Y(P₁, τ₊)`, `Y(P₁, τ₋)` of Theorem V.6.1, and every space with twisted regular bundle is
  equivalent over `D³ × S¹` to one of them.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Metric Topology Matrix TauCeti unitInterval

open scoped RealInnerProductSpace

namespace TopComb

variable {n : ℕ} (hn : 2 ≤ n)

local notation "Gn" => orthogonalGroup (Fin n) ℝ
local notation "Hn" => orthogonalStabilizer n 2
local notation "Nn" => NormalizerQuotient (orthogonalStabilizer n 2)
local notation "Sn" => normalizerInfQuotient (orthogonalStabilizer_two_le_one hn)
local notation "Xr" => solidTorusCollar.regular
local notation "S2" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### The reflection on `N ⧸ S ≅ S¹` -/

theorem frameCoord_flipElt_mul (m : Subgroup.normalizer ((Hn : Subgroup Gn) : Set Gn)) :
    frameCoord hn (flipElt hn * m) = (frameCoord hn m)⁻¹ := by
  apply Circle.ext
  rw [Circle.coe_inv_eq_conj, coe_frameCoord, coe_frameCoord]
  apply Complex.ext
  · change ⟪sigmaE0 hn, (planeFlip hn * (m : Gn)) • sigmaE0 hn⟫ =
      ⟪sigmaE0 hn, (m : Gn) • sigmaE0 hn⟫
    rw [mul_smul, ← planeFlip_smul_sigmaE0 hn, inner_orthogonalGroup_smul,
      planeFlip_smul_sigmaE0 hn]
  · change ⟪sigmaE1 hn, (planeFlip hn * (m : Gn)) • sigmaE0 hn⟫ =
      -⟪sigmaE1 hn, (m : Gn) • sigmaE0 hn⟫
    have h : sigmaE1 hn = -(planeFlip hn • sigmaE1 hn) := by
      rw [planeFlip_smul_sigmaE1, neg_neg]
    conv_lhs => rw [h]
    rw [inner_neg_left, mul_smul, inner_orthogonalGroup_smul]

/-- **The reflection acts on `N ⧸ S ≅ S¹` by `z ↦ z⁻¹`.** -/
theorem planeLineCoord_flipClass_smul (q : Nn ⧸ Sn) :
    planeLineCoord hn (flipClass hn • q) = (planeLineCoord hn q)⁻¹ := by
  induction q using QuotientGroup.induction_on with
  | H k =>
  induction k using QuotientGroup.induction_on with
  | H m =>
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, flipClass, ← QuotientGroup.mk_mul,
    planeLineCoord_mk_mk, planeLineCoord_mk_mk, frameCoord_flipElt_mul, inv_pow]

/-! ### Maps `S² × S¹ → S¹` with `f(y, -u) = f(y, u)⁻¹` -/

theorem circle_exp_pi : Circle.exp Real.pi = -1 :=
  Circle.ext (by rw [Circle.coe_exp, Circle.coe_neg, Circle.coe_one, Complex.exp_pi_mul_I])

theorem circle_exp_int_mul_pi (j : ℤ) :
    Circle.exp (j * Real.pi) = 1 ∨ Circle.exp (j * Real.pi) = -1 := by
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' j
  · left
    rw [show ((2 * m : ℤ) : ℝ) * Real.pi = m * (2 * Real.pi) by push_cast; ring,
      Circle.exp_int_mul_two_pi]
  · right
    rw [show ((2 * m + 1 : ℤ) : ℝ) * Real.pi = m * (2 * Real.pi) + Real.pi by push_cast; ring,
      Circle.exp_add, Circle.exp_int_mul_two_pi, one_mul, circle_exp_pi]

/-- **Maps `S² × S¹ → S¹` with `f(y, -u) = f(y, u)⁻¹`** are `f = e^{iw} c` with `c = ± 1` and
`w(y, -u) = -w(y, u)`: a lift `φ` of `f` to `S² × ℝ` has `φ(y, t + π) + φ(y, t) = 2πj` constant,
`c = e^{iπj}`, and `w` is induced by `φ - πj`. -/
theorem exists_antiLift (f : C(SolidTorusBoundary, Circle))
    (hf : ∀ b : SolidTorusBoundary, f (b.1, -b.2) = (f b)⁻¹) :
    ∃ (c : Circle) (w : C(SolidTorusBoundary, ℝ)), (c = 1 ∨ c = -1) ∧
      (∀ b, Circle.exp (w b) * c = f b) ∧ ∀ b : SolidTorusBoundary, w (b.1, -b.2) = -w b := by
  have := connectedSpace_sphereTwo
  obtain ⟨φ, hφ⟩ := exists_boundaryLift f
  have hcov : ∀ p : S2 × ℝ, boundaryCover (p.1, p.2 + Real.pi) =
      ((boundaryCover p).1, -(boundaryCover p).2) := fun p => by
    rw [boundaryCover_apply, boundaryCover_apply, Circle.exp_add, circle_exp_pi, mul_neg_one]
  have hk : ∀ p : S2 × ℝ, ∃ m : ℤ, φ (p.1, p.2 + Real.pi) + φ p = m * (2 * Real.pi) := by
    intro p
    have h : Circle.exp (φ (p.1, p.2 + Real.pi) + φ p) = 1 := by
      rw [Circle.exp_add, hφ, hφ, hcov, hf, inv_mul_cancel]
    exact Circle.exp_eq_one.1 h
  choose k hk using hk
  have hkc : Continuous k := by
    rw [Int.isClosedEmbedding_coe_real.continuous_iff]
    have : ((↑) : ℤ → ℝ) ∘ k = fun p => (φ (p.1, p.2 + Real.pi) + φ p) / (2 * Real.pi) := by
      funext p
      simp only [Function.comp_apply, hk]
      field_simp
    rw [this]
    fun_prop
  have hconst := hkc.isConst_of_preconnectedSpace
  set j : ℤ := k (sphereBase, 0)
  have hj : ∀ p : S2 × ℝ, φ (p.1, p.2 + Real.pi) + φ p = j * (2 * Real.pi) := fun p => by
    rw [hk p, hconst p (sphereBase, 0)]
  set d : C(S2 × ℝ, ℝ) := φ - ContinuousMap.const _ (j * Real.pi)
  have hanti : ∀ y t, d (y, t + Real.pi) = -d (y, t) := fun y t => by
    have := hj (y, t)
    simp only [d, ContinuousMap.sub_apply, ContinuousMap.const_apply]
    linarith
  have hper : ∀ y t, d (y, t + 2 * Real.pi) = d (y, t) := fun y t => by
    rw [show t + 2 * Real.pi = (t + Real.pi) + Real.pi by ring, hanti, hanti, neg_neg]
  have hperz : ∀ (m : ℤ) y t, d (y, t + m * (2 * Real.pi)) = d (y, t) := by
    intro m y
    induction m using Int.induction_on with
    | zero => intro t; simp
    | succ m ih =>
      intro t
      have e : t + ((m : ℤ) + 1 : ℤ) * (2 * Real.pi) = (t + (m : ℤ) * (2 * Real.pi)) +
          2 * Real.pi := by push_cast; ring
      rw [e, hper, ih]
    | pred m ih =>
      intro t
      have e : (t + (-(m : ℤ) - 1 : ℤ) * (2 * Real.pi)) + 2 * Real.pi =
          t + (-(m : ℤ) : ℤ) * (2 * Real.pi) := by push_cast; ring
      rw [← hper, e, ih]
  have hfac : FactorsThrough d boundaryCover := by
    rintro ⟨y, t⟩ ⟨y', t'⟩ hp
    simp only [boundaryCover_apply, Prod.mk.injEq] at hp
    obtain ⟨hy, ht⟩ := hp
    subst hy
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ht
    rw [hm]
    exact hperz m y t'
  set w := isQuotientMap_boundaryCover.lift d hfac
  have hwp : ∀ p, w (boundaryCover p) = d p := fun p =>
    ContinuousMap.congr_fun (isQuotientMap_boundaryCover.lift_comp d hfac) p
  refine ⟨Circle.exp (j * Real.pi), w, circle_exp_int_mul_pi j, fun b => ?_, fun b => ?_⟩
  · obtain ⟨p, rfl⟩ := isQuotientMap_boundaryCover.surjective b
    rw [hwp, ← Circle.exp_add, ← hφ]
    simp [d]
  · obtain ⟨p, rfl⟩ := isQuotientMap_boundaryCover.surjective b
    rw [← hcov, hwp, hwp]
    exact hanti p.1 p.2

/-! ### The section `p₀` of `P₁|B₁` over the double cover of `B` -/

local notation "RT1" => regularTop solidTorusCollar (hasEquivariantCharts_twistedPrincipal hn)
local notation "Eta" => BalancedProduct Nn (Nn ⧸ Sn) RT1

/-- The double cover `(y, u) ↦ (y, u²)` of `B = S² × S¹`. -/
def boundarySq : C(SolidTorusBoundary, SolidTorusBoundary) :=
  ⟨fun b => (b.1, b.2 ^ 2), continuous_fst.prodMk (continuous_snd.pow 2)⟩

theorem boundarySq_neg (b : SolidTorusBoundary) : boundarySq (b.1, -b.2) = boundarySq b :=
  Prod.ext rfl (by change (-b.2) ^ 2 = b.2 ^ 2; exact Circle.ext (by simp))

theorem surjective_boundarySq : Surjective boundarySq := fun b => by
  obtain ⟨u, hu⟩ := surjective_circleSq b.2
  exact ⟨(b.1, u), Prod.ext rfl hu⟩

theorem eq_or_eq_neg_of_boundarySq_eq {b b' : SolidTorusBoundary}
    (h : boundarySq b' = boundarySq b) : b' = b ∨ b' = (b.1, -b.2) := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change b'.1 = b.1 at h1
  change b'.2 ^ 2 = b.2 ^ 2 at h2
  rcases eq_or_eq_neg_of_sq_eq h2 with h2 | h2
  · exact Or.inl (Prod.ext h1 h2)
  · exact Or.inr (Prod.ext h1 h2)

/-- Points of `P₁` over the same point differ by an element of `N`. -/
theorem exists_smul_eq_twisted {p p' : TwistedPrincipal hn}
    (h : twistedPrincipalProj hn p' = twistedPrincipalProj hn p) : ∃ k : Nn, k • p = p' := by
  rcases eq_or_eq_regularNeg h with hx | hx
  · refine ⟨p'.1.2⁻¹ * p.1.2, Subtype.ext ?_⟩
    have hs : planeSign hn (p'.1.2⁻¹ * p.1.2) = 1 := by
      rw [planeSign_mul, planeSign_inv, p.2, p'.2, one_mul]
    rw [coe_smul_twistedPrincipal, twistedSMulFun_of_pos hn hs, ← hx, _root_.mul_inv_rev,
      inv_inv, mul_inv_cancel_left]
  · refine ⟨p'.1.2⁻¹ * flipClass hn * p.1.2, Subtype.ext ?_⟩
    have hs : planeSign hn (p'.1.2⁻¹ * flipClass hn * p.1.2) = -1 := by
      rw [planeSign_mul, planeSign_mul, planeSign_inv, p.2, p'.2, planeSign_flipClass]
      norm_num
    rw [coe_smul_twistedPrincipal, twistedSMulFun_of_neg hn hs, ← hx]
    exact Prod.ext rfl (by group)

/-- **The point `p₀(y, u) = (c(y, u), 1)` of `P₁|B₁`** over `(y, u²)`. -/
def twistedTopPoint (b : SolidTorusBoundary) : RT1 :=
  ⟨⟨(solidTorusCollar.top b, 1), planeSign_one hn⟩, ⟨boundarySq b, rfl⟩⟩

theorem continuous_twistedTopPoint : Continuous (twistedTopPoint hn) :=
  ((solidTorusCollar.top.continuous.prodMk continuous_const).subtype_mk _).subtype_mk _

theorem regularTopProj_twistedTopPoint (b : SolidTorusBoundary) :
    regularTopProj solidTorusCollar (hasEquivariantCharts_twistedPrincipal hn)
      (twistedTopPoint hn b) = boundarySq b := by
  rw [regularTopProj, bundleRestrictProj_eq_iff]
  rfl

theorem twistedTopPoint_neg (b : SolidTorusBoundary) :
    twistedTopPoint hn (b.1, -b.2) = flipClass hn • twistedTopPoint hn b := by
  refine Subtype.ext (Subtype.ext ?_)
  change _ = twistedSMulFun hn (flipClass hn) _
  rw [twistedSMulFun_of_neg hn (planeSign_flipClass hn)]
  exact Prod.ext rfl (by change 1 = flipClass hn * 1 * (flipClass hn)⁻¹; group)

theorem exists_smul_twistedTopPoint_eq {p : RT1} {b : SolidTorusBoundary}
    (h : regularTopProj solidTorusCollar (hasEquivariantCharts_twistedPrincipal hn) p =
      boundarySq b) : ∃ k : Nn, k • twistedTopPoint hn b = p := by
  have h1 : twistedPrincipalProj hn (p : TwistedPrincipal hn) =
      twistedPrincipalProj hn (twistedTopPoint hn b : TwistedPrincipal hn) := by
    have e1 := apply_bundleRestrictProj (hasEquivariantCharts_twistedPrincipal hn)
      solidTorusCollar.isEmbedding_top p
    have e2 := apply_bundleRestrictProj (hasEquivariantCharts_twistedPrincipal hn)
      solidTorusCollar.isEmbedding_top (twistedTopPoint hn b)
    change _ = twistedPrincipalProj hn (p : TwistedPrincipal hn) at e1
    change _ = twistedPrincipalProj hn (twistedTopPoint hn b : TwistedPrincipal hn) at e2
    rw [← e1, ← e2]
    change solidTorusCollar.top (regularTopProj _ _ p) = solidTorusCollar.top
      (regularTopProj _ _ (twistedTopPoint hn b))
    rw [h, regularTopProj_twistedTopPoint]
  obtain ⟨k, hk⟩ := exists_smul_eq_twisted hn h1
  exact ⟨k, Subtype.ext hk⟩

theorem eq_one_of_smul_twistedTopPoint {k : Nn} {b : SolidTorusBoundary}
    (h : k • twistedTopPoint hn b = twistedTopPoint hn b) : k = 1 :=
  eq_one_of_smul_twisted hn (congrArg Subtype.val h)

theorem eq_one_of_smul_regularTop_twisted {k : Nn} {y : RT1} (h : k • y = y) : k = 1 :=
  eq_one_of_smul_twisted hn (congrArg Subtype.val h)

theorem flipClass_smul_lineInv (z : Circle) :
    flipClass hn • modelLineInv hn z⁻¹ = modelLineInv hn z := by
  apply (lineCoordHomeomorph hn).injective
  rw [lineCoordHomeomorph_apply, lineCoordHomeomorph_apply, planeLineCoord_flipClass_smul,
    planeLineCoord_lineInv, planeLineCoord_lineInv, inv_inv]

/-- `[modelLineInv z⁻¹, p₀(y, -u)] = [modelLineInv z, p₀(y, u)]`. -/
theorem mk_lineInv_twistedTopPoint_neg (z : Circle) (b : SolidTorusBoundary) :
    BalancedProduct.mk Nn (modelLineInv hn z⁻¹) (twistedTopPoint hn (b.1, -b.2)) =
      BalancedProduct.mk Nn (modelLineInv hn z) (twistedTopPoint hn b) := by
  rw [twistedTopPoint_neg, balancedProduct_mk_smul_right, flipClass_inv, flipClass_smul_lineInv]

theorem balancedProj_mk_twistedTopPoint (q : Nn ⧸ Sn) (b : SolidTorusBoundary) :
    balancedProj Nn (Nn ⧸ Sn) (regularTopProj solidTorusCollar
      (hasEquivariantCharts_twistedPrincipal hn)) (BalancedProduct.mk Nn q (twistedTopPoint hn b)) =
      boundarySq b := by
  rw [balancedProj_mk (hasEquivariantCharts_regularTop solidTorusCollar
    (hasEquivariantCharts_twistedPrincipal hn)).proj_smul, regularTopProj_twistedTopPoint]

/-- `((y, u), z) ↦ ((y, u²), z)`. -/
def boundarySqProd (Z : Type) [TopologicalSpace Z] :
    C(SolidTorusBoundary × Z, SolidTorusBoundary × Z) :=
  boundarySq.prodMap (ContinuousMap.id Z)

theorem isQuotientMap_boundarySqProd (Z : Type) [TopologicalSpace Z] [CompactSpace Z]
    [T2Space Z] : IsQuotientMap (boundarySqProd Z) :=
  (boundarySqProd Z).continuous.isClosedMap.isQuotientMap (boundarySqProd Z).continuous
    (surjective_boundarySq.prodMap surjective_id)

/-- The map `((y, u), z) ↦ [modelLineInv f((y, u), z), p₀(y, u)]`. -/
def twistedLiftPre {Z : Type} [TopologicalSpace Z] (f : C(SolidTorusBoundary × Z, Circle)) :
    C(SolidTorusBoundary × Z, Eta) :=
  ⟨fun p => BalancedProduct.mk Nn (modelLineInv hn (f p)) (twistedTopPoint hn p.1),
    continuous_quotient_mk'.comp (((modelLineInv hn).continuous.comp f.continuous).prodMk
      ((continuous_twistedTopPoint hn).comp continuous_fst))⟩

theorem factorsThrough_twistedLiftPre {Z : Type} [TopologicalSpace Z]
    (f : C(SolidTorusBoundary × Z, Circle)) (hf : ∀ b z, f ((b.1, -b.2), z) = (f (b, z))⁻¹) :
    FactorsThrough (twistedLiftPre hn f) (boundarySqProd Z) := by
  rintro ⟨b', z'⟩ ⟨b, z⟩ h
  obtain ⟨hb, rfl⟩ := Prod.mk.inj h
  change BalancedProduct.mk Nn _ _ = BalancedProduct.mk Nn _ _
  rcases eq_or_eq_neg_of_boundarySq_eq hb with rfl | rfl
  · rfl
  · rw [hf]
    exact mk_lineInv_twistedTopPoint_neg hn _ b

/-- **Sections of `η|B₁` from maps `f : S² × S¹ → S¹` with `f(y, -u) = f(y, u)⁻¹`**, with a
parameter in `Z`: `((y, u²), z) ↦ [modelLineInv f((y, u), z), p₀(y, u)]`. -/
def twistedLift {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (f : C(SolidTorusBoundary × Z, Circle))
    (hf : ∀ b z, f ((b.1, -b.2), z) = (f (b, z))⁻¹) : C(SolidTorusBoundary × Z, Eta) :=
  (isQuotientMap_boundarySqProd Z).lift (twistedLiftPre hn f)
    (factorsThrough_twistedLiftPre hn f hf)

theorem twistedLift_apply {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (f : C(SolidTorusBoundary × Z, Circle)) (hf : ∀ b z, f ((b.1, -b.2), z) = (f (b, z))⁻¹)
    (b : SolidTorusBoundary) (z : Z) :
    twistedLift hn f hf (boundarySq b, z) =
      BalancedProduct.mk Nn (modelLineInv hn (f (b, z))) (twistedTopPoint hn b) :=
  ContinuousMap.congr_fun ((isQuotientMap_boundarySqProd Z).lift_comp (twistedLiftPre hn f)
    (factorsThrough_twistedLiftPre hn f hf)) (b, z)

theorem balancedProj_twistedLift {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (f : C(SolidTorusBoundary × Z, Circle)) (hf : ∀ b z, f ((b.1, -b.2), z) = (f (b, z))⁻¹)
    (b : SolidTorusBoundary) (z : Z) :
    balancedProj Nn (Nn ⧸ Sn) (regularTopProj solidTorusCollar
      (hasEquivariantCharts_twistedPrincipal hn)) (twistedLift hn f hf (b, z)) = b := by
  obtain ⟨b, rfl⟩ := surjective_boundarySq b
  rw [twistedLift_apply, balancedProj_mk_twistedTopPoint]

/-- The constant map `c = ± 1` as a map with `f(y, -u) = f(y, u)⁻¹`. -/
def twistedConstMap (c : Circle) : C(SolidTorusBoundary × Unit, Circle) :=
  ContinuousMap.const _ c

/-- **The sections `τ_c` of `η|B₁`**, `c = ± 1`: `(y, u²) ↦ [modelLineInv c, p₀(y, u)]`. -/
def twistedConstSection (c : Circle) (hc : c⁻¹ = c) :
    RegularSections (orthogonalStabilizer_two_le_one hn) solidTorusCollar
      (hasEquivariantCharts_twistedPrincipal hn) :=
  ⟨(twistedLift hn (twistedConstMap c) fun _ _ => hc.symm).comp
      ⟨fun b => (b, ()), continuous_id.prodMk continuous_const⟩,
    fun b => balancedProj_twistedLift hn (twistedConstMap c) (fun _ _ => hc.symm) b ()⟩

theorem twistedConstSection_apply (c : Circle) (hc : c⁻¹ = c) (b : SolidTorusBoundary) :
    (twistedConstSection hn c hc).1 (boundarySq b) =
      BalancedProduct.mk Nn (modelLineInv hn c) (twistedTopPoint hn b) := by
  change twistedLift hn (twistedConstMap c) (fun _ _ => hc.symm) (boundarySq b, ()) = _
  exact twistedLift_apply hn (twistedConstMap c) (fun _ _ => hc.symm) b ()

theorem one_inv_circle : (1 : Circle)⁻¹ = 1 := inv_one

theorem neg_one_inv_circle : (-1 : Circle)⁻¹ = -1 := by
  rw [inv_neg, inv_one]

/-! ### The coordinate of a section of `η|B₁` over the double cover -/

theorem t2Space_twistedEta : T2Space Eta := by
  have := compactSpace_normalizerQuotient_two hn
  have : T2Space (Nn ⧸ Sn) := (lineCoordHomeomorph hn).isEmbedding.t2Space
  have := (hasEquivariantCharts_regularTop solidTorusCollar
    (hasEquivariantCharts_twistedPrincipal hn)).continuousSMul
  exact t2Space_orbitRel_quotient

local notation "RS1" => RegularSections (orthogonalStabilizer_two_le_one hn) solidTorusCollar
  (hasEquivariantCharts_twistedPrincipal hn)

theorem existsUnique_sectionCoord (s : RS1) (b : SolidTorusBoundary) :
    ∃! q : Nn ⧸ Sn, s.1 (boundarySq b) = BalancedProduct.mk Nn q (twistedTopPoint hn b) := by
  obtain ⟨⟨q, p⟩, hqp⟩ := Quotient.exists_rep (s.1 (boundarySq b))
  have hp : regularTopProj solidTorusCollar (hasEquivariantCharts_twistedPrincipal hn) p =
      boundarySq b := by
    have h := s.2 (boundarySq b)
    rw [← hqp] at h
    rwa [← balancedProj_mk (hasEquivariantCharts_regularTop solidTorusCollar
      (hasEquivariantCharts_twistedPrincipal hn)).proj_smul q p]
  obtain ⟨k, rfl⟩ := exists_smul_twistedTopPoint_eq hn hp
  refine ⟨k⁻¹ • q, ?_, fun q' hq' => ?_⟩
  · rw [← hqp]
    exact balancedProduct_mk_smul_right k q _
  · rw [← hqp] at hq'
    exact eq_of_balancedProduct_mk_eq_of_free
      (fun k y hy => eq_one_of_smul_regularTop_twisted hn hy)
      (hq'.symm.trans (balancedProduct_mk_smul_right _ _ _))

/-- **The coordinate `F` of a section** `s` of `η|B₁`: `s(y, u²) = [F(y, u), p₀(y, u)]`. -/
def sectionCoordFun (s : RS1) (b : SolidTorusBoundary) : Nn ⧸ Sn :=
  (existsUnique_sectionCoord hn s b).exists.choose

theorem sectionCoordFun_spec (s : RS1) (b : SolidTorusBoundary) :
    s.1 (boundarySq b) = BalancedProduct.mk Nn (sectionCoordFun hn s b) (twistedTopPoint hn b) :=
  (existsUnique_sectionCoord hn s b).exists.choose_spec

theorem sectionCoordFun_eq (s : RS1) {b : SolidTorusBoundary} {q : Nn ⧸ Sn}
    (h : s.1 (boundarySq b) = BalancedProduct.mk Nn q (twistedTopPoint hn b)) :
    sectionCoordFun hn s b = q :=
  (existsUnique_sectionCoord hn s b).unique (sectionCoordFun_spec hn s b) h

theorem continuous_sectionCoordFun (s : RS1) : Continuous (sectionCoordFun hn s) := by
  have := compactSpace_normalizerQuotient_two hn
  have := t2Space_twistedEta hn
  have : CompactSpace (Nn ⧸ Sn) := (lineCoordHomeomorph hn).symm.compactSpace
  refine continuous_of_isClosed_graph ?_
  have hg : (sectionCoordFun hn s).graph = {p : SolidTorusBoundary × (Nn ⧸ Sn) |
      s.1 (boundarySq p.1) = BalancedProduct.mk Nn p.2 (twistedTopPoint hn p.1)} := by
    ext p
    refine ⟨fun h => ?_, fun h => sectionCoordFun_eq hn s h⟩
    change sectionCoordFun hn s p.1 = p.2 at h
    change s.1 (boundarySq p.1) = _
    rw [← h]
    exact sectionCoordFun_spec hn s p.1
  rw [hg]
  exact isClosed_eq (s.1.continuous.comp (boundarySq.continuous.comp continuous_fst))
    (continuous_quotient_mk'.comp (continuous_snd.prodMk
      ((continuous_twistedTopPoint hn).comp continuous_fst)))

/-- **The coordinate `S² × S¹ → S¹`** of a section `s` of `η|B₁`,
`(y, u) ↦ planeLineCoord F(y, u)`. -/
def sectionCoord (s : RS1) : C(SolidTorusBoundary, Circle) :=
  ⟨fun b => planeLineCoord hn (sectionCoordFun hn s b),
    (continuous_planeLineCoord hn).comp (continuous_sectionCoordFun hn s)⟩

theorem sectionCoord_neg (s : RS1) (b : SolidTorusBoundary) :
    sectionCoord hn s (b.1, -b.2) = (sectionCoord hn s b)⁻¹ := by
  have h : s.1 (boundarySq (b.1, -b.2)) = BalancedProduct.mk Nn
      (modelLineInv hn (sectionCoord hn s b)⁻¹) (twistedTopPoint hn (b.1, -b.2)) := by
    rw [mk_lineInv_twistedTopPoint_neg, boundarySq_neg, sectionCoordFun_spec]
    change _ = BalancedProduct.mk Nn (modelLineInv hn (planeLineCoord hn _)) _
    rw [modelLineInv_lineCoord]
  change planeLineCoord hn (sectionCoordFun hn s (b.1, -b.2)) = _
  rw [sectionCoordFun_eq hn s h, planeLineCoord_lineInv]

theorem modelLineInv_sectionCoord (s : RS1) (b : SolidTorusBoundary) :
    modelLineInv hn (sectionCoord hn s b) = sectionCoordFun hn s b :=
  modelLineInv_lineCoord hn _

/-! ### Every section is homotopic through sections to `τ₊` or `τ₋` -/

/-- The homotopy `((y, u), t) ↦ e^{i(1 - t) w(y, u)} c`. -/
def antiHomotopyMap (c : Circle) (w : C(SolidTorusBoundary, ℝ)) :
    C(SolidTorusBoundary × I, Circle) :=
  ⟨fun p => Circle.exp ((1 - (p.2 : ℝ)) * w p.1) * c, by fun_prop⟩

theorem antiHomotopyMap_neg {c : Circle} (hc : c⁻¹ = c) {w : C(SolidTorusBoundary, ℝ)}
    (hw : ∀ b : SolidTorusBoundary, w (b.1, -b.2) = -w b) (b : SolidTorusBoundary) (t : I) :
    antiHomotopyMap c w ((b.1, -b.2), t) = (antiHomotopyMap c w (b, t))⁻¹ := by
  change Circle.exp ((1 - (t : ℝ)) * w (b.1, -b.2)) * c =
    (Circle.exp ((1 - (t : ℝ)) * w b) * c)⁻¹
  rw [hw, mul_neg, Circle.exp_neg, mul_inv, hc]

/-- **Every section of `η|B₁` is homotopic through sections to `τ₊` or `τ₋`.** -/
theorem sectionSetoid_twistedConstSection (s : RS1) :
    sectionSetoid (normalizerInfQuotient (orthogonalStabilizer_two_le_one hn))
        (regularTopProj solidTorusCollar (hasEquivariantCharts_twistedPrincipal hn)) s
        (twistedConstSection hn 1 one_inv_circle) ∨
      sectionSetoid (normalizerInfQuotient (orthogonalStabilizer_two_le_one hn))
        (regularTopProj solidTorusCollar (hasEquivariantCharts_twistedPrincipal hn)) s
        (twistedConstSection hn (-1) neg_one_inv_circle) := by
  obtain ⟨c, w, hc, hcw, hw⟩ := exists_antiLift (sectionCoord hn s) (sectionCoord_neg hn s)
  have hc' : c⁻¹ = c := by rcases hc with rfl | rfl <;> simp
  have hG := antiHomotopyMap_neg hc' hw
  let L := twistedLift hn (antiHomotopyMap c w) hG
  have h0 : ∀ b, L (b, 0) = s.1 b := fun b => by
    obtain ⟨b, rfl⟩ := surjective_boundarySq b
    rw [twistedLift_apply, sectionCoordFun_spec, ← modelLineInv_sectionCoord, ← hcw]
    change BalancedProduct.mk Nn (modelLineInv hn (Circle.exp ((1 - 0) * w b) * c)) _ = _
    rw [sub_zero, one_mul]
  have h1 : ∀ b, L (b, 1) = (twistedConstSection hn c hc').1 b := fun b => by
    obtain ⟨b, rfl⟩ := surjective_boundarySq b
    rw [twistedLift_apply, twistedConstSection_apply]
    change BalancedProduct.mk Nn (modelLineInv hn (Circle.exp ((1 - 1) * w b) * c)) _ = _
    rw [sub_self, zero_mul, Circle.exp_zero, one_mul]
  have hrel : sectionSetoid (normalizerInfQuotient (orthogonalStabilizer_two_le_one hn))
      (regularTopProj solidTorusCollar (hasEquivariantCharts_twistedPrincipal hn)) s
      (twistedConstSection hn c hc') :=
    ⟨{ toFun := fun p => L (p.2, p.1)
       continuous_toFun := L.continuous.comp continuous_swap
       map_zero_left := h0
       map_one_left := h1
       prop' := fun t b => balancedProj_twistedLift hn _ hG b t }⟩
  rcases hc with rfl | rfl
  · exact Or.inl hrel
  · exact Or.inr hrel

/-- **`π₀Γ(η|B₁)` has at most two elements** for the twisted regular bundle `P₁`: every class is
that of `τ₊` or of `τ₋`. -/
theorem sectionClasses_twisted_eq
    (x : SectionClasses (normalizerInfQuotient (orthogonalStabilizer_two_le_one hn))
      (regularTopProj solidTorusCollar (hasEquivariantCharts_twistedPrincipal hn))) :
    x = Quotient.mk _ (twistedConstSection hn 1 one_inv_circle) ∨
      x = Quotient.mk _ (twistedConstSection hn (-1) neg_one_inv_circle) := by
  obtain ⟨s, rfl⟩ := Quotient.exists_rep x
  rcases sectionSetoid_twistedConstSection hn s with h | h
  · exact Or.inl (Quotient.sound h)
  · exact Or.inr (Quotient.sound h)

/-- **`π₀Γ(η|B₁)/Φ₀` has at most two elements** for the twisted regular bundle `P₁`. -/
theorem secondClassInvariants_twisted_eq
    (x : SecondClassInvariants (orthogonalStabilizer_two_le_one hn) solidTorusCollar
      (hasEquivariantCharts_twistedPrincipal hn)) :
    x = Quotient.mk _ (Quotient.mk _ (twistedConstSection hn 1 one_inv_circle)) ∨
      x = Quotient.mk _ (Quotient.mk _ (twistedConstSection hn (-1) neg_one_inv_circle)) := by
  obtain ⟨y, rfl⟩ := Quotient.exists_rep x
  rcases sectionClasses_twisted_eq hn y with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### The models with twisted regular bundle -/

section Models

variable {W : Type} [TopologicalSpace W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
  [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W] [T2Space W]

/-- **A space with twisted regular bundle** as a proper `O(n)`-space over `D³ × S¹` whose regular
bundle is `O(n)/O(n - 2) ×_N P₁` (Theorem V.6.1). -/
def RegularBundleTwisted.properSpaceOver {s : SpaceOver (solidTorusOrbitType n) W}
    (h : RegularBundleTwisted hn s) :
    ProperSpaceOver (orthogonalStabilizer_two_le_one hn) solidTorusCollar
      (hasEquivariantCharts_twistedPrincipal hn) (solidTorusOrbitType_interior n) :=
  ⟨W, s, isProper_solidTorus hn s, h⟩

/-- **The models `Y(P₁, τ₊)` and `Y(P₁, τ₋)`** of Theorem V.6.1 for the twisted regular bundle
and the sections `τ_c`, `c = ± 1`, of `η|B₁`. -/
def twistedModel (c : Circle) (hc : c⁻¹ = c) :
    ProperSpaceOver (orthogonalStabilizer_two_le_one hn) solidTorusCollar
      (hasEquivariantCharts_twistedPrincipal hn) (solidTorusOrbitType_interior n) :=
  sectionSpace (orthogonalStabilizer_two_le_one hn) solidTorusCollar
    (hasEquivariantCharts_twistedPrincipal hn) (isFiniteDimRealLieGroup_orthogonalGroup n)
    (isClosed_orthogonalStabilizer_two hn) (isClosed_orthogonalStabilizer_one hn)
    (solidTorusOrbitType_boundary n) (solidTorusOrbitType_interior n)
    (twistedConstSection hn c hc)

theorem regularBundleTwisted_twistedModel (c : Circle) (hc : c⁻¹ = c) :
    RegularBundleTwisted hn (twistedModel hn c hc).space :=
  (twistedModel hn c hc).regular

/-- **A space with twisted regular bundle is equivalent to `Y(P₁, τ₊)` or to `Y(P₁, τ₋)`** over
`D³ × S¹` (Theorem V.6.1 with `TopComb.secondClassInvariants_twisted_eq`). -/
theorem equivalent_or_of_regularBundleTwisted {s : SpaceOver (solidTorusOrbitType n) W}
    (h : RegularBundleTwisted hn s) :
    s.Equivalent (twistedModel hn 1 one_inv_circle).space ∨
      s.Equivalent (twistedModel hn (-1) neg_one_inv_circle).space := by
  obtain ⟨x, hx⟩ := surjective_secondClassMap (hHK := orthogonalStabilizer_two_le_one hn)
    (c := solidTorusCollar) (hP := hasEquivariantCharts_twistedPrincipal hn)
    (hG := isFiniteDimRealLieGroup_orthogonalGroup n) (hH := isClosed_orthogonalStabilizer_two hn)
    (hK := isClosed_orthogonalStabilizer_one hn) (hτK := solidTorusOrbitType_boundary n)
    (hτH := solidTorusOrbitType_interior n) hereditarilyParacompact_solidTorus
    (Quotient.mk _ (h.properSpaceOver hn))
  rcases secondClassInvariants_twisted_eq hn x with rfl | rfl
  · exact Or.inl (Quotient.exact hx).symm
  · exact Or.inr (Quotient.exact hx).symm

end Models

end TopComb
