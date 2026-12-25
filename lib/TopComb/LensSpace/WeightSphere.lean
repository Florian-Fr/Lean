module

public import TopComb.LensSpace.Circle
public import TopComb.LensSpace.Hopf
import TopComb.GCW.HopfTheorem.Conjugation
import TopComb.GCW.HopfTheorem.DegreePullback

/-!
# Maps from the free sphere to the unit sphere of a representation of `ℤ/m`

For arbitrary `ℓ₁, …, ℓₙ ∈ ℤ/m`, `n = k + 1`, the group `ℤ/m` acts on the unit sphere of `ℂⁿ` by
`a • (zᵢ) = (ζ^{ℓᵢ a} zᵢ)`, `ζ = exp(2πi/m)`; this action need not be free. We denote this space by
`WeightSphere m ℓ` and study `ℤ/m`-maps from the free sphere `S(1, …, 1)` (`LensSphere m 1`) to it.

* `TopComb.WeightSphere.powGMap`: the map `(zᵢ) ↦ (zᵢ⁽ᵗⁱ⁾)`, where `tᵢ` is an integer with residue
  class `ℓᵢ`; its degree is `t₁ ⋯ tₙ`.
* `TopComb.WeightSphere.degree_eq_prod`: the degree of every `ℤ/m`-map `S(1, …, 1) → S(ℓ₁, …, ℓₙ)`
  is `ℓ₁ ⋯ ℓₙ` in `ℤ/m`.
* `TopComb.WeightSphere.exists_degree_eq`: for `n ≥ 2` every integer in this class is a degree.

Both follow from the equivariant Hopf theorem (T. tom Dieck, *Transformation Groups*, II(4.11)); the
case `n = 1` is elementary.
-/

@[expose] public section

noncomputable section

open Metric Module TauCeti Set

namespace TopComb

/-- The unit sphere of `ℂⁿ`, `n = k + 1`, on which `a ∈ ℤ/m` acts by `(zᵢ) ↦ (ζ^{ℓᵢ a} zᵢ)`. -/
def WeightSphere (m : ℕ) {k : ℕ} (_ℓ : Fin (k + 1) → ZMod m) : Type :=
  sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1

/-- For the trivial subgroup `H` the fixed point set of `H` is the whole space. -/
def fixedPointsBotHomeomorph {G Z : Type*} [Group G] [MulAction G Z] [TopologicalSpace Z]
    {H : Subgroup G} (hH : H = ⊥) : Z ≃ₜ MulAction.fixedPoints H Z where
  toFun x := ⟨x, fun h ↦ by
    obtain rfl : h = 1 := Subtype.ext ((Subgroup.eq_bot_iff_forall H).1 hH h h.2)
    exact one_smul _ x⟩
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl

namespace WeightSphere

variable {m k : ℕ} {ℓ : Fin (k + 1) → ZMod m}

local notation "Γ" => Multiplicative (ZMod m)

instance : TopologicalSpace (WeightSphere m ℓ) :=
  inferInstanceAs (TopologicalSpace (sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1))

instance : T2Space (WeightSphere m ℓ) :=
  inferInstanceAs (T2Space (sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1))

instance : CompactSpace (WeightSphere m ℓ) :=
  inferInstanceAs (CompactSpace (sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1))

variable (ℓ) in
/-- The underlying sphere. -/
def toSphere : WeightSphere m ℓ ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1 :=
  Homeomorph.refl _

/-- The coordinates of a point. -/
def coord (x : WeightSphere m ℓ) : EuclideanSpace ℂ (Fin (k + 1)) := (toSphere ℓ x).1

theorem continuous_coord : Continuous (coord (ℓ := ℓ)) :=
  continuous_subtype_val.comp (toSphere ℓ).continuous

theorem norm_coord (x : WeightSphere m ℓ) : ‖x.coord‖ = 1 := norm_eq_of_mem_sphere _

theorem ext_coord {x y : WeightSphere m ℓ} (h : ∀ i, x.coord i = y.coord i) : x = y :=
  (toSphere ℓ).injective (Subtype.ext (PiLp.ext h))

/-- The point with given coordinates. -/
def ofCoord (x : EuclideanSpace ℂ (Fin (k + 1))) (hx : ‖x‖ = 1) : WeightSphere m ℓ :=
  (toSphere ℓ).symm ⟨x, mem_sphere_zero_iff_norm.2 hx⟩

@[simp]
theorem coord_ofCoord (x : EuclideanSpace ℂ (Fin (k + 1))) (hx : ‖x‖ = 1) :
    (ofCoord x hx : WeightSphere m ℓ).coord = x := rfl

variable [NeZero m]

variable (ℓ) in
/-- The representation of `ℤ/m` on `ℂⁿ` with weights `ℓ₁, …, ℓₙ`. -/
def rep : Representation ℝ Γ (EuclideanSpace ℂ (Fin (k + 1))) where
  toFun a :=
    { toFun x := WithLp.toLp 2 fun i ↦ ZMod.toCircle (ℓ i * a.toAdd) * x i
      map_add' x y := by ext i; simp [mul_add]
      map_smul' c x := by ext i; simp [mul_left_comm] }
  map_one' := by ext x i; simp
  map_mul' a b := by ext x i; simp [mul_add, AddChar.map_add_eq_mul, mul_assoc]

@[simp]
theorem rep_apply (a : Γ) (x : EuclideanSpace ℂ (Fin (k + 1))) (i : Fin (k + 1)) :
    rep ℓ a x i = ZMod.toCircle (ℓ i * a.toAdd) * x i := rfl

theorem norm_rep (a : Γ) (x : EuclideanSpace ℂ (Fin (k + 1))) : ‖rep ℓ a x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp

instance : MulAction Γ (WeightSphere m ℓ) where
  smul a x := ofCoord (rep ℓ a x.coord) (by rw [norm_rep, norm_coord])
  one_smul x := ext_coord fun i ↦ by
    change rep ℓ 1 x.coord i = x.coord i
    rw [map_one]; rfl
  mul_smul a b x := ext_coord fun i ↦ by
    change rep ℓ (a * b) x.coord i = rep ℓ a (rep ℓ b x.coord) i
    rw [map_mul]; rfl

theorem coord_smul_eq (a : Γ) (x : WeightSphere m ℓ) : (a • x).coord = rep ℓ a x.coord := rfl

theorem coord_smul (a : Γ) (x : WeightSphere m ℓ) (i : Fin (k + 1)) :
    (a • x).coord i = ZMod.toCircle (ℓ i * a.toAdd) * x.coord i := rfl

instance : ContinuousConstSMul Γ (WeightSphere m ℓ) where
  continuous_const_smul a := by
    refine (toSphere ℓ).isInducing.continuous_iff.2 (continuous_induced_rng.2 ?_)
    exact (LinearMap.continuous_of_finiteDimensional (rep ℓ a)).comp continuous_coord

instance : ContinuousSMul Γ (WeightSphere m ℓ) where
  continuous_smul := continuous_prod_of_discrete_left.2 fun a ↦ continuous_const_smul a

omit [NeZero m] in
/-- The degree of a map `S(1, …, 1) → S(ℓ₁, …, ℓₙ)`. Both spaces are the unit sphere of `ℂⁿ`. -/
def degree (f : C(LensSphere m (1 : Fin (k + 1) → (ZMod m)ˣ), WeightSphere m ℓ)) : ℤ :=
  ContinuousMap.sphereDegree (E := EuclideanSpace ℂ (Fin (k + 1))) f

/-- The map `(zᵢ) ↦ (zᵢ⁽ᵗⁱ⁾)` from `S(1, …, 1)` to `S(ℓ₁, …, ℓₙ)`, where `tᵢ` has residue class
`ℓᵢ`. -/
def powGMap (ℓ : Fin (k + 1) → ZMod m) (t : Fin (k + 1) → ℤ) (h : ∀ i, (t i : ZMod m) = ℓ i) :
    GMap Γ (LensSphere m (1 : Fin (k + 1) → (ZMod m)ˣ)) (WeightSphere m ℓ) :=
  ⟨spherePow t, fun a x ↦ ext_coord fun i ↦ by
    have h1 (y : LensSphere m (1 : Fin (k + 1) → (ZMod m)ˣ)) :
        coord (ℓ := ℓ) (spherePow t y) i = radialPow (t i) (y.coord i) := rfl
    have h2 (y : WeightSphere m ℓ) : coord (a • y) i =
        ZMod.toCircle (ℓ i * a.toAdd) * coord y i := coord_smul a y i
    have h3 : ((ZMod.toCircle a.toAdd : Circle) : ℂ) ^ t i = ZMod.toCircle (ℓ i * a.toAdd) := by
      rw [← Circle.coe_zpow, ← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, ← h i]
    refine (h1 _).trans (Eq.trans ?_ (h2 _).symm)
    refine Eq.trans ?_ (congrArg (_ * ·) (h1 x)).symm
    rw [LensSphere.coord_smul, Pi.one_apply, Units.val_one, one_mul,
      radialPow_mul _ (Circle.norm_coe _), h3]⟩

theorem degree_powGMap (t : Fin (k + 1) → ℤ) (h : ∀ i, (t i : ZMod m) = ℓ i) :
    degree (powGMap ℓ t h).1 = ∏ i, t i :=
  sphereDegree_spherePow t

theorem smul_homotopic_id (a : Γ) :
    ContinuousMap.Homotopic (⟨fun x ↦ a • x, continuous_const_smul a⟩ :
      C(WeightSphere m ℓ, WeightSphere m ℓ)) (ContinuousMap.id _) :=
  LensSphere.rotation_homotopic_id (fun i ↦ ZMod.toCircle (ℓ i * a.toAdd)) _
    fun x i ↦ coord_smul a x i

section Dimension

variable {j : ℕ} {ℓ : Fin (j + 1 + 1) → ZMod m}

local notation "S₁" => LensSphere m (1 : Fin (j + 1 + 1) → (ZMod m)ˣ)

theorem mem_hopfSupport_iff {H : Subgroup Γ} :
    H ∈ hopfSupport S₁ (WeightSphere m ℓ) (fun _ : Subgroup Γ ↦ 2 * j + 1 + 2) ↔ H = ⊥ := by
  refine ⟨fun h ↦ LensSphere.mem_isotropyTypes_iff.1 h.1,
    fun h ↦ ⟨LensSphere.mem_isotropyTypes_iff.2 h, ?_⟩⟩
  let y : WeightSphere m ℓ :=
    (toSphere ℓ).symm (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype.some
  refine ⟨fixedPointsBotHomeomorph h y, ?_⟩
  obtain ⟨i⟩ := nonempty_sphere_homotopyGroup_mulEquiv (LensSphere.finrank_eq j) (toSphere ℓ y)
  have : Nontrivial (HomotopyGroup (Fin (2 * j + 1 + 2)) (WeightSphere m ℓ) y) :=
    (HomotopyGroup.homeomorphMulEquiv (toSphere ℓ) y |>.trans i).toEquiv.nontrivial
  exact (HomotopyGroup.homeomorphEquiv (fixedPointsBotHomeomorph h) y).symm.nontrivial

/-- The assumptions of the equivariant Hopf theorem for `S(1, …, 1)` and `S(ℓ₁, …, ℓₙ)`, `n ≥ 2`. -/
theorem hopfAssumptions (ℓ : Fin (j + 1 + 1) → ZMod m) :
    HopfAssumptions (LensSphere.gcwComplex (1 : Fin (j + 1 + 1) → (ZMod m)ˣ)) (WeightSphere m ℓ)
      fun _ : Subgroup Γ ↦ 2 * j + 1 + 2 where
  dim_le H _ := (subset_univ _).trans
    (LensSphere.gcwComplex_skeletonLT_eq_univ (ℓ := 1)).symm.subset
  nonempty H hH := ⟨fixedPointsBotHomeomorph (LensSphere.mem_isotropyTypes_iff.1 hH)
    ((toSphere ℓ).symm (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype.some)⟩
  connected H hH q hq y := by
    let e := (fixedPointsBotHomeomorph (Z := WeightSphere m ℓ)
      (LensSphere.mem_isotropyTypes_iff.1 hH)).symm.trans (toSphere ℓ)
    have := subsingleton_homotopyGroup_sphere_of_lt (LensSphere.finrank_eq j) (N := Fin q)
      (by simpa using hq) (e y)
    exact (HomotopyGroup.homeomorphEquiv e y).subsingleton
  cohomology H hH _ := by
    obtain ⟨o⟩ := nonempty_sphere_cohomologyOrientation (LensSphere.finrank_eq j)
    exact ⟨CohomologyOrientation.congr (U := S₁) o
      (fixedPointsBotHomeomorph (mem_hopfSupport_iff.1 hH))⟩
  homotopy_equiv H hH q hq y := by
    obtain rfl : q = 2 * j + 1 + 1 := (Nat.succ_injective hq).symm
    let e := (fixedPointsBotHomeomorph (Z := WeightSphere m ℓ)
      (mem_hopfSupport_iff.1 hH)).symm.trans (toSphere ℓ)
    obtain ⟨i⟩ := nonempty_sphere_homotopyGroup_mulEquiv (LensSphere.finrank_eq j) (e y)
    exact ⟨(HomotopyGroup.homeomorphMulEquiv e y).trans i⟩
  behaviour H hH _ := by
    have hH' := mem_hopfSupport_iff.1 hH
    obtain ⟨o⟩ := nonempty_sphere_cohomologyOrientation (LensSphere.finrank_eq j)
    let oX := CohomologyOrientation.congr (U := S₁) o (fixedPointsBotHomeomorph hH')
    let oY := CohomologyOrientation.congr (U := WeightSphere m ℓ) o (fixedPointsBotHomeomorph hH')
    refine ⟨oY.trans oX.symm, fun w v ↦ ?_⟩
    have key {Z : Type} [TopologicalSpace Z] [MulAction Γ Z] [ContinuousConstSMul Γ Z]
        [ContinuousSMul Γ Z]
        (hZ : ∀ a : Γ, ContinuousMap.Homotopic (⟨fun x ↦ a • x, continuous_const_smul a⟩ : C(Z, Z))
          (ContinuousMap.id _)) (w : NormalizerQuotient H) :
        (translation (MulAction.fixedPoints H Z) w).Homotopic (ContinuousMap.id _) := by
      induction w using QuotientGroup.induction_on with | H g =>
      let h : Z ≃ₜ MulAction.fixedPoints H Z := fixedPointsBotHomeomorph hH'
      let e : C(Z, MulAction.fixedPoints H Z) := h
      let e' : C(MulAction.fixedPoints H Z, Z) := h.symm
      exact ((ContinuousMap.Homotopic.refl e).comp (hZ (g : Γ))).comp
        (ContinuousMap.Homotopic.refl e')
    rw [integralPullback_eq_of_homotopic (key LensSphere.smul_homotopic_id w),
      integralPullback_eq_of_homotopic (key smul_homotopic_id w),
      integralPullback_id, integralPullback_id]

/-- The orientations of the fixed point sets induced by an orientation of the sphere. -/
def hopfOrientation (ℓ : Fin (j + 1 + 1) → ZMod m)
    (o : CohomologyOrientation (sphere (0 : EuclideanSpace ℂ (Fin (j + 1 + 1))) 1)
      (2 * j + 1 + 2)) :
    HopfOrientation Γ S₁ (WeightSphere m ℓ) fun _ : Subgroup Γ ↦ 2 * j + 1 + 2 where
  source _ hH _ := CohomologyOrientation.congr (U := S₁) o
    (fixedPointsBotHomeomorph (mem_hopfSupport_iff.1 hH))
  target _ hH _ := CohomologyOrientation.congr (U := WeightSphere m ℓ) o
    (fixedPointsBotHomeomorph (mem_hopfSupport_iff.1 hH))

theorem hopfOrientation_degree
    (o : CohomologyOrientation (sphere (0 : EuclideanSpace ℂ (Fin (j + 1 + 1))) 1)
      (2 * j + 1 + 2)) {H : Subgroup Γ}
    (hH : H ∈ hopfSupport S₁ (WeightSphere m ℓ) fun _ : Subgroup Γ ↦ 2 * j + 1 + 2)
    (h0 : 0 < 2 * j + 1 + 2) (f : GMap Γ S₁ (WeightSphere m ℓ)) :
    (hopfOrientation ℓ o).degree hH h0 f = degree f.1 :=
  (mapDegree_congr (U := S₁) (V := WeightSphere m ℓ) o o _ _ f.1 (f.fixed H)
    fun _ ↦ rfl).trans (mapDegree_eq_sphereDegree (LensSphere.finrank_eq j) o f.1)

end Dimension

omit [NeZero m] in
/-- For `n = 1` the sphere is the unit circle. -/
def circleHomeomorph (ℓ : Fin (0 + 1) → ZMod m) : WeightSphere m ℓ ≃ₜ Circle :=
  (toSphere ℓ).trans (isometrySphere oneIsometry)

omit [NeZero m] in
/-- The map `z ↦ zᵈ exp(iφ(z))` has degree `d`. -/
theorem degree_eq_of_circle {ℓ : Fin (0 + 1) → ZMod m}
    (f : C(LensSphere m (1 : Fin (0 + 1) → (ZMod m)ˣ), WeightSphere m ℓ)) (d : ℤ)
    (φ : C(LensSphere m (1 : Fin (0 + 1) → (ZMod m)ˣ), ℝ))
    (h : ∀ x, circleHomeomorph ℓ (f x) =
      LensSphere.circleHomeomorph 1 x ^ d * Circle.exp (φ x)) : degree f = d := by
  let g : C(LensSphere m (1 : Fin (0 + 1) → (ZMod m)ˣ),
      LensSphere m (1 : Fin (0 + 1) → (ZMod m)ˣ)) :=
    ⟨fun x ↦ (LensSphere.toSphere 1).symm (toSphere ℓ (f x)), by fun_prop⟩
  have hg : g = LensSphere.twist 1 1 d φ := ContinuousMap.ext fun x ↦
    (LensSphere.circleHomeomorph 1).injective
      ((h x).trans (LensSphere.circleHomeomorph_twist d φ x).symm)
  exact (congrArg LensSphere.degree hg).trans (LensSphere.degree_twist d φ)

/-- For `n = k + 1 ≥ 2` every integer congruent to the degree of a `ℤ/m`-map
`S(1, …, 1) → S(ℓ₁, …, ℓₙ)` is the degree of such a map. -/
theorem exists_degree_eq (hk : 1 ≤ k)
    (f : GMap Γ (LensSphere m (1 : Fin (k + 1) → (ZMod m)ˣ)) (WeightSphere m ℓ)) {d : ℤ}
    (hd : d ≡ degree f.1 [ZMOD m]) :
    ∃ g : GMap Γ (LensSphere m (1 : Fin (k + 1) → (ZMod m)ˣ)) (WeightSphere m ℓ),
      degree g.1 = d := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨o⟩ := nonempty_sphere_cohomologyOrientation (LensSphere.finrank_eq j)
  have hH := (mem_hopfSupport_iff (ℓ := ℓ)).2 rfl
  obtain ⟨g, hg, -⟩ := (hopfAssumptions ℓ).exists_degree_eq (hopfOrientation ℓ o) hH (by omega)
    (by rw [LensSphere.fixedAbove_bot]; exact empty_subset _) f (d := d)
    (by rwa [hopfOrientation_degree, LensSphere.card_group])
  exact ⟨g, (hopfOrientation_degree o hH _ g).symm.trans hg⟩

/-- **The degree of a `ℤ/m`-map** from `S(1, …, 1)` to the unit sphere of the representation with
weights `ℓ₁, …, ℓₙ` is `ℓ₁ ⋯ ℓₙ` in `ℤ/m`. -/
theorem degree_eq_prod
    (f : GMap Γ (LensSphere m (1 : Fin (k + 1) → (ZMod m)ˣ)) (WeightSphere m ℓ)) :
    (degree f.1 : ZMod m) = ∏ i, ℓ i := by
  let P := powGMap ℓ (fun i ↦ ((ℓ i).val : ℤ)) fun i ↦ by simp
  have hP : (degree P.1 : ZMod m) = ∏ i, ℓ i := by
    rw [degree_powGMap]
    simp
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · let cr := LensSphere.circleHomeomorph (1 : Fin (0 + 1) → (ZMod m)ˣ)
    let cs := circleHomeomorph ℓ
    have hcs (a : Γ) (y : WeightSphere m ℓ) :
        cs (a • y) = ZMod.toCircle (ℓ 0 * a.toAdd) * cs y := Circle.ext (coord_smul a y 0)
    let F : C(Circle, Circle) := ⟨fun z ↦ cs (f.1 (cr.symm z)), by fun_prop⟩
    obtain ⟨φ, hφ⟩ := exists_circle_eq_zpow_mul_exp F
    have hF (z : Circle) : F (ZMod.toCircle (1 : ZMod m) * z) =
        ZMod.toCircle (ℓ 0) * F z := by
      have h1 : cr.symm (ZMod.toCircle (1 : ZMod m) * z) =
          (Multiplicative.ofAdd (1 : ZMod m)) • cr.symm z := by
        rw [Homeomorph.symm_apply_eq]
        refine Eq.symm ((LensSphere.circleHomeomorph_smul _ _).trans ?_)
        rw [cr.apply_symm_apply z]
        simp
      change cs (f.1 (cr.symm _)) = _ * cs (f.1 (cr.symm z))
      rw [h1, f.2, hcs]
      simp
    have h1 := (circle_twisted_equivariant hφ hF).1
    rw [← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, mul_one] at h1
    have hd : degree f.1 = F.circleDegree := degree_eq_of_circle f.1 _ (φ.comp cr) fun x ↦ by
      have h2 := hφ (cr x)
      change cs (f.1 (cr.symm (cr x))) = _ at h2
      rwa [cr.symm_apply_apply] at h2
    rw [Fin.prod_univ_one, hd]
    exact (ZMod.injective_toCircle h1).symm
  · rw [← hP, ZMod.intCast_eq_intCast_iff]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨o⟩ := nonempty_sphere_cohomologyOrientation (LensSphere.finrank_eq j)
    have hH := (mem_hopfSupport_iff (ℓ := ℓ)).2 rfl
    have h := (hopfAssumptions ℓ).degree_modEq (hopfOrientation ℓ o) hH (by omega) f P
      (fun p ↦ f.fixed ⊥ p.2) (by fun_prop)
      (fun _ _ x hx ↦ ((Set.ext_iff.1 LensSphere.fixedAbove_bot _).1 hx).elim) (fun _ _ ↦ rfl)
      (fun x hx ↦ ((Set.ext_iff.1 LensSphere.fixedAbove_bot _).1 hx).elim)
    rwa [hopfOrientation_degree, hopfOrientation_degree, LensSphere.card_group] at h

end WeightSphere

end TopComb
