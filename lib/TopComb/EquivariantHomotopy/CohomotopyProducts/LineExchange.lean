module

public import TopComb.EquivariantHomotopy.CohomotopyModules.Operators

/-!
# The exchange of two lines

Let `F` be a half exact functor on pointed `G`-spaces with values in a preadditive category and with
suspension isomorphisms. The exchange map of the two circles in `S¹ ∧ S¹ ∧ X` induces
multiplication by `-1` on `F(S¹ ∧ S¹ ∧ X)`. After a suspension with `S^ℂ` the exchange map is
connected by a path of linear maps with the reflection of one coordinate, and this reflection is the
inverse in the group of stable maps. This is the source of the signs in the compatibility of
suspension isomorphisms with stable maps of integral degrees
(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II §6, p. 144 and III §3, p. 193).

* `lineInv_coe`: the inversion of `S^ℝ` is `s ↦ -s`.
* `lineRotation`: a path of reflections of `ℂ ⊕ ℝ ⊕ ℝ` between the exchange of the last two
  coordinates and the reflection of the real axis of `ℂ`.
* `classOfMap_twist_line`: the stable class of the exchange map is `-1`.
* `SuspensionFunctor.map_twist_line`: the value of a functor on the exchange map is `-1`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint unitInterval

universe u v w

namespace TopComb

open PointedGSpace

variable {G : Type u} [Group G]

/-- **The inversion** `t ↦ 1 - t` of the circle `S^ℝ` is the map `s ↦ -s`. -/
theorem lineInv_coe (s : TrivialRep G 1) :
    (lineInv G).1 (s : OnePoint (TrivialRep G 1)) =
      OnePoint.some (X := TrivialRep G 1) fun _ ↦ -s 0 := by
  obtain ⟨⟨t, ht⟩, rfl⟩ := (openIntervalHomeomorph G).surjective s
  have h1 : lineCoord G t = (openIntervalHomeomorph G ⟨t, ht⟩ : OnePoint (TrivialRep G 1)) :=
    dite_eq_left ht
  have ht' : σ t ∈ openInterval := ⟨fun h ↦ ht.2 (by rw [← symm_symm t, h, symm_zero]),
    fun h ↦ ht.1 (by rw [← symm_symm t, h, symm_one])⟩
  rw [← h1, lineInv, lineMap_lineCoord]
  refine (dite_eq_left ht').trans (congrArg OnePoint.some (funext fun _ ↦ ?_))
  change Real.tan (Real.pi * (1 - (t : ℝ)) - Real.pi / 2) =
    -Real.tan (Real.pi * (t : ℝ) - Real.pi / 2)
  rw [← Real.tan_neg]
  congr 1
  ring

section Rotation

omit [Group G]

theorem re_smul_line (c : ℝ) (z : TrivialLine G) : Complex.re (c • z) = c * Complex.re z :=
  Complex.re_ofReal_mul c z

theorem im_smul_line (c : ℝ) (z : TrivialLine G) : Complex.im (c • z) = c * Complex.im z :=
  Complex.im_ofReal_mul c z

variable (G) in
/-- The representation `ℂ ⊕ ℝ ⊕ ℝ` (with a trivial summand). -/
abbrev LineSquare : Type := ((TrivialLine G × PUnit.{1}) × TrivialRep G 1) × TrivialRep G 1

/-- The coefficient of the reflection. -/
def lineCoeff (t : ℝ) (p : LineSquare G) : ℝ :=
  2 * (t * Complex.re p.1.1.1 + (1 - t) * (p.1.2 0 - p.2 0)) / (t ^ 2 + 2 * (1 - t) ^ 2)

theorem lineNorm_pos (t : ℝ) : 0 < t ^ 2 + 2 * (1 - t) ^ 2 := by
  nlinarith [sq_nonneg (3 * t - 2)]

/-- The reflection of `ℂ ⊕ ℝ ⊕ ℝ` in the hyperplane orthogonal to `(t, 1 - t, -(1 - t))`, as a
vector of the real axis of `ℂ` and the last two summands. -/
def lineReflect (t : ℝ) (p : LineSquare G) : LineSquare G :=
  ((((⟨Complex.re p.1.1.1 - lineCoeff t p * t, Complex.im p.1.1.1⟩ : ℂ), p.1.1.2),
    fun _ ↦ p.1.2 0 - lineCoeff t p * (1 - t)), fun _ ↦ p.2 0 + lineCoeff t p * (1 - t))

theorem lineCoeff_reflect (t : ℝ) (p : LineSquare G) :
    lineCoeff t (lineReflect t p) = -lineCoeff t p := by
  have h := (lineNorm_pos t).ne'
  simp only [lineCoeff, lineReflect]
  field_simp
  ring

theorem lineReflect_reflect (t : ℝ) (p : LineSquare G) :
    lineReflect t (lineReflect t p) = p := by
  have h : ∀ s : TrivialRep G 1, (fun _ ↦ s 0) = s := fun s ↦
    funext fun i ↦ by rw [Subsingleton.elim i 0]
  refine Prod.ext (Prod.ext (Prod.ext (Complex.ext ?_ rfl) rfl) ?_) ?_
  · change (Complex.re p.1.1.1 - lineCoeff t p * t) - lineCoeff t (lineReflect t p) * t = _
    rw [lineCoeff_reflect]; ring
  · refine Eq.trans (funext fun _ ↦ ?_) (h p.1.2)
    change (p.1.2 0 - lineCoeff t p * (1 - t)) - lineCoeff t (lineReflect t p) * (1 - t) = _
    rw [lineCoeff_reflect]; ring
  · refine Eq.trans (funext fun _ ↦ ?_) (h p.2)
    change (p.2 0 + lineCoeff t p * (1 - t)) + lineCoeff t (lineReflect t p) * (1 - t) = _
    rw [lineCoeff_reflect]; ring

/-- **The path of reflections** of `ℂ ⊕ ℝ ⊕ ℝ`. For `t = 0` it is the exchange of the last two
summands, for `t = 1` the reflection of the real axis of `ℂ`. -/
def lineRotation (t : ℝ) : LineSquare G ≃ₗ[ℝ] LineSquare G :=
  LinearEquiv.ofInvolutive
    { toFun := lineReflect t
      map_add' := fun p q ↦ by
        have h : lineCoeff t (p + q) = lineCoeff t p + lineCoeff t q := by
          change 2 * (t * (Complex.re p.1.1.1 + Complex.re q.1.1.1) +
            (1 - t) * (p.1.2 0 + q.1.2 0 - (p.2 0 + q.2 0))) / _ = _
          simp only [lineCoeff]
          ring
        refine Prod.ext (Prod.ext (Prod.ext (Complex.ext ?_ rfl) rfl) (funext fun _ ↦ ?_))
          (funext fun _ ↦ ?_)
        · change (Complex.re p.1.1.1 + Complex.re q.1.1.1) - lineCoeff t (p + q) * t =
            (Complex.re p.1.1.1 - lineCoeff t p * t) + (Complex.re q.1.1.1 - lineCoeff t q * t)
          rw [h]; ring
        · change (p.1.2 0 + q.1.2 0) - lineCoeff t (p + q) * (1 - t) =
            (p.1.2 0 - lineCoeff t p * (1 - t)) + (q.1.2 0 - lineCoeff t q * (1 - t))
          rw [h]; ring
        · change (p.2 0 + q.2 0) + lineCoeff t (p + q) * (1 - t) =
            (p.2 0 + lineCoeff t p * (1 - t)) + (q.2 0 + lineCoeff t q * (1 - t))
          rw [h]; ring
      map_smul' := fun c p ↦ by
        have h : lineCoeff t (c • p) = c * lineCoeff t p := by
          have h0 : lineCoeff t (c • p) = 2 * (t * Complex.re (c • p.1.1.1) +
            (1 - t) * (c * p.1.2 0 - c * p.2 0)) / (t ^ 2 + 2 * (1 - t) ^ 2) := rfl
          rw [h0, re_smul_line]
          simp only [lineCoeff]
          ring
        refine Prod.ext (Prod.ext (Prod.ext (Complex.ext ?_ ?_) rfl) (funext fun _ ↦ ?_))
          (funext fun _ ↦ ?_)
        · refine Eq.trans ?_ (re_smul_line c _).symm
          change Complex.re (c • p.1.1.1) - lineCoeff t (c • p) * t =
            c * (Complex.re p.1.1.1 - lineCoeff t p * t)
          rw [h, re_smul_line]; ring
        · exact (im_smul_line c p.1.1.1).trans (im_smul_line c (lineReflect t p).1.1.1).symm
        · change c * p.1.2 0 - lineCoeff t (c • p) * (1 - t) =
            c * (p.1.2 0 - lineCoeff t p * (1 - t))
          rw [h]; ring
        · change c * p.2 0 + lineCoeff t (c • p) * (1 - t) =
            c * (p.2 0 + lineCoeff t p * (1 - t))
          rw [h]; ring } (lineReflect_reflect t)

theorem lineRotation_apply (t : ℝ) (p : LineSquare G) :
    lineRotation t p = lineReflect t p := rfl

theorem lineRotation_smul [Group G] (t : ℝ) (g : G) (p : LineSquare G) :
    lineRotation t (g • p) = g • lineRotation t p := rfl

theorem lineRotation_zero (p : LineSquare G) : lineRotation 0 p = ((p.1.1, p.2), p.1.2) := by
  have h : lineCoeff 0 p = p.1.2 0 - p.2 0 := by
    simp only [lineCoeff]; ring
  have h' : ∀ s : TrivialRep G 1, (fun _ ↦ s 0) = s := fun s ↦
    funext fun i ↦ by rw [Subsingleton.elim i 0]
  rw [lineRotation_apply]
  refine Prod.ext (Prod.ext (Prod.ext (Complex.ext ?_ rfl) rfl) ?_) ?_
  · change Complex.re p.1.1.1 - lineCoeff 0 p * 0 = _
    rw [mul_zero, sub_zero]
  · refine Eq.trans (funext fun _ ↦ ?_) (h' p.2)
    change p.1.2 0 - lineCoeff 0 p * (1 - 0) = _
    rw [h]; ring
  · refine Eq.trans (funext fun _ ↦ ?_) (h' p.1.2)
    change p.2 0 + lineCoeff 0 p * (1 - 0) = _
    rw [h]; ring

theorem lineRotation_one (p : LineSquare G) : lineRotation 1 p =
    ((((⟨-Complex.re p.1.1.1, Complex.im p.1.1.1⟩ : ℂ), p.1.1.2), p.1.2), p.2) := by
  have h : lineCoeff 1 p = 2 * Complex.re p.1.1.1 := by
    simp only [lineCoeff]; ring
  have h' : ∀ s : TrivialRep G 1, (fun _ ↦ s 0) = s := fun s ↦
    funext fun i ↦ by rw [Subsingleton.elim i 0]
  rw [lineRotation_apply]
  refine Prod.ext (Prod.ext (Prod.ext (Complex.ext ?_ rfl) rfl) ?_) ?_
  · change Complex.re p.1.1.1 - lineCoeff 1 p * 1 = -Complex.re p.1.1.1
    rw [h]; ring
  · refine Eq.trans (funext fun _ ↦ ?_) (h' p.1.2)
    change p.1.2 0 - lineCoeff 1 p * (1 - 1) = _
    ring
  · refine Eq.trans (funext fun _ ↦ ?_) (h' p.2)
    change p.2 0 + lineCoeff 1 p * (1 - 1) = _
    ring

theorem continuous_lineRotation :
    Continuous fun p : ℝ × LineSquare G ↦ lineRotation p.1 p.2 := by
  have h0 : Continuous fun p : ℝ × LineSquare G ↦ (p.2.1.1.1 : ℂ) :=
    continuous_fst.comp (continuous_fst.comp (continuous_fst.comp continuous_snd))
  have h1 : Continuous fun p : ℝ × LineSquare G ↦ p.2.1.2 0 :=
    (continuous_apply 0).comp (continuous_snd.comp (continuous_fst.comp continuous_snd))
  have h2 : Continuous fun p : ℝ × LineSquare G ↦ p.2.2 0 :=
    (continuous_apply 0).comp (continuous_snd.comp continuous_snd)
  have hr : Continuous fun p : ℝ × LineSquare G ↦ Complex.re p.2.1.1.1 :=
    Complex.continuous_re.comp h0
  have hi : Continuous fun p : ℝ × LineSquare G ↦ Complex.im p.2.1.1.1 :=
    Complex.continuous_im.comp h0
  have ht : Continuous fun p : ℝ × LineSquare G ↦ p.1 := continuous_fst
  have hc : Continuous fun p : ℝ × LineSquare G ↦ lineCoeff p.1 p.2 := by
    refine Continuous.div ?_ ?_ fun p ↦ (lineNorm_pos p.1).ne'
    · exact continuous_const.mul ((ht.mul hr).add ((continuous_const.sub ht).mul (h1.sub h2)))
    · fun_prop
  refine (((?_ : Continuous fun p : ℝ × LineSquare G ↦
    ((⟨Complex.re p.2.1.1.1 - lineCoeff p.1 p.2 * p.1, Complex.im p.2.1.1.1⟩ : ℂ))).prodMk
      (continuous_snd.comp (continuous_fst.comp (continuous_fst.comp continuous_snd)))).prodMk
        (continuous_pi fun _ ↦ h1.sub (hc.mul (continuous_const.sub ht)))).prodMk
          (continuous_pi fun _ ↦ h2.add (hc.mul (continuous_const.sub ht)))
  exact Complex.equivRealProdCLM.symm.continuous.comp ((hr.sub (hc.mul ht)).prodMk hi)

end Rotation

/-! ### The stable class of the exchange map -/

section Twist

variable (X : PointedGSpace.{u} G)

/-- The representation `ℂ`, written as `ℂ ⊕ 0`. -/
abbrev LineZero (G : Type u) : Type := TrivialLine G × PUnit.{1}

/-- The isomorphism `S^ℂ ∧ S¹ ∧ S¹ ∧ X ≅ S^{ℂ ⊕ ℝ ⊕ ℝ} ∧ X`. -/
def lineSquareMap : (suspension (LineZero G)).obj ((suspension (TrivialRep G 1)).obj
    ((suspension (TrivialRep G 1)).obj X)) ⟶ (suspension (LineSquare G)).obj X :=
  push (LinearEquiv.refl ℝ (LineZero G × TrivialRep G 1)) (fun _ _ ↦ rfl)
      ((suspension (TrivialRep G 1)).obj X) ≫
    push (LinearEquiv.refl ℝ (LineSquare G)) (fun _ _ ↦ rfl) X

instance : IsIso (lineSquareMap X) := by
  unfold lineSquareMap
  infer_instance

/-- The map `S^ℂ ∧ S¹ ∧ S¹ ∧ X → S^{ℂ ⊕ ℝ ⊕ ℝ} ∧ X` followed by a reflection. -/
def lineRotationMap (t : ℝ) : (suspension (LineZero G)).obj ((suspension (TrivialRep G 1)).obj
    ((suspension (TrivialRep G 1)).obj X)) ⟶ (suspension (LineSquare G)).obj X :=
  push (LinearEquiv.refl ℝ (LineZero G × TrivialRep G 1)) (fun _ _ ↦ rfl)
      ((suspension (TrivialRep G 1)).obj X) ≫
    push (lineRotation t) (fun g p ↦ lineRotation_smul t g p) X

/-- The suspension of the exchange map corresponds to the exchange of the last two coordinates. -/
theorem map_twist_comp_lineSquareMap :
    (suspension (LineZero G)).map (twist (TrivialRep G 1) (TrivialRep G 1) X) ≫ lineSquareMap X =
      lineRotationMap X 0 :=
  (push_exchange (LinearEquiv.refl ℝ (LineZero G × TrivialRep G 1)) (fun _ _ ↦ rfl)
    (lineRotation 0) (fun g p ↦ lineRotation_smul 0 g p)
    (LinearEquiv.refl ℝ (LineZero G × TrivialRep G 1)) (fun _ _ ↦ rfl)
    (LinearEquiv.refl ℝ (LineSquare G)) (fun _ _ ↦ rfl)
    (fun a b w ↦ lineRotation_zero ((a, b), w)) X).symm

/-- The inversion of the real axis of `ℂ` on `S^ℂ ∧ S¹ ∧ S¹ ∧ X`. -/
def lineInvMap (Z : PointedGSpace.{u} G) :
    (suspension (LineZero G)).obj Z ⟶ (suspension (LineZero G)).obj Z :=
  smashLeft onePoint_smul_infty onePoint_smul_infty Z.smul_pt
    (sphereExtend (lineSplit G PUnit.{1}) (lineSplit_smul G PUnit.{1}) (lineInv G))

theorem lineExtend_coe (z : LineZero G) :
    (sphereExtend (lineSplit G PUnit.{1}) (lineSplit_smul G PUnit.{1}) (lineInv G)).1
      (z : OnePoint (LineZero G)) =
        OnePoint.some (X := LineZero G) ((⟨-Complex.re z.1, Complex.im z.1⟩ : ℂ), z.2) := by
  have h := sphereExtend_coe (lineSplit G PUnit.{1}) (lineSplit_smul G PUnit.{1}) (lineInv G)
    (fun _ ↦ Complex.re z.1) (fun _ ↦ Complex.im z.1, z.2)
  exact h.trans (congrArg (fun y ↦ sphereAdd (lineSplit G PUnit.{1})
    (y, ((fun _ ↦ Complex.im z.1, z.2) : TrivialRep G 1 × PUnit.{1}))) (lineInv_coe _))

/-- The inversion corresponds to the reflection of the first coordinate. -/
theorem lineInvMap_comp_lineSquareMap :
    lineInvMap ((suspension (TrivialRep G 1)).obj ((suspension (TrivialRep G 1)).obj X)) ≫
      lineSquareMap X = lineRotationMap X 1 := by
  refine smash₃_ext fun w a b x ↦ ?_
  refine (comp_eq_of_eq _ (lineSquareMap X) rfl (comp_eq_of_eq (push _ _ _) (push _ _ X)
    (push_mk _ _ ((suspension (TrivialRep G 1)).obj X) _ a (Smash.mk b x))
      (push_mk _ _ X _ b x))).trans ?_
  refine Eq.trans ?_ (comp_eq_of_eq (push _ _ _) (push _ _ X)
    (push_mk _ _ ((suspension (TrivialRep G 1)).obj X) w a (Smash.mk b x))
      (push_mk _ _ X _ b x)).symm
  refine congrArg (Smash.mk · x) ?_
  cases w with
  | infty =>
    exact congrArg (fun w ↦ sphereAdd (LinearEquiv.refl ℝ (LineSquare G))
      (sphereAdd (LinearEquiv.refl ℝ (LineZero G × TrivialRep G 1)) (w, a), b))
        (sphereExtend (lineSplit G PUnit.{1}) (lineSplit_smul G PUnit.{1}) (lineInv G)).2
  | coe w =>
    rw [lineExtend_coe]
    cases a with
    | infty => rfl
    | coe a =>
      cases b with
      | infty => rfl
      | coe b => exact congrArg OnePoint.some (lineRotation_one ((w, a), b)).symm

theorem homotopic_lineRotationMap : Homotopic (lineRotationMap X 0) (lineRotationMap X 1) := by
  have h := homotopic_sphereSumMap X.smul_pt (lineRotation (G := G) 0) (lineRotation 1)
    (fun g p ↦ lineRotation_smul 0 g p) (fun g p ↦ lineRotation_smul 1 g p)
    (fun t ↦ (lineRotation 0).trans (lineRotation (t : ℝ)))
    (continuous_lineRotation.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_lineRotation.comp (continuous_const.prodMk continuous_snd))))
    (fun _ _ _ ↦ rfl) (fun p ↦ lineReflect_reflect _ p)
    fun p ↦ congrArg (lineReflect 1) (lineReflect_reflect _ p)
  exact h.comp (.refl _)

/-- **The exchange map of two circles is stably homotopic to the inversion of a line.** -/
theorem homotopic_twist_line :
    Homotopic ((suspension (LineZero G)).map (twist (TrivialRep G 1) (TrivialRep G 1) X))
      (lineInvMap ((suspension (TrivialRep G 1)).obj ((suspension (TrivialRep G 1)).obj X))) := by
  have h1 : ∀ f : (suspension (LineZero G)).obj ((suspension (TrivialRep G 1)).obj
      ((suspension (TrivialRep G 1)).obj X)) ⟶ (suspension (LineZero G)).obj
        ((suspension (TrivialRep G 1)).obj ((suspension (TrivialRep G 1)).obj X)),
      (f ≫ lineSquareMap X) ≫ inv (lineSquareMap X) = f := fun f ↦ by
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [← h1 ((suspension (LineZero G)).map _), ← h1 (lineInvMap _), map_twist_comp_lineSquareMap,
    lineInvMap_comp_lineSquareMap]
  exact PointedEquivariantHomotopic.comp (.refl _) (homotopic_lineRotationMap X)

/-- **The stable class of the exchange map of two circles is `-1`.** -/
theorem classOfMap_twist_line :
    StableClasses.classOfMap (suspBase (TrivialRep G 1) (suspBase (TrivialRep G 1) X.smul_pt))
        (suspBase (TrivialRep G 1) (suspBase (TrivialRep G 1) X.smul_pt))
        (map (twist (TrivialRep G 1) (TrivialRep G 1) X)) =
      -StableClasses.classOfMap (suspBase (TrivialRep G 1) (suspBase (TrivialRep G 1) X.smul_pt))
        (suspBase (TrivialRep G 1) (suspBase (TrivialRep G 1) X.smul_pt)) (.id G Smash.base) := by
  have h := StableClasses.stableClass_mk_repSmashMap (V := LineZero G)
    (suspBase (TrivialRep G 1) (suspBase (TrivialRep G 1) X.smul_pt))
    (suspBase (TrivialRep G 1) (suspBase (TrivialRep G 1) X.smul_pt)) (.id G Smash.base)
  rw [← h]
  refine (StableClasses.stableClass_mk_repSmashMap (V := LineZero G) _ _ _).symm.trans ?_
  refine Eq.trans ?_ (stableClass_neg _)
  refine congrArg stableClass (Quotient.sound ?_)
  refine PointedEquivariantHomotopic.trans (homotopic_twist_line X) ?_
  rw [repSmashMap_id]
  exact .refl _

end Twist

/-! ### The value of a functor -/

section Functor

variable [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} [C.IsClosedUnderIsomorphisms]
  {hC : IsTransferStable C} {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟]
  {F : C.FullSubcategory ⥤ 𝒟} (S : SuspensionFunctor hC F) (hF : IsHalfExact F)

/-- The exchange map of `S¹ ∧ S¹ ∧ X` as a morphism of `C`. -/
abbrev lineTwistHom (hC : IsTransferStable C) (X : C.FullSubcategory) :
    hC.lineObj (hC.lineObj X) ⟶ hC.lineObj (hC.lineObj X) :=
  ObjectProperty.homMk (twist (TrivialRep G 1) (TrivialRep G 1) X.obj)

omit [C.IsClosedUnderIsomorphisms] in
include S hF in
/-- **The exchange map of two circles** induces multiplication by `-1` on `F(S¹ ∧ S¹ ∧ X)`, for a
half exact functor `F` with suspension isomorphisms. -/
theorem SuspensionFunctor.map_twist_line (X : C.FullSubcategory) :
    F.map (lineTwistHom hC X) = -𝟙 _ := by
  let Z := hC.lineObj (hC.lineObj X)
  let φ : StableClasses Z.obj.smul_pt Z.obj.smul_pt →+ (F.obj Z ⟶ F.obj Z) :=
    AddMonoidHom.mk' (S.extension.onStable Z Z) (S.extension.onStable_add hC hF)
  have h1 : φ (StableClasses.classOfMap _ _ (map (lineTwistHom hC X).hom)) =
      F.map (lineTwistHom hC X) := S.extension.onStable_classOfMap (lineTwistHom hC X)
  have h2 : φ (StableClasses.classOfMap _ _ (map (𝟙 Z.obj))) = F.map (𝟙 Z) :=
    S.extension.onStable_classOfMap (𝟙 Z)
  rw [F.map_id] at h2
  rw [← h1, ← h2, ← map_neg]
  exact congrArg φ (classOfMap_twist_line X.obj)

end Functor

end TopComb
