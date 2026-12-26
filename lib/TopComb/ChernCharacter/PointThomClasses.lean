module

public import TopComb.ChernClasses.ThomOrientation
public import TopComb.InvolutionInvariant.IntegralClasses
public import TopComb.MiddleDimension.IntegralClasses
public import TopComb.IndexClasses.ProjectiveSeries

/-!
# Thom classes of vector spaces and unit classes

Let `V` be a complex vector space of dimension `r`. The Thom class of the bundle `V` over a point is
a class `T_V ∈ H^{2r}(V, V ∖ 0; K)` (`ComplexProjectionBundle.pointThom`).

* `ComplexProjectionBundle.pullback_thomClass`: the Thom class of a bundle `E` restricts to `T_V`
  along each complex linear frame `V → E_x`;
* `ComplexProjectionBundle.abs_pairEval_pointThom`: **the value of `T_V`** on a generator of
  `H_{2r}(V, V ∖ 0; ℤ)` is `± 1`;
* `ComplexProjectionBundle.exists_pointThom_eq`: there is a number `σ ≠ 0` such that for each `V`
  the class `T_V` is `σ^r u` with a unit class `u` in the sense of `IndexClasses.IsUnitClass`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology Module Set TauCeti MonoidalCategory
open TopComb.FramedManifolds TopComb.SimplexCochains TopComb.InvolutionInvariant
open TopComb.InvolutionSignature TopComb.IndexClasses

namespace TopComb

/-! ### Relative classes with integral cocycles -/

/-- The powers of a class are compatible with a change of rings. -/
theorem changeRing_degreePow {K L : Type} [CommRing K] [CommRing L] (f : K →+* L) {Y : TopCat.{0}}
    {r : ℕ} (e : CohomologyGroup K Y r) (k : ℕ) :
    changeRing f (r * k) (degreePow e k) = degreePow (changeRing f r e) k := by
  induction k with
  | zero => exact changeRing_cohomologyOne f
  | succ k ih =>
    refine (changeRing_cohomologyCup f (Nat.mul_succ r k).symm (degreePow e k) e).trans ?_
    exact congrArg (fun y ↦ cohomologyCup (Nat.mul_succ r k).symm y (changeRing f r e)) ih

/-- **The image of an integral relative class**: a real class with the real image in the absolute
cohomology and with the same values on the homology classes. -/
theorem exists_real_class {X : Type} [TopologicalSpace X] {A : Set X} {n : ℕ}
    (a : PairH ℤ X A (n + 1)) : ∃ b : PairH ℝ X A (n + 1),
      toAbs A (n + 1) b = changeRing (Int.castRingHom ℝ) (n + 1) (toAbs A (n + 1) a) ∧
        ∀ w : PairHomology X A (n + 1), pairEval w b = ((pairEval w a : ℤ) : ℝ) := by
  obtain ⟨φ, hφ⟩ := exists_relRepresents (k := ℤ) (M := ModuleCat.of ℤ ℤ) a
  obtain ⟨b, hb⟩ := (MiddleDimension.isCocycle_cast (k := ℝ) hφ.isCocycle).exists_relRepresents
    (k := ℝ) (M := ModuleCat.of ℝ ℝ) (A := A) (MiddleDimension.vanishesOn_cast hφ.vanishesOn)
  refine ⟨b, hb.represents.unique (represents_changeRing _ hφ.represents), fun w ↦ ?_⟩
  obtain ⟨s, hs⟩ := exists_isChainOf w
  rw [pairEval_eq hb hs, pairEval_eq hφ hs]
  exact MiddleDimension.chainValue_cast φ s

/-- Real classes with the real image of an integral class have the values of the integral class. -/
theorem pairEval_pairPull_of_integral {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {n : ℕ} (hB : Function.Injective (toAbs (k := ℝ) B (n + 1)))
    {a : PairH ℤ Y B (n + 1)} {b : PairH ℝ Y B (n + 1)}
    (h : toAbs B (n + 1) b = changeRing (Int.castRingHom ℝ) (n + 1) (toAbs B (n + 1) a))
    (j : C(X, Y)) (hj : MapsTo j A B) (w : PairHomology X A (n + 1)) :
    pairEval w (pairPull j hj (n + 1) b) = ((pairEval w (pairPull j hj (n + 1) a) : ℤ) : ℝ) := by
  obtain ⟨b', hb, hb'⟩ := exists_real_class a
  obtain rfl : b = b' := hB (h.trans hb.symm)
  rw [pairEval_pairPull, pairEval_pairPull, hb']

/-- There is an integral class with the value `1` on a local orientation of a manifold. -/
theorem exists_integral_dual {X : Type} [TopologicalSpace X] [T1Space X] (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X] {n : ℕ}
    (hn : finrank ℝ E = n + 1) {x : X} {z : PairHomology X {x}ᶜ (n + 1)}
    (hz : IsLocalOrientation x (n + 1) z) : ∃ a : PairH ℤ X {x}ᶜ (n + 1), pairEval z a = 1 := by
  obtain ⟨m, hm⟩ : ∃ m, m = n + 1 := ⟨_, rfl⟩
  obtain ⟨φ, hφ, hA, h⟩ : ∃ φ : Sing (TopCat.of X) (n + 1) → ℤ, IsCocycle φ ∧
      SimplexCochains.VanishesOn (X := TopCat.of X) {x}ᶜ φ ∧
        ∀ s, IsChainOf s z → chainValue φ s = (1 : ℤ) := by
    clear hm
    revert z hz
    rw [← hn]
    intro z hz
    let e := LocalOrientation.cohomologyEquiv ⟨z, hz⟩ (chartAt E x) (mem_chart_source E x)
      (intCoeff ℤ)
    obtain ⟨φ, hφ⟩ := exists_relRepresentsInt (e.symm (1 : ℤ))
    exact ⟨φ, hφ.isCocycle, hφ.vanishesOn, fun s hs ↦ (hφ.kronecker_eq hs).symm.trans
      ((LocalOrientation.cohomologyEquiv_apply ⟨z, hz⟩ _ _ (intCoeff ℤ) (e.symm (1 : ℤ))).symm.trans
        (e.apply_symm_apply (1 : ℤ)))⟩
  obtain ⟨a, ha⟩ := hφ.exists_relRepresents (k := ℤ) (M := ModuleCat.of ℤ ℤ) hA
  obtain ⟨s, hs⟩ := exists_isChainOf z
  exact ⟨a, (pairEval_eq ha hs).trans (h s hs)⟩

namespace ComplexProjectionBundle

variable {X V W : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {r : ℕ} (K : Type) [CommRing K]

omit [FiniteDimensional ℂ V] in
theorem hasRank_trivial_of_finrank (h : finrank ℂ V = r) : (trivial X V).HasRank r :=
  fun x ↦ (hasRank_trivial x).trans h

/-- The map `V → E`, `v ↦ (x, ι v)`, for a map `ι` with values in the fibre over `x`. -/
def frameMap (E : ComplexProjectionBundle X W) (x : X) (ι : V →L[ℂ] W)
    (h : ∀ v, ι v ∈ E.fiber x) : C(V, E.Tot) :=
  ⟨fun v ↦ .of x (ι v) (h v), Tot.continuous_iff.2 ⟨continuous_const, ι.continuous⟩⟩

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem mapsTo_frameMap {E : ComplexProjectionBundle X W} {x : X} {ι : V →L[ℂ] W}
    (h : ∀ v, ι v ∈ E.fiber x) (hι : Function.Injective ι) :
    MapsTo (E.frameMap x ι h) {0}ᶜ {z : E.Tot | z.vec ≠ 0} :=
  fun _ hv h₀ ↦ hv (hι (h₀.trans (map_zero ι).symm))

/-- **The Thom class** `T_V ∈ H^{2r}(V, V ∖ 0; K)` of a complex vector space of dimension `r`. -/
def pointThom (h : finrank ℂ V = r) : PairH K V {0}ᶜ (2 * r) :=
  pairPull ((trivial Unit V).frameMap () (.id ℂ V) fun _ ↦ (mem_fiber _).2 rfl)
    (mapsTo_frameMap _ fun _ _ h ↦ h) (2 * r) ((hasRank_trivial_of_finrank h).thomClass K)

/-- The bundle map of a frame. -/
def frameFiberMap {E : ComplexProjectionBundle X W} {x : X} {ι : V →L[ℂ] W}
    (h : ∀ v, ι v ∈ E.fiber x) (hι : Function.Injective ι) :
    FiberMap (.const Unit x) (trivial Unit V) E where
  op := .const _ ι
  mem _ v _ := h v
  inj _ _ _ h₀ := hι (h₀.trans (map_zero ι).symm)

/-- **The restrictions of the Thom class**: along each complex linear frame of a fibre the Thom
class of `E` restricts to the class `T_V`. -/
theorem HasRank.pullback_thomClass {E : ComplexProjectionBundle X W} (hr : E.HasRank r)
    (hV : finrank ℂ V = r) {x : X} {ι : V →L[ℂ] W} (h : ∀ v, ι v ∈ E.fiber x)
    (hι : Function.Injective ι) :
    pairPull (E.frameMap x ι h) (mapsTo_frameMap h hι) (2 * r) (hr.thomClass K) =
      pointThom K hV := by
  let φ := frameFiberMap h hι
  have h₁ : pairPull φ.totMap φ.mapsTo_totMap (2 * r) (hr.thomClass K) =
      (hasRank_trivial_of_finrank hV).thomClass K := by
    rw [← φ.thomMap_thomClass (hasRank_trivial_of_finrank hV) K hr, φ.thomMap_eq]
    rfl
  rw [pointThom, ← h₁]
  exact (pairPull_pairPull ((trivial Unit V).frameMap () (.id ℂ V) fun _ ↦ (mem_fiber _).2 rfl)
    (mapsTo_frameMap _ fun _ _ h ↦ h) φ.totMap φ.mapsTo_totMap (2 * r) (hr.thomClass K)).symm

/-! ### The value on a generator of the homology -/

/-- The points of `V` as points of the total space of the bundle over a point. -/
def pointFrame : C(V, (trivial Unit V).Tot) :=
  (trivial Unit V).frameMap () (.id ℂ V) fun _ ↦ (mem_fiber _).2 rfl

/-- The map `v ↦ [v : 1]` of `V` to the projective space `P(V ⊕ ℂ)`. -/
def toCompletion : C(V, (trivial Unit V).plus.Projective) :=
  (trivial Unit V).affine.comp pointFrame

omit [FiniteDimensional ℂ V] in
theorem mapsTo_toCompletion :
    MapsTo (toCompletion (V := V)) {0}ᶜ (trivial Unit V).apexCompl := fun v hv ↦
  ((trivial Unit V).affine_mem_apexCompl (pointFrame v)).2 hv

/-- The class of the completion of the bundle `V` over a point. -/
def pointCompletion (h : finrank ℂ V = r) :
    PairH K (trivial Unit V).plus.Projective (trivial Unit V).apexCompl (2 * r) :=
  (hasRank_trivial_of_finrank (X := Unit) h).completionClass K

theorem pointThom_eq_pairPull (h : finrank ℂ V = r) : pointThom K h =
    pairPull (toCompletion (V := V)) (mapsTo_toCompletion (V := V)) (2 * r)
      (pointCompletion K h) := by
  have h₁ : MapsTo (trivial Unit V).affine {z | z.vec ≠ 0} (trivial Unit V).apexCompl :=
    fun z hz ↦ ((trivial Unit V).affine_mem_apexCompl z).2 hz
  have h₂ : (trivial Unit V).affinePairMap =
      TopPair.ofSubsetMap (TopCat.ofHom (trivial Unit V).affine) h₁ :=
    pair_hom_ext fun x ↦ (TopPair.ofSubsetMap_fst_apply (TopCat.ofHom _) h₁ x).symm
  have h₃ : (hasRank_trivial_of_finrank (X := Unit) h).thomClass K =
      pairPull (trivial Unit V).affine h₁ (2 * r) (pointCompletion K h) := by
    rw [HasRank.thomClass, h₂]
    rfl
  rw [pointThom, h₃]
  exact pairPull_pairPull _ _ _ _ _ _

/-- The class of the completion of a trivial bundle is a power of the class of the tautological
line bundle. -/
theorem forget_completionClass_trivial (h : finrank ℂ V = r) :
    (trivial Unit V).completionForgetDegree K (2 * r)
      ((hasRank_trivial_of_finrank (X := Unit) h).completionClass K) =
        degreePow ((trivial Unit V).plus.taut K) r := by
  let hr := hasRank_trivial_of_finrank (X := Unit) (V := V) h
  have h₁ : hr.completionTheta K = (trivial Unit V).plus.evenTaut K ^ r := by
    rw [HasRank.completionTheta, chernPoly_trivial K hr h, Polynomial.eval₂_X_pow]
  rw [hr.forget_completionClass_eq K, h₁, map_pow]
  exact (congrArg (fun z : CohomologyRing K _ ↦ z (2 * r))
    (cohomologyOf_degreePow ((trivial Unit V).plus.taut K) r).symm).trans
      (cohomologyOf_apply_same _ _)

/-- The class `T_V` is a generator. -/
theorem exists_smul_pointThom (h : finrank ℂ V = r) (y : PairH K V {0}ᶜ (2 * r)) :
    ∃ c : K, c • pointThom K h = y := by
  let F := trivial Unit V
  let p : C(F.Tot, V) := ⟨Tot.vec, Tot.continuous_vec⟩
  have hp : MapsTo p {z | z.vec ≠ 0} {0}ᶜ := fun _ hz ↦ hz
  obtain ⟨c, hc⟩ := ((hasRank_trivial_of_finrank (X := Unit) h).bijective_smul_thomClass K).2
    (pairPull p hp (2 * r) y)
  refine ⟨c, ?_⟩
  rw [pointThom, ← map_smul]
  refine (congrArg _ hc).trans ((pairPull_pairPull _ _ _ _ _ _).trans ?_)
  exact pairPull_id _ _ _

theorem changeRing_taut {K L : Type} [CommRing K] [CommRing L] (f : K →+* L)
    (E : ComplexProjectionBundle X W) : changeRing f 2 (E.taut K) = E.taut L := by
  rw [taut, taut, circleOrbitClass, changeRing_cohomologyMap, changeRing_chernGenerator]
  rfl

theorem injective_toAbs_completion (h : finrank ℂ V = r) (n : ℕ) :
    Function.Injective (toAbs (k := K) (trivial Unit V).apexCompl n) := fun a b hab ↦ by
  refine DirectSum.of_injective n
    ((hasRank_trivial_of_finrank (X := Unit) h).injective_forget_completionPair K ?_)
  exact (completionForget_of K _ a).trans ((congrArg _ hab).trans (completionForget_of K _ b).symm)

theorem toAbs_pointCompletion_real (h : finrank ℂ V = r) :
    toAbs (k := ℝ) (trivial Unit V).apexCompl (2 * r) (pointCompletion ℝ h) =
      changeRing (Int.castRingHom ℝ) (2 * r)
        (toAbs (k := ℤ) (trivial Unit V).apexCompl (2 * r) (pointCompletion ℤ h)) := by
  refine (forget_completionClass_trivial ℝ h).trans (Eq.symm ?_)
  refine (congrArg (changeRing (Int.castRingHom ℝ) (2 * r))
    (forget_completionClass_trivial ℤ h)).trans ?_
  rw [changeRing_degreePow, changeRing_taut]

/-- The values of the real class `T_V` are those of the integral class. -/
theorem pairEval_pointThom_real {k : ℕ} (h : finrank ℂ V = k + 1)
    (z : PairHomology V {0}ᶜ (2 * k + 1 + 1)) : pairEval (n := 2 * k + 1) z (pointThom ℝ h) =
      ((pairEval (n := 2 * k + 1) z (pointThom ℤ h) : ℤ) : ℝ) := by
  have h₁ := pointThom_eq_pairPull ℝ h
  have h₂ := pointThom_eq_pairPull ℤ h
  have h₃ := pairEval_pairPull_of_integral (n := 2 * k + 1) (injective_toAbs_completion ℝ h _)
    (toAbs_pointCompletion_real h) (toCompletion (V := V)) mapsTo_toCompletion z
  rw [h₁, h₂]
  exact h₃

/-- **The value of `T_V`** on a generator of `H_{2r}(V, V ∖ 0; ℤ)` is `1` or `-1`. -/
theorem abs_pairEval_pointThom {k : ℕ} (h : finrank ℂ V = k + 1)
    {z : PairHomology V {0}ᶜ (2 * k + 1 + 1)} (hz : IsLocalOrientation (0 : V) (2 * k + 1 + 1) z) :
    |pairEval (n := 2 * k + 1) z (pointThom ℝ h)| = 1 := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  obtain ⟨y, hy⟩ := exists_integral_dual V (n := 2 * k + 1) (x := (0 : V)) (by
    rw [finrank_real_of_complex, h]
    ring) hz
  obtain ⟨c, hc⟩ := exists_smul_pointThom ℤ h y
  have h₃ : c * pairEval (n := 2 * k + 1) z (pointThom ℤ h) = 1 := by
    exact ((pairEval (n := 2 * k + 1) z).map_smul c _).symm.trans ((congrArg _ hc).trans hy)
  rw [pairEval_pointThom_real]
  rcases Int.isUnit_iff.1 (.of_mul_eq_one_right _ h₃) with h₄ | h₄ <;> rw [h₄] <;> simp

/-! ### Products -/

/-- The product `V × W` as the total space of the sum of the bundles `V` and `W` over a point. -/
def prodFrame : C(V × W, ((trivial Unit V).sum (trivial Unit W)).Tot) :=
  ⟨fun z ↦ .of () (WithLp.toLp 2 z)
      ((mem_fiber_sum _).2 ⟨(mem_fiber _).2 rfl, (mem_fiber _).2 rfl⟩),
    Tot.continuous_iff.2 ⟨continuous_const, WithLp.prod_continuous_toLp 2 V W⟩⟩

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem mapsTo_prodFrame : MapsTo (prodFrame (V := V) (W := W)) {0}ᶜ {z | z.vec ≠ 0} :=
  fun _ hz h ↦ hz (congrArg (WithLp.ofLp (p := 2)) h)

theorem pullback_thomClass_sum {s : ℕ} (hV : finrank ℂ V = r) (hW : finrank ℂ W = s) :
    pairPull (prodFrame (V := V) (W := W)) mapsTo_prodFrame (2 * (r + s))
      (((hasRank_trivial_of_finrank (X := Unit) hV).sum
        (hasRank_trivial_of_finrank hW)).thomClass ℝ) =
      crossAt (V := V) (W := W) (two_mul_add_two_mul r s) (pointThom ℝ hV) (pointThom ℝ hW) := by
  let hr := hasRank_trivial_of_finrank (X := Unit) hV
  let hs := hasRank_trivial_of_finrank (X := Unit) hW
  let F := trivial Unit V
  let G := trivial Unit W
  let a : PairH ℝ F.Tot {z | z.vec ≠ 0} (2 * r) := hr.thomClass ℝ
  let b : PairH ℝ G.Tot {z | z.vec ≠ 0} (2 * s) := hs.thomClass ℝ
  have hF : IsOpen {z : F.Tot | z.vec ≠ 0} := F.isOpen_vec_ne_zero
  have hG : IsOpen {z : G.Tot | z.vec ≠ 0} := G.isOpen_vec_ne_zero
  have hZ : ∀ z ∈ {z : (F.sum G).Tot | z.vec ≠ 0}, F.totFst G z ∈ {z : F.Tot | z.vec ≠ 0} ∨
      F.totSnd G z ∈ {z : G.Tot | z.vec ≠ 0} := F.vec_ne_zero_subset G
  have h₁ : (hr.sum hs).thomClass ℝ = BaseBordism.relCup (F.totFst G) (F.totSnd G) hF hG hZ
      (two_mul_add_two_mul r s) a b := by
    rw [← hr.thomCup_thomClass ℝ hs, thomCup, BaseBordism.relCup]
    exact congrArg (fun l ↦ TopCat.singularRelativeCupPullback ℝ (λ_ (ModuleCat.of ℝ ℝ)).inv l _ _
      _ _ _ _ _ _ _ a b)
        (unitors_equal (C := ModuleCat.{0} ℝ))
  have hf : MapsTo ((trivial Unit V).frameMap () (.id ℂ V) fun _ ↦ (mem_fiber _).2 rfl) {0}ᶜ
      {z | z.vec ≠ 0} := mapsTo_frameMap _ fun _ _ h ↦ h
  have hg : MapsTo ((trivial Unit W).frameMap () (.id ℂ W) fun _ ↦ (mem_fiber _).2 rfl) {0}ᶜ
      {z | z.vec ≠ 0} := mapsTo_frameMap _ fun _ _ h ↦ h
  rw [h₁, crossAt, cross_eq_relCup]
  refine (BaseBordism.pairPull_relCup hF hG hZ _ a prodFrame mapsTo_prodFrame b).trans (.symm ?_)
  refine (BaseBordism.relCup_pairPull (A₂' := {0}ᶜ) isOpen_compl_singleton hG _ _
    isOpen_compl_singleton _ hg forall_mem_or b).trans ?_
  exact BaseBordism.relCup_pairPull_left isOpen_compl_singleton hF hG _ hf _ _ a b

/-! ### Unit classes -/

/-- A complex linear isomorphism as a real linear isomorphism. -/
def realIso {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] (φ : V ≃L[ℂ] W) : V ≃L[ℝ] W where
  toLinearEquiv := φ.toLinearEquiv.restrictScalars ℝ
  continuous_toFun := φ.continuous
  continuous_invFun := φ.symm.continuous

/-- The class `T_V` of a space that is isomorphic to a product. -/
theorem pointThom_eq_crossAt {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [FiniteDimensional ℂ U] {s : ℕ} (hV : finrank ℂ V = r) (hW : finrank ℂ W = s)
    (hU : finrank ℂ U = r + s) (φ : U ≃L[ℂ] V × W) : pointThom ℝ hU =
      linPull (V := U) (W := V × W) (realIso φ) (2 * (r + s))
        (crossAt (V := V) (W := W) (two_mul_add_two_mul r s) (pointThom ℝ hV)
          (pointThom ℝ hW)) := by
  let ι : U →L[ℂ] WithLp 2 (V × W) :=
    (φ.trans (WithLp.prodContinuousLinearEquiv 2 ℂ V W).symm : U →L[ℂ] WithLp 2 (V × W))
  have hι : Function.Injective ι :=
    (φ.trans (WithLp.prodContinuousLinearEquiv 2 ℂ V W).symm).injective
  have h (v) : ι v ∈ ((trivial Unit V).sum (trivial Unit W)).fiber () :=
    (mem_fiber_sum _).2 ⟨(mem_fiber _).2 rfl, (mem_fiber _).2 rfl⟩
  rw [← ((hasRank_trivial_of_finrank (X := Unit) hV).sum
    (hasRank_trivial_of_finrank hW)).pullback_thomClass ℝ hU h hι, ← pullback_thomClass_sum]
  exact (pairPull_pairPull (realIso φ : C(U, V × W)) (mapsTo_linear (realIso φ))
    (prodFrame (V := V) (W := W)) mapsTo_prodFrame (2 * (r + s)) _).symm

theorem pointThom_eq_linPull (hV : finrank ℂ V = r) (hW : finrank ℂ W = r) (φ : V ≃L[ℂ] W) :
    pointThom ℝ hV = linPull (V := V) (W := W) (realIso φ) (2 * r) (pointThom ℝ hW) := by
  rw [← (hasRank_trivial_of_finrank (X := Unit) hW).pullback_thomClass ℝ hV (x := ())
    (ι := (φ : V →L[ℂ] W)) (fun _ ↦ (mem_fiber _).2 rfl) φ.injective]
  exact (pairPull_pairPull (realIso φ : C(V, W)) (mapsTo_linear (realIso φ))
    ((trivial Unit W).frameMap () (.id ℂ W) fun _ ↦ (mem_fiber _).2 rfl)
    (mapsTo_frameMap _ fun _ _ h ↦ h) (2 * r) _).symm

theorem exists_thomScale : ∃ σ : ℝ, pointThom ℝ (V := ℂ) (finrank_self ℂ) = σ • planeClass :=
  (IsGenerator.exists_smul_eq (V := ℂ) ⟨inferInstance, Complex.finrank_real_complex, le_rfl,
    planeClass_ne_zero⟩ _)

/-- The number `σ` with `T_ℂ = σ ω` for the fixed class `ω ∈ H²(ℂ, ℂ ∖ 0; ℝ)`. -/
def thomScale : ℝ := exists_thomScale.choose

theorem pointThom_complex :
    pointThom ℝ (V := ℂ) (finrank_self ℂ) = thomScale • planeClass := exists_thomScale.choose_spec

theorem pointThom_ne_zero {k : ℕ} (h : finrank ℂ V = k + 1) : pointThom ℝ h ≠ 0 := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  obtain ⟨u, hu⟩ := exists_isGenerator (V := V) (n := 2 * (k + 1)) (by omega)
    (by rw [finrank_real_of_complex, h])
  obtain ⟨c, hc⟩ := exists_smul_pointThom ℝ h u
  exact fun h₀ ↦ hu.ne_zero (by rw [← hc, h₀, smul_zero])

theorem thomScale_ne_zero : thomScale ≠ 0 := fun h ↦
  pointThom_ne_zero (V := ℂ) (k := 0) (finrank_self ℂ) (by rw [pointThom_complex, h, zero_smul])

/-- **The Thom classes and the unit classes**: `T_V = σ^r u` with a unit class `u`. -/
theorem exists_pointThom_eq {k : ℕ} (h : finrank ℂ V = k + 1) :
    ∃ u : PairH ℝ V {0}ᶜ (2 * (k + 1)), IsUnitClass u ∧
      pointThom ℝ h = thomScale ^ (k + 1) • u := by
  induction k generalizing V with
  | zero =>
    let φ : V ≃L[ℂ] ℂ := .ofFinrankEq (h.trans (finrank_self ℂ).symm)
    refine ⟨linPull (V := V) (W := ℂ) (realIso φ) 2 planeClass, ⟨0, rfl, (realIso φ).trans
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℂ).symm, .inl ?_⟩, ?_⟩
    · rw [stdClass, linPull_linPull]
      exact congrArg (fun χ ↦ linPull χ 2 planeClass) (ContinuousLinearEquiv.ext rfl)
    · rw [pow_one, ← map_smul, ← pointThom_complex]
      exact pointThom_eq_linPull h (finrank_self ℂ) φ
  | succ k ih =>
    have h₁ : finrank ℂ (EuclideanSpace ℂ (Fin (k + 1))) = k + 1 := finrank_euclideanSpace_fin
    let φ : V ≃L[ℂ] EuclideanSpace ℂ (Fin (k + 1)) × ℂ :=
      .ofFinrankEq (by rw [h, finrank_prod, h₁, finrank_self])
    obtain ⟨u, hu, hu'⟩ := ih h₁
    have h₂ : 2 * (k + 1) + 2 = 2 * (k + 1 + 1) := rfl
    refine ⟨_, (hu.crossAt_planeClass (.refl ℝ ℂ) (m := 2 * (k + 1 + 1)) h₂).linPull
      (W := V) (realIso φ), ?_⟩
    rw [pointThom_eq_crossAt h₁ (finrank_self ℂ) h φ, hu', pointThom_complex, linPull_refl,
      map_smul, map_smul, LinearMap.map_smul₂, map_smul, smul_smul, ← pow_succ']

end ComplexProjectionBundle

end TopComb
