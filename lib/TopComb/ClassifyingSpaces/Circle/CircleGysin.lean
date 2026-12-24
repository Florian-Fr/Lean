module

public import TopComb.ClassifyingSpaces.Circle.PowerLine
public import TopComb.ClassifyingSpaces.Circle.VectorBundleGysin
public import TauCeti.Topology.VectorBundle.RestrictScalars
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
public import Mathlib.Analysis.Complex.Isometry

/-!
# The Gysin sequence of a principal circle bundle

Let `P` be a circle space with a numeration and `L_m` the `m`-th power of its line bundle over
`Y = P/S¹`. For every commutative ring `K` the bundle `L_m` has a Thom class, and the Thom
isomorphism holds with all coefficients. Since the unit sphere bundle of `L_m` is
`P/μ_m → Y`, one gets the Gysin sequence

`⋯ → Hᵖ(Y; M) --(⌣ e)--> Hᵖ⁺²(Y; M) → Hᵖ⁺²(P/μ_m; M) → Hᵖ⁺¹(Y; M) → ⋯`

of T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.2, pp. 184–185, with an
Euler class `e ∈ H²(Y; K)` of `L_m`. Euler classes are natural for equivariant maps.

* `TopComb.CircleNumeration.IsLineEulerClass`: the Euler classes of `L_m`;
* `TopComb.CircleNumeration.exists_isLineEulerClass`: existence;
* `TopComb.CircleNumeration.IsLineEulerClass.pullback`: naturality;
* `TopComb.CircleNumeration.IsLineEulerClass.exists_gysin_roots`,
  `TopComb.CircleNumeration.IsLineEulerClass.exists_gysin`: the Gysin sequences of `P/μ_m → Y` and
  of `P → Y`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology MulAction TauCeti Bundle Module

namespace TopComb

/-- A relative class of a vector bundle **generates on the fibres** if its restriction to every
fibre pair `(E_b, E_b ∖ 0)` generates the cohomology of this pair in the same degree. In degree
`dim F` this is the condition for a Thom class. -/
def GeneratesOnFibers {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F]
    (E : B → Type) [TopologicalSpace (TotalSpace F E)] [∀ b, Zero (E b)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] {K : Type} [CommRing K] {r : ℕ}
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r) : Prop :=
  ∀ b, Submodule.span K {TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ u} = ⊤

/-- **The Thom isomorphism over a numerable base**, for a class of a given degree `r = dim F` that
restricts to a generator on every fibre. -/
theorem bijective_thomMap_of_generatesOnFibers {B : Type} [TopologicalSpace B] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {E : B → Type}
    [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] {K : Type} [CommRing K]
    (M : ModuleCat.{0} K) (hE : IsCountablyNumerable F E) {r : ℕ} (hr : finrank ℝ F = r)
    (h2 : 2 ≤ r)
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r}
    (hu : GeneratesOnFibers F E u) {p m : ℕ} (h : p + r = m) :
    Function.Bijective (thomMap F E M r p m h u) := by
  subst hr
  exact IsThomClass.bijective_thomMap_of_partition M hE h2 (isThomClass_iff.2 ⟨inferInstance, hu⟩) h

namespace CircleNumeration

variable {P : Type} [TopologicalSpace P] [MulAction Circle P] (N : CircleNumeration P) (m : ℕ)

/-- The real structure of the fibres is the restriction of the complex one. -/
instance (b : orbitRel.Quotient Circle P) : IsScalarTower ℝ ℂ ((N.powerLine m).Fiber b) :=
  inferInstanceAs (IsScalarTower ℝ ℂ ℂ)

/-- The power line as a real plane bundle. -/
instance vectorBundle_real : VectorBundle ℝ ℂ (N.powerLine m).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ ℂ (N.powerLine m).Fiber

/-- The power line has a countable partition of unity subordinate to trivializing sets. -/
theorem isCountablyNumerable [ContinuousConstSMul Circle P] :
    IsCountablyNumerable ℂ (N.powerLine m).Fiber :=
  ⟨N.partition, fun i ↦ ⟨(N.powerLine m).localTriv i,
    Trivialization.isLinear_restrictScalars ℝ ℂ _, fun _ h ↦ h⟩⟩

variable {m} {K : Type} [CommRing K]

variable (m) in
/-- A class in `H²(P/S¹; K)` is an **Euler class of the line `L_m`** if it is the Euler class of a
Thom class of `L_m`, that is, of a class in `H²(L_m, L_m ∖ 0; K)` that restricts to a generator of
the relative cohomology of every fibre. -/
def IsLineEulerClass (e : (TopCat.of (orbitRel.Quotient Circle P)).singularCohomology
    (ModuleCat.of K K) K (ModuleCat.of K K) 2) : Prop :=
  ∃ u : (thomPair ℂ (N.powerLine m).Fiber).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) 2,
    GeneratesOnFibers ℂ (N.powerLine m).Fiber u ∧ eulerOf ℂ (N.powerLine m).Fiber u = e

variable (m K) in
/-- The power line has an Euler class with coefficients in every commutative ring. -/
theorem exists_isLineEulerClass : ∃ e : (TopCat.of (orbitRel.Quotient Circle P)).singularCohomology
    (ModuleCat.of K K) K (ModuleCat.of K K) 2, N.IsLineEulerClass m e := by
  suffices H : ∀ r, finrank ℝ ℂ = r →
      ∃ u : (thomPair ℂ (N.powerLine m).Fiber).singularCohomology (ModuleCat.of K K) K
        (ModuleCat.of K K) r, GeneratesOnFibers ℂ (N.powerLine m).Fiber u by
    obtain ⟨u, hu⟩ := H 2 Complex.finrank_real_complex
    exact ⟨_, u, hu, rfl⟩
  rintro r rfl
  obtain ⟨u, hu⟩ := (VectorBundleOrientation.complex ℂ (N.powerLine m).Fiber).exists_isThomClass
    (by rw [Fintype.card_fin, finrank_real_eq_two_mul_finrank_complex]) K
  exact ⟨u, (isThomClass_iff.1 hu).2⟩

section Naturality

variable {P' : Type} [TopologicalSpace P'] [MulAction Circle P'] (N' : CircleNumeration P')
  (l : C(P, P')) (k : ℕ) (hl : ∀ (g : Circle) x, l (g • x) = g ^ k • l x)
  (f : C(orbitRel.Quotient Circle P, orbitRel.Quotient Circle P'))
  (hf : ∀ x, f (proj x) = proj (l x))

/-- The quotient of the coordinates of `x` and `l x` in the chosen charts. -/
private def ratio (b : orbitRel.Quotient Circle P) : Circle :=
  (N'.c ((N'.powerLine m).indexAt (f b)) (l b.out))⁻¹ ^ m /
    (N.c ((N.powerLine (k * m)).indexAt b) b.out)⁻¹ ^ (k * m)

/-- The fibre isomorphism of the lines over the map of orbit spaces. -/
private def fiberEquiv (b : orbitRel.Quotient Circle P) :
    (N.powerLine (k * m)).Fiber b ≃L[ℝ] (N'.powerLine m).Fiber (f b) :=
  (rotation (ratio (m := m) N N' l k f b)).toContinuousLinearEquiv

include hl hf

private theorem fiberEquiv_toLine (x : P) (z : ℂ) :
    TotalSpace.mk' ℂ (f (N.toLine (k * m) (x, (z : CirclePowerRep (k * m)))).proj)
      (fiberEquiv N N' l k f _ (N.toLine (k * m) (x, (z : CirclePowerRep (k * m)))).2) =
        N'.toLine m (l x, (z : CirclePowerRep m)) := by
  let b : orbitRel.Quotient Circle P := proj x
  let i := (N.powerLine (k * m)).indexAt b
  let j := (N'.powerLine m).indexAt (f b)
  obtain ⟨g, hg⟩ : ∃ g : Circle, g • x = b.out := Quotient.mk_out (s := orbitRel Circle P) x
  have hi : 0 < N.rho i x := (N.powerLine (k * m)).mem_baseSet_at b
  have hj : 0 < N'.rho j (l x) := by
    have h : 0 < N'.weight j (f b) := (N'.powerLine m).mem_baseSet_at (f b)
    exact h.trans_eq (congrArg (N'.weight j) (hf x))
  have hr : ratio (m := m) N N' l k f b = (N'.c j (l x))⁻¹ ^ m / (N.c i x)⁻¹ ^ (k * m) := by
    change (N'.c j (l b.out))⁻¹ ^ m / (N.c i b.out)⁻¹ ^ (k * m) = _
    rw [← hg, hl, N'.c_smul hj, N.c_smul hi, mul_inv, mul_inv, mul_pow, mul_pow, ← inv_pow,
      ← pow_mul, mul_div_mul_left_eq_div]
  have hz : ((ratio (m := m) N N' l k f b : Circle) : ℂ) *
      ((((N.c i x)⁻¹ ^ (k * m) : Circle) : ℂ) * z) = (((N'.c j (l x))⁻¹ ^ m : Circle) : ℂ) * z := by
    rw [← mul_assoc, ← Circle.coe_mul, hr, div_mul_cancel]
  refine (((N'.powerLine m).localTriv j).injOn (N'.powerLine m |>.mem_baseSet_at (f b)) hj ?_)
  refine Eq.trans ?_ (N'.localTriv_toLine m (l x, (z : CirclePowerRep m)) hj).symm
  refine Prod.ext (hf x) ?_
  refine Eq.trans ?_ hz
  change (((N'.change j j (f b))⁻¹ ^ m : Circle) : ℂ) *
    (((ratio (m := m) N N' l k f b : Circle) : ℂ) *
      ((((N.c i x)⁻¹ ^ (k * m) : Circle) : ℂ) * z)) = _
  rw [N'.change_self, inv_one, one_pow, Circle.coe_one, one_mul]

private theorem continuous_fiberEquiv [ContinuousSMul Circle P] :
    Continuous fun v : TotalSpace ℂ (N.powerLine (k * m)).Fiber ↦
      TotalSpace.mk' ℂ (f v.proj) (fiberEquiv N N' l k f v.proj v.2) := by
  have hq : IsQuotientMap (N.toLine (k * m)) :=
    (N.isOpenMap_toLine (k * m)).isQuotientMap (N.continuous_toLine _) (N.toLine_surjective _)
  have hc : Continuous fun y : P × ℂ ↦ N'.toLine m (l y.1, (y.2 : CirclePowerRep m)) :=
    (N'.continuous_toLine m).comp ((l.continuous.comp continuous_fst).prodMk continuous_snd)
  exact hq.continuous_iff.2 (hc.congr fun y ↦ (fiberEquiv_toLine N N' l k hl f hf y.1 y.2).symm)

variable {N'}

/-- **Naturality of Euler classes along a power map.** Let `l : P → P'` be a map with
`l (λ x) = λᵏ l(x)`, and let `f` be the map of orbit spaces of `l`. Then `f^*` maps Euler classes
of the line `L_m` over `P'/S¹` to Euler classes of the line `L_{km}` over `P/S¹`. -/
theorem IsLineEulerClass.pullback_pow [ContinuousSMul Circle P]
    {e : (TopCat.of (orbitRel.Quotient Circle P')).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) 2} (he : N'.IsLineEulerClass m e) :
    N.IsLineEulerClass (k * m) (TopCat.singularCohomologyMap (TopCat.ofHom f) 2 e) := by
  obtain ⟨u, hu, rfl⟩ := he
  have hφ := continuous_fiberEquiv (m := m) N N' l k hl f hf
  suffices H : ∀ r, finrank ℝ ℂ = r →
      ∀ u : (thomPair ℂ (N'.powerLine m).Fiber).singularCohomology (ModuleCat.of K K) K
        (ModuleCat.of K K) r,
      GeneratesOnFibers ℂ (N'.powerLine m).Fiber u →
        GeneratesOnFibers ℂ (N.powerLine (k * m)).Fiber
          (TopPair.singularCohomologyMap (thomPairMapOfFiberwise hφ) _ u) by
    refine ⟨_, H 2 Complex.finrank_real_complex u hu, ?_⟩
    exact ConcreteCategory.congr_hom (eulerClass_thomPairMapOfFiberwise (R := ModuleCat.of K K)
      (k := K) (M := ModuleCat.of K K) hφ 2) u
  rintro r rfl u hu
  exact (isThomClass_iff.1 (IsThomClass.thomPairMapOfFiberwise (F := ℂ) (u := u)
    (isThomClass_iff.2 ⟨inferInstance, hu⟩) hφ)).2

omit hl hf in
/-- **Naturality of Euler classes.** An equivariant map `l : P → P'` pulls Euler classes of the line
`L_m` over `P'/S¹` back to Euler classes of the line `L_m` over `P/S¹`. -/
theorem IsLineEulerClass.pullback [ContinuousSMul Circle P]
    (hl : ∀ (g : Circle) x, l (g • x) = g • l x)
    {e : (TopCat.of (orbitRel.Quotient Circle P')).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) 2} (he : N'.IsLineEulerClass m e) :
    N.IsLineEulerClass m
      (TopCat.singularCohomologyMap (TopCat.ofHom (MilnorJoin.onOrbits l hl)) 2 e) := by
  have h := he.pullback_pow N l 1 (fun g x ↦ by rw [pow_one, hl]) (MilnorJoin.onOrbits l hl)
    fun _ ↦ rfl
  rwa [one_mul] at h

end Naturality

section Gysin

variable [ContinuousSMul Circle P]

/-- The projection `P/μ_m → P/S¹`. -/
def rootsProj (m : ℕ) :
    C(orbitRel.Quotient (circleRoots m) P, orbitRel.Quotient Circle P) where
  toFun := Quotient.lift proj fun _ _ ⟨g, hg⟩ ↦ Quotient.sound ⟨g.1, hg⟩
  continuous_toFun := continuous_quotient_mk'.quotient_lift _

/-- The unit sphere bundle of the line is homotopy equivalent to the nonzero vectors. -/
def sphereEquivPunctured (m : ℕ) : ContinuousMap.HomotopyEquiv
    (sphereBundle ℂ (N.powerLine m).Fiber) (zeroSectionCompl ℂ (N.powerLine m).Fiber) :=
  gaugeSphereBundleHomotopyEquiv (isFiberGauge_norm ContinuousFiberNorm.continuous_norm)

variable {N}
variable {e : (TopCat.of (orbitRel.Quotient Circle P)).singularCohomology
  (ModuleCat.of K K) K (ModuleCat.of K K) 2} (M : ModuleCat.{0} K)

/-- **The Gysin sequence of `P/μ_m → P/S¹`**, `m ≥ 1` (T. tom Dieck, *Transformation Groups*, III.2,
p. 185): multiplication by an Euler class `e` of the line `L_m`, pullback to `P/μ_m`, and a
connecting map `ψ` of degree `-1` form a long exact sequence, for all coefficients `M`. The pullback
is injective in degrees `0` and `1`. -/
theorem IsLineEulerClass.exists_gysin_roots (he : N.IsLineEulerClass m e) (hm : m ≠ 0) :
    (∃ ψ : ∀ n p, n + 1 = p + 2 →
      ((TopCat.of (orbitRel.Quotient (circleRoots m) P)).singularCohomology (ModuleCat.of K K) K M n
        →ₗ[K] (TopCat.of (orbitRel.Quotient Circle P)).singularCohomology (ModuleCat.of K K) K M p),
      (∀ p n (h : p + 2 = n), Function.Exact (cupRight M e p n h)
        (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
          (TopCat.ofHom (rootsProj (P := P) m)) n)) ∧
      (∀ n p (h : n + 1 = p + 2), Function.Exact
        (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
          (TopCat.ofHom (rootsProj (P := P) m)) n) (ψ n p h)) ∧
      ∀ n p (h : n + 1 = p + 2),
        Function.Exact (ψ n p h) (cupRight M e p (n + 1) h.symm)) ∧
    ∀ n < 2, Function.Injective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := M) (TopCat.ofHom (rootsProj (P := P) m)) n) := by
  obtain ⟨u, hu, rfl⟩ := he
  let a := (N.rootsQuotientHomeomorph m hm).toHomotopyEquiv.trans (N.sphereEquivPunctured m)
  have hq : TopCat.ofHom a.toFun ≫ puncturedProj ℂ (N.powerLine m).Fiber =
      TopCat.ofHom (rootsProj (P := P) m) := by
    refine TopCat.ext fun x ↦ Quotient.inductionOn x fun x ↦ ?_
    refine (thomPairProj_apply ℂ (N.powerLine m).Fiber _).trans ?_
    exact congrArg TotalSpace.proj (coe_gaugeSphereBundleHomotopyEquiv
      (isFiberGauge_norm ContinuousFiberNorm.continuous_norm) (N.toSphere m x))
  refine ⟨exists_gysin (fun p n h ↦ bijective_thomMap_of_generatesOnFibers M
    (N.isCountablyNumerable m) Complex.finrank_real_complex le_rfl hu h) a _ hq,
    fun n hn ↦ injective_of_isZero_thomPair ?_ a _ hq⟩
  exact isZero_singularCohomology_thomPair (F := ℂ) (E := (N.powerLine m).Fiber) (ModuleCat.of K K)
    M (by rwa [Complex.finrank_real_complex])

/-- **The Gysin sequence of a principal circle bundle `P → P/S¹`** (T. tom Dieck, *Transformation
Groups*, III.2, p. 184), for an Euler class `e` of the line bundle `P ×_{S¹} ℂ` and all
coefficients `M`. -/
theorem IsLineEulerClass.exists_gysin (he : N.IsLineEulerClass 1 e) :
    (∃ ψ : ∀ n p, n + 1 = p + 2 →
      ((TopCat.of P).singularCohomology (ModuleCat.of K K) K M n
        →ₗ[K] (TopCat.of (orbitRel.Quotient Circle P)).singularCohomology (ModuleCat.of K K) K M p),
      (∀ p n (h : p + 2 = n), Function.Exact (cupRight M e p n h)
        (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
          (TopCat.ofHom ⟨proj (P := P), continuous_quotient_mk'⟩) n)) ∧
      (∀ n p (h : n + 1 = p + 2), Function.Exact
        (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
          (TopCat.ofHom ⟨proj (P := P), continuous_quotient_mk'⟩) n) (ψ n p h)) ∧
      ∀ n p (h : n + 1 = p + 2),
        Function.Exact (ψ n p h) (cupRight M e p (n + 1) h.symm)) ∧
    ∀ n < 2, Function.Injective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := M) (TopCat.ofHom ⟨proj (P := P), continuous_quotient_mk'⟩) n) := by
  obtain ⟨u, hu, rfl⟩ := he
  let a := N.sphereHomeomorph.toHomotopyEquiv.trans (N.sphereEquivPunctured 1)
  have hq : TopCat.ofHom a.toFun ≫ puncturedProj ℂ (N.powerLine 1).Fiber =
      TopCat.ofHom ⟨proj (P := P), continuous_quotient_mk'⟩ := by
    refine TopCat.ext fun x ↦ ?_
    refine (thomPairProj_apply ℂ (N.powerLine 1).Fiber _).trans ?_
    exact congrArg TotalSpace.proj (coe_gaugeSphereBundleHomotopyEquiv
      (isFiberGauge_norm ContinuousFiberNorm.continuous_norm) (N.toSphere 1 x))
  refine ⟨TopComb.exists_gysin (fun p n h ↦ bijective_thomMap_of_generatesOnFibers M
    (N.isCountablyNumerable 1) Complex.finrank_real_complex le_rfl hu h) a _ hq,
    fun n hn ↦ injective_of_isZero_thomPair ?_ a _ hq⟩
  exact isZero_singularCohomology_thomPair (F := ℂ) (E := (N.powerLine 1).Fiber) (ModuleCat.of K K)
    M (by rwa [Complex.finrank_real_complex])

end Gysin

end CircleNumeration

end TopComb
