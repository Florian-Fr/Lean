module

public import TopComb.ClassifyingSpaces.CircleActions.NaturalGysin
public import TopComb.ClassifyingSpaces.Circle.CircleSpecialization

/-!
# Reduced Borel cohomology of circle actions

For a circle action on a space `X` we consider the reduced groups `H^i(X)/H^i(pt)` and
`H^i_G(X)/H^i(BG)`, `G = S¹`, with coefficients in a commutative ring, the multiplication by
`t ∈ H²(BG)`, the restriction to the fibre `X` of `X_G → BG`, and the natural connecting map of the
Gysin sequence of `EG × X → X_G`. Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987,
III.(4.24), where the reduced group in degree `n` appears as `H^{n+1}_G(CX, X)`.

* `TopComb.CircleEuler.basePull`, `TopComb.CircleEuler.chernCup`, `TopComb.CircleEuler.toFiber`,
  `TopComb.CircleEuler.gysinDelta`: the maps of the Gysin sequence of the Borel construction;
* `TopComb.CircleEuler.Reduced`, `TopComb.CircleEuler.ReducedBorel`: the reduced groups, with the
  maps `reducedFiber`, `reducedChernCup`, `reducedPull`, `reducedBorelPull` and their naturality.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti MulAction Topology

namespace TopComb.CircleEuler

open CircleBorel CircleNumeration

variable (K : Type) [CommRing K]

/-- The cohomology of the Borel construction. -/
abbrev BorelGroup (X : Type) [TopologicalSpace X] [MulAction Circle X] (n : ℕ) : Type :=
  CohomologyGroup K (TopCat.of (Base X)) n

/-- The cohomology of a space. -/
abbrev OrdinaryGroup (X : Type) [TopologicalSpace X] (n : ℕ) : Type :=
  CohomologyGroup K (TopCat.of X) n

/-- The cohomology of `BS¹`. -/
abbrev BaseGroup (n : ℕ) : Type := CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) n

/-- Multiplication by the generator `c ∈ H²(BS¹; K)`. -/
def baseChernCup (n : ℕ) : BaseGroup K n →ₗ[K] BaseGroup K (n + 2) :=
  cupRight (ModuleCat.of K K) (circleChern K) n (n + 2) rfl

/-- Multiplication by `c` is bijective on the cohomology of `BS¹`. -/
theorem bijective_baseChernCup (n : ℕ) : Function.Bijective (baseChernCup K n) :=
  bijective_cup_circleChern (ModuleCat.of K K) n

section Space

variable (X : Type) [TopologicalSpace X] [MulAction Circle X]

/-- The pullback `H^n(BG; K) → H^n_G(X; K)`. -/
def basePull (n : ℕ) : BaseGroup K n →ₗ[K] BorelGroup K X n :=
  cohomologyMap (TopCat.ofHom (baseProj X)) n

/-- Multiplication by `t` on `H^*_G(X; K)`. -/
def chernCup (n : ℕ) : BorelGroup K X n →ₗ[K] BorelGroup K X (n + 2) :=
  cupRight (ModuleCat.of K K) (baseChern K X) n (n + 2) rfl

variable {K X} in
/-- Multiplication by `t` in terms of the cohomology ring. -/
theorem cohomologyOf_chernCup {n : ℕ} (x : BorelGroup K X n) :
    cohomologyOf (n + 2) (chernCup K X n x) = baseClass K X * cohomologyOf n x := by
  rw [(commute_baseClass K _).eq, chernCup, cupRight_eq_cohomologyCup, baseClass,
    cohomologyOf_mul rfl]

variable {K X} in
/-- The pullback from `BG` is compatible with the multiplication by `t`. -/
theorem basePull_baseChernCup {n : ℕ} (w : BaseGroup K n) :
    basePull K X (n + 2) (baseChernCup K n w) = chernCup K X n (basePull K X n w) := by
  rw [baseChernCup, chernCup, cupRight_eq_cohomologyCup, cupRight_eq_cohomologyCup]
  exact cohomologyMap_cup _ rfl w (circleChern K)

variable {K X} in
/-- The pullback from `BG` of the unit is the unit. -/
theorem basePull_one : basePull K X 0 cohomologyOne = cohomologyOne := cohomologyMap_one _

omit [MulAction Circle X] in
/-- The projection `EG × X → X` is an isomorphism in cohomology. -/
theorem bijective_snd (n : ℕ) : Function.Bijective (cohomologyMap (K := K)
    (TopCat.ofHom (ContinuousMap.snd : C(MilnorJoin Circle × X, X))) n) := by
  have := Lashof.contractible Circle
  let a : ContinuousMap.HomotopyEquiv (MilnorJoin Circle × X) X :=
    (Homeomorph.prodComm (MilnorJoin Circle) X).toHomotopyEquiv.trans
      (ContinuousMap.HomotopyEquiv.prodContractible X (MilnorJoin Circle))
  have h : (ContinuousMap.snd : C(MilnorJoin Circle × X, X)) = a.toFun := by
    ext x
    exact (ContinuousMap.congr_fun (ContinuousMap.HomotopyEquiv.prodContractible_toFun
      (X := X) (Y := MilnorJoin Circle)) (x.2, x.1)).symm
  rw [h]
  exact (homotopyPullback a (ModuleCat.of K K) n).bijective

/-- The isomorphism `H^n(X; K) ≅ H^n(EG × X; K)`. -/
def sndEquiv (n : ℕ) : OrdinaryGroup K X n ≃ₗ[K]
    CohomologyGroup K (TopCat.of (MilnorJoin Circle × X)) n :=
  LinearEquiv.ofBijective _ (bijective_snd K X n)

/-- The pullback along the principal bundle `EG × X → X_G`. -/
def principalPull (n : ℕ) : BorelGroup K X n →ₗ[K]
    CohomologyGroup K (TopCat.of (MilnorJoin Circle × X)) n :=
  cohomologyMap (TopCat.ofHom ⟨proj (P := MilnorJoin Circle × X), continuous_quotient_mk'⟩) n

/-- **Restriction to the fibre** `H^n_G(X; K) → H^n(X; K)`, `G = S¹`. -/
def toFiber (n : ℕ) : BorelGroup K X n →ₗ[K] OrdinaryGroup K X n :=
  (sndEquiv K X n).symm.toLinearMap ∘ₗ principalPull K X n

variable {K X} in
/-- The restriction to the fibre in terms of the principal bundle. -/
theorem sndEquiv_toFiber {n : ℕ} (x : BorelGroup K X n) :
    sndEquiv K X n (toFiber K X n x) = principalPull K X n x :=
  (sndEquiv K X n).apply_symm_apply _

variable {K X} in
/-- The restriction to the fibre preserves the unit. -/
theorem toFiber_one : toFiber K X 0 cohomologyOne = cohomologyOne := by
  apply (sndEquiv K X 0).injective
  rw [sndEquiv_toFiber]
  exact (cohomologyMap_one _).trans (cohomologyMap_one _).symm

variable {K X} in
/-- In positive degrees classes of `BG` restrict to zero on the fibre. -/
theorem toFiber_basePull {n : ℕ} (hn : n ≠ 0) (w : BaseGroup K n) :
    toFiber K X n (basePull K X n w) = 0 := by
  have := Lashof.contractible Circle
  have hs : Subsingleton (CohomologyGroup K (TopCat.of (MilnorJoin Circle)) n) :=
    subsingleton_cohomologyGroup_of_contractible K (TopCat.of (MilnorJoin Circle)) hn
  let q : TopCat.of (MilnorJoin Circle) ⟶ TopCat.of (MilnorJoin.Base Circle) :=
    TopCat.ofHom ⟨proj (P := MilnorJoin Circle), continuous_quotient_mk'⟩
  have e : principalPull K X n (basePull K X n w) = cohomologyMap (TopCat.ofHom
      (ContinuousMap.fst : C(MilnorJoin Circle × X, _))) n (cohomologyMap q n w) :=
    (cohomologyMap_comp (TopCat.ofHom ⟨proj (P := MilnorJoin Circle × X),
      continuous_quotient_mk'⟩) (TopCat.ofHom (baseProj X)) n w).symm.trans
        (cohomologyMap_comp (TopCat.ofHom (ContinuousMap.fst : C(MilnorJoin Circle × X, _)))
          q n w)
  apply (sndEquiv K X n).injective
  rw [sndEquiv_toFiber, map_zero, e, Subsingleton.elim (cohomologyMap q n w) 0, map_zero]

variable [ContinuousSMul Circle X]

/-- **The connecting map of the Gysin sequence** `H^n(X; K) → H^p_G(X; K)`, `n + 1 = p + 2`. -/
def gysinDelta (n p : ℕ) (h : n + 1 = p + 2) : OrdinaryGroup K X n →ₗ[K] BorelGroup K X p :=
  circleGysin K (ofJoin X) ContinuousMap.fst (fun _ _ ↦ rfl) n p h ∘ₗ (sndEquiv K X n).toLinearMap

/-- Exactness at `H^{n+2}_G(X; K)` for the principal bundle `EG × X → X_G`. -/
theorem exact_chernCup_principalPull (n : ℕ) :
    Function.Exact (chernCup K X n) (principalPull K X (n + 2)) :=
  ((isLineEulerClass_baseChern K X).exists_gysin (ModuleCat.of K K)).1.choose_spec.1 n (n + 2) rfl

/-- Exactness at `H^{n+2}_G(X; K)`: the classes that vanish on the fibre are the multiples of
`t`. -/
theorem exact_chernCup_toFiber (n : ℕ) :
    Function.Exact (chernCup K X n) (toFiber K X (n + 2)) := fun y ↦
  ((sndEquiv K X (n + 2)).symm.map_eq_zero_iff (x := principalPull K X (n + 2) y)).trans
    (exact_chernCup_principalPull K X n y)

/-- Exactness at `H^n(X; K)`. -/
theorem exact_toFiber_gysinDelta (n p : ℕ) (h : n + 1 = p + 2) :
    Function.Exact (toFiber K X n) (gysinDelta K X n p h) := by
  intro y
  refine (exact_proj_circleGysin K (ofJoin X) ContinuousMap.fst (fun _ _ ↦ rfl) n p h
    (sndEquiv K X n y)).trans (exists_congr fun x ↦ ?_)
  exact (LinearEquiv.symm_apply_eq _).symm

/-- Exactness at `H^p_G(X; K)`: the classes annihilated by `t`. -/
theorem exact_gysinDelta_chernCup (p : ℕ) :
    Function.Exact (gysinDelta K X (p + 1) p rfl) (chernCup K X p) := by
  intro y
  refine (exact_circleGysin_cup K (ofJoin X) ContinuousMap.fst (fun _ _ ↦ rfl) (p + 1) p rfl
    y).trans ⟨fun ⟨x, hx⟩ ↦ ⟨(sndEquiv K X (p + 1)).symm x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨_, hx⟩⟩
  exact (congrArg (circleGysin K (ofJoin X) ContinuousMap.fst (fun _ _ ↦ rfl) (p + 1) p rfl)
    ((sndEquiv K X (p + 1)).apply_symm_apply x)).trans hx

/-- In degrees zero and one the restriction to the fibre is injective. -/
theorem injective_toFiber {n : ℕ} (hn : n < 2) : Function.Injective (toFiber K X n) :=
  (sndEquiv K X n).symm.injective.comp
    (((isLineEulerClass_baseChern K X).exists_gysin (ModuleCat.of K K)).2 n hn)

/-- In degree zero the restriction to the fibre is surjective. -/
theorem surjective_toFiber_zero : Function.Surjective (toFiber K X 0) :=
  (sndEquiv K X 0).symm.surjective.comp (surjective_cohomologyMap_proj_zero K (ofJoin X))

end Space

/-! ### Naturality -/

section Natural

variable {K} {X Y Z : Type} [TopologicalSpace X] [MulAction Circle X] [TopologicalSpace Y]
  [MulAction Circle Y] [TopologicalSpace Z] [MulAction Circle Z]

/-- The pullback `H^n_G(Y; K) → H^n_G(X; K)` of an equivariant map. -/
abbrev borelPull (f : EquivariantMap Circle X Y) (n : ℕ) :
    BorelGroup K Y n →ₗ[K] BorelGroup K X n :=
  cohomologyMap (TopCat.ofHom (borelInduced f)) n

/-- The pullback `H^n(Y; K) → H^n(X; K)` of an equivariant map. -/
abbrev ordinaryPull (f : EquivariantMap Circle X Y) (n : ℕ) :
    OrdinaryGroup K Y n →ₗ[K] OrdinaryGroup K X n :=
  cohomologyMap (TopCat.ofHom f.toContinuousMap) n

variable (f : EquivariantMap Circle X Y)

/-- The pullbacks from `BG` are natural. -/
theorem borelPull_basePull {n : ℕ} (w : BaseGroup K n) :
    borelPull f n (basePull K Y n w) = basePull K X n w := by
  refine (cohomologyMap_comp (TopCat.ofHom (borelInduced f)) (TopCat.ofHom (baseProj Y))
    n w).symm.trans ?_
  exact congrArg (fun φ ↦ cohomologyMap φ n w)
    (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

/-- Multiplication by `t` is natural. -/
theorem borelPull_chernCup {n : ℕ} (y : BorelGroup K Y n) :
    borelPull f (n + 2) (chernCup K Y n y) = chernCup K X n (borelPull f n y) := by
  have h : borelPull f 2 (baseChern K Y) = baseChern K X := borelPull_basePull f (circleChern K)
  rw [chernCup, chernCup, cupRight_eq_cohomologyCup, cupRight_eq_cohomologyCup, ← h]
  exact cohomologyMap_cup _ rfl y (baseChern K Y)

/-- The isomorphism `H^n(X) ≅ H^n(EG × X)` is natural. -/
theorem sndEquiv_natural {n : ℕ} (y : OrdinaryGroup K Y n) :
    sndEquiv K X n (ordinaryPull f n y) = cohomologyMap (TopCat.ofHom
      ((ContinuousMap.id (MilnorJoin Circle)).prodMap f.toContinuousMap)) n
        (sndEquiv K Y n y) :=
  (cohomologyMap_comp (TopCat.ofHom ContinuousMap.snd) (TopCat.ofHom f.toContinuousMap)
    n y).symm.trans (cohomologyMap_comp (TopCat.ofHom
      ((ContinuousMap.id (MilnorJoin Circle)).prodMap f.toContinuousMap))
        (TopCat.ofHom ContinuousMap.snd) n y)

/-- The restriction to the fibre is natural. -/
theorem toFiber_natural {n : ℕ} (y : BorelGroup K Y n) :
    toFiber K X n (borelPull f n y) = ordinaryPull f n (toFiber K Y n y) := by
  apply (sndEquiv K X n).injective
  rw [sndEquiv_natural, sndEquiv_toFiber, sndEquiv_toFiber]
  exact (cohomologyMap_comp (TopCat.ofHom ⟨proj (P := MilnorJoin Circle × X),
    continuous_quotient_mk'⟩) (TopCat.ofHom (borelInduced f)) n y).symm.trans
      (cohomologyMap_comp (TopCat.ofHom
        ((ContinuousMap.id (MilnorJoin Circle)).prodMap f.toContinuousMap))
          (TopCat.ofHom ⟨proj (P := MilnorJoin Circle × Y), continuous_quotient_mk'⟩) n y)

/-- **The connecting map of the Gysin sequence is natural.** -/
theorem gysinDelta_natural [ContinuousSMul Circle X] [ContinuousSMul Circle Y] {n p : ℕ}
    (h : n + 1 = p + 2) (y : OrdinaryGroup K Y n) :
    gysinDelta K X n p h (ordinaryPull f n y) = borelPull f p (gysinDelta K Y n p h y) := by
  refine (congrArg (circleGysin K (ofJoin X) ContinuousMap.fst (fun _ _ ↦ rfl) n p h)
    (sndEquiv_natural f y)).trans ?_
  exact circleGysin_natural K (ofJoin X) ContinuousMap.fst (fun _ _ ↦ rfl) (ofJoin Y)
    ContinuousMap.fst (fun _ _ ↦ rfl)
    ((ContinuousMap.id (MilnorJoin Circle)).prodMap f.toContinuousMap)
    (fun g z ↦ Prod.ext rfl (f.map_smul' g z.2)) (fun _ ↦ rfl) n p h _

end Natural

/-! ### Reduced groups -/

section Reduced

variable (X : Type) [TopologicalSpace X]

/-- The classes that come from a point: the multiples of the unit in degree zero, and zero in
positive degrees. -/
def constants : ∀ n : ℕ, Submodule K (OrdinaryGroup K X n)
  | 0 => Submodule.span K {cohomologyOne}
  | _ + 1 => ⊥

/-- **Reduced cohomology** `H^n(X; K)/H^n(pt; K)`. -/
abbrev Reduced (n : ℕ) : Type := OrdinaryGroup K X n ⧸ constants K X n

variable {K X} in
/-- In positive degrees no nonzero class comes from a point. -/
theorem mem_constants_iff {n : ℕ} (hn : n ≠ 0) {x : OrdinaryGroup K X n} :
    x ∈ constants K X n ↔ x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact Iff.rfl

variable [MulAction Circle X]

/-- **Reduced Borel cohomology** `H^n_G(X; K)/H^n(BG; K)`, `G = S¹`. -/
abbrev ReducedBorel (n : ℕ) : Type := BorelGroup K X n ⧸ LinearMap.range (basePull K X n)

variable {K X} in
/-- Classes of `BG` restrict to constant classes on the fibre. -/
theorem toFiber_basePull_mem (n : ℕ) (w : BaseGroup K n) :
    toFiber K X n (basePull K X n w) ∈ constants K X n := by
  by_cases hn : n = 0
  · subst hn
    obtain ⟨a, rfl⟩ := (bijective_smul_circleChernPow K 0).2 w
    change toFiber K X 0 (basePull K X 0 (a • cohomologyOne)) ∈ _
    rw [map_smul, map_smul, basePull_one, toFiber_one]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [toFiber_basePull hn]
    exact zero_mem _

/-- The restriction to the fibre on reduced groups. -/
def reducedFiber (n : ℕ) : ReducedBorel K X n →ₗ[K] Reduced K X n :=
  Submodule.mapQ _ _ (toFiber K X n) (by
    rintro _ ⟨w, rfl⟩
    exact toFiber_basePull_mem n w)

/-- Multiplication by `t` on reduced Borel cohomology. -/
def reducedChernCup (n : ℕ) : ReducedBorel K X n →ₗ[K] ReducedBorel K X (n + 2) :=
  Submodule.mapQ _ _ (chernCup K X n) (by
    rintro _ ⟨w, rfl⟩
    exact ⟨baseChernCup K n w, basePull_baseChernCup w⟩)

end Reduced

section ReducedMaps

variable {K} {X Y Z : Type} [TopologicalSpace X] [MulAction Circle X] [TopologicalSpace Y]
  [MulAction Circle Y] [TopologicalSpace Z] [MulAction Circle Z]

omit [MulAction Circle X] [MulAction Circle Y] in
/-- Pullbacks preserve constant classes. -/
theorem constants_le_comap (f : C(X, Y)) (n : ℕ) : constants K Y n ≤
    (constants K X n).comap (cohomologyMap (TopCat.ofHom f) n) := by
  cases n with
  | zero =>
    refine Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_)
    change cohomologyMap (TopCat.ofHom f) 0 cohomologyOne ∈ constants K X 0
    rw [cohomologyMap_one]
    exact Submodule.mem_span_singleton_self _
  | succ n => exact bot_le

/-- The pullback on reduced cohomology. -/
def reducedPull (f : EquivariantMap Circle X Y) (n : ℕ) : Reduced K Y n →ₗ[K] Reduced K X n :=
  Submodule.mapQ _ _ (ordinaryPull f n) (constants_le_comap f.toContinuousMap n)

/-- The pullback on reduced Borel cohomology. -/
def reducedBorelPull (f : EquivariantMap Circle X Y) (n : ℕ) :
    ReducedBorel K Y n →ₗ[K] ReducedBorel K X n :=
  Submodule.mapQ _ _ (borelPull f n) (by
    rintro _ ⟨w, rfl⟩
    exact ⟨w, (borelPull_basePull f w).symm⟩)

variable (f : EquivariantMap Circle X Y)

/-- The restriction to the fibre is natural on reduced groups. -/
theorem reducedFiber_natural {n : ℕ} (y : ReducedBorel K Y n) :
    reducedFiber K X n (reducedBorelPull f n y) = reducedPull f n (reducedFiber K Y n y) := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  exact congrArg (Submodule.mkQ (constants K X n)) (toFiber_natural f y)

/-- Multiplication by `t` is natural on reduced groups. -/
theorem reducedChernCup_natural {n : ℕ} (y : ReducedBorel K Y n) :
    reducedBorelPull f (n + 2) (reducedChernCup K Y n y) =
      reducedChernCup K X n (reducedBorelPull f n y) := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  exact congrArg (Submodule.mkQ (LinearMap.range (basePull K X (n + 2)))) (borelPull_chernCup f y)

/-- The pullbacks on reduced Borel cohomology are functorial. -/
theorem reducedBorelPull_comp (g : EquivariantMap Circle Y Z) {n : ℕ} (z : ReducedBorel K Z n) :
    reducedBorelPull (g.comp f) n z = reducedBorelPull f n (reducedBorelPull g n z) := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
  refine congrArg (Submodule.mkQ (LinearMap.range (basePull K X n))) ?_
  refine Eq.trans ?_ (cohomologyMap_comp (TopCat.ofHom (borelInduced f))
    (TopCat.ofHom (borelInduced g)) n z)
  exact congrArg (fun φ ↦ cohomologyMap φ n z)
    (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

end ReducedMaps

end TopComb.CircleEuler
