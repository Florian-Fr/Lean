module

public import TopComb.ClassifyingSpaces.Circle.RootsCohomology
public import TopComb.ClassifyingSpaces.FiniteSkeleta.CoefficientGysin

/-!
# Multiplication by the class of degree two in the cohomology of `Bℤ/m`

Let `μ_m ⊂ S¹` be the group of the `m`-th roots of unity, `m ≥ 1`, and let `t ∈ H²(Bμ_m; K)` be the
pullback of the generator `c ∈ H²(BS¹; K)`. For every `K`-module `M` the product with `t` is an
isomorphism `Hᵏ(Bμ_m; M) → Hᵏ⁺²(Bμ_m; M)` in degrees `k > 0`.

The orbit space `ES¹/μ_m` is the orbit space of the free circle space `ES¹ × T_m`, where `T_m` is
the circle on which `λ` acts as multiplication by `λᵐ`. Its total space is homotopy equivalent to a
circle, so the outer terms of the Gysin sequence vanish in the relevant degrees. See T. tom Dieck,
*Transformation Groups*, de Gruyter 1987, III.(2.7), Exercise 1.

* `TopComb.PowerCircle`: the circle with the `m`-th power action;
* `TopComb.rootsPowerHomeomorph`: `P/μ_m ≃ₜ (P × T_m)/S¹`;
* `TopComb.bijective_cup_rootsOrbit`: the periodicity for `ES¹/μ_m`;
* `TopComb.bijective_cup_rootsClass`: the periodicity for `Bμ_m`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti Module
open TopComb.PairLocalization (H pull)

namespace TopComb

/-! ### The circle with a power action -/

/-- The circle on which `λ ∈ S¹` acts as multiplication by `λᵐ`. -/
def PowerCircle (_m : ℕ) : Type := Circle

namespace PowerCircle

variable (m : ℕ)

/-- The topology of the circle. -/
instance : TopologicalSpace (PowerCircle m) := inferInstanceAs (TopologicalSpace Circle)

/-- The circle acts through the `m`-th power. -/
instance : MulAction Circle (PowerCircle m) where
  smul g z := (g ^ m * (show Circle from z) : Circle)
  one_smul z := by change (1 ^ m * (show Circle from z) : Circle) = z; rw [one_pow, one_mul]
  mul_smul g h z := by
    change ((g * h) ^ m * (show Circle from z) : Circle) = g ^ m * (h ^ m * (show Circle from z))
    rw [mul_pow, mul_assoc]

/-- The action is multiplication by the `m`-th power. -/
theorem smul_def (g : Circle) (z : PowerCircle m) :
    g • z = (g ^ m * (show Circle from z) : Circle) := rfl

/-- The action through the `m`-th power is continuous. -/
instance : ContinuousSMul Circle (PowerCircle m) where
  continuous_smul := by
    have h : Continuous fun z : Circle × Circle ↦ z.1 ^ m * z.2 := by fun_prop
    exact h

/-- The unit element as a point of the circle with the power action. -/
def one : PowerCircle m := (1 : Circle)

/-- The circle with the power action is the circle as a space. -/
def toCircle : PowerCircle m ≃ₜ Circle := Homeomorph.refl Circle

/-- The cohomology of the circle vanishes above degree one, for all coefficients. -/
theorem subsingleton_cohomology {K : Type} [CommRing K] (M : ModuleCat.{0} K) {n : ℕ}
    (hn : 2 ≤ n) : Subsingleton (H M (TopCat.of (PowerCircle m)) n) := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
  let e : PowerCircle m ≃ₜ TopCat.sphere.{0} 1 :=
    (toCircle m).trans (EuclideanSpace.sphereHomeomorphCircle.symm.trans Homeomorph.ulift.symm)
  have := ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_topCatSphere_of_ne K M 1 q
    (by omega))
  exact (homotopyPullback e.toHomotopyEquiv M (q + 1)).symm.injective.subsingleton

end PowerCircle

/-! ### The orbit spaces -/

section Orbit

variable (m : ℕ) (P : Type*) [TopologicalSpace P] [MulAction Circle P]

/-- The map `P/μ_m → (P × T_m)/S¹`, `[x] ↦ [x, 1]`. -/
def rootsPowerMap : C(orbitRel.Quotient (circleRoots m) P,
    orbitRel.Quotient Circle (P × PowerCircle m)) where
  toFun := Quotient.lift (fun x ↦ Quotient.mk _ (x, PowerCircle.one m)) fun _ y ⟨g, hg⟩ ↦
    Quotient.sound ⟨g.1, Prod.ext hg (show (g.1 ^ m * 1 : Circle) = 1 by
      rw [mem_circleRoots.1 g.2, mul_one])⟩
  continuous_toFun := Continuous.quotient_lift
    (continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)) _

variable {m P}

/-- The map `P/μ_m → (P × T_m)/S¹` is bijective for `m ≥ 1`. -/
theorem bijective_rootsPowerMap (hm : m ≠ 0) : Function.Bijective (rootsPowerMap m P) := by
  constructor
  · rintro ⟨x⟩ ⟨y⟩ h
    obtain ⟨g, hg⟩ := Quotient.exact h
    have h₂ : (g ^ m * 1 : Circle) = 1 := congrArg Prod.snd hg
    exact Quotient.sound ⟨⟨g, mem_circleRoots.2 (by rwa [mul_one] at h₂)⟩, congrArg Prod.fst hg⟩
  · rintro ⟨x, z⟩
    obtain ⟨g, hg⟩ := exists_circle_pow_eq hm (show Circle from z)
    refine ⟨Quotient.mk _ (g⁻¹ • x), Quotient.sound ⟨g⁻¹, Prod.ext rfl ?_⟩⟩
    change (g⁻¹ ^ m * (show Circle from z) : Circle) = 1
    rw [← hg, inv_pow, inv_mul_cancel]

/-- The map `P/μ_m → (P × T_m)/S¹` is open for `m ≥ 1`. -/
theorem isOpenMap_rootsPowerMap [ContinuousSMul Circle P] (hm : m ≠ 0) :
    IsOpenMap (rootsPowerMap m P) := by
  intro U hU
  let q : P → orbitRel.Quotient (circleRoots m) P := Quotient.mk _
  let f : Circle × P → P × PowerCircle m := fun z ↦ (z.1 • z.2, z.1 • PowerCircle.one m)
  have hf : IsOpenMap f := by
    let e : Circle × P ≃ₜ P × Circle :=
      { toFun z := (z.1 • z.2, z.1)
        invFun z := (z.2, z.2⁻¹ • z.1)
        left_inv z := Prod.ext rfl (inv_smul_smul _ _)
        right_inv z := Prod.ext (smul_inv_smul _ _) rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have h : f = (Prod.map id fun z : Circle ↦ (z ^ m : Circle)) ∘ e :=
      funext fun z ↦ Prod.ext rfl (mul_one (z.1 ^ m : Circle))
    rw [h]
    exact (IsOpenMap.id.prodMap (isOpenMap_circle_pow hm)).comp e.isOpenMap
  have hq : Continuous q := continuous_quotient_mk'
  refine isOpen_coinduced.2 ?_
  convert hf (univ ×ˢ (q ⁻¹' U)) (isOpen_univ.prod (hU.preimage hq)) using 1
  ext z
  constructor
  · rintro ⟨⟨x⟩, hx, h⟩
    obtain ⟨g, hg⟩ := Quotient.exact h.symm
    exact ⟨(g, x), ⟨mem_univ _, hx⟩, hg⟩
  · rintro ⟨⟨g, x⟩, ⟨-, hx⟩, rfl⟩
    exact ⟨q x, hx, Quotient.sound ⟨g⁻¹, inv_smul_smul g (x, PowerCircle.one m)⟩⟩

variable (P) in
/-- **The orbit space `P/μ_m` as the orbit space of the circle space `P × T_m`**, `m ≥ 1`. -/
def rootsPowerHomeomorph [ContinuousSMul Circle P] (hm : m ≠ 0) :
    orbitRel.Quotient (circleRoots m) P ≃ₜ orbitRel.Quotient Circle (P × PowerCircle m) :=
  (Equiv.ofBijective _ (bijective_rootsPowerMap hm)).toHomeomorphOfContinuousOpen
    (rootsPowerMap m P).continuous (isOpenMap_rootsPowerMap hm)

end Orbit

/-! ### Periodicity -/

section Periodicity

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K)

/-- Pullbacks are compatible with the multiplication by a class from the right. -/
theorem pull_cupRight {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {r : ℕ}
    (e : H (ModuleCat.of K K) (TopCat.of Y) r) (p n : ℕ) (h : p + r = n)
    (a : H M (TopCat.of Y) p) :
    pull M (TopCat.ofHom f) n (cupRight M e p n h a) =
      cupRight M (pull (ModuleCat.of K K) (TopCat.ofHom f) r e) p n h
        (pull M (TopCat.ofHom f) p a) :=
  (TopCat.singularCup_naturality (TopCat.ofHom f) K _ _ p r n h a e).symm

/-- A map that is an isomorphism in cohomology transports bijectivity of a multiplication. -/
theorem bijective_cupRight_pull {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (hf : ∀ n, Function.Bijective (pull M (TopCat.ofHom f) n)) {r : ℕ}
    (e : H (ModuleCat.of K K) (TopCat.of Y) r) {p n : ℕ} (h : p + r = n)
    (he : Function.Bijective (cupRight M e p n h)) :
    Function.Bijective
      (cupRight M (pull (ModuleCat.of K K) (TopCat.ofHom f) r e) p n h) := by
  have hc : (cupRight M (pull (ModuleCat.of K K) (TopCat.ofHom f) r e) p n h) ∘
      pull M (TopCat.ofHom f) p = pull M (TopCat.ofHom f) n ∘ cupRight M e p n h :=
    funext fun a ↦ (pull_cupRight M f e p n h a).symm
  refine (Function.Bijective.of_comp_iff _ (hf p)).1 ?_
  rw [hc]
  exact (hf n).comp he

/-- **Periodicity of a circle space with cohomology in low degrees.** If `Hⁱ(P; M) = 0` for `i > n`,
then the product with the class `c` is bijective on `Hᵏ(P/S¹; M)` for `k ≥ n`. -/
theorem bijective_cup_chern_of_vanishing {P : Type} [TopologicalSpace P] [MulAction Circle P]
    [ContinuousSMul Circle P] (l : C(P, MilnorJoin Circle))
    (hl : ∀ (g : Circle) x, l (g • x) = g • l x) {n : ℕ}
    (hP : ∀ i, n < i → Subsingleton (H M (TopCat.of P) i)) {k : ℕ} (hk : n ≤ k) :
    Function.Bijective (cupRight M (CircleNumeration.chern K l hl) k (k + 2) rfl) := by
  let N : CircleNumeration P := (CircleNumeration.nonempty ⟨l, hl⟩).some
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨y, rfl⟩ := (CircleNumeration.exact_moduleGysin_cup M N l hl (k + 1) k rfl x).1 hx
    have := hP (k + 1) (by omega)
    rw [Subsingleton.elim y 0, map_zero]
  · intro y
    have := hP (k + 2) (by omega)
    exact (CircleNumeration.exact_cup_moduleProj M N l hl k (k + 2) rfl y).1 (Subsingleton.elim _ _)

/-- The free circle space `ES¹ × T_m`. -/
abbrev JoinPower (m : ℕ) : Type := MilnorJoin Circle × PowerCircle m

/-- The cohomology of `ES¹ × T_m` vanishes above degree one. -/
theorem subsingleton_cohomology_joinPower (m : ℕ) {i : ℕ} (hi : 1 < i) :
    Subsingleton (H M (TopCat.of (JoinPower m)) i) := by
  have := Lashof.contractible Circle
  have h₀ := PowerCircle.subsingleton_cohomology m M hi
  obtain ⟨a⟩ := ContractibleSpace.hequiv (MilnorJoin Circle) PUnit.{1}
  let b : ContinuousMap.HomotopyEquiv (JoinPower m) (PowerCircle m) :=
    (a.prodCongr (ContinuousMap.HomotopyEquiv.refl _)).trans
      (Homeomorph.punitProd _).toHomotopyEquiv
  exact (homotopyPullback b M i).symm.injective.subsingleton

/-- The projection `ES¹ × T_m → ES¹`. -/
def joinPowerFst (m : ℕ) : C(JoinPower m, MilnorJoin Circle) := ContinuousMap.fst

/-- The projection `ES¹ × T_m → ES¹` is equivariant. -/
theorem joinPowerFst_smul (m : ℕ) (g : Circle) (x : JoinPower m) :
    joinPowerFst m (g • x) = g • joinPowerFst m x := rfl

variable {m : ℕ} (hm : m ≠ 0)

/-- The map `ES¹/μ_m → (ES¹ × T_m)/S¹ → BS¹` is the projection `q`. -/
theorem onOrbits_joinPowerFst_comp (m : ℕ) :
    (MilnorJoin.onOrbits (joinPowerFst m) (joinPowerFst_smul m)).comp
      (rootsPowerMap m (MilnorJoin Circle)) = rootsOrbitProj m :=
  ContinuousMap.ext fun x ↦ Quotient.inductionOn x fun _ ↦ rfl

/-- The class `c` of the circle space `ES¹ × T_m` corresponds to the class `t = q^* c` of
`ES¹/μ_m`. -/
theorem pull_rootsPowerMap_chern (m : ℕ) : pull (ModuleCat.of K K)
    (TopCat.ofHom (rootsPowerMap m (MilnorJoin Circle))) 2
      (CircleNumeration.chern K (joinPowerFst m) (joinPowerFst_smul m)) =
        cohomologyMap (TopCat.ofHom (rootsOrbitProj m)) 2 (circleChern K) := by
  rw [← onOrbits_joinPowerFst_comp m, TopCat.ofHom_comp]
  exact (cohomologyMap_comp (TopCat.ofHom (rootsPowerMap m (MilnorJoin Circle)))
    (TopCat.ofHom (MilnorJoin.onOrbits (joinPowerFst m) (joinPowerFst_smul m))) 2
      (circleChern K)).symm

include hm

/-- The map `ES¹/μ_m → (ES¹ × T_m)/S¹` is an isomorphism in cohomology. -/
theorem bijective_pull_rootsPowerMap (n : ℕ) :
    Function.Bijective (pull M (TopCat.ofHom (rootsPowerMap m (MilnorJoin Circle))) n) :=
  (homotopyPullback (rootsPowerHomeomorph (MilnorJoin Circle) hm).toHomotopyEquiv M n).bijective

/-- **Periodicity of `H*(ES¹/μ_m; M)`** (T. tom Dieck, *Transformation Groups*, III.(2.7),
Exercise 1): for `m ≥ 1`, `k > 0` and every `K`-module `M` the product with `t = q^* c`,
`q : ES¹/μ_m → BS¹`, is an isomorphism `Hᵏ(ES¹/μ_m; M) → Hᵏ⁺²(ES¹/μ_m; M)`. -/
theorem bijective_cup_rootsOrbit {k : ℕ} (hk : 0 < k) :
    Function.Bijective (cupRight M (cohomologyMap (TopCat.ofHom (rootsOrbitProj m)) 2
      (circleChern K)) k (k + 2) rfl) := by
  have h := bijective_cup_chern_of_vanishing M (joinPowerFst m) (joinPowerFst_smul m)
    (fun i hi ↦ subsingleton_cohomology_joinPower M m hi) hk
  have h' := bijective_cupRight_pull M (rootsPowerMap m (MilnorJoin Circle))
    (bijective_pull_rootsPowerMap M hm) _ rfl h
  exact (pull_rootsPowerMap_chern (K := K) m) ▸ h'

/-- **Periodicity of `H*(Bμ_m; M)`** (T. tom Dieck, *Transformation Groups*, III.(2.7),
Exercise 1): for `m ≥ 1`, `k > 0` and every `K`-module `M` the product with the class
`t ∈ H²(Bμ_m; K)`, the image of `c ∈ H²(BS¹; K)` under the inclusion `μ_m ⊂ S¹`, is an isomorphism
`Hᵏ(Bμ_m; M) → Hᵏ⁺²(Bμ_m; M)`. -/
theorem bijective_cup_rootsClass {k : ℕ} (hk : 0 < k) :
    Function.Bijective (cupRight M (characterChern K (rootsIncl m)) k (k + 2) rfl) := by
  have h := bijective_cupRight_pull M (rootsClassifyingEquiv hm).toFun
    (fun n ↦ (homotopyPullback (rootsClassifyingEquiv hm) M n).bijective)
    (cohomologyMap (TopCat.ofHom (rootsOrbitProj m)) 2 (circleChern K)) rfl
    (bijective_cup_rootsOrbit M hm hk)
  have ht : pull (ModuleCat.of K K) (TopCat.ofHom (rootsClassifyingEquiv hm).toFun) 2
      (cohomologyMap (TopCat.ofHom (rootsOrbitProj m)) 2 (circleChern K)) =
        characterChern K (rootsIncl m) := by
    refine (cohomologyMap_comp _ _ 2 (circleChern K)).symm.trans ?_
    refine congrArg (fun f ↦ cohomologyMap f 2 (circleChern K)) (TopCat.ext fun x ↦ ?_)
    exact rootsProj_rootsClassifyingEquiv hm x
  rwa [ht] at h

end Periodicity

end TopComb
