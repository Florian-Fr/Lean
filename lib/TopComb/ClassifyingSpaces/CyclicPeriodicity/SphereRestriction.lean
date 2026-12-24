module

public import TopComb.ClassifyingSpaces.CyclicPeriodicity.SphereQuotients
public import TopComb.ClassifyingSpaces.CyclicPeriodicity.UniversalModels
public import TopComb.ClassifyingSpaces.Circle.ProductCircle

/-!
# The restriction `H*(Bμ_m; K) → H*(S(ℂⁿ⁺¹)/μ_m; K)`

Let `K` be a field in which `m = 0`. The restriction from the classifying space of the group `μ_m`
of roots of unity to the orbit space of the sphere `S(ℂⁿ⁺¹)` is surjective in every degree. In even
degrees the classes are powers of the class `c` of `ℂPⁿ`, which comes from `BS¹`. In the odd degrees
up to `2n + 1` both groups have dimension one, and the restriction is injective: this holds in
degree one, and the multiplication by `t` carries it to the higher degrees.

## References

* T. tom Dieck, *Transformation Groups*, III.(2.7), Exercise 2.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti Module
open TopComb.PairLocalization (H pull)

namespace TopComb

section General

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K)

/-- The pullback along a composite. -/
theorem pull_ofHom_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) (a : H M (TopCat.of Z) n) :
    pull M (TopCat.ofHom f) n (pull M (TopCat.ofHom g) n a) =
      pull M (TopCat.ofHom (g.comp f)) n a :=
  (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp (TopCat.ofHom f)
    (TopCat.ofHom g) n) a).symm

/-- The pullback along the identity. -/
theorem pull_ofHom_id {X : Type} [TopologicalSpace X] (n : ℕ) (a : H M (TopCat.of X) n) :
    pull M (TopCat.ofHom (ContinuousMap.id X)) n a = a :=
  ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id (TopCat.of X) n) a

/-- The pullback along a map with a right inverse is injective. -/
theorem injective_pull_of_section {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (s : C(Y, X)) (h : f.comp s = ContinuousMap.id Y) (n : ℕ) :
    Function.Injective (pull M (TopCat.ofHom f) n) := by
  refine Function.LeftInverse.injective (g := pull M (TopCat.ofHom s) n) fun a ↦ ?_
  rw [pull_ofHom_comp, h, pull_ofHom_id]

/-- A map to a path connected space from a path connected space is surjective in degree zero. -/
theorem surjective_pull_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] (f : C(X, Y)) :
    Function.Surjective (pull (ModuleCat.of K K) (TopCat.ofHom f) 0) := by
  intro x
  obtain ⟨a, rfl⟩ := (bijective_cohomologyUnit K (TopCat.of X)).2 x
  refine ⟨cohomologyUnit a, ?_⟩
  change cohomologyMap (K := K) (TopCat.ofHom f) 0 (cohomologyUnit a) = cohomologyUnit a
  have h : cohomologyRingMap (TopCat.ofHom f) (algebraMap K (CohomologyRing K (TopCat.of Y)) a) =
      algebraMap K _ a := AlgHom.commutes _ a
  exact DirectSum.of_injective _ ((cohomologyRingMap_of _ _ _).symm.trans h)

/-- The free circle space `X × S¹` with orbit space `X`. -/
abbrev FreeCircleProduct (X : Type) : Type := TrivialCircleSpace X × Circle

/-- The equivariant map `X × S¹ → ES¹` that is an orbit map on the second factor. -/
def freeCircleProductJoin (X : Type) [TopologicalSpace X] (e : MilnorJoin Circle) :
    C(FreeCircleProduct X, MilnorJoin Circle) :=
  ⟨fun x ↦ x.2 • e, continuous_snd.smul continuous_const⟩

/-- The orbit space of `X × S¹` is `X`. -/
def freeCircleProductOrbit (X : Type) [TopologicalSpace X] :
    orbitRel.Quotient Circle (FreeCircleProduct X) ≃ₜ X where
  toFun := Quotient.lift (fun x ↦ TrivialCircleSpace.toSpace X x.1) fun x y ⟨g, hg⟩ ↦
    (congrArg (fun z : FreeCircleProduct X ↦ TrivialCircleSpace.toSpace X z.1) hg).symm
  invFun x := Quotient.mk (orbitRel Circle (FreeCircleProduct X))
    ((x : TrivialCircleSpace X), (1 : Circle))
  left_inv x := Quotient.inductionOn x fun ⟨x, g⟩ ↦ Quotient.sound ⟨g⁻¹, Prod.ext rfl
    (inv_mul_cancel g)⟩
  right_inv _ := rfl
  continuous_toFun :=
    ((TrivialCircleSpace.toSpace X).continuous.comp continuous_fst).quotient_lift _
  continuous_invFun := by
    have h : Continuous fun x : X ↦ (((x : TrivialCircleSpace X), (1 : Circle)) :
      FreeCircleProduct X) := (continuous_id (X := X)).prodMk continuous_const
    exact continuous_quotient_mk'.comp h

/-- If the cohomology of `X` vanishes in the degrees `j` and `j + 1`, then the cohomology of
`X × S¹` vanishes in degree `j + 1`. -/
theorem subsingleton_cohomology_prod_circle (X : Type) [TopologicalSpace X] {j : ℕ}
    (h : Subsingleton (H M (TopCat.of X) j)) (h' : Subsingleton (H M (TopCat.of X) (j + 1))) :
    Subsingleton (H M (TopCat.of (X × Circle)) (j + 1)) := by
  have := Lashof.contractible Circle
  obtain ⟨e⟩ : Nonempty (MilnorJoin Circle) := inferInstance
  let l := freeCircleProductJoin X e
  have hl (g : Circle) (x) : l (g • x) = g • l x := mul_smul g x.2 e
  let N : CircleNumeration (FreeCircleProduct X) := (CircleNumeration.nonempty ⟨l, hl⟩).some
  have h₁ (i : ℕ) (hi : Subsingleton (H M (TopCat.of X) i)) :
      Subsingleton (H M (TopCat.of (orbitRel.Quotient Circle (FreeCircleProduct X))) i) :=
    (homotopyPullback (freeCircleProductOrbit X).toHomotopyEquiv M i).symm.injective.subsingleton
  have := h₁ j h
  have := h₁ (j + 1) h'
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨y, hy⟩ := (CircleNumeration.exact_moduleProj_moduleGysin M N l hl (j + 1) j rfl x).1
    (Subsingleton.elim _ _)
  exact hy.symm.trans ((congrArg _ (Subsingleton.elim y 0)).trans (map_zero _))

end General

section Restriction

variable (m n : ℕ)

/-- The map `S(ℂⁿ⁺¹)/μ_m → ES¹/μ_m`. -/
def sphereRootsMap : C(orbitRel.Quotient (circleRoots m) (ScalarSphere n), RootsOrbit m) :=
  MilnorJoin.onOrbits (ScalarSphere.toJoin n) fun g x ↦ ScalarSphere.toJoin_smul n g.1 x

/-- The map `S(ℂⁿ⁺¹)/S¹ → BS¹`. -/
def sphereCircleMap : C(orbitRel.Quotient Circle (ScalarSphere n), MilnorJoin.Base Circle) :=
  MilnorJoin.onOrbits (ScalarSphere.toJoin n) (ScalarSphere.toJoin_smul n)

/-- The projections to the orbit spaces of the circle are compatible with the restriction. -/
theorem rootsOrbitProj_comp_sphereRootsMap : (rootsOrbitProj m).comp (sphereRootsMap m n) =
    (sphereCircleMap n).comp (CircleNumeration.rootsProj m) :=
  ContinuousMap.ext fun x ↦ Quotient.inductionOn x fun _ ↦ rfl

/-- The equivariant map `S(ℂⁿ⁺¹) × T_m → ES¹ × T_m`. -/
def spherePowerMap : C(ScalarSphere n × PowerCircle m, JoinPower m) :=
  (ScalarSphere.toJoin n).prodMap (ContinuousMap.id _)

/-- The map `S(ℂⁿ⁺¹) × T_m → ES¹ × T_m` is equivariant. -/
theorem spherePowerMap_smul (g : Circle) (x) :
    spherePowerMap m n (g • x) = g • spherePowerMap m n x :=
  Prod.ext (ScalarSphere.toJoin_smul n g x.1) rfl

/-- The homeomorphisms `P/μ_m ≅ (P × T_m)/S¹` are compatible with the restriction. -/
theorem rootsPowerMap_comp_sphereRootsMap :
    (rootsPowerMap m (MilnorJoin Circle)).comp (sphereRootsMap m n) =
      (MilnorJoin.onOrbits (spherePowerMap m n) (spherePowerMap_smul m n)).comp
        (rootsPowerMap m (ScalarSphere n)) :=
  ContinuousMap.ext fun x ↦ Quotient.inductionOn x fun _ ↦ rfl

variable {m n} {K : Type} [CommRing K]

/-- The restriction `H²ⁱ(BS¹; K) → H²ⁱ(S(ℂⁿ⁺¹)/S¹; K)` is surjective for `i ≤ n`. -/
theorem surjective_pull_sphereCircleMap {i : ℕ} (hi : i ≤ n) : Function.Surjective
    (pull (ModuleCat.of K K) (TopCat.ofHom (sphereCircleMap n)) (2 * i)) := by
  induction i with
  | zero =>
    have : PathConnectedSpace (orbitRel.Quotient Circle (ScalarSphere n)) :=
      Quotient.instPathConnectedSpace
    exact surjective_pull_zero _
  | succ i ih =>
    intro y
    obtain ⟨x, rfl⟩ := (ScalarSphere.bijective_cup_orbitChern (ModuleCat.of K K) (n := n)
      (k := 2 * i) (by omega)).2 y
    obtain ⟨z, rfl⟩ := ih (by omega) x
    exact ⟨cupRight (ModuleCat.of K K) (circleChern K) (2 * i) (2 * i + 2) rfl z,
      pull_cupRight _ (sphereCircleMap n) (circleChern K) _ _ rfl z⟩

/-- The restriction `H²ⁱ(ES¹/μ_m; K) → H²ⁱ(S(ℂⁿ⁺¹)/μ_m; K)` is surjective. -/
theorem surjective_pull_sphereRootsMap_even (hm : m ≠ 0) (i : ℕ) : Function.Surjective
    (pull (ModuleCat.of K K) (TopCat.ofHom (sphereRootsMap m n)) (2 * i)) := by
  rcases lt_or_ge n i with hi | hi
  · have := ScalarSphere.subsingleton_cohomology_rootsOrbit n (ModuleCat.of K K) hm (i := 2 * i)
      (by omega)
    exact fun y ↦ ⟨0, Subsingleton.elim _ _⟩
  rcases Nat.eq_zero_or_pos i with rfl | h₀
  · have : PathConnectedSpace (orbitRel.Quotient (circleRoots m) (ScalarSphere n)) :=
      Quotient.instPathConnectedSpace
    exact surjective_pull_zero _
  intro y
  obtain ⟨ψ, -, h₂, -⟩ := ScalarSphere.exists_gysin_scalarSphere (n := n) (ModuleCat.of K K) hm
  have := ScalarSphere.subsingleton_cohomology_orbit_of_odd (n := n) (ModuleCat.of K K)
    (i := 2 * i - 1) ⟨i - 1, by omega⟩
  obtain ⟨x, rfl⟩ := (h₂ (2 * i) (2 * i - 1) (by omega) y).1 (Subsingleton.elim _ _)
  obtain ⟨z, rfl⟩ := surjective_pull_sphereCircleMap hi x
  refine ⟨pull (ModuleCat.of K K) (TopCat.ofHom (rootsOrbitProj m)) (2 * i) z, ?_⟩
  rw [pull_ofHom_comp, pull_ofHom_comp, rootsOrbitProj_comp_sphereRootsMap]

/-- The class `t ∈ H²(ES¹/μ_m; K)` as the pullback of `c`. -/
def rootsOrbitChern (m : ℕ) (K : Type) [CommRing K] :
    H (ModuleCat.of K K) (TopCat.of (RootsOrbit m)) 2 :=
  pull (ModuleCat.of K K) (TopCat.ofHom (rootsOrbitProj m)) 2 (circleChern K)

variable (M : ModuleCat.{0} K)

/-- The projection `S(ℂⁿ⁺¹) × T_m → ES¹` through the first factor. -/
def spherePowerJoin (m n : ℕ) : C(ScalarSphere n × PowerCircle m, MilnorJoin Circle) :=
  (ScalarSphere.toJoin n).comp ContinuousMap.fst

/-- The projection `S(ℂⁿ⁺¹) × T_m → ES¹` is equivariant. -/
theorem spherePowerJoin_smul (g : Circle) (x) :
    spherePowerJoin m n (g • x) = g • spherePowerJoin m n x :=
  ScalarSphere.toJoin_smul n g x.1

/-- The class `c` of `S(ℂⁿ⁺¹) × T_m` corresponds to the restriction of `t`. -/
theorem pull_rootsPowerMap_sphereChern : pull (ModuleCat.of K K)
    (TopCat.ofHom (rootsPowerMap m (ScalarSphere n))) 2
      (CircleNumeration.chern K (spherePowerJoin m n) spherePowerJoin_smul) =
        pull (ModuleCat.of K K) (TopCat.ofHom (sphereRootsMap m n)) 2 (rootsOrbitChern m K) := by
  have h : (MilnorJoin.onOrbits (spherePowerJoin m n) spherePowerJoin_smul).comp
      (rootsPowerMap m (ScalarSphere n)) = (rootsOrbitProj m).comp (sphereRootsMap m n) :=
    ContinuousMap.ext fun x ↦ Quotient.inductionOn x fun _ ↦ rfl
  exact (pull_ofHom_comp _ _ _ _ _).trans ((congrArg (fun f ↦
    pull (ModuleCat.of K K) (TopCat.ofHom f) 2 (circleChern K)) h).trans (pull_ofHom_comp _ _ _ _ _).symm)

/-- The cohomology of `S(ℂⁿ⁺¹) × T_m` vanishes in the degrees `2, …, 2n`. -/
theorem subsingleton_cohomology_spherePower {i : ℕ} (h₀ : 2 ≤ i) (hi : i ≤ 2 * n) :
    Subsingleton (H M (TopCat.of (ScalarSphere n × PowerCircle m)) i) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  exact subsingleton_cohomology_prod_circle M (ScalarSphere n)
    (ScalarSphere.subsingleton_cohomology M (by omega) (by omega))
    (ScalarSphere.subsingleton_cohomology M (by omega) (by omega))

/-- The map `S(ℂⁿ⁺¹)/μ_m → (S(ℂⁿ⁺¹) × T_m)/S¹` is an isomorphism in cohomology. -/
theorem bijective_pull_rootsPowerMap_sphere (hm : m ≠ 0) (j : ℕ) :
    Function.Bijective (pull M (TopCat.ofHom (rootsPowerMap m (ScalarSphere n))) j) :=
  (homotopyPullback (rootsPowerHomeomorph (ScalarSphere n) hm).toHomotopyEquiv M j).bijective

/-- The multiplication by the restriction of `t` is injective on `Hᵏ(S(ℂⁿ⁺¹)/μ_m; M)` for
`1 ≤ k < 2n`. -/
theorem injective_cup_sphereRoots (hm : m ≠ 0) {k : ℕ} (h₀ : 1 ≤ k) (hk : k + 1 ≤ 2 * n) :
    Function.Injective (cupRight M (pull (ModuleCat.of K K) (TopCat.ofHom (sphereRootsMap m n)) 2
      (rootsOrbitChern m K)) k (k + 2) rfl) := by
  let N : CircleNumeration (ScalarSphere n × PowerCircle m) :=
    (CircleNumeration.nonempty ⟨spherePowerJoin m n, spherePowerJoin_smul⟩).some
  rw [← pull_rootsPowerMap_sphereChern]
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := (bijective_pull_rootsPowerMap_sphere M hm k).2 x
  have hy : cupRight M (CircleNumeration.chern K (spherePowerJoin m n) spherePowerJoin_smul) k
      (k + 2) rfl y = 0 := (bijective_pull_rootsPowerMap_sphere M hm (k + 2)).1
    ((pull_cupRight M _ _ _ _ _ y).trans (hx.trans (map_zero _).symm))
  obtain ⟨z, rfl⟩ := (CircleNumeration.exact_moduleGysin_cup M N (spherePowerJoin m n)
    spherePowerJoin_smul (k + 1) k rfl y).1 hy
  have := subsingleton_cohomology_spherePower (m := m) (n := n) M (i := k + 1) (by omega) hk
  rw [Subsingleton.elim z 0, map_zero, map_zero]

/-- The projection `ES¹ × T_m → T_m` is an isomorphism in cohomology. -/
theorem bijective_pull_joinPower_snd (m j : ℕ) : Function.Bijective
    (pull M (TopCat.ofHom (ContinuousMap.snd : C(JoinPower m, PowerCircle m))) j) := by
  have := Lashof.contractible Circle
  obtain ⟨a⟩ := ContractibleSpace.hequiv (MilnorJoin Circle) PUnit.{1}
  let b : ContinuousMap.HomotopyEquiv (JoinPower m) (PowerCircle m) :=
    (a.prodCongr (ContinuousMap.HomotopyEquiv.refl _)).trans
      (Homeomorph.punitProd _).toHomotopyEquiv
  exact (homotopyPullback b M j).bijective

/-- The restriction `H¹(ES¹/μ_m; M) → H¹(S(ℂⁿ⁺¹)/μ_m; M)` is injective. -/
theorem injective_pull_sphereRootsMap_one (hm : m ≠ 0) :
    Function.Injective (pull M (TopCat.ofHom (sphereRootsMap m n)) 1) := by
  let N : CircleNumeration (JoinPower m) :=
    (CircleNumeration.nonempty ⟨joinPowerFst m, joinPowerFst_smul m⟩).some
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
  obtain ⟨y, rfl⟩ := (bijective_pull_rootsPowerMap M hm 1).2 y
  rw [pull_ofHom_comp, rootsPowerMap_comp_sphereRootsMap, ← pull_ofHom_comp] at hy
  have h₁ := (bijective_pull_rootsPowerMap_sphere M hm 1).1 (hy.trans (map_zero _).symm)
  have h₂ : pull M (TopCat.ofHom (spherePowerMap m n)) 1
      (CircleNumeration.moduleProj M (JoinPower m) 1 y) = 0 := by
    have h := congrArg (CircleNumeration.moduleProj M (ScalarSphere n × PowerCircle m) 1) h₁
    rw [map_zero] at h
    refine Eq.trans ?_ h
    exact (pull_ofHom_comp M (spherePowerMap m n) _ 1 y).trans
      (pull_ofHom_comp M ⟨CircleNumeration.proj (P := ScalarSphere n × PowerCircle m),
        continuous_quotient_mk'⟩ (MilnorJoin.onOrbits (spherePowerMap m n)
          (spherePowerMap_smul m n)) 1 y).symm
  obtain ⟨w, hw⟩ := (bijective_pull_joinPower_snd M m 1).2
    (CircleNumeration.moduleProj M (JoinPower m) 1 y)
  rw [← hw, pull_ofHom_comp] at h₂
  obtain ⟨x₀⟩ : Nonempty (ScalarSphere n) := inferInstance
  have hw₀ : w = 0 := injective_pull_of_section M
    (ContinuousMap.snd : C(ScalarSphere n × PowerCircle m, PowerCircle m))
    ((ContinuousMap.const _ x₀).prodMk (ContinuousMap.id _)) rfl 1 (h₂.trans (map_zero _).symm)
  have h₃ : y = 0 := CircleNumeration.injective_moduleProj M N one_lt_two
    (hw.symm.trans (by rw [hw₀, map_zero, map_zero]))
  rw [h₃, map_zero]

/-- The restriction `H²ⁱ⁺¹(ES¹/μ_m; M) → H²ⁱ⁺¹(S(ℂⁿ⁺¹)/μ_m; M)` is injective for `i ≤ n`. -/
theorem injective_pull_sphereRootsMap_odd (hm : m ≠ 0) {i : ℕ} (hi : i ≤ n) :
    Function.Injective (pull M (TopCat.ofHom (sphereRootsMap m n)) (2 * i + 1)) := by
  induction i with
  | zero => exact injective_pull_sphereRootsMap_one M hm
  | succ i ih =>
    refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
    obtain ⟨x, rfl⟩ := (bijective_cup_rootsOrbit (K := K) M hm (k := 2 * i + 1) (by omega)).2 y
    have h := (pull_cupRight M (sphereRootsMap m n) (rootsOrbitChern m K) (2 * i + 1)
      (2 * i + 1 + 2) rfl x).symm.trans hy
    have h' := injective_cup_sphereRoots M hm (n := n) (k := 2 * i + 1) (by omega) (by omega)
      (h.trans (map_zero _).symm)
    rw [ih (by omega) (h'.trans (map_zero _).symm), map_zero]

end Restriction

section Field

variable {m : ℕ} {K : Type} [Field K]

/-- The odd cohomology of `ES¹/μ_m` with coefficients in a field in which `m = 0` is nonzero. -/
theorem nontrivial_cohomology_rootsOrbit_odd (hm : m ≠ 0) (hK : (m : K) = 0) (i : ℕ) :
    Nontrivial (H (ModuleCat.of K K) (TopCat.of (RootsOrbit m)) (2 * i + 1)) := by
  obtain ⟨ψ, -, -, h⟩ := exists_split_gysin_rootsProj (ModuleCat.of K K) hm hK
  have h₁ : Nontrivial (H (ModuleCat.of K K) (TopCat.of (MilnorJoin.Base Circle)) (2 * i)) :=
    (bijective_smul_circleChernPow K i).1.nontrivial
  exact (h (2 * i + 1) (2 * i) rfl).nontrivial

/-- The odd cohomology of `S(ℂⁿ⁺¹)/μ_m` with coefficients in a field in which `m = 0` has dimension
one up to degree `2n + 1`. -/
theorem finrank_cohomology_sphereRoots_odd (n : ℕ) (hm : m ≠ 0) (hK : (m : K) = 0) {i : ℕ}
    (hi : i ≤ n) : Module.finrank K (H (ModuleCat.of K K)
      (TopCat.of (orbitRel.Quotient (circleRoots m) (ScalarSphere n))) (2 * i + 1)) = 1 := by
  rcases hi.lt_or_eq with hi | rfl
  · obtain ⟨e⟩ := ScalarSphere.nonempty_cohomology_rootsOrbit_odd n (ModuleCat.of K K) hm hi
    have h : Submodule.torsionBy K K (m : K) = ⊤ := by
      ext x
      simp [hK]
    exact e.finrank_eq.trans ((LinearEquiv.ofTop _ h).finrank_eq.trans (Module.finrank_self K))
  · obtain ⟨e⟩ := ScalarSphere.nonempty_cohomology_rootsOrbit_top i (ModuleCat.of K K) hm
    exact e.finrank_eq.trans (Module.finrank_self K)

/-- **The restriction `H*(ES¹/μ_m; K) → H*(S(ℂⁿ⁺¹)/μ_m; K)` is surjective** for a field `K` in which
`m = 0`. -/
theorem surjective_pull_sphereRootsMap (n : ℕ) (hm : m ≠ 0) (hK : (m : K) = 0) (j : ℕ) :
    Function.Surjective (pull (ModuleCat.of K K) (TopCat.ofHom (sphereRootsMap m n)) j) := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
  · exact surjective_pull_sphereRootsMap_even hm i
  rcases lt_or_ge n i with hi | hi
  · have := ScalarSphere.subsingleton_cohomology_rootsOrbit n (ModuleCat.of K K) hm
      (i := 2 * i + 1) (by omega)
    exact fun y ↦ ⟨0, Subsingleton.elim _ _⟩
  · have := nontrivial_cohomology_rootsOrbit_odd hm hK i
    obtain ⟨x, hx⟩ := exists_ne (0 : H (ModuleCat.of K K) (TopCat.of (RootsOrbit m)) (2 * i + 1))
    have hy : pull (ModuleCat.of K K) (TopCat.ofHom (sphereRootsMap m n)) (2 * i + 1) x ≠ 0 :=
      fun h ↦ hx (injective_pull_sphereRootsMap_odd _ hm hi (h.trans (map_zero _).symm))
    intro y
    obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one
      (finrank_cohomology_sphereRoots_odd n hm hK hi) hy y
    exact ⟨a • x, map_smul _ _ _⟩

/-- The inclusion `S(ℂⁿ⁺¹)/μ_m → S^∞/μ_m`. -/
def sphereRootsIncl (m n : ℕ) : C(orbitRel.Quotient (circleRoots m) (ScalarSphere n),
    orbitRel.Quotient (circleRoots m) InfiniteScalarSphere) :=
  MilnorJoin.onOrbits ⟨_, InfiniteScalarSphere.continuous_incl n⟩ fun g x ↦
    InfiniteScalarSphere.incl_smul n g.1 x

/-- **The restriction `H*(S^∞/μ_m; K) → H*(S(ℂⁿ⁺¹)/μ_m; K)` is surjective** (T. tom Dieck,
*Transformation Groups*, III.(2.7), Exercise 2) for a field `K` in which `m = 0`. -/
theorem surjective_pull_sphereRootsIncl (n : ℕ) (hm : m ≠ 0) (hK : (m : K) = 0) (j : ℕ) :
    Function.Surjective (pull (ModuleCat.of K K) (TopCat.ofHom (sphereRootsIncl m n)) j) := by
  intro y
  obtain ⟨x, rfl⟩ := surjective_pull_sphereRootsMap n hm hK j y
  refine ⟨pull (ModuleCat.of K K) (TopCat.ofHom (MilnorJoin.onOrbits InfiniteScalarSphere.toJoin
    fun (g : circleRoots m) x ↦ InfiniteScalarSphere.toJoin_smul g.1 x)) j x, ?_⟩
  rw [pull_ofHom_comp]
  refine congrArg (fun f ↦ pull (ModuleCat.of K K) (TopCat.ofHom f) j x) ?_
  exact ContinuousMap.ext fun x ↦ Quotient.inductionOn x fun _ ↦ rfl

end Field

end TopComb
