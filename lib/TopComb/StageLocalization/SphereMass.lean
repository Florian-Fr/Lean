module

public import TopComb.StageLocalization.SphereRotation
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The masses of the poles of the two-sphere are not zero

For a rotation of the two-sphere and a linear form `ε ≠ 0` on `H²(S²; K)`, the masses `ε_+` and
`ε_- = -ε_+` of the poles in the localization formula are not zero: `H²(S², S² ∖ p) → H²(S²)` is
onto, and `H²(S², S² ∖ p) ≅ H²(ℂ, ℂ ∖ 0)` is spanned by a class with the Euler class `m c`, which
has the same push-forward as the Thom class that defines the mass.

* `TopComb.StageLocalization.exists_eq_smul_lineLocal`: the class of the line spans
  `H²(V_m, V_m ∖ 0; K)`;
* `TopComb.StageLocalization.rotationMass_ne_zero`: `ε_+ ≠ 0` and `ε_- ≠ 0`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti Bundle CategoryTheory

namespace TopComb.StageLocalization

section Line

variable {K : Type} [CommRing K] {c : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) 2}
  (hc : universalNumeration.IsLineEulerClass 1 c) (m : ℕ)

/-- The fibre inclusions of the line respect the zero sections. -/
theorem fiberIncl_mem_stageSet_line {S : Type} [TopologicalSpace S] [MulAction Circle S] (z : S)
    (v : CirclePowerRep m)
    (hv : fiberIncl (CirclePowerRep m) z v ∈ stageSet S ({0} : Set (CirclePowerRep m))) :
    v ∈ ({0} : Set (CirclePowerRep m)) :=
  (stageMk_mem_stageSet (smul_mem_zero_powerRep m)).1 hv

/-- **The local class of a line spans** `H²(V_m, V_m ∖ 0; K)`. -/
theorem exists_eq_smul_lineLocal (z : MilnorJoin Circle)
    (a : SupportGroup K ({0} : Set (CirclePowerRep m)) 2) :
    ∃ k : K, a = k • supportPull (fiberIncl (CirclePowerRep m) z)
      (fiberIncl_mem_stageSet_line m z) 2 (lineThom hc m) := by
  have hg := (isLineEulerClass_smul hc m).choose_spec.1
  let b : MilnorJoin.Base Circle := Quotient.mk _ z
  let E := (universalNumeration.powerLine m).Fiber
  -- the isomorphism of the fibres
  let w : ℂ := (((universalNumeration.c ((universalNumeration.powerLine m).indexAt b) z)⁻¹ ^ m :
    Circle) : ℂ)
  have hw : w ≠ 0 := Circle.coe_ne_zero _
  let θ : CirclePowerRep m ≃ₜ E b := (Homeomorph.mulLeft₀ w hw : ℂ ≃ₜ ℂ)
  let f : C(CirclePowerRep m, E b) := ⟨θ, θ.continuous⟩
  have hf0 (v : CirclePowerRep m) : f v ∈ ({0} : Set (E b)) ↔ v ∈ ({0} : Set (CirclePowerRep m)) :=
    ⟨fun h ↦ ((mul_eq_zero (M₀ := ℂ)).1 h).resolve_left hw, fun h ↦
      (congrArg (w * ·) h).trans (mul_zero w)⟩
  have hbij := bijective_supportPull (K := K) (f := f) θ.isOpenEmbedding
    (B := ({0} : Set (E b))) (A := ({0} : Set (CirclePowerRep m)))
    (isClosed_singleton (X := ℂ) (x := 0)) hf0 (fun x _ ↦ θ.surjective x) 2
  obtain ⟨a', rfl⟩ := hbij.2 a
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 ((hg b).ge (Submodule.mem_top (x := a')))
  refine ⟨k, ?_⟩
  refine (congrArg _ hk.symm).trans ((map_smul _ _ _).trans (congrArg (k • ·) ?_))
  let g : C(CirclePowerRep m, TotalSpace ℂ E) := (lineMap m).comp (fiberIncl _ z)
  have hg0 : MapsTo (TopCat.ofHom g) (({0} : Set (CirclePowerRep m))ᶜ : Set (TopCat.of _))
      (zeroSectionCompl ℂ E) := fun v hv ↦
    mem_zeroSectionCompl.2 (lineMap_ne_zero m _ fun h ↦ hv (fiberIncl_mem_stageSet_line m z v h))
  have e₁ : supportMap f (fun x ↦ (hf0 x).1) ≫ fiberThomPairMap ℂ E b =
      TopPair.ofSubsetMap (TopCat.ofHom g) hg0 := by
    rw [fiberThomPairMap_eq_ofSubsetMap]
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ rfl
  have e₂ : supportMap (fiberIncl (CirclePowerRep m) z) (fiberIncl_mem_stageSet_line m z) ≫
      TopPair.ofSubsetMap (TopCat.ofHom (lineMap m)) (lineMap_mapsTo m) =
        TopPair.ofSubsetMap (TopCat.ofHom g) hg0 :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ rfl
  have h (Q : TopPair) (f₁ : TopPair.ofSubset (X := TopCat.of (CirclePowerRep m))
      ({0} : Set (CirclePowerRep m))ᶜ ⟶ Q) (f₂ : Q ⟶ thomPair ℂ E)
      (hf : f₁ ≫ f₂ = TopPair.ofSubsetMap (TopCat.ofHom g) hg0) (u) :
      TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) f₁ 2
        (TopPair.singularCohomologyMap f₂ 2 u) =
          TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom g) hg0) 2 u := by
    rw [← hf]
    exact (ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_comp f₁ f₂ 2) u).symm
  exact (h _ _ _ e₁ _).trans (h _ _ _ e₂ _).symm

end Line

/-- The product with `1` of a class with support. -/
theorem supportCup_one {K : Type} [CommRing K] {X : Type} [TopologicalSpace X] {A : Set X} {r : ℕ}
    (h : 0 + r = r) (t : SupportGroup K A r) : supportCup h cohomologyOne t = t :=
  (congrArg (supportCup h · t) (TopCat.singularCohomologyZeroOne_def _)).trans
    (TopPair.pullbackCup_one _ _ h t)

namespace RotationSphere

variable (m : ℕ)

/-- The complement of a point of the two-sphere is contractible. -/
theorem contractibleSpace_ne (p : RotationSphere m) :
    ContractibleSpace {x : RotationSphere m // x ≠ p} := by
  let e := homeomorphSphere m
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let s := stereographic' 2 (e p)
  have h1 : ContractibleSpace s.target := by
    rw [stereographic'_target]
    exact (Homeomorph.Set.univ _).contractibleSpace
  have h2 : ContractibleSpace s.source := s.toHomeomorphSourceTarget.contractibleSpace
  exact (e.subtype (q := fun y ↦ y ∈ s.source) fun x ↦ by
    simp [s, stereographic'_source]).contractibleSpace

/-- Every class of `H²(S²)` comes from a class with support in a given point. -/
theorem surjective_forget (K : Type) [CommRing K] {A : Set (RotationSphere m)}
    {p : RotationSphere m} (hA : A = {p}) : Function.Surjective (forget (K := K) A 2) := by
  subst hA
  intro a
  have : ContractibleSpace (({p} : Set (RotationSphere m))ᶜ : Set (RotationSphere m)) :=
    contractibleSpace_ne m p
  have := subsingleton_cohomologyGroup_of_contractible (K := K)
    (X := TopCat.of (({p} : Set (RotationSphere m))ᶜ : Set (RotationSphere m))) two_ne_zero
  exact (ShortComplex.moduleCat_exact_iff _).1 ((TopPair.ofSubset
    (X := TopCat.of (RotationSphere m))
      ({p} : Set (RotationSphere m))ᶜ).singularCohomology_exact_space
      (ModuleCat.of K K) K (ModuleCat.of K K) 2) a
        (this.elim _ _)

/-- The total space of the tube of a pole is mapped to the line of weight `m` over `BS¹`. -/
def poleLineMap {S : Type} [TopologicalSpace S] [MulAction Circle S] (l : C(S, MilnorJoin Circle))
    (hl : ∀ (g : Circle) s, l (g • s) = g • l s) :
    C(Stage S (CircleRep (weights m)), Stage (MilnorJoin Circle) (CirclePowerRep m)) :=
  (stageMap (MilnorJoin Circle) (lastMap (weights m)) (lastMap_smul (weights m))).comp
    (stageBase l hl (CircleRep (weights m)))

/-- The map to the line respects the zero sections. -/
theorem poleLineMap_mem_support {S : Type} [TopologicalSpace S] [MulAction Circle S]
    [ContinuousConstSMul Circle S] (l : C(S, MilnorJoin Circle))
    (hl : ∀ (g : Circle) s, l (g • s) = g • l s) (b : Bool)
    (w : ((pointTube (chart m b) (chart_smul m b) (isOpenEmbedding_chart m b)).stage S).Total)
    (hw : poleLineMap m l hl w ∈ stageSet (MilnorJoin Circle) ({0} : Set (CirclePowerRep m))) :
    w ∈ ((pointTube (chart m b) (chart_smul m b) (isOpenEmbedding_chart m b)).stage S).support := by
  induction w using Quotient.inductionOn with | _ z
  have h : z.2 0 = 0 := (stageMk_mem_stageSet (smul_mem_zero_powerRep m)).1 hw
  refine (pointTube (chart m b) _ (isOpenEmbedding_chart m b)).stageMk_mem_support.2
    ⟨PUnit.unit, funext fun i ↦ ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact h.symm

variable {K : Type}

/-- The class of the tube of a pole that comes from the class of the line of weight `m`. -/
def poleThom [CommRing K] {c : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) 2}
    (hc : universalNumeration.IsLineEulerClass 1 c)
    {S : Type} [TopologicalSpace S] [MulAction Circle S]
    [ContinuousConstSMul Circle S] (l : C(S, MilnorJoin Circle))
    (hl : ∀ (g : Circle) s, l (g • s) = g • l s) (b : Bool) :
    ((pointTube (chart m b) (chart_smul m b) (isOpenEmbedding_chart m b)).stage S).ThomGroup K 2 :=
  supportPull (poleLineMap m l hl) (poleLineMap_mem_support m l hl b) 2 (lineThom hc m)

/-- The Euler class of the class of the line is the one of the Thom class of the representation. -/
theorem euler_poleThom [CommRing K] {c : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) 2}
    (hc : universalNumeration.IsLineEulerClass 1 c)
    {S : Type} [TopologicalSpace S] [MulAction Circle S]
    [ContinuousConstSMul Circle S] (l : C(S, MilnorJoin Circle))
    (hl : ∀ (g : Circle) s, l (g • s) = g • l s) (b : Bool) :
    Tube.euler (poleThom m hc l hl b) = Tube.euler (pointThom (q := 1) l hl hc (chart m b)
      (chart_smul m b) (isOpenEmbedding_chart m b)) := by
  rw [euler_pointThom, Fin.prod_univ_one]
  have e₁ := forget_supportPull (K := K) (A := ((pointTube (chart m b) (chart_smul m b)
    (isOpenEmbedding_chart m b)).stage S).support) (poleLineMap m l hl)
      (poleLineMap_mem_support m l hl b) 2 (lineThom hc m)
  rw [forget_lineThom] at e₁
  let Z : C(Stage S PUnit.{1}, Stage S (CircleRep (weights m))) :=
    stageMap S (ContinuousMap.const _ 0) fun g _ ↦ (smul_zero_circleRep (weights m) g).symm
  have e₂ : pull Z 2 (pull (poleLineMap m l hl) 2
      ((m : K) • pull (universalProj (CirclePowerRep m)) 2 c)) =
        (m : K) • pull (stageProj l hl PUnit.{1}) 2 (classPow c 1) := by
    rw [map_smul, map_smul, ← pull_comp, ← pull_comp, show classPow c 1 = c from
      cohomologyCup_one_left _ _]
    refine congrArg _ (congrArg (fun f ↦ pull f 2 c) ?_)
    exact ContinuousMap.ext fun w ↦ Quotient.inductionOn w fun _ ↦ rfl
  exact (congrArg (pull _ 2) e₁).trans e₂

/-- The restriction of the class of the line to a fibre spans the classes with support in a pole. -/
theorem exists_eq_smul_fiberThom [CommRing K]
    {c : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) 2}
    (hc : universalNumeration.IsLineEulerClass 1 c)
    {S : Type} [TopologicalSpace S] [MulAction Circle S]
    [ContinuousConstSMul Circle S] (l : C(S, MilnorJoin Circle))
    (hl : ∀ (g : Circle) s, l (g • s) = g • l s) (b : Bool) (z : S)
    (a : (pointTube (chart m b) (chart_smul m b) (isOpenEmbedding_chart m b)).ThomGroup K 2) :
    ∃ k : K, a = k • (pointTube (chart m b) (chart_smul m b)
      (isOpenEmbedding_chart m b)).fiberThom z 2 (poleThom m hc l hl b) := by
  let θ : CircleRep (weights m) ≃ₜ CirclePowerRep m := Homeomorph.funUnique (Fin 1) _
  let f : C(CircleRep (weights m), CirclePowerRep m) := ⟨θ, θ.continuous⟩
  have hf0 (v : CircleRep (weights m)) : f v ∈ ({0} : Set (CirclePowerRep m)) ↔
      v ∈ (pointTube (chart m b) (chart_smul m b) (isOpenEmbedding_chart m b)).support := by
    refine ⟨fun h ↦ ⟨PUnit.unit, funext fun i ↦ ?_⟩, fun ⟨_, h⟩ ↦ congrFun h.symm 0⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h.symm
  obtain ⟨a', rfl⟩ := (bijective_supportPull (K := K) (f := f) θ.isOpenEmbedding
    isClosed_singleton hf0 (fun x _ ↦ θ.surjective x) 2).2 a
  obtain ⟨k, rfl⟩ := exists_eq_smul_lineLocal hc m (l z) a'
  refine ⟨k, ?_⟩
  rw [map_smul]
  refine congrArg (k • ·) ?_
  have hk (v : CircleRep (weights m)) (hv : (fiberIncl (CirclePowerRep m) (l z)).comp f v ∈
      stageSet (MilnorJoin Circle) ({0} : Set (CirclePowerRep m))) :
      v ∈ (pointTube (chart m b) (chart_smul m b) (isOpenEmbedding_chart m b)).support :=
    (hf0 v).1 (fiberIncl_mem_stageSet_line m (l z) _ hv)
  exact (supportPull_comp _ _ _ _ _ hk (fun _ ↦ rfl) _ _).trans
    (supportPull_comp _ _ _ _ _ hk (fun _ ↦ rfl) _ _).symm

end RotationSphere

open RotationSphere in
/-- **The masses of the poles are not zero** if the linear form `ε` on `H²(S²; K)` is not zero. -/
theorem rotationMass_ne_zero {m : ℕ} (hm : m ≠ 0) {K : Type} [Field K] [CharZero K]
    {c : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) 2}
    (hc : universalNumeration.IsLineEulerClass 1 c)
    (ε : CohomologyGroup K (TopCat.of (RotationSphere m)) 2 →ₗ[K] K) (hε : ε ≠ 0) (b : Bool) :
    rotationMass m hc ε b ≠ 0 := by
  intro h0
  let τ (b : Bool) := pointTube (chart m b) (chart_smul m b) (isOpenEmbedding_chart m b)
  obtain ⟨N, hN⟩ := exists_eq_sum_push τ (pairwise_disjoint_range m) (fixedPoints_subset m hm) 2
  let l := ScalarSphere.toJoin N
  let hl := ScalarSphere.toJoin_smul N
  obtain ⟨z⟩ : Nonempty (ScalarSphere N) :=
    ⟨ScalarSphere.ofVec (EuclideanSpace.single 0 1) (by simp)⟩
  let t := pointThom (q := 1) l hl hc (chart m b) (chart_smul m b) (isOpenEmbedding_chart m b)
  let α := Tube.push (τ := (τ b).stage (ScalarSphere N)) t (zero_add 2) cohomologyOne
  have hdis (j : Bool) (hj : b ≠ j) (w) : ((τ j).stage (ScalarSphere N)).core w ∉
      range ((τ b).stage (ScalarSphere N)).core := by
    induction w using Quotient.inductionOn with | _ z
    intro hz
    obtain ⟨x, hx⟩ : (τ j).core z.2 ∈ range (τ b).core := (τ b).stageMk_mem_range_core.1 hz
    exact disjoint_left.1 (pairwise_disjoint_range m hj) ⟨(τ b).zero x, hx⟩ ⟨(τ j).zero z.2, rfl⟩
  have key := hN K (fun n hn a ↦ cohomology_eq_zero m K hn a) N le_rfl (r := fun _ ↦ 2)
    (p := fun _ ↦ 0) (fun j ↦ poleThom m hc l hl j) (fun _ ↦ zero_add 2) α
    (fun j ↦ if b = j then cohomologyOne else 0) fun j ↦ by
      by_cases hj : b = j
      · subst hj
        rw [ite_eq_left rfl, euler_poleThom]
        exact (Tube.pull_core_push t (zero_add 2) cohomologyOne).symm
      · rw [ite_eq_right hj, map_zero]
        exact (Tube.pull_push_eq_zero _ (hdis j hj) t (zero_add 2) cohomologyOne).symm
  have key' : α = Tube.push (τ := (τ b).stage (ScalarSphere N)) (poleThom m hc l hl b) (zero_add 2)
      cohomologyOne := by
    rw [key, Finset.sum_eq_single b, ite_eq_left rfl]
    · exact fun j _ hj ↦ by rw [ite_eq_right (Ne.symm hj), map_zero]
    · exact fun h ↦ absurd (Finset.mem_univ b) h
  -- the mass is the value on the push-forward of the class of the line
  have h1 : pull (fiberIncl PUnit.{1} z) 0
      (cohomologyOne : CohomologyGroup K (TopCat.of (Stage (ScalarSphere N) PUnit.{1})) 0) =
        cohomologyOne := cohomologyMap_one _
  have hmass : ε (Tube.push (τ := (τ b).toTube) ((τ b).fiberThom z 2 (poleThom m hc l hl b))
      (zero_add 2) cohomologyOne) = 0 := by
    have e₁ := integral_pointThom (q := 1) l hl hc (chart m b) (chart_smul m b)
      (isOpenEmbedding_chart m b) ε z 1
    rw [one_smul, one_mul, EquivariantTube.integral_eq] at e₁
    rw [← h1, ← EquivariantTube.pull_fiberIncl_push, ← key']
    exact e₁.trans h0
  refine hε (LinearMap.ext fun a ↦ ?_)
  have hr : range (τ b).core = {(τ b).core PUnit.unit} :=
    ext fun y ↦ ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨PUnit.unit, h.symm⟩⟩
  obtain ⟨x, rfl⟩ := surjective_forget m K hr a
  obtain ⟨u, rfl⟩ := ((τ b).toTube.extend 2).surjective x
  obtain ⟨k, rfl⟩ := exists_eq_smul_fiberThom m hc l hl b z u
  rw [Tube.push_apply, show pull (τ b).proj 0 (cohomologyOne : CohomologyGroup K _ 0) =
    cohomologyOne from cohomologyMap_one _, supportCup_one] at hmass
  rw [map_smul, map_smul, map_smul, LinearMap.zero_apply]
  exact (congrArg (k • ·) hmass).trans (smul_zero k)

end TopComb.StageLocalization
