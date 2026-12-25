module

public import TopComb.FramedManifolds.AcyclicFibre
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Acyclic
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.ConnectedMap
public import TauCeti.Topology.Homotopy.HurewiczFibration.Transport

@[expose] public section

/-!
# Maps whose homotopy fibre has trivial cohomology

Let `k` be a field, `f : S → X` a map to a path connected space and `W` the homotopy fibre of `f`
over a point. If `W` is path connected and has no cohomology with coefficients in `k` in positive
degrees, then `f` induces an isomorphism in cohomology
(`TopComb.FramedManifolds.bijective_absPull_of_fibre`). The loop space of `W` is the homotopy fibre
of the map `Ω f : Ω S → Ω X` (`TopComb.FramedManifolds.loopFibreHomeo`), and `W` has no cohomology
in positive degrees if its loop space is path connected and has none
(`TopComb.FramedManifolds.subsingleton_absH_of_loopSpace`).
-/

noncomputable section

open CategoryTheory Limits Set Topology TauCeti AlgebraicTopology Module unitInterval
open scoped Topology.Homotopy

namespace TopComb.FramedManifolds

variable {k : Type} [Field k] {S X : Type} [TopologicalSpace S] [TopologicalSpace X]

theorem bijective_absPull_const [PathConnectedSpace X]
    (hX : ∀ q, q ≠ 0 → Subsingleton (AbsH k X q)) (q : ℕ) :
    Function.Bijective (absPull (k := k) (ContinuousMap.const X PUnit.unit.{1}) q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · have h₁ := bijective_cohomologyUnit k (TopCat.of X)
    have h₂ := bijective_cohomologyUnit k (TopCat.of PUnit.{1})
    refine (Function.Bijective.of_comp_iff _ h₂).1 ?_
    have h : ⇑(absPull (k := k) (ContinuousMap.const X PUnit.unit.{1}) 0) ∘
        cohomologyUnit (K := k) = cohomologyUnit :=
      funext fun r => (map_smul _ _ _).trans (congrArg (r • ·) (cohomologyMap_one _))
    rw [h]
    exact h₁
  · have := hX q hq
    have := subsingleton_cohomologyGroup_of_contractible k (TopCat.of PUnit.{1}) hq
    exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩

theorem isIso_homPush_const [PathConnectedSpace X]
    (hX : ∀ q, q ≠ 0 → Subsingleton (AbsH k X q)) (q : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} k) q).obj (ModuleCat.of k k)).map
      (TopCat.isTerminalPUnit.from (TopCat.of X))) :=
  (isIso_homPush_iff (ContinuousMap.const X PUnit.unit.{1}) q).2 (bijective_absPull_const hX q)

/-- A path connected space whose loop space is path connected and has no cohomology in positive
degrees has no cohomology in positive degrees. -/
theorem subsingleton_absH_of_loopSpace [PathConnectedSpace X] (x : X) [PathConnectedSpace (Ω X x)]
    (hX : ∀ q, q ≠ 0 → Subsingleton (AbsH k (Ω X x) q)) (q : ℕ) (hq : q ≠ 0) :
    Subsingleton (AbsH k X q) :=
  have := ModuleCat.subsingleton_of_isZero (isZero_singularHomology_of_isIso_loopSpace k x hq
    fun q _ => isIso_homPush_const hX q)
  ((TopCat.of X).singularCohomologyDualEquiv (k := k) q).toEquiv.subsingleton

theorem bijective_absPull_incl (f : C(S, X)) (q : ℕ) :
    Function.Bijective (absPull (k := k) (MappingPathSpace.incl f) q) := by
  have h : (MappingPathSpace.homotopyEquiv f).toFun = MappingPathSpace.incl f :=
    ContinuousMap.ext fun b => MappingPathSpace.homotopyEquiv_apply f b
  rw [← h]
  exact bijective_absPull_of_homotopyEquiv (MappingPathSpace.homotopyEquiv f) q

/-- **Maps with acyclic homotopy fibres** induce isomorphisms in cohomology. -/
theorem bijective_absPull_of_fibre [PathConnectedSpace X] (f : C(S, X)) (x₀ : X)
    [PathConnectedSpace (MappingPathFiber f x₀)]
    (hW : ∀ q, q ≠ 0 → Subsingleton (AbsH k (MappingPathFiber f x₀) q)) (q : ℕ) :
    Function.Bijective (absPull (k := k) f q) := by
  let p : TopCat.of (MappingPathSpace f) ⟶ TopCat.of X := TopCat.ofHom (MappingPathSpace.endpoint f)
  have hp : IsHurewiczFibration.{0} (MappingPathSpace.endpoint f) :=
    MappingPathSpace.isHurewiczFibration_endpoint f
  have h₁ : IsIso
      (((singularHomologyFunctor (ModuleCat.{0} k) q).obj (ModuleCat.of k k)).map p) := by
    refine TopCat.isIso_singularHomologyMap_of_isIso_fiber_to_point
      (p := p) hp.mem_serreFibrations k q fun b i _ => ?_
    let γ := PathConnectedSpace.somePath x₀ b
    let e₁ : MappingPathFiber f x₀ ≃ₜ p.fiber x₀ := MappingPathFiber.endpointHomeomorph f x₀
    have e₀ := PathPullback.fiberHomotopyEquiv (α := γ.toContinuousMap) hp 0 1
    rw [show γ.toContinuousMap 0 = x₀ from γ.source, show γ.toContinuousMap 1 = b from γ.target]
      at e₀
    let e : ContinuousMap.HomotopyEquiv (MappingPathFiber f x₀) (p.fiber b) :=
      e₁.toHomotopyEquiv.trans e₀
    have h₀ : PathConnectedSpace (p.fiber b) := by
      have := e₁.surjective.pathConnectedSpace e₁.continuous
      exact e₀.pathConnectedSpace
    exact isIso_homPush_const (fun j hj =>
      have := hW j hj
      (bijective_absPull_of_homotopyEquiv (k := k) e j).1.subsingleton) i
  have h₂ : Function.Bijective (absPull (k := k) (MappingPathSpace.endpoint f) q) :=
    (isIso_homPush_iff _ q).1 h₁
  rw [← MappingPathSpace.endpoint_comp_incl f]
  exact bijective_absPull_comp (bijective_absPull_incl f q) h₂

/-- The constant path at `s₀` as a point of the homotopy fibre. -/
abbrev fibreBase (f : C(S, X)) (s₀ : S) : MappingPathFiber f (f s₀) :=
  ⟨(s₀, ContinuousMap.const I (f s₀)), rfl, rfl⟩

/-- The square in `X` of a loop in a homotopy fibre, read as a path of loops. -/
def fibreSquare (f : C(S, X)) (s₀ : S) (ω : Ω (MappingPathFiber f (f s₀)) (fibreBase f s₀))
    (u : I) : Ω X (f s₀) where
  toFun t := (ω t).1.2 u
  continuous_toFun := by fun_prop
  source' := by rw [ω.source]; rfl
  target' := by rw [ω.target]; rfl

/-- A path of loops, read as a loop of paths. -/
def fibreLoop (f : C(S, X)) (s₀ : S)
    (z : MappingPathFiber (f.loopMap (rfl : f s₀ = f s₀)) (Path.refl (f s₀))) :
    Ω (MappingPathFiber f (f s₀)) (fibreBase f s₀) where
  toFun t := ⟨(z.1.1 t, ⟨fun u => z.1.2 u t, by fun_prop⟩),
    (congrArg (fun l : Ω X (f s₀) => l t) z.2.1).trans (ContinuousMap.loopMap_apply f rfl _ t),
    congrArg (fun l : Ω X (f s₀) => l t) z.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((by fun_prop : Continuous fun t => z.1.1 t).prodMk
      (ContinuousMap.continuous_of_continuous_uncurry _ ?_)) _
    exact show Continuous fun q : I × I => z.1.2 q.2 q.1 by fun_prop
  source' := Subtype.ext (Prod.ext z.1.1.source (ContinuousMap.ext fun u => (z.1.2 u).source))
  target' := Subtype.ext (Prod.ext z.1.1.target (ContinuousMap.ext fun u => (z.1.2 u).target))

theorem continuous_fibreSquare (f : C(S, X)) (s₀ : S) :
    Continuous fun q : Ω (MappingPathFiber f (f s₀)) (fibreBase f s₀) × I =>
      fibreSquare f s₀ q.1 q.2 := by
  refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
  exact show Continuous fun q : (Ω (MappingPathFiber f (f s₀)) (fibreBase f s₀) × I) × I =>
    (q.1.1 q.2).1.2 q.1.2 by fun_prop

/-- The loop in `S` under a loop in the homotopy fibre. -/
def fibreUnder (f : C(S, X)) (s₀ : S) (ω : Ω (MappingPathFiber f (f s₀)) (fibreBase f s₀)) :
    Ω S s₀ where
  toFun t := (ω t).1.1
  continuous_toFun := by fun_prop
  source' := by rw [ω.source]
  target' := by rw [ω.target]

/-- A loop in a homotopy fibre, read as a point of the homotopy fibre of the loop map. -/
def fibreSquares (f : C(S, X)) (s₀ : S) (ω : Ω (MappingPathFiber f (f s₀)) (fibreBase f s₀)) :
    MappingPathFiber (f.loopMap (rfl : f s₀ = f s₀)) (Path.refl (f s₀)) :=
  ⟨(fibreUnder f s₀ ω, ⟨fun u => fibreSquare f s₀ ω u,
      (continuous_fibreSquare f s₀).comp (Continuous.prodMk_right ω)⟩),
    Path.ext (funext fun t =>
      (ω t).2.1.trans (ContinuousMap.loopMap_apply f rfl (fibreUnder f s₀ ω) t).symm),
    Path.ext (funext fun t => (ω t).2.2)⟩

/-- **The loop space of a homotopy fibre** is the homotopy fibre of the loop map: the points of both
spaces are the squares in `X` that lie over a loop of `S` on one side and are constant on the other
sides. -/
def loopFibreHomeo (f : C(S, X)) (s₀ : S) :
    Ω (MappingPathFiber f (f s₀)) (fibreBase f s₀) ≃ₜ
      MappingPathFiber (f.loopMap (rfl : f s₀ = f s₀)) (Path.refl (f s₀)) where
  toFun := fibreSquares f s₀
  invFun := fibreLoop f s₀
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine continuous_induced_rng.2 (Continuous.prodMk (continuous_induced_rng.2 ?_)
      (ContinuousMap.continuous_of_continuous_uncurry _ (continuous_fibreSquare f s₀)))
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact show Continuous fun q : Ω (MappingPathFiber f (f s₀)) (fibreBase f s₀) × I =>
      (q.1 q.2).1.1 by fun_prop
  continuous_invFun := by
    refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    refine Continuous.subtype_mk (Continuous.prodMk ?_
      (ContinuousMap.continuous_of_continuous_uncurry _ ?_)) _
    · exact show Continuous fun q :
        MappingPathFiber (f.loopMap (rfl : f s₀ = f s₀)) (Path.refl (f s₀)) × I =>
          q.1.1.1 q.2 by fun_prop
    · exact show Continuous fun q :
        (MappingPathFiber (f.loopMap (rfl : f s₀ = f s₀)) (Path.refl (f s₀)) × I) × I =>
          q.1.1.1.2 q.2 q.1.2 by fun_prop

end TopComb.FramedManifolds
