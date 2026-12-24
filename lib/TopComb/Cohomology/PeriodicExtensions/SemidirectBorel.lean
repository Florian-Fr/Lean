module

public import TopComb.Cohomology.PeriodicExtensions.CoverModel
public import TopComb.Cohomology.PeriodicExtensions.FreeQuotientComparison
public import TopComb.Cohomology.PeriodicExtensions.SemidirectQuotient
public import TopComb.Cohomology.BorelVectorBundle

/-!
# Borel cohomology of a semidirect product and of its normal factor

Let `G = N ⋊ Q` act on a space `X`, and let `Q` be finite of order prime to `p`. The restriction
`H*_G(X; 𝔽_p) → H*_N(X; 𝔽_p)` factors through the cohomology of `EG ×_N X`. The map
`EN ×_N X → EG ×_N X` is an isomorphism in cohomology, and `EG ×_N X → EG ×_G X` is a finite
covering with group `Q`. Both facts are recorded in `borelModel`, and in `baseModel` for the
classifying spaces. The projections to the classifying spaces are compatible with the actions of
`Q` (`act_pull_base`), so the restriction identifies `H*_G(X; 𝔽_p)` with the invariant classes in
`H*_N(X; 𝔽_p)`, compatibly with the module structures.

This is used for T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Exercise III.(4.45).3.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology SemidirectProduct

namespace TopComb.PeriodicExtensions

variable (p : ℕ) [Fact p.Prime] {N Q : Type} [Group N] [Group Q] {φ : Q →* MulAut N}

section Free

variable {W Z C B : Type} [TopologicalSpace W] [TopologicalSpace Z] [TopologicalSpace C]
  [TopologicalSpace B] [MulAction N W] [MulAction (N ⋊[φ] Q) Z] {w : W → C} {r : Z → B}
  (hw : IsQuotientCoveringMap w N) (hr : IsQuotientCoveringMap r (N ⋊[φ] Q))
  (f : EquivariantMap N W (Restrict φ Z))

/-- The projection `Z → Z/N` as a continuous map. -/
def orbProjection (φ : Q →* MulAut N) (Z : Type) [TopologicalSpace Z]
    [MulAction (N ⋊[φ] Q) Z] : C(Z, Orb φ Z) :=
  ⟨orbMk φ, continuous_quot_mk (X := Restrict φ Z)⟩

theorem freeCompare_factors : Function.FactorsThrough
    ((orbProjection φ Z).comp f.toContinuousMap) (⟨w, hw.continuous⟩ : C(W, C)) := by
  intro x y h
  obtain ⟨n, hn⟩ := hw.apply_eq_iff_mem_orbit.mp h
  exact (orbMk_eq_iff φ).mpr ⟨n, (f.map_smul' n y).symm.trans (congrArg f hn)⟩

/-- The map of quotients `C → Z/N` induced by an `N`-map `W → Z`. -/
def freeCompare : C(C, Orb φ Z) :=
  Topology.IsQuotientMap.lift (f := ⟨w, hw.continuous⟩) hw.toIsQuotientMap
    ((orbProjection φ Z).comp f.toContinuousMap) (freeCompare_factors hw f)

theorem freeCompare_apply (x : W) : freeCompare hw f (w x) = orbMk φ (Z := Z) (f x) :=
  DFunLike.congr_fun (Topology.IsQuotientMap.lift_comp (f := ⟨w, hw.continuous⟩)
    hw.toIsQuotientMap ((orbProjection φ Z).comp f.toContinuousMap)
      (freeCompare_factors hw f)) x

/-- The model of the restriction to `N` for free spaces: `Z` is a free `G`-space over `B`, `W` is
a free `N`-space over `C`, and `W → Z` is an `N`-map which is a weak homotopy equivalence. -/
def freeModel (hf : f.toContinuousMap.IsWeakHomotopyEquivalence) : CoverModel p Q C B where
  Orbits := Orb φ Z
  toBase := ⟨orbLift φ hr, (isQuotientCoveringMap_orbLift φ hr).continuous⟩
  cover := isQuotientCoveringMap_orbLift φ hr
  compare := freeCompare hw f
  bijective i := bijective_cohomology_quotients hw (isQuotientCoveringMap_orbMk φ hr) f hf
    (freeCompare hw f) (freeCompare_apply hw f) (ZMod p) i

theorem freeModel_compare (hf : f.toContinuousMap.IsWeakHomotopyEquivalence) (x : W) :
    (freeModel p hw hr f hf).compare (w x) = orbMk φ (Z := Z) (f x) := freeCompare_apply hw f x

theorem freeModel_map (hf : f.toContinuousMap.IsWeakHomotopyEquivalence) (x : W) :
    (freeModel p hw hr f hf).map (w x) = r (f x) :=
  congrArg (orbLift φ hr) (freeCompare_apply hw f x)

end Free

variable (φ)

section Base

/-- The `N`-map `EN → EG`. -/
def universalInl : EquivariantMap N (universalGSpace N) (Restrict φ (universalGSpace (N ⋊[φ] Q)))
    where
  toContinuousMap := (inl : N →* N ⋊[φ] Q).universalGSpaceMap
  map_smul' n e := (inl : N →* N ⋊[φ] Q).universalGSpaceMap_smul n e

/-- The restriction to `N` for the classifying spaces. -/
def baseModel : CoverModel p Q (classifyingSpace N) (classifyingSpace (N ⋊[φ] Q)) :=
  freeModel p (isQuotientCoveringMap_classifyingSpaceProj N)
    (isQuotientCoveringMap_classifyingSpaceProj (N ⋊[φ] Q)) (universalInl φ)
    (by
      have : ContractibleSpace (Restrict φ (universalGSpace (N ⋊[φ] Q))) :=
        inferInstanceAs (ContractibleSpace (universalGSpace (N ⋊[φ] Q)))
      exact ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace _)

theorem baseModel_map : (baseModel p φ).map = (inl : N →* N ⋊[φ] Q).classifyingSpaceMap := by
  ext z
  obtain ⟨e, rfl⟩ := classifyingSpaceProj_surjective N z
  exact (freeModel_map ..).trans ((inl : N →* N ⋊[φ] Q).classifyingSpaceMap_proj e).symm

end Base

section Borel

variable (X : Type) [TopologicalSpace X] [MulAction (N ⋊[φ] Q) X]
  [ContinuousConstSMul (N ⋊[φ] Q) X]

/-- The `N`-map `EN × X → EG × X`. -/
def totalInl : EquivariantMap N (universalGSpace N × Restrict φ X)
    (Restrict φ (universalGSpace (N ⋊[φ] Q) × X)) where
  toContinuousMap := ((inl : N →* N ⋊[φ] Q).universalGSpaceMap).prodMap (ContinuousMap.id X)
  map_smul' n z := Prod.ext ((inl : N →* N ⋊[φ] Q).universalGSpaceMap_smul n z.1) rfl

theorem isWeakHomotopyEquivalence_snd (E Y : Type) [TopologicalSpace E] [TopologicalSpace Y]
    [ContractibleSpace E] :
    (ContinuousMap.snd : C(E × Y, Y)).IsWeakHomotopyEquivalence :=
  ((ContinuousMap.HomotopyEquiv.prodContractible_toFun (X := Y) (Y := E)) ▸
    (ContinuousMap.HomotopyEquiv.prodContractible Y E).isWeakHomotopyEquivalence :
      (ContinuousMap.fst : C(Y × E, Y)).IsWeakHomotopyEquivalence).comp
    (Homeomorph.prodComm E Y).toHomotopyEquiv.isWeakHomotopyEquivalence

/-- The restriction `H*_G(X) → H*_N(X)` as the inclusion of the invariant classes. -/
def borelModel : CoverModel p Q (borelSpace N (Restrict φ X)) (borelSpace (N ⋊[φ] Q) X) :=
  freeModel p (isQuotientCoveringMap_borelMk N (Restrict φ X))
    (isQuotientCoveringMap_borelMk (N ⋊[φ] Q) X) (totalInl φ X)
    (ContinuousMap.IsWeakHomotopyEquivalence.of_postcomp
      (isWeakHomotopyEquivalence_snd (universalGSpace (N ⋊[φ] Q)) X)
      (isWeakHomotopyEquivalence_snd (universalGSpace N) X))

/-- The map `EN ×_N X → EG ×_G X` is the change of groups. -/
theorem borelModel_map_mk (e : universalGSpace N) (x : Restrict φ X) :
    (borelModel p φ X).map (borelMk N e x) =
      borelMk (N ⋊[φ] Q) (X := X) ((inl : N →* N ⋊[φ] Q).universalGSpaceMap e) x :=
  freeModel_map ..

/-- The projection `EG ×_N X → EG/N`. -/
def orbProj : C((borelModel p φ X).Orbits, (baseModel p φ).Orbits) :=
  ⟨Quotient.map (Prod.fst : universalGSpace (N ⋊[φ] Q) × X → universalGSpace (N ⋊[φ] Q)) (by
      rintro _ e ⟨n, rfl⟩
      exact ⟨n, rfl⟩), Continuous.quotient_map' continuous_fst _⟩

/-- The actions of `Q` on the cohomology of `BN` and of `X_N` are compatible. -/
theorem act_pull_base (g : Q) (i : ℕ) (u : BorelCyclicDegrees.H p (TopCat.of _) i) :
    (borelModel p φ X).act g i (pull p (borelBaseProj N (Restrict φ X)) i u) =
      pull p (borelBaseProj N (Restrict φ X)) i ((baseModel p φ).act g i u) := by
  obtain ⟨u, rfl⟩ := ((baseModel p φ).equiv i).surjective u
  have h : (orbProj p φ X).comp (borelModel p φ X).compare =
      (baseModel p φ).compare.comp (borelBaseProj N (Restrict φ X)) := by
    ext z
    obtain ⟨e, rfl⟩ := borelMk_surjective z
    exact (congrArg (orbProj p φ X) (freeModel_compare ..)).trans
      ((congrArg (baseModel p φ).compare (borelBaseProj_mk e.1 e.2)).trans
        (freeModel_compare ..)).symm
  have h' : (orbProj p φ X).comp ((borelModel p φ X).shift g) =
      ((baseModel p φ).shift g).comp (orbProj p φ X) := by
    ext z
    obtain ⟨e, rfl⟩ := orbMk_surjective φ z
    rfl
  have hc (v) : pull p (borelBaseProj N (Restrict φ X)) i ((baseModel p φ).equiv i v) =
      (borelModel p φ X).equiv i (pull p (orbProj p φ X) i v) := by
    rw [CoverModel.equiv_apply, CoverModel.equiv_apply, ← pull_comp, ← pull_comp, h]
  rw [hc, CoverModel.act_equiv, CoverModel.act_equiv, hc, ← pull_comp, ← pull_comp, h']

/-- The restriction is compatible with the projections to the classifying spaces. -/
theorem res_pull_base (i : ℕ) (u : BorelCyclicDegrees.H p (TopCat.of _) i) :
    (borelModel p φ X).res i (pull p (borelBaseProj (N ⋊[φ] Q) X) i u) =
      pull p (borelBaseProj N (Restrict φ X)) i ((baseModel p φ).res i u) := by
  rw [CoverModel.res, CoverModel.res, ← pull_comp, ← pull_comp]
  congr 2
  ext z
  obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
  exact ((congrArg (borelBaseProj (N ⋊[φ] Q) X) (borelModel_map_mk p φ X e x)).trans
    (borelBaseProj_mk _ _)).trans
      ((congrArg (baseModel p φ).map (borelBaseProj_mk e x)).trans (freeModel_map ..)).symm

end Borel

end TopComb.PeriodicExtensions
