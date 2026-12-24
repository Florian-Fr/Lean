module

public import TopComb.Mackey.OrdinaryTheory.CompactSupports
public import TopComb.Mackey.OrdinaryTheory.ConvexCovers
public import TopComb.Mackey.OrdinaryTheory.ProductClass

/-!
# Products of `G`-complexes with representations and representation spheres

Let `G` be a finite group, `V` a finite-dimensional real representation of `G`, and `(X, A)` a
relative `G`-complex. The comparison `C_*(Z; M) → C_*(Z/G; K)`, `M(S) = Abb(S/G, K)`, of Bredon
homology with the homology of the orbit space is a quasi-isomorphism for the pairs
`(X × V, A × V)`, `(X × V₀, A × V₀)`, `V₀ = V ∖ 0`, and for `(X × V, X × V₀)`. This is used in
T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (9.14), p. 167, where these pairs are
`G`-complexes again.

* `quasiIso_orbitComparison_of_retract`: retracts;
* `PuncturedRep V`: the `G`-space `V ∖ 0`; `quasiIso_orbitComparison_prodSpace_punctured`,
  `quasiIso_orbitComparison_prodSpace_rep`: the products with `V ∖ 0` and with `V`;
* `GSpacePair.thomPair V P`: the pair `(X × V, X × V₀)`; `quasiIso_orbitComparison_thomPair`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set MulAction

namespace TopComb

universe u

variable {G : Type u} [Group G]

/-- The nonzero vectors of a representation. -/
def PuncturedRep (V : Type u) [Zero V] : Type u :=
  {v : V // v ≠ 0}

namespace PuncturedRep

variable {V : Type u} [NormedAddCommGroup V] [DistribMulAction G V]

instance : TopologicalSpace (PuncturedRep V) :=
  instTopologicalSpaceSubtype

instance : MulAction G (PuncturedRep V) where
  smul g v := ⟨g • v.1, fun h => v.2 ((smul_eq_zero_iff_eq g).1 h)⟩
  one_smul v := Subtype.ext (one_smul G v.1)
  mul_smul g h v := Subtype.ext (mul_smul g h v.1)

instance [ContinuousConstSMul G V] : ContinuousConstSMul G (PuncturedRep V) where
  continuous_const_smul g :=
    ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _

theorem continuous_val : Continuous (Subtype.val : PuncturedRep V → V) :=
  continuous_subtype_val

theorem coe_smul (g : G) (v : PuncturedRep V) : (g • v).1 = g • v.1 :=
  rfl

theorem continuous_prodMk {X : Type u} [TopologicalSpace X] :
    Continuous fun x : X × PuncturedRep V => (⟨(x.1, x.2.1), x.2.2⟩ : {y : X × V // y.2 ≠ 0}) :=
  (continuous_fst.prodMk (continuous_val.comp continuous_snd)).subtype_mk _

theorem continuous_prodFst {X : Type u} [TopologicalSpace X] :
    Continuous fun x : {y : X × V // y.2 ≠ 0} => ((x.1.1, ⟨x.1.2, x.2⟩) : X × PuncturedRep V) :=
  (continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_induced_rng.2 (continuous_snd.comp continuous_subtype_val))

end PuncturedRep

namespace GSpacePair

variable (V : Type u) [NormedAddCommGroup V] [DistribMulAction G V] [ContinuousConstSMul G V]

/-- The pair `(X × V, X × (V ∖ 0))` for a `G`-space `X` and a representation `V`. -/
def thomPair (P : GSpacePair G) : GSpacePair G where
  carrier := P.carrier × V
  sub := {x | x.2 ≠ 0}
  smul_mem g _ hx := fun h => hx ((smul_eq_zero_iff_eq g).1 h)

variable {V} {P Q : GSpacePair G}

/-- The map `(X × V, X × V₀) → (Y × V, Y × V₀)` induced by a `G`-map `X → Y`. -/
def thomPairMap (f : P ⟶ Q) : thomPair V P ⟶ thomPair V Q :=
  ⟨⟨fun x => (f.toMap x.1, x.2), by fun_prop⟩, fun g x => Prod.ext (f.map_smul g x.1) rfl,
    fun hx => hx⟩

variable (V P) in
/-- The projection `X × V → X`. -/
def thomPairProj : (absSpace G).obj (thomPair V P) ⟶ (absSpace G).obj P :=
  ⟨⟨Prod.fst, continuous_fst⟩, fun _ _ => rfl, fun h => h.elim⟩

end GSpacePair

open GSpacePair

variable [Finite G] (K : Type u) [AddCommGroup K]

/-- Retracts of pairs with `C_*(X, A; M) ≃ C_*(X/G, A/G; K)` have this property. -/
theorem quasiIso_orbitComparison_of_retract {P Q : GSpacePair G} (i : P ⟶ Q) (r : Q ⟶ P)
    (h : i ≫ r = 𝟙 P) (hQ : QuasiIso ((orbitComparison G K).app Q)) :
    QuasiIso ((orbitComparison G K).app P) := by
  have h1 (F : GSpacePair G ⥤ ChainComplex (ModuleCat.{u + 1} ℤ) ℕ) :
      F.map i ≫ F.map r = 𝟙 (F.obj P) := by
    rw [← F.map_comp, h, F.map_id]
  exact quasiIso_of_retractArrow (f' := (orbitComparison G K).app Q)
    { i := Arrow.homMk ((MackeyFunctor.orbitFunctions G K).bredonChains.map i)
        ((orbitSingularChainsUp G K).map i) ((orbitComparison G K).naturality i)
      r := Arrow.homMk ((MackeyFunctor.orbitFunctions G K).bredonChains.map r)
        ((orbitSingularChainsUp G K).map r) ((orbitComparison G K).naturality r)
      retract := Arrow.hom_ext _ _ (h1 (MackeyFunctor.orbitFunctions G K).bredonChains)
        (h1 (orbitSingularChainsUp G K)) }

section Products

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousConstSMul G V]

/-- The comparison for the product of a discrete `G`-space with `V ∖ 0`. -/
theorem quasiIso_orbitComparison_discrete_prod_punctured (Y : GSpacePair G)
    [DiscreteTopology Y.carrier] (hY : Y.sub = ∅) :
    QuasiIso ((orbitComparison G K).app (prodSpace (PuncturedRep V) Y)) := by
  have h𝒬 := excisiveClass_orbitComparison (G := G) K
  have h0 (g : G) (x : V) (hx : x ∈ ({0}ᶜ : Set V)) : g • x ∈ ({0}ᶜ : Set V) :=
    fun h => hx ((smul_eq_zero_iff_eq g).1 h)
  have key := (h𝒬.productWith Y.carrier).punctured (V := V) (fun P hP hP0 => by
      have : DiscreteTopology (prodSpace Y.carrier P).carrier :=
        inferInstanceAs (DiscreteTopology (P.carrier × Y.carrier))
      exact quasiIso_orbitComparison_of_discrete K _)
    (fun i r h hQ => quasiIso_orbitComparison_of_retract K (prodSpaceMap _ i) (prodSpaceMap _ r)
      (hom_ext fun x => Prod.ext (congrArg (fun f => Hom.toMap f x.1) h) rfl) hQ) h0
  refine (h𝒬.iff_of_iso ?_).1 key
  exact
    { hom := ⟨⟨fun x => (x.2, x.1), continuous_snd.prodMk continuous_fst⟩, fun _ _ => rfl,
        fun hx => False.elim hx⟩
      inv := ⟨⟨fun x => (x.2, x.1), continuous_snd.prodMk continuous_fst⟩, fun _ _ => rfl,
        fun hx => by
          have hx : _ ∈ Y.sub := hx
          rw [hY] at hx
          exact hx.elim⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }

variable [TopologicalSpace G] [DiscreteTopology G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {C D : Set X} (L : RelGCWComplex G C D)

/-- The comparison for the product of a relative `G`-complex with a `G`-space `Z`, if it holds for
the products of the discrete `G`-spaces with `Z`. -/
theorem quasiIso_orbitComparison_prodSpace (Z : Type u) [TopologicalSpace Z] [MulAction G Z]
    [ContinuousConstSMul G Z] (hZ : ∀ (Y : GSpacePair G) [DiscreteTopology Y.carrier], Y.sub = ∅ →
      QuasiIso ((orbitComparison G K).app (prodSpace Z Y))) :
    QuasiIso ((orbitComparison G K).app (prodSpace Z L.spacePair)) := by
  refine quasiIso_orbitComparison_of_exhaustion K (fun N => prodSpaceMap Z (L.skeletonPairIncl N))
    (fun N => (L.isEmbedding_skeletonPairIncl N).prodMap Topology.IsEmbedding.id) (fun _ _ h => h)
    (fun S hS => ?_) fun N => ?_
  · obtain ⟨N₀, hN₀⟩ := L.exists_subset_range_skeletonPairIncl (hS.image continuous_fst)
    refine ⟨N₀, fun N hN x hx => ?_⟩
    obtain ⟨y, hy⟩ := hN₀ N hN ⟨x, hx, rfl⟩
    exact ⟨(y, x.2), Prod.ext hy rfl⟩
  · refine ((excisiveClass_orbitComparison K).productWith Z).skeletonLT (MonoidHom.id G)
      (fun _ _ => rfl) L N (fun g _ hx => L.smul_mem_skeletonLT g hx)
      (fun g _ hx => L.smul_mem_base g hx) fun n _ => ?_
    have (j : (L.cells n).ι) : DiscreteTopology (G ⧸ (L.cells n).isotropy j) :=
      QuotientGroup.discreteTopology (isOpen_discrete _)
    have : DiscreteTopology (CellPairs.labelsPair (L.cells n) (MonoidHom.id G)).carrier :=
      inferInstanceAs (DiscreteTopology ↥(univ : Set (CellPairs.Labels (L.cells n))))
    exact hZ _ (eq_empty_of_forall_notMem fun _ h => h)

/-- **The comparison for `(X × V₀, A × V₀)`**, `V₀ = V ∖ 0`, for a relative `G`-complex `(X, A)`. -/
theorem quasiIso_orbitComparison_prodSpace_punctured :
    QuasiIso ((orbitComparison G K).app (prodSpace (PuncturedRep V) L.spacePair)) :=
  quasiIso_orbitComparison_prodSpace K L _ fun Y _ hY =>
    quasiIso_orbitComparison_discrete_prod_punctured K Y hY

omit [FiniteDimensional ℝ V] [TopologicalSpace G] [DiscreteTopology G] in
/-- The comparison for `(X × V, A × V)`, if it holds for `(X, A)`. -/
theorem quasiIso_orbitComparison_prodSpace_rep (P : GSpacePair G)
    (hP : QuasiIso ((orbitComparison G K).app P)) :
    QuasiIso ((orbitComparison G K).app (prodSpace V P)) := by
  let i : P ⟶ prodSpace V P :=
    ⟨⟨fun x => (x, 0), by fun_prop⟩, fun g x => Prod.ext rfl (smul_zero g).symm, fun hx => hx⟩
  let p : prodSpace V P ⟶ P := ⟨⟨Prod.fst, continuous_fst⟩, fun _ _ => rfl, fun hx => hx⟩
  refine (excisiveClass_orbitComparison K).homotopy i p (.of_eq rfl) ?_ hP
  refine ⟨⟨⟨fun x => (x.1.1, (x.2 : ℝ) • x.1.2), ?_⟩, fun g x => ?_, fun hx => hx⟩, ?_, ?_⟩
  · exact (continuous_fst.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_snd).smul (continuous_snd.comp continuous_fst))
  · exact Prod.ext rfl (smul_comm g (x.2 : ℝ) x.1.2).symm
  · exact hom_ext fun x => Prod.ext rfl (zero_smul ℝ x.2)
  · exact hom_ext fun x => Prod.ext rfl (one_smul ℝ x.2)

/-- **The comparison for `(X × V, X × V₀)`** for a `G`-complex `X`. -/
theorem quasiIso_orbitComparison_thomPair {C : Set X} (L : RelGCWComplex G C ∅) :
    QuasiIso ((orbitComparison G K).app (thomPair V L.spacePair)) := by
  have h𝒬 := excisiveClass_orbitComparison (G := G) K
  have he : L.spacePair.sub = ∅ := eq_empty_of_forall_notMem fun _ h => h
  refine h𝒬.pair _ ((h𝒬.iff_of_iso ?_).1
    (quasiIso_orbitComparison_prodSpace_punctured (V := V) K L))
    ((h𝒬.iff_of_iso ?_).1 (quasiIso_orbitComparison_prodSpace_rep (V := V) K _
      (quasiIso_orbitComparison L K)))
  · exact
      { hom := ⟨⟨fun x => ⟨(x.1, x.2.1), x.2.2⟩, PuncturedRep.continuous_prodMk⟩, fun _ _ => rfl,
          fun hx => False.elim hx⟩
        inv := ⟨⟨fun x => (x.1.1, ⟨x.1.2, x.2⟩), PuncturedRep.continuous_prodFst⟩, fun _ _ => rfl,
          fun hx => False.elim hx⟩
        hom_inv_id := rfl
        inv_hom_id := rfl }
  · exact
      { hom := ⟨⟨fun x => x, continuous_id⟩, fun _ _ => rfl, fun hx => False.elim hx⟩
        inv := ⟨⟨fun x => x, continuous_id⟩, fun _ _ => rfl, fun hx => False.elim hx⟩
        hom_inv_id := rfl
        inv_hom_id := rfl }

end Products

end TopComb
