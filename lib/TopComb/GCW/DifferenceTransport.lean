module

public import TopComb.GCW.ObstructionDifference
public import TopComb.GCW.SuspensionIso

/-!
# Transport of the homological difference cochain

If two homotopies on the n-skeleton agree below dimension n, their initial and
final pairs have the same difference cochain. The argument applies the invariance of
relative homology to the end inclusions of a cylinder of pairs. Only the endpoint maps
need to be equivariant for this identity.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology unitInterval

universe u

namespace TopComb.RelGCWComplex

variable (R : Type u) [CommRing R]

namespace PairDifference

variable {P Q : TopPair.{u}} {Y : Type u} [TopologicalSpace Y]

theorem condition (f g : P.fst ⟶ TopCat.of Y) (h : P.map ≫ f = P.map ≫ g) :
    SSet.chainComplexMap (TopPair.toSSetPair.obj P).hom (ModuleCat.of R R) ≫
      (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of R R) -
        SSet.chainComplexMap (TopCat.toSSet.map g) (ModuleCat.of R R)) = 0 := by
  erw [Preadditive.comp_sub, sub_eq_zero]
  exact (chainComplexMap_comp_chainComplexMap R P.map f).trans
    ((congrArg (fun a ↦ SSet.chainComplexMap (TopCat.toSSet.map a) (ModuleCat.of R R)) h).trans
      (chainComplexMap_comp_chainComplexMap R P.map g).symm)

/-- The singular chain map induced by a difference of maps agreeing on a subspace. -/
def chains (P : TopPair.{u}) (f g : P.fst ⟶ TopCat.of Y) (h : P.map ≫ f = P.map ≫ g) :
    P.singularChainComplex (ModuleCat.of R R) ⟶
      (TopCat.toSSet.obj (TopCat.of Y)).chainComplex (ModuleCat.of R R) :=
  (CokernelCofork.IsColimit.desc'
    ((TopPair.toSSetPair.obj P).isColimitCokernelCoforkChainComplex (ModuleCat.of R R))
    (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of R R) -
      SSet.chainComplexMap (TopCat.toSSet.map g) (ModuleCat.of R R)) (condition R f g h)).1

theorem π_chains (f g : P.fst ⟶ TopCat.of Y) (h : P.map ≫ f = P.map ≫ g) :
    P.singularChainComplexπ (ModuleCat.of R R) ≫ chains R P f g h =
      SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of R R) -
        SSet.chainComplexMap (TopCat.toSSet.map g) (ModuleCat.of R R) := by
  exact (CokernelCofork.IsColimit.desc'
    ((TopPair.toSSetPair.obj P).isColimitCokernelCoforkChainComplex (ModuleCat.of R R))
    (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of R R) -
      SSet.chainComplexMap (TopCat.toSSet.map g) (ModuleCat.of R R)) (condition R f g h)).2

theorem precomp (φ : P ⟶ Q) (f g : Q.fst ⟶ TopCat.of Y) (h : Q.map ≫ f = Q.map ≫ g)
    (a b : P.fst ⟶ TopCat.of Y) (e : P.map ≫ a = P.map ≫ b)
    (ha : TopPair.Hom.fst φ ≫ f = a) (hb : TopPair.Hom.fst φ ≫ g = b) :
    TopPair.singularChainComplexMap φ (ModuleCat.of R R) ≫ chains R Q f g h =
      chains R P a b e := by
  erw [← cancel_epi (P.singularChainComplexπ (ModuleCat.of R R)), ← Category.assoc,
    ← TopPair.singularChainComplexπ_pair_naturality, Category.assoc, π_chains, π_chains,
    Preadditive.comp_sub, chainComplexMap_comp_chainComplexMap,
    chainComplexMap_comp_chainComplexMap, ha, hb]
  rfl

theorem π_homology (f g : P.fst ⟶ TopCat.of Y) (h : P.map ≫ f = P.map ≫ g) (n : ℕ) :
    P.singularHomologyπ (ModuleCat.of R R) n ≫ HomologicalComplex.homologyMap
        (chains R P f g h) n =
      SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of R R) n -
        SSet.homologyMap (TopCat.toSSet.map g) (ModuleCat.of R R) n := by
  refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans ?_
  rw [π_chains]
  exact HomologicalComplex.homologyMap_sub _ _ n

theorem precomp_homology (φ : P ⟶ Q) (f g : Q.fst ⟶ TopCat.of Y) (h : Q.map ≫ f = Q.map ≫ g)
    (a b : P.fst ⟶ TopCat.of Y) (e : P.map ≫ a = P.map ≫ b)
    (ha : TopPair.Hom.fst φ ≫ f = a) (hb : TopPair.Hom.fst φ ≫ g = b) (n : ℕ) :
    TopPair.singularHomologyMap φ (ModuleCat.of R R) n ≫
        HomologicalComplex.homologyMap (chains R Q f g h) n =
      HomologicalComplex.homologyMap (chains R P a b e) n := by
  refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans ?_
  exact congrArg (HomologicalComplex.homologyMap · n) (precomp R φ f g h a b e ha hb)

end PairDifference

variable {G X : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {K : RelGCWComplex.{u, u} G C D} {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
  [ContinuousConstSMul G Y] {n : ℕ}
  {a b c d : SkeletonGMap K (Y := Y) n}

/-- Additivity when all three maps agree on the lower skeleton. -/
theorem differenceCochain_add (hab : a.EqOnBelow b) (hbc : b.EqOnBelow c)
    (hac : a.EqOnBelow c) :
    K.differenceCochain R a b hab + K.differenceCochain R b c hbc =
      K.differenceCochain R a c hac := by
  let := K.toRelCWComplex
  have h : K.diffRelChains R a b hab + K.diffRelChains R b c hbc =
      K.diffRelChains R a c hac := by
    rw [← cancel_epi ((TauCeti.skeletonPair C n).singularChainComplexπ (ModuleCat.of R R)),
      Preadditive.comp_add, singularChainComplexπ_diffRelChains,
      singularChainComplexπ_diffRelChains, singularChainComplexπ_diffRelChains]
    unfold diffChains
    exact sub_add_sub_cancel _ _ _
  refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _ ?_)
  exact congrArg ModuleCat.Hom.hom ((HomologicalComplex.homologyMap_add _ _ n).symm.trans
    (congrArg (HomologicalComplex.homologyMap · n) h))

namespace SkeletonGMap

/-- The product pair `(I × Xₙ, I × Xₙ₋₁)`. -/
abbrev tube (K : RelGCWComplex.{u, u} G C D) (n : ℕ) : TopPair.{u} :=
  TopPair.ofSubset (X := TopCat.of (I × K.skeletonLT (n + 1)))
    {z | (z.2 : X) ∈ K.skeletonLT n}

/-- The end inclusions of the product pair. -/
def tubeEnd (K : RelGCWComplex.{u, u} G C D) (n : ℕ) (t : I) :
    letI := K.toRelCWComplex
    TauCeti.skeletonPair C n ⟶ tube K n :=
  letI := K.toRelCWComplex
  TopPair.ofHom (TopCat.ofHom ⟨fun x ↦ (t, ⟨x.1, (K.mem_skeletonLT_toRelCWComplex).1 x.2⟩),
      by fun_prop⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨(t, ⟨x.1, K.skeletonLT_subset_succ n
      ((K.mem_skeletonLT_toRelCWComplex).1 x.2)⟩),
      (K.mem_skeletonLT_toRelCWComplex).1 x.2⟩, by fun_prop⟩) rfl

def tubeHomotopy (K : RelGCWComplex.{u, u} G C D) (n : ℕ) :
    letI := K.toRelCWComplex
    TopPair.Homotopy (tubeEnd K n 0) (tubeEnd K n 1) :=
  letI := K.toRelCWComplex
  { fst := {
      toFun := fun z ↦ (z.1, ⟨z.2.1, (K.mem_skeletonLT_toRelCWComplex).1 z.2.2⟩)
      continuous_toFun := by fun_prop
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl }
    snd := {
      toFun := fun z ↦ ⟨(z.1, ⟨z.2.1, K.skeletonLT_subset_succ n
        ((K.mem_skeletonLT_toRelCWComplex).1 z.2.2)⟩),
        (K.mem_skeletonLT_toRelCWComplex).1 z.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl }
    w := rfl }

end SkeletonGMap

open SkeletonGMap PairDifference

/-- The difference is invariant under simultaneous homotopies agreeing on `Xₙ₋₁`. -/
theorem differenceCochain_transport (hab : a.EqOnBelow b) (hcd : c.EqOnBelow d)
    (F : a.toFun.Homotopy c.toFun) (H : b.toFun.Homotopy d.toFun)
    (h : ∀ (t : I) x (hx : x ∈ K.skeletonLT n),
      F (t, ⟨x, K.skeletonLT_subset_succ n hx⟩) = H (t, ⟨x, K.skeletonLT_subset_succ n hx⟩)) :
    K.differenceCochain R a b hab = K.differenceCochain R c d hcd := by
  let := K.toRelCWComplex
  let f : (tube K n).fst ⟶ TopCat.of Y := TopCat.ofHom F.toContinuousMap
  let g : (tube K n).fst ⟶ TopCat.of Y := TopCat.ofHom H.toContinuousMap
  have e : (tube K n).map ≫ f = (tube K n).map ≫ g := by
    ext z
    exact h z.1.1 _ z.2
  have e₀ := precomp_homology R (tubeEnd K n 0) f g e a.top b.top
    (map_comp_top_eq hab) (by ext x; exact F.map_zero_left _) (by ext x; exact H.map_zero_left _) n
  have e₁ := precomp_homology R (tubeEnd K n 1) f g e c.top d.top
    (map_comp_top_eq hcd) (by ext x; exact F.map_one_left _) (by ext x; exact H.map_one_left _) n
  rw [(tubeHomotopy K n).congr_singularHomologyMap] at e₀
  exact Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _
    (congrArg ModuleCat.Hom.hom (e₀.symm.trans e₁)))

end TopComb.RelGCWComplex
