module

public import TopComb.Mackey.OrdinaryTheory.ChainTheories

/-!
# Bredon homology with coefficients in a covariant coefficient system

Let `G` be a finite group and `N` a covariant functor from the transitive `G`-sets to abelian
groups. The homology groups of the chain complexes

`C_*(Hom_G(?, X), Hom_G(?, A)) ⊗ N(?)`,

where the tensor product is formed over the category of transitive `G`-sets, are an ordinary
equivariant homology theory `CoefficientSystem.homologyTheory N`, with the coefficient system `N`
(`CoefficientHom.bijective_unit`). For the covariant part of a Mackey functor this is T. tom Dieck,
*Transformation Groups*, de Gruyter 1987, II (9.4).

* `CoefficientSystem.gen`: the elements `α ⊗ m` for `α : S → Map(Δⁿ, X)` and `m ∈ N(S)`;
  `CoefficientSystem.chainLift`: homomorphisms with prescribed values on these elements.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite

namespace TopComb

universe u w

variable {G : Type u} [Group G]

open GSpacePair

namespace CoefficientSystem

variable (N : OrbitSets G ⥤ ModuleCat.{w} ℤ)

/-- The chain complex `C_*(Hom_G(?, X), Hom_G(?, A)) ⊗ N(?)` over the transitive `G`-sets. -/
def chains : GSpacePair G ⥤ ChainComplex (ModuleCat.{max (u + 1) w} ℤ) ℕ :=
  orbitSystem G ⋙ (functorTensor N).mapHomologicalComplex _

variable [Finite G]

theorem isIso_homology_map {P Q : GSpacePair G} (h : P ⟶ Q) (hh : ∀ (S : OrbitSets G) (n : ℕ),
    IsIso (TopPair.singularHomologyMap (fixedPairMap (𝟙 S.obj) h) TopPair.intCoeff.{u} n)) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap ((chains N).map h) n) := by
  obtain ⟨e, he⟩ := MackeyFunctor.homotopyEquivalences_orbitSystem_map h hh
  have h2 : (chains N).map h = ((functorTensor N).mapHomotopyEquiv e).hom :=
    congrArg ((functorTensor N).mapHomologicalComplex _).map he.symm
  rw [h2]
  exact isIso_homologyMap_hom _ n

/-- The chain complexes with coefficients in `N` form a homological functor. -/
theorem homologicalFunctor_chains : HomologicalFunctor (chains N) where
  comp_zero P := by
    have h := congrArg ((functorTensor N).mapHomologicalComplex _).map (orbitSystem_incl_toPair P)
    rw [Functor.map_comp, Functor.map_zero] at h
    exact h
  shortExact P := HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
    ((orbitSystemSplitting P n).map (functorTensor N)).shortExact
  homotopy {P Q f₀ f₁} H n := by
    obtain ⟨F, rfl, rfl⟩ := H
    exact map_comp_eq_of_isIso (chains N ⋙ HomologicalComplex.homologyFunctor _ _ n)
      P.cylinderProj (P.cylinderIncl_proj 0) (P.cylinderIncl_proj 1)
      (isIso_homology_map N P.cylinderProj
        (fun S => MackeyFunctor.isIso_fixedPairMap_cylinderProj P S.obj) n) F
  excision P A hA h := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact isIso_homology_map N _ (MackeyFunctor.isIso_fixedPairMap_exciseIncl P A hA h) n

/-- **The equivariant homology theory with coefficients in `N`.** -/
def homologyTheory : EquivariantHomologyTheory.{u, max (u + 1) w} G :=
  EquivariantHomologyTheory.ofChains (homologicalFunctor_chains N)

omit [Finite G] in
theorem exactAt_chains_discrete (P : GSpacePair G) [DiscreteTopology P.carrier] (n : ℕ) :
    ((chains N).obj P).ExactAt (n + 1) := by
  refine exactAt_of_isIso ((chains N).obj P) (i := n + 2) (j := n + 1) (k := n) rfl rfl ?_
  by_cases hn : Even n
  · left
    have := isIso_bredonSystem_d P (n := n + 1) (by simpa [Nat.even_add_one] using hn)
    exact Functor.map_isIso (((Functor.whiskeringLeft _ _ _).obj (orbitInclusion G).op) ⋙
      functorTensor N) (((bredonSystem G).obj P).d _ _)
  · right
    have := isIso_bredonSystem_d P hn
    exact Functor.map_isIso (((Functor.whiskeringLeft _ _ _).obj (orbitInclusion G).op) ⋙
      functorTensor N) (((bredonSystem G).obj P).d _ _)

/-- The homology theory with coefficients in `N` is ordinary. -/
theorem isOrdinary_homologyTheory : (homologyTheory N).IsOrdinary
  | Int.ofNat 0, _, hq => absurd rfl hq
  | Int.ofNat (n + 1), H, _ => ModuleCat.subsingleton_of_isZero
      (exactAt_chains_discrete N (discrete (G ⧸ H)) n).isZero_homology
  | Int.negSucc _, _, _ => subsingleton_punit

end CoefficientSystem

namespace CoefficientSystem

variable (N : OrbitSets G ⥤ ModuleCat.{w} ℤ) {P Q : GSpacePair G} {n : ℕ}

variable (P n) in
/-- The element `α ⊗ m` of `C_n(X, A; N)` for a `G`-map `α` from `S` to the singular `n`-simplices
of `X` and `m ∈ N(S)`. -/
def gen (S : OrbitSets G) (α : S.obj.V →[G] P.Simplex n) : N.obj S →+ ((chains N).obj P).X n :=
  FunctorTensor.mk (((orbitSystem G).obj P).X n) N S (bredonGen P n S.obj α)

theorem gen_eq_zero {S : OrbitSets G} {α : S.obj.V →[G] P.Simplex n}
    (h : ∀ s, α s ∈ P.simplexSub n) (m : N.obj S) : gen N P n S α m = 0 := by
  rw [gen, bredonGen_eq_zero h]
  exact DFunLike.congr_fun (map_zero (FunctorTensor.mk (((orbitSystem G).obj P).X n) N S)) m

theorem gen_map {S T : OrbitSets G} (f : S ⟶ T) (α : T.obj.V →[G] P.Simplex n) (m : N.obj S) :
    gen N P n S (α.comp (BurnsideCat.toHom f.hom)) m = gen N P n T α (N.map f m) := by
  refine Eq.trans ?_ (FunctorTensor.mk_balanced (((orbitSystem G).obj P).X n) N f
    (bredonGen P n T.obj α) m)
  exact congrArg (fun z => FunctorTensor.mk (((orbitSystem G).obj P).X n) N S z m)
    (bredonGen_map f.hom α).symm

theorem map_gen (h : P ⟶ Q) (S : OrbitSets G) (α : S.obj.V →[G] P.Simplex n) (m : N.obj S) :
    ((chains N).map h).f n (gen N P n S α m) = gen N Q n S ((simplexMap h n).comp α) m := by
  refine (FunctorTensor.mapLeft_mk (((orbitSystem G).map h).f n) S (bredonGen P n S.obj α)
    m).trans ?_
  exact congrArg (fun z => FunctorTensor.mk (((orbitSystem G).obj Q).X n) N S z m)
    (bredonGen_mapPair h α)

theorem d_gen (S : OrbitSets G) (α : S.obj.V →[G] P.Simplex (n + 1)) (m : N.obj S) :
    ((chains N).obj P).d (n + 1) n (gen N P (n + 1) S α m) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • gen N P n S ((P.face n i).comp α) m := by
  refine (FunctorTensor.mapLeft_mk (((orbitSystem G).obj P).d (n + 1) n) S
    (bredonGen P (n + 1) S.obj α) m).trans ?_
  refine (congrArg (fun z => FunctorTensor.mk (((orbitSystem G).obj P).X n) N S z m)
    (bredonGen_d α)).trans ?_
  let φ : (((bredonSystem G).obj P).X n).obj (op S.obj) →+ ((chains N).obj P).X n :=
    (FunctorTensor.mk (((orbitSystem G).obj P).X n) N S).flip m
  refine (map_sum φ _ _).trans (Finset.sum_congr rfl fun i _ => map_zsmul φ _ _)

variable {N} {B : Type*} [AddCommGroup B]

theorem chain_hom_ext {φ ψ : ((chains N).obj P).X n →+ B}
    (h : ∀ S α m, φ (gen N P n S α m) = ψ (gen N P n S α m)) : φ = ψ := by
  refine FunctorTensor.hom_ext fun S x m => ?_
  refine DFunLike.congr_fun (f := φ.comp ((FunctorTensor.mk (((orbitSystem G).obj P).X n) N
    S).flip m)) (g := ψ.comp ((FunctorTensor.mk (((orbitSystem G).obj P).X n) N S).flip m))
    (bredon_hom_ext (P := P) (n := n) (S := S.obj) fun α => h S α m) x

/-- Induction over the chains: a subgroup which contains the elements `α ⊗ m` is everything. -/
theorem chain_induction {p : ((chains N).obj P).X n → Prop} (h0 : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y)) (hneg : ∀ x, p x → p (-x))
    (hgen : ∀ S α m, p (gen N P n S α m)) (x) : p x := by
  let H : AddSubgroup (((chains N).obj P).X n) :=
    { carrier := {x | p x}
      zero_mem' := h0
      add_mem' := fun {x y} => hadd x y
      neg_mem' := fun {x} => hneg x }
  have h : QuotientAddGroup.mk' H = 0 := chain_hom_ext fun S α m =>
    (QuotientAddGroup.eq_zero_iff _).2 (hgen S α m)
  exact (QuotientAddGroup.eq_zero_iff (N := H) x).1 (DFunLike.congr_fun h x)

variable (φ : ∀ S : OrbitSets G, (S.obj.V →[G] P.Simplex n) → N.obj S →+ B)
  (hφ : ∀ S α, (∀ s, α s ∈ P.simplexSub n) → φ S α = 0)
  (hn : ∀ {S T : OrbitSets G} (f : S ⟶ T) (α : T.obj.V →[G] P.Simplex n) (m : N.obj S),
    φ S (α.comp (BurnsideCat.toHom f.hom)) m = φ T α (N.map f m))

include hn in
theorem chainLift_balanced {S T : OrbitSets G} (f : S ⟶ T)
    (x : (((bredonSystem G).obj P).X n).obj (op T.obj)) (m : N.obj S) :
    bredonLift (P := P) (n := n) (S := S.obj) (φ S) (hφ S)
      ((((bredonSystem G).obj P).X n).map f.hom.op x) m =
      bredonLift (P := P) (n := n) (S := T.obj) (φ T) (hφ T) x (N.map f m) := by
  refine DFunLike.congr_fun (f := ((bredonLift (P := P) (n := n) (S := S.obj) (φ S) (hφ S)).flip
      m).comp ((((bredonSystem G).obj P).X n).map f.hom.op).hom.toAddMonoidHom)
    (g := (bredonLift (P := P) (n := n) (S := T.obj) (φ T) (hφ T)).flip (N.map f m))
    (bredon_hom_ext (P := P) (n := n) (S := T.obj) fun α => ?_) x
  refine (congrArg (fun z => bredonLift (P := P) (n := n) (S := S.obj) (φ S) (hφ S) z m)
    (bredonGen_map f.hom α)).trans ?_
  refine (DFunLike.congr_fun (bredonLift_gen (φ S) (hφ S) _) m).trans ((hn f α m).trans ?_)
  exact (DFunLike.congr_fun (bredonLift_gen (φ T) (hφ T) α) (N.map f m)).symm

/-- **The universal property of the chains with coefficients in `N`**: the homomorphism with
prescribed values on the elements `α ⊗ m`. -/
def chainLift : ((chains N).obj P).X n →+ B :=
  FunctorTensor.lift (A := ((orbitSystem G).obj P).X n) (B := N)
    (fun S => bredonLift (φ S) (hφ S)) fun f x m => chainLift_balanced φ hφ hn f x m

theorem chainLift_gen (S : OrbitSets G) (α : S.obj.V →[G] P.Simplex n) (m : N.obj S) :
    chainLift φ hφ hn (gen N P n S α m) = φ S α m :=
  (FunctorTensor.lift_mk (A := ((orbitSystem G).obj P).X n) (B := N)
    (fun S => bredonLift (φ S) (hφ S)) (fun f x m => chainLift_balanced φ hφ hn f x m) S _ m).trans
    (DFunLike.congr_fun (bredonLift_gen (φ S) (hφ S) α) m)

end CoefficientSystem

end TopComb
