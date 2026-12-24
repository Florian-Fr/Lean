module

public import TopComb.Mackey.OrdinaryTheory.OrbitCohomology
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Cohomology of orbit spaces if the order of the group is invertible

If the order of the finite group `G` acts invertibly on the abelian group `K`, then the Mackey
functors `S ↦ Hom(Abb(S/G, ℤ), K)` and `S ↦ Abb(S/G, K)` of T. tom Dieck, *Transformation Groups*,
de Gruyter 1987, II (9.8), are isomorphic, and the cohomological form of II (9.9) reads
`H^n(X/G, A/G; K) ≅ H^n(X, A; M)` with `M(S) = Abb(S/G, K)`.

* `weightedFunction K S`: the homomorphism `φ ↦ (C ↦ |C| φ(1_C))`, natural for `f^*`
  (`weightedFunction_pull`) and bijective if `|G|` is invertible (`bijective_weightedFunction`);
* `bredonCohomologyWeighted`: the induced homomorphism of Bredon cohomology;
* `orbitCohomologyHomWeighted`, `bijective_orbitCohomologyHomWeighted`: the resulting isomorphism
  for relative `G`-complexes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite HomologicalComplex TopPair

open scoped Classical

namespace TopComb

universe u

attribute [local instance] FintypeCat.fintype

variable {G : Type u} [Group G]

open GSpacePair

/-- The push-forward of the function which is `1` on one orbit and `0` on the others. -/
theorem OrbitFunction.push_single {S T : Type u} [MulAction G S] [MulAction G T]
    [Fintype S] (f : S →[G] T) (C : orbitRel.Quotient G S) :
    OrbitFunction.push IntLift f (Pi.single C 1) = Pi.single (OrbitFunction.map f C) 1 := by
  funext D
  rw [OrbitFunction.push_apply]
  by_cases h : OrbitFunction.map f C = D
  · subst h
    rw [Finset.sum_eq_single C, Pi.single_eq_same, Pi.single_eq_same]
    · exact fun C' _ h => Pi.single_eq_of_ne h _
    · exact fun h => (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)).elim
  · rw [Pi.single_eq_of_ne (Ne.symm h)]
    refine Finset.sum_eq_zero fun C' hC' => Pi.single_eq_of_ne ?_ _
    rintro rfl
    exact h (Finset.mem_filter.1 hC').2

/-- The number of points of an orbit divides the order of the group. -/
theorem OrbitFunction.card_dvd {S : Type u} [MulAction G S] [Fintype S]
    (C : orbitRel.Quotient G S) : OrbitFunction.card C ∣ Nat.card G := by
  have h : OrbitFunction.card C = Nat.card (orbit G C.out) := by
    rw [OrbitFunction.card, ← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun s => ?_)
    rw [Finset.mem_filter]
    refine ⟨fun h => ?_, fun h => ⟨Finset.mem_univ _, ?_⟩⟩
    · exact Quotient.exact (h.2.trans (Quotient.out_eq C).symm)
    · exact (Quotient.sound h).trans (Quotient.out_eq C)
  rw [h, Nat.card_congr (orbitEquivQuotientStabilizer G C.out)]
  exact Subgroup.card_quotient_dvd_card _

variable [Finite G] (K : Type u) [AddCommGroup K]

/-- The Mackey functor `S ↦ Abb(S/G, ℤ)`. -/
local notation "𝐙" => MackeyFunctor.orbitFunctions G IntLift

/-- The function on orbits `C ↦ |C| φ(1_C)` of a homomorphism `φ : Abb(S/G, ℤ) → K`. -/
def weightedFunction (S : Action FintypeCat.{u} G) :
    (((𝐙).homCoefficients K).obj S) →+ (MackeyFunctor.orbitFunctions G K).obj S where
  toFun φ C := OrbitFunction.card C • (show (𝐙).obj S →+ K from φ) (Pi.single C 1)
  map_zero' := funext fun C => smul_zero (OrbitFunction.card C)
  map_add' _ _ := funext fun _ => smul_add _ _ _

/-- The maps `φ ↦ (C ↦ |C| φ(1_C))` are natural with respect to `f^*`. -/
theorem weightedFunction_pull {S T : Action FintypeCat.{u} G} (f : S ⟶ T)
    (φ : ((𝐙).homCoefficients K).obj T) :
    weightedFunction K S (((𝐙).homCoefficients K).pull f φ) =
      (MackeyFunctor.orbitFunctions G K).pull f (weightedFunction K T φ) := by
  let g : S.V →[G] T.V := MackeyFunctor.toMulActionHom G f
  let φ' : (𝐙).obj T →+ K := φ
  funext C
  change OrbitFunction.card C • φ' (OrbitFunction.push IntLift g (Pi.single C 1)) =
    (OrbitFunction.card C / OrbitFunction.card (OrbitFunction.map g C)) •
      OrbitFunction.card (OrbitFunction.map g C) • φ' (Pi.single (OrbitFunction.map g C) 1)
  rw [OrbitFunction.push_single, smul_smul, Nat.div_mul_cancel (OrbitFunction.card_map_dvd g C)]

omit [Finite G] in
/-- If `|G|` is invertible on `K`, then so are the orders of the orbits. -/
theorem bijective_card_smul (hK : Function.Bijective fun k : K => Nat.card G • k) {S : Type u}
    [MulAction G S] [Fintype S] (C : orbitRel.Quotient G S) :
    Function.Bijective fun k : K => OrbitFunction.card C • k := by
  obtain ⟨m, hm⟩ := OrbitFunction.card_dvd C
  constructor
  · intro k l h
    refine hK.1 ?_
    have h1 := congrArg (fun x => m • x) h
    simpa only [smul_smul, hm, mul_comm m] using h1
  · intro k
    obtain ⟨l, hl⟩ := hK.2 k
    refine ⟨m • l, ?_⟩
    simpa only [smul_smul, ← hm] using hl

/-- If `|G|` is invertible on `K`, then `Hom(Abb(S/G, ℤ), K) ≅ Abb(S/G, K)`. -/
theorem bijective_weightedFunction
    (hK : Function.Bijective fun k : K => Nat.card G • k) (S : Action FintypeCat.{u} G) :
    Function.Bijective (weightedFunction K S) := by
  constructor
  · intro φ ψ h
    let φ' : (orbitRel.Quotient G S.V → IntLift) →+ K := φ
    let ψ' : (orbitRel.Quotient G S.V → IntLift) →+ K := ψ
    have h1 : φ' = ψ' := by
      refine AddMonoidHom.functions_ext _ _ _ fun C x => ?_
      have h2 : φ'.comp (AddMonoidHom.single (fun _ => IntLift) C) =
          ψ'.comp (AddMonoidHom.single (fun _ => IntLift) C) :=
        uliftInt_hom_ext ((bijective_card_smul K hK C).1 (congrFun h C))
      exact DFunLike.congr_fun h2 x
    exact h1
  · intro a
    choose k hk using fun C => (bijective_card_smul K hK C).2 (a C)
    let φ : (orbitRel.Quotient G S.V → IntLift) →+ K :=
      ∑ C, (uliftIntHom (k C)).comp (Pi.evalAddMonoidHom (fun _ => IntLift) C)
    refine ⟨φ, funext fun C => ?_⟩
    have h1 : φ (Pi.single C 1) = k C := by
      refine (AddMonoidHom.finsetSum_apply _ _ _).trans ?_
      refine (Finset.sum_eq_single C (fun D _ hD => ?_) fun h =>
        (h (Finset.mem_univ _)).elim).trans ?_
      · exact (congrArg (uliftIntHom (k D)) (Pi.single_eq_of_ne hD _)).trans (map_zero _)
      · exact (congrArg (uliftIntHom (k C)) (Pi.single_eq_same C _)).trans (uliftIntHom_one _)
    exact (congrArg (OrbitFunction.card C • ·) h1).trans (hk C)

/-- The homomorphisms `φ ↦ (C ↦ |C| φ(1_C))` as a natural transformation. -/
def weightedTransformation : ((𝐙).homCoefficients K).contravariantModule ⟶
    (MackeyFunctor.orbitFunctions G K).contravariantModule where
  app S := ModuleCat.ofHom (functorIntLinear (weightedFunction K S.unop))
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun φ => weightedFunction_pull K f.unop φ)

theorem isIso_weightedTransformation (hK : Function.Bijective fun k : K => Nat.card G • k) :
    IsIso (weightedTransformation (G := G) K) := by
  have (S : (Action FintypeCat.{u} G)ᵒᵖ) : IsIso ((weightedTransformation (G := G) K).app S) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_weightedFunction K hK S.unop)
  exact NatIso.isIso_of_isIso_app _

/-- The homomorphisms of cochain groups induced by `φ ↦ (C ↦ |C| φ(1_C))`. -/
def bredonCochainsWeightedHom (P : GSpacePair G) (n : ℕ) :
    ((𝐙).homCoefficients K).CochainGroup P n →+
      (MackeyFunctor.orbitFunctions G K).CochainGroup P n where
  toFun := fun c : ((bredonSystem G).obj P).X n ⟶ ((𝐙).homCoefficients K).contravariantModule =>
    c ≫ weightedTransformation K
  map_zero' := Limits.zero_comp
  map_add' := fun c c' : ((bredonSystem G).obj P).X n ⟶
    ((𝐙).homCoefficients K).contravariantModule => Preadditive.add_comp _ _ _ c c' _

/-- The homomorphisms of cochain complexes induced by `φ ↦ (C ↦ |C| φ(1_C))`. -/
def bredonCochainsWeighted : ((𝐙).homCoefficients K).bredonCochains ⟶
    (MackeyFunctor.orbitFunctions G K).bredonCochains where
  app P :=
    { f := fun n => intHom (A := (((𝐙).homCoefficients K).bredonCochains.obj P).X n)
        (B := ((MackeyFunctor.orbitFunctions G K).bredonCochains.obj P).X n)
        (bredonCochainsWeightedHom K P.unop n)
      comm' := fun i j _ => ModuleCat.hom_ext (LinearMap.ext fun c => by
        let c' : ((bredonSystem G).obj P.unop).X i ⟶
          ((𝐙).homCoefficients K).contravariantModule := c
        exact (Category.assoc (((bredonSystem G).obj P.unop).d j i) c'
          (weightedTransformation K)).symm) }
  naturality P Q f := HomologicalComplex.hom_ext _ _ fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun c => by
      let c' : ((bredonSystem G).obj P.unop).X n ⟶ ((𝐙).homCoefficients K).contravariantModule := c
      exact Category.assoc (((bredonSystem G).map f.unop).f n) c' (weightedTransformation K))

theorem bijective_bredonCochainsWeightedHom (hK : Function.Bijective fun k : K => Nat.card G • k)
    (P : GSpacePair G) (n : ℕ) : Function.Bijective (bredonCochainsWeightedHom K P n) := by
  have := isIso_weightedTransformation (G := G) K hK
  constructor
  · intro c c' h
    exact (cancel_mono (weightedTransformation (G := G) K)).1 h
  · intro c
    let c' : ((bredonSystem G).obj P).X n ⟶
      (MackeyFunctor.orbitFunctions G K).contravariantModule := c
    refine ⟨c' ≫ inv (weightedTransformation (G := G) K), ?_⟩
    exact (Category.assoc c' _ _).trans ((congrArg (c' ≫ ·) (IsIso.inv_hom_id _)).trans
      (Category.comp_id c'))

theorem isIso_bredonCochainsWeighted (hK : Function.Bijective fun k : K => Nat.card G • k) :
    IsIso (bredonCochainsWeighted (G := G) K) := by
  have (P : (GSpacePair G)ᵒᵖ) : IsIso ((bredonCochainsWeighted (G := G) K).app P) := by
    have (n : ℕ) : IsIso (((bredonCochainsWeighted (G := G) K).app P).f n) := by
      refine (ConcreteCategory.isIso_iff_bijective _).2
        (bijective_bredonCochainsWeightedHom K hK P.unop n)
    exact HomologicalComplex.Hom.isIso_of_components _
  exact NatIso.isIso_of_isIso_app _

/-- The homomorphisms of Bredon cohomology induced by `φ ↦ (C ↦ |C| φ(1_C))`. -/
def bredonCohomologyWeighted (n : ℕ) : ((𝐙).homCoefficients K).bredonCohomology n ⟶
    (MackeyFunctor.orbitFunctions G K).bredonCohomology n :=
  Functor.whiskerRight (bredonCochainsWeighted K) (homologyFunctor _ _ n)

theorem isIso_bredonCohomologyWeighted (hK : Function.Bijective fun k : K => Nat.card G • k)
    (n : ℕ) : IsIso (bredonCohomologyWeighted (G := G) K n) := by
  have := isIso_bredonCochainsWeighted (G := G) K hK
  exact Functor.isIso_whiskerRight _ _

/-- The homomorphism `H^n(X/G, A/G; K) → H^n(X, A; M)` for `M(S) = Abb(S/G, K)`. -/
def orbitCohomologyHomWeighted (n : ℕ) (P : GSpacePair G) : orbitCohomology K n P →+
    ((MackeyFunctor.orbitFunctions G K).bredonCohomology n).obj (op P) :=
  ((bredonCohomologyWeighted K n).app (op P)).hom.toAddMonoidHom.comp (orbitCohomologyHom K n P)

theorem orbitCohomologyHomWeighted_naturality (n : ℕ) {P Q : GSpacePair G} (f : P ⟶ Q)
    (x : orbitCohomology K n Q) :
    orbitCohomologyHomWeighted K n P (TopPair.singularCohomologyMap ((orbitPair G).map f) n x) =
      ((MackeyFunctor.orbitFunctions G K).bredonCohomology n).map f.op
        (orbitCohomologyHomWeighted K n Q x) := by
  have h1 := orbitCohomologyHom_naturality K n f x
  have h2 := ConcreteCategory.congr_hom ((bredonCohomologyWeighted (G := G) K n).naturality f.op)
    (orbitCohomologyHom K n Q x)
  refine Eq.trans ?_ h2
  exact congrArg ((bredonCohomologyWeighted K n).app (op P)) h1

/-- **`H^n(X/G, A/G; K) ≅ H^n(X, A; M)`, `M(S) = Abb(S/G, K)`, if `|G|` is invertible on `K`**, for
relative `G`-complexes (the cohomological form of tom Dieck, *Transformation Groups*, II (9.9)). -/
theorem bijective_orbitCohomologyHomWeighted
    (hK : Function.Bijective fun k : K => Nat.card G • k)
    [TopologicalSpace G] [DiscreteTopology G] {X : Type u} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] {C D : Set X} (L : RelGCWComplex G C D) (n : ℕ) :
    Function.Bijective (orbitCohomologyHomWeighted K n L.spacePair) := by
  have := isIso_bredonCohomologyWeighted (G := G) K hK n
  exact Function.Bijective.comp (g := (bredonCohomologyWeighted K n).app (op L.spacePair))
    ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance) (bijective_orbitCohomologyHom K L n)

end TopComb
