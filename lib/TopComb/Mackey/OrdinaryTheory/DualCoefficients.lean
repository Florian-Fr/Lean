module

public import TopComb.Mackey.BredonHomology.MackeyStructure
public import TopComb.Mackey.BredonHomology.CochainTransfer
public import TopComb.Mackey.OrdinaryTheory.AdditiveChainMaps
public import TopComb.Mackey.OrdinaryTheory.OrbitComparison

/-!
# Mackey functors of homomorphisms and Bredon cochains

For a Mackey functor `M` and an abelian group `K` the groups `Hom(M(S), K)` form a Mackey functor
with `f_* φ = φ f^*` and `f^* φ = φ f_*`. The Bredon cochains of a pair `(X, A)` of `G`-spaces with
coefficients in it are the homomorphisms from the Bredon chains with coefficients in `M` to `K`,
which relates (9.4) and (9.5) in T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II.

* `MackeyFunctor.homCoefficients M K`: the Mackey functor `S ↦ Hom(M(S), K)`;
* `MackeyFunctor.cochainPairing`: the homomorphism `C_n(X, A; M) → K` of a cochain;
* `MackeyFunctor.bijective_cochainPairing`: every homomorphism arises from exactly one cochain;
* `MackeyFunctor.cochainsOfHom`: the isomorphism of cochain complexes
  `Hom(C_*(X, A; M), K) → C^*(X, A; Hom(M, K))`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite

namespace TopComb

universe u

variable {G : Type u} [Group G]

open GSpacePair

namespace MackeyFunctor

variable [Finite G]

/-- **The Mackey functor `S ↦ Hom(M(S), K)`** with `f_* φ = φ f^*` and `f^* φ = φ f_*`. -/
def homCoefficients (M : MackeyFunctor.{u, u, u} G) (K : Type u) [AddCommGroup K] :
    MackeyFunctor.{u, u, u} G where
  obj S := M.obj S →+ K
  push f := AddMonoidHom.compHom' (M.pull f)
  pull f := AddMonoidHom.compHom' (M.push f)
  push_id S := by
    ext φ x
    exact congrArg φ (M.pull_id_apply S x)
  push_comp f g := by
    ext φ x
    exact congrArg φ (M.pull_comp_apply f g x)
  pull_id S := by
    ext φ x
    exact congrArg φ (M.push_id_apply S x)
  pull_comp f g := by
    ext φ x
    exact congrArg φ (M.push_comp_apply f g x)
  mackey h := by
    ext φ x
    exact congrArg φ (DFunLike.congr_fun (M.mackey h.flip) x)
  additive {S T} c hc := by
    obtain ⟨hi, hj, hc'⟩ := injective_isCompl_of_isColimit c hc
    have dec := M.eq_push_pull_add_push_pull c.inl c.inr hi hj hc'
    have : Mono c.inl := FinGSet.injective_toHom_of_mono hi
    have : Mono c.inr := FinGSet.injective_toHom_of_mono hj
    constructor
    · intro φ ψ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine AddMonoidHom.ext fun x => ?_
      rw [dec x, map_add, map_add]
      exact congrArg₂ _ (DFunLike.congr_fun h1 _) (DFunLike.congr_fun h2 _)
    · rintro ⟨φ, ψ⟩
      refine ⟨φ.comp (M.pull c.inl) + ψ.comp (M.pull c.inr), Prod.ext ?_ ?_⟩
      · refine AddMonoidHom.ext fun x => ?_
        have h1 : M.pull c.inr (M.push c.inl x) = 0 := M.pull_push_of_disjoint _ _
          (fun a b h => Set.disjoint_left.1 hc'.disjoint ⟨b, h.symm⟩ ⟨a, rfl⟩) x
        refine (congrArg₂ (· + ·) (congrArg φ (M.pull_push_of_mono c.inl x))
          ((congrArg ψ h1).trans (map_zero ψ))).trans (add_zero _)
      · refine AddMonoidHom.ext fun x => ?_
        have h1 : M.pull c.inl (M.push c.inr x) = 0 := M.pull_push_of_disjoint _ _
          (fun a b h => Set.disjoint_left.1 hc'.disjoint ⟨a, h⟩ ⟨b, rfl⟩) x
        refine (congrArg₂ (· + ·) ((congrArg φ h1).trans (map_zero φ))
          (congrArg ψ (M.pull_push_of_mono c.inr x))).trans (zero_add _)

variable (M : MackeyFunctor.{u, u, u} G) (K : Type u) [AddCommGroup K] {P Q : GSpacePair G}
  {n : ℕ}

/-- **The cochain of a homomorphism** `φ : C_n(X, A; M) → K`: its value on a simplex
`α : S → Sing_n X` is the homomorphism `m ↦ φ(α ⊗ m)`. -/
def cochainOfHom : ((M.bredonChains.obj P).X n →+ K) →+ (M.homCoefficients K).CochainGroup P n where
  toFun φ :=
    ({ app := fun S => ModuleCat.ofHom (functorIntLinear
          ((AddMonoidHom.compHom φ).comp (M.tensorMk (((bredonSystem G).obj P).X n) S.unop)))
       naturality := fun _ _ f => ModuleCat.hom_ext (LinearMap.ext fun x =>
          AddMonoidHom.ext fun m => congrArg φ
            (M.tensorMk_map (((bredonSystem G).obj P).X n) f.unop x m)) } :
      ((bredonSystem G).obj P).X n ⟶ (M.homCoefficients K).contravariantModule)
  map_zero' := NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ =>
    AddMonoidHom.ext fun _ => rfl))
  map_add' _ _ := NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ =>
    AddMonoidHom.ext fun _ => rfl))

/-- The value of a cochain with coefficients in `Hom(M, K)` on `x ∈ C_n(Hom_G(S, X), Hom_G(S, A))`
and `m ∈ M(S)`. -/
def homCochainValue (S : Action FintypeCat.{u} G) (x : (((bredonSystem G).obj P).X n).obj (op S))
    (m : M.obj S) : (M.homCoefficients K).CochainGroup P n →+ K :=
  (AddMonoidHom.eval m : (M.obj S →+ K) →+ K).comp
    (evalAt (K := ((bredonSystem G).obj P).X n) (N := (M.homCoefficients K).contravariantModule) x)

variable {M K} in
/-- Cochains with coefficients in `Hom(M, K)` are determined by their values. -/
theorem homCochain_ext {c c' : (M.homCoefficients K).CochainGroup P n}
    (h : ∀ S x m, M.homCochainValue K S x m c = M.homCochainValue K S x m c') : c = c' :=
  NatTrans.ext (funext fun S => ModuleCat.hom_ext (LinearMap.ext fun x =>
    AddMonoidHom.ext fun m => h S.unop x m))

@[simp]
theorem homCochainValue_cochainOfHom (S : Action FintypeCat.{u} G)
    (x : (((bredonSystem G).obj P).X n).obj (op S)) (m : M.obj S)
    (φ : (M.bredonChains.obj P).X n →+ K) : M.homCochainValue K S x m (M.cochainOfHom K φ) =
      φ (M.tensorMk (((bredonSystem G).obj P).X n) S x m) :=
  rfl

theorem homCochainValue_map (h : P ⟶ Q) (S : Action FintypeCat.{u} G)
    (x : (((bredonSystem G).obj P).X n).obj (op S)) (m : M.obj S)
    (c : (M.homCoefficients K).CochainGroup Q n) :
    M.homCochainValue K S x m (((M.homCoefficients K).bredonCochains.map h.op).f n c) =
      M.homCochainValue K S ((((bredonSystem G).map h).f n).app (op S) x) m c :=
  rfl

theorem homCochainValue_d (i j : ℕ) (S : Action FintypeCat.{u} G)
    (x : (((bredonSystem G).obj P).X j).obj (op S)) (m : M.obj S)
    (c : (M.homCoefficients K).CochainGroup P i) :
    M.homCochainValue K S x m (((M.homCoefficients K).bredonCochains.obj (op P)).d i j c) =
      M.homCochainValue K S ((((bredonSystem G).obj P).d j i).app (op S) x) m c :=
  rfl

/-- Every cochain is the cochain of exactly one homomorphism. -/
theorem bijective_cochainOfHom :
    Function.Bijective (M.cochainOfHom K (P := P) (n := n)) := by
  constructor
  · intro φ ψ h
    refine tensor_ext (M := M) (A := ((bredonSystem G).obj P).X n) fun S x m => ?_
    exact congrArg (M.homCochainValue K S x m) h
  · intro c
    let c' : ((bredonSystem G).obj P).X n ⟶ (M.homCoefficients K).contravariantModule := c
    let β (S : Action FintypeCat.{u} G) : (((bredonSystem G).obj P).X n).obj (op S) →+
        M.obj S →+ K :=
      { toFun := fun x => c'.app (op S) x
        map_zero' := map_zero (c'.app (op S)).hom
        map_add' := map_add (c'.app (op S)).hom }
    have hβ : ∀ {S T : Action FintypeCat.{u} G} (f : S ⟶ T)
        (x : (((bredonSystem G).obj P).X n).obj (op T)) (m : M.obj S),
        β S ((((bredonSystem G).obj P).X n).map f.op x) m = β T x (M.push f m) := fun f x m =>
      DFunLike.congr_fun (F := M.obj _ →+ K)
        (ConcreteCategory.congr_hom (c'.naturality f.op) x) m
    exact ⟨M.tensorLift (((bredonSystem G).obj P).X n) β hβ, homCochain_ext fun S x m =>
      M.tensorLift_mk (((bredonSystem G).obj P).X n) β hβ S x m⟩

omit [Finite G] in
theorem tensorMk_d (i j : ℕ) (S : Action FintypeCat.{u} G)
    (x : (((bredonSystem G).obj P).X i).obj (op S)) (m : M.obj S) :
    (M.bredonChains.obj P).d i j (M.tensorMk _ S x m) =
      M.tensorMk (((bredonSystem G).obj P).X j) S
        ((((bredonSystem G).obj P).d i j).app (op S) x) m :=
  FunctorTensor.mapLeft_mk (B := M.covariantModule) _ S x m

omit [Finite G] in
theorem tensorMk_mapPair (h : P ⟶ Q) (S : Action FintypeCat.{u} G)
    (x : (((bredonSystem G).obj P).X n).obj (op S)) (m : M.obj S) :
    (M.bredonChains.map h).f n (M.tensorMk _ S x m) =
      M.tensorMk (((bredonSystem G).obj Q).X n) S
        ((((bredonSystem G).map h).f n).app (op S) x) m :=
  FunctorTensor.mapLeft_mk (B := M.covariantModule) _ S x m

end MackeyFunctor

/-- The cochain complex `Hom(C, K)` of a complex `C` of abelian groups. -/
abbrev homCochains (C : ChainComplex (ModuleCat.{u + 1} ℤ) ℕ) (K : Type u) [AddCommGroup K] :
    CochainComplex (ModuleCat.{u + 1} ℤ) ℕ :=
  C.linearYonedaObj ℤ (ModuleCat.of ℤ (ULift.{u + 1} K))

namespace MackeyFunctor
variable [Finite G]
variable (M : MackeyFunctor.{u, u, u} G) (K : Type u) [AddCommGroup K] {P Q : GSpacePair G}
  {n : ℕ}

variable (P) in
/-- **The isomorphism `Hom(C_*(X, A; M), K) → C^*(X, A; Hom(M, K))`** of cochain complexes. -/
def cochainsOfHom : AdditiveChainMap (homCochains (M.bredonChains.obj P) K)
    ((M.homCoefficients K).bredonCochains.obj (op P)) where
  f n := (M.cochainOfHom K).comp
    { toFun := fun φ : (M.bredonChains.obj P).X n ⟶ ModuleCat.of ℤ (ULift.{u + 1} K) =>
        AddEquiv.ulift.toAddMonoidHom.comp φ.hom.toAddMonoidHom
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  comm i j φ := homCochain_ext fun S x m => by
    let φ' : (M.bredonChains.obj P).X i ⟶ ModuleCat.of ℤ (ULift.{u + 1} K) := φ
    refine Eq.trans ?_ (M.homCochainValue_d K i j S x m _).symm
    exact congrArg (fun y => (φ' y).down) (M.tensorMk_d j i S x m)

theorem bijective_cochainsOfHom (n : ℕ) : Function.Bijective ((M.cochainsOfHom K P).f n) := by
  refine Function.Bijective.comp (g := M.cochainOfHom K) (M.bijective_cochainOfHom K) ?_
  constructor
  · intro φ ψ h
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact congrArg ULift.up (DFunLike.congr_fun h x)
  · intro φ
    exact ⟨intHom (B := ModuleCat.of ℤ (ULift.{u + 1} K))
      (AddEquiv.ulift.symm.toAddMonoidHom.comp φ),
      rfl⟩

/-- Naturality of the isomorphism `Hom(C_*(X, A; M), K) → C^*(X, A; Hom(M, K))`. -/
theorem cochainsOfHom_map (h : P ⟶ Q) (n : ℕ) (φ : (homCochains (M.bredonChains.obj Q) K).X n) :
    (M.cochainsOfHom K P).f n (((TauCeti.ChainComplex.linearYonedaFunctor ℤ
        (ModuleCat.of ℤ (ULift.{u + 1} K))).map (M.bredonChains.map h).op).f n φ) =
      ((M.homCoefficients K).bredonCochains.map h.op).f n ((M.cochainsOfHom K Q).f n φ) :=
  homCochain_ext fun S x m => by
    let φ' : (M.bredonChains.obj Q).X n ⟶ ModuleCat.of ℤ (ULift.{u + 1} K) := φ
    refine Eq.trans ?_ (M.homCochainValue_map K h S x m _).symm
    exact congrArg (fun y => (φ' y).down) (M.tensorMk_mapPair h S x m)

end MackeyFunctor

end TopComb
