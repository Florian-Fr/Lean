module

public import TopComb.Mackey.BredonHomology.Chains
public import TopComb.Mackey.SpanAction
public import TopComb.Mackey.BredonHomology.OrbitRestriction

/-!
# Bredon chains of a product with a finite `G`-set

A singular simplex of `S × X`, for a finite `G`-set `S`, is a pair of a point of `S` and a singular
simplex of `X`. A `G`-map from `V` to the simplices of `S × X` is therefore a pair of `G`-maps
`a : V → S` and `γ : V → Sing_n X`. This file describes the chain functors of (9.4) and (9.5) of
T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II for `(S × X, S × A)` by the resulting
generators `prodGen a γ`, and the chains with coefficients in a Mackey functor by the classes
`MackeyFunctor.prodClass a γ m`, which are written `α ⊗ a` with `α = (α₁, α(2))` on pp. 163–164.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite
open Convexity (StdSimplex)

namespace TopComb

universe u

variable {G : Type u} [Group G]

open GSpacePair FinGSet

section Generators

variable {S T V W : Action FintypeCat.{u} G} {P Q : GSpacePair G} {n : ℕ}

/-- The `G`-map `V → Sing_n (S × X)` given by `G`-maps `V → S` and `V → Sing_n X`. -/
def pairSimplex (a : V ⟶ S) (γ : V.V →[G] P.Simplex n) : V.V →[G] (prodObj S P).Simplex n where
  toFun v := ⟨fun z => (BurnsideCat.toHom a v, γ v z), continuous_prodObj_iff.2
    ⟨@continuous_const _ _ _ ⊥ _, (γ v).continuous⟩⟩
  map_smul' g v := ContinuousMap.ext fun z => Prod.ext (map_smul (BurnsideCat.toHom a) g v)
    (congrArg (fun σ : P.Simplex n => σ z) (map_smul γ g v))

/-- The first component of a `G`-map `V → Sing_n (S × X)`. -/
def simplexFst (α : V.V →[G] (prodObj S P).Simplex n) : V ⟶ S :=
  homOf ⟨fun v => (α v (Classical.arbitrary _)).1, fun g v => by rw [map_smul]; rfl⟩

/-- The second component of a `G`-map `V → Sing_n (S × X)`. -/
def simplexSnd (α : V.V →[G] (prodObj S P).Simplex n) : V.V →[G] P.Simplex n where
  toFun v := ⟨fun z => (α v z).2, (continuous_prodObj_iff.1 (α v).continuous).2⟩
  map_smul' g v := by rw [map_smul]; rfl

theorem pairSimplex_fst_snd (α : V.V →[G] (prodObj S P).Simplex n) :
    pairSimplex (simplexFst α) (simplexSnd α) = α := by
  refine MulActionHom.ext fun v => ContinuousMap.ext fun z => Prod.ext ?_ rfl
  let : TopologicalSpace S.V := ⊥
  have : DiscreteTopology S.V := ⟨rfl⟩
  exact (continuous_prodObj_iff.1 (α v).continuous).1.isConst_of_preconnectedSpace _ _

@[simp]
theorem simplexFst_pairSimplex (a : V ⟶ S) (γ : V.V →[G] P.Simplex n) :
    simplexFst (pairSimplex a γ) = a :=
  rfl

@[simp]
theorem simplexSnd_pairSimplex (a : V ⟶ S) (γ : V.V →[G] P.Simplex n) :
    simplexSnd (pairSimplex a γ) = γ :=
  rfl

/-- The generator of `C_n(Hom_G(V, S × X), Hom_G(V, S × A))` given by `G`-maps `a : V → S` and
`γ : V → Sing_n X`. -/
def prodGen (a : V ⟶ S) (γ : V.V →[G] P.Simplex n) :
    (((bredonSystem G).obj (prodObj S P)).X n).obj (op V) :=
  bredonGen (prodObj S P) n V (pairSimplex a γ)

theorem prodGen_eq_zero (a : V ⟶ S) {γ : V.V →[G] P.Simplex n} (h : ∀ v, γ v ∈ P.simplexSub n) :
    prodGen a γ = 0 :=
  bredonGen_eq_zero fun v z => h v z

theorem prodGen_map (f : W ⟶ V) (a : V ⟶ S) (γ : V.V →[G] P.Simplex n) :
    (((bredonSystem G).obj (prodObj S P)).X n).map f.op (prodGen a γ) =
      prodGen (f ≫ a) (γ.comp (BurnsideCat.toHom f)) :=
  bredonGen_map f _

theorem prodGen_mapPair (p : S ⟶ T) (h : P ⟶ Q) (a : V ⟶ S) (γ : V.V →[G] P.Simplex n) :
    (((bredonSystem G).map (prodMap p h)).f n).app (op V) (prodGen a γ) =
      prodGen (a ≫ p) ((simplexMap h n).comp γ) :=
  bredonGen_mapPair (prodMap p h) _

theorem prodGen_d (a : V ⟶ S) (γ : V.V →[G] P.Simplex (n + 1)) :
    (((bredonSystem G).obj (prodObj S P)).d (n + 1) n).app (op V) (prodGen a γ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • prodGen a ((P.face n i).comp γ) :=
  bredonGen_d _

theorem prodGen_hom_ext {B : Type*} [AddCommGroup B]
    {φ ψ : (((bredonSystem G).obj (prodObj S P)).X n).obj (op V) →+ B}
    (h : ∀ (a : V ⟶ S) (γ : V.V →[G] P.Simplex n), φ (prodGen a γ) = ψ (prodGen a γ)) :
    φ = ψ :=
  bredon_hom_ext fun α => by
    rw [← pairSimplex_fst_snd α]
    exact h _ _

theorem prodGen_natTrans_ext {N : (Action FintypeCat.{u} G)ᵒᵖ ⥤ ModuleCat.{u} ℤ}
    {φ ψ : ((bredonSystem G).obj (prodObj S P)).X n ⟶ N}
    (h : ∀ (V : Action FintypeCat.{u} G) (a : V ⟶ S) (γ : V.V →[G] P.Simplex n),
      φ.app (op V) (prodGen a γ) = ψ.app (op V) (prodGen a γ)) : φ = ψ :=
  NatTrans.ext (funext fun V => ModuleCat.hom_ext (LinearMap.toAddMonoidHom_injective
    (prodGen_hom_ext (V := V.unop) fun a γ => h V.unop a γ)))

end Generators

namespace MackeyFunctor

variable (M : MackeyFunctor.{u, u, u} G) {S T V W : Action FintypeCat.{u} G}
  {P Q : GSpacePair G} {n : ℕ}

/-- The class `α ⊗ m` in the `n`-chains of `(S × X, S × A)` with coefficients in `M`, for the
`G`-map `α = (a, γ) : V → S × Sing_n X` and `m ∈ M(V)`. -/
def prodClass (a : V ⟶ S) (γ : V.V →[G] P.Simplex n) :
    M.obj V →+ (M.bredonChains.obj (prodObj S P)).X n :=
  M.tensorMk (((bredonSystem G).obj (prodObj S P)).X n) V (prodGen a γ)

theorem prodClass_eq_zero (a : V ⟶ S) {γ : V.V →[G] P.Simplex n}
    (h : ∀ v, γ v ∈ P.simplexSub n) : M.prodClass a γ = 0 := by
  rw [prodClass, prodGen_eq_zero a h, map_zero]
  rfl

/-- The relation `α f ⊗ m = α ⊗ f_* m`. -/
theorem prodClass_push (f : W ⟶ V) (a : V ⟶ S) (γ : V.V →[G] P.Simplex n) (m : M.obj W) :
    M.prodClass (f ≫ a) (γ.comp (BurnsideCat.toHom f)) m = M.prodClass a γ (M.push f m) := by
  refine Eq.trans ?_ (M.tensorMk_map (((bredonSystem G).obj (prodObj S P)).X n) f
    (prodGen a γ) m)
  exact congrArg (fun x => M.tensorMk (((bredonSystem G).obj (prodObj S P)).X n) W x m)
    (prodGen_map f a γ).symm

theorem prodClass_mapPair (p : S ⟶ T) (h : P ⟶ Q) (a : V ⟶ S) (γ : V.V →[G] P.Simplex n)
    (m : M.obj V) : (M.bredonChains.map (prodMap p h)).f n (M.prodClass a γ m) =
      M.prodClass (a ≫ p) ((simplexMap h n).comp γ) m :=
  (FunctorTensor.mapLeft_mk (B := M.covariantModule) _ V (prodGen a γ) m).trans
    (congrArg (fun x => M.tensorMk _ V x m) (prodGen_mapPair p h a γ))

theorem prodClass_d (a : V ⟶ S) (γ : V.V →[G] P.Simplex (n + 1)) (m : M.obj V) :
    (M.bredonChains.obj (prodObj S P)).d (n + 1) n (M.prodClass a γ m) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • M.prodClass a ((P.face n i).comp γ) m := by
  refine (FunctorTensor.mapLeft_mk (B := M.covariantModule) _ V (prodGen a γ) m).trans ?_
  refine (congrArg (fun x => M.tensorMk _ V x m) (prodGen_d a γ)).trans ?_
  let ev : (((bredonSystem G).obj (prodObj S P)).X n).obj (op V) →+
      (M.bredonChains.obj (prodObj S P)).X n :=
    (AddMonoidHom.eval m).comp (M.tensorMk (((bredonSystem G).obj (prodObj S P)).X n) V)
  refine (map_sum ev _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact map_zsmul ev _ _

theorem prodClass_hom_ext {B : Type*} [AddCommGroup B]
    {φ ψ : (M.bredonChains.obj (prodObj S P)).X n →+ B}
    (h : ∀ (V : Action FintypeCat.{u} G) (a : V ⟶ S) (γ : V.V →[G] P.Simplex n) (m : M.obj V),
      φ (M.prodClass a γ m) = ψ (M.prodClass a γ m)) : φ = ψ :=
  tensor_ext (M := M) (A := ((bredonSystem G).obj (prodObj S P)).X n) fun V x m =>
    DFunLike.congr_fun (prodGen_hom_ext
      (φ := (φ.comp ((AddMonoidHom.eval m).comp
        (M.tensorMk (((bredonSystem G).obj (prodObj S P)).X n) V))))
      (ψ := (ψ.comp ((AddMonoidHom.eval m).comp
        (M.tensorMk (((bredonSystem G).obj (prodObj S P)).X n) V))))
      fun a γ => h V a γ m) x

section Lift

variable {B : Type*} [AddCommGroup B]
  (φ : ∀ V : Action FintypeCat.{u} G, (V ⟶ S) → (V.V →[G] P.Simplex n) → (M.obj V →+ B))
  (h0 : ∀ V a γ, (∀ v, γ v ∈ P.simplexSub n) → φ V a γ = 0)
  (hb : ∀ {W V : Action FintypeCat.{u} G} (f : W ⟶ V) (a : V ⟶ S) (γ : V.V →[G] P.Simplex n)
    (m : M.obj W), φ W (f ≫ a) (γ.comp (BurnsideCat.toHom f)) m = φ V a γ (M.push f m))

/-- The value of `prodClassLift` on the summand of `V`. -/
def prodClassLiftAux (V : Action FintypeCat.{u} G) :
    (((bredonSystem G).obj (prodObj S P)).X n).obj (op V) →+ M.obj V →+ B :=
  bredonLift (fun α => φ V (simplexFst α) (simplexSnd α)) fun _ h => h0 V _ _ fun v z => h v z

theorem prodClassLiftAux_gen (a : V ⟶ S) (γ : V.V →[G] P.Simplex n) :
    M.prodClassLiftAux φ h0 V (prodGen a γ) = φ V a γ :=
  bredonLift_gen _ _ _

include hb in
theorem prodClassLiftAux_balanced (f : W ⟶ V)
    (x : (((bredonSystem G).obj (prodObj S P)).X n).obj (op V)) (m : M.obj W) :
    M.prodClassLiftAux φ h0 W ((((bredonSystem G).obj (prodObj S P)).X n).map f.op x) m =
      M.prodClassLiftAux φ h0 V x (M.push f m) :=
  DFunLike.congr_fun (prodGen_hom_ext
    (φ := ((AddMonoidHom.eval m).comp (M.prodClassLiftAux φ h0 W)).comp
      ((((bredonSystem G).obj (prodObj S P)).X n).map f.op).hom.toAddMonoidHom)
    (ψ := (AddMonoidHom.eval (M.push f m)).comp (M.prodClassLiftAux φ h0 V)) fun a γ => by
      refine (congrArg (fun y => M.prodClassLiftAux φ h0 W y m) (prodGen_map f a γ)).trans ?_
      refine (DFunLike.congr_fun (M.prodClassLiftAux_gen φ h0 _ _) m).trans ((hb f a γ m).trans ?_)
      exact (DFunLike.congr_fun (M.prodClassLiftAux_gen φ h0 a γ) (M.push f m)).symm) x

/-- **Homomorphisms out of the chains of `(S × X, S × A)`** with coefficients in `M` are families
`φ(a, γ)` of homomorphisms on `M(V)` which vanish for simplices in `A` and are compatible with
the maps `f_*`. -/
def prodClassLift : (M.bredonChains.obj (prodObj S P)).X n →+ B :=
  M.tensorLift (((bredonSystem G).obj (prodObj S P)).X n) (M.prodClassLiftAux φ h0)
    (M.prodClassLiftAux_balanced φ h0 hb)

theorem prodClassLift_class (a : V ⟶ S) (γ : V.V →[G] P.Simplex n) (m : M.obj V) :
    M.prodClassLift φ h0 hb (M.prodClass a γ m) = φ V a γ m :=
  (M.tensorLift_mk _ _ (M.prodClassLiftAux_balanced φ h0 hb) V (prodGen a γ) m).trans
    (DFunLike.congr_fun (M.prodClassLiftAux_gen φ h0 a γ) m)

end Lift

end MackeyFunctor

end TopComb
