module

public import TopComb.Mackey.BredonHomology.Pairs
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.Algebra.Exact.Basic

/-!
# Equivariant homology and cohomology theories on pairs of `G`-spaces

The axioms of T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (9.1), for a discrete
group `G`, and the notion of a Mackey structure on a theory (p. 163, before (9.6)).

* `EquivariantHomologyTheory G`, `EquivariantCohomologyTheory G`: a sequence `(h_q | q ∈ ℤ)` of
  functors on pairs of `G`-spaces with connecting homomorphisms, satisfying exactness, homotopy
  invariance and excision; `IsOrdinary` is the dimension axiom;
* `EquivariantHomologyTheory.MackeyStructure`, `EquivariantCohomologyTheory.MackeyStructure`:
  a second functoriality of `S ↦ h_*(S × (X, A))` on finite `G`-sets, by morphisms of theories,
  which makes `S ↦ h_n(S × (X, A))` a Mackey functor for all `n` and `(X, A)`.

The excision axiom is stated for invariant subsets `A` of `U` whose closure lies in the interior
of `U`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite

namespace TopComb

universe u w

variable (G : Type u) [Group G]

namespace GSpacePair

variable {G}

/-- A `G`-set `Y` as a discrete `G`-space, with empty subspace. -/
def discrete (Y : Type u) [MulAction G Y] : GSpacePair G :=
  letI : TopologicalSpace Y := ⊥
  haveI : ContinuousConstSMul G Y := ⟨fun _ => continuous_bot⟩
  { carrier := Y, sub := ∅, smul_mem := fun _ _ h => h.elim }

/-- A `G`-map of `G`-sets as a map of discrete `G`-spaces. -/
def discreteMap {Y Z : Type u} [MulAction G Y] [MulAction G Z] (f : Y →[G] Z) :
    (discrete Y : GSpacePair G) ⟶ discrete Z :=
  ⟨@ContinuousMap.mk Y Z ⊥ ⊥ f continuous_bot, map_smul f, fun h => h.elim⟩

variable (G) in
/-- The finite `G`-sets as discrete `G`-spaces. -/
def discreteFunctor : Action FintypeCat.{u} G ⥤ GSpacePair G where
  obj S := discrete S.V
  map f := discreteMap (BurnsideCat.toHom f)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map `S × A → S × ↥A`. -/
def prodSubTo (S : Action FintypeCat.{u} G) (P : GSpacePair G) (x : (prodObj S P).sub) :
    (prodObj S ((absSub G).obj P)).carrier :=
  (x.1.1, ⟨x.1.2, x.2⟩)

/-- The map `S × ↥A → S × A`. -/
def prodSubFrom (S : Action FintypeCat.{u} G) (P : GSpacePair G)
    (x : (prodObj S ((absSub G).obj P)).carrier) : (prodObj S P).sub :=
  ⟨(x.1, x.2.1), x.2.2⟩

theorem continuous_prodSubTo (S : Action FintypeCat.{u} G) (P : GSpacePair G) :
    Continuous (prodSubTo S P) :=
  have h := continuous_prodObj_iff.1
    (continuous_subtype_val : Continuous (Subtype.val : (prodObj S P).sub → _))
  continuous_prodObj_iff.2 ⟨h.1, continuous_induced_rng.2 h.2⟩

theorem continuous_prodSubFrom (S : Action FintypeCat.{u} G) (P : GSpacePair G) :
    Continuous (prodSubFrom S P) := by
  refine continuous_induced_rng.2 (continuous_prodObj_iff.2 ⟨?_, ?_⟩)
  · exact continuous_prodObj_fst S ((absSub G).obj P)
  · exact Continuous.comp (g := (Subtype.val : P.sub → P.carrier)) continuous_subtype_val
      (continuous_prodObj_snd S ((absSub G).obj P))

/-- The identification of `S × (A, ∅)` with the subspace of `(S × X, S × A)`. -/
def prodAbsSubIso (S : Action FintypeCat.{u} G) (P : GSpacePair G) :
    (absSub G).obj ((setProd.obj S).obj P) ≅ (setProd.obj S).obj ((absSub G).obj P) where
  hom := ⟨⟨prodSubTo S P, continuous_prodSubTo S P⟩, fun _ _ => rfl, fun h => h.elim⟩
  inv := ⟨⟨prodSubFrom S P, continuous_prodSubFrom S P⟩, fun _ _ => rfl, fun h => h.elim⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem prodAbsSubIso_hom_naturality {S T : Action FintypeCat.{u} G} (f : S ⟶ T)
    (P : GSpacePair G) :
    (absSub G).map ((setProd.map f).app P) ≫ (prodAbsSubIso T P).hom =
      (prodAbsSubIso S P).hom ≫ (setProd.map f).app ((absSub G).obj P) :=
  rfl

end GSpacePair

open GSpacePair

/-- **An equivariant homology theory on pairs of `G`-spaces** (tom Dieck, *Transformation Groups*,
II (9.1)): functors `h_q`, `q ∈ ℤ`, into abelian groups and natural transformations
`δ : h_{q+1}(X, A) → h_q(A, ∅)` with the exact sequence of a pair, homotopy invariance and
excision. -/
structure EquivariantHomologyTheory where
  /-- The functors `h_q`. -/
  h : ℤ → GSpacePair G ⥤ ModuleCat.{w} ℤ
  /-- The connecting homomorphisms `δ : h_{q+1}(X, A) → h_q(A, ∅)`. -/
  δ : ∀ q, h (q + 1) ⟶ absSub G ⋙ h q
  /-- Exactness at `h_q(A, ∅)`. -/
  exact_sub : ∀ q P, Function.Exact ((δ q).app P) ((h q).map ((subToSpace G).app P))
  /-- Exactness at `h_q(X, ∅)`. -/
  exact_space : ∀ q P, Function.Exact ((h q).map ((subToSpace G).app P))
    ((h q).map ((spaceToPair G).app P))
  /-- Exactness at `h_{q+1}(X, A)`. -/
  exact_pair : ∀ q P, Function.Exact ((h (q + 1)).map ((spaceToPair G).app P)) ((δ q).app P)
  /-- `G`-homotopic maps induce the same homomorphisms. -/
  homotopy : ∀ q {P Q : GSpacePair G} {f₀ f₁ : P ⟶ Q}, GHomotopic f₀ f₁ →
    (h q).map f₀ = (h q).map f₁
  /-- Excision: `h_q(X ∖ A, U ∖ A) ≅ h_q(X, U)` if the closure of `A` lies in the interior
  of `U`. -/
  excision : ∀ q (P : GSpacePair G) (A : Set P.carrier) (hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A),
    closure A ⊆ interior P.sub → Function.Bijective ((h q).map (P.exciseIncl A hA))

/-- **An equivariant cohomology theory on pairs of `G`-spaces**, dual to (9.1): contravariant
functors `h^q`, `q ∈ ℤ`, and natural transformations `δ : h^q(A, ∅) → h^{q+1}(X, A)` with the
exact sequence of a pair, homotopy invariance and excision. -/
structure EquivariantCohomologyTheory where
  /-- The functors `h^q`. -/
  h : ℤ → (GSpacePair G)ᵒᵖ ⥤ ModuleCat.{w} ℤ
  /-- The connecting homomorphisms `δ : h^q(A, ∅) → h^{q+1}(X, A)`. -/
  δ : ∀ q, (absSub G).op ⋙ h q ⟶ h (q + 1)
  /-- Exactness at `h^{q+1}(X, A)`. -/
  exact_pair : ∀ q P, Function.Exact ((δ q).app (op P)) ((h (q + 1)).map ((spaceToPair G).app P).op)
  /-- Exactness at `h^q(X, ∅)`. -/
  exact_space : ∀ q P, Function.Exact ((h q).map ((spaceToPair G).app P).op)
    ((h q).map ((subToSpace G).app P).op)
  /-- Exactness at `h^q(A, ∅)`. -/
  exact_sub : ∀ q P, Function.Exact ((h q).map ((subToSpace G).app P).op) ((δ q).app (op P))
  /-- `G`-homotopic maps induce the same homomorphisms. -/
  homotopy : ∀ q {P Q : GSpacePair G} {f₀ f₁ : P ⟶ Q}, GHomotopic f₀ f₁ →
    (h q).map f₀.op = (h q).map f₁.op
  /-- Excision: `h^q(X, U) ≅ h^q(X ∖ A, U ∖ A)` if the closure of `A` lies in the interior
  of `U`. -/
  excision : ∀ q (P : GSpacePair G) (A : Set P.carrier) (hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A),
    closure A ⊆ interior P.sub → Function.Bijective ((h q).map (P.exciseIncl A hA).op)

variable {G}

/-- **The dimension axiom**: `h_q(G/H) = 0` for all subgroups `H` and `q ≠ 0`. A theory with this
property is called ordinary. -/
def EquivariantHomologyTheory.IsOrdinary (E : EquivariantHomologyTheory.{u, w} G) : Prop :=
  ∀ (q : ℤ) (H : Subgroup G), q ≠ 0 → Subsingleton ((E.h q).obj (discrete (G ⧸ H)))

/-- **The dimension axiom** for cohomology: `h^q(G/H) = 0` for all subgroups `H` and `q ≠ 0`. -/
def EquivariantCohomologyTheory.IsOrdinary (E : EquivariantCohomologyTheory.{u, w} G) : Prop :=
  ∀ (q : ℤ) (H : Subgroup G), q ≠ 0 → Subsingleton ((E.h q).obj (op (discrete (G ⧸ H))))

/-- The connecting homomorphism `h_{q+1}(S × X, S × A) → h_q(S × A, ∅)` of the theory
`h_*[S] = h_*(S × (−))`. -/
def EquivariantHomologyTheory.δProd (E : EquivariantHomologyTheory.{u, w} G) (q : ℤ)
    (S : Action FintypeCat.{u} G) (P : GSpacePair G) :
    (E.h (q + 1)).obj ((setProd.obj S).obj P) ⟶
      (E.h q).obj ((setProd.obj S).obj ((absSub G).obj P)) :=
  (E.δ q).app ((setProd.obj S).obj P) ≫ (E.h q).map (prodAbsSubIso S P).hom

/-- The connecting homomorphism `h^q(S × A, ∅) → h^{q+1}(S × X, S × A)` of the theory
`h^*[S] = h^*(S × (−))`. -/
def EquivariantCohomologyTheory.δProd (E : EquivariantCohomologyTheory.{u, w} G) (q : ℤ)
    (S : Action FintypeCat.{u} G) (P : GSpacePair G) :
    (E.h q).obj (op ((setProd.obj S).obj ((absSub G).obj P))) ⟶
      (E.h (q + 1)).obj (op ((setProd.obj S).obj P)) :=
  (E.h q).map (prodAbsSubIso S P).hom.op ≫ (E.δ q).app (op ((setProd.obj S).obj P))

/-- **A Mackey structure on an equivariant homology theory** (tom Dieck, *Transformation Groups*,
p. 163): a contravariant functor `h^!_*[?]` from finite `G`-sets to equivariant homology theories
with `h^!_n[S](X, A) = h_n(S × X, S × A)`, such that `S ↦ h_n(S × X, S × A)` with the two kinds of
induced maps is a Mackey functor for all `n` and `(X, A)`. The induced maps `f^!` are natural in
`(X, A)` and commute with the connecting homomorphisms. -/
structure EquivariantHomologyTheory.MackeyStructure (E : EquivariantHomologyTheory.{u, w} G) where
  /-- The maps `f^! : h_q(T × X, T × A) → h_q(S × X, S × A)` for `f : S → T`. -/
  transfer : ∀ (q : ℤ) {S T : Action FintypeCat.{u} G}, (S ⟶ T) →
    (setProd.obj T ⋙ E.h q ⟶ setProd.obj S ⋙ E.h q)
  transfer_id : ∀ q S, transfer q (𝟙 S) = 𝟙 _
  transfer_comp : ∀ q {S T U : Action FintypeCat.{u} G} (f : S ⟶ T) (g : T ⟶ U),
    transfer q (f ≫ g) = transfer q g ≫ transfer q f
  /-- The maps `f^!` are morphisms of homology theories. -/
  transfer_δ : ∀ q {S T : Action FintypeCat.{u} G} (f : S ⟶ T) (P : GSpacePair G),
    (transfer (q + 1) f).app P ≫ E.δProd q S P =
      E.δProd q T P ≫ (transfer q f).app ((absSub G).obj P)
  /-- The Mackey axiom (9.2). -/
  mackey : ∀ q {U S T V : Action FintypeCat.{u} G} {F : U ⟶ S} {H : U ⟶ T} {h : S ⟶ V}
    {f : T ⟶ V}, IsPullback F H h f → ∀ P : GSpacePair G,
      (transfer q H).app P ≫ (E.h q).map ((setProd.map F).app P) =
        (E.h q).map ((setProd.map f).app P) ≫ (transfer q h).app P
  /-- Additivity (9.3). -/
  additive : ∀ q {S T : Action FintypeCat.{u} G} (c : BinaryCofan S T), IsColimit c →
    ∀ P : GSpacePair G, Function.Bijective fun x : (E.h q).obj ((setProd.obj c.pt).obj P) =>
      ((transfer q c.inl).app P x, (transfer q c.inr).app P x)

/-- **A Mackey structure on an equivariant cohomology theory**: a covariant functor from finite
`G`-sets to equivariant cohomology theories, with values `h^n(S × X, S × A)`, such that
`S ↦ h^n(S × X, S × A)` with the two kinds of induced maps is a Mackey functor for all `n` and
`(X, A)`. -/
structure EquivariantCohomologyTheory.MackeyStructure
    (E : EquivariantCohomologyTheory.{u, w} G) where
  /-- The maps `f_! : h^q(S × X, S × A) → h^q(T × X, T × A)` for `f : S → T`. -/
  transfer : ∀ (q : ℤ) {S T : Action FintypeCat.{u} G}, (S ⟶ T) →
    ((setProd.obj S).op ⋙ E.h q ⟶ (setProd.obj T).op ⋙ E.h q)
  transfer_id : ∀ q S, transfer q (𝟙 S) = 𝟙 _
  transfer_comp : ∀ q {S T U : Action FintypeCat.{u} G} (f : S ⟶ T) (g : T ⟶ U),
    transfer q (f ≫ g) = transfer q f ≫ transfer q g
  /-- The maps `f_!` are morphisms of cohomology theories. -/
  transfer_δ : ∀ q {S T : Action FintypeCat.{u} G} (f : S ⟶ T) (P : GSpacePair G),
    (transfer q f).app (op ((absSub G).obj P)) ≫ E.δProd q T P =
      E.δProd q S P ≫ (transfer (q + 1) f).app (op P)
  /-- The Mackey axiom (9.2). -/
  mackey : ∀ q {U S T V : Action FintypeCat.{u} G} {F : U ⟶ S} {H : U ⟶ T} {h : S ⟶ V}
    {f : T ⟶ V}, IsPullback F H h f → ∀ P : GSpacePair G,
      (E.h q).map ((setProd.map H).app P).op ≫ (transfer q F).app (op P) =
        (transfer q f).app (op P) ≫ (E.h q).map ((setProd.map h).app P).op
  /-- Additivity (9.3). -/
  additive : ∀ q {S T : Action FintypeCat.{u} G} (c : BinaryCofan S T), IsColimit c →
    ∀ P : GSpacePair G, Function.Bijective fun x : (E.h q).obj (op ((setProd.obj c.pt).obj P)) =>
      ((E.h q).map ((setProd.map c.inl).app P).op x, (E.h q).map ((setProd.map c.inr).app P).op x)

/-- The Mackey functor `S ↦ h_q(S × X, S × A)` of a homology theory with a Mackey structure. -/
def EquivariantHomologyTheory.MackeyStructure.mackeyFunctor
    {E : EquivariantHomologyTheory.{u, w} G} (μ : E.MackeyStructure) (q : ℤ) (P : GSpacePair G) :
    MackeyFunctor.{u, w, u} G where
  obj S := (E.h q).obj ((setProd.obj S).obj P)
  push f := ((E.h q).map ((setProd.map f).app P)).hom.toAddMonoidHom
  pull f := ((μ.transfer q f).app P).hom.toAddMonoidHom
  push_id S := AddMonoidHom.ext fun x =>
    ConcreteCategory.congr_hom ((E.h q).map_id ((setProd.obj S).obj P)) x
  push_comp f g := AddMonoidHom.ext fun x => ConcreteCategory.congr_hom
    ((E.h q).map_comp ((setProd.map f).app P) ((setProd.map g).app P)) x
  pull_id S := AddMonoidHom.ext fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (μ.transfer_id q S) P) x
  pull_comp f g := AddMonoidHom.ext fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (μ.transfer_comp q f g) P) x
  mackey h := AddMonoidHom.ext fun x => ConcreteCategory.congr_hom (μ.mackey q h P) x
  additive c hc := μ.additive q c hc P

/-- The Mackey functor `S ↦ h^q(S × X, S × A)` of a cohomology theory with a Mackey structure. -/
def EquivariantCohomologyTheory.MackeyStructure.mackeyFunctor
    {E : EquivariantCohomologyTheory.{u, w} G} (μ : E.MackeyStructure) (q : ℤ) (P : GSpacePair G) :
    MackeyFunctor.{u, w, u} G where
  obj S := (E.h q).obj (op ((setProd.obj S).obj P))
  push f := ((μ.transfer q f).app (op P)).hom.toAddMonoidHom
  pull f := ((E.h q).map ((setProd.map f).app P).op).hom.toAddMonoidHom
  push_id S := AddMonoidHom.ext fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (μ.transfer_id q S) (op P)) x
  push_comp f g := AddMonoidHom.ext fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (μ.transfer_comp q f g) (op P)) x
  pull_id S := AddMonoidHom.ext fun x =>
    ConcreteCategory.congr_hom ((E.h q).map_id (op ((setProd.obj S).obj P))) x
  pull_comp f g := AddMonoidHom.ext fun x => ConcreteCategory.congr_hom
    ((E.h q).map_comp ((setProd.map g).app P).op ((setProd.map f).app P).op) x
  mackey h := AddMonoidHom.ext fun x => ConcreteCategory.congr_hom (μ.mackey q h P) x
  additive c hc := μ.additive q c hc P

end TopComb
