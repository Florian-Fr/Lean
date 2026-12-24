module

public import TopComb.Mackey.OrdinaryTheory.HomologyMaps
public import TopComb.Mackey.BredonHomology.BredonTheory
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Category.ModuleCat.Ulift

/-!
# Equivariant homology theories from chain complexes

A functor `F` from pairs of `G`-spaces to chain complexes of abelian groups, such that the
sequences `0 → F(A, ∅) → F(X, ∅) → F(X, A) → 0` are exact, `G`-homotopic maps induce the same
homomorphisms in homology and excisions induce isomorphisms in homology, defines an equivariant
homology theory in the sense of T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (9.1).
A natural transformation of such functors defines a natural transformation of theories.

* `HomologicalFunctor F`: the hypotheses on `F`;
* `EquivariantHomologyTheory.ofChains`: the homology theory `(X, A) ↦ H_*(F(X, A))`;
* `EquivariantHomologyTheory.Transformation.ofChains`: the transformation of theories induced by a
  natural transformation of functors;
* `HomologicalFunctor.quasiIsoClass`: the pairs on which a natural transformation is a
  quasi-isomorphism form a class closed under homotopy equivalence, excision and exact sequences.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

namespace TopComb

universe u w w'

variable {G : Type u} [Group G]

open GSpacePair

/-- The hypotheses on a functor from pairs of `G`-spaces to chain complexes under which its
homology is an equivariant homology theory. -/
structure HomologicalFunctor (F : GSpacePair G ⥤ ChainComplex (ModuleCat.{w} ℤ) ℕ) : Prop where
  comp_zero : ∀ P : GSpacePair G, F.map P.inclMap ≫ F.map P.toPairMap = 0
  /-- The sequence `0 → F(A, ∅) → F(X, ∅) → F(X, A) → 0` is exact. -/
  shortExact : ∀ P : GSpacePair G, (ShortComplex.mk _ _ (comp_zero P)).ShortExact
  /-- Homotopy invariance. -/
  homotopy : ∀ {P Q : GSpacePair G} {f₀ f₁ : P ⟶ Q}, GHomotopic f₀ f₁ → ∀ n,
    HomologicalComplex.homologyMap (F.map f₀) n = HomologicalComplex.homologyMap (F.map f₁) n
  /-- Excision. -/
  excision : ∀ (P : GSpacePair G) (A : Set P.carrier) (hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A),
    closure A ⊆ interior P.sub → QuasiIso (F.map (P.exciseIncl A hA))

namespace HomologicalFunctor

variable {F F' : GSpacePair G ⥤ ChainComplex (ModuleCat.{w} ℤ) ℕ} (hF : HomologicalFunctor F)
  (hF' : HomologicalFunctor F')

/-- The homology of `F` in degree `n`. -/
abbrev homology (F : GSpacePair G ⥤ ChainComplex (ModuleCat.{w} ℤ) ℕ) (n : ℕ) :
    GSpacePair G ⥤ ModuleCat.{w} ℤ :=
  F ⋙ HomologicalComplex.homologyFunctor _ _ n

include hF in
/-- A functor isomorphic to a homological functor is homological. -/
theorem of_iso (e : F ≅ F') : HomologicalFunctor F' := by
  have h0 : ∀ P : GSpacePair G, F'.map P.inclMap ≫ F'.map P.toPairMap = 0 := fun P => by
    rw [← cancel_epi (e.hom.app _), ← Category.assoc, ← e.hom.naturality,
      Category.assoc, ← e.hom.naturality, ← Category.assoc, hF.comp_zero, zero_comp,
        Limits.comp_zero]
  refine ⟨h0, fun P => ?_, fun {P Q f₀ f₁} h n => ?_, fun P A hA h => ?_⟩
  · exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk (e.app _) (e.app _) (e.app _)
      (e.hom.naturality P.inclMap).symm (e.hom.naturality P.toPairMap).symm) (hF.shortExact P)
  · have h1 : ∀ f : P ⟶ Q, HomologicalComplex.homologyMap (F'.map f) n =
        HomologicalComplex.homologyMap (e.inv.app P) n ≫
          HomologicalComplex.homologyMap (F.map f) n ≫
            HomologicalComplex.homologyMap (e.hom.app Q) n := fun f => by
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
        e.hom.naturality, ← Category.assoc, e.inv_hom_id_app, Category.id_comp]
    rw [h1, h1, hF.homotopy h]
  · have h1 := hF.excision P A hA h
    have h2 : F'.map (P.exciseIncl A hA) =
        e.inv.app _ ≫ F.map (P.exciseIncl A hA) ≫ e.hom.app _ := by
      rw [e.hom.naturality, ← Category.assoc, e.inv_hom_id_app, Category.id_comp]
    rw [h2]
    infer_instance

include hF in
/-- The composite of a homological functor with the embedding of the category of abelian groups into
a larger universe is homological. -/
theorem ulift : HomologicalFunctor
    (F ⋙ (ModuleCat.uliftFunctor.{w', w} ℤ).mapHomologicalComplex (ComplexShape.down ℕ)) := by
  let U := ModuleCat.uliftFunctor.{w', w} ℤ
  let U' := U.mapHomologicalComplex (ComplexShape.down ℕ)
  have h0 : ∀ P : GSpacePair G,
      (F ⋙ U').map P.inclMap ≫ (F ⋙ U').map P.toPairMap = 0 := fun P => by
    have h := congrArg U'.map (hF.comp_zero P)
    rw [Functor.map_comp, Functor.map_zero] at h
    exact h
  refine ⟨h0, fun P => ?_, fun {P Q f₀ f₁} h n => ?_, fun P A hA h => ?_⟩
  · refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
    exact ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
      (hF.shortExact P) n).map_of_exact U
  · have h1 : ∀ f : P ⟶ Q, HomologicalComplex.homologyMap ((F ⋙ U').map f) n =
        ((((F.obj P).sc n).mapHomologyIso U).hom ≫
          U.map (HomologicalComplex.homologyMap (F.map f) n)) ≫
            (((F.obj Q).sc n).mapHomologyIso U).inv := fun f => by
      rw [Iso.eq_comp_inv]
      exact ShortComplex.mapHomologyIso_hom_naturality
        ((HomologicalComplex.shortComplexFunctor _ _ n).map (F.map f)) U
    rw [h1, h1, hF.homotopy h]
  · have := hF.excision P A hA h
    exact HomologicalComplex.quasiIso_map_of_preservesHomology _ U

/-- **The connecting homomorphism** `δ : H_{n+1}(F(X, A)) → H_n(F(A, ∅))`. -/
def δ (n : ℕ) : homology F (n + 1) ⟶ absSub G ⋙ homology F n where
  app P := (hF.shortExact P).δ (n + 1) n rfl
  naturality P Q h := by
    let φ : ShortComplex.mk _ _ (hF.comp_zero P) ⟶ ShortComplex.mk _ _ (hF.comp_zero Q) :=
      { τ₁ := F.map ((absSub G).map h)
        τ₂ := F.map ((absSpace G).map h)
        τ₃ := F.map h
        comm₁₂ := map_comp_eq_map_comp F ((subToSpace G).naturality h)
        comm₂₃ := map_comp_eq_map_comp F ((spaceToPair G).naturality h) }
    exact (HomologicalComplex.HomologySequence.δ_naturality φ (hF.shortExact P) (hF.shortExact Q)
      (n + 1) n rfl).symm

theorem exact_sub (n : ℕ) (P : GSpacePair G) :
    Function.Exact ((hF.δ n).app P) ((homology F n).map ((subToSpace G).app P)) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((hF.shortExact P).homology_exact₁ (n + 1) n rfl)

include hF in
theorem exact_space (n : ℕ) (P : GSpacePair G) :
    Function.Exact ((homology F n).map ((subToSpace G).app P))
      ((homology F n).map ((spaceToPair G).app P)) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((hF.shortExact P).homology_exact₂ n)

theorem exact_pair (n : ℕ) (P : GSpacePair G) :
    Function.Exact ((homology F (n + 1)).map ((spaceToPair G).app P)) ((hF.δ n).app P) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((hF.shortExact P).homology_exact₃ (n + 1) n rfl)

include hF in
theorem surjective_zero (P : GSpacePair G) :
    Function.Surjective ((homology F 0).map ((spaceToPair G).app P)) := by
  have h : Epi ((F.map P.toPairMap).f 0) :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).1 (hF.shortExact P) 0).epi_g
  exact (ModuleCat.epi_iff_surjective _).1
    (HomologicalComplex.epi_homologyMap_of_epi_of_not_rel (F.map P.toPairMap) 0 (by simp))

/-- The connecting homomorphisms in all integral degrees. -/
def δInt : ∀ q : ℤ, extendFunctorsByZero (homology F) (q + 1) ⟶
    absSub G ⋙ extendFunctorsByZero (homology F) q
  | Int.ofNat n => hF.δ n
  | Int.negSucc _ => 0

end HomologicalFunctor

namespace EquivariantHomologyTheory

variable {F F' : GSpacePair G ⥤ ChainComplex (ModuleCat.{w} ℤ) ℕ} (hF : HomologicalFunctor F)
  (hF' : HomologicalFunctor F')

/-- **The homology theory of a homological functor**, extended by zero to negative degrees. -/
def ofChains : EquivariantHomologyTheory.{u, w} G where
  h := extendFunctorsByZero (HomologicalFunctor.homology F)
  δ := hF.δInt
  exact_sub
    | Int.ofNat n, P => hF.exact_sub n P
    | Int.negSucc _, _ => exact_of_subsingleton subsingleton_punit subsingleton_punit _ _
  exact_space
    | Int.ofNat n, P => hF.exact_space n P
    | Int.negSucc _, _ => exact_of_subsingleton subsingleton_punit subsingleton_punit _ _
  exact_pair
    | Int.ofNat n, P => hF.exact_pair n P
    | Int.negSucc 0, P => exact_of_surjective subsingleton_punit _ _ (hF.surjective_zero P)
    | Int.negSucc (_ + 1), _ => exact_of_subsingleton subsingleton_punit subsingleton_punit _ _
  homotopy q _ _ _ _ H := match q with
    | Int.ofNat n => hF.homotopy H n
    | Int.negSucc _ => rfl
  excision
    | Int.ofNat n, P, A, hA, h => (ConcreteCategory.isIso_iff_bijective _).1
        ((quasiIsoAt_iff_isIso_homologyMap _ n).1 ((hF.excision P A hA h).quasiIsoAt n))
    | Int.negSucc _, _, _, _, _ => Function.bijective_id

namespace Transformation

/-- The homomorphisms on homology induced by a natural transformation, in all degrees. -/
def ofChainsApp (τ : F ⟶ F') : ∀ (q : ℤ) (P : GSpacePair G),
    ((ofChains hF).h q).obj P →+ ((ofChains hF').h q).obj P
  | Int.ofNat n, P => (HomologicalComplex.homologyMap (τ.app P) n).hom.toAddMonoidHom
  | Int.negSucc _, _ => AddMonoidHom.id PUnit

/-- **The transformation of homology theories induced by a natural transformation of homological
functors.** -/
def ofChains (τ : F ⟶ F') : Transformation (ofChains hF) (ofChains hF') where
  app := ofChainsApp hF hF' τ
  naturality q P Q f x := by
    cases q with
    | ofNat n =>
      have h := congrArg (fun φ => HomologicalComplex.homologyMap φ n) (τ.naturality f)
      simp only [HomologicalComplex.homologyMap_comp] at h
      exact ConcreteCategory.congr_hom h x
    | negSucc n => exact Subsingleton.elim (α := PUnit) _ _
  app_δ
    | Int.ofNat n, P, x => by
      let φ : ShortComplex.mk _ _ (hF.comp_zero P) ⟶ ShortComplex.mk _ _ (hF'.comp_zero P) :=
        { τ₁ := τ.app _
          τ₂ := τ.app _
          τ₃ := τ.app _
          comm₁₂ := (τ.naturality P.inclMap).symm
          comm₂₃ := (τ.naturality P.toPairMap).symm }
      exact ConcreteCategory.congr_hom (HomologicalComplex.HomologySequence.δ_naturality φ
        (hF.shortExact P) (hF'.shortExact P) (n + 1) n rfl) x
    | Int.negSucc _, _, _ => Subsingleton.elim (α := PUnit) _ _

theorem bijective_ofChains_iff (τ : F ⟶ F') (P : GSpacePair G) :
    (∀ q, Function.Bijective ((ofChains hF hF' τ).app q P)) ↔ QuasiIso (τ.app P) := by
  rw [quasiIso_iff]
  constructor
  · intro h n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have h1 : Function.Bijective (HomologicalComplex.homologyMap (τ.app P) n) := h (Int.ofNat n)
    exact (ConcreteCategory.isIso_iff_bijective _).2 h1
  · intro h q
    cases q with
    | ofNat n =>
      have h1 : Function.Bijective (HomologicalComplex.homologyMap (τ.app P) n) :=
        (ConcreteCategory.isIso_iff_bijective _).1
          ((quasiIsoAt_iff_isIso_homologyMap _ n).1 (h n))
      exact h1
    | negSucc n => exact Function.bijective_id

end Transformation

end EquivariantHomologyTheory

open EquivariantHomologyTheory in
/-- **The pairs on which a natural transformation of homological functors is a quasi-isomorphism**
form a class closed under homotopy equivalence, excision and exact sequences. -/
theorem HomologicalFunctor.quasiIsoClass
    {F F' : GSpacePair G ⥤ ChainComplex (ModuleCat.{w} ℤ) ℕ} (hF : HomologicalFunctor F)
    (hF' : HomologicalFunctor F') (τ : F ⟶ F') : ExcisiveClass fun P => QuasiIso (τ.app P) := by
  have h := (Transformation.ofChains hF hF' τ).excisiveClass
  simpa only [Transformation.bijective_ofChains_iff] using h

namespace MackeyFunctor

variable [Finite G] (M : MackeyFunctor.{u, u, u} G)

/-- The Bredon chain complexes form a homological functor. -/
theorem homologicalFunctor_bredonChains : HomologicalFunctor M.bredonChains where
  comp_zero P := (M.bredonSequence P).zero
  shortExact P := M.shortExact_bredonSequence P
  homotopy H n := M.bredonHomology_map_eq H n
  excision P A hA h := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact M.isIso_bredonHomology_excision P A hA h n

theorem ofChains_bredonChains :
    EquivariantHomologyTheory.ofChains M.homologicalFunctor_bredonChains =
      M.bredonHomologyTheory := by
  have h : M.homologicalFunctor_bredonChains.δInt = M.bredonδInt :=
    funext fun q => by cases q <;> rfl
  unfold EquivariantHomologyTheory.ofChains bredonHomologyTheory
  congr

end MackeyFunctor

end TopComb
