module

public import TopComb.PosetTowers.Basic
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Homology of a three-term segment

In the conventions of Definition 18 of arXiv:2505.08755 a segment consists of
an incoming and an outgoing map whose composite vanishes. Its homology is
the pointwise quotient of cycles by boundaries with the induced transitions.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules
open scoped Classical

universe u

namespace TopComb.PosetTowers

variable {P : Type u} [Preorder P] {k : Type} [Field k]

variable {X Y Z : Diagram P k}

/-- Cokernel of a map of persistence modules in explicit quotient coordinates. -/
def coker (f : X ⟶ Y) : Diagram P k where
  obj s := ModuleCat.of k (Y.obj s ⧸ LinearMap.range (f.app s).hom)
  map {s t} h := ModuleCat.ofHom <| (LinearMap.range (f.app s).hom).mapQ
    (LinearMap.range (f.app t).hom) (structureMap Y (leOfHom h)) (by
      rintro _ ⟨x, rfl⟩
      exact ⟨_, app_structureMap f (leOfHom h) x⟩)
  map_id s := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := (LinearMap.range (f.app s).hom).mkQ_surjective x
    exact congrArg (LinearMap.range (f.app s).hom).mkQ (structureMap_refl Y s x)
  map_comp {s t u} g h := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := (LinearMap.range (f.app s).hom).mkQ_surjective x
    exact congrArg (LinearMap.range (f.app u).hom).mkQ
      (structureMap_structureMap Y (leOfHom g) (leOfHom h) x).symm

/-- Projection to the cokernel. -/
def quotient (f : X ⟶ Y) : Y ⟶ coker f :=
  homMk _ _ (fun s => (LinearMap.range (f.app s).hom).mkQ) fun _ _ => rfl

theorem quotient_onto (f : X ⟶ Y) : Onto (quotient f) :=
  fun s => (LinearMap.range (f.app s).hom).mkQ_surjective

theorem quotient_exact (f : X ⟶ Y) : Exact f (quotient f) :=
  fun _ => (Submodule.ker_mkQ _).symm

/-- An exact sequence ending in a surjective map identifies the cokernel
with the target as persistence modules. -/
def cokerIso {f : X ⟶ Y} {g : Y ⟶ Z} (he : Exact f g) (hs : Onto g) : coker f ≅ Z := by
  let e (s : P) : (coker f).obj s ≃ₗ[k] Z.obj s :=
    (Submodule.quotEquivOfEq _ _ (he s)).trans ((g.app s).hom.quotKerEquivOfSurjective (hs s))
  refine NatIso.ofComponents (fun s => (e s).toModuleIso) ?_
  intro s t h
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨y, rfl⟩ := quotient_onto f s x
  exact app_structureMap g (leOfHom h) y

/-- A chain complex segment, with `C` its middle term. -/
structure Segment (P : Type u) [Preorder P] (k : Type) [Field k] where
  /-- Right term. -/
  R : Diagram P k
  /-- Middle term. -/
  C : Diagram P k
  /-- Left term. -/
  L : Diagram P k
  /-- Incoming differential. -/
  d : R ⟶ C
  /-- Outgoing differential. -/
  e : C ⟶ L
  zero : ∀ s x, (e.app s).hom ((d.app s).hom x) = 0

namespace Segment

variable (S : Segment P k)

/-- Cycle module. -/
abbrev cycles := ker S.e

/-- Incoming differential with codomain restricted to cycles. -/
def boundaries : S.R ⟶ S.cycles := toKer S.d S.e S.zero

/-- Persistent homology of the segment. -/
def homology := coker S.boundaries

/-- Projection of cycles to homology. -/
def π : S.cycles ⟶ S.homology := quotient S.boundaries

theorem π_onto : Onto S.π := quotient_onto _

theorem π_exact : Exact S.boundaries S.π := quotient_exact _

end Segment

end TopComb.PosetTowers
