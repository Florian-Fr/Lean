module

public import TopComb.BigradedReduction.Presentation

/-!
# Presentations and isomorphisms of persistence modules

The grade-wise exactness condition on a presentation is equivalent to a natural
isomorphism between its cokernel and the module being presented.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace TopComb.BigradedReduction.Boundary

open PersistenceModules

universe u

variable {K : Type u} [Field K] {I J : Type} [Fintype J]
  {P : Boundary K I J} {V W : Persistence K}

/-- Transfer a presentation along a natural isomorphism of persistence modules. -/
def Presentation.transport (p : P.Presentation V) (e : V ≅ W) : P.Presentation W where
  proj g := (e.hom.app g).hom.comp (p.proj g)
  natural h x hx := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← app_structureMap, p.natural h x hx]
  onto g w := by
    obtain ⟨x, hx, he⟩ := p.onto g ((e.app g).toLinearEquiv.symm w)
    refine ⟨x, hx, ?_⟩
    change (e.app g).toLinearEquiv (p.proj g x) = w
    rw [he, LinearEquiv.apply_symm_apply]
  exact_at g x hx := by
    change (e.app g).toLinearEquiv (p.proj g x) = 0 ↔ _
    rw [map_eq_zero_iff _ (e.app g).toLinearEquiv.injective, p.exact_at g x hx]

/-- The surjection induces an isomorphism in every grade. -/
def Presentation.component (p : P.Presentation V) (g : Grade) :
    (piece K P.row g ⧸ P.imageAt g) ≃ₗ[K] V.obj g := by
  let f := (p.proj g).comp (piece K P.row g).subtype
  have h : P.imageAt g ≤ LinearMap.ker f :=
    fun x hx ↦ (p.exact_at g x.val x.property).mpr ((P.mem_imageAt g x).mp hx)
  refine LinearEquiv.ofBijective ((P.imageAt g).liftQ f h) ⟨?_, ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    obtain ⟨x, rfl⟩ := (P.imageAt g).mkQ_surjective y
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((P.mem_imageAt g x).mpr ((p.exact_at g x.val x.property).mp hy))
  · intro v
    obtain ⟨x, hx, he⟩ := p.onto g v
    exact ⟨(P.imageAt g).mkQ ⟨x, hx⟩, he⟩

/-- These component maps commute with the persistence maps. -/
def Presentation.iso (p : P.Presentation V) : P.homology ≅ V :=
  NatIso.ofComponents (fun g ↦ (p.component g).toModuleIso) (by
    intro g t h
    ext x
    obtain ⟨x, rfl⟩ := (P.imageAt g).mkQ_surjective x
    exact (p.natural (leOfHom h) x.val x.property).symm)

/-- A matrix presents a module exactly when its graded cokernel is isomorphic to it. -/
theorem presentation_iff_iso :
    Nonempty (P.Presentation V) ↔ Nonempty (P.homology ≅ V) :=
  ⟨fun ⟨p⟩ ↦ ⟨p.iso⟩, fun ⟨e⟩ ↦ ⟨P.presentation.transport e⟩⟩

end TopComb.BigradedReduction.Boundary
