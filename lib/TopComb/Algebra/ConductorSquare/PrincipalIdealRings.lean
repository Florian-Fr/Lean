module

public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# The Picard group of a principal ideal ring

Every invertible module over a commutative ring in which all ideals are principal is free of rank
one. The ring may have zero divisors; an example is a finite product of copies of `ℤ`.

* `TopComb.nonempty_linearEquiv_of_isPrincipalIdealRing`: the modules;
* `TopComb.subsingleton_pic_of_isPrincipalIdealRing`: the Picard group.
-/

@[expose] public section

universe u v

namespace TopComb

open CommRing

/-- An invertible module over a principal ideal ring is isomorphic to the ring. -/
theorem nonempty_linearEquiv_of_isPrincipalIdealRing (R : Type u) [CommRing R]
    [IsPrincipalIdealRing R] (M : Type v) [AddCommGroup M] [Module R M] [Module.Invertible R M] :
    Nonempty (M ≃ₗ[R] R) := by
  obtain ⟨I, ⟨e⟩⟩ := Module.Invertible.exists_linearEquiv_ideal R M
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I).principal
  have h1 : a ∈ I := by
    rw [ha]
    exact Submodule.mem_span_singleton_self a
  let f : R →ₗ[R] M := e.symm.toLinearMap ∘ₗ LinearMap.toSpanSingleton R I ⟨a, h1⟩
  have hf : Function.Surjective f := by
    intro m
    have h2 : ((e m : I) : R) ∈ Submodule.span R {a} := ha ▸ (e m).2
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h2
    refine ⟨r, e.injective ((e.apply_symm_apply _).trans (Subtype.ext ?_))⟩
    exact hr
  exact ⟨(LinearEquiv.ofBijective f (Module.Invertible.bijective_of_surjective hf)).symm⟩

/-- **The Picard group of a principal ideal ring is trivial.** -/
theorem subsingleton_pic_of_isPrincipalIdealRing (R : Type u) [CommRing R]
    [IsPrincipalIdealRing R] : Subsingleton (Pic R) :=
  Pic.subsingleton_iff.2 fun M _ _ _ ↦
    have ⟨e⟩ := nonempty_linearEquiv_of_isPrincipalIdealRing R M
    .of_equiv e.symm

end TopComb
