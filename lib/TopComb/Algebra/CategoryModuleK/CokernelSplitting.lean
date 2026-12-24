module

public import TopComb.Algebra.CategoryModules.EISplittingCokernel
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The splitting functors and the cokernels `Cok_x`

Let `Γ` be an EI-category and let `Cok_x M` be the cokernel of the natural map `E_x Res_x M → M`,
see (11.19) of Chapter I of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987). The proof of
(11.29) uses the values of the splitting functors `S_y` on `Cok_x M`: they are zero if `y ≅ x`, and
`S_y M` if `y` is not isomorphic to `x`. We show this for every `RΓ`-module `M`.

* `splitting_map_isIso_of_exact`: `S_y` maps `M → C` to an isomorphism if `K → M → C → 0` is exact
  and `S_y K = 0`;
* `splitting_pointCokernel_isZero`: `S_y Cok_x M = 0` for `y ≅ x`;
* `splittingPointCokernelIso`: the natural isomorphism `S_y M ≅ S_y Cok_x M` for `y ≇ x`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits

universe u

namespace TopComb

variable {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ] [IsEICategory Γ]

/-- Let `K → M → C → 0` be exact. If `S_y K = 0`, then `S_y M → S_y C` is an isomorphism. -/
theorem splitting_map_isIso_of_exact {S : ShortComplex (Γᵒᵖ ⥤ ModuleCat.{u} R)} (h : S.Exact)
    [Epi S.g] (y : Γ) (hz : IsZero ((splitting R y).obj S.X₁)) :
    IsIso ((splitting R y).map S.g) := by
  have hsurj (z : Γᵒᵖ) : Function.Surjective (S.g.app z) :=
    (ModuleCat.epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app S.g).1 inferInstance z)
  have hex (m : S.X₂.obj (op y)) (hm : S.g.app (op y) m = 0) : ∃ n, S.f.app (op y) n = m :=
    (ShortComplex.moduleCat_exact_iff _).1 (h.map ((evaluation _ _).obj (op y))) m hm
  have hK : singularPart S.X₁ y = ⊤ := by
    have h1 := ModuleCat.isZero_iff_subsingleton.1
      ((Functor.isZero_iff _).1 hz (op (pointObj y)))
    exact Submodule.Quotient.subsingleton_iff.1 h1
  rw [NatTrans.isIso_iff_isIso_app]
  intro z
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    obtain ⟨m, rfl⟩ := (singularPart S.X₂ y).mkQ_surjective a
    have ha' : S.g.app (op y) m ∈ singularPart S.X₃ y :=
      (Submodule.Quotient.mk_eq_zero _).1 ha
    -- the singular part of the quotient is the image of the singular part
    have hle : singularPart S.X₃ y ≤ (singularPart S.X₂ y).map (S.g.app (op y)).hom := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨t, f, hf, n, rfl⟩
      obtain ⟨n', rfl⟩ := hsurj (op t) n
      exact ⟨S.X₂.map f.op n', map_mem_singularPart _ f hf n',
        ConcreteCategory.congr_hom (S.g.naturality f.op) n'⟩
    obtain ⟨m', hm', he⟩ := hle ha'
    obtain ⟨n, hn⟩ := hex (m - m') ((map_sub _ m m').trans (sub_eq_zero.2 he.symm))
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    rw [← sub_add_cancel m m', ← hn]
    exact add_mem (singularPart_le_comap_app S.f y (hK ▸ Submodule.mem_top)) hm'
  · intro a
    obtain ⟨m, rfl⟩ := (singularPart S.X₃ y).mkQ_surjective a
    obtain ⟨n, rfl⟩ := hsurj (op y) m
    exact ⟨(singularPart S.X₂ y).mkQ n, rfl⟩

/-- If `M(y) = 0`, then `S_y M = 0`. -/
theorem splitting_isZero_of_subsingleton (M : Γᵒᵖ ⥤ ModuleCat.{u} R) (y : Γ)
    [Subsingleton (M.obj (op y))] : IsZero ((splitting R y).obj M) :=
  (Functor.isZero_iff _).2 fun _ => ModuleCat.isZero_iff_subsingleton.2
    (Function.Surjective.subsingleton (singularPart M y).mkQ_surjective)

/-- `S_y Cok_x M = 0` if `y` is isomorphic to `x`. -/
theorem splitting_pointCokernel_isZero {x y : Γ} (e : y ≅ x) (M : Γᵒᵖ ⥤ ModuleCat.{u} R) :
    IsZero ((splitting R y).obj ((pointCokernel R x).obj M)) := by
  have h := pointCokernel_zero_at_point (R := R) x M
  have : Subsingleton (((pointCokernel R x).obj M).obj (op y)) :=
    ((pointCokernel R x).obj M |>.mapIso e.op).toLinearEquiv.symm.toEquiv.subsingleton
  exact splitting_isZero_of_subsingleton _ y

/-- The quotient map induces an isomorphism `S_y M ≅ S_y Cok_x M` if `y` is not isomorphic to `x`.
-/
theorem splitting_pointQuotient_isIso {x y : Γ} (h : IsEmpty (y ≅ x))
    (M : Γᵒᵖ ⥤ ModuleCat.{u} R) :
    IsIso ((splitting R y).map ((pointQuotient R x).app M)) := by
  have he := pointCokernel_exact (R := R) x M
  have : Epi (ShortComplex.mk ((pointCounit R x).app M) ((pointQuotient R x).app M)
    (pointCounit_quotient x M)).g := he.2
  exact splitting_map_isIso_of_exact he.1 y ((Functor.isZero_iff _).2 fun _ =>
    ModuleCat.isZero_iff_subsingleton.2 (splitting_extension_subsingleton h _ _))

variable (R) in
/-- **The natural isomorphism `S_y M ≅ S_y Cok_x M`** for `y` not isomorphic to `x`. -/
def splittingPointCokernelIso {x y : Γ} (h : IsEmpty (y ≅ x)) :
    splitting R y ≅ pointCokernel R x ⋙ splitting R y := by
  have (M : Γᵒᵖ ⥤ ModuleCat.{u} R) :
      IsIso ((Functor.whiskerRight (pointQuotient R x) (splitting R y)).app M) :=
    splitting_pointQuotient_isIso h M
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight (pointQuotient R x) (splitting R y))
  exact asIso (Functor.whiskerRight (pointQuotient R x) (splitting R y))

theorem splittingPointCokernelIso_hom_app {x y : Γ} (h : IsEmpty (y ≅ x))
    (M : Γᵒᵖ ⥤ ModuleCat.{u} R) :
    (splittingPointCokernelIso R h).hom.app M =
      (splitting R y).map ((pointQuotient R x).app M) := rfl

end TopComb
