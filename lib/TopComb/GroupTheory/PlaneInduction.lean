module

public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
public import TauCeti.RepresentationTheory.Irreducible

/-!
# A dimension criterion for an induced irreducible representation

For an irreducible representation V of G, any nonzero subrepresentation W of
its restriction to H induces onto V. If the dimensions agree, induction gives
an isomorphism and W is itself irreducible. This form of the criterion works
over the reals without any hypothesis on the endomorphism division algebra.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open TauCeti CategoryTheory

variable {k : Type*} [Field k] {G : Type*} [Group G]

private def toIntertwiner (X Y : FDRep k G) :
    (X ⟶ Y) ≃ₗ[k] Representation.IntertwiningMap X.ρ Y.ρ :=
  (FDRep.forget₂HomLinearEquiv X Y).symm.trans (Rep.homLinearEquiv _ _)

variable {H : Subgroup G} [H.FiniteIndex] {V : FDRep k G} [Simple V]

private theorem induced_surjection {W : FDRep k H}
    {i : Representation.IntertwiningMap W.ρ (H.resFDRep V).ρ} (hi : i ≠ 0) :
    ∃ f : indFDRep W ⟶ V, Function.Surjective (toIntertwiner _ _ f).toLinearMap := by
  let e := (FDRep.indResFDRepHomEquiv W V).trans (toIntertwiner W (H.resFDRep V))
  let f := e.symm i
  have h : Representation.IsIrreducible V.ρ :=
    (FDRep.simple_iff_isIrreducible V).mp inferInstance
  refine ⟨f, (Representation.IsIrreducible.surjective_or_eq_zero
    (toIntertwiner _ _ f)).resolve_right ?_⟩
  intro hz
  exact hi ((map_eq_zero_iff e.symm e.symm.injective).mp
    ((map_eq_zero_iff (toIntertwiner _ _) (toIntertwiner _ _).injective).mp hz))

/-- The dimensions of a simple representation and any nonzero summand of
its restriction satisfy this index bound. -/
theorem finrank_le_index_mul {W : FDRep k H}
    {i : Representation.IntertwiningMap W.ρ (H.resFDRep V).ρ} (hi : i ≠ 0) :
    Module.finrank k V ≤ H.index * Module.finrank k W := by
  obtain ⟨f, hf⟩ := induced_surjection hi
  rw [← finrank_indFDRep]
  exact LinearMap.finrank_le_finrank_of_surjective hf

/-- Equality in the index bound detects a representation induced from H.
The inducing representation is simple. -/
theorem induced_of_finrank_le {W : FDRep k H}
    (i : Representation.IntertwiningMap W.ρ (H.resFDRep V).ρ)
    (hi : Function.Injective i) (hW : 0 < Module.finrank k W)
    (hd : H.index * Module.finrank k W ≤ Module.finrank k V) :
    Simple W ∧ Nonempty (indFDRep W ≅ V) := by
  have : Nontrivial W := Module.finrank_pos_iff.mp hW
  have hn : i ≠ 0 := by
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : W)
    exact hv (hi (by rw [h]; rfl))
  constructor
  · apply (FDRep.simple_iff_isIrreducible W).mpr
    apply IsSimpleOrder.mk
    intro S
    by_cases hs : S = ⊥
    · exact Or.inl hs
    right
    let j := i.comp S.subtype
    have hj : j ≠ 0 := by
      intro he
      apply hs
      apply Subrepresentation.ext
      rw [Subrepresentation.toSubmodule_bot]
      apply (Submodule.eq_bot_iff _).mpr
      intro v hv
      have hinj : Function.Injective j := by
        intro x y hxy
        apply S.subtype_injective
        apply hi
        simpa only [j, Representation.IntertwiningMap.comp_apply] using hxy
      exact congrArg Subtype.val (hinj (a₁ := ⟨v, hv⟩) (a₂ := 0) (by rw [he]; rfl))
    have hl := finrank_le_index_mul (V := V) (W := FDRep.of S.toRepresentation) (i := j) hj
    apply Subrepresentation.ext
    rw [Subrepresentation.toSubmodule_top]
    apply Submodule.eq_top_of_finrank_eq
    exact le_antisymm (Submodule.finrank_le _) (Nat.le_of_mul_le_mul_left
      (hd.trans hl) Subgroup.index_pos)
  · obtain ⟨f, hf⟩ := induced_surjection hn
    have he : Module.finrank k (indFDRep W) = Module.finrank k V := by
      rw [finrank_indFDRep]
      exact le_antisymm hd (finrank_le_index_mul hn)
    let l := LinearEquiv.ofBijective (toIntertwiner _ _ f).toLinearMap
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hf, hf⟩
    refine ⟨LinearEquiv.toFDRepIso l (fun g x => ?_)⟩
    exact Representation.IntertwiningMap.isIntertwining _ _ (toIntertwiner _ _ f) g x

end TopComb.BorelSmith
