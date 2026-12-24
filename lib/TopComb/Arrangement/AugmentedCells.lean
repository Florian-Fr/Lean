module

public import TopComb.SpectralSequence.ReducedCells
public import TauCeti.Algebra.Homology.PrincipalIdealRing

/-!
# Cohomology and reduced cohomology in degree zero

For a simplicial set `X` with a vertex, `H⁰(X; M) ≅ H̃⁰(X; M) × M`
(`TopComb.nonempty_cellCohomology_zero_equiv`). Finitely generated free modules over a principal
ideal domain can be cancelled in products (`TopComb.nonempty_linearEquiv_of_prod`); so for a finite
simplicial set the reduced cohomology in degree `0` is determined by the cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Module Opposite Simplicial SSet

universe u w

namespace TopComb

section Cancellation

variable {k : Type*} [CommRing k] [IsDomain k] [IsPrincipalIdealRing k]
  {A B C D : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]

/-- **Cancellation of finitely generated free modules** over a principal ideal domain: if `C` is
finitely generated and free and isomorphic to `A × D` and to `B × D`, then `A ≅ B`. -/
theorem nonempty_linearEquiv_of_prod [Module.Finite k C] [Module.Free k C] (e : C ≃ₗ[k] A × D)
    (e' : C ≃ₗ[k] B × D) : Nonempty (A ≃ₗ[k] B) := by
  have hA : Function.Injective (e.symm.toLinearMap ∘ₗ LinearMap.inl k A D) :=
    e.symm.injective.comp LinearMap.inl_injective
  have hB : Function.Injective (e'.symm.toLinearMap ∘ₗ LinearMap.inl k B D) :=
    e'.symm.injective.comp LinearMap.inl_injective
  have hD : Function.Injective (e.symm.toLinearMap ∘ₗ LinearMap.inr k A D) :=
    e.symm.injective.comp LinearMap.inr_injective
  have := Module.Free.of_injective_of_projective_of_isPrincipalIdealRing _ hA
  have := Module.Free.of_injective_of_projective_of_isPrincipalIdealRing _ hB
  have := Module.Free.of_injective_of_projective_of_isPrincipalIdealRing _ hD
  have := Module.Finite.of_injective _ hA
  have := Module.Finite.of_injective _ hB
  have := Module.Finite.of_injective _ hD
  refine ⟨LinearEquiv.ofFinrankEq A B ?_⟩
  have h := e.finrank_eq.symm.trans e'.finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod] at h
  exact Nat.add_right_cancel h

end Cancellation

section Zero

variable (R : Type*) [Ring R] (M : Type w) [AddCommGroup M] [Module R M] (X : SSet.{u})

/-- **Cohomology and reduced cohomology in degree zero**: `H⁰(X; M) ≅ H̃⁰(X; M) × M` for a
simplicial set `X` with a vertex. -/
theorem nonempty_cellCohomology_zero_equiv [h : Nonempty (X _⦋0⦌)] :
    Nonempty ((cellCochains R M X ⊥).homology 0 ≃ₗ[R] augCellCohomology R M X 0 × M) := by
  obtain ⟨σ₀⟩ := h
  let N := LinearMap.ker ((cellCochains R M X ⊥).d 0 1).hom
  let c₁ : N →ₗ[R] (cellCochains R M X ⊥).homology 0 :=
    (cellCochains R M X ⊥).moduleCatKerHomologyClass (CochainComplex.next ℕ 0)
  have hc₁ : Function.Bijective c₁ := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ ?_,
      (cellCochains R M X ⊥).moduleCatKerHomologyClass_surjective _⟩
    obtain ⟨y, hy⟩ := (kerHomologyClass_eq_zero_iff _ CochainComplex.prev_nat_zero
      (CochainComplex.next ℕ 0) z).1 hz
    rw [(cellCochains R M X ⊥).shape _ _ (by simp)] at hy
    exact Subtype.ext hy.symm
  let c₂ : N →ₗ[R] (augCellCochains R M X).homology 1 :=
    (augCellCochains R M X).moduleCatKerHomologyClass (CochainComplex.next ℕ 1)
  let ev : N →ₗ[R] M :=
    { toFun := fun z ↦ (z.1 : cellFunctions R M X ⊥ 0).1 σ₀
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hc₂ : ∀ z : N, c₂ z = 0 ↔ ∃ m : PUnit.{u + 1} → M, cellAugmentation R M X m = z.1 :=
    kerHomologyClass_eq_zero_iff (augCellCochains R M X) (CochainComplex.prev_nat_succ 0)
      (CochainComplex.next ℕ 1)
  have hF : Function.Bijective (c₂.prod ev) := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
      obtain ⟨m, hm⟩ := (hc₂ z).1 (congrArg Prod.fst hz)
      have h₀ : ev z = 0 := congrArg Prod.snd hz
      have h₁ : m PUnit.unit = 0 := by
        rw [← h₀]
        exact (congrFun (congrArg Subtype.val hm) σ₀).symm.trans rfl |>.symm
      refine Subtype.ext (hm.symm.trans ?_)
      have : m = 0 := funext fun _ ↦ h₁
      rw [this, map_zero]
      rfl
    · rintro ⟨x, m⟩
      obtain ⟨z, rfl⟩ := (augCellCochains R M X).moduleCatKerHomologyClass_surjective
        (CochainComplex.next ℕ 1) x
      let z : N := z
      have hconst : cellAugmentation R M X (fun _ ↦ m - ev z) ∈ N :=
        ConcreteCategory.congr_hom (cellAugmentation_comp_d R M X) _
      refine ⟨z + ⟨_, hconst⟩, Prod.ext ?_ ?_⟩
      · refine (map_add c₂ _ _).trans ?_
        rw [(hc₂ ⟨_, hconst⟩).2 ⟨_, rfl⟩, add_zero]
        rfl
      · refine (map_add ev _ _).trans ?_
        exact add_sub_cancel (ev z) m
  exact ⟨(LinearEquiv.ofBijective c₁ hc₁).symm ≪≫ₗ LinearEquiv.ofBijective _ hF ≪≫ₗ
    (augCellCohomologyNatEquiv R M X (n := 1) rfl).symm.prodCongr (LinearEquiv.refl R M)⟩

/-- The reduced cohomology in degree `-1` of a simplicial set with a vertex vanishes. -/
theorem subsingleton_augCellCohomology_neg_one [h : Nonempty (X _⦋0⦌)] :
    Subsingleton (augCellCohomology R M X (-1)) := by
  obtain ⟨σ₀⟩ := h
  have : Subsingleton ((augCellCochains R M X).homology 0) := by
    refine subsingleton_homology_of_exact _ CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0)
      fun m hm ↦ ⟨0, ?_⟩
    have h₁ : (m : PUnit.{u + 1} → M) = 0 := funext fun _ ↦
      congrFun (congrArg Subtype.val hm) σ₀
    rw [map_zero]
    exact h₁.symm
  exact (augCellCohomologyNatEquiv R M X (n := 0) rfl).injective.subsingleton

end Zero

end TopComb
