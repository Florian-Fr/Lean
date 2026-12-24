module

public import TauCeti.Algebra.Category.ModuleCat.Products
public import TopComb.AdditiveInvariant.PointedClasses.FiniteTypeClass
public import TopComb.Connectivity.ProductHomology
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Finitely generated homology of products

If the integral singular homology groups of `X` and `Y` are finitely generated, then so are those of
`X × Y`. In positive degrees this follows from the Künneth sequence
`0 → ⨁ H_p(X) ⊗ H_q(Y) → H_{m+1}(X × Y) → ⨁ Tor(H_p(X), H_q(Y)) → 0`; `H₀(X)` is free over the set
of path components.

* `finite_tor`: `Tor₁(M, N)` is finitely generated for finitely generated abelian groups;
* `finite_singH_prod`: the theorem.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology

namespace TopComb

/-- For an abelian group with a second structure of a `ℤ`-module (all are equal), finite generation
does not depend on the structure. -/
theorem finite_int_iff {A : Type*} [AddCommGroup A] (m₁ m₂ : Module ℤ A) :
    @Module.Finite ℤ A _ _ m₁ ↔ @Module.Finite ℤ A _ _ m₂ := by
  rw [Subsingleton.elim m₁ m₂]

theorem finite_sigmaObj_of_ring {R : Type} [Ring R] {J : Type} [Finite J] (M : J → ModuleCat.{0} R)
    [∀ j, Module.Finite R (M j)] : Module.Finite R (∐ M : ModuleCat.{0} R) :=
  open scoped Classical in
  Module.Finite.equiv (ModuleCat.coprodIsoDirectSum M).toLinearEquiv.symm

/-- A finite coproduct of finitely generated abelian groups is finitely generated. -/
theorem finite_sigmaObj {J : Type} [Finite J] (M : J → ModuleCat.{0} ℤ)
    (h : ∀ j, Module.Finite ℤ (M j)) : Module.Finite ℤ (∐ M : ModuleCat.{0} ℤ) :=
  (finite_int_iff _ _).1 (@finite_sigmaObj_of_ring ℤ _ J _ M fun j ↦ (finite_int_iff _ _).1 (h j))

theorem finite_tensorObj_of_ring {R : Type} [CommRing R] (M N : ModuleCat.{0} R)
    [Module.Finite R M] [Module.Finite R N] : Module.Finite R (M ⊗ N : ModuleCat.{0} R) :=
  inferInstanceAs (Module.Finite R (TensorProduct R M N))

/-- The tensor product of finitely generated abelian groups is finitely generated. -/
theorem finite_tensorObj (M N : ModuleCat.{0} ℤ) (hM : Module.Finite ℤ M)
    (hN : Module.Finite ℤ N) : Module.Finite ℤ (M ⊗ N : ModuleCat.{0} ℤ) :=
  (finite_int_iff _ _).1 (@finite_tensorObj_of_ring ℤ _ M N ((finite_int_iff _ _).1 hM)
    ((finite_int_iff _ _).1 hN))

/-- `Tor₁(M, N)` is finitely generated for finitely generated abelian groups `M` and `N`. -/
theorem finite_tor (M N : ModuleCat.{0} ℤ) [Module.Finite ℤ M] [hN : Module.Finite ℤ N] :
    Module.Finite ℤ (((Tor (ModuleCat.{0} ℤ) 1).obj M).obj N) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' ℤ N
  let S : ShortComplex (ModuleCat.{0} ℤ) := ShortComplex.mk
    (ModuleCat.ofHom f.ker.subtype) (ModuleCat.ofHom f) (by ext x; exact x.2)
  have hS : S.ShortExact :=
    { exact := (ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩
      mono_f := (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
      epi_g := (ModuleCat.epi_iff_surjective _).2 hf }
  have h₁ : Module.Projective ℤ f.ker := inferInstance
  have : Projective S.X₁ := (IsProjective.iff_projective _).1 h₁
  have h₂ : Module.Projective ℤ (Fin n → ℤ) := inferInstance
  have : Projective S.X₂ := (IsProjective.iff_projective _).1 h₂
  have h₃ : Module.Finite ℤ S.X₁ := inferInstanceAs (Module.Finite ℤ f.ker)
  have hi : Function.Injective ((hS.torOneIsoKernel M).hom ≫ kernel.ι (M ◁ S.f)).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have := finite_tensorObj M S.X₁ inferInstance h₃
  exact Module.Finite.of_injective ((hS.torOneIsoKernel M).hom ≫ kernel.ι (M ◁ S.f)).hom hi

/-- `H₀(X)` is finitely generated if and only if `X` has finitely many path components. -/
theorem finite_singH_zero_iff (X : Type) [TopologicalSpace X] :
    Module.Finite ℤ ((singH 0).obj (TopCat.of X)) ↔ Finite (ZerothHomotopy X) := by
  let R : ModuleCat.{0} ℤ := 𝟙_ (ModuleCat ℤ)
  let e := ((TopCat.of X).singularHomology₀Iso R).toLinearEquiv.trans
    (ModuleCat.coprodLinearEquivFinsupp R (ZerothHomotopy X))
  refine (Module.Finite.equiv_iff e).trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : Module.Finite ℤ (ZerothHomotopy X →₀ ℤ) := h
    exact Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℤ) (ι := ZerothHomotopy X))
  · exact inferInstanceAs (Module.Finite ℤ (ZerothHomotopy X →₀ ℤ))

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The homology groups of a product** `X × Y` are finitely generated if those of `X` and `Y`
are. -/
theorem finite_singH_prod (hX : ∀ n, Module.Finite ℤ ((singH n).obj (TopCat.of X)))
    (hY : ∀ n, Module.Finite ℤ ((singH n).obj (TopCat.of Y))) (n : ℕ) :
    Module.Finite ℤ ((singH n).obj (TopCat.of (X × Y))) := by
  rcases n with _ | m
  · have := (finite_singH_zero_iff X).1 (hX 0)
    have := (finite_singH_zero_iff Y).1 (hY 0)
    rw [finite_singH_zero_iff]
    refine Finite.of_surjective (fun p : ZerothHomotopy X × ZerothHomotopy Y ↦
      ZerothHomotopy.lift (fun x ↦ ZerothHomotopy.lift (fun y ↦ ZerothHomotopy.mk (x, y))
        (fun y y' γ ↦ ZerothHomotopy.sound ((Path.refl x).prod γ)) p.2) (fun x x' γ ↦ ?_) p.1) ?_
    · obtain ⟨y, hy⟩ := ZerothHomotopy.mk_surjective p.2
      rw [← hy]
      exact ZerothHomotopy.sound (γ.prod (Path.refl y))
    · intro z
      obtain ⟨⟨x, y⟩, rfl⟩ := ZerothHomotopy.mk_surjective z
      exact ⟨(ZerothHomotopy.mk x, ZerothHomotopy.mk y), rfl⟩
  · set S := TopCat.singularHomologyKunnethUnitShortComplex ℤ (TopCat.of X) (TopCat.of Y) m
    have hS : S.ShortExact := TopCat.singularHomologyKunnethUnitShortComplex_shortExact ℤ
      (TopCat.of X) (TopCat.of Y) m
    have hfin : ∀ i : ℕ, Finite ((fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {i}) := fun i ↦
      (Finset.antidiagonal i).finite_toSet.subset fun x hx ↦ by simpa using hx
    have h₁ : @Module.Finite ℤ S.X₁ _ _ (AddCommGroup.toIntModule _) := by
      rw [← finite_int_iff S.X₁.isModule]
      have := hfin (m + 1)
      exact finite_sigmaObj (fun j : (fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {m + 1} ↦
        ((singH j.1.1).obj (TopCat.of X) ⊗ (singH j.1.2).obj (TopCat.of Y)))
        fun j ↦ finite_tensorObj _ _ (hX j.1.1) (hY j.1.2)
    have h₃ : @Module.Finite ℤ S.X₃ _ _ (AddCommGroup.toIntModule _) := by
      rw [← finite_int_iff S.X₃.isModule]
      have := hfin m
      exact finite_sigmaObj (fun j : (fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {m} ↦
        (((Tor (ModuleCat.{0} ℤ) 1).obj ((singH j.1.1).obj (TopCat.of X))).obj
          ((singH j.1.2).obj (TopCat.of Y)))) fun j ↦
        have := hX j.1.1
        have := hY j.1.2
        finite_tor _ _
    rw [finite_int_iff _ (AddCommGroup.toIntModule _)]
    exact Module.Finite.of_exact_int (f := S.f.hom.toAddMonoidHom) (g := S.g.hom.toAddMonoidHom)
      fun x ↦ ⟨fun hx ↦ (ShortComplex.moduleCat_exact_iff S).1 hS.exact x hx, by
        rintro ⟨y, rfl⟩
        exact ConcreteCategory.congr_hom S.zero y⟩

end TopComb
