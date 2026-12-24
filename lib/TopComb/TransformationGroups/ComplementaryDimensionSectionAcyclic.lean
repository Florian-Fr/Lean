module

public import TopComb.Cech.ManifoldSingularAcyclic
public import TopComb.Homotopy.RationalHurewicz
public import TopComb.Volovikov.FieldAcyclic
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.Algebra.Homology.DerivedCategory.KProjective
public import TauCeti.AlgebraicTopology.Singular.Coefficients.Bockstein
public import TauCeti.AlgebraicTopology.Singular.Coefficients.ZModCoefficientSequence
public import TauCeti.AlgebraicTopology.Singular.Contractible

/-!
# Acyclicity over all fields and over the integers

A path connected space whose singular homology with coefficients in every field vanishes in positive
degrees is acyclic over the integers: `H_n(X; ℤ)` is a torsion group by the vanishing over `ℚ`, and
it has no `p`-torsion by the Bockstein sequence of `ℤ → ℤ → ℤ/p`. This is the last algebraic step in
the acyclicity of the orbit space in G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), Theorem V.2.1(c) (p. 230).

## Main results

* `TopComb.isZero_singularHomology_restrictScalars`: vanishing of `H_n(X; k)` for a ring `k` is
  vanishing of the homology with coefficients in the abelian group `k`.
* `TopComb.isZero_singularHomology_int_of_fields`: vanishing over all fields gives vanishing over
  `ℤ`.
* `TopComb.isIso_singularMap_of_isIso_singularHomology`: a map inducing isomorphisms in homology
  over `R` induces isomorphisms in cohomology with coefficients in every `R`-module.
* `TopComb.isIso_singularHomology_of_int`: a map inducing isomorphisms in integral homology induces
  isomorphisms in homology with every coefficient group.
* `TopComb.isSingularAcyclic_of_fields`: a path connected space with vanishing positive homology
  over all fields is acyclic over `ℤ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TauCeti

namespace TopComb

/-- **Homology with coefficients in a ring as a group**: `H_n(X; k) = 0` over the ring `k` if and
only if the homology of `X` with coefficients in the abelian group `k` vanishes in degree `n`. -/
theorem isZero_singularHomology_restrictScalars (k : Type) [CommRing k] (n : ℕ) (X : TopCat.{0}) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        ((ModuleCat.restrictScalars.{0} (algebraMap ℤ k)).obj (ModuleCat.of k k))).obj X) ↔
      IsZero (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj X) :=
  Functor.isZero_singularHomologyFunctor_iff (ModuleCat.restrictScalars.{0} (algebraMap ℤ k))
    (ModuleCat.of k k) n X

/-- **Vanishing over the prime fields gives vanishing over the integers**: if `H_n(X; ℚ) = 0` and
`H_{n+1}(X; ℤ_p) = 0` for all primes `p`, then `H_n(X; ℤ) = 0`. -/
theorem isZero_singularHomology_int_of_prime_fields (X : TopCat.{0}) {n : ℕ}
    (h₀ : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj X))
    (h : ∀ (p : ℕ) [Fact p.Prime], IsZero (((singularHomologyFunctor (ModuleCat.{0} (ZMod p))
      (n + 1)).obj (ModuleCat.of (ZMod p) (ZMod p))).obj X)) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X) := by
  have hQ := ModuleCat.subsingleton_of_isZero h₀
  have ht : IsAddTorsion
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X) :=
    isAddTorsion_singularHomology_int_of_subsingleton_rat X n hQ
  -- the same group with coefficients in the lifted integers, to use the coefficient sequence
  let e := (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app X).toLinearEquiv
  have hp : ∀ (p : ℕ) [Fact p.Prime]
      (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X),
      p • x = 0 → x = 0 := by
    intro p _ x hx
    have hS := zmodCoefficientSequence_shortExact.{0} p
    have hz : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj
        (ModuleCat.of ℤ (ULift.{0} (ZMod p)))).obj X) := by
      refine ((isZero_singularHomology_restrictScalars (ZMod p) (n + 1) X).2
        (h p)).of_iso ?_
      exact ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).mapIso
        ((ULift.moduleEquiv : ULift.{0} (ZMod p) ≃ₗ[ℤ] ZMod p).toModuleIso ≪≫
          (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := ZMod p) (ZMod p)).symm)).app X
    have hex := X.singularHomology_exact_coefficient₁ hS (n + 1) n
    have hmono := hex.mono_g (hz.eq_of_src _ _)
    refine (ModuleCat.mono_iff_injective _).1 hmono ?_
    rw [map_zero]
    have := X.singularHomologyFunctor_map_zmodCoefficientSequence_f_app p n
    change (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
      (zmodCoefficientSequence.{0} p).f).app X).hom x = 0
    rw [this, LinearMap.lsmul_apply]
    exact (int_smul_eq_zsmul _ _ _).trans ((natCast_zsmul x p).trans hx)
  rw [ModuleCat.isZero_iff_subsingleton]
  refine e.symm.toEquiv.subsingleton_congr.2 ⟨fun a b => ?_⟩
  have key : ∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X, x = 0 := by
    intro x
    obtain ⟨N, hN, hNx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (ht (e x))
    have hNx' : N • x = 0 := e.injective (by rw [map_nsmul, hNx, map_zero])
    clear hNx
    induction N using Nat.recOnMul generalizing x with
    | zero => exact absurd hN (lt_irrefl _)
    | one => simpa using hNx'
    | prime p hpp => exact have := Fact.mk hpp; hp p x hNx'
    | mul a b iha ihb =>
      exact ihb x (Nat.pos_of_mul_pos_left hN)
        (iha (b • x) (Nat.pos_of_mul_pos_right hN) (by rw [← mul_nsmul', hNx']))
  rw [key a, key b]

/-- **Vanishing over all fields gives vanishing over the integers**: if `H_m(X; k) = 0` for all
fields `k` and all `m > 0`, then `H_n(X; ℤ) = 0` for `n > 0`. -/
theorem isZero_singularHomology_int_of_fields (X : TopCat.{0})
    (h : ∀ (k : Type) [Field k] (m : ℕ), 0 < m →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} k) m).obj (ModuleCat.of k k)).obj X))
    {n : ℕ} (hn : 0 < n) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X) :=
  isZero_singularHomology_int_of_prime_fields X (h ℚ n hn) fun p _ => h (ZMod p) _ n.succ_pos

/-- The singular chain modules `C_i(Z; R)` are projective. -/
theorem projective_singularChainComplex_X (R : Type) [CommRing R] (Z : TopCat.{0}) (i : ℕ) :
    Projective
      ((((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).obj Z).X i) :=
  (IsProjective.iff_projective _).1 (SSet.projective_chainComplex_X _ (ModuleCat.of R R) i)

/-- **A homology isomorphism is a quasi-isomorphism** of singular chain complexes. -/
theorem quasiIso_singularChainComplex_of_isIso_singularHomology {R : Type} [CommRing R]
    {X Y : TopCat.{0}} (f : X ⟶ Y)
    (h : ∀ n, IsIso (((singularHomologyFunctor (ModuleCat.{0} R) n).obj
      (ModuleCat.of R R)).map f)) :
    QuasiIso (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).map f) :=
  ⟨fun i => (quasiIsoAt_iff_isIso_homologyMap _ i).2 (h i)⟩

/-- **A homology isomorphism is a cohomology isomorphism**: if `f : X ⟶ Y` induces isomorphisms in
singular homology with coefficients in the commutative ring `R`, it induces isomorphisms in singular
cohomology with coefficients in every `R`-module. -/
theorem isIso_singularMap_of_isIso_singularHomology {R : Type} [CommRing R] {X Y : TopCat.{0}}
    (f : X ⟶ Y)
    (h : ∀ n, IsIso (((singularHomologyFunctor (ModuleCat.{0} R) n).obj (ModuleCat.of R R)).map f))
    (M : ModuleCat.{0} R) (n : ℕ) : IsIso (Cech.singularMap R M n f) := by
  have hX := projective_singularChainComplex_X R
  have := quasiIso_singularChainComplex_of_isIso_singularHomology f h
  have := ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective
    (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).map f) R M
  exact (inferInstance : IsIso (HomologicalComplex.homologyMap
    ((TauCeti.ChainComplex.linearYonedaFunctor R M).map
      (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).map f).op) n))

/-- **An integral homology isomorphism is a homology isomorphism with every coefficient group.** -/
theorem isIso_singularHomology_of_int {X Y : TopCat.{0}} (f : X ⟶ Y)
    (h : ∀ n, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map f))
    (A : ModuleCat.{0} ℤ) (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj A).map f) := by
  have hX := projective_singularChainComplex_X ℤ
  have hq := quasiIso_singularChainComplex_of_isIso_singularHomology f h
  obtain ⟨e, he⟩ := (ChainComplex.quasiIso_iff_of_projective _).1 hq
  -- tensoring the chain homotopy equivalence with `A`
  let T : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ := MonoidalCategory.tensorLeft A
  have h₁ : QuasiIso ((T.mapHomologicalComplex _).map e.hom) := (T.mapHomotopyEquiv e).quasiIso_hom
  rw [he] at h₁
  have h₂ : QuasiIso (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (T.obj (ModuleCat.of ℤ ℤ))).map f) := by
    have hn :=
      (Functor.singularChainComplexFunctorObjCompMapIso T (ModuleCat.of ℤ ℤ)).hom.naturality f
    rw [← quasiIso_iff_comp_left ((Functor.singularChainComplexFunctorObjCompMapIso T
      (ModuleCat.of ℤ ℤ)).hom.app X), ← hn]
    exact (quasiIso_iff_comp_right _ _).2 h₁
  have h₃ : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (T.obj (ModuleCat.of ℤ ℤ))).map f) := (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance
  exact (NatIso.isIso_map_iff ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
    (MonoidalCategory.rightUnitor A)) f).1 h₃

/-- **Acyclicity from integral homology**: a path connected space `X` with `H_m(X; ℤ) = 0` for all
`m > 0` is acyclic over the integers in singular cohomology. -/
theorem isSingularAcyclic_of_isZero (X : Type) [TopologicalSpace X] [PathConnectedSpace X]
    (h : ∀ m, 0 < m → IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))) : Cech.IsSingularAcyclic X := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  refine ⟨⟨x₀⟩, fun n => isIso_singularMap_of_isIso_singularHomology _ (fun m => ?_) _ n⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · let s : TopCat.of PUnit.{1} ⟶ TopCat.of X := TopCat.ofHom ⟨fun _ => x₀, continuous_const⟩
    have h₁ : PathConnectedSpace (TopCat.of X) := ‹PathConnectedSpace X›
    refine ⟨((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map s, ?_, ?_⟩
    · rw [← Functor.map_comp]
      exact singularHomology₀_map_eq_id_of_pathConnectedSpace _ _
    · rw [← Functor.map_comp]
      exact CategoryTheory.Functor.map_id _ _
  · have h₁ := h m hm
    have h₂ : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of PUnit.{1})) :=
      isZero_singularHomologyFunctor_of_contractibleSpace _ _ hm.ne'
    exact ⟨0, h₁.eq_of_src _ _, h₂.eq_of_src _ _⟩

/-- **Acyclicity from fields**: a path connected space `X` with `H_m(X; k) = 0` for all fields `k`
and all `m > 0` is acyclic over the integers in singular cohomology. -/
theorem isSingularAcyclic_of_fields (X : Type) [TopologicalSpace X] [PathConnectedSpace X]
    (h : ∀ (k : Type) [Field k] (m : ℕ), 0 < m →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} k) m).obj (ModuleCat.of k k)).obj
        (TopCat.of X))) : Cech.IsSingularAcyclic X :=
  isSingularAcyclic_of_isZero X fun _ hm => isZero_singularHomology_int_of_fields (TopCat.of X) h hm

end TopComb
