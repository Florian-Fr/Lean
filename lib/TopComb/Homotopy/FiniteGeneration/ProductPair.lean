module

public import Mathlib.RingTheory.PrincipalIdealDomain
public import TopComb.Homotopy.FiniteGeneration.ChainResolution
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Relative
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Sequence
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
import TauCeti.AlgebraicTopology.Singular.ReducedRelative
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.Algebra.Homology.HomologicalComplex.Projective.Dimension

/-!
# Finite generation of the homology of a product in a range of degrees

Let `R` be a principal ideal domain, `F` and `E` path-connected spaces and `c` a point of `F`.

* `TopComb.finite_homology_tensorObj`: the Künneth theorem for finitely generated modules.
* `TopComb.finite_quotient_range_prod`: if `H_j(F; R)` is finitely generated for `j ≤ n` and
  `H_j(E; R)` for `j < n`, then `H_n({c} × E; R) → H_n(F × E; R)` has a finitely generated cokernel.
* `TopComb.finite_homology_prod`: if both are finitely generated for `j ≤ n`, so is `H_n(F × E; R)`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex

namespace TopComb

variable {R : Type} [CommRing R]

theorem finite_sigmaObj_module {J : Type} [Finite J] (M : J → ModuleCat.{0} R)
    (h : ∀ j, Module.Finite R (M j)) : Module.Finite R (∐ M : ModuleCat.{0} R) :=
  open scoped Classical in
  Module.Finite.equiv (ModuleCat.coprodIsoDirectSum M).toLinearEquiv.symm

theorem finite_of_isZero_module {M : ModuleCat.{0} R} (h : IsZero M) : Module.Finite R M :=
  have := ModuleCat.subsingleton_of_isZero h
  inferInstance

variable (R) in
/-- `H₀(X; R)` is finitely generated for a path-connected space `X`. -/
theorem finite_homology_zero_of_pathConnectedSpace (X : TopCat.{0}) [PathConnectedSpace X] :
    Module.Finite R (((TauCeti.singularChains R).obj X).homology 0) :=
  Module.Finite.equiv (asIso (X.singularHomology₀ε (ModuleCat.of R R))).toLinearEquiv.symm

theorem finite_quotient_range_of_exact [IsNoetherianRing R] {S : ShortComplex (ModuleCat.{0} R)}
    (hS : S.Exact) (h : Module.Finite R S.X₃) :
    Module.Finite R (S.X₂ ⧸ LinearMap.range S.f.hom) := by
  rw [hS.moduleCat_range_eq_ker]
  exact Module.Finite.equiv S.g.hom.quotKerEquivRange.symm

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- `Tor₁(M, N)` is finitely generated if `M ⊗ K` is, for the kernel `K` of a surjection of a free
module onto `N`. -/
theorem finite_torOne_of_surjective (M N : ModuleCat.{0} R) {P : Type} [AddCommGroup P] [Module R P]
    [Module.Free R P] (f : P →ₗ[R] N) (hf : Function.Surjective f)
    (h : Module.Finite R (TensorProduct R M f.ker)) :
    Module.Finite R (((Tor (ModuleCat.{0} R) 1).obj M).obj N) := by
  let S : ShortComplex (ModuleCat.{0} R) := ShortComplex.mk
    (ModuleCat.ofHom f.ker.subtype) (ModuleCat.ofHom f) (by ext x; exact x.2)
  have hS : S.ShortExact :=
    { exact := (ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩
      mono_f := (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
      epi_g := (ModuleCat.epi_iff_surjective _).2 hf }
  have : Module.Free R f.ker :=
    Module.Free.of_injective_of_projective_of_isPrincipalIdealRing f.ker.subtype
      Subtype.val_injective
  have h₁ : Module.Projective R f.ker := inferInstance
  have : Projective S.X₁ := (IsProjective.iff_projective _).1 h₁
  have h₂ : Module.Projective R P := inferInstance
  have : Projective S.X₂ := (IsProjective.iff_projective _).1 h₂
  have hi : Function.Injective ((hS.torOneIsoKernel M).hom ≫ kernel.ι (M ◁ S.f)).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have : Module.Finite R (M ⊗ S.X₁ : ModuleCat.{0} R) := h
  exact Module.Finite.of_injective ((hS.torOneIsoKernel M).hom ≫ kernel.ι (M ◁ S.f)).hom hi

/-- `Tor₁(M, N)` is finitely generated for finitely generated modules `M` and `N`. -/
theorem finite_torOne_module (M N : ModuleCat.{0} R) [Module.Finite R M] [hN : Module.Finite R N] :
    Module.Finite R (((Tor (ModuleCat.{0} R) 1).obj M).obj N) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R N
  exact finite_torOne_of_surjective M N f hf inferInstance

theorem finite_torOne_of_isZero {M : ModuleCat.{0} R} (h : IsZero M) (N : ModuleCat.{0} R) :
    Module.Finite R (((Tor (ModuleCat.{0} R) 1).obj M).obj N) := by
  have := ModuleCat.subsingleton_of_isZero h
  exact finite_torOne_of_surjective M N (Finsupp.linearCombination R (id : N → N))
    (Finsupp.linearCombination_id_surjective R N) inferInstance

/-- **Finite generation in the Künneth theorem.** Let `L` be a complex of projective modules over a
principal ideal domain. If for `p + q ≤ m + 1` the modules `H_p(K)` and `H_q(L)` are finitely
generated or `H_p(K) = 0`, then `H_{m+1}(K ⊗ L)` is finitely generated. -/
theorem finite_homology_tensorObj (K L : ChainComplex (ModuleCat.{0} R) ℕ)
    [∀ q, Projective (L.X q)] (m : ℕ)
    (h : ∀ p q, p + q ≤ m + 1 → IsZero (K.homology p) ∨
      (Module.Finite R (K.homology p) ∧ Module.Finite R (L.homology q))) :
    Module.Finite R ((K ⊗ L).homology (m + 1)) := by
  have hS := homologyKunnethShortComplex_shortExact K L m
  have hfin : ∀ i : ℕ, Finite ((fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {i}) := fun i ↦
    (Finset.antidiagonal i).finite_toSet.subset fun x hx ↦ by simpa using hx
  have h₁ : Module.Finite R (homologyKunnethShortComplex K L m).X₁ := by
    have := hfin (m + 1)
    refine finite_sigmaObj_module (fun j : (fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {m + 1} ↦
      (K.homology j.1.1 ⊗ L.homology j.1.2)) fun j ↦ ?_
    rcases h j.1.1 j.1.2 (le_of_eq j.2) with h' | ⟨h₁, h₂⟩
    · exact finite_of_isZero_module ((tensorRight (L.homology j.1.2)).map_isZero h')
    · exact inferInstanceAs (Module.Finite R (TensorProduct R _ _))
  have h₃ : Module.Finite R (homologyKunnethShortComplex K L m).X₃ := by
    have := hfin m
    refine finite_sigmaObj_module (fun j : (fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {m} ↦
      (((Tor (ModuleCat.{0} R) 1).obj (K.homology j.1.1)).obj (L.homology j.1.2))) fun j ↦ ?_
    rcases h j.1.1 j.1.2 ((le_of_eq j.2).trans (Nat.le_succ m)) with h' | ⟨h₁, h₂⟩
    · refine finite_torOne_of_isZero h' _
    · exact finite_torOne_module _ _
  exact finite_middle_of_exact hS.exact h₁ h₃

section Pair

/-- The subspace `{c} × E` of `F × E` is homeomorphic to `E` by the projection. -/
theorem isIso_pointFiber_snd (F E : TopCat.{0}) (c : F) :
    IsIso ((TopPair.ofSubset (CartesianMonoidalCategory.fst F E ⁻¹' {c})).map ≫
      CartesianMonoidalCategory.snd F E) := by
  let e : (TopPair.ofSubset (CartesianMonoidalCategory.fst F E ⁻¹' {c})).snd ≃ₜ E :=
    { toFun x := (show F × E from x.1).2
      invFun y := ⟨(c, y), rfl⟩
      left_inv x := Subtype.ext (Prod.ext (Eq.symm x.2) rfl)
      right_inv _ := rfl
      continuous_toFun := continuous_snd.comp continuous_subtype_val
      continuous_invFun := (Continuous.prodMk_right c).subtype_mk _ }
  exact inferInstanceAs (IsIso (TopCat.isoOfHomeo e).hom)

variable (R) (F E : TopCat.{0}) (c : F) {n : ℕ}
  (hF : ∀ j ≤ n, Module.Finite R (((TauCeti.singularChains R).obj F).homology j))

omit [IsDomain R] in
include hF in
/-- `H_j(F, c; R)` is finitely generated for `j ≤ n` if `H_j(F; R)` is. -/
theorem finite_homology_pointPair (j : ℕ) (hj : j ≤ n) :
    Module.Finite R (((TopPair.ofSubset ({c} : Set F)).singularChainComplex
      (ModuleCat.of R R)).homology j) := by
  let P := TopPair.ofSubset ({c} : Set F)
  have hpt (i : ℕ) : Module.Finite R (((TauCeti.singularChains R).obj P.snd).homology i) := by
    have : ContractibleSpace P.snd := by
      have : Unique P.snd := ⟨⟨⟨c, rfl⟩⟩, fun x ↦ Subtype.ext x.2⟩
      exact (Homeomorph.homeomorphOfUnique P.snd Unit).contractibleSpace
    rcases i with _ | i
    · exact finite_homology_zero_of_pathConnectedSpace R _
    · exact finite_of_isZero_module (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace
        (ModuleCat.of R R) P.snd (Nat.succ_ne_zero i))
  rcases j with _ | j
  · have : Epi (homologyMap (P.singularChainComplexπ (ModuleCat.of R R)) 0) :=
      HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ 0 (by simp)
    have hs := (ModuleCat.epi_iff_surjective _).1 this
    exact @Module.Finite.of_surjective _ _ _ _ _ _ _ _ _ _ _ (hF 0 hj) _ hs
  · exact finite_middle_of_exact (P.singularHomology_exact_relative (ModuleCat.of R R) (j + 1) j)
      (hF (j + 1) hj) (hpt j)

variable [PathConnectedSpace F] [PathConnectedSpace E]
  (hE : ∀ j < n, Module.Finite R (((TauCeti.singularChains R).obj E).homology j))
include hF hE

/-- `H_n(F × E, {c} × E; R)` is finitely generated if `H_j(F; R)` is for `j ≤ n` and `H_j(E; R)`
is for `j < n`. -/
theorem finite_homology_prodPair :
    Module.Finite R (((TopPair.ofSubset (CartesianMonoidalCategory.fst F E ⁻¹' {c})
      ).singularChainComplex (ModuleCat.of R R)).homology n) := by
  let P := TopPair.ofSubset (CartesianMonoidalCategory.fst F E ⁻¹' {c})
  let Q := TopPair.ofSubset ({c} : Set F)
  have hQ : IsZero ((Q.singularChainComplex (ModuleCat.of R R)).homology 0) := by
    have : PathConnectedSpace Q.fst := inferInstanceAs (PathConnectedSpace F)
    have : Nonempty Q.snd := ⟨⟨c, rfl⟩⟩
    exact Q.isZero_singularHomology_zero (ModuleCat.of R R)
  rcases n with _ | m
  · have : PathConnectedSpace P.fst :=
      inferInstanceAs (PathConnectedSpace (F × E))
    have : Nonempty P.snd := ⟨⟨(c, Classical.arbitrary E), rfl⟩⟩
    exact finite_of_isZero_module (P.isZero_singularHomology_zero (ModuleCat.of R R))
  have h : Module.Finite R (((Q.singularChainComplex (𝟙_ (ModuleCat.{0} R))) ⊗
      ((TopCat.toSSet.obj E).chainComplex (𝟙_ (ModuleCat.{0} R)))).homology (m + 1)) := by
    have : Projective (𝟙_ (ModuleCat.{0} R)) :=
      (IsProjective.iff_projective _).1 (inferInstanceAs (Module.Projective R R))
    refine finite_homology_tensorObj _ _ m fun p q hpq ↦ ?_
    rcases p with _ | p
    · exact Or.inl hQ
    · exact Or.inr ⟨finite_homology_pointPair R F c hF _ (by omega), hE q (by omega)⟩
  let e₁ := asIso (homologyMap (TopCat.shuffleRel F E {c} (𝟙_ (ModuleCat.{0} R))
    (𝟙_ (ModuleCat.{0} R))) (m + 1))
  let e₂ := (homologyFunctor _ _ (m + 1)).mapIso
    (eqToIso (TopPair.singularChainComplexFunctor_obj_obj P (𝟙_ _ ⊗ 𝟙_ (ModuleCat.{0} R))).symm ≪≫
      ((TopPair.singularChainComplexFunctor (ModuleCat.{0} R)).mapIso
        (λ_ (𝟙_ (ModuleCat.{0} R)))).app P ≪≫
      eqToIso (TopPair.singularChainComplexFunctor_obj_obj P (𝟙_ (ModuleCat.{0} R))))
  exact Module.Finite.equiv (e₁ ≪≫ e₂).toLinearEquiv

/-- On homology the inclusion of `{c} × E` into `F × E` has a finitely generated cokernel in
degree `n`. -/
theorem finite_quotient_range_prod :
    Module.Finite R (((singularHomologyFunctor (ModuleCat.{0} R) n).obj (ModuleCat.of R R)).obj
      (F ⊗ E) ⧸ LinearMap.range (((singularHomologyFunctor (ModuleCat.{0} R) n).obj
        (ModuleCat.of R R)).map
          (TopPair.ofSubset (CartesianMonoidalCategory.fst F E ⁻¹' {c})).map).hom) := by
  exact finite_quotient_range_of_exact ((TopPair.ofSubset (CartesianMonoidalCategory.fst F E ⁻¹'
    {c})).singularHomology_exact_space (ModuleCat.of R R) n)
      (finite_homology_prodPair R F E c hF hE)

include c in
/-- **The homology of a product in degree `n`** is finitely generated if the homology of the
path-connected space `F` and that of `E` are, in degrees at most `n`. -/
theorem finite_homology_prod
    (hE' : Module.Finite R (((TauCeti.singularChains R).obj E).homology n)) :
    Module.Finite R (((TauCeti.singularChains R).obj (F ⊗ E)).homology n) := by
  let P := TopPair.ofSubset (CartesianMonoidalCategory.fst F E ⁻¹' {c})
  have := isIso_pointFiber_snd F E c
  have h₁ : Module.Finite R (((TauCeti.singularChains R).obj P.snd).homology n) :=
    @Module.Finite.equiv _ _ _ _ _ _ _ _ hE' ((homologyFunctor _ _ n).mapIso
      ((TauCeti.singularChains R).mapIso (asIso (P.map ≫
        CartesianMonoidalCategory.snd F E)))).toLinearEquiv.symm
  exact finite_middle_of_exact (P.singularHomology_exact_space (ModuleCat.of R R) n) h₁
    (finite_homology_prodPair R F E c hF hE)

end Pair

end TopComb
