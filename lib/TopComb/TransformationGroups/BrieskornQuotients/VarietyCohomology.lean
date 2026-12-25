module

public import TopComb.Algebra.ExtCyclic
public import TopComb.Cech.ManifoldSingularIso
public import TopComb.Cech.NewmanIntegral
public import TopComb.TransformationGroups.LensClassificationTheorem
public import TopComb.TransformationGroups.SigmaHomology.Homology
public import TopComb.TransformationGroups.SigmaHomology.ManifoldHomology
public import TopComb.TransformationGroups.SigmaSelfEquivalenceManifold
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension

/-!
# The integral cohomology of the Brieskorn manifolds `W_k^{2m-1}`

The integral Čech cohomology of `W_k^{2m-1} = {v^k + z₁² + ⋯ + z_m² = 0} ∩ S^{2m+1}` for `k ≥ 1`,
from the homology of `Σ_k^{2m-1} ≈ W_k^{2m-1}` (Bredon, *Introduction to Compact Transformation
Groups*, Section I.7 (p. 52) and Theorem V.8.1) and the universal coefficient theorem.

* `TopComb.Cech.nonempty_cohomology_universalCoefficient`: `Ȟⁱ⁺¹(X; ℤ) ≅ Ext(H_i(X), ℤ) ×
  Hom(H_{i+1}(X), ℤ)` for a topological manifold `X`;
* `TopComb.cohomology_brieskorn_of_even`: for even `m` the group `Ȟᵐ(W_k^{2m-1}; ℤ)` is `ℤ_k`,
  `Ȟ²ᵐ⁻¹(W_k^{2m-1}; ℤ) ≅ ℤ`, and the other groups of positive degree vanish;
* `TopComb.isIntCohomologySphere_brieskorn_of_odd`: for odd `m` and odd `k`, `W_k^{2m-1}` is an
  integral cohomology sphere.
-/

@[expose] public section

noncomputable section

open CategoryTheory Abelian AlgebraicTopology TauCeti

namespace TopComb

namespace Cech

section Terms

variable {A : ModuleCat.{0} ℤ}

/-- An additive isomorphism of abelian groups is an isomorphism of `ℤ`-modules. -/
def intLinearEquiv {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module ℤ A] [Module ℤ B]
    (e : A ≃+ B) : A ≃ₗ[ℤ] B :=
  { e with map_smul' := fun r x => by simpa using map_intCast_smul e ℤ ℤ r x }

theorem subsingleton_ext_of_projective (h : Projective A) :
    Subsingleton (Ext.{0} A intCoeff.{0} 1) :=
  ⟨fun a b => (Ext.eq_zero_of_projective a).trans (Ext.eq_zero_of_projective b).symm⟩

theorem projective_of_int (e : A ≃+ ℤ) : Projective A :=
  Projective.of_iso (intLinearEquiv e).toModuleIso.symm
    (inferInstanceAs (Projective (ModuleCat.of ℤ ℤ)))

theorem projective_of_subsingleton (h : Subsingleton A) : Projective A :=
  (ModuleCat.isZero_of_subsingleton A).projective

theorem nonempty_ext_equiv_zmod {k : ℕ} (hk : k ≠ 0) (e : A ≃+ ZMod k) :
    Nonempty (Ext.{0} A intCoeff.{0} 1 ≃+ ZMod k) := by
  have : NeZero k := ⟨hk⟩
  obtain ⟨φ⟩ := nonempty_ext_zmod_int k
  exact ⟨(extAddEquivOfIso (intLinearEquiv e).toModuleIso
    (ULift.moduleEquiv.toModuleIso : intCoeff.{0} ≅ ModuleCat.of ℤ ℤ) 1).trans φ⟩

theorem subsingleton_hom_of_torsion {k : ℕ} (hk : k ≠ 0) (h : ∀ x : A, k • x = 0) :
    Subsingleton (A ⟶ intCoeff.{0}) := by
  refine subsingleton_of_forall_eq 0 fun f => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have h1 : k • f.hom x = 0 := by rw [← map_nsmul, h, map_zero]
  exact ULift.ext_iff.2 ((smul_eq_zero.1 (congrArg ULift.down h1)).resolve_left hk)

theorem nonempty_hom_equiv_int (e : A ≃+ ℤ) : Nonempty ((A ⟶ intCoeff.{0}) ≃+ ℤ) :=
  ⟨(ModuleCat.homAddEquiv.trans
    (LinearEquiv.congrLeft (ULift ℤ) ℤ (intLinearEquiv e)).toAddEquiv).trans
    ((LinearMap.ringLmapEquivSelf ℤ ℤ (ULift ℤ)).toAddEquiv.trans AddEquiv.ulift)⟩

end Terms

/-- The universal coefficient theorem as an isomorphism of abelian groups. -/
def universalCoefficientAddEquiv {k : Type} [CommRing k]
    [∀ V : ModuleCat.{0} k, HasProjectiveDimensionLE V 1] (X : TopCat.{0}) (R M : ModuleCat.{0} k)
    [Module.Projective k R] (n : ℕ) : X.singularCohomology R k M (n + 1) ≃+
      Ext.{0} (((singularHomologyFunctor (ModuleCat.{0} k) n).obj R).obj X) M 1 ×
        (((singularHomologyFunctor (ModuleCat.{0} k) (n + 1)).obj R).obj X ⟶ M) :=
  (X.singularUniversalCoefficientEquiv R M n).toAddEquiv

section Manifold

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] {d : ℕ}
  (hX : IsLocallyEuclidean d X) {i : ℕ}

include hX

/-- **Universal coefficients for the Čech cohomology of a manifold**: `Ȟⁱ⁺¹(X; ℤ)` is isomorphic
to `Ext(H_i(X), ℤ) × Hom(H_{i+1}(X), ℤ)`. -/
theorem nonempty_cohomology_universalCoefficient (i : ℕ) :
    Nonempty (cohomology PUnit.{1} X ∅ intCoeff.{0} (i + 1) ≃+
      Ext.{0} (((TauCeti.singularChains ℤ).obj (TopCat.of X)).homology i) intCoeff.{0} 1 ×
        (((TauCeti.singularChains ℤ).obj (TopCat.of X)).homology (i + 1) ⟶ intCoeff.{0})) := by
  have := isIso_cechToSingular_of_isLocallyEuclidean ℤ intCoeff.{0} hX (i + 1)
  exact ⟨(asIso
    (cechToSingular (TopCat.of X) ℤ intCoeff.{0} (i + 1))).toLinearEquiv.toAddEquiv.trans
    (universalCoefficientAddEquiv (TopCat.of X) (ModuleCat.of ℤ ℤ) intCoeff.{0} i)⟩

/-- `Ȟⁱ⁺¹(X; ℤ) = 0` if `H_i(X)` is `0` or `ℤ` and `H_{i+1}(X)` is `0` or finite cyclic. -/
theorem subsingleton_cohomology_of_homology
    (h₀ : Subsingleton (IntegralHomology i X) ∨ Nonempty (IntegralHomology i X ≃+ ℤ))
    (h₁ : ∃ k : ℕ, k ≠ 0 ∧ Nonempty (IntegralHomology (i + 1) X ≃+ ZMod k)) :
    Subsingleton (cohomology PUnit.{1} X ∅ intCoeff.{0} (i + 1)) := by
  obtain ⟨E⟩ := nonempty_cohomology_universalCoefficient hX i
  have := subsingleton_ext_of_projective
    (h₀.elim projective_of_subsingleton fun ⟨e⟩ => projective_of_int e)
  obtain ⟨k, hk, ⟨e⟩⟩ := h₁
  have h : ∀ x : IntegralHomology (i + 1) X, k • x = 0 := fun x => e.injective (by
    rw [map_nsmul, map_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul])
  have := subsingleton_hom_of_torsion hk h
  exact E.toEquiv.subsingleton

/-- `Ȟⁱ⁺¹(X; ℤ) ≅ ℤ` if `H_i(X)` is `0` or `ℤ` and `H_{i+1}(X) ≅ ℤ`. -/
theorem nonempty_cohomology_equiv_int
    (h₀ : Subsingleton (IntegralHomology i X) ∨ Nonempty (IntegralHomology i X ≃+ ℤ))
    (h₁ : Nonempty (IntegralHomology (i + 1) X ≃+ ℤ)) :
    Nonempty (cohomology PUnit.{1} X ∅ intCoeff.{0} (i + 1) ≃+ ℤ) := by
  obtain ⟨E⟩ := nonempty_cohomology_universalCoefficient hX i
  have := subsingleton_ext_of_projective
    (h₀.elim projective_of_subsingleton fun ⟨e⟩ => projective_of_int e)
  obtain ⟨e⟩ := h₁
  obtain ⟨f⟩ := nonempty_hom_equiv_int e
  exact ⟨(E.trans (@AddEquiv.uniqueProd _ _ _ _ ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩)).trans f⟩

/-- `Ȟⁱ⁺¹(X; ℤ) ≅ ℤ_k` if `H_i(X) ≅ ℤ_k`, `k ≠ 0`, and `H_{i+1}(X) = 0`. -/
theorem nonempty_cohomology_equiv_zmod {k : ℕ} (hk : k ≠ 0)
    (h₀ : Nonempty (IntegralHomology i X ≃+ ZMod k))
    (h₁ : Subsingleton (IntegralHomology (i + 1) X)) :
    Nonempty (cohomology PUnit.{1} X ∅ intCoeff.{0} (i + 1) ≃+ ZMod k) := by
  obtain ⟨E⟩ := nonempty_cohomology_universalCoefficient hX i
  obtain ⟨e⟩ := h₀
  obtain ⟨f⟩ := nonempty_ext_equiv_zmod hk e
  have := subsingleton_hom_of_torsion one_ne_zero fun x =>
    (Subsingleton.elim (α := IntegralHomology (i + 1) X) _ _)
  exact ⟨(E.trans (@AddEquiv.prodUnique _ _ _ _ ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩)).trans f⟩

end Manifold

/-- **An integral cohomology sphere from its groups**. -/
theorem isIntCohomologySphere_of_groups {X : Type} [TopologicalSpace X] {d : ℕ} (hd : d ≠ 0)
    (h0 : Nonempty (cohomology PUnit.{1} X ∅ intCoeff.{0} 0 ≃+ ℤ))
    (h : ∀ i, i ≠ 0 → i ≠ d → Subsingleton (cohomology PUnit.{1} X ∅ intCoeff.{0} i))
    (e : Nonempty (cohomology PUnit.{1} X ∅ intCoeff.{0} d ≃+ ℤ)) :
    IsIntCohomologySphere X d := fun i => by
  by_cases hi : i = 0
  · subst hi
    rw [ite_eq_left rfl, ite_eq_right hd.symm]
    obtain ⟨f⟩ := h0
    exact ⟨(intLinearEquiv f).trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm⟩
  · by_cases h1 : i = d
    · subst h1
      rw [ite_eq_right hi, ite_eq_left rfl]
      obtain ⟨f⟩ := e
      exact ⟨(intLinearEquiv f).trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm⟩
    · rw [ite_eq_right hi, ite_eq_right h1]
      have := h i hi h1
      have : Subsingleton (Fin (0 + 0) → ℤ) := inferInstanceAs (Subsingleton (Fin 0 → ℤ))
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- A trivial group is `ℤ_1`. -/
theorem nonempty_addEquiv_zmod_one {A : Type} [AddCommGroup A] (h : Subsingleton A) :
    Nonempty (A ≃+ ZMod 1) :=
  have : Unique A := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  ⟨AddEquiv.ofUnique⟩

end Cech

open Cech

/-- `W_k^{2m-1} ≈ Σ_k^{2m-1}` for `m ≥ 2`, `k ≥ 1`. -/
theorem nonempty_homeomorph_sigmaSpace {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    Nonempty (Brieskorn (Fin.cons k (fun _ => 2) : Fin (m + 1) → ℕ) ≃ₜ SigmaSpace m k) := by
  obtain ⟨e⟩ := nonempty_equivariantHomeomorph_sigmaSpace_orthBrieskorn hm hk
  exact ⟨(orthBrieskornHomeomorph m k).symm.trans e.toHomeomorph.symm⟩

/-- **The integral cohomology of `Σ_k^{2m-1}`** for even `m ≥ 2` and `k ≥ 1`. -/
theorem SigmaSpace.cohomology_of_even {m k : ℕ} (hm : 2 ≤ m) (he : Even m) (hk : 1 ≤ k) :
    Nonempty (cohomology PUnit.{1} (SigmaSpace m k) ∅ intCoeff.{0} m ≃+ ZMod k) ∧
    Nonempty (cohomology PUnit.{1} (SigmaSpace m k) ∅ intCoeff.{0} (2 * m - 1) ≃+ ℤ) ∧
    ∀ i, i ≠ 0 → i ≠ m → i ≠ 2 * m - 1 →
      Subsingleton (cohomology PUnit.{1} (SigmaSpace m k) ∅ intCoeff.{0} i) := by
  have hX := isLocallyEuclidean (k := (k : ℤ)) hm
  have := secondCountableTopology (k := (k : ℤ)) hm
  have hk' : (k : ℤ) ≠ 0 := by omega
  have h0 := nonempty_addEquiv_int_zero hm (k : ℤ)
  have h1 := nonempty_addEquiv_zmod hm he (k : ℤ)
  rw [Int.natAbs_natCast] at h1
  have h2 : ∀ q, q ≠ 0 → q ≠ m - 1 → q ≠ 2 * m - 1 →
      Subsingleton (IntegralHomology q (SigmaSpace m k)) := fun q hq hq' hq'' => by
    by_cases h : q = m
    · rw [h]
      exact subsingleton_homology_self hm he hk'
    · exact subsingleton_homology hm k hq hq' h hq''
  have h3 := nonempty_addEquiv_int_top hm (k : ℤ)
  have h4 : ∀ q, q ≠ m - 1 → Subsingleton (IntegralHomology q (SigmaSpace m k)) ∨
      Nonempty (IntegralHomology q (SigmaSpace m k) ≃+ ℤ) := fun q hq => by
    by_cases h : q = 0
    · exact Or.inr (h ▸ h0)
    · by_cases h' : q = 2 * m - 1
      · exact Or.inr (h' ▸ h3)
      · exact Or.inl (h2 q h hq h')
  refine ⟨?_, ?_, fun i hi hi' hi'' => ?_⟩
  · have := nonempty_cohomology_equiv_zmod hX (i := m - 1) (by omega) h1
      (h2 _ (by omega) (by omega) (by omega))
    rwa [show m - 1 + 1 = m by omega] at this
  · rw [show 2 * m - 1 = 2 * m - 2 + 1 by omega] at h3 ⊢
    exact nonempty_cohomology_equiv_int hX (h4 _ (by omega)) h3
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    refine subsingleton_cohomology_of_homology hX (h4 j (by omega)) ?_
    by_cases h : j + 1 = m - 1
    · exact ⟨k, by omega, h ▸ h1⟩
    · exact ⟨1, one_ne_zero, nonempty_addEquiv_zmod_one (h2 (j + 1) hi h hi'')⟩

/-- **`Σ_k^{2m-1}` is an integral cohomology sphere** for odd `m ≥ 2` and odd `k`. -/
theorem SigmaSpace.isIntCohomologySphere_of_odd {m k : ℕ} (hm : 2 ≤ m) (ho : Odd m) (hk : Odd k) :
    IsIntCohomologySphere (SigmaSpace m k) (2 * m - 1) := by
  have hX := isLocallyEuclidean (k := (k : ℤ)) hm
  have := secondCountableTopology (k := (k : ℤ)) hm
  have := pathConnectedSpace hm (k : ℤ)
  have h0 := nonempty_addEquiv_int_zero hm (k : ℤ)
  have h2 : ∀ q, q ≠ 0 → q ≠ 2 * m - 1 → Subsingleton (IntegralHomology q (SigmaSpace m k)) :=
    fun q hq hq' => subsingleton_homology_of_odd hm ho (by exact_mod_cast hk) hq hq'
  have h3 := nonempty_addEquiv_int_top hm (k : ℤ)
  have h4 : ∀ q, Subsingleton (IntegralHomology q (SigmaSpace m k)) ∨
      Nonempty (IntegralHomology q (SigmaSpace m k) ≃+ ℤ) := fun q => by
    by_cases h : q = 0
    · exact Or.inr (h ▸ h0)
    · by_cases h' : q = 2 * m - 1
      · exact Or.inr (h' ▸ h3)
      · exact Or.inl (h2 q h h')
  refine isIntCohomologySphere_of_groups (by omega)
    (nonempty_intCohomology_zero_equiv.map LinearEquiv.toAddEquiv) (fun i hi hi' => ?_) ?_
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    exact subsingleton_cohomology_of_homology hX (h4 j)
      ⟨1, one_ne_zero, nonempty_addEquiv_zmod_one (h2 (j + 1) hi hi')⟩
  · rw [show 2 * m - 1 = 2 * m - 2 + 1 by omega] at h3 ⊢
    exact nonempty_cohomology_equiv_int hX (h4 _) h3

/-- **The integral cohomology of `W_k^{2m-1}`** for even `m ≥ 2` and `k ≥ 1`: `Ȟᵐ ≅ ℤ_k`,
`Ȟ²ᵐ⁻¹ ≅ ℤ`, and the other groups of positive degree vanish. -/
theorem cohomology_brieskorn_of_even {m k : ℕ} (hm : 2 ≤ m) (he : Even m) (hk : 1 ≤ k) {X : Type}
    [TopologicalSpace X] (e : X ≃ₜ Brieskorn (Fin.cons k (fun _ => 2) : Fin (m + 1) → ℕ)) :
    Nonempty (cohomology PUnit.{1} X ∅ intCoeff.{0} m ≃+ ZMod k) ∧
    Nonempty (cohomology PUnit.{1} X ∅ intCoeff.{0} (2 * m - 1) ≃+ ℤ) ∧
    ∀ i, i ≠ 0 → i ≠ m → i ≠ 2 * m - 1 →
      Subsingleton (cohomology PUnit.{1} X ∅ intCoeff.{0} i) := by
  obtain ⟨f⟩ := nonempty_homeomorph_sigmaSpace hm hk
  have E : ∀ i, cohomology PUnit.{1} X ∅ intCoeff.{0} i ≃+
      cohomology PUnit.{1} (SigmaSpace m k) ∅ intCoeff.{0} i := fun i =>
    (cohomologyIsoOfHomeomorph .rel intCoeff.{0} i (e.trans f).symm
      Set.preimage_empty).toLinearEquiv.toAddEquiv
  obtain ⟨⟨h1⟩, ⟨h2⟩, h3⟩ := SigmaSpace.cohomology_of_even hm he hk
  exact ⟨⟨(E _).trans h1⟩, ⟨(E _).trans h2⟩, fun i h h' h'' =>
    have := h3 i h h' h''
    (E i).toEquiv.subsingleton⟩

/-- **`W_k^{2m-1}` is an integral cohomology sphere** for odd `m ≥ 2` and odd `k` (Bredon,
*Introduction to Compact Transformation Groups*, Corollary V.9.3 (p. 275)). -/
theorem isIntCohomologySphere_brieskorn_of_odd {m k : ℕ} (hm : 2 ≤ m) (ho : Odd m) (hk : Odd k) :
    IsIntCohomologySphere (Brieskorn (Fin.cons k (fun _ => 2) : Fin (m + 1) → ℕ)) (2 * m - 1) := by
  obtain ⟨f⟩ := nonempty_homeomorph_sigmaSpace hm hk.pos
  exact (SigmaSpace.isIntCohomologySphere_of_odd hm ho hk).of_homeomorph f.symm

end TopComb
