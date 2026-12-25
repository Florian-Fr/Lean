module

public import TopComb.Algebra.ExtCyclic
public import TopComb.Cech.ManifoldSingularIso
public import TopComb.TransformationGroups.PlumbingOneTangent
public import TopComb.TransformationGroups.PlumbingTree.BoundaryConnected
public import TopComb.TransformationGroups.PlumbingTree.BundleClasses
public import TopComb.TransformationGroups.SigmaHomology.Homology
public import TopComb.TransformationGroups.SigmaSelfEquivalenceManifold
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension

/-!
# The Euler number of the tangent bundle of the sphere

Let `E` be the tangent disk bundle of `Sⁿ`, `n ≥ 2`, `S = ∂E` the bundle of the unit vectors, `U` a
generator of `Hⁿ(E, S) = ℤ` and `V` a generator of `Hⁿ(E) = ℤ`. The restriction `U|E = e V` has
`e = ±2` for `n` even and `e = 0` for `n` odd (G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), p. 271). Here the number is read off from `Hⁿ(S) = ℤ/e` and the
homology of `S = Σ_2^{2n-1}`.

* `TopComb.nonempty_coh_sigmaSpace_two`: `Hⁿ(Σ_2^{2n-1}) = ℤ/2` for `n` even and `ℤ` for `n` odd.
* `TopComb.TangentDisk.euler_eq`: the values of `e`.
-/

@[expose] public section

noncomputable section

open Set Metric Topology CategoryTheory Abelian AlgebraicTopology

namespace TopComb

/-! ### The group `Hⁿ(Σ_2^{2n-1})` -/

section Sigma

/-- An additive equivalence of modules over `ℤ` is linear. -/
def intLinearEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module ℤ A] [Module ℤ B]
    (e : A ≃+ B) : A ≃ₗ[ℤ] B :=
  { e with map_smul' := fun c x => map_intCast_smul e ℤ ℤ c x }

/-- The coefficient module of integral Čech cohomology is `ℤ`. -/
def intCoeffIso : Cech.intCoeff.{0} ≅ ModuleCat.of ℤ ℤ :=
  (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso

theorem nonempty_ext_intCoeff {A : ModuleCat.{0} ℤ} (e : A ≃+ ZMod 2) :
    Nonempty (Ext.{0} A Cech.intCoeff.{0} 1 ≃+ ZMod 2) := by
  obtain ⟨φ⟩ := nonempty_ext_zmod_int 2
  exact ⟨(TauCeti.extAddEquivOfIso (intLinearEquiv e).toModuleIso intCoeffIso 1).trans φ⟩

/-- The splitting of the universal coefficient sequence, as an additive equivalence. -/
def singularCoefficientAddEquiv {k : Type} [CommRing k]
    [∀ V : ModuleCat.{0} k, HasProjectiveDimensionLE V 1] (X : TopCat.{0}) (R M : ModuleCat.{0} k)
    [Module.Projective k R] (q : ℕ) : X.singularCohomology R k M (q + 1) ≃+
      Ext.{0} (((singularHomologyFunctor (ModuleCat.{0} k) q).obj R).obj X) M 1 ×
        (((singularHomologyFunctor (ModuleCat.{0} k) (q + 1)).obj R).obj X ⟶ M) :=
  (X.singularUniversalCoefficientEquiv R M q).toAddEquiv

/-- **The universal coefficient theorem for Čech cohomology** of a locally Euclidean space. -/
theorem nonempty_coh_equiv_ext_prod {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] {d : ℕ} (hX : Cech.IsLocallyEuclidean d X) (q : ℕ) :
    Nonempty (Coh X ∅ (q + 1) ≃+
      Ext.{0} (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X)) Cech.intCoeff.{0} 1 ×
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (q + 1)).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X) ⟶ Cech.intCoeff.{0})) := by
  have := Cech.isIso_cechToSingular_of_isLocallyEuclidean ℤ Cech.intCoeff.{0} hX (q + 1)
  exact ⟨(asIso (Cech.cechToSingular (TopCat.of X) ℤ Cech.intCoeff.{0}
    (q + 1))).toLinearEquiv.toAddEquiv.trans (singularCoefficientAddEquiv (TopCat.of X)
      (ModuleCat.of ℤ ℤ) Cech.intCoeff.{0} q)⟩

/-- **`Hⁿ(Σ_2^{2n-1})`** is `ℤ/2` for `n` even and `ℤ = ℤ/0` for `n` odd. -/
theorem nonempty_coh_sigmaSpace_two {m : ℕ} (hm : 1 ≤ m) :
    Nonempty (Coh (SigmaSpace (m + 1) (2 : ℕ)) ∅ (m + 1) ≃+
      ZMod (if Even (m + 1) then 2 else 0)) := by
  have hn : 2 ≤ m + 1 := by omega
  have hX := SigmaSpace.isLocallyEuclidean (n := m + 1) (2 : ℕ) hn
  have : SecondCountableTopology (SigmaSpace (m + 1) (2 : ℕ)) :=
    hX.secondCountableTopology_of_compactSpace
  obtain ⟨φ⟩ := nonempty_coh_equiv_ext_prod hX m
  obtain ⟨e⟩ := SigmaSpace.nonempty_addEquiv_zmod_coeff hn (2 : ℕ)
  let H (q : ℕ) : ModuleCat.{0} ℤ :=
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (SigmaSpace (m + 1) (2 : ℕ)))
  by_cases he : Even (m + 1)
  · rw [ite_eq_left he]
    have h₁ : SigmaSpace.coeff (m + 1) (2 : ℕ) = -2 := ite_eq_left he
    have h₂ := SigmaSpace.subsingleton_homology_of_coeff_ne hn (k := (2 : ℕ)) (by rw [h₁]; simp)
    rw [h₁] at e
    obtain ⟨ψ⟩ := nonempty_ext_intCoeff (A := H m) e
    have hz : Limits.IsZero (H (m + 1)) := @ModuleCat.isZero_of_subsingleton _ _ _ h₂
    have : Unique (H (m + 1) ⟶ Cech.intCoeff.{0}) := ⟨⟨0⟩, fun _ => hz.eq_of_src _ _⟩
    exact ⟨(φ.trans AddEquiv.prodUnique).trans ψ⟩
  · rw [ite_eq_right he]
    have h₁ : SigmaSpace.coeff (m + 1) (2 : ℕ) = 0 := by
      rw [SigmaSpace.coeff, ite_eq_right he, ite_eq_left (by simp)]
    obtain ⟨ψ⟩ := SigmaSpace.nonempty_addEquiv_int_of_coeff_eq hn h₁
    rw [h₁] at e
    have i₁ : H m ≅ ModuleCat.of ℤ ℤ := (intLinearEquiv (A := H m) (B := ℤ) e).toModuleIso
    have i₂ : H (m + 1) ≃ₗ[ℤ] ℤ := intLinearEquiv (A := H (m + 1)) (B := ℤ) ψ
    have hp : Projective (H m) := Projective.of_iso i₁.symm
      (inferInstanceAs (Projective (ModuleCat.of ℤ ℤ)))
    have : Unique (Ext.{0} (H m) Cech.intCoeff.{0} 1) :=
      ⟨⟨0⟩, fun x => Ext.eq_zero_of_projective x⟩
    let e₂ : (H (m + 1) ⟶ Cech.intCoeff.{0}) ≃+ ℤ :=
      ((ModuleCat.homAddEquiv.trans (LinearEquiv.congrLeft Cech.intCoeff.{0} ℤ i₂).toAddEquiv).trans
        (LinearMap.ringLmapEquivSelf ℤ ℤ Cech.intCoeff.{0}).toAddEquiv).trans
          (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toAddEquiv
    exact ⟨(φ.trans AddEquiv.uniqueProd).trans e₂⟩

end Sigma

/-! ### The Euler number -/

namespace TangentDisk

variable {m : ℕ}

/-- `Hⁿ(S)` for the bundle `S` of the unit vectors. -/
theorem nonempty_coh_unitVectors (hm : 1 ≤ m) :
    Nonempty (Coh (UnitVectors (m + 1)) ∅ (m + 1) ≃+ ZMod (if Even (m + 1) then 2 else 0)) := by
  obtain ⟨φ⟩ := nonempty_coh_sigmaSpace_two hm
  obtain ⟨θ⟩ := nonempty_equivariantHomeomorph_unitTangentSphere_sigmaSpace
    (show 2 ≤ m + 1 by omega)
  let e := (unitVectorsHomeomorph (m + 1)).trans θ.toHomeomorph
  exact ⟨(LinearEquiv.ofBijective _ (bijective_pull_homeomorph (A := ∅) (B := ∅) (i := m + 1) e
    rfl)).symm.toAddEquiv.trans φ⟩

/-- **The Euler number of the tangent bundle of `Sⁿ`**, `n = m + 1 ≥ 2` (Bredon, *Introduction to
Compact Transformation Groups*, p. 271): if generators `U` of `Hⁿ(E, S)` and `V` of `Hⁿ(E)` satisfy
`U|E = e V`, then `e = ±2` for `n` even and `e = 0` for `n` odd. -/
theorem euler_eq (hm : 1 ≤ m) {U : Coh (TangentDisk (m + 1)) (unitSet m) (m + 1)} (hU : IsGen U)
    {V : Coh (TangentDisk (m + 1)) ∅ (m + 1)} (hV : IsGen V) {e : ℤ}
    (he : pull continuous_id (empty_subset _) (m + 1) U = e • V) :
    e.natAbs = if Even (m + 1) then 2 else 0 := by
  have hj : IsClosedEmbedding (Subtype.val : UnitVectors (m + 1) → TangentDisk (m + 1)) :=
    isClosed_unitSet.isClosedEmbedding_subtypeVal
  have hB : ∅ ∪ range (Subtype.val : UnitVectors (m + 1) → TangentDisk (m + 1)) = unitSet m := by
    rw [empty_union]
    exact Set.ext fun q => ⟨by rintro ⟨q, rfl⟩; exact q.2, fun h => ⟨⟨q, h⟩, rfl⟩⟩
  have h₀ := subsingleton_coh_unit (m := m) (i := m + 1 + 1) (by omega) (by omega)
  obtain ⟨δ, hδ, -⟩ := exists_connecting hj isClosed_empty hB rfl (m + 1)
  have hex := exact_pull hj isClosed_empty hB rfl (m + 1)
  set ρ := pull (A := ∅) (B := ∅) hj.continuous (empty_subset _) (m + 1)
  let f : ℤ →+ Coh (UnitVectors (m + 1)) ∅ (m + 1) := zmultiplesHom _ (ρ V)
  have hf (c : ℤ) : f c = ρ (c • V) := (map_zsmul ρ c V).symm
  obtain ⟨φ⟩ := AddMonoidHom.nonempty_addEquiv_zmod f (b := e) (fun y => by
    obtain ⟨x, rfl⟩ := (hδ y).1 (Subsingleton.elim _ _)
    obtain ⟨c, rfl⟩ := hV.2 x
    exact ⟨c, hf c⟩) fun c => by
    rw [hf]
    refine (hex _).trans ⟨?_, ?_⟩
    · rintro ⟨x, hx⟩
      obtain ⟨a, rfl⟩ := hU.2 x
      refine ⟨a, hV.1 ?_⟩
      change c • V = (e * a) • V
      rw [← hx, mul_comm, mul_smul, ← he]
      exact map_zsmul _ a U
    · rintro ⟨a, rfl⟩
      refine ⟨a • U, ?_⟩
      rw [map_zsmul, mul_comm, mul_smul, ← he]
  obtain ⟨ψ⟩ := nonempty_coh_unitVectors hm
  have h := Nat.card_congr (φ.symm.trans ψ).toEquiv
  rwa [Nat.card_zmod, Nat.card_zmod] at h

end TangentDisk

end TopComb
