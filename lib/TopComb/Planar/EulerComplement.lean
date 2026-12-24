module

public import TopComb.Cohomology.AlexanderDuality.Spheres
public import TopComb.BorelCech.CircleProjectiveSphere
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TopComb.Planar.Drawing
import TopComb.TransformationGroups.OnePointAction

@[expose] public section

/-!
# The components of the complement of a compact plane set

For a compact set `K ⊆ ℂ` with finitely generated first integral Čech cohomology group, the
complement `ℂ ∖ K` has exactly `rank Ȟ¹(K; ℤ) + 1` connected components
(`TopComb.ncard_components_compl`). This is Alexander duality in the sphere `S² = ℂ ∪ {∞}` for the
closed set `C = K ∪ {∞}`: in the exact sequence

`0 = Ȟ¹(S²) → Ȟ¹(C) → Ȟ²(S², C) → Ȟ²(S²) → Ȟ²(C)`

the group `Ȟ²(S², C)` is `H₀(ℂ ∖ K)`, the last map is zero because `C ≠ S²`, and
`Ȟ¹(C) ≅ Ȟ¹(K)`. No regularity of `K` is assumed.

The components of a set `U` are described as subsets of the plane, `TopComb.components U`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Set Topology Module TauCeti OnePoint

namespace TopComb

/-! ### Ranks -/

/-- In an exact sequence `0 → A → B → C → 0` of modules over a domain, with `A` and `C` finitely
generated, `B` is finitely generated and its rank is the sum of the ranks. -/
theorem finite_and_finrank_of_exact {R A B C : Type*} [CommRing R] [IsDomain R] [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup C] [Module R A] [Module R B] [Module R C] [Module.Finite R A]
    [Module.Finite R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C} (hf : Function.Injective f)
    (hg : Function.Surjective g) (h : Function.Exact f g) :
    Module.Finite R B ∧ finrank R B = finrank R A + finrank R C := by
  have hfin := Module.Finite.of_exact h hg
  refine ⟨hfin, ?_⟩
  have h₁ := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.exact_iff.1 h, LinearMap.range_eq_top.2 hg, finrank_top,
    LinearMap.finrank_range_of_inj hf] at h₁
  lia

/-! ### Components and singular homology -/

/-- **`H₀` counts components**: for a locally path-connected space `Y` whose group `H₀(Y; ℤ)` is
finitely generated, the number of connected components is finite, and it is the rank. -/
theorem finite_connectedComponents_and_card {Y : Type} [TopologicalSpace Y]
    [LocallyPathConnectedSpace Y]
    [Module.Finite ℤ (AlexanderDuality.singularHomology AlexanderDuality.intModule 0
      (TopCat.of Y))] :
    Finite (ConnectedComponents Y) ∧ Nat.card (ConnectedComponents Y) =
      finrank ℤ (AlexanderDuality.singularHomology AlexanderDuality.intModule 0
        (TopCat.of Y)) := by
  classical
  let e : ZerothHomotopy Y ≃ ConnectedComponents Y :=
    Equiv.ofBijective ZerothHomotopy.toConnectedComponents ⟨fun a b =>
      Quotient.inductionOn₂ a b fun x y h => by
        have h : connectedComponent x = connectedComponent y := ConnectedComponents.coe_eq_coe.1 h
        have hy : y ∈ pathComponent x := by
          rw [pathComponent_eq_connectedComponent, h]
          exact mem_connectedComponent
        exact Quotient.sound hy, ZerothHomotopy.toConnectedComponents_surjective⟩
  let f := ((TopCat.of Y).singularHomology₀Iso AlexanderDuality.intModule ≪≫
    ModuleCat.coprodIsoDirectSum _).toLinearEquiv
  have hr := f.rank_eq
  rw [← finrank_eq_rank, rank_directSum] at hr
  have hr' : ((finrank ℤ (AlexanderDuality.singularHomology AlexanderDuality.intModule 0
      (TopCat.of Y)) : ℕ) : Cardinal) = Cardinal.mk (ZerothHomotopy Y) :=
    hr.trans (by
      change Cardinal.sum (fun _ : ZerothHomotopy Y => Module.rank ℤ ℤ) = _
      rw [Module.rank_self, Cardinal.sum_const', mul_one])
  have hfin : Finite (ZerothHomotopy Y) :=
    Cardinal.mk_lt_aleph0_iff.1 (hr' ▸ Cardinal.natCast_lt_aleph0)
  refine ⟨Finite.of_equiv _ e, ?_⟩
  rw [← Nat.card_congr e, Nat.card, ← hr', Cardinal.toNat_natCast]

/-! ### Alexander duality for a compact plane set -/

section Plane

open Cech AlexanderDuality

/-- The closed set `K ∪ {∞}` of the sphere `ℂ ∪ {∞}`. -/
def addInfty (K : Set ℂ) : Set (OnePoint ℂ) :=
  (↑) '' K ∪ {∞}

variable {K : Set ℂ}

theorem isClosed_addInfty (hK : IsCompact K) : IsClosed (addInfty K) :=
  (hK.image OnePoint.continuous_coe).isClosed.union isClosed_singleton

theorem addInfty_ne_univ (hK : IsCompact K) : addInfty K ≠ univ := fun h => by
  refine noncompact_univ ℂ ((eq_univ_of_forall fun z => ?_ : K = univ) ▸ hK)
  rcases (h ▸ mem_univ (z : OnePoint ℂ) : (z : OnePoint ℂ) ∈ addInfty K) with ⟨w, hw, hz⟩ | hz
  · exact OnePoint.coe_injective hz ▸ hw
  · exact (OnePoint.coe_ne_infty z hz).elim

/-- **A one-point space has no cohomology in positive degrees.** -/
theorem subsingleton_cohomology_succ_of_unique (Y : Type) [TopologicalSpace Y] [Unique Y]
    (n : ℕ) : Subsingleton (cohomology PUnit.{1} Y ∅ intCoeff.{0} (n + 1)) := by
  have := ModuleCat.subsingleton_of_isZero (isZero_cohomology_point intCoeff.{0} n)
  exact (bijective_pointCohomologyMap (Y := Y) intCoeff.{0} (n + 1)).2.subsingleton

/-- **An isolated point does not change the first cohomology**: `Ȟ¹(K ∪ {∞}; ℤ) ≅ Ȟ¹(K; ℤ)`. -/
theorem nonempty_cohomology_addInfty_equiv (hK : IsCompact K) :
    Nonempty (cohomology PUnit.{1} (addInfty K) ∅ intCoeff.{0} 1 ≃ₗ[ℤ]
      cohomology PUnit.{1} K ∅ intCoeff.{0} 1) := by
  have := isCompact_iff_compactSpace.1 (isClosed_addInfty hK).isCompact
  let C₁ : Set (addInfty K) := Subtype.val ⁻¹' ((↑) '' K)
  let C₂ : Set (addInfty K) := Subtype.val ⁻¹' {∞}
  have h₁ : IsClosed C₁ :=
    (hK.image OnePoint.continuous_coe).isClosed.preimage continuous_subtype_val
  have h₂ : IsClosed C₂ := isClosed_singleton.preimage continuous_subtype_val
  have hcov : C₁ ∪ C₂ = univ := eq_univ_of_forall fun x => x.2
  have hdisj : C₁ ∩ C₂ = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro x ⟨⟨z, -, hz⟩, hx⟩
    exact OnePoint.coe_ne_infty z (hz.trans hx)
  let e₂ : Unique C₂ :=
    { default := ⟨⟨∞, Or.inr rfl⟩, rfl⟩
      uniq := fun x => Subtype.ext (Subtype.ext x.2) }
  have hs := subsingleton_cohomology_succ_of_unique C₂ 0
  let φ : K → C₁ := fun z => ⟨⟨(z : ℂ), Or.inl ⟨z, z.2, rfl⟩⟩, ⟨z, z.2, rfl⟩⟩
  have hφ : Continuous φ := ((OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk
    _).subtype_mk _
  have := isCompact_iff_compactSpace.1 hK
  let ψ : K ≃ₜ C₁ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ
    ⟨fun x y h => Subtype.ext (OnePoint.coe_injective
      (congrArg (fun c : C₁ => (c.1 : OnePoint ℂ)) h)), by
      rintro ⟨⟨x, hx⟩, z, hz, h⟩
      exact ⟨⟨z, hz⟩, Subtype.ext (Subtype.ext h)⟩⟩) hφ
  let E := disjointUnionEquiv (A := (∅ : Set (addInfty K))) isClosed_empty h₁ h₂ hcov
    intCoeff.{0} hdisj 1
  have hE : Function.Bijective (LinearMap.fst ℤ (cohomology PUnit.{1} C₁ ∅ intCoeff.{0} 1)
      (cohomology PUnit.{1} C₂ ∅ intCoeff.{0} 1)) :=
    ⟨fun x y h => Prod.ext h (Subsingleton.elim _ _), LinearMap.fst_surjective⟩
  exact ⟨(E.trans (LinearEquiv.ofBijective _ hE)).trans
    (cohomologyIsoOfHomeomorph .rel intCoeff.{0} 1 ψ rfl).toLinearEquiv⟩

/-- **The number of components of the complement of a compact plane set**: if `K ⊆ ℂ` is compact and
`Ȟ¹(K; ℤ)` is finitely generated, then `ℂ ∖ K` has exactly `rank Ȟ¹(K; ℤ) + 1` components. -/
theorem ncard_components_compl (hK : IsCompact K)
    [Module.Finite ℤ (cohomology PUnit.{1} K ∅ intCoeff.{0} 1)] :
    (components Kᶜ).Finite ∧ (components Kᶜ).ncard =
      finrank ℤ (cohomology PUnit.{1} K ∅ intCoeff.{0} 1) + 1 := by
  obtain ⟨e₁⟩ := nonempty_cohomology_addInfty_equiv hK
  have hC := isClosed_addInfty hK
  have hd : finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hS : IsIntCohomologySphere (OnePoint ℂ) 2 := BorelCech.isIntCohomologySphere_onePoint_complex
  have hpre : PreconnectedSpace (OnePoint ℂ) := hS.preconnectedSpace two_ne_zero
  have := hS.subsingleton (i := 1) one_ne_zero (by decide)
  obtain ⟨e₂⟩ := hS 2
  have : Module.Finite ℤ (cohomology PUnit.{1} (OnePoint ℂ) ∅ intCoeff.{0} 2) :=
    .equiv e₂.symm
  have hr₂ : finrank ℤ (cohomology PUnit.{1} (OnePoint ℂ) ∅ intCoeff.{0} 2) = 1 := by
    rw [e₂.finrank_eq]
    simp
  have : Module.Finite ℤ (cohomology PUnit.{1} (addInfty K) ∅ intCoeff.{0} 1) := .equiv e₁.symm
  -- the exact sequence of `(S², C)`
  have hinj : Function.Injective (closedConnecting (addInfty K) intCoeff.{0} 1 hC).hom := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := (exact_closedPair₂ _ _ 1 hC x).1 hx
    rw [Subsingleton.elim y 0, map_zero]
  have hsurj : Function.Surjective (cohomologyMapOfSubset PUnit.{1} .rel
      (empty_subset (addInfty K)) intCoeff.{0} 2).hom := fun x => by
    refine (exact_closedPair₁ _ _ 2 hC x).1 ?_
    have := secondCountableTopology_onePoint (X := ℂ)
    have hX : IsLocallyEuclidean 2 (OnePoint ℂ) :=
      isLocallyEuclidean_iff.2 fun x => hd ▸ isLocallyEuclideanAt_of_chartedSpace (E := ℂ) x
    rw [cohomologyRestriction_eq_zero_of_ne_univ _ hX hC (addInfty_ne_univ hK)]
    rfl
  obtain ⟨hf, hr⟩ := finite_and_finrank_of_exact hinj hsurj (exact_closedPair₃ _ _ 1 hC)
  -- duality
  let j : TopCat.of (Kᶜ : Set ℂ) ⟶ TopCat.of (OnePoint ℂ) :=
    TopCat.ofHom ⟨fun z => ((z : ℂ) : OnePoint ℂ),
      OnePoint.continuous_coe.comp continuous_subtype_val⟩
  have hU : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hj : IsOpenEmbedding j :=
    OnePoint.isOpenEmbedding_coe.comp hU.isOpenEmbedding_subtypeVal
  have hjC : (range j)ᶜ = addInfty K := by
    ext x
    induction x using OnePoint.rec with
    | infty => simp [addInfty, j]
    | coe z => simp [addInfty, j]
  let U : Opens ℂ := ⟨Kᶜ, hU⟩
  let o : HomologicalOrientation ℂ ℂ 2 :=
    (HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := ℂ) hd).some
  let o' : HomologicalOrientation U ℂ 2 := o.comap U.isOpenEmbedding'
  have hb := bijective_duality (Y := U) o' hd intModule (Z := TopCat.of (OnePoint ℂ)) (j := j) hj
    hjC 2 0 rfl
  let e₃ := (coefficientIso (G := PUnit.{1}) .rel (addInfty K) 2
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).toLinearEquiv.trans
      (LinearEquiv.ofBijective _ hb)
  have : Module.Finite ℤ (singularHomology intModule 0 (TopCat.of (Kᶜ : Set ℂ))) := .equiv e₃
  have : LocallyPathConnectedSpace (Kᶜ : Set ℂ) := hU.locallyPathConnectedSpace
  obtain ⟨h₁, h₂⟩ := finite_connectedComponents_and_card (Y := (Kᶜ : Set ℂ))
  let e := connectedComponentsEquivComponents (Kᶜ : Set ℂ)
  have : Finite (components Kᶜ) := Finite.of_equiv _ e
  refine ⟨Set.toFinite _, ?_⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, h₂, ← e₁.finrank_eq]
  exact e₃.finrank_eq.symm.trans (hr.trans (congrArg _ hr₂))

end Plane

end TopComb
