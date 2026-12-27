module

public import TopComb.BorelGeneralGroups.DiscreteComparison
public import TopComb.Cohomology.BorelInduction
public import TopComb.Cohomology.ElementaryCharacters
public import TopComb.ElementaryAbelianIndex.NilpotentClasses

/-!
# A regular class with trivial restriction to the proper subgroups

Let `p` be a prime and `G` a finite elementary abelian `p`-group. There is a class
`ξ ∈ H^*(BG; 𝔽_p)` which is a product of classes of nontrivial characters `G → ℤ/p`, so that it lies
in the polynomial part of the cohomology, whose restriction to every proper subgroup is zero and for
which the multiplication by `ξ` is injective
(`TopComb.ElementaryLocalization.exists_restriction_eq_zero`). The cohomology `H^*(BG; 𝔽_p)` is
taken for the model of `BG` given by the realization of a simplicial complex;
`TopComb.JoinBorel.exists_injective_vanishesOnProperOrbits` is the corresponding statement for
Milnor's join, with `H^*(EG ×_G G/H; 𝔽_p)` in place of `H^*(BH; 𝔽_p)`. The two conditions agree:
`TopComb.vanishesOn_discreteOrbit_iff`.

References: W.-Y. Hsiang, *Cohomology Theory of Topological Transformation Groups*, Chapter III;
P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
J. Topology 8 (2015), Section 4.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology

namespace TopComb

/-! ### Restriction to a subgroup and orbits -/

section Restriction

variable {G : Type} [Group G] {k : Type} [CommRing k]

/-- A class that vanishes on the orbit `G/H` has trivial restriction to `H`. -/
theorem BorelClass.VanishesOn.restriction_eq_zero {H : Subgroup G} {a : BorelClass G k}
    (h : a.VanishesOn (DiscreteOrbit H)) :
    TopCat.singularCohomologyMap (TopCat.ofHom H.subtype.classifyingSpaceMap) a.1 a.2 = 0 := by
  let : MulAction H PUnit.{1} := { smul := fun _ x ↦ x, one_smul _ := rfl, mul_smul _ _ _ := rfl }
  have hx : (MulAction.fixedPoints H PUnit.{1}).Nonempty := ⟨PUnit.unit, fun _ ↦ rfl⟩
  apply borelBaseCohomologyPullback_injective hx
  rw [map_zero]
  refine Volovikov.singularCohomologyMap_borelBaseProj_classifyingSpaceMap_eq_zero H.subtype
    (⟨fun _ ↦ QuotientGroup.mk 1, continuous_const⟩ : C(PUnit.{1}, DiscreteOrbit H))
      (fun g _ ↦ ?_) a.2 h
  refine (QuotientGroup.eq.2 ?_ : (QuotientGroup.mk 1 : G ⧸ H) = QuotientGroup.mk (g.1 * 1))
  simp

/-- **Restriction and orbits**: over a field a class of `H^*(BG)` has trivial restriction to a
subgroup `H` if and only if its image in `H^*(EG ×_G G/H)` is zero. -/
theorem vanishesOn_discreteOrbit_iff {k : Type} [Field k] {H : Subgroup G} {a : BorelClass G k} :
    a.VanishesOn (DiscreteOrbit H) ↔
      TopCat.singularCohomologyMap (TopCat.ofHom H.subtype.classifyingSpaceMap) a.1 a.2 = 0 := by
  refine ⟨BorelClass.VanishesOn.restriction_eq_zero, fun h ↦ ?_⟩
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let : MulAction H PUnit.{1} := { smul := fun _ x ↦ x, one_smul _ := rfl, mul_smul _ _ _ := rfl }
  have : ContinuousConstSMul H PUnit.{1} := ⟨fun _ ↦ continuous_const⟩
  let f : EquivariantMap G (DiscreteOrbit H) (TwistedProduct H PUnit.{1}) :=
    { toFun := Quotient.lift (s := QuotientGroup.leftRel H)
        (fun g ↦ (TwistedProduct.mk g PUnit.unit : TwistedProduct H PUnit.{1})) fun g g' hg ↦ by
          have hg' : g⁻¹ * g' ∈ H := QuotientGroup.leftRel_apply.1 hg
          have h₁ := TwistedProduct.mk_mul_smul (A := PUnit.{1}) g (⟨_, hg'⟩ : H) PUnit.unit
          rw [mul_inv_cancel_left] at h₁
          exact h₁.symm
      continuous_toFun := continuous_of_discreteTopology
      map_smul' g x := by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
        exact (TwistedProduct.smul_mk g x PUnit.unit).symm }
  refine BorelClass.VanishesOn.of_equivariantMap ?_ f
  refine (bijective_borelInduction H PUnit.{1} k a.1).1 (Eq.trans ?_ (map_zero _).symm)
  have h₁ := borelBaseProj_comp_borelChangeOfGroup H.subtype
    (⟨fun x ↦ TwistedProduct.mk 1 x, TwistedProduct.continuous_mk_one⟩ :
      C(PUnit.{1}, TwistedProduct H PUnit.{1})) fun g x ↦ TwistedProduct.mk_one_smul g x
  have h₂ := Volovikov.singularCohomologyMap_ofHom_comp_apply (F := k) (n := a.1)
    (borelInductionMap H PUnit.{1}) (borelBaseProj G (TwistedProduct H PUnit.{1})) a.2
  refine h₂.symm.trans ?_
  refine (congrArg (fun φ ↦ TopCat.singularCohomologyMap (TopCat.ofHom φ) a.1 a.2) h₁).trans ?_
  refine (Volovikov.singularCohomologyMap_ofHom_comp_apply _ _ _ a.2).trans ?_
  exact (congrArg _ h).trans (map_zero _)

end Restriction

namespace ElementaryLocalization

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G]

/-- **A regular class with trivial restriction to the proper subgroups.** For a finite elementary
abelian `p`-group `G` there is a product `ξ` of classes of nontrivial characters `G → ℤ/p` such that
the multiplication by `ξ` on `H^*(BG; 𝔽_p)` is injective and `ξ` is mapped to zero in
`H^*(EG ×_G G/H; 𝔽_p)` for every proper subgroup `H`. -/
theorem exists_vanishesOn_proper [Finite G] (hexp : ∀ g : G, g ^ p = 1) :
    ∃ ξ ∈ denominators p (⊤ : Subgroup G), Regular ξ.2 ∧
      ∀ H : Subgroup G, H ≠ ⊤ → ξ.VanishesOn (DiscreteOrbit H) := by
  have := Fintype.ofFinite {H : Subgroup G // H ≠ ⊤}
  let e := (Fintype.equivFin {H : Subgroup G // H ≠ ⊤}).symm
  obtain ⟨ξ, hξ, h⟩ := exists_mem_forall_vanishesOn (multiplicative p (⊤ : Subgroup G))
    (fun j ↦ DiscreteOrbit (e j).1) fun j ↦
      (mem_family hexp ⊤ (e j).1).2 fun h ↦ (e j).2 (top_le_iff.1 h)
  refine ⟨ξ, hξ, regular hexp hξ, fun H hH ↦ ?_⟩
  have h₁ := h (e.symm ⟨H, hH⟩)
  rwa [e.apply_symm_apply] at h₁

/-- **A regular class with trivial restriction to the proper subgroups**: for a finite elementary
abelian `p`-group `G` there is a product `ξ` of classes of nontrivial characters `G → ℤ/p` such that
the multiplication by `ξ` on `H^*(BG; 𝔽_p)` is injective and the restriction of `ξ` to
`H^*(BH; 𝔽_p)` is zero for every proper subgroup `H`. -/
theorem exists_restriction_eq_zero [Finite G] (hexp : ∀ g : G, g ^ p = 1) :
    ∃ ξ ∈ denominators p (⊤ : Subgroup G), Regular ξ.2 ∧ ∀ H : Subgroup G, H ≠ ⊤ →
      TopCat.singularCohomologyMap (TopCat.ofHom H.subtype.classifyingSpaceMap) ξ.1 ξ.2 = 0 := by
  obtain ⟨ξ, hξ, hr, h⟩ := exists_vanishesOn_proper hexp
  exact ⟨ξ, hξ, hr, fun H hH ↦ (h H hH).restriction_eq_zero⟩

end ElementaryLocalization

/-! ### Milnor's model -/

namespace JoinBorel

section Discrete

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] {k : Type} [CommRing k]

variable (G k) in
/-- **The comparison of the cohomology of the two models of `BG`** for a discrete group. -/
def comparisonBaseEquiv (n : ℕ) : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) n ≃ₗ[k]
    CohomologyGroup k (TopCat.of (classifyingSpace G)) n :=
  have := isIso_comparisonBase (G := G) (ModuleCat.of k k) k (ModuleCat.of k k) n
  (asIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
    (TopCat.ofHom (comparisonBase G)) n)).toLinearEquiv

theorem comparisonBaseEquiv_apply (n : ℕ)
    (u : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) n) :
    comparisonBaseEquiv G k n u = cohomologyMap (TopCat.ofHom (comparisonBase G)) n u := rfl

theorem comparisonBaseEquiv_cup {p q n : ℕ} (h : p + q = n)
    (u : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) p)
    (v : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) q) :
    comparisonBaseEquiv G k n (cohomologyCup h u v) =
      cohomologyCup h (comparisonBaseEquiv G k p u) (comparisonBaseEquiv G k q v) :=
  (TopCat.singularCup_naturality _ _ _ _ _ _ _ _ _ _).symm

variable {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- A class of `H^*(BG; k)` is mapped to zero in the cohomology of the Borel construction in one
model if and only if this holds in the other model. -/
theorem cohomologyMap_projHom_eq_zero_iff {n : ℕ}
    (u : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) n) :
    cohomologyMap (projHom G X) n u = 0 ↔
      cohomologyMap (TopCat.ofHom (borelBaseProj G X)) n (comparisonBaseEquiv G k n u) = 0 := by
  have := isIso_comparisonMap (G := G) (X := X) (ModuleCat.of k k) k (ModuleCat.of k k) n
  let c := (asIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k k) (TopCat.ofHom (comparisonMap G X)) n)).toLinearEquiv
  have h₁ : TopCat.ofHom (comparisonMap G X) ≫ projHom G X =
      TopCat.ofHom (borelBaseProj G X) ≫ TopCat.ofHom (comparisonBase G) :=
    discreteComparison_proj (⊥ : SubMulAction G X)
  have h₂ : c (cohomologyMap (projHom G X) n u) =
      cohomologyMap (TopCat.ofHom (borelBaseProj G X)) n (comparisonBaseEquiv G k n u) := by
    have h₃ := congrArg (fun f ↦ TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) f n) h₁
    simp only [TopCat.singularCohomologyMap_comp] at h₃
    exact ConcreteCategory.congr_hom h₃ u
  rw [← h₂]
  exact c.map_eq_zero_iff.symm

end Discrete

/-- **A regular class that vanishes on the proper orbits**, for Milnor's model of `BG`: for a finite
elementary abelian `p`-group `G` there is a class `ξ ∈ H^s(BG; 𝔽_p)` such that `u ↦ ξ ∪ u` is
injective in all degrees and `ξ` is mapped to zero in `H^s(EG ×_G G/H; 𝔽_p)` for every proper
subgroup `H`. -/
theorem exists_injective_vanishesOnProperOrbits {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G]
    [TopologicalSpace G] [DiscreteTopology G] [Finite G] (hexp : ∀ g : G, g ^ p = 1) :
    ∃ (s : ℕ) (ξ : CohomologyGroup (ZMod p) (TopCat.of (MilnorJoin.Base G)) s),
      VanishesOnProperOrbits G ξ ∧
        ∀ (q n : ℕ) (h : s + q = n), Function.Injective (cohomologyCup h ξ) := by
  obtain ⟨⟨s, ξ⟩, -, hr, hv⟩ := ElementaryLocalization.exists_vanishesOn_proper hexp
  refine ⟨s, (comparisonBaseEquiv G (ZMod p) s).symm ξ, fun H hH ↦ ?_, fun q n h u v huv ↦ ?_⟩
  · rw [cohomologyMap_projHom_eq_zero_iff, LinearEquiv.apply_symm_apply]
    exact hv H hH
  · have h₁ := congrArg (comparisonBaseEquiv G (ZMod p) n) huv
    rw [comparisonBaseEquiv_cup, comparisonBaseEquiv_cup, LinearEquiv.apply_symm_apply] at h₁
    exact (comparisonBaseEquiv G (ZMod p) q).injective (hr q n h h₁)

end JoinBorel

end TopComb
