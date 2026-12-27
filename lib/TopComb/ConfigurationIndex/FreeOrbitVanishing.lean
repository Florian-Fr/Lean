module

public import TopComb.AKS.Extension
public import TopComb.BurnsideRingLie.FiniteGroups
public import TopComb.ClassifyingSpaces.Circle.CohomologyRing
public import TopComb.Cohomology.BorelBasics
public import TopComb.Covering.PrincipalCharts
public import TopComb.Dimension.EpsilonMaps
public import TopComb.Dimension.FiniteOrbit
public import TopComb.EulerCharacteristic.SingularComparison
public import TopComb.EquivariantRetracts.Characterization
public import TopComb.Index.FadellHusseini.VolovikovIndex
public import TopComb.Nerve.ConvexNerve
public import TopComb.TransformationGroups.TrivialFixed

/-!
# Borel cohomology of free actions on complexes of finite dimension

Let a finite group `G` act freely on a Euclidean neighbourhood retract `X` of covering dimension at
most `n`. The orbit space `X/G` is again a Euclidean neighbourhood retract of covering dimension at
most `n`, so its singular cohomology agrees with its Čech cohomology and vanishes in the degrees
above `n`. The Borel cohomology of `X` is the cohomology of `X/G`. If `Y` is a `G`-space with a
`G`-map to `X`, the homomorphism `H^j(BG; k) → H^j(Y_G; k)` is therefore zero for `j > n`: the
Fadell–Husseini index of `Y` contains all classes of degree larger than `n`.

This applies to the realization `|K|` of a finite simplicial complex `K` of dimension `n` with a
free simplicial action.

## Main results

* `subsingleton_cohomology_orbitSpace_of_free`, `subsingleton_cohomology_borelSpace_of_free`:
  vanishing above the dimension.
* `cohomologyMap_borelBaseProj_eq_zero_of_free`: the consequence for `G`-spaces with a map to `X`.
* `isENR_realization`, `hasCoveringDimLE_realization_of_card_le`: the realization of a finite
  complex.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology Topology MulAction Set

namespace TopComb.ConfigurationIndex

/-! ### Free actions of finite groups on neighbourhood retracts -/

section Free

variable {G : Type} [Group G] [Finite G] {X : Type} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {n : ℕ}

/-- The orbit space of a free action of a finite group on a Euclidean neighbourhood retract is a
Euclidean neighbourhood retract. -/
theorem isENR_orbitSpace_of_free (hX : IsENR X) (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    IsENR (orbitRel.Quotient G X) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : ContinuousSMul G X := ⟨continuous_prod_of_discrete_left.2 continuous_const_smul⟩
  have hG : TopologicalGroup.IsFiniteDimRealLieGroup G := isFiniteDimRealLieGroup_of_finite
  have hs (x : X) : stabilizer G x = ⊥ :=
    (Subgroup.eq_bot_iff_forall _).2 fun g hg => hfree g x hg
  refine IsGENR.isENR_orbitSpace hG ((isGENR_iff hG).2 ⟨hX.metrizableSpace, hX.separableSpace,
    hX.exists_hasCoveringDimLE, hX.locallyCompactSpace, ?_, fun x => ?_⟩)
  · refine (finite_singleton (OrbitType.mk (⊥ : Subgroup G))).subset ?_
    rintro _ ⟨x, rfl⟩
    exact congrArg OrbitType.mk (hs x)
  · rw [hs x]
    exact hX.of_homeomorph (fixedSubMulActionBotHomeomorph G X).symm

variable (hX : IsENR X) (hdim : HasCoveringDimLE X n)
  (hfree : ∀ (g : G) (x : X), g • x = x → g = 1)
include hX hdim hfree

/-- **The cohomology of the orbit space of a free action vanishes above the dimension**: let a
finite group `G` act freely on a Euclidean neighbourhood retract `X` of covering dimension at most
`n`. Then `H^m(X/G; R) = 0` for `m > n` and every commutative ring `R`. -/
theorem subsingleton_cohomology_orbitSpace_of_free (R : Type) [CommRing R] {m : ℕ} (hm : n < m) :
    Subsingleton (CohomologyGroup R (TopCat.of (orbitRel.Quotient G X)) m) := by
  have hB := isENR_orbitSpace_of_free hX hfree
  have := hX.metrizableSpace
  have := hB.metrizableSpace
  let _ := TopologicalSpace.metrizableSpaceMetric X
  let _ := TopologicalSpace.metrizableSpaceMetric (orbitRel.Quotient G X)
  have hd : HasCoveringDimLE (orbitRel.Quotient G X) n := coveringDim_le_iff.1
    ((coveringDim_orbitRel_quotient_eq_of_finite (G := G) (X := X)).le.trans
      (coveringDim_le_iff.2 hdim))
  have h₁ := Cech.subsingleton_cohomology_of_coveringDimLE (coveringDimLE_iff_hasCoveringDimLE.2 hd)
    ∅ (ModuleCat.of R R) hm
  have := hB.isIso_cechToSingular R (ModuleCat.of R R) m
  exact (ConcreteCategory.bijective_of_isIso
    (Cech.cechToSingular (TopCat.of (orbitRel.Quotient G X)) R (ModuleCat.of R R) m)).2.subsingleton

/-- **The Borel cohomology of a free action vanishes above the dimension**: let a finite group `G`
act freely on a Euclidean neighbourhood retract `X` of covering dimension at most `n`. Then
`H^m(X_G; k) = 0` for `m > n` and every field `k`. -/
theorem subsingleton_cohomology_borelSpace_of_free (k : Type) [Field k] {m : ℕ} (hm : n < m) :
    Subsingleton (CohomologyGroup k (TopCat.of (borelSpace G X)) m) := by
  have := hX.metrizableSpace
  let _ := TopologicalSpace.metrizableSpaceMetric X
  have hf : IsFreeAction G X := fun g x h => hfree g x h
  have := subsingleton_cohomology_orbitSpace_of_free hX hdim hfree k hm
  exact (bijective_borelCohomology_of_quotientCovering hf.isQuotientCoveringMap_of_finite k
    m).2.subsingleton

/-- **The index of a space with a map to a free space of dimension `n`** contains all classes of
degree larger than `n`: let a finite group `G` act freely on a Euclidean neighbourhood retract `X`
of covering dimension at most `n`, and let `Y → X` be a `G`-map. Then
`H^m(BG; k) → H^m(Y_G; k)` is zero for `m > n` and every field `k`. -/
theorem cohomologyMap_borelBaseProj_eq_zero_of_free (k : Type) [Field k] {Y : Type}
    [TopologicalSpace Y] [MulAction G Y] (f : EquivariantMap G Y X) {m : ℕ} (hm : n < m)
    (a : CohomologyGroup k (TopCat.of (classifyingSpace G)) m) :
    cohomologyMap (TopCat.ofHom (borelBaseProj G Y)) m a = 0 := by
  have := subsingleton_cohomology_borelSpace_of_free hX hdim hfree k hm
  have h : TopCat.ofHom (borelBaseProj G Y) =
      TopCat.ofHom (borelMap f) ≫ TopCat.ofHom (borelBaseProj G X) :=
    congrArg TopCat.ofHom (borelBaseProj_comp_borelMap f).symm
  rw [h, cohomologyMap_comp, Subsingleton.elim (cohomologyMap _ m a) 0, map_zero]

end Free

/-! ### Realizations of finite complexes -/

section Realization

variable {U : Type} [Fintype U] {K : Set (Finset U)}

/-- The realization of a complex is the union of its closed faces. -/
theorem realization_eq_iUnion_face (hdown : ∀ c ∈ K, ∀ c' ⊆ c, c'.Nonempty → c' ∈ K) :
    Realization K = ⋃ c : K, AKS.face c.1 := by
  ext x
  simp only [mem_iUnion]
  constructor
  · exact fun hx => ⟨⟨supp x, hx.2.2⟩, hx.1, hx.2.1, fun u hu => notMem_supp.1 hu⟩
  · rintro ⟨c, hx⟩
    refine ⟨hx.1, hx.2.1, hdown _ c.2 _ (fun u hu => ?_) (AKS.supp_nonempty_of_sum hx.2.1)⟩
    by_contra h
    exact mem_supp.1 hu (hx.2.2 u h)

/-- **The realization of a finite simplicial complex is a Euclidean neighbourhood retract.** -/
theorem isENR_realization (hdown : ∀ c ∈ K, ∀ c' ⊆ c, c'.Nonempty → c' ∈ K) :
    IsENR (Realization K) := by
  classical
  rw [realization_eq_iUnion_face hdown]
  refine isENR_iUnion_of_convex (fun c => AKS.isClosed_face c.1) fun c x hx y hy s t hs ht hst => ?_
  refine ⟨fun u => add_nonneg (mul_nonneg hs (hx.1 u)) (mul_nonneg ht (hy.1 u)), ?_, fun u hu => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2.1, hy.2.1, mul_one, hst]
  · simp only [Pi.add_apply, Pi.smul_apply, hx.2.2 u hu, hy.2.2 u hu, smul_zero, add_zero]

/-- The realization of a finite complex whose faces have at most `n + 1` vertices has covering
dimension at most `n`. -/
theorem hasCoveringDimLE_realization_of_card_le {n : ℕ} (hn : ∀ c ∈ K, c.card ≤ n + 1) :
    HasCoveringDimLE (Realization K) n := by
  classical
  refine hasCoveringDimLE_simplices
    (T := (fun s : Finset U => s.image fun v => Pi.single v (1 : ℝ)) '' K) ((toFinite K).image _)
    ?_ fun x hx => ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact Finset.card_image_le.trans (hn s hs)
  · refine mem_iUnion₂.2 ⟨_, ⟨supp x, hx.2.2, rfl⟩, ?_⟩
    have h : x = ∑ v ∈ supp x, x v • (Pi.single v 1 : U → ℝ) := by
      funext w
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq]
      split_ifs with hw
      · rfl
      · exact notMem_supp.1 hw
    have h1 : ∑ v ∈ supp x, x v = 1 := by
      rw [← hx.2.1]
      exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => notMem_supp.1 hv
    exact mem_of_eq_of_mem h <| (convex_convexHull ℝ _).sum_mem (fun v _ => hx.1 v) h1 fun v hv =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv))

end Realization

end TopComb.ConfigurationIndex
