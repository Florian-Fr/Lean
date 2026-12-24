module

public import TopComb.Cech.AbelianTorsors
public import TopComb.Cech.DoubleCoverBoundary
public import TopComb.Cech.FixedSetHomologous
public import TopComb.Cech.LocalFiniteness
public import TopComb.Manifold.TopologicalSurface.HalfPlane

@[expose] public section

/-!
# Compact orientable surfaces with trivial principal `ℤ`-bundles

A compact connected surface `X` with boundary, with orientable interior and `Ȟ¹(X; ℤ) = 0`, has
only trivial double covers: `Ȟ²(X; ℤ)` is `ℤ` or `0`, so that `Ȟ¹(X; ℤ₂) = 0` by the Bockstein
sequence. Hence `X` is a disk or a sphere.

* `Cech.subsingleton_cohomology_of_isClosedEmbedding`: `Ȟⁿ(A; M) = 0` for a proper closed subset
  `A` of a compact connected space that is locally Euclidean of dimension `n`.
* `Cech.subsingleton_modCohomology_of_torsionFree`: `Ȟⁱ(X; ℤ_p) = 0` if `Ȟⁱ(X; ℤ) = 0` and
  `Ȟⁱ⁺¹(X; ℤ)` has no `p`-torsion.
* `Surface.trivialDoubleCoversOn_of_isOrientable`: the statement on double covers.
-/

noncomputable section

open Set Topology CategoryTheory Function

namespace TopComb.Cech

universe u v

section Closed

variable {D : Type u} [TopologicalSpace D] [CompactSpace D] [T2Space D]
  [SecondCountableTopology D] [PreconnectedSpace D] {R : Type v} [CommRing R]

/-- **Top degree of a compact connected manifold**: `Ȟⁿ(D, D - U; M) → Ȟⁿ(D; M)` is onto for an
open `n`-cell `U`. -/
theorem surjective_restrictMap_compl {n : ℕ} (hD : IsLocallyEuclidean n D) {U : Set D}
    (hU : IsOpenCell n U) (M : ModuleCat.{max u v} R) :
    Surjective (restrictMap M n (empty_subset Uᶜ)).hom := by
  intro x
  obtain ⟨y, hy⟩ := (bijective_cohomologyMap_coe_onePoint (X := D) M n).2 x
  obtain ⟨a, rfl⟩ := surjective_toInftyMap M hD hU y
  refine ⟨(cohomologyMap .rel M n OnePoint.continuous_coe (punit_equivariant _)
    (coe_preimage_onePointCompl U).ge).hom a, ?_⟩
  rw [← hy]
  exact (restrictMap_cohomologyMap_apply M n OnePoint.continuous_coe _ _ (empty_subset _) a).trans
    (cohomologyMap_restrictMap_apply M n OnePoint.continuous_coe _ _ _ a).symm

/-- **Proper closed subsets have no cohomology in the top degree**: let `D` be compact, connected
and locally Euclidean of dimension `n`, and let `A → D` be a closed embedding which is not onto.
Then `Ȟⁿ(A; M) = 0`. -/
theorem subsingleton_cohomology_of_isClosedEmbedding {n : ℕ} (hD : IsLocallyEuclidean n D)
    {A : Type u} [TopologicalSpace A] {j : A → D} (hj : IsClosedEmbedding j)
    (hne : ¬ Surjective j) (M : ModuleCat.{max u v} R) :
    Subsingleton (cohomology PUnit.{1} A ∅ M n) := by
  set S := range j
  have hS : IsClosed S := hj.isClosed_range
  obtain ⟨x, hx⟩ : ∃ x, x ∉ S := by
    by_contra h
    push Not at h
    exact hne h
  have := hD.locallyCompactSpace
  obtain ⟨U, hU, hxU, hUS⟩ := hD.exists_isOpenCell_subset_inter hS.isOpen_compl isOpen_univ
    (x := x) ⟨hx, mem_univ x⟩
  have hSU : S ⊆ Uᶜ := fun y hy hyU => (hUS hyU).1 hy
  have hdim : CoveringDimLE D n :=
    coveringDimLE_iff_hasCoveringDimLE.2 (coveringDim_le_iff.1 hD.coveringDim_le)
  have hv := subsingleton_cohomology_of_coveringDimLE hdim S M (Nat.lt_succ_self n)
  have h0 : Subsingleton (cohomology PUnit.{1} S ∅ M n) := by
    refine subsingleton_of_forall_eq 0 fun z => ?_
    obtain ⟨y, rfl⟩ := (exact_closedPair₂ S M n hS z).1 (Subsingleton.elim _ _)
    obtain ⟨a, rfl⟩ := surjective_restrictMap_compl hD hU M y
    exact cohomologyRestriction_restrictMap_eq_zero M n hSU a
  exact (cohomologyIsoOfHomeomorph .rel M n hj.isEmbedding.toHomeomorph
    (preimage_empty)).toLinearEquiv.symm.toEquiv.subsingleton

end Closed

section Torsion

variable {X : Type u} [TopologicalSpace X] (p : ℕ) [Fact p.Prime]

/-- **Universal coefficients in a torsion-free case**: if `Ȟⁱ(X; ℤ) = 0` and `Ȟⁱ⁺¹(X; ℤ)` has no
`p`-torsion, then `Ȟⁱ(X; ℤ_p) = 0`. -/
theorem subsingleton_modCohomology_of_torsionFree (i : ℕ)
    (h₀ : Subsingleton (cohomology PUnit.{1} X ∅ intCoeff.{u} i))
    (h₁ : ∀ x : cohomology PUnit.{1} X ∅ intCoeff.{u} (i + 1), p • x = 0 → x = 0) :
    Subsingleton (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) i) := by
  have h : Subsingleton (cohomology PUnit.{1} X ∅ (modCoeff.{u} p) i) := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    have h2 := (exact_bockstein_coefficientMap_mul (G := PUnit.{1}) p (k := .rel) (A := ∅) i
      ((bockstein (G := PUnit.{1}) p .rel ∅ i).hom x)).2 ⟨x, rfl⟩
    rw [coefficientMap_mul_apply] at h2
    obtain ⟨y, rfl⟩ := (exact_coefficientMap_reduction_bockstein (G := PUnit.{1}) p (k := .rel)
      (A := ∅) i x).1 (h₁ _ h2)
    rw [Subsingleton.elim y 0, map_zero]
  exact (modCohomologyIso p .rel (∅ : Set X) i).toLinearEquiv.toEquiv.subsingleton

end Torsion

end TopComb.Cech

namespace TopComb.Surface

open TauCeti Cech

universe u

variable {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [SecondCountableTopology M] [ConnectedSpace M]

/-- **Compact orientable surfaces without principal `ℤ`-bundles.** Let `M` be a compact connected
surface with boundary whose interior is orientable. If every principal `ℤ`-bundle over `M` is
trivial, then every double cover of `M` is trivial. -/
theorem trivialDoubleCoversOn_of_isOrientable (h : IsManifoldWithBoundaryOfDim M 1)
    (ho : IsOrientable ℤ 2 ((manifoldBoundary M 1)ᶜ : Set M))
    (hT : TrivialTorsorsOn ℤ (univ : Set M)) : TrivialDoubleCoversOn (univ : Set M) := by
  refine trivialDoubleCoversOn_of_subsingleton_cohomology_one
    (subsingleton_modCohomology_of_torsionFree 2 1 hT.subsingleton_cohomology_one ?_)
  set B := manifoldBoundary M 1 with hBdef
  have hBc : IsClosed B := isClosed_manifoldBoundary h
  have hE := isLocallyEuclidean_compl_manifoldBoundary h
  rcases B.eq_empty_or_nonempty with hb | ⟨b, hb⟩
  · -- a closed surface: `Ȟ²(M; ℤ) ≅ ℤ`
    let e : (Bᶜ : Set M) ≃ₜ M :=
      (Homeomorph.setCongr (by rw [hb, compl_empty])).trans (Homeomorph.Set.univ M)
    obtain ⟨f⟩ := (ho.of_homeomorph e.symm).nonempty_linearEquiv_of_compactSpace (hE.homeomorph e)
    intro x hx
    have h1 : 2 • f x = 0 := by rw [← map_nsmul, hx, map_zero]
    exact f.map_eq_zero_iff.1 (by simpa using h1)
  · -- `M` is a proper closed subset of its double, so `Ȟ²(M; ℤ) = 0`
    obtain ⟨hD, hD0⟩ := isManifoldWithBoundaryOfDim_double h
    have := DoubleAlong.t2Space B hBc
    have := DoubleAlong.secondCountableTopology B hBc
    have hl := DoubleAlong.isClosedEmbedding_inl B hBc
    have hr := DoubleAlong.isClosedEmbedding_inr B hBc
    have : PreconnectedSpace (DoubleAlong B) := by
      refine ⟨?_⟩
      have := IsPreconnected.union (DoubleAlong.inl B b) (mem_range_self b)
        (mem_range.2 ⟨b, (DoubleAlong.inl_coe_eq_inr B ⟨b, hb⟩).symm⟩)
        (isPreconnected_range hl.continuous)
        (isPreconnected_range hr.continuous)
      rwa [eq_univ_of_forall (s := range (DoubleAlong.inl B) ∪ range (DoubleAlong.inr B))
        fun z => ?_] at this
      obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := DoubleAlong.exists_inl_or_inr B z
      · exact Or.inl ⟨x, rfl⟩
      · exact Or.inr ⟨x, rfl⟩
    have hDE : IsLocallyEuclidean 2 (DoubleAlong B) := by
      have h1 := isLocallyEuclidean_compl_manifoldBoundary hD
      exact h1.homeomorph ((Homeomorph.setCongr (by rw [hD0, compl_empty])).trans
        (Homeomorph.Set.univ _))
    have hne : ¬ Surjective (DoubleAlong.inl B) := fun hs => by
      obtain ⟨V, S, j, -, -, -, -, -, ⟨s, hs'⟩, -, hj⟩ :=
        exists_isOpenEmbedding_compl_manifoldBoundary h b Filter.univ_mem
      have h1 : j ⟨s, hs'⟩ ∉ B := (hj ▸ mem_range_self _ : j ⟨s, hs'⟩ ∈ V ∩ Bᶜ).2
      obtain ⟨y, hy⟩ := hs (DoubleAlong.inr B (j ⟨s, hs'⟩))
      obtain ⟨rfl, h2⟩ := (DoubleAlong.inl_eq_inr_iff B).1 hy
      exact h1 h2
    have := subsingleton_cohomology_of_isClosedEmbedding hDE hl hne intCoeff.{u}
    exact fun x _ => Subsingleton.elim x 0

end TopComb.Surface
