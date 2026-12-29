module

public import TopComb.TopologicalPach.CompactModTwo

/-! # Fundamental classes with field coefficients

For a compact connected manifold, a nonzero invariant local class extends to a
nonzero ordinary top homology class. The top homology and every local top homology
are then identified with the coefficient field. A local cohomology class is
determined by its evaluation on that fundamental class.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits Module TauCeti Set AlgebraicTopology

namespace TopComb.TopologicalPach

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (R : Type) [Field R]

local notation "K" => ModuleCat.of R R

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [CompactSpace M] [ConnectedSpace M]

omit [ConnectedSpace M] in
/-- An invariant nonzero local class extends to an ordinary top homology class. -/
theorem exists_nonzero_field_top_of_loop_fixed {d : ℕ} (hd : finrank ℝ E = d)
    (x : M) (z : (localHomology K ({x} : Set M) d : ModuleCat.{0} R)) (hz : z ≠ 0)
    (hfix : ∀ g : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x,
      localHomologyTransport K M E d g z = z) :
    ∃ μ : ((TopCat.toSSet.obj (TopCat.of M)).homology K d : ModuleCat.{0} R), μ ≠ 0 := by
  obtain ⟨γ, hγ⟩ := (mem_range_localHomologySystemCone_π_app_iff K hd
    (FundamentalGroupoid.mk x) z).2 hfix
  obtain ⟨μ, hμ⟩ := (singularHomologyπ_compl_univ_bijective M K d).2 γ
  refine ⟨μ, ?_⟩
  intro h
  rw [h, map_zero] at hμ
  rw [← hμ, map_zero] at hγ
  exact hz hγ.symm

/-- A compact simply-connected manifold has nonzero top homology over every field. -/
theorem exists_nonzero_field_top_simplyConnected [SimplyConnectedSpace M]
    {d : ℕ} (hd : finrank ℝ E = d) (hdpos : 0 < d) :
    ∃ μ : ((TopCat.toSSet.obj (TopCat.of M)).homology K d : ModuleCat.{0} R), μ ≠ 0 := by
  obtain ⟨x⟩ : Nonempty M := inferInstance
  obtain ⟨n, rfl⟩ : ∃ n, d = n+1 := ⟨d-1, by omega⟩
  let e := (singularHomologyIsoOfSimplyConnectedSpace K hd x).toLinearEquiv
  exact ⟨e.symm 1,e.symm.map_ne_zero_iff.2 one_ne_zero⟩

/-- A nonzero top class gives a linear equivalence of the top homology with the field. -/
def fieldTopHomologyEquiv {d : ℕ} (hd : finrank ℝ E = d) (x : M)
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology K d : ModuleCat.{0} R)} (hμ : μ ≠ 0) :
    ((TopCat.toSSet.obj (TopCat.of M)).homology K d : ModuleCat.{0} R) ≃ₗ[R] R :=
  (LinearEquiv.ofBijective (singularHomologyToLocalHomology K x d)
      (singularHomologyToLocalHomology_bijective_of_ne_zero K (LinearEquiv.refl R R)
        hd x hμ)).trans
    (localHomologySingletonLinearEquiv K hd (LinearEquiv.refl R R) x)

omit [CompactSpace M] [ConnectedSpace M] in
/-- Evaluation at a nonzero vector is injective on the dual of a one-dimensional vector space. -/
theorem field_linear_eval_injective {V : Type} [AddCommGroup V] [Module R V]
    (e : V ≃ₗ[R] R) {v : V} (hv : v ≠ 0) :
    Function.Injective (fun f : V →ₗ[R] R => f v) := by
  intro f g h
  ext w
  have he : e v ≠ 0 := e.map_ne_zero_iff.2 hv
  have hw : w = ((e w)/(e v)) • v := e.injective (by simp [he])
  change f v = g v at h
  rw [hw,map_smul,map_smul,h]

/-- A nonzero global top class remains nonzero in the top homology local at any point. -/
theorem field_top_local_ne_zero {d : ℕ} (hd : finrank ℝ E = d)
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology K d : ModuleCat.{0} R)} (hμ : μ ≠ 0) (x : M) :
    singularHomologyToLocalHomology K x d μ ≠ 0 := by
  rw [← map_zero (singularHomologyToLocalHomology K x d)]
  exact (singularHomologyToLocalHomology_injective K hd x).ne hμ

/-- Evaluation on a fixed nonzero fundamental class detects local cohomology classes. -/
theorem field_point_class_eval_injective {d : ℕ} (hd : finrank ℝ E = d)
    (x : M) {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology K d : ModuleCat.{0} R)} (hμ : μ ≠ 0) :
    Function.Injective (fun a : (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularCohomology
        K R K d => (TopCat.of M).singularKronecker R d
      ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularCohomologyπ K R K d a) μ) := by
  let P := TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))
  let k := P.singularCohomologyDualEquiv (k := R) d
  let e := localHomologySingletonLinearEquiv K hd (LinearEquiv.refl R R) x
  have eval (a : P.singularCohomology K R K d) :
      (TopCat.of M).singularKronecker R d (P.singularCohomologyπ K R K d a) μ =
        k a (singularHomologyToLocalHomology K x d μ) := by
    refine (ConcreteCategory.congr_hom
      (TopPair.singularKronecker_singularCohomologyπ P R d a) μ).trans ?_
    rw [TopPair.singularCohomologyDualEquiv_apply,
      singularHomologyToLocalHomology_eq_singularHomologyπ]
    rfl
  intro a b h
  apply k.injective
  apply field_linear_eval_injective R e (field_top_local_ne_zero R hd hμ x)
  exact (eval a).symm.trans (h.trans (eval b))

/-- Every nonzero local point class has nonzero evaluation in ordinary cohomology. -/
theorem field_point_class_eval_ne_zero {d : ℕ} (hd : finrank ℝ E = d)
    (x : M) {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology K d : ModuleCat.{0} R)} (hμ : μ ≠ 0)
    (a : (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularCohomology K R K d)
    (ha : a ≠ 0) :
    (TopCat.of M).singularKronecker R d
      ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularCohomologyπ K R K d a) μ ≠ 0 := by
  intro h
  apply ha
  apply field_point_class_eval_injective R hd x hμ
  simpa only [map_zero,ModuleCat.hom_zero, LinearMap.zero_apply] using h

end TopComb.TopologicalPach
