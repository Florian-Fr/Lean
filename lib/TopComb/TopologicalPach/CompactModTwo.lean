module

public import TopComb.TopologicalPach.DiagonalProduct
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.TopHomology
public import TauCeti.AlgebraicTopology.Cohomology.Local.Basic

/-! # Mod-two fundamental classes of compact connected manifolds

A rank-one local homology group over F₂ has no nontrivial linear automorphisms.
Thus every local class is invariant under loop transport and extends to a global
top homology class. This gives genuine fundamental classes, including for
nonorientable manifolds, without any orientability assumption.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits Module TauCeti Set AlgebraicTopology
open TopComb.Postnikov (H pull)

namespace TopComb.TopologicalPach

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

/-- Every loop fixes every local top homology class over F₂. -/
theorem modTwo_local_transport_eq {d : ℕ} (hd : finrank ℝ E = d) (x : M)
    (g : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x)
    (z : (localHomology K₂ ({x} : Set M) d : ModuleCat.{0} F₂)) :
    localHomologyTransport (A := ModuleCat.{0} F₂) K₂ M E d g z = z := by
  let e := localHomologySingletonLinearEquiv K₂ hd (LinearEquiv.refl F₂ F₂) x
  by_cases hz : z = 0
  · simp [hz]
  · have ht : IsIso (localHomologyTransport (A := ModuleCat.{0} F₂) K₂ M E d g) := by
      change IsIso ((localHomologySystem K₂ M E d).map g)
      infer_instance
    have hi := (ConcreteCategory.isIso_iff_bijective _).1 ht
    have hz' : localHomologyTransport (A := ModuleCat.{0} F₂) K₂ M E d g z ≠ 0 := by
      rw [← map_zero (localHomologyTransport (A := ModuleCat.{0} F₂) K₂ M E d g).hom]
      exact hi.1.ne hz
    apply e.injective
    have h1 := (show ∀ a : F₂, a ≠ 0 → a = 1 by decide) _ (e.map_ne_zero_iff.2 hz')
    have h2 := (show ∀ a : F₂, a ≠ 0 → a = 1 by decide) _ (e.map_ne_zero_iff.2 hz)
    exact h1.trans h2.symm

/-- Restriction of the global local-homology cone to one point is bijective over F₂. -/
theorem modTwo_local_cone_bijective [CompactSpace M] [ConnectedSpace M]
    {d : ℕ} (hd : finrank ℝ E = d) (x : M) :
    Function.Bijective ((localHomologySystemCone K₂ M E d).π.app (FundamentalGroupoid.mk x)) := by
  refine ⟨localHomologySystemCone_π_app_injective K₂ hd _, ?_⟩
  intro z
  exact (mem_range_localHomologySystemCone_π_app_iff K₂ hd
    (FundamentalGroupoid.mk x) z).2 (fun g => modTwo_local_transport_eq hd x g z)

/-- Top homology of a compact connected manifold is a copy of F₂, without an
orientability assumption. The isomorphism is induced by restriction to a point. -/
def modTwoTopHomologyIso [CompactSpace M] [ConnectedSpace M]
    {d : ℕ} (hd : finrank ℝ E = d) (x : M) :
    (TopCat.toSSet.obj (TopCat.of M)).homology K₂ d ≅ K₂ := by
  let q := (TopPair.ofSubset ((univ : Set M)ᶜ : Set (TopCat.of M))).singularHomologyπ K₂ d
  let r := (localHomologySystemCone K₂ M E d).π.app (FundamentalGroupoid.mk x)
  have : IsIso r := (ConcreteCategory.isIso_iff_bijective _).2 (modTwo_local_cone_bijective hd x)
  exact asIso q ≪≫ asIso r ≪≫
    (localHomologySingletonLinearEquiv K₂ hd (LinearEquiv.refl F₂ F₂) x).toModuleIso

/-- A compact connected manifold has an actual nonzero top homology class over F₂. -/
theorem exists_nonzero_modTwo_top [CompactSpace M] [ConnectedSpace M]
    {d : ℕ} (hd : finrank ℝ E = d) :
    ∃ μ : ((TopCat.toSSet.obj (TopCat.of M)).homology K₂ d : ModuleCat.{0} F₂), μ ≠ 0 := by
  obtain ⟨x⟩ : Nonempty M := inferInstance
  let e := (modTwoTopHomologyIso hd x).toLinearEquiv
  exact ⟨e.symm 1, e.symm.map_ne_zero_iff.2 one_ne_zero⟩

/-- The nonzero top homology class remains nonzero at every point. -/
theorem modTwo_top_local_ne_zero [CompactSpace M] [ConnectedSpace M]
    {d : ℕ} (hd : finrank ℝ E = d)
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology K₂ d : ModuleCat.{0} F₂)} (hμ : μ ≠ 0) (x : M) :
    singularHomologyToLocalHomology K₂ x d μ ≠ 0 := by
  rw [← map_zero (singularHomologyToLocalHomology K₂ x d)]
  exact (singularHomologyToLocalHomology_injective K₂ hd x).ne hμ

/-- A vector space identified with F₂ has exactly one nonzero element. -/
theorem modTwo_vector_eq_zero_or_eq {V : Type} [AddCommGroup V] [Module F₂ V]
    (e : V ≃ₗ[F₂] F₂) {v : V} (hv : v ≠ 0) (w : V) : w = 0 ∨ w = v := by
  rcases (show ∀ a : F₂, a = 0 ∨ a = 1 by decide) (e w) with h | h
  · left
    exact e.injective (by simpa using h)
  · right
    apply e.injective
    exact h.trans ((show ∀ a : F₂, a ≠ 0 → a = 1 by decide) _
      (e.map_ne_zero_iff.2 hv)).symm

/-- Every nonzero linear form takes value one on the unique nonzero vector. -/
theorem modTwo_linear_eval_one {V : Type} [AddCommGroup V] [Module F₂ V]
    (e : V ≃ₗ[F₂] F₂) {v : V} (hv : v ≠ 0) (f : V →ₗ[F₂] F₂) (hf : f ≠ 0) :
    f v = 1 := by
  apply (show ∀ a : F₂, a ≠ 0 → a = 1 by decide)
  intro hz
  apply hf
  ext w
  rcases modTwo_vector_eq_zero_or_eq e hv w with h | h
  · simp [h]
  · simp [h, hz]

/-- The nonzero top cohomology class of a compact connected manifold over F₂. -/
def modTwoTopClass [CompactSpace M] [ConnectedSpace M]
    {d : ℕ} (hd : finrank ℝ E = d) (x : M) : H M K₂ d :=
  ((TopCat.of M).singularCohomologyDualEquiv (k := F₂) d).symm
    (modTwoTopHomologyIso hd x).toLinearEquiv.toLinearMap

/-- The top class evaluates to one on any nonzero top homology class. -/
theorem modTwoTopClass_eval_one [CompactSpace M] [ConnectedSpace M]
    {d : ℕ} (hd : finrank ℝ E = d) (x : M)
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology K₂ d : ModuleCat.{0} F₂)}
    (hμ : μ ≠ 0) : (TopCat.of M).singularKronecker F₂ d (modTwoTopClass hd x) μ = 1 := by
  rw [modTwoTopClass, TopCat.singularKronecker_singularCohomologyDualEquiv_symm]
  exact (show ∀ a : F₂, a ≠ 0 → a = 1 by decide) _
    ((modTwoTopHomologyIso hd x).toLinearEquiv.map_ne_zero_iff.2 hμ)

/-- Every nonzero local cohomology class has degree one on the actual fundamental class. -/
theorem modTwo_local_class_eval_one [CompactSpace M] [ConnectedSpace M]
    {d : ℕ} (hd : finrank ℝ E = d) (x : M)
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology K₂ d : ModuleCat.{0} F₂)}
    (hμ : μ ≠ 0)
    (a : (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularCohomology K₂ F₂ K₂ d)
    (ha : a ≠ 0) :
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularKronecker F₂ d a
      (singularHomologyToLocalHomology K₂ x d μ) = 1 := by
  let e := localHomologySingletonLinearEquiv K₂ hd (LinearEquiv.refl F₂ F₂) x
  let P := TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))
  let k := P.singularCohomologyDualEquiv (k := F₂) d
  have h := modTwo_linear_eval_one e (modTwo_top_local_ne_zero hd hμ x)
    (k a) (k.map_ne_zero_iff.2 ha)
  simpa only [k, TopPair.singularCohomologyDualEquiv_apply] using h

/-- A nonzero local point class has nonzero ordinary image, with degree-one evaluation. -/
theorem modTwo_point_class_eval_one [CompactSpace M] [ConnectedSpace M]
    {d : ℕ} (hd : finrank ℝ E = d) (x : M)
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology K₂ d : ModuleCat.{0} F₂)}
    (hμ : μ ≠ 0)
    (a : (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularCohomology K₂ F₂ K₂ d)
    (ha : a ≠ 0) :
    (TopCat.of M).singularKronecker F₂ d
      ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularCohomologyπ K₂ F₂ K₂ d a) μ = 1 := by
  refine (ConcreteCategory.congr_hom
    (TopPair.singularKronecker_singularCohomologyπ
      (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))) F₂ d a) μ).trans ?_
  have h := modTwo_local_class_eval_one hd x hμ a ha
  rw [singularHomologyToLocalHomology_eq_singularHomologyπ] at h
  exact h

/-- The distinguished top class is nonzero. -/
theorem modTwoTopClass_ne_zero [CompactSpace M] [ConnectedSpace M]
    {d : ℕ} (hd : finrank ℝ E = d) (x : M) : modTwoTopClass hd x ≠ 0 := by
  obtain ⟨μ, hμ⟩ := exists_nonzero_modTwo_top (M := M) hd
  intro h
  have he := modTwoTopClass_eval_one hd x hμ
  rw [h, map_zero] at he
  exact zero_ne_one he

/-- The distinguished top class is the unique nonzero top cohomology class. -/
theorem modTwoTopClass_unique [CompactSpace M] [ConnectedSpace M]
    {d : ℕ} (hd : finrank ℝ E = d) (x : M)
    (a : H M K₂ d) (ha : a ≠ 0) : a = modTwoTopClass hd x := by
  let e := (modTwoTopHomologyIso hd x).toLinearEquiv
  let k := (TopCat.of M).singularCohomologyDualEquiv (k := F₂) d
  obtain ⟨μ, hμ⟩ := exists_nonzero_modTwo_top (M := M) hd
  apply k.injective
  ext w
  rcases modTwo_vector_eq_zero_or_eq e hμ w with h | h
  · simp [h]
  · rw [h]
    have hleft := modTwo_linear_eval_one e hμ (k a) (k.map_ne_zero_iff.2 ha)
    have hright := modTwo_linear_eval_one e hμ (k (modTwoTopClass hd x))
      (k.map_ne_zero_iff.2 (modTwoTopClass_ne_zero hd x))
    exact hleft.trans hright.symm

/-- Every nonzero local point class maps to the same ordinary top class. -/
theorem modTwo_point_class_eq_top [CompactSpace M] [ConnectedSpace M]
    {d : ℕ} (hd : finrank ℝ E = d) (x y : M)
    (a : (TopPair.ofSubset ({y}ᶜ : Set (TopCat.of M))).singularCohomology K₂ F₂ K₂ d)
    (ha : a ≠ 0) :
    (TopPair.ofSubset ({y}ᶜ : Set (TopCat.of M))).singularCohomologyπ K₂ F₂ K₂ d a =
      modTwoTopClass hd x := by
  apply modTwoTopClass_unique hd x
  intro h
  obtain ⟨μ, hμ⟩ := exists_nonzero_modTwo_top (M := M) hd
  have he := modTwo_point_class_eval_one hd y hμ a ha
  rw [h, map_zero] at he
  exact zero_ne_one he

end TopComb.TopologicalPach
