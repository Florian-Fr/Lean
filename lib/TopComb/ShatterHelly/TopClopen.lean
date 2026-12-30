module

public import TopComb.ShatterHelly.TopBoundary
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Punctured manifolds and unions of components

## Main results

* `TopComb.ShatterHelly.isThin_compl_of_manifoldWithBoundary`: a manifold of dimension `d ≥ 1`,
  possibly with boundary, becomes `d`-thin if a closed set is removed that meets every connected
  component which is compact and has no boundary.
* `TopComb.ShatterHelly.isManifoldWithBoundaryOfDim_of_normedSpace` and
  `TopComb.ShatterHelly.manifoldBoundary_eq_empty_of_normedSpace`: a space modelled on a real normed
  space of dimension `k + 1` is a manifold with boundary of this dimension, and its boundary is
  empty.
* `TopComb.ShatterHelly.betti_le_of_isClopen_preimage`: the Betti numbers of a subset that is open
  and closed in a set are at most those of the set.
-/

@[expose] public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Module TopologicalSpace Set
open TopComb

universe u

namespace TopComb.ShatterHelly

variable {X : Type u} [TopologicalSpace X] {k : ℕ}

/-- **Punctured manifolds are thin.** Let `X` be a Hausdorff manifold of dimension `k + 1`, possibly
with boundary, and let `P` be a closed set that meets every connected component of `X` which is
compact and contains no boundary point. Then the complement of `P` is `(k + 1)`-thin over every
field. -/
theorem isThin_compl_of_manifoldWithBoundary (K : Type u) [Field K] [T2Space X]
    (hX : IsManifoldWithBoundaryOfDim X k) {P : Set X} (hP : IsClosed P)
    (h : ∀ x : X, IsCompact (connectedComponent x) →
      (connectedComponent x ∩ manifoldBoundary X k = ∅) → (connectedComponent x ∩ P).Nonempty) :
    IsThin K (k + 1) ↥Pᶜ := by
  have : LocallyConnectedSpace X :=
    let := hX.chartedSpace
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (k + 1)) X
  have hO := hP.isOpen_compl
  refine isThin_of_manifoldWithBoundary K (hX.subtype hO) fun x hx => ?_
  have he := isCompact_connectedComponent_of_opens hO x hx
  have hc : IsCompact (connectedComponent x.1) := he ▸ hx.image continuous_subtype_val
  rcases (connectedComponent x.1 ∩ manifoldBoundary X k).eq_empty_or_nonempty with h0 | h0
  · obtain ⟨b, hb, hb'⟩ := h x.1 hc h0
    rw [← he] at hb
    obtain ⟨b, -, rfl⟩ := hb
    exact (b.2 hb').elim
  · obtain ⟨b, hb, hb'⟩ := h0
    rw [← he] at hb
    obtain ⟨b, hbC, rfl⟩ := hb
    refine ⟨b, hbC, ?_⟩
    rw [manifoldBoundary_subtype hO]
    exact hb'

section Charts

/-- An open embedding of the Euclidean space into the half-space. -/
def euclideanToHalfSpace (k : ℕ) (v : EuclideanSpace ℝ (Fin (k + 1))) :
    EuclideanHalfSpace (k + 1) :=
  ⟨v + (Real.exp (v 0) - v 0) • EuclideanSpace.single 0 (1 : ℝ), by
    simpa using (Real.exp_pos (v 0)).le⟩

theorem euclideanToHalfSpace_zeroth (v : EuclideanSpace ℝ (Fin (k + 1))) :
    (euclideanToHalfSpace k v).1 0 = Real.exp (v 0) := by
  simp [euclideanToHalfSpace]

/-- The Euclidean space is homeomorphic to the open half-space. -/
def euclideanChart (k : ℕ) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (k + 1))) (EuclideanHalfSpace (k + 1)) where
  toFun := euclideanToHalfSpace k
  invFun w := w.1 + (Real.log (w.1 0) - w.1 0) • EuclideanSpace.single 0 (1 : ℝ)
  source := univ
  target := {w | 0 < w.1 0}
  map_source' v _ := by
    change 0 < (euclideanToHalfSpace k v).1 0
    rw [euclideanToHalfSpace_zeroth]
    exact Real.exp_pos _
  map_target' _ _ := mem_univ _
  left_inv' v _ := by
    rw [euclideanToHalfSpace_zeroth, Real.log_exp]
    change v + (Real.exp (v 0) - v 0) • EuclideanSpace.single 0 (1 : ℝ) + _ = v
    rw [add_assoc, ← add_smul]
    simp
  right_inv' w hw := by
    apply Subtype.ext
    let y : EuclideanSpace ℝ (Fin (k + 1)) :=
      w.1 + (Real.log (w.1 0) - w.1 0) • EuclideanSpace.single 0 (1 : ℝ)
    have h0 : y 0 = Real.log (w.1 0) := by simp [y]
    change y + (Real.exp (y 0) - y 0) • EuclideanSpace.single 0 (1 : ℝ) = w.1
    rw [h0, Real.exp_log hw, add_assoc, ← add_smul]
    simp
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const
    ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin (k + 1)) => x 0).comp
      continuous_subtype_val)
  continuousOn_toFun := by
    refine (Continuous.subtype_mk ?_ _).continuousOn
    fun_prop
  continuousOn_invFun := by
    have h0 : Continuous fun w : EuclideanHalfSpace (k + 1) => w.1 0 :=
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin (k + 1)) => x 0).comp
        continuous_subtype_val
    exact continuous_subtype_val.continuousOn.add
      (((h0.continuousOn.log fun w hw => (ne_of_gt hw)).sub h0.continuousOn).smul
        continuousOn_const)

variable (X) in
theorem exists_interior_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X] (hE : finrank ℝ E = k + 1) (x : X) :
    ∃ c : OpenPartialHomeomorph X (EuclideanHalfSpace (k + 1)), x ∈ c.source ∧
      (c x).1 0 ≠ 0 := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hE]; simp)
  refine ⟨((chartAt E x).trans e.toHomeomorph.toOpenPartialHomeomorph).trans (euclideanChart k),
    ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
    exact ⟨⟨mem_chart_source E x, mem_univ _⟩, mem_univ _⟩
  · change (euclideanToHalfSpace k _).1 0 ≠ 0
    rw [euclideanToHalfSpace_zeroth]
    exact (Real.exp_pos _).ne'

variable (X) in
/-- A space modelled on a real normed space of dimension `k + 1` is a manifold of this
dimension. -/
theorem isManifoldWithBoundaryOfDim_of_normedSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X] (hE : finrank ℝ E = k + 1) :
    IsManifoldWithBoundaryOfDim X k :=
  isManifoldWithBoundaryOfDim_iff_forall_exists_chart.2 fun x =>
    (exists_interior_chart X hE x).imp fun _ h => h.1

variable (X) in
/-- A space modelled on a real normed space of dimension `k + 1` has empty boundary. -/
theorem manifoldBoundary_eq_empty_of_normedSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X] (hE : finrank ℝ E = k + 1) :
    manifoldBoundary X k = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨c, hc, h0⟩ := exists_interior_chart X hE x
  exact h0 ((mem_manifoldBoundary_iff_of_chart (isManifoldWithBoundaryOfDim_of_normedSpace X hE)
    c hc).1 hx)

end Charts

section Clopen

/-- The empty space has no homology. -/
theorem isZero_fieldHomology_of_isEmpty (K : Type u) [Field K] (Y : Type u) [TopologicalSpace Y]
    [h : IsEmpty Y] (q : ℕ) : IsZero (fieldHomology K Y q) := by
  have : IsEmpty (TopCat.of Y) := h
  cases q with
  | zero =>
    exact TauCeti.isZero_singularHomologyFunctor_zero_of_isEmpty (ModuleCat.of K K) (TopCat.of Y)
  | succ q =>
    exact (TauCeti.isZero_reducedSingularHomologyFunctor_of_isEmpty (ModuleCat.of K K)
      (TopCat.of Y) (q + 1)).of_iso
        ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of K K) q).app (TopCat.of Y)).symm

/-- A subset that is open and closed in a set is a retract of the set, if it is not empty. -/
theorem exists_retraction_of_isClopen_preimage {A B : Set X} (hAB : A ⊆ B)
    (h : IsClopen (Subtype.val ⁻¹' A : Set B)) (hA : A.Nonempty) :
    ∃ r : C(B, A), r.comp (ContinuousMap.inclusion hAB) = ContinuousMap.id A := by
  classical
  obtain ⟨a, ha⟩ := hA
  have hc : Continuous fun b : B => if hb : b.1 ∈ A then (⟨b.1, hb⟩ : A) else ⟨a, ha⟩ := by
    rw [continuous_iff_continuousAt]
    intro b
    by_cases hb : b.1 ∈ A
    · have hn := h.isOpen.mem_nhds (show b ∈ (Subtype.val ⁻¹' A : Set B) from hb)
      have he : Topology.IsEmbedding (Subtype.val : A → X) := .subtypeVal
      rw [ContinuousAt, he.tendsto_nhds_iff, dite_eq_left hb]
      have hv : ContinuousAt (Subtype.val : B → X) b := continuous_subtype_val.continuousAt
      refine Filter.Tendsto.congr' ?_ hv
      filter_upwards [hn] with z hz
      have hz' : z.1 ∈ A := hz
      rw [Function.comp_apply, dite_eq_left hz']
    · have hn := h.isClosed.isOpen_compl.mem_nhds
        (show b ∈ (Subtype.val ⁻¹' A : Set B)ᶜ from hb)
      refine continuousAt_const.congr (?_ : (fun _ => (⟨a, ha⟩ : A)) =ᶠ[_] _)
      filter_upwards [hn] with z hz
      have hz' : z.1 ∉ A := hz
      rw [dite_eq_right hz']
  refine ⟨⟨_, hc⟩, ?_⟩
  ext z
  exact congrArg Subtype.val (dite_eq_left z.2)

/-- The homology of a subset that is open and closed in a set injects into the homology of the
set. -/
theorem exists_injective_homology_of_isClopen_preimage (K : Type u) [Field K] {A B : Set X}
    (hAB : A ⊆ B) (h : IsClopen (Subtype.val ⁻¹' A : Set B)) (q : ℕ) :
    ∃ f : fieldHomology K A q →ₗ[K] fieldHomology K B q, Function.Injective f := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have : Subsingleton (fieldHomology K (∅ : Set X) q) :=
      ModuleCat.subsingleton_of_isZero (isZero_fieldHomology_of_isEmpty K _ q)
    exact ⟨0, Function.injective_of_subsingleton _⟩
  · obtain ⟨r, hr⟩ := exists_retraction_of_isClopen_preimage hAB h hA
    let F := (singularHomologyFunctor (ModuleCat.{u} K) q).obj (ModuleCat.of K K)
    refine ⟨(F.map (TopCat.ofHom (ContinuousMap.inclusion hAB))).hom,
      Function.LeftInverse.injective (g := (F.map (TopCat.ofHom r)).hom) fun y => ?_⟩
    have : F.map (TopCat.ofHom (ContinuousMap.inclusion hAB)) ≫ F.map (TopCat.ofHom r) = 𝟙 _ := by
      rw [← F.map_comp, ← F.map_id]
      exact congrArg (fun g => F.map (TopCat.ofHom g)) hr
    exact ConcreteCategory.congr_hom this y

/-- The finiteness of a Betti number passes to subsets that are open and closed in the set. -/
theorem finite_of_isClopen_preimage (K : Type u) [Field K] {A B : Set X}
    (hAB : A ⊆ B) (h : IsClopen (Subtype.val ⁻¹' A : Set B)) (q : ℕ)
    [Module.Finite K (fieldHomology K B q)] : Module.Finite K (fieldHomology K A q) := by
  obtain ⟨f, hf⟩ := exists_injective_homology_of_isClopen_preimage K hAB h q
  exact Module.Finite.of_injective f hf

/-- The Betti numbers of a subset that is open and closed in a set are at most those of the set,
if these are finite. -/
theorem betti_le_of_isClopen_preimage (K : Type u) [Field K] {A B : Set X}
    (hAB : A ⊆ B) (h : IsClopen (Subtype.val ⁻¹' A : Set B)) (q : ℕ)
    [Module.Finite K (fieldHomology K B q)] : betti K A q ≤ betti K B q := by
  obtain ⟨f, hf⟩ := exists_injective_homology_of_isClopen_preimage K hAB h q
  exact LinearMap.finrank_le_finrank_of_injective hf

end Clopen

end TopComb.ShatterHelly
