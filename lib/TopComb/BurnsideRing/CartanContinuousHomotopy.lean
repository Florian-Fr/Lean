module

public import TopComb.BurnsideRing.CartanContinuousComparison
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Homotopy invariance for continuous equivariant K-theory

For a compact source and a continuous family of equivariant maps, pullbacks
of a fixed bundle are locally isomorphic in the parameter. The determinant
of the comparison between two idempotents is nonzero near each parameter
uniformly in the base point, by the tube lemma. Preconnected parameter
spaces therefore give a single pullback homomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti
open scoped MonoidalCategory Classical

namespace TopComb.BurnsideRing

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]

open Filter Topology

variable {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
  {T : Type*} [TopologicalSpace T]
  (f : T → X →[G] Y) (hf : Continuous (fun p : T × X => f p.1 p.2))

namespace ContinuousBundle

include hf in
theorem continuous_slice (t : T) : Continuous (f t) :=
  hf.comp (continuous_const.prodMk continuous_id : Continuous (fun x : X => (t, x)))

def entry (E : ContinuousBundle G Y) (y : Y) : E.ambient.V ⟶ E.ambient.V :=
  (E.proj ≫ E.incl).app y

def testDet (E : ContinuousBundle G Y) (y z : Y) : ℂ :=
  (Regular.matrix E.ambient.V (comparison (entry E y) (entry E z))).det

omit [TopologicalSpace X] in
theorem entry_pulled (E : ContinuousBundle G Y) (a : X →[G] Y) (x : X) :
    (pulledProjection E a).app x = entry E (a x) := rfl

omit [TopologicalSpace X] in
theorem det_pulled (E : ContinuousBundle G Y) (a b : X →[G] Y) (x : X) :
    Regular.det (comparison (pulledProjection E a) (pulledProjection E b)) x =
      testDet E (a x) (b x) := by
  simp only [Regular.det, comparison, NatTrans.app_add, NatTrans.app_sub, NatTrans.comp_app,
    NatTrans.id_app]
  rfl

theorem testDet_self (E : ContinuousBundle G Y) (y : Y) : testDet E y y = 1 := by
  have hp : entry E y ≫ entry E y = entry E y :=
    congrArg (fun m => NatTrans.app m (ActionCategory.objEquiv G Y y)) E.idempotent
  rw [testDet, comparison_self _ hp, Regular.matrix_id, Matrix.det_one]

theorem continuous_testDet (E : ContinuousBundle G Y) {a b : T → Y}
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun t => testDet E (a t) (b t)) := by
  have hr : MatrixContinuous (entry E) := E.regular
  have hi : MatrixContinuous (fun _ : T => 𝟙 E.ambient.V) := MatrixContinuous.const _
  have h : MatrixContinuous (fun t => comparison (entry E (a t)) (entry E (b t))) := by
    simp only [comparison, sub_eq_add_neg]
    have hu := hr.pull ha
    have hv := hr.pull hb
    exact (hu.comp hv).add ((hi.add hu.neg).comp (hi.add hv.neg))
  exact ((Regular.matrix_continuous_iff E.ambient.V _).mp h).matrix_det

variable [CompactSpace X]

/-- Compactness makes nonvanishing uniform over the second factor. -/
theorem uniform_nearby (d : T × X → ℂ) (hd : Continuous d) (t : T)
    (ht : ∀ x, d (t, x) = 1) : ∀ᶠ u in 𝓝 t, ∀ x : X, d (u, x) ≠ 0 := by
  have hop : IsOpen {p | d p ≠ 0} := isOpen_ne_fun hd continuous_const
  have h : ({t} : Set T) ×ˢ (Set.univ : Set X) ⊆ {p | d p ≠ 0} := by
    rintro ⟨u, x⟩ ⟨hu, _⟩
    have he : u = t := hu
    subst u
    exact (ht x).trans_ne one_ne_zero
  obtain ⟨U, V, hU, _, hmem, hV, he⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hop h
  filter_upwards [hU.mem_nhds (hmem (Set.mem_singleton t))] with u hu
  exact fun x => he (show (u, x) ∈ U ×ˢ V from ⟨hu, hV (Set.mem_univ x)⟩)

include hf in
theorem nonvanishing_nearby (E : ContinuousBundle G Y) (t : T) :
    ∀ᶠ u in 𝓝 t, ∀ x : X, testDet E (f t x) (f u x) ≠ 0 :=
  uniform_nearby (fun p : T × X => testDet E (f t p.2) (f p.1 p.2))
    (continuous_testDet E (a := fun p : T × X => f t p.2)
      (b := fun p : T × X => f p.1 p.2) ((continuous_slice f hf t).comp continuous_snd) hf)
    t (fun x => testDet_self E (f t x))

theorem pull_locally_iso (E : ContinuousBundle G Y) (t : T) :
    ∀ᶠ u in 𝓝 t, Nonempty ((pull (f t) (continuous_slice f hf t)).obj E ≅
      (pull (f u) (continuous_slice f hf u)).obj E) := by
  filter_upwards [nonvanishing_nearby f hf E t] with u hu
  apply exists_iso_of_det
  intro x
  rw [det_pulled]
  exact hu x


end ContinuousBundle

open ContinuousBundle

/-- Homotopy invariance, for an arbitrary preconnected parameter space. -/
theorem pullContinuousK_homotopy [CompactSpace X] [PreconnectedSpace T] (s t : T) :
    pullContinuousK (f s) (continuous_slice f hf s) =
      pullContinuousK (f t) (continuous_slice f hf t) := by
  apply SplitK0.ringHom_ext
  intro E
  let k : T → ContinuousK G X := fun u => pullContinuousK (f u) (continuous_slice f hf u) (SplitK0.of E)
  have h : IsLocallyConstant k := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    filter_upwards [pull_locally_iso f hf E u] with v hv
    unfold k
    rw [pullContinuousK_of, pullContinuousK_of]
    exact (SplitK0.of_congr hv.some).symm
  exact h.apply_eq_of_preconnectedSpace s t

end TopComb.BurnsideRing
