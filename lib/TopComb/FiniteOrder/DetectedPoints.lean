module

public import TopComb.FiniteOrder.SumSign
public import TopComb.FramedSurgery.Filling
public import TopComb.InvolutionInvariant.IntegralClasses

@[expose] public section

/-!
# Points detected by the boundary

Let `X` be a connected noncompact manifold of dimension `d + 1`, `i : S → X` a map and `u` a class
of `H_d(S; ℤ)` whose image in `X` vanishes. A point `x` outside of `i(S)` is *detected* if the image
of `u` in `H_d(X ∖ x; ℤ)` is not zero. For a filling of `S` and a fundamental class `u` each point
outside of the collar is detected.

* `TopComb.FramedManifolds.HasBoundaryValue.eq`: a functional is determined by its boundary value;
* `TopComb.FiniteOrder.IsDetected.isGoodPoint`: at a detected point the functionals with the
  boundary value `⟨·, u⟩` are not zero on the nonzero local classes.
-/

noncomputable section

open Set Function Topology TauCeti Module TopologicalSpace Metric CategoryTheory
open TopComb.FramedManifolds TopComb.SimplexCochains TopComb.FramedSurgery
open TopComb.InvolutionInvariant

open scoped Manifold ContDiff

namespace TopComb.FiniteOrder

variable {X Y S : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S] {d : ℕ}

/-- **A functional is determined by its boundary value** if the top cohomology of `X` vanishes. -/
theorem _root_.TopComb.FramedManifolds.HasBoundaryValue.eq {k : Type} [Field k] {A : Set X}
    [Subsingleton (AbsH k X (d + 1))] {ν ν' : PairH k X A (d + 1) →ₗ[k] k} {i : C(S, X)}
    {v : (Sing (TopCat.of S) d → k) → k} (h : HasBoundaryValue ν i v)
    (h' : HasBoundaryValue ν' i v) : ν = ν' :=
  LinearMap.ext fun a ↦ by
    obtain ⟨γ, hγ⟩ := exists_relRepresents_coboundary a (Subsingleton.elim _ _)
    exact (h γ a hγ).trans (h' γ a hγ).symm

/-- A point `x` outside of the image of `i : S → X` is **detected** by the class `u` of `S` if the
image of `u` in the homology of `X ∖ x` is not zero. -/
def IsDetected (i : C(S, X)) (u : AbsHomology S d) (x : X) : Prop :=
  ∃ h : ∀ y, i y ∈ ({x}ᶜ : Set X),
    homMap (⟨fun y ↦ ⟨i y, h y⟩, i.continuous.subtype_mk _⟩ : C(S, ({x}ᶜ : Set X))) d u ≠ 0

theorem isChainOf_zsmul {A : Set X} {n : ℕ} (c : ℤ) {w : PairHomology X A n}
    {s : (pairChains X A).X₂.X n} (hs : IsChainOf s w) : IsChainOf (c • s) (c • w) := by
  obtain ⟨z, hz, rfl⟩ := hs
  exact ⟨c • z, by rw [map_zsmul, map_zsmul, hz], map_zsmul _ _ _⟩

/-- Points whose image under a map is detected are detected. -/
theorem IsDetected.of_comp {i : C(S, X)} {u : AbsHomology S d} (f : C(X, Y)) {x : X} {y : Y}
    (hf' : f x = y)
    (hf : ∀ z, f z = y → z = x) (h : IsDetected (f.comp i) u y) : IsDetected i u x := by
  obtain ⟨h1, h2⟩ := h
  have hm : MapsTo f {x}ᶜ {y}ᶜ := fun z hz h ↦ hz (hf z h)
  let j : C(S, ({x}ᶜ : Set X)) :=
    ⟨fun z ↦ ⟨i z, fun h ↦ h1 z ((congrArg f h).trans hf')⟩, i.continuous.subtype_mk _⟩
  refine ⟨fun z ↦ (j z).2, fun h3 ↦ h2 ?_⟩
  let g : C(({x}ᶜ : Set X), ({y}ᶜ : Set Y)) :=
    ⟨fun z ↦ ⟨f z, hm z.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have h4 := homMap_comp g j d u
  rw [show homMap j d u = 0 from h3, map_zero] at h4
  exact h4

/-- **Multiples** of a homology class of a pair. -/
theorem pairEval_zsmul {A : Set X} {n : ℕ} (c : ℤ) (w : PairHomology X A (n + 1))
    (α : PairH ℝ X A (n + 1)) : pairEval (c • w) α = c * pairEval w α := by
  obtain ⟨φ, hφ⟩ := exists_relRepresents (k := ℝ) (M := ModuleCat.of ℝ ℝ) α
  obtain ⟨s, hs⟩ := exists_isChainOf w
  refine (pairEval_eq hφ (isChainOf_zsmul c hs)).trans ((map_zsmul (chainValue φ).hom c s).trans ?_)
  rw [pairEval_eq hφ hs]
  exact zsmul_eq_mul _ _

section Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space X] [ChartedSpace E X]

variable (E) in
include E in
/-- The top cohomology of a connected noncompact manifold vanishes. -/
theorem subsingleton_absH_of_noncompact {k : Type} [Field k] [ConnectedSpace X] [NoncompactSpace X]
    {n : ℕ} (hn : finrank ℝ E = n) : Subsingleton (AbsH k X n) :=
  (Volovikov.isZero_singularHomology_iff_subsingleton_singularCohomology _ _ _).1
    (isZero_singularHomology_of_noncompactSpace (E := E) (M := X) (ModuleCat.of k k) hn le_rfl)

variable (E) in
include E in
/-- **Functionals at detected points.** Let `x` be a point of a connected noncompact manifold `X` of
dimension `d + 1`, detected by the class `u` of `S`. A functional on `Hᵈ⁺¹(X, A; ℝ)` with the
boundary value `⟨·, u⟩` is not zero on the images of the nonzero classes of `Hᵈ⁺¹(X, X ∖ x; ℝ)`. -/
theorem IsDetected.isGoodPoint [ConnectedSpace X] [NoncompactSpace X] (hn : finrank ℝ E = d + 1)
    {A : Set X} {i : C(S, X)} {u : AbsHomology S d} (hu : homMap i d u = 0) {x : X}
    (h : IsDetected i u x) (hA : A ⊆ {x}ᶜ) {ν : PairH ℝ X A (d + 1) →ₗ[ℝ] ℝ}
    (hν : HasBoundaryValue ν i fun φ ↦ cycleValue φ u) : IsGoodPoint A ν x := by
  obtain ⟨h1, h2⟩ := h
  let j : C(S, ({x}ᶜ : Set X)) := ⟨fun y ↦ ⟨i y, h1 y⟩, i.continuous.subtype_mk _⟩
  have he := (TopPair.ofSubset (X := TopCat.of X) {x}ᶜ).singularHomology_exact_subspace
    intObj (d + 1) d
  obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1 he (homMap j d u)
    ((homMap_comp (⟨Subtype.val, continuous_subtype_val⟩ : C(({x}ᶜ : Set X), X)) j d u).symm.trans
      hu)
  have hw₀ : w ≠ 0 := fun h ↦ h2 (hw.symm.trans (h ▸ map_zero _))
  have := subsingleton_absH_of_noncompact (k := ℝ) (X := X) E hn
  refine ⟨hA, fun α hα h3 ↦ ?_⟩
  -- the value of the functional is the value on `w`
  have h4 : pairEval w α = 0 := by
    have h5 : ν ∘ₗ restrictPair hA (d + 1) = pairEval w :=
      HasBoundaryValue.eq (i := i) (v := fun φ ↦ cycleValue φ u)
        (hν.comp_pairPull (.id X) (mapsTo_id_of_subset hA)) (hasBoundaryValue_pairEval j hw)
    exact (LinearMap.congr_fun h5 α).symm.trans h3
  obtain ⟨z⟩ := exists_localOrientation_of_chart (E := E) x hn
  obtain ⟨c, rfl⟩ := (isLocalOrientation_iff _ _ _).1 z.property w
  have hc : c ≠ 0 := fun h ↦ hw₀ (by rw [h, zero_smul])
  obtain ⟨β, φ, hφ, hβ⟩ := exists_dual E hn z.property
  obtain ⟨s, hs⟩ := exists_isChainOf z.val
  obtain ⟨t, rfl⟩ := exists_eq_smul_of_ne_zero E hn hα β
  have h6 : pairEval z.val (t • α) = 1 := (pairEval_eq hφ hs).trans (hβ s hs)
  rw [pairEval_zsmul, mul_eq_zero, or_iff_right (by exact_mod_cast hc)] at h4
  rw [map_smul, h4, smul_zero] at h6
  exact zero_ne_one h6

end Manifold

end TopComb.FiniteOrder
