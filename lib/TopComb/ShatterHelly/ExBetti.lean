module

public import TopComb.ShatterHelly.TopClopen
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Homology of finite unions of convex fibres

Let `Y` be a subset of a real normed space and `g` a continuous real function that takes only
finitely many values on `Y`, such that every fibre `Y ∩ g⁻¹(v)` is convex. Then `Y` is homotopy
equivalent to the finite discrete set `g(Y)`. Hence the homology of `Y` with coefficients in a
field is finite-dimensional, its dimension in degree `0` is at most the number of values, and it
vanishes in positive degrees. Convex sets are the case of a constant function `g`.

## Main results

* `TopComb.ShatterHelly.homotopyEquivImage`: the homotopy equivalence of `Y` with `g(Y)`.
* `TopComb.ShatterHelly.finite_betti_of_convex_fibres`: the bounds for the homology of `Y`.
* `TopComb.ShatterHelly.finite_betti_of_convex`: the case of convex sets.
-/

@[expose] public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Module TopologicalSpace Set

namespace TopComb.ShatterHelly

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A set whose fibres under a continuous real function are convex is homotopy equivalent to the
set of values of the function on it. -/
def homotopyEquivImage (Y : Set E) (g : E → ℝ) (hg : Continuous g)
    (hfin : (g '' Y).Finite) (hc : ∀ v : ℝ, Convex ℝ (Y ∩ g ⁻¹' {v})) :
    ContinuousMap.HomotopyEquiv Y (g '' Y) := by
  have : Finite (g '' Y) := hfin.to_subtype
  have : DiscreteTopology (g '' Y) := inferInstance
  let f : C(Y, g '' Y) := ⟨fun y => ⟨g y, mem_image_of_mem g y.2⟩, by fun_prop⟩
  let s : C(g '' Y, Y) := ⟨fun t => ⟨t.2.choose, t.2.choose_spec.1⟩,
    continuous_of_discreteTopology⟩
  have hgs (t : g '' Y) : g (s t : E) = t := t.2.choose_spec.2
  refine ⟨f, s, ?_, ?_⟩
  · -- the straight-line homotopy inside the fibres
    let H : C(unitInterval × Y, Y) :=
      ⟨fun p => ⟨AffineMap.lineMap ((s (f p.2) : Y) : E) (p.2 : E) (p.1 : ℝ), by
        have h1 : ((s (f p.2) : Y) : E) ∈ Y ∩ g ⁻¹' {g (p.2 : E)} :=
          ⟨(s (f p.2)).2, hgs (f p.2)⟩
        have h2 : (p.2 : E) ∈ Y ∩ g ⁻¹' {g (p.2 : E)} := ⟨p.2.2, rfl⟩
        exact ((hc _).lineMap_mem h1 h2 ⟨p.1.2.1, p.1.2.2⟩).1⟩, by
        refine Continuous.subtype_mk ?_ _
        simp only [AffineMap.lineMap_apply_module]
        fun_prop⟩
    exact ⟨⟨H, fun y => by ext; simp [H], fun y => by ext; simp [H]⟩⟩
  · have heq : f.comp s = ContinuousMap.id _ := by
      ext t
      exact hgs t
    rw [heq]

/-- **Finite unions of convex fibres.** Let `Y` be a subset of a real normed space and `g` a
continuous real function with values on `Y` in a finite set `V`, such that `Y ∩ g⁻¹(v)` is convex
for every `v`. Then the homology of `Y` over a field is finite-dimensional, `b_0(Y) ≤ |V|`, and
`b_q(Y) = 0` for `q ≥ 1`. -/
theorem finite_betti_of_convex_fibres (K : Type) [Field K] (Y : Set E) (g : E → ℝ)
    (hg : Continuous g) (V : Finset ℝ) (hV : ∀ y ∈ Y, g y ∈ V)
    (hc : ∀ v : ℝ, Convex ℝ (Y ∩ g ⁻¹' {v})) (q : ℕ) :
    Module.Finite K (fieldHomology K Y q) ∧ betti K Y q ≤ if q = 0 then V.card else 0 := by
  have hsub : g '' Y ⊆ (V : Set ℝ) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hV y hy
  have hfin : (g '' Y).Finite := V.finite_toSet.subset hsub
  have : Finite (g '' Y) := hfin.to_subtype
  let e := homotopyEquivImage Y g hg hfin hc
  let i := e.singularHomologyIso (ModuleCat.of K K) q
  have hb : betti K Y q = TauCeti.bettiNumber K (g '' Y) q :=
    (TauCeti.bettiNumber_def K Y q).symm.trans (e.bettiNumber_eq K q)
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [↓reduceIte]
    have hcard : TauCeti.bettiNumber K (g '' Y) 0 ≤ V.card := by
      rw [TauCeti.bettiNumber_zero]
      calc Nat.card (ZerothHomotopy (g '' Y)) ≤ Nat.card (g '' Y) :=
            Nat.card_le_card_of_surjective _ Quotient.mk_surjective
        _ ≤ Nat.card (V : Set ℝ) := Nat.card_mono V.finite_toSet hsub
        _ = V.card := by simp
    refine ⟨?_, hb ▸ hcard⟩
    rcases Y.eq_empty_or_nonempty with hY | ⟨y, hy⟩
    · subst hY
      have : Subsingleton (fieldHomology K (∅ : Set E) 0) :=
        ModuleCat.subsingleton_of_isZero (isZero_fieldHomology_of_isEmpty K _ 0)
      infer_instance
    · have : Nonempty (g '' Y) := ⟨⟨g y, mem_image_of_mem g hy⟩⟩
      have : Finite (ZerothHomotopy (g '' Y)) := Quotient.finite _
      have : Nonempty (ZerothHomotopy (g '' Y)) := ⟨Quotient.mk _ (Classical.arbitrary _)⟩
      refine Module.finite_of_finrank_pos ?_
      change 0 < betti K Y 0
      rw [hb, TauCeti.bettiNumber_zero]
      exact Nat.card_pos
  · have hz : IsZero (fieldHomology K (g '' Y) q) :=
      isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} K) q
        (ModuleCat.of K K) (TopCat.of (g '' Y)) hq.ne'
    have hz' : IsZero (fieldHomology K Y q) := hz.of_iso i
    have : Subsingleton (fieldHomology K Y q) := ModuleCat.subsingleton_of_isZero hz'
    refine ⟨inferInstance, ?_⟩
    simp only [hq.ne', ↓reduceIte, betti, Module.finrank_zero_of_subsingleton, le_refl]

/-- The homology of a convex set over a field is finite-dimensional, `b_0 ≤ 1`, and it vanishes in
positive degrees. -/
theorem finite_betti_of_convex (K : Type) [Field K] {Y : Set E} (hY : Convex ℝ Y) (q : ℕ) :
    Module.Finite K (fieldHomology K Y q) ∧ betti K Y q ≤ if q = 0 then 1 else 0 := by
  have h := finite_betti_of_convex_fibres K Y (fun _ => (0 : ℝ)) continuous_const {0}
    (fun _ _ => Finset.mem_singleton_self 0) (fun v => by
      by_cases hv : (0 : ℝ) = v
      · subst hv
        simpa using hY
      · have : Y ∩ (fun _ : E => (0 : ℝ)) ⁻¹' {v} = ∅ := by
          ext y
          simp [hv]
        rw [this]
        exact convex_empty) q
  simpa using h

end TopComb.ShatterHelly
