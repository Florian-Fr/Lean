module

public import NerveArcs.FiniteModel
public import NerveArcs.Reduction
public import NerveArcs.HomotopyTypes
public import NerveArcs.Realization
public import NerveArcs.MetricArcs

/-!
# Classification of finite circular-arc families

Proposition 9.2 of arXiv:1410.4336 identifies a minimal arc nerve with a standard circular
nerve. Simultaneous deletion of dominated vertices gives the same parameters for the nerve
and its clique complex, as in Theorem 9.4. The subfamily inclusions are the homotopy
equivalences of Theorem 9.7.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex ContinuousMap
open TopComb.Nerve TopComb.Nerve.Circular
open scoped Classical

namespace NerveArcs

/-- Restricting a nerve to a vertex subset is the nerve of the corresponding subfamily. -/
theorem nerve_restrict {X ι : Type*} (U : ι → Set X) (hU : ∀ i, (U i).Nonempty)
    (S : Set ι) :
    (nerve U hU).restrict S = nerve (fun i : S => U i.val) (fun i => hU i.val) := by
  classical
  apply SetLike.ext
  intro s
  rw [mem_restrict_iff, AbstractSimplicialComplex.mem_nerve_iff,
    AbstractSimplicialComplex.mem_nerve_iff, Finset.image_nonempty]
  simp only [Set.Nonempty, Set.mem_iInter₂, Finset.mem_image]
  constructor
  · rintro ⟨hs, x, hx⟩
    exact ⟨hs, x, fun i hi => hx i.val ⟨i, hi, rfl⟩⟩
  · rintro ⟨hs, x, hx⟩
    refine ⟨hs, x, fun i hi => ?_⟩
    obtain ⟨j, hj, rfl⟩ := hi
    exact hx j hj

/-- Proposition 9.2 of arXiv:1410.4336, with the number of arcs as the first parameter. -/
theorem proposition_9_2_card {ι : Type*} [Fintype ι] [Nonempty ι]
    (U : ι → Set UnitAddCircle) (hU : ∀ i, IsArc (U i))
    (hmin : IsMinimal (nerve U (fun i => (hU i).nonempty))) :
    ∃ hn : NeZero (Fintype.card ι), ∃ k < Fintype.card ι,
      Nonempty (SimplicialEquiv (nerve U (fun i => (hU i).nonempty)).toPreAbstractSimplicialComplex
        (@nervePre (Fintype.card ι) k hn)) := by
  obtain ⟨m, hm, a, k, -, heq⟩ := exists_discrete_model U hU
  let := hm
  rw [heq] at hmin ⊢
  exact minimal_discreteNerve_card hmin

/-- Proposition 9.2 of arXiv:1410.4336: every minimal finite nonempty circular-arc nerve
is isomorphic to a standard circular nerve. -/
theorem proposition_9_2 {ι : Type*} [Fintype ι] [Nonempty ι]
    (U : ι → Set UnitAddCircle) (hU : ∀ i, IsArc (U i))
    (hmin : IsMinimal (nerve U (fun i => (hU i).nonempty))) :
    ∃ n : ℕ, ∃ hn : NeZero n, ∃ k < n,
      Nonempty (SimplicialEquiv (nerve U (fun i => (hU i).nonempty)).toPreAbstractSimplicialComplex
        (@nervePre n k hn)) :=
  ⟨Fintype.card ι, proposition_9_2_card U hU hmin⟩

/-- The clique complex of the standard nerve is the standard circular clique complex. -/
theorem flagClosure_nerveModel (n k : ℕ) [NeZero n] :
    (nerveComplex n k).flagClosure = cliqueComplex n k := by
  have heq : (nerveComplex n k).oneSkeleton = cyclePower n k := by
    ext i j
    exact AbstractSimplicialComplex.oneSkeleton_adj.trans cyclePower_adj_iff.symm
  rw [AbstractSimplicialComplex.flagClosure_def, heq]
  rfl

/-- The existence statement of Theorem 9.7 of arXiv:1410.4336. The same subfamily works for
the nerve and its clique complex, and both forward maps are the subfamily inclusions. -/
theorem theorem_9_7 {ι : Type*} [Fintype ι] [Nonempty ι]
    (U : ι → Set UnitAddCircle) (hU : ∀ i, IsArc (U i)) :
    let K := nerve U (fun i => (hU i).nonempty)
    ∃ S : Finset ι, S.Nonempty ∧ ∃ hn : NeZero (Fintype.card (S : Set ι)),
      ∃ k < Fintype.card (S : Set ι),
      Nonempty (SimplicialEquiv (K.restrict S).toPreAbstractSimplicialComplex
        (@nervePre (Fintype.card (S : Set ι)) k hn)) ∧
      (∃ e : Realization (K.restrict S) ≃ₕ Realization K,
        e.toFun = (K.restrictInclusion S).realizationMap) ∧
      (∃ e : Realization (K.flagClosure.restrict S) ≃ₕ Realization K.flagClosure,
        e.toFun = (K.flagClosure.restrictInclusion S).realizationMap) := by
  classical
  dsimp only
  let K := nerve U (fun i => (hU i).nonempty)
  obtain ⟨S, hS, hmin, hK, hF⟩ := exists_minimal_restriction K
  let : Nonempty (S : Set ι) := hS.to_subtype
  have hmin' : IsMinimal
      (nerve (fun i : (S : Set ι) => U i.val) (fun i => (hU i.val).nonempty)) := by
    simpa only [K, nerve_restrict] using hmin
  obtain ⟨hn, k, hk, he⟩ :=
    proposition_9_2_card (fun i : (S : Set ι) => U i.val) (fun i => hU i.val) hmin'
  refine ⟨S, hS, hn, k, hk, ?_,
    exists_homotopyEquiv_restrictInclusion K S hK,
    exists_homotopyEquiv_restrictInclusion K.flagClosure S hF⟩
  simpa only [K, nerve_restrict] using he

/-- Theorem 9.4 of arXiv:1410.4336: the nerve and clique complex of a finite nonempty
circular-arc family have standard circular models with the same parameters. -/
theorem theorem_9_4 {ι : Type*} [Fintype ι] [Nonempty ι]
    (U : ι → Set UnitAddCircle) (hU : ∀ i, IsArc (U i)) :
    let K := nerve U (fun i => (hU i).nonempty)
    ∃ n : ℕ, ∃ hn : NeZero n, ∃ k < n,
      Nonempty (Realization K ≃ₕ Realization (@nerveComplex n k hn)) ∧
      Nonempty (Realization K.flagClosure ≃ₕ Realization (@cliqueComplex n k hn)) := by
  classical
  let K := nerve U (fun i => (hU i).nonempty)
  obtain ⟨S, -, hn, k, hk, ⟨es⟩, ⟨eK, -⟩, ⟨eF, -⟩⟩ := theorem_9_7 U hU
  let := hn
  refine ⟨Fintype.card (S : Set ι), hn, k, hk,
    ⟨eK.symm.trans (simplicialEquivRealizationHomeomorph es).toHomotopyEquiv⟩, ?_⟩
  have hf : Nonempty (Realization (K.flagClosure.restrict S) ≃ₕ
      Realization (cliqueComplex (Fintype.card (S : Set ι)) k)) := by
    rw [← flagClosure_restrict, ← flagClosure_nerveModel]
    exact ⟨(simplicialEquivRealizationHomeomorph (flagClosureEquiv es)).toHomotopyEquiv⟩
  obtain ⟨f⟩ := hf
  exact ⟨eF.symm.trans f⟩

/-- The homotopy-type conclusion of Theorem 9.4 of arXiv:1410.4336. Each complex is
contractible, an odd-dimensional sphere, or a finite nonempty wedge of even-dimensional spheres. -/
theorem theorem_9_4_types {ι : Type*} [Fintype ι] [Nonempty ι]
    (U : ι → Set UnitAddCircle) (hU : ∀ i, IsArc (U i)) :
    let K := nerve U (fun i => (hU i).nonempty)
    HasArcHomotopyType (Realization K) ∧ HasArcHomotopyType (Realization K.flagClosure) := by
  obtain ⟨n, hn, k, -, ⟨e⟩, ⟨f⟩⟩ := theorem_9_4 U hU
  let := hn
  exact ⟨(nerveModel_hasArcHomotopyType n k).of_homotopyEquiv e,
    (cliqueModel_hasArcHomotopyType n k).of_homotopyEquiv f⟩

/-- The classification of the closed Čech and Vietoris–Rips complexes of a finite nonempty
indexed circle sample, at every nonnegative scale. -/
theorem circle_metric_classification {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : ι → UnitAddCircle) (r : ℝ) (hr : 0 ≤ r) :
    HasArcHomotopyType (Realization (closedCechComplex p r hr)) ∧
      HasArcHomotopyType (Realization (closedRipsComplex p r hr)) := by
  classical
  constructor
  · exact (theorem_9_4_types (fun i => Metric.closedBall (p i) r)
      (fun i => isArc_closedBall (p i) r hr)).1
  · rw [closedRipsComplex_eq_clique_closedCech]
    exact (theorem_9_4_types (fun i => Metric.closedBall (p i) (r / 2))
      (fun i => isArc_closedBall (p i) (r / 2) (by positivity))).2

/-- Corollary 9.6 of arXiv:1410.4336: the closed Čech and Vietoris–Rips complexes of a
finite nonempty subset of the circle have one of the three circular-arc homotopy types. -/
theorem corollary_9_6 (X : Finset UnitAddCircle) (hX : X.Nonempty) {r : ℝ}
    (hr₀ : 0 ≤ r) (_hr : r < 1 / 2) :
    HasArcHomotopyType
        (Realization (closedCechComplex (fun x : (X : Set UnitAddCircle) => x.val) r hr₀)) ∧
      HasArcHomotopyType
        (Realization (closedRipsComplex (fun x : (X : Set UnitAddCircle) => x.val) r hr₀)) := by
  let : Nonempty (X : Set UnitAddCircle) := hX.to_subtype
  exact circle_metric_classification _ r hr₀

end NerveArcs
