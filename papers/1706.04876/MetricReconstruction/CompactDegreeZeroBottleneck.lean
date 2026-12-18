module

public import MetricReconstruction.Bottleneck
public import MetricReconstruction.PersistenceStability

import Mathlib.SetTheory.Cardinal.NatCard
import MetricReconstruction.ThickeningHomotopy
import TauCeti.AlgebraicTopology.Singular.Reduced
import TopComb.MetricThickening.Mass

@[expose] public section

/-!
# Degree-zero Rips diagrams of totally bounded metric spaces

Positive-scale component counts are finite. Their successive thresholds give an ordered
sequence of death times, allowing accumulation at zero. A correspondence controls these
thresholds in both directions, and the labels of the two diagrams can be matched in order.
-/

noncomputable section

open CategoryTheory GromovHausdorff Metric Set TopComb
open scoped NNReal ENNReal

universe u v

namespace MetricReconstruction

variable (X : Type u) [MetricSpace X]

/-- At a positive radius, the centers of a finite net meet all Rips graph components. -/
theorem finite_ripsComponents_of_totallyBounded
    (hX : TotallyBounded (univ : Set X)) {r : ℝ≥0} (hr : 0 < r) :
    Finite (RipsComponents X r) := by
  obtain ⟨s, hs, hcover⟩ := Metric.totallyBounded_iff.mp hX r (NNReal.coe_pos.mpr hr)
  let : Finite s := hs
  refine Finite.of_surjective (fun x : s => (Quot.mk _ x.1 : RipsComponents X r)) ?_
  intro p
  obtain ⟨x, rfl⟩ := Quot.exists_rep p
  obtain ⟨y, hy⟩ := mem_iUnion.mp (hcover (mem_univ x))
  obtain ⟨hys, hxy⟩ := mem_iUnion.mp hy
  refine ⟨⟨y, hys⟩, Quot.sound ((pair_mem_rips_iff X).2 ?_)⟩
  have hd : dist x y < r := hxy
  apply NNReal.coe_le_coe.mp
  change dist y x ≤ r
  rw [dist_comm]
  exact hd.le

section Topology

private abbrev RipsThickening (r : ℝ≥0) := ComplexThickening (vietorisRipsLe X (r : ℝ))

private def ripsVertexLaw (r : ℝ≥0) : X → RipsThickening X r :=
  ComplexThickening.diracMap (singleton_mem_vietorisRipsLe r.coe_nonneg)

private def ripsLawComponent {r : ℝ≥0} (μ : RipsThickening X r) : RipsComponents X r :=
  Quot.mk _ μ.1.support_nonempty.choose

private theorem ripsLawComponent_eq_of_mem_support {r : ℝ≥0}
    (μ : RipsThickening X r) {x : X} (hx : x ∈ μ.1.weights.support) :
    ripsLawComponent X μ = Quot.mk _ x := by
  exact Quot.sound ((pair_mem_rips_iff X).2
    (μ.2.2 _ μ.1.support_nonempty.choose_spec _ hx))

private theorem ripsLawComponent_locallyConstant {r : ℝ≥0} (hr : 0 < r) :
    IsLocallyConstant (ripsLawComponent X (r := r)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro μ
  obtain ⟨x, hx⟩ := μ.1.support_nonempty
  have hmass : 0 < μ.1.weights x :=
    lt_of_le_of_ne (μ.1.nonneg x) (Ne.symm (Finsupp.mem_support_iff.mp hx))
  filter_upwards [Metric.ball_mem_nhds μ (mul_pos hmass (NNReal.coe_pos.mpr hr))] with ν hν
  have hdist : dist μ.1 ν.1 < μ.1.weights x * (r : ℝ) := by
    rw [dist_comm]
    exact hν
  obtain ⟨y, hy, hxy⟩ := FiniteProbability.exists_mem_support_dist_lt hdist
  rw [ripsLawComponent_eq_of_mem_support X ν hy, ripsLawComponent_eq_of_mem_support X μ hx]
  have he : (Quot.mk _ x : RipsComponents X r) = Quot.mk _ y :=
    Quot.sound ((pair_mem_rips_iff X).2 hxy.le)
  exact he.symm

private theorem joined_ripsLaws_of_support_union {r : ℝ≥0} ⦃μ ν : RipsThickening X r⦄
    [DecidableEq X] (h : μ.1.weights.support ∪ ν.1.weights.support ∈ vietorisRipsLe X (r : ℝ)) :
    Joined μ ν := by
  obtain ⟨H⟩ := complexThickening_homotopic_of_support_union
    (ContinuousMap.const Unit μ) (ContinuousMap.const Unit ν) (fun _ => h)
  exact ⟨H.evalAt ()⟩

private theorem joined_ripsVertexLaw_of_mem_support {r : ℝ≥0}
    (μ : RipsThickening X r) {x : X} (hx : x ∈ μ.1.weights.support) :
    Joined μ (ripsVertexLaw X r x) := by
  classical
  apply joined_ripsLaws_of_support_union X
  change μ.1.weights.support ∪ (FiniteProbability.dirac x).weights.support ∈ vietorisRipsLe X (r : ℝ)
  simpa only [FiniteProbability.support_dirac, Finset.union_eq_left.mpr
    (Finset.singleton_subset_iff.mpr hx)] using μ.2

/-- At positive radius, each Rips graph component corresponds to a path component of the
closed metric thickening. -/
@[no_expose] def ripsComponentsEquivZerothHomotopy {r : ℝ≥0} (hr : 0 < r) :
    RipsComponents X r ≃ ZerothHomotopy (ComplexThickening (vietorisRipsLe X (r : ℝ))) := by
  classical
  refine {
    toFun := Quot.lift (fun x => ZerothHomotopy.mk (ripsVertexLaw X r x)) ?_
    invFun := ZerothHomotopy.lift (ripsLawComponent X) ?_
    left_inv := ?_
    right_inv := ?_ }
  · intro x y h
    apply Quotient.sound
    apply joined_ripsLaws_of_support_union X
    change (FiniteProbability.dirac x).weights.support ∪ (FiniteProbability.dirac y).weights.support ∈
      vietorisRipsLe X (r : ℝ)
    rw [FiniteProbability.support_dirac, FiniteProbability.support_dirac, Finset.singleton_union]
    exact mem_vietorisRipsLeComplex.mp h
  · intro μ ν p
    exact (ripsLawComponent_locallyConstant X hr).apply_eq_of_isPreconnected
      isPathConnected_pathComponent.isConnected.isPreconnected (mem_pathComponent_self μ) ⟨p⟩
  · intro a
    obtain ⟨x, rfl⟩ := Quot.exists_rep a
    exact ripsLawComponent_eq_of_mem_support X (ripsVertexLaw X r x)
      (by change x ∈ (FiniteProbability.dirac x).weights.support; simp)
  · intro a
    induction a using ZerothHomotopy.rec with
    | mk μ =>
      exact Quotient.sound (joined_ripsVertexLaw_of_mem_support X μ μ.1.support_nonempty.choose_spec).symm

/-- At every positive radius the Rips graph component count equals the zeroth Betti number
of the closed metric thickening. -/
theorem ripsComponentCount_eq_bettiNumber_of_pos (k : Type u) [Field k] {r : ℝ≥0}
    (hr : 0 < r) :
    ripsComponentCount X r =
      TauCeti.bettiNumber k (ComplexThickening (vietorisRipsLe X (r : ℝ))) 0 := by
  rw [TauCeti.bettiNumber_zero]
  exact Nat.card_congr (ripsComponentsEquivZerothHomotopy X hr)

/-- The degree-zero structure maps of the closed Rips thickening filtration are epimorphisms.
Every law can be joined within its face to a Dirac mass, which is present at every scale. -/
theorem epi_ripsDegreeZero_map_general (k : Type u) [Field k] {r s : ℝ≥0} (hrs : r ≤ s) :
    Epi ((thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
      (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)).map
        (homOfLE hrs)) := by
  let R := ModuleCat.of.{u} k k
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) 0).obj R
  let f := (thickeningFunctor _ (monotone_vietorisRipsLeFiltration X)).map (homOfLE hrs)
  change Epi (H.map f)
  constructor
  intro Z g h hgh
  apply TauCeti.singularHomology₀_hom_ext R
  intro μ
  obtain ⟨x, hx⟩ := μ.1.support_nonempty
  rw [TauCeti.singularHomology₀Section_eq_of_joined R (joined_ripsVertexLaw_of_mem_support X μ hx)]
  change TauCeti.singularHomology₀Section R (f (ripsVertexLaw X r x)) ≫ g =
    TauCeti.singularHomology₀Section R (f (ripsVertexLaw X r x)) ≫ h
  have hn : TauCeti.singularHomology₀Section R (f (ripsVertexLaw X r x)) =
      TauCeti.singularHomology₀Section R (ripsVertexLaw X r x) ≫ H.map f :=
    (TauCeti.singularHomology₀Section_naturality R f (ripsVertexLaw X r x)).symm
  rw [hn]
  simpa only [Category.assoc] using
    congrArg (fun m => TauCeti.singularHomology₀Section R (ripsVertexLaw X r x) ≫ m) hgh

end Topology

/-- The `i`-th largest degree-zero finite death time, padded by zero. The infimum
ranges over positive scales, where the component counts of a totally bounded space
are finite. The essential interval is excluded. -/
def ripsPositiveDeathTime (i : ℕ) : ℝ≥0 :=
  sInf {r | 0 < r ∧ ripsComponentCount X r ≤ i + 1}

private theorem exists_pos_ripsComponentCount_le_one [Nonempty X]
    (hX : TotallyBounded (univ : Set X)) : ∃ r : ℝ≥0, 0 < r ∧ ripsComponentCount X r ≤ 1 := by
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp hX.isBounded
  let r : ℝ≥0 := D.toNNReal + 1
  let : Nonempty (RipsComponents X r) := ⟨Quot.mk _ (Classical.arbitrary X)⟩
  let : Subsingleton (RipsComponents X r) := ⟨fun p q => by
    obtain ⟨x, rfl⟩ := Quot.exists_rep p
    obtain ⟨y, rfl⟩ := Quot.exists_rep q
    refine Quot.sound ((pair_mem_rips_iff X (r := r) (x := x) (y := y)).2 ?_)
    apply NNReal.coe_le_coe.mp
    exact (hD (mem_univ x) (mem_univ y)).trans (by simp [r]; linarith [le_max_left D 0])⟩
  exact ⟨r, by simp [r], Nat.card_unique.le⟩

private theorem ripsPositiveDeathTime_set_nonempty [Nonempty X]
    (hX : TotallyBounded (univ : Set X)) (i : ℕ) :
    {r : ℝ≥0 | 0 < r ∧ ripsComponentCount X r ≤ i + 1}.Nonempty := by
  obtain ⟨r, hr, hc⟩ := exists_pos_ripsComponentCount_le_one X hX
  exact ⟨r, hr, hc.trans (Nat.le_add_left 1 i)⟩

theorem ripsPositiveDeathTime_le (i : ℕ) {r : ℝ≥0} (hr : 0 < r)
    (hc : ripsComponentCount X r ≤ i + 1) : ripsPositiveDeathTime X i ≤ r :=
  csInf_le ⟨0, fun _ _ => zero_le⟩ ⟨hr, hc⟩

/-- At every scale strictly after an ordered death time, at most the corresponding
number of components remain. -/
theorem ripsComponentCount_le_of_ripsPositiveDeathTime_lt [Nonempty X]
    (hX : TotallyBounded (univ : Set X)) (i : ℕ) {r : ℝ≥0} (hr : ripsPositiveDeathTime X i < r) :
    ripsComponentCount X r ≤ i + 1 := by
  obtain ⟨s, hs, hsr⟩ := exists_lt_of_csInf_lt (ripsPositiveDeathTime_set_nonempty X hX i) hr
  let := finite_ripsComponents_of_totallyBounded X hX hs.1
  exact (ripsComponentCount_le_of_le X hsr.le).trans hs.2

/-- The positive-scale thresholds agree with the finite-space death times. -/
theorem ripsPositiveDeathTime_eq_ripsDeathTime [Finite X] [Nonempty X] (i : ℕ) :
    ripsPositiveDeathTime X i = ripsDeathTime X i := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    have hr : ripsDeathTime X i ≤ ripsDeathTime X i + ε := le_add_of_nonneg_right zero_le
    exact ripsPositiveDeathTime_le X i (by positivity)
      ((ripsDeathTime_le_iff X i _).mp hr)
  · have hX : TotallyBounded (univ : Set X) := Set.finite_univ.totallyBounded
    apply le_csInf (ripsPositiveDeathTime_set_nonempty X hX i)
    intro r hr
    exact (ripsDeathTime_le_iff X i r).mpr hr.2


/-- Positive-scale component counts of a totally bounded space are constant on a sufficiently
small punctured right neighborhood of each positive scale. -/
theorem exists_ripsComponentCount_rightPlateau_of_totallyBounded
    (hX : TotallyBounded (univ : Set X)) {r : ℝ≥0} (hr : 0 < r) :
    ∃ s, r < s ∧ ∀ t, r < t → t ≤ s → ripsComponentCount X t = ripsComponentCount X s := by
  classical
  let C := (Finset.range (ripsComponentCount X r + 1)).filter
    fun m => ∃ s : ℝ≥0, r < s ∧ ripsComponentCount X s = m
  let := finite_ripsComponents_of_totallyBounded X hX hr
  have hC (t : ℝ≥0) (ht : r < t) : ripsComponentCount X t ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (ripsComponentCount_le_of_le X ht.le)), t, ht, rfl⟩
  obtain ⟨n, hn⟩ : C.Nonempty := ⟨_, hC (r + 1) (by simp)⟩
  let m := C.max' ⟨n, hn⟩
  obtain ⟨s, hs, hms⟩ := (Finset.mem_filter.mp (Finset.max'_mem C ⟨n, hn⟩)).2
  refine ⟨s, hs, fun t ht hts => ?_⟩
  let := finite_ripsComponents_of_totallyBounded X hX (hr.trans ht)
  refine le_antisymm ?_ (ripsComponentCount_le_of_le X hts)
  rw [hms]
  exact Finset.le_max' C _ (hC t ht)

private theorem ripsPositiveDeathTime_le_iff_of_rightPlateau [Nonempty X]
    (hX : TotallyBounded (univ : Set X)) (i : ℕ) {r s : ℝ≥0} (hrs : r < s)
    (hplateau : ∀ t, r < t → t ≤ s → ripsComponentCount X t = ripsComponentCount X s) :
    ripsPositiveDeathTime X i ≤ r ↔ ripsComponentCount X s ≤ i + 1 := by
  refine ⟨fun h => ripsComponentCount_le_of_ripsPositiveDeathTime_lt X hX i (h.trans_lt hrs), ?_⟩
  intro hc
  apply le_of_forall_pos_le_add
  intro ε hε
  let t := min s (r + ε)
  have ht : r < t := lt_min hrs (lt_add_of_pos_right _ hε)
  have hts : t ≤ s := min_le_left _ _
  exact (ripsPositiveDeathTime_le X i (zero_le.trans_lt ht) ((hplateau t ht hts).trans_le hc)).trans
    (min_le_right _ _)

section CompactThresholds

private def ripsVertexComponent (r : ℝ≥0) (x : X) : RipsComponents X r := Quot.mk _ x

private theorem ripsVertexComponent_locallyConstant {r : ℝ≥0} (hr : 0 < r) :
    IsLocallyConstant (ripsVertexComponent X r) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [Metric.ball_mem_nhds x (NNReal.coe_pos.mpr hr)] with y hy
  exact Quot.sound ((pair_mem_rips_iff X).2 (mem_ball.mp hy).le)

/-- On a compact metric space the positive-radius component count is constant
on a right neighborhood. Distinct components are separated by a minimum
distance strictly larger than the given radius. -/
theorem exists_lt_ripsComponentCount_eq_of_compact [CompactSpace X]
    {r : ℝ≥0} (hr : 0 < r) : ∃ s, r < s ∧ ripsComponentCount X s = ripsComponentCount X r := by
  let q := ripsVertexComponent X r
  let W : Set (X × X) := {p | q p.1 ≠ q p.2}
  have hq := ripsVertexComponent_locallyConstant X hr
  have hClosed : IsClosed W := by
    have h := (hq.comp_continuous continuous_fst).comp₂ (hq.comp_continuous continuous_snd) (· ≠ ·)
    simpa [W, q] using h.isClosed_fiber True
  suffices h : ∃ s, r < s ∧ ∀ x y, nndist x y ≤ s → q x = q y by
    obtain ⟨s, hrs, hs⟩ := h
    let f : RipsComponents X s → RipsComponents X r :=
      Quot.lift q (fun x y h => hs x y ((pair_mem_rips_iff X).1 h))
    let g : RipsComponents X r → RipsComponents X s :=
      Quot.lift (Quot.mk _) (fun _ _ h =>
        Quot.sound ((pair_mem_rips_iff X).2 (((pair_mem_rips_iff X).1 h).trans hrs.le)))
    let e : RipsComponents X s ≃ RipsComponents X r :=
      { toFun := f
        invFun := g
        left_inv := fun a => by obtain ⟨x, rfl⟩ := Quot.exists_rep a; rfl
        right_inv := fun a => by obtain ⟨x, rfl⟩ := Quot.exists_rep a; rfl }
    exact ⟨s, hrs, Nat.card_congr e⟩
  by_cases hW : W.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hClosed.isCompact.exists_isMinOn hW
      (continuous_nndist (α := X)).continuousOn
    have hpr : r < nndist p.1 p.2 := by
      refine lt_of_not_ge (fun hle => hp ?_)
      exact Quot.sound ((pair_mem_rips_iff X).2 hle)
    obtain ⟨s, hrs, hsp⟩ := exists_between hpr
    exact ⟨s, hrs, fun x y hxy => by
      by_contra hne
      exact (not_le_of_gt hsp) ((hmin (show (x, y) ∈ W from hne)).trans hxy)⟩
  · refine ⟨r + 1, by simp, fun x y _ => ?_⟩
    by_contra hne
    exact hW ⟨(x, y), hne⟩

/-- For compact spaces the closed-scale threshold is attained at each positive death time. -/
theorem ripsPositiveDeathTime_le_iff_of_compact [CompactSpace X] [Nonempty X]
    (i : ℕ) {r : ℝ≥0} (hr : 0 < r) :
    ripsPositiveDeathTime X i ≤ r ↔ ripsComponentCount X r ≤ i + 1 := by
  refine ⟨fun hd => ?_, ripsPositiveDeathTime_le X i hr⟩
  obtain ⟨s, hrs, hs⟩ := exists_lt_ripsComponentCount_eq_of_compact X hr
  rw [← hs]
  exact ripsComponentCount_le_of_ripsPositiveDeathTime_lt X isCompact_univ.totallyBounded i
    (hd.trans_lt hrs)

end CompactThresholds

/-- The degree-zero labels consist of the essential interval and one label for each
positive finite death time. -/
abbrev RipsPositiveDeathLabels := Option {i : ℕ // 0 < ripsPositiveDeathTime X i}

/-- All degree-zero intervals have birth time zero. -/
def ripsPositiveDeathBar : RipsPositiveDeathLabels X → PersistenceBar
  | none => ⟨0, ⊤, ENNReal.coe_lt_top⟩
  | some i => ⟨0, ripsPositiveDeathTime X i.1,
      ENNReal.coe_lt_coe.mpr i.2⟩

private theorem ripsPositiveDeathBar_birth (a : RipsPositiveDeathLabels X) :
    (ripsPositiveDeathBar X a).birth = 0 := by cases a <;> rfl

private theorem ripsPositiveDeathBar_alive_card (r : ℝ≥0) {n : ℕ} (hn : 0 < n)
    (h : ∀ i, ripsPositiveDeathTime X i ≤ r ↔ n ≤ i + 1) :
    Nat.card (BarAliveIndex (ripsPositiveDeathBar X) r) = n := by
  have hindex (i : ℕ) : r < ripsPositiveDeathTime X i ↔ i < n - 1 := by
    rw [← not_le, h, not_le]
    omega
  have hsome (i : {i : ℕ // 0 < ripsPositiveDeathTime X i}) :
      (ripsPositiveDeathBar X (some i)).Alive r ↔ r < ripsPositiveDeathTime X i.1 := by
    simp [PersistenceBar.Alive, ripsPositiveDeathBar]
  let e : BarAliveIndex (ripsPositiveDeathBar X) r ≃ Option (Fin (n - 1)) :=
    { toFun := fun
        | ⟨none, _⟩ => none
        | ⟨some i, hi⟩ => some ⟨i.1, (hindex i.1).1 ((hsome i).1 hi)⟩
      invFun := fun
        | none => ⟨none, zero_le, ENNReal.coe_lt_top⟩
        | some j =>
          have hj : r < ripsPositiveDeathTime X j.1 := (hindex j.1).2 j.2
          let i : {i : ℕ // 0 < ripsPositiveDeathTime X i} := ⟨j.1, zero_le.trans_lt hj⟩
          ⟨some i, (hsome i).2 hj⟩
      left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
      right_inv := by intro b; cases b <;> rfl }
  rw [Nat.card_congr e, Finite.card_option, Nat.card_fin]
  omega

/-- For a compact space the bars alive at a positive radius count the zeroth homology
of the closed Rips thickening at that radius. -/
theorem ripsPositiveDeathBar_alive_card_eq_bettiNumber_of_compact [CompactSpace X] [Nonempty X]
    (k : Type u) [Field k] {r : ℝ≥0} (hr : 0 < r) :
    Nat.card (BarAliveIndex (ripsPositiveDeathBar X) r) =
      TauCeti.bettiNumber k (ComplexThickening (vietorisRipsLe X (r : ℝ))) 0 := by
  let := finite_ripsComponents_of_totallyBounded X isCompact_univ.totallyBounded hr
  let : Nonempty (RipsComponents X r) := ⟨Quot.mk _ (Classical.arbitrary X)⟩
  rw [← ripsComponentCount_eq_bettiNumber_of_pos X k hr]
  exact ripsPositiveDeathBar_alive_card X r Nat.card_pos
    (fun i => ripsPositiveDeathTime_le_iff_of_compact X i hr)

/-- For a totally bounded space the bars alive at a positive radius count the zeroth
homology at all sufficiently close scales to its right. -/
theorem exists_ripsPositiveDeathBar_alive_card_eq_bettiNumber_right
    [Nonempty X] (hX : TotallyBounded (univ : Set X)) (k : Type u) [Field k] {r : ℝ≥0}
    (hr : 0 < r) : ∃ s, r < s ∧ ∀ t, r < t → t ≤ s →
    Nat.card (BarAliveIndex (ripsPositiveDeathBar X) r) =
      TauCeti.bettiNumber k (ComplexThickening (vietorisRipsLe X (t : ℝ))) 0 := by
  obtain ⟨s, hs, hp⟩ := exists_ripsComponentCount_rightPlateau_of_totallyBounded X hX hr
  let := finite_ripsComponents_of_totallyBounded X hX (hr.trans hs)
  let : Nonempty (RipsComponents X s) := ⟨Quot.mk _ (Classical.arbitrary X)⟩
  refine ⟨s, hs, fun t ht hts => ?_⟩
  rw [← ripsComponentCount_eq_bettiNumber_of_pos X k (hr.trans ht), hp t ht hts]
  exact ripsPositiveDeathBar_alive_card X r Nat.card_pos
    (fun i => ripsPositiveDeathTime_le_iff_of_rightPlateau X hX i hs hp)

/-- In degree zero the rank of a structure map to a positive scale equals the
component count at the target scale. -/
theorem ripsDegreeZero_persistenceRank_eq_componentCount
    (k : Type u) [Field k] {r s : ℝ≥0} (hrs : r ≤ s) (hs : 0 < s) :
    persistenceRank (thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
      (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)) hrs =
      ripsComponentCount X s := by
  let F : ℝ≥0 ⥤ ModuleCat.{u} k := thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
    (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)
  have h : Function.Surjective (F.map (homOfLE hrs)).hom :=
    (ModuleCat.epi_iff_surjective _).mp (epi_ripsDegreeZero_map_general X k hrs)
  change Module.finrank k (LinearMap.range (F.map (homOfLE hrs)).hom) = _
  rw [LinearMap.range_eq_top.mpr h, finrank_top,
    ripsComponentCount_eq_bettiNumber_of_pos X k hs, TauCeti.bettiNumber_def]
  rfl

/-- Over a compact space, the ordered degree-zero bars recover every persistence rank
whose target scale is positive. -/
theorem ripsDegreeZero_persistenceRank_eq_alive_card_of_compact [CompactSpace X] [Nonempty X]
    (k : Type u) [Field k] {r s : ℝ≥0} (hrs : r ≤ s) (hs : 0 < s) :
    persistenceRank (thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
      (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)) hrs =
      Nat.card (BarAliveIndex (ripsPositiveDeathBar X) s) := by
  rw [ripsDegreeZero_persistenceRank_eq_componentCount X k hrs hs,
    ripsComponentCount_eq_bettiNumber_of_pos X k hs,
    ripsPositiveDeathBar_alive_card_eq_bettiNumber_of_compact X k hs]

/-- Over a totally bounded space, the ordered degree-zero bars recover the right limit
of the rank at every positive target scale. -/
theorem exists_ripsDegreeZero_persistenceRank_eq_alive_card_right [Nonempty X]
    (hX : TotallyBounded (univ : Set X)) (k : Type u) [Field k] {r : ℝ≥0} (hr : 0 < r) :
    ∃ s, r < s ∧ ∀ t, r < t → t ≤ s → ∀ (a : ℝ≥0) (hat : a ≤ t),
      persistenceRank (thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
        (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)) hat =
        Nat.card (BarAliveIndex (ripsPositiveDeathBar X) r) := by
  obtain ⟨s, hs, hp⟩ := exists_ripsPositiveDeathBar_alive_card_eq_bettiNumber_right X hX k hr
  refine ⟨s, hs, fun t hrt hts _ hat => ?_⟩
  rw [ripsDegreeZero_persistenceRank_eq_componentCount X k hat (hr.trans hrt),
    ripsComponentCount_eq_bettiNumber_of_pos X k (hr.trans hrt), hp t hrt hts]

variable {X} {Y : Type v} [MetricSpace Y] [Nonempty X] [Nonempty Y]

/-- The ordered death times of two totally bounded spaces differ by at most the
distortion of a correspondence. -/
theorem ripsPositiveDeathTime_bounds_of_edistortion_le
    (hX : TotallyBounded (univ : Set X)) (hY : TotallyBounded (univ : Set Y))
    {S : Set (X × Y)} (hS : IsCorrespondence S) {δ : ℝ≥0}
    (hδ : edistortion S ≤ (δ : ℝ≥0∞)) (i : ℕ) :
    ripsPositiveDeathTime X i ≤ ripsPositiveDeathTime Y i + δ ∧
      ripsPositiveDeathTime Y i ≤ ripsPositiveDeathTime X i + δ := by
  have hcount (r : ℝ≥0) (hr : 0 < r) :
      ripsComponentCount X (r + δ) ≤ ripsComponentCount Y r ∧
        ripsComponentCount Y (r + δ) ≤ ripsComponentCount X r := by
    let := finite_ripsComponents_of_totallyBounded X hX hr
    let := finite_ripsComponents_of_totallyBounded Y hY hr
    exact ripsComponentCount_le_of_edistortion_le_of_finiteComponents X hS hδ r
  constructor
  · apply le_of_forall_pos_le_add
    intro ε hε
    let r := ripsPositiveDeathTime Y i + ε
    have hr : 0 < r := by dsimp [r]; positivity
    have hy := ripsComponentCount_le_of_ripsPositiveDeathTime_lt Y hY i
      (show ripsPositiveDeathTime Y i < r from lt_add_of_pos_right _ hε)
    simpa only [r, add_right_comm _ ε δ] using
      ripsPositiveDeathTime_le X i (show 0 < r + δ by positivity) ((hcount r hr).1.trans hy)
  · apply le_of_forall_pos_le_add
    intro ε hε
    let r := ripsPositiveDeathTime X i + ε
    have hr : 0 < r := by dsimp [r]; positivity
    have hx := ripsComponentCount_le_of_ripsPositiveDeathTime_lt X hX i
      (show ripsPositiveDeathTime X i < r from lt_add_of_pos_right _ hε)
    simpa only [r, add_right_comm _ ε δ] using
      ripsPositiveDeathTime_le Y i (show 0 < r + δ by positivity) ((hcount r hr).2.trans hx)

private theorem ripsPositiveDeathIndex_injective (Z : Type*) [MetricSpace Z] :
    Function.Injective (fun i : RipsPositiveDeathLabels Z => i.map Subtype.val) := by
  intro a b h
  cases a <;> cases b <;> simp_all [Subtype.ext_iff]

/-- Pairing equal indices gives a bottleneck matching at the distortion of the correspondence. -/
theorem nonempty_ripsPositiveDeathMatching_of_edistortion_le
    (hX : TotallyBounded (univ : Set X)) (hY : TotallyBounded (univ : Set Y))
    {S : Set (X × Y)} (hS : IsCorrespondence S) {δ : ℝ≥0}
    (hδ : edistortion S ≤ (δ : ℝ≥0∞)) :
    Nonempty (PersistencePartialMatching (ripsPositiveDeathBar X) (ripsPositiveDeathBar Y) δ) := by
  have hd := ripsPositiveDeathTime_bounds_of_edistortion_le hX hY hS hδ
  refine ⟨{
    pairs := fun a b => a.map Subtype.val = b.map Subtype.val
    leftUnique := fun h h' => ripsPositiveDeathIndex_injective X (h.trans h'.symm)
    rightUnique := fun h h' => ripsPositiveDeathIndex_injective Y (h.symm.trans h')
    birthBounds := fun {a b} _ => by simp only [ripsPositiveDeathBar_birth, zero_add, zero_le, and_self]
    deathBounds := ?_
    leftDiagonal := ?_
    rightDiagonal := ?_ }⟩
  · intro a b hab
    cases a with
    | none =>
      cases b with
      | none => simp [ripsPositiveDeathBar]
      | some j => simp at hab
    | some i =>
      cases b with
      | none => simp at hab
      | some j =>
        have hij : i.1 = j.1 := Option.some.inj hab
        change (↑(ripsPositiveDeathTime X i.1) : ℝ≥0∞) ≤ ↑(ripsPositiveDeathTime Y j.1) + ↑δ ∧
          (↑(ripsPositiveDeathTime Y j.1) : ℝ≥0∞) ≤ ↑(ripsPositiveDeathTime X i.1) + ↑δ
        simpa only [hij, ← ENNReal.coe_add, ENNReal.coe_le_coe] using hd i.1
  · intro a ha
    cases a with
    | none => exact (ha ⟨none, rfl⟩).elim
    | some i =>
      have hz : ripsPositiveDeathTime Y i.1 = 0 :=
        le_antisymm (le_of_not_gt (fun hp => ha ⟨some ⟨i.1, hp⟩, rfl⟩)) zero_le
      have hi := (hd i.1).1
      rw [hz, zero_add] at hi
      simpa [ripsPositiveDeathBar, ← ENNReal.coe_add] using hi.trans (le_add_of_nonneg_right (show 0 ≤ δ from zero_le))
  · intro b hb
    cases b with
    | none => exact (hb ⟨none, rfl⟩).elim
    | some i =>
      have hz : ripsPositiveDeathTime X i.1 = 0 :=
        le_antisymm (le_of_not_gt (fun hp => hb ⟨some ⟨i.1, hp⟩, rfl⟩)) zero_le
      have hi := (hd i.1).2
      rw [hz, zero_add] at hi
      simpa [ripsPositiveDeathBar, ← ENNReal.coe_add] using hi.trans (le_add_of_nonneg_right (show 0 ≤ δ from zero_le))

/-- The bottleneck distance between positive-scale degree-zero Rips diagrams of
nonempty totally bounded metric spaces is at most twice their correspondence
Gromov–Hausdorff distance. -/
theorem corollary_6_13_degreeZero_totallyBounded
    (hX : TotallyBounded (univ : Set X)) (hY : TotallyBounded (univ : Set Y)) :
    persistenceBottleneckDistance (ripsPositiveDeathBar X) (ripsPositiveDeathBar Y) ≤
      2 * correspondenceEGHDist X Y := by
  by_contra! h
  obtain ⟨a, ha, ha'⟩ := exists_between h
  have ha₀ : a ≠ ⊤ := ha'.ne_top
  have hδ : 2 * correspondenceEGHDist X Y < (a.toNNReal : ℝ≥0∞) := by
    rwa [ENNReal.coe_toNNReal ha₀]
  have hinf : (⨅ (S : Set (X × Y)) (_ : IsCorrespondence S), edistortion S) <
      (a.toNNReal : ℝ≥0∞) := by
    rwa [correspondenceEGHDist_def, mul_comm,
      ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top] at hδ
  rw [iInf_lt_iff] at hinf
  obtain ⟨S, hS⟩ := hinf
  rw [iInf_lt_iff] at hS
  obtain ⟨hc, hd⟩ := hS
  obtain ⟨m⟩ := nonempty_ripsPositiveDeathMatching_of_edistortion_le hX hY hc hd.le
  exact (not_le_of_gt ha') ((persistenceBottleneckDistance_le_of_matching m).trans
    (ENNReal.coe_toNNReal ha₀).le)

/-- The closed Rips degree-zero bottleneck bound for compact metric spaces in the ordinary
Gromov–Hausdorff distance. -/
theorem corollary_6_13_degreeZero_compact [CompactSpace X] [CompactSpace Y] :
    persistenceBottleneckDistance (ripsPositiveDeathBar X) (ripsPositiveDeathBar Y) ≤
      ENNReal.ofReal (2 * ghDist X Y) := by
  simpa only [correspondenceEGHDist_eq_ofReal_ghDist, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat] using
    corollary_6_13_degreeZero_totallyBounded (X := X) (Y := Y)
      isCompact_univ.totallyBounded isCompact_univ.totallyBounded

end MetricReconstruction
