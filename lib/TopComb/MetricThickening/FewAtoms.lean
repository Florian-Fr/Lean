module

public import TopComb.MetricThickening.Metric
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# Laws with a bounded number of atoms form compact sets

For a compact metric space `X`, the laws of the metric thickening `VR^m(X; δ)` whose support has
at most `N` points form a relatively compact set: every closed set of such laws is compact
(`MetricThickening.isCompact_of_isClosed_of_card_support_le`). Such a law is `Σ_i w_i δ_{y_i}`
for points `y : Fin m → X`, `m ≤ N`, and weights `w` in the standard simplex
(`FiniteProbability.simplexLaw`), and this parametrization is Lipschitz on a compact set of
parameters (`MetricThickening.continuous_simplexLawThick`).

From the formalization of arXiv:1907.06276 (`papers/1907.06276`), where it gives the
compactness of the image of the boundary of the orbitope `B_4` in `VR^m(S¹; r)`: each of those
laws has at most five atoms.
-/

noncomputable section

namespace TopComb.FiniteProbability

open Set Finset

variable {X : Type*}

/-- The standard simplex of weight vectors `w : Fin m → ℝ`, `w_i ≥ 0`, `Σ_i w_i = 1`. -/
def simplexWeights (m : ℕ) : Set (Fin m → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

theorem isCompact_simplexWeights (m : ℕ) : IsCompact (simplexWeights m) := by
  refine (isCompact_Icc (a := (0 : Fin m → ℝ)) (b := 1)).of_isClosed_subset ?_ fun w hw =>
    ⟨hw.1, fun i => ?_⟩
  · rw [simplexWeights, Set.ofPred_and]
    refine IsClosed.inter ?_ (isClosed_eq (continuous_finsetSum Finset.univ fun i _ =>
      (continuous_apply i : Continuous fun w : Fin m → ℝ => w i)) continuous_const)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  · rw [Pi.one_apply, ← hw.2]
    exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)

/-- The law `Σ_i w_i δ_{y_i}` for points `y : Fin m → X` and weights `w` in the standard
simplex. -/
def simplexLaw {m : ℕ} (y : Fin m → X) (w : Fin m → ℝ) (hw : w ∈ simplexWeights m) :
    FiniteProbability X :=
  FiniteProbability.map y ⟨⟨Finsupp.equivFunOnFinite.symm w, fun i => hw.1 i, by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact hw.2⟩⟩

theorem weights_simplexLaw {m : ℕ} (y : Fin m → X) (w : Fin m → ℝ)
    (hw : w ∈ simplexWeights m) :
    (simplexLaw y w hw).weights = (Finsupp.equivFunOnFinite.symm w).mapDomain y := rfl

theorem support_simplexLaw_subset {m : ℕ} (y : Fin m → X) (w : Fin m → ℝ)
    (hw : w ∈ simplexWeights m) {x : X} (hx : x ∈ (simplexLaw y w hw).weights.support) :
    ∃ i, y i = x := by
  classical
  rw [weights_simplexLaw] at hx
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
  exact ⟨i, hi⟩

/-- Moving the atoms: `W₁(Σ w_i δ_{y_i}, Σ w_i δ_{y'_i}) ≤ Σ_i w_i d(y_i, y'_i)`. -/
theorem dist_simplexLaw_points_le [MetricSpace X] {m : ℕ} (y y' : Fin m → X) (w : Fin m → ℝ)
    (hw : w ∈ simplexWeights m) :
    dist (simplexLaw y w hw) (simplexLaw y' w hw) ≤ ∑ i, w i * dist (y i) (y' i) := by
  classical
  set P : FiniteProbability (Fin m) := ⟨⟨Finsupp.equivFunOnFinite.symm w, fun i => hw.1 i, by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact hw.2⟩⟩
  refine (FiniteProbability.dist_le_cost ((FiniteProbability.Coupling.diag P).map y y')).trans
    (le_of_eq ?_)
  simp only [FiniteProbability.Coupling.cost, FiniteProbability.Coupling.map,
    FiniteProbability.Coupling.diag]
  rw [← Finsupp.mapDomain_comp, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  rw [Finsupp.sum_fintype _ _ (by simp)]
  rfl

/-- `Σ_{x ∈ s} |(Σ_i v_i δ_{y_i})(x)| ≤ Σ_i |v_i|`. -/
theorem sum_abs_mapDomain_le {m : ℕ} (y : Fin m → X) (v : Fin m → ℝ) (s : Finset X) :
    ∑ x ∈ s, |(Finsupp.equivFunOnFinite.symm v).mapDomain y x| ≤ ∑ i, |v i| := by
  classical
  have hv : (Finsupp.equivFunOnFinite.symm v).mapDomain y =
      ∑ i, Finsupp.single (y i) (v i) := by
    conv_lhs => rw [← Finsupp.sum_single (Finsupp.equivFunOnFinite.symm v)]
    rw [Finsupp.mapDomain_sum, Finsupp.sum_fintype _ _ (by simp)]
    simp [Finsupp.mapDomain_single]
  calc ∑ x ∈ s, |(Finsupp.equivFunOnFinite.symm v).mapDomain y x|
      ≤ ∑ x ∈ s, ∑ i, |Finsupp.single (y i) (v i) x| := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [hv]
        rw [Finset.sum_apply']
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ x ∈ s, |Finsupp.single (y i) (v i) x| := Finset.sum_comm
    _ ≤ ∑ i, |v i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hs : y i ∈ s
        · rw [Finset.sum_eq_single (y i) (fun x _ hx => by
            rw [Finsupp.single_eq_of_ne hx, abs_zero]) (fun h => absurd hs h)]
          simp
        · rw [Finset.sum_eq_zero fun x hx => by
            rw [Finsupp.single_eq_of_ne (by rintro rfl; exact hs hx), abs_zero]]
          exact abs_nonneg _

/-- Moving the weights: `W₁(Σ w_i δ_{y_i}, Σ w'_i δ_{y_i}) ≤ D Σ_i |w_i − w'_i|` when all
distances of `X` are at most `D`. -/
theorem dist_simplexLaw_weights_le [MetricSpace X] {m : ℕ} (y : Fin m → X) (w w' : Fin m → ℝ)
    (hw : w ∈ simplexWeights m) (hw' : w' ∈ simplexWeights m) {D : ℝ}
    (hD : ∀ a b : X, dist a b ≤ D) (hD0 : 0 ≤ D) :
    dist (simplexLaw y w hw) (simplexLaw y w' hw') ≤ D * ∑ i, |w i - w' i| := by
  classical
  set s : Finset X := Finset.univ.image y
  have hsub (v : Fin m → ℝ) (hv : v ∈ simplexWeights m) :
      (simplexLaw y v hv).weights.support ⊆ s := fun x hx => by
    obtain ⟨i, rfl⟩ := support_simplexLaw_subset y v hv hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine (FiniteProbability.wasserstein1_le_mul_sum_abs _ _ (fun a _ b _ => hD a b)
    (hsub w hw) (hsub w' hw')).trans (mul_le_mul_of_nonneg_left ?_ hD0)
  have h := sum_abs_mapDomain_le y (w - w') s
  simp only [Pi.sub_apply] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [weights_simplexLaw, weights_simplexLaw, ← Finsupp.sub_apply, ← Finsupp.mapDomain_sub]
  congr 3
  ext i
  simp

end TopComb.FiniteProbability

namespace TopComb.MetricThickening

open Set Finset FiniteProbability

variable {X : Type*}

/-- The parameters `(y, w)` of laws `Σ_i w_i δ_{y_i}` of `VR^m(X; δ)` with `m` atoms. -/
def simplexLawParams (X : Type*) [MetricSpace X] (δ : ℝ) (m : ℕ) :
    Set ((Fin m → X) × (Fin m → ℝ)) :=
  {p | p.2 ∈ simplexWeights m ∧ ∀ i j, dist (p.1 i) (p.1 j) ≤ δ}

theorem isCompact_simplexLawParams [MetricSpace X] [CompactSpace X] (δ : ℝ) (m : ℕ) :
    IsCompact (simplexLawParams X δ m) := by
  refine (isCompact_univ.prod (isCompact_simplexWeights m)).of_isClosed_subset ?_
    fun p hp => ⟨Set.mem_univ _, hp.1⟩
  have hfst : Continuous fun p : (Fin m → X) × (Fin m → ℝ) => p.1 := continuous_fst
  have hsnd : Continuous fun p : (Fin m → X) × (Fin m → ℝ) => p.2 := continuous_snd
  rw [simplexLawParams, Set.ofPred_and]
  refine ((isCompact_simplexWeights m).isClosed.preimage hsnd).inter ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_le (((continuous_apply i).comp hfst).dist ((continuous_apply j).comp hfst))
      continuous_const

/-- The law `Σ_i w_i δ_{y_i}` of `VR^m(X; δ)` for parameters in `simplexLawParams X δ m`. -/
def simplexLawThick [MetricSpace X] {δ : ℝ} {m : ℕ} (p : simplexLawParams X δ m) :
    MetricThickening X δ where
  toFiniteProbability := simplexLaw p.1.1 p.1.2 p.2.1
  dist_le x hx x' hx' := by
    obtain ⟨i, rfl⟩ := support_simplexLaw_subset _ _ _ hx
    obtain ⟨j, rfl⟩ := support_simplexLaw_subset _ _ _ hx'
    exact p.2.2 i j

theorem continuous_simplexLawThick [MetricSpace X] [CompactSpace X] (δ : ℝ) (m : ℕ) :
    Continuous (simplexLawThick (X := X) (δ := δ) (m := m)) := by
  set D := Metric.diam (Set.univ : Set X)
  have hD (a b : X) : dist a b ≤ D :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ a) (Set.mem_univ b)
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (m * (1 + D))) fun p q => ?_).continuous
  rw [Real.coe_toNNReal _ (by positivity)]
  have hy (i : Fin m) : dist (p.1.1 i) (q.1.1 i) ≤ dist p q :=
    (dist_le_pi_dist p.1.1 q.1.1 i).trans ((le_max_left _ _).trans_eq (Prod.dist_eq ..).symm)
  have hw (i : Fin m) : |p.1.2 i - q.1.2 i| ≤ dist p q := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist p.1.2 q.1.2 i).trans ((le_max_right _ _).trans_eq (Prod.dist_eq ..).symm)
  have hw1 (i : Fin m) : p.1.2 i ≤ 1 := by
    rw [← p.2.1.2]
    exact Finset.single_le_sum (fun j _ => p.2.1.1 j) (Finset.mem_univ i)
  calc dist (simplexLawThick p) (simplexLawThick q)
      = dist (simplexLaw p.1.1 p.1.2 p.2.1) (simplexLaw q.1.1 q.1.2 q.2.1) := rfl
    _ ≤ dist (simplexLaw p.1.1 p.1.2 p.2.1) (simplexLaw q.1.1 p.1.2 p.2.1) +
        dist (simplexLaw q.1.1 p.1.2 p.2.1) (simplexLaw q.1.1 q.1.2 q.2.1) := dist_triangle _ _ _
    _ ≤ ∑ i, p.1.2 i * dist (p.1.1 i) (q.1.1 i) + D * ∑ i, |p.1.2 i - q.1.2 i| :=
        add_le_add (dist_simplexLaw_points_le _ _ _ _)
          (dist_simplexLaw_weights_le _ _ _ _ _ hD hD0)
    _ ≤ ∑ _i : Fin m, dist p q + D * ∑ _i : Fin m, dist p q := by
        gcongr with i _ i _
        · exact (mul_le_of_le_one_left dist_nonneg (hw1 i)).trans (hy i)
        · exact hw i
    _ = m * (1 + D) * dist p q := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- A law of `VR^m(X; δ)` whose support has `m` points is `Σ_i w_i δ_{y_i}` for parameters in
`simplexLawParams X δ m`. -/
theorem mem_range_simplexLawThick [MetricSpace X] {δ : ℝ} (μ : MetricThickening X δ) :
    μ ∈ Set.range (simplexLawThick (X := X) (δ := δ) (m := μ.weights.support.card)) := by
  classical
  set s := μ.weights.support
  let e : Fin s.card ≃ s := s.equivFin.symm
  let y : Fin s.card → X := fun i => (e i : X)
  let w : Fin s.card → ℝ := fun i => μ.weights (y i)
  have hy : Function.Injective y := fun i j h => e.injective (Subtype.ext h)
  have hw : w ∈ simplexWeights s.card := by
    refine ⟨fun i => μ.nonneg _, ?_⟩
    have htot := μ.total
    rw [Finsupp.sum, ← Finset.sum_coe_sort s] at htot
    rw [← htot]
    exact e.sum_comp (fun x => μ.weights x)
  refine ⟨⟨(y, w), hw, fun i j => μ.dist_le _ (e i).2 _ (e j).2⟩, ?_⟩
  apply MetricThickening.ext
  change (Finsupp.equivFunOnFinite.symm w).mapDomain y = μ.weights
  ext x
  by_cases hx : x ∈ s
  · obtain ⟨i, hi⟩ : ∃ i, y i = x := ⟨e.symm ⟨x, hx⟩, by simp [y]⟩
    rw [← hi, Finsupp.mapDomain_apply_of_injective hy]
    rfl
  · rw [Finsupp.mapDomain_of_notMem_range, Finsupp.notMem_support_iff.1 hx]
    rintro ⟨i, rfl⟩
    exact hx (e i).2

/-- For a compact metric space `X`, a closed set of laws of `VR^m(X; δ)` with at most `N` atoms
each is compact. -/
theorem isCompact_of_isClosed_of_card_support_le [MetricSpace X] [CompactSpace X] {δ : ℝ}
    {S : Set (MetricThickening X δ)} (hS : IsClosed S) (N : ℕ)
    (hN : ∀ μ ∈ S, μ.weights.support.card ≤ N) : IsCompact S := by
  have hK : IsCompact (⋃ m ∈ Finset.range (N + 1),
      Set.range (simplexLawThick (X := X) (δ := δ) (m := m))) :=
    (Finset.range (N + 1)).isCompact_biUnion fun m _ => by
      have := isCompact_iff_compactSpace.1 (isCompact_simplexLawParams (X := X) δ m)
      exact isCompact_range (continuous_simplexLawThick δ m)
  refine hK.of_isClosed_subset hS fun μ hμ => ?_
  exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (hN μ hμ))))
    (mem_range_simplexLawThick μ)

end TopComb.MetricThickening
