module

public import AdmissiblePrescribable.Obstruction.ChartMap
public import AdmissiblePrescribable.PLTop.Star
public import PaperLib.Analysis.BrouwerDegree.Basic

@[expose] public section

/-!
# `φ_f(σ)` is a Brouwer degree

Let `f` be in general position (`IsGP K dd f`, `r = m + 1` factors) and let `σ` be a top cell
(`prodDim σ = md`). The open cell `relint σ₀ × ⋯ × relint σ_m` is the image under `chart σ hE`
of the bounded open set `cellDom σ hE ⊆ ℝ^{md}`. On its boundary, `tgt f ∘ chart` has no zeros,
because these would be coincidences on a cell of smaller dimension. Its zeros inside are the
coincidences of `σ`. There `f` is affine and the Jacobian determinant is the intersection
determinant (`det_interMatrix`). Hence (`brouwerDegree_eq_interNum`)

`deg(tgt f ∘ chart σ, cellDom σ, 0) = interNum f σ = φ_f(σ)`.
-/

noncomputable section

open Finset Matrix Filter Topology TauCeti

namespace AdmissiblePrescribable

namespace Obstruction

variable {N m d : ℕ}

/-! ### Chart coordinates -/

theorem chart_apply_edge (σ : Fin (m + 1) → Finset (Fin (N + 1))) {k : ℕ} (hE : #(edgeSet σ) = k)
    (s : Fin k → ℝ) (i : Fin (m + 1)) (v : ↥((σ i).erase (minV (σ i)))) :
    chart σ hE s i v = s (edgeEquiv σ hE ⟨i, v⟩) := by
  have hv : (v : Fin (N + 1)) ≠ minV (σ i) := ne_of_mem_erase v.2
  simp only [chart, disp, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, vertVec_apply_fin, hv, ite_false, zero_add, sub_zero, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_eq_single v]
  · simp
  · intro v' hv'
    have : (v : Fin (N + 1)) ≠ v' := fun h => hv' (Subtype.ext h).symm
    simp [this]

theorem chart_injective (σ : Fin (m + 1) → Finset (Fin (N + 1))) {k : ℕ} (hE : #(edgeSet σ) = k) :
    Function.Injective (chart σ hE) := by
  intro s s' h
  funext q
  obtain ⟨⟨i, v⟩, rfl⟩ := (edgeEquiv σ hE).surjective q
  rw [← chart_apply_edge σ hE s i v, ← chart_apply_edge σ hE s' i v, h]

/-- The chart coordinates of a tuple of points. -/
def unchart (σ : Fin (m + 1) → Finset (Fin (N + 1))) {k : ℕ} (hE : #(edgeSet σ) = k)
    (y : Fin (m + 1) → Fin (N + 1) → ℝ) : Fin k → ℝ :=
  fun q => y ((edgeEquiv σ hE).symm q).1 ((edgeEquiv σ hE).symm q).2

theorem chart_unchart (σ : Fin (m + 1) → Finset (Fin (N + 1))) {k : ℕ} (hE : #(edgeSet σ) = k)
    (hmin : ∀ i, minV (σ i) ∈ σ i) {y : Fin (m + 1) → Fin (N + 1) → ℝ}
    (hy : ∀ i, y i ∈ face (σ i)) : chart σ hE (unchart σ hE y) = y := by
  funext i
  have hother : ∀ w ≠ minV (σ i), chart σ hE (unchart σ hE y) i w = y i w := by
    intro w hw
    by_cases hwσ : w ∈ σ i
    · have := chart_apply_edge σ hE (unchart σ hE y) i ⟨w, mem_erase.2 ⟨hw, hwσ⟩⟩
      rw [this, unchart, Equiv.symm_apply_apply]
    · rw [chart_apply_of_notMem σ hE _ (hmin i) hwσ]
      by_contra h
      exact hwσ ((hy i).2 (by simp [supp, Ne.symm h]))
  funext w
  by_cases hw : w = minV (σ i)
  · have h1 := sum_chart σ hE (unchart σ hE y) i
    have h2 := (hy i).1.2
    rw [← add_sum_erase _ _ (mem_univ w)] at h1 h2
    have h3 : ∑ w' ∈ univ.erase w, chart σ hE (unchart σ hE y) i w' = ∑ w' ∈ univ.erase w, y i w' :=
      sum_congr rfl fun w' hw' => hother w' (hw ▸ ne_of_mem_erase hw')
    linarith
  · exact hother w hw

/-! ### The domain -/

/-- The chart domain of the open cell `relint σ₀ × ⋯ × relint σ_m`. -/
def cellDom (σ : Fin (m + 1) → Finset (Fin (N + 1))) {k : ℕ} (hE : #(edgeSet σ) = k) :
    Set (Fin k → ℝ) :=
  {s | ∀ i, chart σ hE s i ∈ openFace (σ i)}

theorem mem_cellDom_iff (σ : Fin (m + 1) → Finset (Fin (N + 1))) {k : ℕ} (hE : #(edgeSet σ) = k)
    (hmin : ∀ i, minV (σ i) ∈ σ i) (s : Fin k → ℝ) :
    s ∈ cellDom σ hE ↔ ∀ i, ∀ w ∈ σ i, 0 < chart σ hE s i w := by
  constructor
  · intro hs i w hw
    obtain ⟨⟨h0, _⟩, hsupp⟩ := hs i
    have : w ∈ supp (chart σ hE s i) := hsupp ▸ hw
    simp only [supp, mem_filter, mem_univ, true_and] at this
    exact lt_of_le_of_ne (h0 w) (Ne.symm this)
  · intro hs i
    refine ⟨⟨fun w => ?_, sum_chart σ hE s i⟩, ?_⟩
    · by_cases hw : w ∈ σ i
      · exact (hs i w hw).le
      · exact (chart_apply_of_notMem σ hE s (hmin i) hw).ge
    · ext w
      simp only [supp, mem_filter, mem_univ, true_and]
      constructor
      · intro h
        by_contra hw
        exact h (chart_apply_of_notMem σ hE s (hmin i) hw)
      · intro hw
        exact (hs i w hw).ne'

theorem isOpen_cellDom (σ : Fin (m + 1) → Finset (Fin (N + 1))) {k : ℕ} (hE : #(edgeSet σ) = k)
    (hmin : ∀ i, minV (σ i) ∈ σ i) : IsOpen (cellDom σ hE) := by
  have : cellDom σ hE = ⋂ i, ⋂ w ∈ σ i, {s | 0 < chart σ hE s i w} := by
    ext s
    simp only [mem_cellDom_iff σ hE hmin, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_biInter_finset fun w _ => ?_
  exact isOpen_lt continuous_const ((continuous_apply w).comp (continuous_chart σ hE i))

theorem isBounded_cellDom (σ : Fin (m + 1) → Finset (Fin (N + 1))) {k : ℕ} (hE : #(edgeSet σ) = k) :
    Bornology.IsBounded (cellDom σ hE) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun s hs => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun q => ?_
  obtain ⟨⟨i, v⟩, rfl⟩ := (edgeEquiv σ hE).surjective q
  rw [← chart_apply_edge σ hE s i v, Real.norm_eq_abs]
  obtain ⟨⟨h0, h1⟩, _⟩ := hs i
  rw [abs_of_nonneg (h0 _), ← h1]
  exact single_le_sum (fun w _ => h0 w) (mem_univ _)

theorem closure_cellDom_subset (σ : Fin (m + 1) → Finset (Fin (N + 1)))
    {k : ℕ} (hE : #(edgeSet σ) = k) (hmin : ∀ i, minV (σ i) ∈ σ i) :
    closure (cellDom σ hE) ⊆ {s | ∀ i, chart σ hE s i ∈ face (σ i)} := by
  have hC : IsClosed {s : Fin k → ℝ | ∀ i, ∀ w, 0 ≤ chart σ hE s i w} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun w =>
      isClosed_le continuous_const ((continuous_apply w).comp (continuous_chart σ hE i))
  intro s hs
  have hsub : cellDom σ hE ⊆ {s | ∀ i, ∀ w, 0 ≤ chart σ hE s i w} :=
    fun s hs i w => (hs i).1.1 w
  have hs' := closure_minimal hsub hC hs
  intro i
  refine ⟨⟨hs' i, sum_chart σ hE s i⟩, fun w hw => ?_⟩
  by_contra hwσ
  simp only [supp, mem_filter, mem_univ, true_and] at hw
  exact hw (chart_apply_of_notMem σ hE s (hmin i) hwσ)

/-! ### Zeros of the target map -/

theorem rowOf_finProdFinEquiv (i : Fin m) (k : Fin d) :
    rowOf (finProdFinEquiv (i, k)) = (i.castSucc, k) := by
  simp [rowOf]

theorem tgt_eq_zero_iff (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (y : Fin (m + 1) → Fin (N + 1) → ℝ) :
    tgt f y = 0 ↔ ∀ i j, f (y i) = f (y j) := by
  constructor
  · intro h
    have hlast : ∀ i, f (y i) = f (y (Fin.last m)) := by
      intro i
      induction i using Fin.lastCases with
      | last => rfl
      | cast i =>
        funext k
        have := congrFun h (finProdFinEquiv (i, k))
        simp only [tgt, rowOf_finProdFinEquiv, Pi.zero_apply] at this
        linarith
    intro i j
    rw [hlast i, hlast j]
  · intro h
    funext p
    simp [tgt, h (rowOf p).1 (Fin.last m)]

/-! ### The degree on a top cell -/

variable {K : Cx N} {dd : Fin (m + 1) → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
  {σ : Fin (m + 1) → Finset (Fin (N + 1))}

theorem minV_mem_of_nonempty {s : Finset (Fin (N + 1))} (h : s.Nonempty) : minV s ∈ s := by
  simp only [minV, h, dite_true]
  exact min'_mem _ _

/-- On the boundary of the chart domain of a top cell, `tgt f ∘ chart` has no zeros: they would
be coincidences on a cell of smaller dimension. -/
theorem tgt_chart_ne_zero_of_mem_frontier (hf : IsGP K dd f) (hσ : IsCell K dd (m * d) σ)
    (hE : #(edgeSet σ) = m * d) {s : Fin (m * d) → ℝ} (hs : s ∈ frontier (cellDom σ hE)) :
    tgt f (chart σ hE s) ≠ 0 := by
  have hmin : ∀ i, minV (σ i) ∈ σ i := fun i => minV_mem_of_nonempty (hσ.1.nonempty i)
  rw [(isOpen_cellDom σ hE hmin).frontier_eq] at hs
  obtain ⟨hcl, hnot⟩ := hs
  have hface := closure_cellDom_subset σ hE hmin hcl
  set y := chart σ hE s with hy
  set τ : Fin (m + 1) → Finset (Fin (N + 1)) := fun i => supp (y i) with hτ
  have hτσ : ∀ i, τ i ⊆ σ i := fun i => (hface i).2
  have hτne : ∀ i, (τ i).Nonempty := fun i => supp_nonempty_of_mem_Simplex (hface i).1
  have hcell : IsPiCell K dd τ :=
    ⟨fun i => K.down_closed _ (hσ.1.1 i) _ (hτσ i) (hτne i),
      fun i j hij => (hσ.1.2.1 i j hij).mono (hτσ i) (hτσ j),
      hσ.1.2.2.mono (fun i => card_le_card (hτσ i)) le_rfl⟩
  have hlt : prodDim τ < m * d := by
    obtain ⟨i, hi⟩ : ∃ i, τ i ≠ σ i := by
      by_contra h
      push Not at h
      exact hnot fun i => ⟨(hface i).1, h i⟩
    have hcard : #(τ i) < #(σ i) := card_lt_card (ssubset_of_subset_of_ne (hτσ i) hi)
    have hpos : 0 < #(τ i) := card_pos.2 (hτne i)
    rw [← hσ.2]
    refine sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ _, ?_⟩
    · have := card_le_card (hτσ j)
      simp only [dims]
      omega
    · simp only [dims]
      omega
  intro h0
  have hempty := hf.2.2.1 τ hcell (by rwa [Nat.add_sub_cancel])
  have hmem : y ∈ interPts f τ := ⟨fun i => mem_face_supp (hface i).1, (tgt_eq_zero_iff f y).1 h0⟩
  rw [hempty] at hmem
  exact hmem

/-- **`φ_f(σ)` is the Brouwer degree of `tgt f` in the chart of the top cell `σ`.** -/
theorem brouwerDegree_eq_interNum (hf : IsGP K dd f) (hσ : IsCell K dd (m * d) σ)
    (hE : #(edgeSet σ) = m * d) :
    brouwerDegree (fun s => tgt f (chart σ hE s)) (cellDom σ hE) 0 = interNum f σ := by
  have hmin : ∀ i, minV (σ i) ∈ σ i := fun i => minV_mem_of_nonempty (hσ.1.nonempty i)
  have hΩ := isOpen_cellDom σ hE hmin
  have hbdd := isBounded_cellDom σ hE
  have hcont : ContinuousOn (fun s => tgt f (chart σ hE s)) (closure (cellDom σ hE)) := by
    have hi : ∀ i, ContinuousOn (fun s => f (chart σ hE s i)) (closure (cellDom σ hE)) :=
      fun i => hf.continuousOn.comp (continuous_chart σ hE i).continuousOn fun s hs =>
        face_subset_space (hσ.1.1 i) (closure_cellDom_subset σ hE hmin hs i)
    refine continuousOn_pi.2 fun p => ?_
    exact ((continuous_apply _).comp_continuousOn (hi _)).sub
      ((continuous_apply _).comp_continuousOn (hi _))
  have hp : (0 : Fin (m * d) → ℝ) ∉ (fun s => tgt f (chart σ hE s)) '' frontier (cellDom σ hE) := by
    rintro ⟨s, hs, h0⟩
    exact tgt_chart_ne_zero_of_mem_frontier hf hσ hE hs h0
  have hzero : ∀ s ∈ cellDom σ hE, tgt f (chart σ hE s) = 0 → chart σ hE s ∈ interPts f σ :=
    fun s hs h0 => ⟨fun i => ⟨(hs i).1, (hs i).2.le⟩, (tgt_eq_zero_iff f _).1 h0⟩
  have hGP := hf.2.2.2 σ (by rwa [Nat.add_sub_cancel])
  set f' : (Fin (m * d) → ℝ) → (Fin (m * d) → ℝ) →L[ℝ] (Fin (m * d) → ℝ) := fun s =>
    LinearMap.toContinuousLinearMap (Matrix.toLin' (jacMat f σ (chart σ hE s) hE)) with hf'
  have hcolCard : #(colSet d σ) = (m + 1) * d := by
    rw [card_colSet, hσ.2]
    ring
  have hloc : ∀ s, localSign f σ (chart σ hE s) = (SignType.sign (f' s).det : ℤ) := by
    intro s
    rw [hf', LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin', ← det_interMatrix f σ _ hcolCard hE]
    simp only [localSign, hcolCard, dite_true]
  have hderiv : ∀ s ∈ cellDom σ hE, tgt f (chart σ hE s) = 0 →
      HasFDerivAt (fun s => tgt f (chart σ hE s)) (f' s) s := fun s hs h0 =>
    hasFDerivAt_tgt_chart f σ hE s hs fun i => ((hGP.2 _ (hzero s hs h0)).1 i).2
  have hdet0 : ∀ s ∈ cellDom σ hE, tgt f (chart σ hE s) = 0 → (f' s).det ≠ 0 := by
    intro s hs h0 h
    have := (hGP.2 _ (hzero s hs h0)).2
    rw [hloc, h] at this
    simp at this
  rw [brouwerDegree_eq_sum_sign_det hΩ hbdd hcont hp hderiv hdet0]
  have himg : interPts f σ = chart σ hE '' {s ∈ cellDom σ hE | tgt f (chart σ hE s) = 0} := by
    ext y
    constructor
    · intro hy
      have hopen := (hGP.2 y hy).1
      have hcu := chart_unchart σ hE hmin fun i => ⟨(hopen i).1.1, (hopen i).1.2.le⟩
      refine ⟨unchart σ hE y, ⟨fun i => ?_, ?_⟩, hcu⟩
      · rw [hcu]
        exact (hopen i).1
      · rw [hcu]
        exact (tgt_eq_zero_iff f y).2 hy.2
    · rintro ⟨s, ⟨hs, h0⟩, rfl⟩
      exact hzero s hs h0
  rw [interNum, himg, finsum_mem_image (chart_injective σ hE).injOn,
    finsum_mem_eq_finite_toFinset_sum _ (finite_zeros_of_hasFDerivAt hΩ hbdd hcont hp hderiv hdet0)]
  exact sum_congr rfl fun s _ => (hloc s).symm

end Obstruction

end AdmissiblePrescribable
