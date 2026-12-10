module

public import AdmissiblePrescribable.DiffCochain.Sign

@[expose] public section

/-!
# The degree on `I × τ` as a crossing count

Let `H : f ≃ g` be a homotopy on `|K|` between general-position maps, with no crossings over the
cells of dimension `≤ md - 2`, and let `τ` be a cell with `dim τ = md - 1`. In the time chart of
`τ`, the map `Gt (Kt H) τ` (`s ↦ tgt (H t) (tchart τ s)`) has no zeros on the frontier of
`tDom τ = (0,1) × relint τ` (`zero_notMem_Gt_frontier`). If all crossings of `H` on `I × τ` are
transverse, its Brouwer degree is the signed crossing count (`brouwerDegree_Gt`):

`deg (Gt (Kt H) τ, tDom τ, 0) = crossSgn τ · ∑ crossSign H τ p`.

The zeros of `Gt` in `tDom τ` are the chart preimages of the crossings. At a crossing the
derivative is `tJac` (`hasFDerivAt_Gt`), whose determinant is `crossSgn τ · det crossMatrix`.
-/

noncomputable section

open Finset Matrix TauCeti

namespace AdmissiblePrescribable

namespace DiffCochain

open Obstruction

variable {N m d n : ℕ}

/-! ### The time-chart domain -/

section TDom

variable (σ : Fin (m + 1) → Finset (Fin (N + 1))) (hk : #(edgeSet σ) + 1 = n)

theorem isBounded_tDom : Bornology.IsBounded (tDom σ hk) := by
  obtain ⟨R, hR⟩ := (isBounded_cellDom σ (rfl : #(edgeSet σ) = _)).subset_closedBall 0
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨max 1 R, fun s hs => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hR' : ‖ecoord hk s‖ ≤ R := by simpa using hR hs.2.2
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left zero_le_one)).2 fun i => ?_
  obtain ⟨j, rfl⟩ := (finCongr hk).surjective i
  induction j using Fin.cases with
  | zero =>
    have h0 : s ((finCongr hk) 0) = s (tz hk) := rfl
    rw [h0, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hs.1, le_max_left 1 R], by linarith [hs.2.1, le_max_left 1 R]⟩
  | succ q =>
    have h1 : s ((finCongr hk) q.succ) = ecoord hk s q := rfl
    rw [h1]
    exact (norm_le_pi_norm (ecoord hk s) q).trans (hR'.trans (le_max_right _ _))

theorem closure_tDom_subset :
    closure (tDom σ hk) ⊆
      {s | s (tz hk) ∈ Set.Icc (0 : ℝ) 1 ∧ ecoord hk s ∈ closure (cellDom σ rfl)} :=
  closure_minimal (fun _ hs => ⟨⟨hs.1.le, hs.2.1.le⟩, subset_closure hs.2.2⟩)
    ((isClosed_Icc.preimage (continuous_apply (tz hk))).inter
      (isClosed_closure.preimage (continuous_ecoord hk)))

theorem mem_face_of_mem_closure_tDom (hmin : ∀ i, minV (σ i) ∈ σ i) {s : Fin n → ℝ}
    (hs : s ∈ closure (tDom σ hk)) :
    s (tz hk) ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ i, tchart σ hk s i ∈ face (σ i) := by
  obtain ⟨ht, hc⟩ := closure_tDom_subset σ hk hs
  exact ⟨ht, closure_cellDom_subset σ rfl hmin hc⟩

/-- A point of the frontier of `tDom σ` is at time `0` or `1`, or over a face of `σ` of smaller
dimension. -/
theorem frontier_tDom_cases (hmin : ∀ i, minV (σ i) ∈ σ i) {s : Fin n → ℝ}
    (hs : s ∈ frontier (tDom σ hk)) :
    s (tz hk) ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ i, tchart σ hk s i ∈ face (σ i)) ∧
      (s (tz hk) = 0 ∨ s (tz hk) = 1 ∨
        prodDim (fun i => supp (tchart σ hk s i)) + 1 ≤ #(edgeSet σ)) := by
  rw [(isOpen_tDom σ hk hmin).frontier_eq] at hs
  obtain ⟨hcl, hnot⟩ := hs
  obtain ⟨ht, hc⟩ := closure_tDom_subset σ hk hcl
  refine ⟨ht, closure_cellDom_subset σ rfl hmin hc, ?_⟩
  by_cases h0 : s (tz hk) = 0
  · exact Or.inl h0
  by_cases h1 : s (tz hk) = 1
  · exact Or.inr (Or.inl h1)
  refine Or.inr (Or.inr ?_)
  have hn : ecoord hk s ∉ cellDom σ rfl := fun h =>
    hnot ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1, h⟩
  have hfr : ecoord hk s ∈ frontier (cellDom σ rfl) := by
    rw [(isOpen_cellDom σ rfl hmin).frontier_eq]
    exact ⟨hc, hn⟩
  exact (frontier_cellDom_mem (fun i => ⟨_, hmin i⟩) rfl hfr).2

end TDom

/-! ### Crossings and zeros -/

section Cross

variable {K : Cx N} {dd : Fin (m + 1) → ℕ} {f g : (Fin (N + 1) → ℝ) → Fin d → ℝ}
  {H : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ}

theorem Gt_Kt_eq_zero_iff {τ : Fin (m + 1) → Finset (Fin (N + 1))} (hk : #(edgeSet τ) + 1 = m * d)
    (s : Fin (m * d) → ℝ) :
    Gt (Kt H) τ hk s = 0 ↔ ∀ i j, H (s (tz hk)) (tchart τ hk s i) = H (s (tz hk)) (tchart τ hk s j) :=
  tgt_eq_zero_iff _ _

theorem continuousOn_Gt (hH : IsHomotopyOn K H f g) {τ : Fin (m + 1) → Finset (Fin (N + 1))}
    (hτ : IsPiCell K dd τ) (hk : #(edgeSet τ) + 1 = m * d) :
    ContinuousOn (Gt (Kt H) τ hk) (closure (tDom τ hk)) := by
  have hmin : ∀ i, minV (τ i) ∈ τ i := fun i => minV_mem_of_nonempty (hτ.nonempty i)
  have hi : ∀ i, ContinuousOn (fun s => H (s (tz hk)) (tchart τ hk s i)) (closure (tDom τ hk)) := by
    intro i
    refine hH.1.comp (((continuous_apply _).prodMk
      ((continuous_chart τ rfl i).comp (continuous_ecoord hk))).continuousOn) fun s hs => ?_
    obtain ⟨ht, hface⟩ := mem_face_of_mem_closure_tDom τ hk hmin hs
    exact ⟨ht, face_subset_space (hτ.1 i) (hface i)⟩
  refine continuousOn_pi.2 fun p => ?_
  exact ((continuous_apply _).comp_continuousOn (hi _)).sub
    ((continuous_apply _).comp_continuousOn (hi _))

/-- **No zeros on the frontier.** -/
theorem zero_notMem_Gt_frontier (hf : IsGP K dd f) (hg : IsGP K dd g) (hH : IsHomotopyOn K H f g)
    (hlow : ∀ ν, IsPiCell K dd ν → prodDim ν + 2 ≤ m * d → homInterPts H ν = ∅)
    {τ : Fin (m + 1) → Finset (Fin (N + 1))} (hτ : IsPiCell K dd τ)
    (hk : #(edgeSet τ) + 1 = m * d) :
    (0 : Fin (m * d) → ℝ) ∉ Gt (Kt H) τ hk '' frontier (tDom τ hk) := by
  rintro ⟨s, hs, h0⟩
  have hmin : ∀ i, minV (τ i) ∈ τ i := fun i => minV_mem_of_nonempty (hτ.nonempty i)
  obtain ⟨ht, hface, hcase⟩ := frontier_tDom_cases τ hk hmin hs
  have hcoin := (Gt_Kt_eq_zero_iff hk s).1 h0
  have hspace : ∀ i, tchart τ hk s i ∈ K.space := fun i => face_subset_space (hτ.1 i) (hface i)
  have hdim : prodDim τ + 1 = m * d := by rw [← card_edgeSet]; exact hk
  have hr : (m + 1 - 1) * d = m * d := by rw [Nat.add_sub_cancel]
  rcases hcase with h0' | h1' | hlowd
  · have hmem : tchart τ hk s ∈ interPts f τ := ⟨hface, fun i j => by
      rw [← hH.2.1 (hspace i), ← hH.2.1 (hspace j), ← h0']
      exact hcoin i j⟩
    rw [hf.2.2.1 τ hτ (by omega)] at hmem
    exact hmem
  · have hmem : tchart τ hk s ∈ interPts g τ := ⟨hface, fun i j => by
      rw [← hH.2.2 (hspace i), ← hH.2.2 (hspace j), ← h1']
      exact hcoin i j⟩
    rw [hg.2.2.1 τ hτ (by omega)] at hmem
    exact hmem
  · have hν := isPiCell_supp hτ hface
    have hmem : (s (tz hk), tchart τ hk s) ∈ homInterPts H (fun i => supp (tchart τ hk s i)) :=
      ⟨ht, fun i => mem_face_supp (hface i).1, hcoin⟩
    rw [hlow _ hν (by rw [card_edgeSet] at hlowd; omega)] at hmem
    exact hmem

theorem det_toLin' {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    (LinearMap.toContinuousLinearMap (Matrix.toLin' M)).det = M.det :=
  LinearMap.det_toLin' M

/-- **The degree on `I × τ` is the signed crossing count.** -/
theorem brouwerDegree_Gt (hf : IsGP K dd f) (hg : IsGP K dd g) (hH : IsHomotopyOn K H f g)
    (hlow : ∀ ν, IsPiCell K dd ν → prodDim ν + 2 ≤ m * d → homInterPts H ν = ∅)
    {τ : Fin (m + 1) → Finset (Fin (N + 1))} (hτ : IsPiCell K dd τ)
    (hk : #(edgeSet τ) + 1 = m * d)
    (htr : ∀ p ∈ homInterPts H τ, IsTransverseCrossing H τ p) :
    brouwerDegree (Gt (Kt H) τ hk) (tDom τ hk) 0 =
      crossSgn (d := d) τ * ∑ᶠ p ∈ homInterPts H τ, crossSign H τ p := by
  have hmin : ∀ i, minV (τ i) ∈ τ i := fun i => minV_mem_of_nonempty (hτ.nonempty i)
  have hh : #(crossColSet d τ) = (m + 1) * d := card_crossColSet_eq τ hk
  set P : (Fin (m * d) → ℝ) → ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) :=
    fun s => (s (tz hk), tchart τ hk s) with hP
  set Z := {s ∈ tDom τ hk | Gt (Kt H) τ hk s = 0} with hZ
  -- zeros are crossings
  have hPZ : ∀ s ∈ Z, P s ∈ homInterPts H τ := by
    rintro s ⟨hs, h0⟩
    exact ⟨⟨hs.1.le, hs.2.1.le⟩, fun i => openFace_subset_face _ (hs.2.2 i),
      (Gt_Kt_eq_zero_iff hk s).1 h0⟩
  have htrZ : ∀ s ∈ Z, IsTransverseCrossing H τ (P s) := fun s hs => htr _ (hPZ s hs)
  set J : (Fin (m * d) → ℝ) → (Fin (m * d) → ℝ) →L[ℝ] (Fin (m * d) → ℝ) :=
    fun s => LinearMap.toContinuousLinearMap (Matrix.toLin' (tJac H τ (P s) hk)) with hJ
  have hderiv : ∀ s ∈ tDom τ hk, Gt (Kt H) τ hk s = 0 →
      HasFDerivAt (Gt (Kt H) τ hk) (J s) s := by
    intro s hs h0
    obtain ⟨-, hopen, haff, -⟩ := htrZ s ⟨hs, h0⟩
    exact hasFDerivAt_Gt H τ hk hmin hopen haff
  -- the sign at a zero
  have hsign : ∀ s ∈ Z, ((SignType.sign (J s).det : SignType) : ℤ) =
      crossSgn (d := d) τ * crossSign H τ (P s) := by
    intro s _
    have hcs : crossSign H τ (P s) =
        ((SignType.sign (crossMatrix H τ (P s) hh).det : SignType) : ℤ) := by
      simp only [crossSign, hh, dite_true]
    rw [hcs, det_crossMatrix H τ (P s) hk hh, det_toLin']
    rcases crossSgn_eq_one_or (d := d) τ with h1 | h1 <;> simp [h1, Left.sign_neg]
  have hdet : ∀ s ∈ tDom τ hk, Gt (Kt H) τ hk s = 0 → (J s).det ≠ 0 := by
    intro s hs h0 hJ0
    have h1 := hsign s ⟨hs, h0⟩
    rw [hJ0, sign_zero, SignType.coe_zero] at h1
    have h2 := (htrZ s ⟨hs, h0⟩).2.2.2
    rcases crossSgn_eq_one_or (d := d) τ with h3 | h3 <;> rw [h3] at h1 <;> omega
  have hp := zero_notMem_Gt_frontier hf hg hH hlow hτ hk
  have hcont := continuousOn_Gt hH hτ hk
  have hfin := finite_zeros_of_hasFDerivAt (isOpen_tDom τ hk hmin) (isBounded_tDom τ hk) hcont hp
    hderiv hdet
  rw [brouwerDegree_eq_sum_sign_det (isOpen_tDom τ hk hmin) (isBounded_tDom τ hk) hcont hp
    hderiv hdet, ← finsum_mem_eq_finite_toFinset_sum _ hfin]
  -- `P` is a bijection from the zeros onto the crossings
  have hbij : Set.BijOn P Z (homInterPts H τ) := by
    refine ⟨fun s hs => hPZ s hs, fun s _ s' _ h => ?_, fun p hp => ?_⟩
    · have h1 : s (tz hk) = s' (tz hk) := congrArg Prod.fst h
      have h2 : ecoord hk s = ecoord hk s' := chart_injective τ rfl (congrArg Prod.snd h)
      rw [← tmk_eta hk s, ← tmk_eta hk s', h1, h2]
    · obtain ⟨ht, hopen, -, -⟩ := htr p hp
      have hface : ∀ i, p.2 i ∈ face (τ i) := fun i => openFace_subset_face _ (hopen i)
      have hcu : chart τ rfl (unchart τ rfl p.2) = p.2 := chart_unchart τ rfl hmin hface
      refine ⟨tmk hk p.1 (unchart τ rfl p.2), ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
      · simpa using ht.1
      · simpa using ht.2
      · show ∀ i, chart τ rfl (ecoord hk (tmk hk p.1 (unchart τ rfl p.2))) i ∈ openFace (τ i)
        rw [ecoord_tmk, hcu]
        exact hopen
      · rw [Gt_Kt_eq_zero_iff]
        show ∀ i j, H (tmk hk p.1 (unchart τ rfl p.2) (tz hk))
          (chart τ rfl (ecoord hk (tmk hk p.1 (unchart τ rfl p.2))) i) = _
        intro i j
        simp only [tchart, tmk_tz, ecoord_tmk, hcu]
        exact hp.2.2 i j
      · show (tmk hk p.1 (unchart τ rfl p.2) (tz hk),
          chart τ rfl (ecoord hk (tmk hk p.1 (unchart τ rfl p.2)))) = p
        rw [tmk_tz, ecoord_tmk, hcu]
  rw [finsum_mem_congr rfl hsign, mul_finsum_mem]
  exact finsum_mem_eq_of_bijOn P hbij fun _ _ => rfl

end Cross

end DiffCochain

end AdmissiblePrescribable

end
