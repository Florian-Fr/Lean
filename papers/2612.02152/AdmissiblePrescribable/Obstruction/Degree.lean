module

public import AdmissiblePrescribable.Obstruction.Equivariant

@[expose] public section

/-!
# The obstruction cocycle is an equivariant coboundary

`IsGoodH K dd f H` collects what the proof needs of the homotopy
`H : ℝ × Π → ℝ^{md}` (`r = m + 1`): continuity, equivariance, no zeros at time `1`, none on the
faces of codimension `≥ 2`, closeness to `tgt f` at time `0` on the boundary of the top cells, and
regular zeros. Under these hypotheses:

* `interNum_eq_zc`: on a top cell `σ`, `φ_f(σ)` is the signed zero count of `H 0` in the chart
  (Rouché, `brouwerDegree_eq_of_norm_sub_lt`, after `brouwerDegree_eq_interNum`);
* `isEqCoboundary_phi_of_isGoodH`: `φ_f = δ c` for the equivariant cochain `c = -cz H` on the
  `(md - 1)`-cells (`collar_identity`, `cz_tupAct`).
-/

noncomputable section

open Finset Topology TauCeti

namespace AdmissiblePrescribable

namespace Obstruction

variable {N m n d : ℕ}

/-! ### The degree as a zero count -/

/-- The Brouwer degree at `0` is the signed zero count when the zeros are regular. -/
theorem brouwerDegree_eq_zc {G : (Fin n → ℝ) → Fin n → ℝ} {Ω : Set (Fin n → ℝ)}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hG : ContinuousOn G (closure Ω))
    (hp : (0 : Fin n → ℝ) ∉ G '' frontier Ω) (hreg : IsRegZ G Ω) :
    brouwerDegree G Ω 0 = zc G Ω := by
  have hderiv : ∀ x ∈ Ω, G x = 0 → HasFDerivAt G (fderiv ℝ G x) x :=
    fun x hx h0 => (hreg x hx h0).1.hasFDerivAt
  have hdet : ∀ x ∈ Ω, G x = 0 → (fderiv ℝ G x).det ≠ 0 := fun x hx h0 => (hreg x hx h0).2
  rw [brouwerDegree_eq_sum_sign_det hΩ hbdd hG hp hderiv hdet, zc,
    finsum_mem_eq_finite_toFinset_sum _ (finite_zeros_of_hasFDerivAt hΩ hbdd hG hp hderiv hdet)]

/-! ### The frontier of a chart domain -/

/-- A point of the frontier of the chart domain of a cell `σ` lies in the closed cell, on a face
of smaller dimension. -/
theorem frontier_cellDom_mem {σ : Fin (m + 1) → Finset (Fin (N + 1))} (hne : ∀ i, (σ i).Nonempty)
    (hE : #(edgeSet σ) = n) {s : Fin n → ℝ} (hs : s ∈ frontier (cellDom σ hE)) :
    (∀ i, chart σ hE s i ∈ face (σ i)) ∧ prodDim (fun i => supp (chart σ hE s i)) + 1 ≤ n := by
  have hmin : ∀ i, minV (σ i) ∈ σ i := fun i => minV_mem_of_nonempty (hne i)
  rw [(isOpen_cellDom σ hE hmin).frontier_eq] at hs
  obtain ⟨hcl, hnot⟩ := hs
  have hface := closure_cellDom_subset σ hE hmin hcl
  refine ⟨hface, ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, supp (chart σ hE s i) ≠ σ i := by
    by_contra h
    push Not at h
    exact hnot fun i => ⟨(hface i).1, h i⟩
  obtain ⟨v, hv, hvs⟩ := exists_of_ssubset (ssubset_of_subset_of_ne (hface i).2 hi)
  have h0 : chart σ hE s i v = 0 := by
    by_contra h
    exact hvs (mem_supp.2 h)
  have h := prodDim_supp_add_one hface hv h0
  have hd : prodDim σ = n := (card_edgeSet σ).symm.trans hE
  omega

/-! ### The hypotheses on the homotopy -/

/-- The homotopy `H : ℝ × Π → ℝ^{md}` is good for `f`; `exists_isGoodH` constructs one. -/
structure IsGoodH (K : Cx N) (dd : Fin (m + 1) → ℕ) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (H : ℝ → (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin (m * d) → ℝ) : Prop where
  cont : Continuous fun p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) => H p.1 p.2
  equiv : ∀ (π : Equiv.Perm (Fin (m + 1))) (t : ℝ) (y : Fin (m + 1) → Fin (N + 1) → ℝ),
    H t (tupAct π y) = actE π (H t y)
  one_ne : ∀ y ∈ PiK K dd, H 1 y ≠ 0
  low_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ PiK K dd,
    prodDim (fun i => supp (y i)) + 2 ≤ m * d → H t y ≠ 0
  close : ∀ y ∈ PiK K dd, prodDim (fun i => supp (y i)) + 1 ≤ m * d →
    ‖H 0 y - tgt f y‖ < ‖tgt f y‖
  reg0 : ∀ μ, IsCell K dd (m * d) μ → ∀ hE : #(edgeSet μ) = m * d,
    IsRegZ (G0 H μ hE) (cellDom μ hE)
  regt : ∀ τ, IsCell K dd (m * d - 1) τ → ∀ hk : #(edgeSet τ) + 1 = m * d,
    IsRegZ (Gt H τ hk) (tDom τ hk)

variable {K : Cx N} {dd : Fin (m + 1) → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
  {H : ℝ → (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin (m * d) → ℝ}

/-! ### Rouché -/

/-- **`φ_f(σ)` is the signed zero count of `H 0` on the top cell `σ`.** -/
theorem interNum_eq_zc (hf : IsGP K dd f) (hH : IsGoodH K dd f H)
    {σ : Fin (m + 1) → Finset (Fin (N + 1))} (hσ : IsCell K dd (m * d) σ)
    (hE : #(edgeSet σ) = m * d) : interNum f σ = zc (G0 H σ hE) (cellDom σ hE) := by
  have hne := hσ.1.nonempty
  have hmin : ∀ i, minV (σ i) ∈ σ i := fun i => minV_mem_of_nonempty (hne i)
  have hΩ := isOpen_cellDom σ hE hmin
  have hbdd := isBounded_cellDom σ hE
  rw [← brouwerDegree_eq_interNum hf hσ hE]
  have hcontF : ContinuousOn (fun s => tgt f (chart σ hE s)) (closure (cellDom σ hE)) := by
    have hi : ∀ i, ContinuousOn (fun s => f (chart σ hE s i)) (closure (cellDom σ hE)) :=
      fun i => hf.2.1.comp (continuous_chart σ hE i).continuousOn fun s hs =>
        face_subset_space (hσ.1.1 i) (closure_cellDom_subset σ hE hmin hs i)
    refine continuousOn_pi.2 fun p => ?_
    exact ((continuous_apply _).comp_continuousOn (hi _)).sub
      ((continuous_apply _).comp_continuousOn (hi _))
  have hcontG : ContinuousOn (G0 H σ hE) (closure (cellDom σ hE)) :=
    (hH.cont.comp (continuous_const.prodMk (continuous_chart' σ hE))).continuousOn
  have hfr : ∀ s ∈ frontier (cellDom σ hE),
      ‖G0 H σ hE s - tgt f (chart σ hE s)‖ < ‖tgt f (chart σ hE s) - 0‖ := by
    intro s hs
    obtain ⟨hface, hdim⟩ := frontier_cellDom_mem hne hE hs
    rw [sub_zero]
    exact hH.close _ (mem_PiK_of_face hσ.1 hface) hdim
  rw [brouwerDegree_eq_of_norm_sub_lt hΩ hbdd hcontF hcontG hfr]
  refine brouwerDegree_eq_zc hΩ hbdd hcontG ?_ (hH.reg0 σ hσ hE)
  rintro ⟨s, hs, h0⟩
  have h := hfr s hs
  rw [h0, zero_sub, norm_neg, sub_zero] at h
  exact lt_irrefl _ h

/-! ### Assembly -/

open scoped Classical in
/-- The cochain `c = -cz H` on the `(md - 1)`-cells. -/
def czCochain (K : Cx N) (dd : Fin (m + 1) → ℕ)
    (H : ℝ → (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin (m * d) → ℝ) : Cochain (m + 1) N :=
  fun τ => if IsCell K dd (m * d - 1) τ then -cz H τ else 0

theorem isCochain_czCochain : IsCochain K dd (m * d - 1) (czCochain K dd H) := by
  intro τ hτ
  simp [czCochain, hτ]

theorem isEquivariant_czCochain (hH : ∀ (π : Equiv.Perm (Fin (m + 1))) (t : ℝ)
    (y : Fin (m + 1) → Fin (N + 1) → ℝ), H t (tupAct π y) = actE π (H t y)) :
    IsEquivariant d (czCochain K dd H) := by
  intro π τ
  have h := isCell_tupAct_iff (K := K) (dd := dd) (m := m * d - 1) π (μ := τ)
  by_cases hτ : IsCell K dd (m * d - 1) τ
  · have hτ' := h.2 hτ
    simp only [czCochain, hτ, hτ', ↓reduceIte]
    rw [cz_tupAct π (hH π) τ]
    ring
  · have hτ' : ¬ IsCell K dd (m * d - 1) (tupAct π τ) := fun h' => hτ (h.1 h')
    simp [czCochain, hτ, hτ']

/-- **`φ_f = δ c` for the equivariant cochain `c = -cz H`.** -/
theorem isEqCoboundary_phi_of_isGoodH (hmd : 1 ≤ m * d) (hf : IsGP K dd f)
    (hH : IsGoodH K dd f H) : IsEqCoboundary K dd d (m * d - 1) (phi K dd f) := by
  refine ⟨czCochain K dd H, isCochain_czCochain, isEquivariant_czCochain hH.equiv, ?_⟩
  funext ν
  have hr : (m + 1 - 1) * d = m * d := by rw [Nat.add_sub_cancel]
  simp only [phi, cobdry]
  by_cases hν : IsPiCell K dd ν
  · by_cases hdim : prodDim ν = m * d
    · have hcell : IsCell K dd (m * d) ν := ⟨hν, hdim⟩
      have hE : #(edgeSet ν) = m * d := (card_edgeSet ν).trans hdim
      have hmin : ∀ i, minV (ν i) ∈ ν i := fun i => minV_mem_of_nonempty (hν.nonempty i)
      have hfac : ∀ k, ∀ v ∈ ν k, 2 ≤ #(ν k) → IsCell K dd (m * d - 1) (delFacet ν k v) :=
        fun k v hv h2 => ⟨hν.delFacet h2, by have := prodDim_delFacet hv h2; omega⟩
      have hid := collar_identity hE hmin hH.cont
        (fun y hy => hH.one_ne y (mem_PiK_of_face hν hy))
        (fun t ht y hy h2 => hH.low_ne t ht y (mem_PiK_of_face hν hy) h2)
        (fun y hy h1 h0 => by
          have h := hH.close y (mem_PiK_of_face hν hy) h1
          rw [h0, zero_sub, norm_neg] at h
          exact lt_irrefl _ h)
        (hH.reg0 ν hcell hE)
        (fun k v hv h2 hk => hH.regt _ (hfac k v hv h2) hk)
      have hterm : ∀ k, ∀ v ∈ ν k,
          (if 2 ≤ #(ν k) then incid ν k v * czCochain K dd H (delFacet ν k v) else 0) =
            -(if 2 ≤ #(ν k) then incid ν k v * cz H (delFacet ν k v) else 0) := by
        intro k v hv
        split_ifs with h2
        · simp [czCochain, hfac k v hv h2]
        · simp
      rw [ite_eq_left (show IsCell K dd ((m + 1 - 1) * d) ν by rwa [hr]), ite_eq_left hν, interNum_eq_zc hf hH hcell hE,
        sum_congr rfl fun k _ => sum_congr rfl (hterm k)]
      simp only [sum_neg_distrib]
      omega
    · have hterm : ∀ k, ∀ v ∈ ν k,
          (if 2 ≤ #(ν k) then incid ν k v * czCochain K dd H (delFacet ν k v) else 0) = 0 := by
        intro k v hv
        split_ifs with h2
        · have hnc : ¬ IsCell K dd (m * d - 1) (delFacet ν k v) := by
            rintro ⟨-, h⟩
            have := prodDim_delFacet hv h2
            omega
          simp [czCochain, hnc]
        · rfl
      rw [ite_eq_right (fun h => hdim (h.2.trans hr)), ite_eq_left hν,
        sum_congr rfl fun k _ => sum_congr rfl (hterm k)]
      simp
  · rw [ite_eq_right (fun h => hν h.1), ite_eq_right hν]

end Obstruction

end AdmissiblePrescribable

end
