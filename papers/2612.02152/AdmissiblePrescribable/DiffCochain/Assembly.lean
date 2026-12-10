module

public import AdmissiblePrescribable.DiffCochain.Margin
public import AdmissiblePrescribable.DiffCochain.Collar

@[expose] public section

/-!
# Difference cochains from a generic approximation

`EqHomApprox m d` is the generic PL approximation of an equivariant homotopy, the general form of
the construction of `Obstruction/Homotopy.lean`. Let `L : [0,1] × Π → ℝ^{md}` be continuous and
equivariant, and `ε > 0`. Then there is a continuous equivariant `H'` that is `ε`-close to `L`
on `[0,1] × Π` and has regular zeros: at time `0` and `1` on the top cells, and on
`(0,1) × relint τ` over the `(md - 1)`-cells.

`differenceCochainInput_of_eqHomApprox`: `EqHomApprox (r - 1) d` implies
`DifferenceCochainInput r d`.
The collar argument counts regular zeros, and `H : f ≃ g` is only continuous, so `Kt H` is first
replaced by a generic PL approximation. Take `H'` close to `Kt H = tgt ∘ H^{×r}`, with `ε` below
the margins of `exists_margin`.
* `e = cz H'` on the `(md - 1)`-cells. It is equivariant by `cz_tupAct`.
* `φ_f(μ) = zc (G0 H', μ)` and `φ_g(μ) = zc (G1 H', μ)` (Rouché, `interNum_eq_zc_of_close`), and
  the collar identity with zeros at time `1` (`collar_identity_one`) gives `φ_g = φ_f + δ e`.
* On a cell `τ` with finitely many transverse crossings, `e τ = deg (Gt H', tDom τ)`
  `= deg (Gt (Kt H), tDom τ)` (Rouché) `= crossSgn τ · ∑ crossSign` (`brouwerDegree_Gt`). So
  `κ = crossSgn`.

`EqHomApprox` is a hypothesis of this theorem. It is proved as `eqHomApprox` (`Final.lean`), from
`exists_genericApprox` (`Obstruction/Homotopy.lean`).
-/

noncomputable section

open Finset Topology TauCeti

namespace AdmissiblePrescribable

namespace DiffCochain

open Obstruction

/-- **Generic PL approximation of an equivariant homotopy.** Proved as `eqHomApprox`
(`Final.lean`). -/
def EqHomApprox (m d : ℕ) : Prop :=
  ∀ (N : ℕ) (K : Cx N) (dd : Fin (m + 1) → ℕ)
    (L : ℝ → (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin (m * d) → ℝ),
    ContinuousOn (fun p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) => L p.1 p.2)
      (Set.Icc 0 1 ×ˢ PiK K dd) →
    (∀ (π : Equiv.Perm (Fin (m + 1))) (t : ℝ) (y : Fin (m + 1) → Fin (N + 1) → ℝ),
      L t (tupAct π y) = actE π (L t y)) →
    ∀ ε > 0, ∃ H' : ℝ → (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin (m * d) → ℝ,
      Continuous (fun p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) => H' p.1 p.2) ∧
      (∀ (π : Equiv.Perm (Fin (m + 1))) (t : ℝ) (y : Fin (m + 1) → Fin (N + 1) → ℝ),
        H' t (tupAct π y) = actE π (H' t y)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ PiK K dd, ‖H' t y - L t y‖ < ε) ∧
      (∀ μ, IsCell K dd (m * d) μ → ∀ hE : #(edgeSet μ) = m * d,
        IsRegZ (G0 H' μ hE) (cellDom μ hE)) ∧
      (∀ μ, IsCell K dd (m * d) μ → ∀ hE : #(edgeSet μ) = m * d,
        IsRegZ (G1 H' μ hE) (cellDom μ hE)) ∧
      (∀ τ, IsCell K dd (m * d - 1) τ → ∀ hk : #(edgeSet τ) + 1 = m * d,
        IsRegZ (Gt H' τ hk) (tDom τ hk))

variable {N m d : ℕ}

theorem mem_space_of_mem_PiK' {r : ℕ} {K : Cx N} {dd : Fin r → ℕ}
    {x : Fin r → Fin (N + 1) → ℝ} (hx : x ∈ PiK K dd) (i : Fin r) : x i ∈ K.space :=
  ⟨(hx.1.1 i).1, (hx.1.1 i).2, hx.2 i⟩

variable {K : Cx N} {dd : Fin (m + 1) → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}

/-- **Rouché at one end of the homotopy** (as in `interNum_eq_zc`): if `H' t₀` is close to
`tgt f` on the boundary of a top cell `σ`, then `φ_f(σ)` is the signed zero count of `H' t₀`. -/
theorem interNum_eq_zc_of_close (hf : IsGP K dd f)
    {H' : ℝ → (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin (m * d) → ℝ} (t₀ : ℝ)
    (hcont : Continuous fun p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) => H' p.1 p.2)
    {σ : Fin (m + 1) → Finset (Fin (N + 1))} (hσ : IsCell K dd (m * d) σ)
    (hE : #(edgeSet σ) = m * d)
    (hclose : ∀ y : Fin (m + 1) → Fin (N + 1) → ℝ, (∀ i, y i ∈ face (σ i)) →
      prodDim (fun i => supp (y i)) + 1 ≤ m * d → ‖H' t₀ y - tgt f y‖ < ‖tgt f y‖)
    (hreg : IsRegZ (fun s => H' t₀ (chart σ hE s)) (cellDom σ hE)) :
    interNum f σ = zc (fun s => H' t₀ (chart σ hE s)) (cellDom σ hE) := by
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
  have hcontG : ContinuousOn (fun s => H' t₀ (chart σ hE s)) (closure (cellDom σ hE)) :=
    (hcont.comp (continuous_const.prodMk (continuous_chart' σ hE))).continuousOn
  have hfr : ∀ s ∈ frontier (cellDom σ hE),
      ‖H' t₀ (chart σ hE s) - tgt f (chart σ hE s)‖ < ‖tgt f (chart σ hE s) - 0‖ := by
    intro s hs
    obtain ⟨hface, hdim⟩ := frontier_cellDom_mem hne hE hs
    rw [sub_zero]
    exact hclose _ hface hdim
  rw [brouwerDegree_eq_of_norm_sub_lt hΩ hbdd hcontF hcontG hfr]
  refine brouwerDegree_eq_zc hΩ hbdd hcontG ?_ hreg
  rintro ⟨s, hs, h0⟩
  have h0' : H' t₀ (chart σ hE s) = 0 := h0
  have h := hfr s hs
  rw [h0', zero_sub, norm_neg, sub_zero] at h
  exact lt_irrefl _ h

/-- **Difference cochains from a generic approximation.** -/
theorem differenceCochainInput_of_eqHomApprox (r d : ℕ) (happ : EqHomApprox (r - 1) d) :
    DifferenceCochainInput r d := by
  classical
  intro dd hr hd _ _ N K
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at happ ⊢
  have hm : 1 ≤ m := by omega
  have hmd : 2 ≤ m * d := le_trans hd (Nat.le_mul_of_pos_left d hm)
  refine ⟨crossSgn (d := d), crossSgn_eq_one_or, ?_⟩
  intro f g H hf hg hH hlow
  obtain ⟨δ, hδ, hδf, hδg, hδH⟩ := exists_margin hf hg hH hlow
  -- the target map of `H` is continuous and equivariant
  have hKc : ContinuousOn (fun p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) => Kt H p.1 p.2)
      (Set.Icc 0 1 ×ˢ PiK K dd) := by
    have hi : ∀ i, ContinuousOn (fun p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) => H p.1 (p.2 i))
        (Set.Icc 0 1 ×ˢ PiK K dd) :=
      fun i => hH.1.comp (f := fun p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) => (p.1, p.2 i))
        (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)).continuousOn
        fun p (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ PiK K dd) => ⟨hp.1, mem_space_of_mem_PiK' hp.2 i⟩
    exact continuousOn_pi.2 fun p => ((continuous_apply _).comp_continuousOn (hi _)).sub
      ((continuous_apply _).comp_continuousOn (hi _))
  have hKe : ∀ (π : Equiv.Perm (Fin (m + 1))) (t : ℝ) (y : Fin (m + 1) → Fin (N + 1) → ℝ),
      Kt H t (tupAct π y) = actE π (Kt H t y) := fun π t y => tgt_tupAct (H t) π y
  obtain ⟨H', hHc, hHe, hclose, hreg0, hreg1, hregt⟩ := happ N K dd (Kt H) hKc hKe δ hδ
  -- closeness on the closed cells
  have hspace : ∀ ν, IsPiCell K dd ν → ∀ y : Fin (m + 1) → Fin (N + 1) → ℝ,
      (∀ i, y i ∈ face (ν i)) → ∀ i, y i ∈ K.space :=
    fun ν hν y hy i => face_subset_space (hν.1 i) (hy i)
  have hKf : ∀ ν, IsPiCell K dd ν → ∀ y : Fin (m + 1) → Fin (N + 1) → ℝ,
      (∀ i, y i ∈ face (ν i)) → Kt H 0 y = tgt f y := by
    intro ν hν y hy
    funext p
    simp only [Kt, tgt, hH.2.1 (hspace ν hν y hy _)]
  have hKg : ∀ ν, IsPiCell K dd ν → ∀ y : Fin (m + 1) → Fin (N + 1) → ℝ,
      (∀ i, y i ∈ face (ν i)) → Kt H 1 y = tgt g y := by
    intro ν hν y hy
    funext p
    simp only [Kt, tgt, hH.2.2 (hspace ν hν y hy _)]
  -- the support cell of a point of a closed cell
  have hsupp : ∀ ν, IsPiCell K dd ν → ∀ y : Fin (m + 1) → Fin (N + 1) → ℝ,
      (∀ i, y i ∈ face (ν i)) →
        IsPiCell K dd (fun i => supp (y i)) ∧ y ∈ cellSet (fun i => supp (y i)) :=
    fun ν hν y hy => ⟨isPiCell_supp hν hy, mem_cellSet.2 fun i => mem_face_supp (hy i).1⟩
  have hclose0 : ∀ ν, IsPiCell K dd ν → ∀ y : Fin (m + 1) → Fin (N + 1) → ℝ,
      (∀ i, y i ∈ face (ν i)) → prodDim (fun i => supp (y i)) + 1 ≤ m * d →
        ‖H' 0 y - tgt f y‖ < ‖tgt f y‖ := by
    intro ν hν y hy hdim
    obtain ⟨hs1, hs2⟩ := hsupp ν hν y hy
    rw [← hKf ν hν y hy]
    exact (hclose 0 ⟨le_rfl, zero_le_one⟩ y (mem_PiK_of_face hν hy)).trans_le
      (hKf ν hν y hy ▸ hδf _ hs1 hdim y hs2)
  have hclose1 : ∀ ν, IsPiCell K dd ν → ∀ y : Fin (m + 1) → Fin (N + 1) → ℝ,
      (∀ i, y i ∈ face (ν i)) → prodDim (fun i => supp (y i)) + 1 ≤ m * d →
        ‖H' 1 y - tgt g y‖ < ‖tgt g y‖ := by
    intro ν hν y hy hdim
    obtain ⟨hs1, hs2⟩ := hsupp ν hν y hy
    rw [← hKg ν hν y hy]
    exact (hclose 1 ⟨zero_le_one, le_rfl⟩ y (mem_PiK_of_face hν hy)).trans_le
      (hKg ν hν y hy ▸ hδg _ hs1 hdim y hs2)
  have hcloseT : ∀ ν, IsPiCell K dd ν → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ y : Fin (m + 1) → Fin (N + 1) → ℝ,
      (∀ i, y i ∈ face (ν i)) → prodDim (fun i => supp (y i)) + 2 ≤ m * d →
        ‖H' t y - Kt H t y‖ < ‖Kt H t y‖ := by
    intro ν hν t ht y hy hdim
    obtain ⟨hs1, hs2⟩ := hsupp ν hν y hy
    exact (hclose t ht y (mem_PiK_of_face hν hy)).trans_le (hδH _ hs1 hdim t ht y hs2)
  have hne_of_close : ∀ {a b : Fin (m * d) → ℝ}, ‖a - b‖ < ‖b‖ → a ≠ 0 := by
    intro a b h ha
    rw [ha, zero_sub, norm_neg] at h
    exact lt_irrefl _ h
  -- the cochain
  set e : Cochain (m + 1) N := fun τ => if IsCell K dd (m * d - 1) τ then cz H' τ else 0 with he
  refine ⟨e, fun τ hτ => by simp [he, hτ], fun π τ => ?_, fun τ hτ _ htr => ?_, ?_⟩
  · -- equivariance
    have h := isCell_tupAct_iff (K := K) (dd := dd) (m := m * d - 1) π (μ := τ)
    by_cases hτ : IsCell K dd (m * d - 1) τ
    · simp only [he, hτ, h.2 hτ, ↓reduceIte]
      exact cz_tupAct π (hHe π) τ
    · have hτ' : ¬ IsCell K dd (m * d - 1) (tupAct π τ) := fun h' => hτ (h.1 h')
      simp [he, hτ, hτ']
  · -- crossings
    have hk : #(edgeSet τ) + 1 = m * d := by rw [card_edgeSet, hτ.2]; omega
    have hmin : ∀ i, minV (τ i) ∈ τ i := fun i => minV_mem_of_nonempty (hτ.1.nonempty i)
    have hΩ := isOpen_tDom τ hk hmin
    have hbdd := isBounded_tDom τ hk
    have hcK := continuousOn_Gt hH hτ.1 hk
    have hcH' : ContinuousOn (Gt H' τ hk) (closure (tDom τ hk)) :=
      (hHc.comp ((continuous_apply _).prodMk
        ((continuous_chart' τ rfl).comp (continuous_ecoord hk)))).continuousOn
    -- closeness on the frontier of `I × τ`
    have hfr : ∀ s ∈ frontier (tDom τ hk),
        ‖Gt H' τ hk s - Gt (Kt H) τ hk s‖ < ‖Gt (Kt H) τ hk s - 0‖ := by
      intro s hs
      rw [sub_zero]
      obtain ⟨ht, hface, hcase⟩ := frontier_tDom_cases τ hk hmin hs
      have hdτ : prodDim (fun i => supp (tchart τ hk s i)) ≤ prodDim τ := by
        have := prodDim_add_sum_card_sdiff (μ := τ) (ν := fun i => supp (tchart τ hk s i))
          (fun i => (hface i).2) (fun i => supp_nonempty_of_mem_Simplex (hface i).1)
        omega
      have hτd : prodDim τ + 1 = m * d := by rw [← card_edgeSet]; exact hk
      rcases hcase with h0 | h1 | hlowd
      · show ‖H' (s (tz hk)) _ - Kt H (s (tz hk)) _‖ < ‖Kt H (s (tz hk)) _‖
        rw [h0, hKf τ hτ.1 _ hface]
        exact hclose0 τ hτ.1 _ hface (by omega)
      · show ‖H' (s (tz hk)) _ - Kt H (s (tz hk)) _‖ < ‖Kt H (s (tz hk)) _‖
        rw [h1, hKg τ hτ.1 _ hface]
        exact hclose1 τ hτ.1 _ hface (by omega)
      · exact hcloseT τ hτ.1 _ ht _ hface (by rw [card_edgeSet] at hlowd; omega)
    have hp : (0 : Fin (m * d) → ℝ) ∉ Gt H' τ hk '' frontier (tDom τ hk) := by
      rintro ⟨s, hs, h0⟩
      exact hne_of_close (hfr s hs |>.trans_eq (by rw [sub_zero])) h0
    simp only [he, hτ, ↓reduceIte]
    rw [cz_eq H' τ hk, ← brouwerDegree_eq_zc hΩ hbdd hcH' hp (hregt τ hτ hk),
      ← brouwerDegree_eq_of_norm_sub_lt hΩ hbdd hcK hcH' hfr,
      brouwerDegree_Gt hf hg hH hlow hτ.1 hk htr]
  · -- the coboundary identity
    funext ν
    have hr : (m + 1 - 1) * d = m * d := by rw [Nat.add_sub_cancel]
    simp only [phi, cobdry, Pi.add_apply]
    by_cases hν : IsPiCell K dd ν
    · by_cases hdim : prodDim ν = m * d
      · have hcell : IsCell K dd (m * d) ν := ⟨hν, hdim⟩
        have hE : #(edgeSet ν) = m * d := (card_edgeSet ν).trans hdim
        have hmin : ∀ i, minV (ν i) ∈ ν i := fun i => minV_mem_of_nonempty (hν.nonempty i)
        have hfac : ∀ k, ∀ v ∈ ν k, 2 ≤ #(ν k) → IsCell K dd (m * d - 1) (delFacet ν k v) :=
          fun k v hv h2 => ⟨hν.delFacet h2, by have := prodDim_delFacet hv h2; omega⟩
        have hid := collar_identity_one hE hmin hHc
          (fun y hy h1 => hne_of_close (hclose1 ν hν y hy h1))
          (fun t ht y hy h2 => hne_of_close (hcloseT ν hν t ht y hy h2))
          (fun y hy h1 => hne_of_close (hclose0 ν hν y hy h1))
          (hreg0 ν hcell hE)
          (fun k v hv h2 hk => hregt _ (hfac k v hv h2) hk)
          (hreg1 ν hcell hE)
        have hterm : ∀ k, ∀ v ∈ ν k,
            (if 2 ≤ #(ν k) then incid ν k v * e (delFacet ν k v) else 0) =
              (if 2 ≤ #(ν k) then incid ν k v * cz H' (delFacet ν k v) else 0) := by
          intro k v hv
          split_ifs with h2
          · simp [he, hfac k v hv h2]
          · rfl
        have hcellr : IsCell K dd ((m + 1 - 1) * d) ν := by rwa [hr]
        simp only [hcellr, hν, ↓reduceIte]
        rw [interNum_eq_zc_of_close hg 1 hHc hcell hE (fun y hy h1 => hclose1 ν hν y hy h1)
            (hreg1 ν hcell hE),
          interNum_eq_zc_of_close hf 0 hHc hcell hE (fun y hy h1 => hclose0 ν hν y hy h1)
            (hreg0 ν hcell hE),
          sum_congr rfl fun k _ => sum_congr rfl (hterm k)]
        exact hid.symm
      · have hterm : ∀ k, ∀ v ∈ ν k,
            (if 2 ≤ #(ν k) then incid ν k v * e (delFacet ν k v) else 0) = 0 := by
          intro k v hv
          split_ifs with h2
          · have hnc : ¬ IsCell K dd (m * d - 1) (delFacet ν k v) := by
              rintro ⟨-, h⟩
              have := prodDim_delFacet hv h2
              omega
            simp [he, hnc]
          · rfl
        have hnc : ¬ IsCell K dd ((m + 1 - 1) * d) ν := fun h => hdim (h.2.trans hr)
        simp only [hnc, hν, ↓reduceIte]
        rw [sum_congr rfl fun k _ => sum_congr rfl (hterm k)]
        simp
    · have hnc : ¬ IsCell K dd (m * d) ν := fun h => hν h.1
      simp [hnc, hν]

end DiffCochain

end AdmissiblePrescribable

end
