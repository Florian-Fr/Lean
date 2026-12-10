module

public import AdmissiblePrescribable.Obstruction.Degree

@[expose] public section

/-!
# The collar identity with zeros at time 1

`collar_identity` (`Obstruction/Collar.lean`) assumes that `H 1` has no zeros on the closed
top cell `μ`. Here `H 1` may have zeros in the open cell, provided they are regular and `H 1` has
no zeros on the boundary. The collar map then has the degree of `G1 = H 1 ∘ chart μ` on the cell
(`brouwerDegree_collar_eq_G1`): the homotopy `collarH` moves the time to `1`, and by excision the
zeros of `H 1 ∘ chart ∘ retr` lie in the open cell, where `retr` is the identity. So
(`collar_identity_one`)

`zc (G0, μ) + ∑_{(k,v)} incid μ k v · cz H (delFacet μ k v) = zc (G1, μ)`.

`collar_identity` is the special case `zc (G1, μ) = 0`. The proof of `collar_identity_one` is the
proof of `collar_identity` with the final degree replaced.
-/

noncomputable section

open Finset Topology TauCeti

namespace AdmissiblePrescribable

namespace DiffCochain

open Obstruction

variable {N m n : ℕ}

/-- The homotopy at time `1` in the chart of `σ`. -/
def G1 (H : ℝ → (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin n → ℝ)
    (σ : Fin (m + 1) → Finset (Fin (N + 1))) (hE : #(edgeSet σ) = n) (z : Fin n → ℝ) :
    Fin n → ℝ :=
  H 1 (chart σ hE z)

section One

variable {μ : Fin (m + 1) → Finset (Fin (N + 1))} (hE : #(edgeSet μ) = n)
  {H : ℝ → (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin n → ℝ}

/-- On the collar `ρ ≥ 1`, the retracted point lies on the boundary of the cell, where `H 1` has no
zeros. -/
theorem H1_retr_ne_zero (hmin : ∀ i, minV (μ i) ∈ μ i)
    (hone : ∀ y : Fin (m + 1) → Fin (N + 1) → ℝ, (∀ i, y i ∈ face (μ i)) →
      prodDim (fun i => supp (y i)) + 1 ≤ n → H 1 y ≠ 0)
    (z : Fin n → ℝ) (hz : 1 ≤ rho μ hE z) : H 1 (chart μ hE (retr μ hE z)) ≠ 0 := by
  have hdim : prodDim μ = n := (card_edgeSet μ).symm.trans hE
  have hx := chart_retr_mem_face hE hmin z
  obtain ⟨k, v, hv, h0⟩ := exists_zero_of_gauge_eq_one (μ := μ)
    (x := chart μ hE (retr μ hE z)) (rho_retr_of_one_le hE hmin hz)
  exact hone _ hx (by have := prodDim_supp_add_one hx hv h0; omega)

/-- **The collar map has the degree of `H 1` on the cell.** -/
theorem brouwerDegree_collar_eq_G1 (hmin : ∀ i, minV (μ i) ∈ μ i)
    (hcont : Continuous fun p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) => H p.1 p.2)
    (hone : ∀ y : Fin (m + 1) → Fin (N + 1) → ℝ, (∀ i, y i ∈ face (μ i)) →
      prodDim (fun i => supp (y i)) + 1 ≤ n → H 1 y ≠ 0)
    (hreg1 : IsRegZ (G1 H μ hE) (cellDom μ hE)) :
    brouwerDegree (Obstruction.collar μ hE H) (colDom μ hE) 0 = zc (G1 H μ hE) (cellDom μ hE) := by
  set B : (Fin n → ℝ) → Fin n → ℝ := fun z => H 1 (chart μ hE (retr μ hE z)) with hB
  have hBc : Continuous B :=
    hcont.comp (continuous_const.prodMk ((continuous_chart' μ hE).comp (continuous_retr hE)))
  -- move the time to `1`
  have hh := brouwerDegree_eq_of_homotopyOn (p := 0) (isOpen_colDom hE) (isBounded_colDom hE hmin)
    (continuous_collarH hE hcont).continuousOn (fun t _ z hz => by
      have h2 : rho μ hE z = 2 := frontier_colDom_subset hE hz
      simp only [collarH, h2]
      norm_num
      exact H1_retr_ne_zero hE hmin hone z (by rw [h2]; norm_num))
  rw [collarH_zero hE] at hh
  have h1 : (fun z => collarH μ hE H (1, z)) = B := by
    funext z
    simp [collarH, hB]
  rw [hh, h1]
  -- excision to the cell
  have hsub : cellDom μ hE ⊆ colDom μ hE := fun z hz => by
    have := (mem_cellDom_iff_rho_lt hE hmin z).1 hz
    show rho μ hE z < 2
    linarith
  rw [← brouwerDegree_subset_of_zeros_subset (isOpen_cellDom μ hE hmin) (isOpen_colDom hE) hsub
    (isBounded_colDom hE hmin) hBc.continuousOn (fun z _ hz0 => by
      by_contra hn
      have : 1 ≤ rho μ hE z := by
        by_contra hlt
        exact hn ((mem_cellDom_iff_rho_lt hE hmin z).2 (lt_of_not_ge hlt))
      exact H1_retr_ne_zero hE hmin hone z this hz0)]
  rw [brouwerDegree_congr_on (g := G1 H μ hE) (fun z hz => by
    have := (mem_cellDom_iff_rho_lt hE hmin z).1 hz
    simp only [hB, G1, retr_of_rho_le hE this.le])]
  have hcG : ContinuousOn (G1 H μ hE) (closure (cellDom μ hE)) :=
    (hcont.comp (continuous_const.prodMk (continuous_chart' μ hE))).continuousOn
  refine brouwerDegree_eq_zc (isOpen_cellDom μ hE hmin) (isBounded_cellDom μ hE) hcG ?_ hreg1
  rintro ⟨s, hs, h0⟩
  obtain ⟨hface, hdim⟩ := frontier_cellDom_mem (fun i => ⟨_, hmin i⟩) hE hs
  exact hone _ hface hdim h0

end One

section Identity

variable {μ : Fin (m + 1) → Finset (Fin (N + 1))} (hE : #(edgeSet μ) = n)
  {H : ℝ → (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin n → ℝ}

/-- **The coboundary identity on a top cell with zeros at time 1.** As `collar_identity`,
with `H 1` allowed to have regular zeros in the open cell; their signed count is the right-hand
side. -/
theorem collar_identity_one (hmin : ∀ i, minV (μ i) ∈ μ i)
    (hcont : Continuous fun p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) => H p.1 p.2)
    (hone : ∀ y : Fin (m + 1) → Fin (N + 1) → ℝ, (∀ i, y i ∈ face (μ i)) →
      prodDim (fun i => supp (y i)) + 1 ≤ n → H 1 y ≠ 0)
    (hlow : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : Fin (m + 1) → Fin (N + 1) → ℝ,
      (∀ i, y i ∈ face (μ i)) → prodDim (fun i => supp (y i)) + 2 ≤ n → H t y ≠ 0)
    (hzero : ∀ y : Fin (m + 1) → Fin (N + 1) → ℝ, (∀ i, y i ∈ face (μ i)) →
      prodDim (fun i => supp (y i)) + 1 ≤ n → H 0 y ≠ 0)
    (hreg0 : IsRegZ (G0 H μ hE) (cellDom μ hE))
    (hregt : ∀ k, ∀ v ∈ μ k, 2 ≤ #(μ k) → ∀ hk : #(edgeSet (delFacet μ k v)) + 1 = n,
      IsRegZ (Gt H (delFacet μ k v) hk) (tDom (delFacet μ k v) hk))
    (hreg1 : IsRegZ (G1 H μ hE) (cellDom μ hE)) :
    zc (G0 H μ hE) (cellDom μ hE) +
      ∑ k, ∑ v ∈ μ k, (if 2 ≤ #(μ k) then incid μ k v * cz H (delFacet μ k v) else 0) =
        zc (G1 H μ hE) (cellDom μ hE) := by
  have hdim : prodDim μ = n := (card_edgeSet μ).symm.trans hE
  have hkk : ∀ k, ∀ v ∈ μ k, 2 ≤ #(μ k) → #(edgeSet (delFacet μ k v)) + 1 = n :=
    fun k v hv h2 => by rw [card_edgeSet, prodDim_delFacet hv h2, hdim]
  set A := Obstruction.collar μ hE H with hA
  set Z := {z ∈ colDom μ hE | A z = 0} with hZ
  set sg : (Fin n → ℝ) → ℤ := fun z => ((SignType.sign (fderiv ℝ A z).det : SignType) : ℤ)
    with hsg
  -- the collar map is `G0` on the cell
  have hQ : ∀ z ∈ cellDom μ hE, A =ᶠ[𝓝 z] G0 H μ hE := by
    intro z hz
    filter_upwards [(isOpen_cellDom μ hE hmin).mem_nhds hz] with w hw
    have hρ := (mem_cellDom_iff_rho_lt hE hmin w).1 hw
    rw [hA, Obstruction.collar, G0, retr_of_rho_le hE hρ.le, max_eq_left (by linarith)]
  -- the zeros of the collar map lie in the cell or in the collar pieces
  have hclass : ∀ z ∈ Z, z ∈ cellDom μ hE ∨ ∃ kv : Fin (m + 1) × Fin (N + 1),
      (kv.2 ∈ μ kv.1 ∧ 2 ≤ #(μ kv.1)) ∧ z ∈ piece hE kv.1 kv.2 := by
    rintro z ⟨hz2, hz0⟩
    rcases lt_trichotomy (rho μ hE z) 1 with hlt | heq | hgt
    · exact Or.inl ((mem_cellDom_iff_rho_lt hE hmin z).2 hlt)
    · exfalso
      have hx := chart_retr_mem_face hE hmin z
      rw [retr_of_rho_le hE heq.le] at hx
      obtain ⟨k, v, hv, h0⟩ := exists_zero_of_gauge_eq_one (μ := μ) (x := chart μ hE z) heq
      refine hzero _ hx (by have := prodDim_supp_add_one hx hv h0; omega) ?_
      rw [hA, Obstruction.collar, retr_of_rho_le hE heq.le, heq, sub_self, max_self] at hz0
      exact hz0
    · right
      have hx := chart_retr_mem_face hE hmin z
      obtain ⟨k, v, hv, h0⟩ := exists_zero_of_gauge_eq_one (μ := μ)
        (x := chart μ hE (retr μ hE z)) (rho_retr_of_one_le hE hmin hgt.le)
      have h2 : 2 ≤ #(μ k) := by
        by_contra hlt
        have := eq_one_of_card_le_one hx hv (by omega)
        rw [h0] at this
        exact zero_ne_one this
      refine ⟨(k, v), ⟨hv, h2⟩, ?_⟩
      by_contra hp
      have hz2' : rho μ hE z < 2 := hz2
      obtain ⟨i, w, hw, hle⟩ : ∃ i, ∃ w ∈ delFacet μ k v i, chart μ hE (retr μ hE z) i w ≤ 0 := by
        by_contra hall
        push Not at hall
        exact hp ⟨hgt, hz2', hall⟩
      have hw0 : chart μ hE (retr μ hE z) i w = 0 := le_antisymm hle ((hx i).1.1 w)
      have hne : (k, v) ≠ (i, w) := by
        rintro ⟨⟩
        rw [delFacet_self] at hw
        exact (mem_erase.1 hw).1 rfl
      have h22 := prodDim_supp_add_two hx hv (delFacet_subset μ k i v hw) hne h0 hw0
      refine hlow (rho μ hE z - 1) ⟨by linarith, by linarith⟩ _ hx (by omega) ?_
      rw [hA, Obstruction.collar, max_eq_right (by linarith)] at hz0
      exact hz0
  -- regularity of the zeros
  have hregZ : ∀ z ∈ Z, DifferentiableAt ℝ A z ∧ (fderiv ℝ A z).det ≠ 0 := by
    intro z hz
    rcases hclass z hz with hq | ⟨⟨k, v⟩, ⟨hv, h2⟩, hp⟩
    · have hG0 : G0 H μ hE z = 0 := by
        rw [← (hQ z hq).eq_of_nhds]
        exact hz.2
      obtain ⟨hd, hdet⟩ := hreg0 z hq hG0
      refine ⟨hd.congr_of_eventuallyEq (hQ z hq), ?_⟩
      rw [(hQ z hq).fderiv_eq]
      exact hdet
    · have hk := hkk k v hv h2
      have hs := psiInv_mem_tDom hE hk hv h2 hmin hp
      have hG : Gt H (delFacet μ k v) hk (psiInv hE hk z) = 0 := by
        rw [← collar_eq_Gt hE hk hv h2 hmin H hp]
        exact hz.2
      obtain ⟨hd, hdet⟩ := hregt k v hv h2 hk _ hs hG
      obtain ⟨h1, -, h3⟩ := collar_chain hE hk hv h2 hmin H hp hd hdet
      exact ⟨h1, h3⟩
  -- the degree is `0` and is the signed count of the zeros
  have hp0 : (0 : Fin n → ℝ) ∉ A '' frontier (colDom μ hE) := by
    rintro ⟨z, hz, h0⟩
    have h2 : rho μ hE z = 2 := frontier_colDom_subset hE hz
    rw [hA, Obstruction.collar, h2] at h0
    norm_num at h0
    exact H1_retr_ne_zero hE hmin hone z (by rw [h2]; norm_num) h0
  have hderiv : ∀ z ∈ colDom μ hE, A z = 0 → HasFDerivAt A (fderiv ℝ A z) z :=
    fun z hz h0 => (hregZ z ⟨hz, h0⟩).1.hasFDerivAt
  have hdet0 : ∀ z ∈ colDom μ hE, A z = 0 → (fderiv ℝ A z).det ≠ 0 :=
    fun z hz h0 => (hregZ z ⟨hz, h0⟩).2
  have hfin : Z.Finite := finite_zeros_of_hasFDerivAt (isOpen_colDom hE) (isBounded_colDom hE hmin)
    (continuous_collar hE hcont).continuousOn hp0 hderiv hdet0
  have hdeg := brouwerDegree_collar_eq_G1 hE hmin hcont hone hreg1
  rw [brouwerDegree_eq_sum_sign_det (isOpen_colDom hE) (isBounded_colDom hE hmin)
    (continuous_collar hE hcont).continuousOn hp0 hderiv hdet0] at hdeg
  have hsum : ∑ᶠ z ∈ Z, sg z = zc (G1 H μ hE) (cellDom μ hE) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    exact hdeg
  -- split the zeros
  set I : Set (Fin (m + 1) × Fin (N + 1)) := {kv | kv.2 ∈ μ kv.1 ∧ 2 ≤ #(μ kv.1)} with hI
  have hZeq : Z = (cellDom μ hE ∩ Z) ∪ ⋃ kv ∈ I, (piece hE kv.1 kv.2 ∩ Z) := by
    ext z
    constructor
    · intro hz
      rcases hclass z hz with h | ⟨kv, hkv, hp⟩
      · exact Or.inl ⟨h, hz⟩
      · exact Or.inr (Set.mem_iUnion₂.2 ⟨kv, hkv, hp, hz⟩)
    · rintro (h | h)
      · exact h.2
      · obtain ⟨kv, _, _, hz⟩ := Set.mem_iUnion₂.1 h
        exact hz
  have hdisj : Disjoint (cellDom μ hE ∩ Z) (⋃ kv ∈ I, (piece hE kv.1 kv.2 ∩ Z)) := by
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨kv, _, hp, _⟩ := Set.mem_iUnion₂.1 hz'
    have := (mem_cellDom_iff_rho_lt hE hmin z).1 hz.1
    linarith [hp.1]
  have hpw : I.PairwiseDisjoint fun kv => piece hE kv.1 kv.2 ∩ Z := by
    rintro ⟨k, v⟩ ⟨hv, h2⟩ ⟨k', v'⟩ ⟨hv', h2'⟩ hne
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    have h0 := (chart_retr_mem_face_delFacet hE hv h2 hmin hz.1 k).2
    have hmem : v ∈ delFacet μ k' v' k := by
      rw [delFacet_apply]
      split_ifs with hkk'
      · subst hkk'
        exact mem_erase.2 ⟨fun h => hne (by rw [h]), hv⟩
      · exact hv
    exact (hz'.1.2.2 k v hmem).ne' h0
  rw [hZeq, finsum_mem_union hdisj (hfin.subset Set.inter_subset_right)
    (hfin.subset (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right)),
    finsum_mem_biUnion hpw (Set.toFinite I) (fun _ _ => hfin.subset Set.inter_subset_right)]
    at hsum
  -- the cell
  have hcell : ∑ᶠ z ∈ cellDom μ hE ∩ Z, sg z = zc (G0 H μ hE) (cellDom μ hE) := by
    rw [zc]
    refine finsum_mem_congr ?_ fun z hz => ?_
    · ext z
      constructor
      · rintro ⟨hq, -, h0⟩
        exact ⟨hq, by rw [← (hQ z hq).eq_of_nhds]; exact h0⟩
      · rintro ⟨hq, h0⟩
        have hρ := (mem_cellDom_iff_rho_lt hE hmin z).1 hq
        exact ⟨hq, show rho μ hE z < 2 by linarith, by rw [(hQ z hq).eq_of_nhds]; exact h0⟩
    · simp only [hsg]
      rw [(hQ z hz.1).fderiv_eq]
  -- the collar pieces
  have hpiece : ∀ kv ∈ I, ∑ᶠ z ∈ piece hE kv.1 kv.2 ∩ Z, sg z =
      incid μ kv.1 kv.2 * cz H (delFacet μ kv.1 kv.2) := by
    rintro ⟨k, v⟩ ⟨hv, h2⟩
    have hk := hkk k v hv h2
    have himg : piece hE k v ∩ Z =
        psi hE hk '' {s ∈ tDom (delFacet μ k v) hk | Gt H (delFacet μ k v) hk s = 0} := by
      ext z
      constructor
      · rintro ⟨hp, hz⟩
        refine ⟨psiInv hE hk z, ⟨psiInv_mem_tDom hE hk hv h2 hmin hp, ?_⟩,
          psi_psiInv hE hk hv h2 hmin hp⟩
        rw [← collar_eq_Gt hE hk hv h2 hmin H hp]
        exact hz.2
      · rintro ⟨s, ⟨hs, h0⟩, rfl⟩
        have hp := psi_mem_piece hE hk hv h2 hmin hs
        refine ⟨hp, hp.2.1, ?_⟩
        rw [hA, collar_eq_Gt hE hk hv h2 hmin H hp, psiInv_psi hE hk hv h2 hmin hs]
        exact h0
    have hinj : Set.InjOn (psi hE hk)
        {s ∈ tDom (delFacet μ k v) hk | Gt H (delFacet μ k v) hk s = 0} := by
      intro s hs s' hs' h
      rw [← psiInv_psi hE hk hv h2 hmin hs.1, h, psiInv_psi hE hk hv h2 hmin hs'.1]
    simp only
    rw [cz_eq H _ hk, zc, mul_finsum_mem, himg, finsum_mem_image hinj]
    refine finsum_mem_congr rfl fun s hs => ?_
    have hp := psi_mem_piece hE hk hv h2 hmin hs.1
    have hpsi := psiInv_psi hE hk hv h2 hmin hs.1
    obtain ⟨hd, hdet⟩ := hregt k v hv h2 hk s hs.1 hs.2
    rw [← hpsi] at hd hdet
    have := (collar_chain hE hk hv h2 hmin H hp hd hdet).2.1
    rw [hpsi] at this
    exact this
  rw [hcell, finsum_mem_congr rfl hpiece] at hsum
  have hIf : I = ↑(univ.filter fun kv : Fin (m + 1) × Fin (N + 1) =>
      kv.2 ∈ μ kv.1 ∧ 2 ≤ #(μ kv.1)) := by
    ext kv
    simp [hI]
  rw [hIf, finsum_mem_coe_finset, sum_filter, Fintype.sum_prod_type] at hsum
  convert hsum using 2
  refine sum_congr rfl fun k _ => ?_
  simp only [ite_and]
  rw [sum_ite_mem, univ_inter]

end Identity

end DiffCochain

end AdmissiblePrescribable

end
