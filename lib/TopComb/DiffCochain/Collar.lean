module

public import TopComb.Obstruction.Degree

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

Both `collar_identity` and `collar_identity_one` follow from
`zc_add_sum_cz_eq_brouwerDegree_collar`, which has the degree of the collar map on the right-hand
side; in `collar_identity` this degree is `0`.
-/

noncomputable section

open Finset Topology TauCeti

namespace TopComb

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
        zc (G1 H μ hE) (cellDom μ hE) :=
  (zc_add_sum_cz_eq_brouwerDegree_collar hE hmin hcont
    (fun z hz => H1_retr_ne_zero hE hmin hone z (by rw [hz]; norm_num)) hlow hzero hreg0 hregt).trans
    (brouwerDegree_collar_eq_G1 hE hmin hcont hone hreg1)

end Identity

end DiffCochain

end TopComb

end
