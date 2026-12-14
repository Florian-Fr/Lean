module

public import UnitSphereFib.SkewFamily
public import UnitSphereFib.Transversal

@[expose] public section

/-!
# Lemma 2.3: `n ∈ {1, 3, 7}`

Let `E ⊆ ℝ^{2n+1}` be open and fibered by pairwise linked unit `n`-spheres. At a point `p ∈ E`,
the affine normal plane `p + K`, `K = (F p).normalSpace p` of dimension `n + 1`, meets every fiber
near `F p` exactly once near `p` (`UnitSphere.exists_transversal`), so distinct points `s` of
`p + K` near `p` lie on distinct fibers. Their skew planes `Q(s) = c(s) + W(s)ᗮ` are then pairwise
skew (`lemma_2_3_skew`) and depend continuously on `s` (`lemma_2_3_continuous`), and the local step
of Ovsienko–Tabachnikov (`eq_zero_or_one_or_three_or_seven_of_skew`) gives `n ∈ {0, 1, 3, 7}`.

The case `n = 0` is excluded by connectedness: on a connected `E ⊆ ℝ` fibered by pairs
`{c − 1, c + 1}`, the continuous function `p ↦ c(p) − p` takes only the values `±1`, so it is
constant; but the other point `q = 2 c(p) − p` of the fiber through `p` has `c(q) − q = p − c(p)`.

* `lemma_2_3_of_linked`: for `n ≥ 1` and a nonempty open `E`, `n ∈ {1, 3, 7}`;
* `lemma_2_3`: Lemma 2.3 as stated, for a connected open `E`.
-/

noncomputable section

open Set Module Metric

namespace UnitSphereFib

variable {n : ℕ}

/-- **Lemma 2.3 of arXiv:2210.13981, for `n ≥ 1`.** If a nonempty open set `E ⊆ ℝ^{2n+1}`,
`n ≥ 1`, is fibered by pairwise linked unit `n`-spheres, then `n ∈ {1, 3, 7}`. -/
theorem lemma_2_3_of_linked {E : Set (Euc (2 * n + 1))}
    {F : Euc (2 * n + 1) → UnitSphere (2 * n + 1) n} (hn : 1 ≤ n) (hE : IsOpen E)
    (hne : E.Nonempty) (hF : IsFibration E n F)
    (hlink : ∀ p ∈ E, ∀ q ∈ E, F p ≠ F q → Linked (F p) (F q)) :
    n = 1 ∨ n = 3 ∨ n = 7 := by
  obtain ⟨p, hp⟩ := hne
  have hpC : p ∈ (F p).carrier := hF.mem p hp
  obtain ⟨V, hVo, hpV, r, hr, ψ, -, -, hψ⟩ := (F p).exists_transversal hpC
  obtain ⟨δ, hδ, hδE⟩ := hF.exists_thickening_subset hE hp hVo hpV
  set K := (F p).normalSpace p
  have hK : finrank ℝ K = n + 1 := by
    have hu0 : p - (F p).center ≠ 0 := by
      intro h
      have h1 := hpC.2
      rw [h, norm_zero] at h1
      exact zero_ne_one h1
    have h := finrank_orthogonal_sup_span (F p).finrank_plane hpC.1 hu0
    rw [← Nat.add_right_cancel_iff (n := n)]
    exact h.trans (by ring)
  set ε := min δ r
  have hε : 0 < ε := lt_min hδ hr
  have hmem : ∀ s, dist s p < ε → s ∈ E ∧ (F s).centerProj ∈ V := fun s hs =>
    hδE (mem_thickening_iff.2 ⟨p, hpC, hs.trans_le (min_le_left _ _)⟩)
  have hE' : {s | s - p ∈ K ∧ dist s p < ε} ⊆ E := fun s hs => (hmem s hs.2).1
  have hball : ∀ s, dist s p < ε → s ∈ ball p r := fun s hs =>
    mem_ball.2 (hs.trans_le (min_le_right _ _))
  have hdistinct : ∀ s s', s - p ∈ K → dist s p < ε → s' - p ∈ K → dist s' p < ε → s ≠ s' →
      F s ≠ F s' := by
    intro s s' hsK hs hs'K hs' hne hFeq
    obtain ⟨hsE, hsV⟩ := hmem s hs
    obtain ⟨hs'E, hs'V⟩ := hmem s' hs'
    have h1 := (hψ (F s) hsV).2 s (hF.mem s hsE) hsK (hball s hs)
    have h2 := (hψ (F s') hs'V).2 s' (hF.mem s' hs'E) hs'K (hball s' hs')
    rw [hFeq] at h1
    exact hne (h1.trans h2.symm)
  have hcont := lemma_2_3_continuous hF
  have h := eq_zero_or_one_or_three_or_seven_of_skew K hK p hε (fun s => (F s).skewPlane)
    (fun s => (F s).center) (fun s _ _ => ?_) (fun s _ _ => (F s).center_mem_skewPlane)
    (hcont.1.mono hE') (hcont.2.mono hE')
    (fun s s' hsK hs hs'K hs' hne => lemma_2_3_skew hn hlink (hmem s hs).1 (hmem s' hs').1
      (hdistinct s s' hsK hs hs'K hs' hne))
  · omega
  · have h := (F s).plane.finrank_add_finrank_orthogonal
    rw [(F s).finrank_plane, finrank_euclideanSpace_fin] at h
    rw [UnitSphere.direction_skewPlane]
    omega

/-- A nonempty connected subset of `ℝ` has no fibration by unit `0`-spheres. -/
theorem not_isFibration_zero {E : Set (Euc 1)} {F : Euc 1 → UnitSphere 1 0}
    (hc : IsConnected E) (hF : IsFibration E 0 F) : False := by
  obtain ⟨p, hp⟩ := hc.nonempty
  set h : Euc 1 → ℝ := fun x => ((F x).center - x) 0 with hhdef
  have hcont : ContinuousOn h E :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp_continuousOn
      (hF.continuousOn_center.sub continuousOn_id)
  have hsq : ∀ x ∈ E, h x ^ 2 = 1 := fun x hx => by
    have h1 : ‖(F x).center - x‖ = 1 := by rw [norm_sub_rev]; exact (hF.mem x hx).2
    have h2 := EuclideanSpace.real_norm_sq_eq ((F x).center - x)
    rw [h1, Fin.sum_univ_one] at h2
    simp only [hhdef]
    linarith
  set c := (F p).center
  set q := c + (c - p) with hqdef
  have hpC : p ∈ (F p).carrier := hF.mem p hp
  have hqC : q ∈ (F p).carrier := by
    refine ⟨?_, ?_⟩
    · rw [hqdef, add_sub_cancel_left, ← neg_sub]; exact (F p).plane.neg_mem hpC.1
    · rw [hqdef, add_sub_cancel_left, norm_sub_rev]; exact hpC.2
  have hqE : q ∈ E := hF.subset p hp hqC
  have hFq : F q = F p := hF.eq_of_mem p hp q hqC
  have hhq : h q = -h p := by
    simp only [hhdef, hFq]
    rw [show (F p).center - q = -((F p).center - p) by rw [hqdef]; abel, PiLp.neg_apply]
  rcases hc.isPreconnected.eq_or_eq_neg_of_sq_eq hcont continuousOn_const
      (fun x hx => by simp [hsq x hx]) (fun _ => one_ne_zero) with H | H
  · have e1 := H hqE
    have e2 := H hp
    simp only at e1 e2
    linarith
  · have e1 := H hqE
    have e2 := H hp
    simp only [Pi.neg_apply] at e1 e2
    linarith

/-- **Lemma 2.3 of arXiv:2210.13981.** If a connected open set `E ⊆ ℝ^{2n+1}` is fibered by
pairwise linked unit `n`-spheres, then `n ∈ {1, 3, 7}`. -/
theorem lemma_2_3 {n : ℕ} {E : Set (Euc (2 * n + 1))}
    {F : Euc (2 * n + 1) → UnitSphere (2 * n + 1) n} (hE : IsOpen E) (hc : IsConnected E)
    (hF : IsFibration E n F) (hlink : ∀ p ∈ E, ∀ q ∈ E, F p ≠ F q → Linked (F p) (F q)) :
    n = 1 ∨ n = 3 ∨ n = 7 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (not_isFibration_zero hc hF).elim
  · exact lemma_2_3_of_linked hn hE hc.nonempty hF hlink

end UnitSphereFib
