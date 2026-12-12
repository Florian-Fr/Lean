module

public import TopComb.Rips.Critical.CriticalScale
public import TopComb.Rips.CoverIndex

@[expose] public section

/-! # Projective covering radii and the critical scale of a sphere -/

noncomputable section
namespace GHSpheres

open TopComb.Rips

open TopComb TopComb.Examples Real Filter Topology

/-- The least saturating radius for at most k open balls in real projective n-space. -/
def covRP (n k : ℕ) : ℝ := sInf {ε : ℝ | 0<ε ∧ Rips.covering n ε ≤ k}

private theorem covRP_set_nonempty (n : ℕ) {k : ℕ} (hk : 1≤k) :
    {ε : ℝ | 0<ε ∧ Rips.covering n ε ≤ k}.Nonempty := by
  classical
  obtain ⟨x⟩ := sphere_nonempty n
  let c := projection n x
  have covers : Rips.Covers (π+1) {c} := by
    intro y
    refine ⟨c,by simp,lt_of_le_of_lt (min_le_left _ _) ?_⟩
    exact (InnerProductGeometry.angle_le_pi _ _).trans_lt (by linarith)
  have le : Rips.covering n (π+1) ≤ 1 :=
    Nat.sInf_le (s := Rips.sizes n (Rips.Covers (π+1))) ⟨{c},covers,Finset.card_singleton _⟩
  exact ⟨π+1,by positivity,le.trans hk⟩

theorem covRP_nonneg (n k : ℕ) : 0 ≤ covRP n k :=
  Real.sInf_nonneg fun _ h => h.1.le

theorem covRP_le_of_covering {n k : ℕ} {ε : ℝ} (hε : 0<ε) (h : Rips.covering n ε ≤ k) :
    covRP n k ≤ ε :=
  csInf_le ⟨0,fun _ hb => hb.1.le⟩ ⟨hε,h⟩

private theorem covering_antitone {ε δ : ℝ} (n : ℕ) (hε : 0<ε) (h : ε≤δ) :
    Rips.covering n δ ≤ Rips.covering n ε := by
  obtain ⟨T,cover,card⟩ := Rips.covering_attained n hε
  refine Nat.sInf_le ⟨T,?_,card⟩
  intro x
  obtain ⟨y,hy,dist⟩ := cover x
  exact ⟨y,hy,dist.trans_le h⟩

/-- The projective covering bound of Theorem 5.3. A single covering point
suffices for the argument to apply in any ambient sphere dimension. -/
theorem pi_sub_two_covRP_le_cnk_of_pos (n : ℕ) {k : ℕ} (hk : 1≤k) :
    π - 2*covRP n k ≤ cnk n k := by
  apply le_cnk (by linarith [covRP_nonneg n k])
  intro r h0 hr hc
  have lower : (π-r)/2 ≤ covRP n k := by
    apply le_csInf (covRP_set_nonempty n hk)
    rintro ε ⟨hε,hkε⟩
    by_contra! small
    let s := (r+(π-2*ε))/2
    have hrs : r < s := by dsimp [s]; linarith
    have hsπ : s < π := by dsimp [s]; linarith
    have hp : 0 < s := h0.trans_lt hrs
    have hsize := (covering_antitone n hε (show ε ≤ (π-s)/2 by dsimp [s]; linarith)).trans hkε
    have high := (coindex_mono_scale h0 hrs.le hsπ hc).le_index
    have low := Rips.index_le_covering n hp hsπ
    have ineq : (k : ℝ) ≤ (Rips.covering n ((π-s)/2) : ℝ)-1 := WithTop.coe_le_coe.mp (high.trans low)
    have bound : (Rips.covering n ((π-s)/2) : ℝ) ≤ k := by exact_mod_cast hsize
    linarith
  linarith

/-- Theorem 5.3, in the dimensions stated in the paper. -/
theorem pi_sub_two_covRP_le_cnk {n k : ℕ} (hn : 1≤n) (hk : n≤k) :
    π - 2*covRP n k ≤ cnk n k := pi_sub_two_covRP_le_cnk_of_pos n (hn.trans hk)

/-- Arbitrarily fine finite projective coverings make the k-point radii tend to zero. -/
theorem tendsto_covRP (n : ℕ) : Tendsto (covRP n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Rips.covering n (ε/2),fun k hk => ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (covRP_nonneg _ _)]
  exact (covRP_le_of_covering (half_pos hε) hk).trans_lt (half_lt_self hε)

/-- The critical scales tend to π as the dimension of the source increases. -/
theorem tendsto_cnk (n : ℕ) : Tendsto (cnk n) atTop (𝓝 π) := by
  have lower : ∀ᶠ k in atTop, π - 2*covRP n k ≤ cnk n k :=
    (eventually_ge_atTop 1).mono fun _ hk => pi_sub_two_covRP_le_cnk_of_pos n hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds lower
    (Eventually.of_forall (cnk_le_pi n))
  simpa using (tendsto_const_nhds (x := π)).sub (tendsto_const_nhds.mul (tendsto_covRP n) :
    Tendsto (fun k => 2*covRP n k) atTop (𝓝 (2*0)))

end GHSpheres
