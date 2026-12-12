module

public import TopComb.Rips.Critical.CriticalScale

@[expose] public section

/-! # Finite symmetric nets and the critical scale

The normalized tent functions `max (ε/2 − θ(i,x)) 0` are an equivariant
partition of unity. Their support at x has diameter strictly less than ε.
-/

noncomputable section
open Set Topology TopComb TopComb.Examples

namespace TopComb.Rips

/-- Every round sphere has a finite symmetric open net of any positive mesh. -/
theorem finite_symmetric_net (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ T : Finset (Rips.S k), (∀ v ∈ T, -v ∈ T) ∧ ∀ x, ∃ v ∈ T, Rips.θ v x < a := by
  classical
  obtain ⟨C, hc⟩ := Rips.finite_net k ha
  refine ⟨C ∪ C.image Neg.neg, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_union_left _ (by simpa using hu)
  · intro x
    obtain ⟨u, hu, h⟩ := hc x
    exact ⟨u, Finset.mem_union_left _ hu, h⟩

/-- Normalized symmetric tent weights on a specified finite angular ε-net. -/
theorem sampleWeightsOn {n : ℕ} {ε : ℝ} (T : Finset (Rips.S n)) (hT : ∀ i ∈ T, -i ∈ T)
    (cover : ∀ x, ∃ i ∈ T, Rips.θ i x < ε) :
    ∃ W : Rips.S n → (↥T → ℝ), Continuous W ∧ (∀ x i, 0 ≤ W x i) ∧ (∀ x, ∑ i, W x i = 1) ∧
      (∀ x i, W (-x) i = W x ((Rips.sample T hT).s i)) ∧ (∀ x i, W x i ≠ 0 → Rips.θ i.val x < ε) := by
  classical
  let M := Rips.sample T hT
  let weight (x : Rips.S n) (i : ↥T) := max (ε - Rips.θ i.val x) 0
  let total (x : Rips.S n) := ∑ i, weight x i
  have nonneg (x : Rips.S n) (i : ↥T) : 0 ≤ weight x i := le_max_right _ _
  have positive (x : Rips.S n) : 0 < total x := by
    obtain ⟨v, hv, hx⟩ := cover x
    apply Finset.sum_pos' (fun i _ => nonneg x i)
    exact ⟨⟨v, hv⟩, Finset.mem_univ _, (sub_pos.mpr hx).trans_le (le_max_left _ _)⟩
  have switch (x : Rips.S n) (i : ↥T) : weight (-x) i = weight x (M.s i) := by
    change max (ε - Rips.θ i.val (-x)) 0 = max (ε - Rips.θ (-i.val) x) 0
    rw [Rips.neg_right, Rips.neg_left]
  have total_flip (x : Rips.S n) : total (-x) = total x := by
    unfold total
    simp_rw [switch]
    exact Equiv.sum_comp M.s (weight x)
  have cont (i : ↥T) : Continuous (fun x => weight x i) :=
    (continuous_const.sub (Rips.cont i.val)).max continuous_const
  have total_cont : Continuous total := continuous_finsetSum _ fun i _ => cont i
  refine ⟨fun x i => weight x i / total x,
    continuous_pi fun i => (cont i).div total_cont fun x => (positive x).ne',
    fun x i => div_nonneg (nonneg x i) (positive x).le, ?_, ?_, ?_⟩
  · intro x
    rw [← Finset.sum_div]
    exact div_self (positive x).ne'
  · intro x i
    change weight (-x) i / total (-x) = weight x (M.s i) / total x
    rw [switch, total_flip]
  · intro x i hi
    by_contra! hn
    apply hi
    simp [weight, max_eq_right (sub_nonpos.mpr hn)]

/-- A finite, symmetric, continuous partition of unity at any positive angular mesh. -/
theorem sampleWeights (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Rips.S n), ∃ hT : ∀ i ∈ T, -i ∈ T, ∃ W : Rips.S n → (↥T → ℝ),
      Continuous W ∧ (∀ x i, 0 ≤ W x i) ∧ (∀ x, ∑ i, W x i = 1) ∧
        (∀ x i, W (-x) i = W x ((Rips.sample T hT).s i)) ∧ (∀ x i, W x i ≠ 0 → Rips.θ i.val x < ε) := by
  obtain ⟨T, hT, cover⟩ := finite_symmetric_net n hε
  exact ⟨T, hT, sampleWeightsOn T hT cover⟩

private theorem net_coordinates {k : ℕ} {a : ℝ} (hπ : a < Real.pi)
    (T : Finset (Rips.S k)) (hT : ∀ v ∈ T, -v ∈ T)
    (cover : ∀ x, ∃ v ∈ T, Rips.θ v x < a / 2) :
    CoindexGE (FlagComplex.flip (Rips.graph (Rips.sample T hT) hπ)) k := by
  obtain ⟨W, hW, nonneg, total, switch, near⟩ := sampleWeightsOn T hT cover
  let G := Rips.graph (Rips.sample T hT) hπ
  have lands (x : Rips.S k) : W x ∈ FlagComplex.points G := by
    refine ⟨⟨nonneg x, total x⟩, ?_⟩
    intro i j hi hj
    change Rips.θ i.val j.val ≤ a
    calc Rips.θ i.val j.val ≤ Rips.θ i.val x + Rips.θ x j.val := Rips.triangle _ _ _
         _ ≤ a := by rw [Rips.comm x j.val]; linarith [near x i hi, near x j hj]
  exact ⟨⟨fun x => ⟨W x, lands x⟩, hW.subtype_mk lands⟩,
    fun x => Subtype.ext (funext (switch x))⟩

/-- Lemma 4.1 of arXiv:2301.00246 for the free antipodal complex below π. -/
theorem coindexGE_sample_of_cover {k : ℕ} {a : ℝ} (h0 : 0 ≤ a) (hπ : a < Real.pi)
    (T : Finset (Rips.S k)) (hT : ∀ v ∈ T, -v ∈ T) (cover : ∀ x, ∃ v ∈ T, Rips.θ v x < a / 2) :
    CoindexGE (Rips.action (Rips.sample T hT) hπ h0) k :=
  FlagComplex.coindex_of_map (Rips.refl _ hπ h0) (Rips.refl _ hπ h0) id
    (fun _ _ h => h) (fun _ => rfl) (net_coordinates hπ T hT cover)

/-- A possibly discontinuous odd function respecting distances on one positive
source scale produces the corresponding upper bound on the critical scale. -/
theorem criticalScale_le_of_local {n k : ℕ} {V : Type*} (M : Rips.Model n V)
    (f : Rips.S k → V) (odd : ∀ x, f (-x) = M.s (f x))
    {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r)
    (localBound : ∀ x y, Rips.θ x y ≤ α → Rips.θ (M.v (f x)) (M.v (f y)) ≤ r) :
    criticalScale M k ≤ r := by
  by_cases hπ : r < Real.pi
  · let a := min α (Real.pi / 2)
    have pos : 0 < a := lt_min hα (half_pos Real.pi_pos)
    have small : a < Real.pi := (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
    obtain ⟨T, hT, cover⟩ := finite_symmetric_net k (half_pos pos)
    apply criticalScale_le_of_coindex hr hπ
    apply flag_coindex_map (Rips.refl (Rips.sample T hT) small pos.le) (Rips.refl M hπ hr)
      (fun i => f i.val) (fun i j h => localBound _ _ (le_trans h (min_le_left _ _)))
      (fun i => odd i.val)
    exact coindexGE_sample_of_cover pos.le small T hT cover
  · exact (criticalScale_le_pi M k).trans (le_of_not_gt hπ)

theorem cnk_le_of_local {n k : ℕ} (f : Rips.S k → Rips.S n) (odd : ∀ x, f (-x) = -f x)
    {α r : ℝ} (hα : 0 < α) (hr : 0 ≤ r) (localBound : ∀ x y, Rips.θ x y ≤ α → Rips.θ (f x) (f y) ≤ r) :
    cnk n k ≤ r := criticalScale_le_of_local (Rips.whole n) f odd hα hr localBound

/-- Below or at the target dimension, arbitrarily fine nets give critical angular scale zero. -/
theorem cnk_eq_zero_of_le {n k : ℕ} (h : k ≤ n) : cnk n k = 0 := by
  apply le_antisymm _ (cnk_nonneg n k)
  apply (cnk_mono_degree n h).trans
  by_contra! pos
  have small := cnk_le_of_local (n := n) id (fun _ => rfl) (half_pos pos) (half_pos pos).le
    (fun _ _ h => h)
  linarith

end TopComb.Rips
