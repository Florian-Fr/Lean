module

public import TopComb.TverbergNumbers.CountPrime
public import TopComb.TverbergNumbers.SelectionPosition
public import TopComb.TverbergNumbers.SelectionRounding

/-!
# Tverberg labelings with small parts

Let `p` be a prime, `n = (d + 1) (p - 1)`, and let `f` be a continuous map from the simplex with the
vertices `0, …, n` to `ℝ^d`.

* `exists_approximation`: there are continuous maps arbitrarily close to `f` all of whose Tverberg
  labelings have at most `d + 1` vertices of every label;
* `exists_forall_isGood_of_close`: the Tverberg labelings of all maps close to `f` are Tverberg
  labelings of `f`;
* `mul_div_pi_pow_le_card_isGood_small`: hence for an odd prime the lower bound for the number of
  Tverberg labelings of `f` holds for the labelings with at most `d + 1` vertices of every label.

The approximating maps are the piecewise linear maps of `roundAverage` with generic values at the
nodes. If one part of a partition into `p` parts has more than `d + 1` vertices, the other parts
have at most `(d + 1) (p - 2)` vertices, and generic linear images of `p - 1` disjoint sets of at
most this total number of points have convex hulls without a common point.
-/

@[expose] public section

noncomputable section

namespace TopComb.TverbergNumbers

open Finset ManyTverberg Classical

variable {n d p : ℕ}

/-- The map given by generic values at the nodes is close to `f`, and its Tverberg labelings have at
most `d + 1` vertices of every label. -/
theorem exists_approximation [NeZero p] (hn : n = (d + 1) * (p - 1))
    {f : (Fin (n + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (Simplex n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f' : (Fin (n + 1) → ℝ) → Fin d → ℝ, Continuous f' ∧
      (∀ x ∈ Simplex n, dist (f' x) (f x) < ε) ∧
      ∀ s : Fin (n + 1) → Cp p, IsGood f' s → ∀ i, (univ.filter fun v => s v = i).card ≤ d + 1 := by
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Simplex n).uniformContinuousOn_of_continuous hf) (ε / 2) (half_pos hε)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  set N := m + 1 with hNdef
  have hN : 0 < N := Nat.succ_pos m
  obtain ⟨y, hyε, hgen⟩ := exists_dist_lt_forall_not_common (κ := Cp p)
    (fun u : Fin (n + 1) → Fin (N + 1) => f (nodePoint u)) (half_pos hε)
  refine ⟨roundAverage y, continuous_roundAverage y, fun x hx => ?_, fun s hs i₀ => ?_⟩
  · refine convexHull_min (t := Metric.ball (f x) ε) ?_ (convex_ball _ _)
      (roundAverage_mem_convexHull y x)
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨θ, hθ, rfl⟩ := (mem_filter.mp (mem_coe.mp hu)).2
    have h1 : dist (y (roundNode N θ x)) (f (nodePoint (roundNode N θ x))) < ε / 2 :=
      (dist_le_pi_dist y (fun u => f (nodePoint u)) _).trans_lt hyε
    have h2 : dist (nodePoint (roundNode N θ x)) x < δ := by
      refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).mpr fun i => ?_) hm
      rw [Real.dist_eq]
      refine (abs_nodePoint_sub_le hx hN θ i).trans_eq ?_
      rw [hNdef]
      push_cast
      rfl
    have h3 := hfδ _ (nodePoint_roundNode_mem hx hN hθ) _ hx h2
    rw [Metric.mem_ball]
    linarith [dist_triangle (y (roundNode N θ x)) (f (nodePoint (roundNode N θ x))) (f x)]
  · by_contra! hcard
    obtain ⟨w, hw⟩ := hs
    have hx : ∀ i : Cp p, ∃ x ∈ face (univ.filter fun v => s v = i), roundAverage y x = w :=
      fun i => Set.mem_iInter.mp hw i
    choose x hxF hxw using hx
    have hsupp (i : Cp p) {v : Fin (n + 1)} (hv : x i v ≠ 0) : s v = i :=
      (mem_filter.mp ((hxF i).2 (mem_supp.mpr hv))).2
    have hcardU : (univ : Finset (Cp p)).card = p := by
      rw [card_univ, Fintype.card_multiplicative, ZMod.card]
    have hsum : ∑ i : Cp p, (univ.filter fun v => s v = i).card = n + 1 := by
      rw [← card_eq_sum_card_fiberwise (fun _ _ => mem_coe.mpr (mem_univ _)), card_univ,
        Fintype.card_fin]
    rw [← add_sum_erase _ _ (mem_univ i₀)] at hsum
    have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    have hJcard : (univ.erase i₀).card = p - 1 := by rw [card_erase_of_mem (mem_univ _), hcardU]
    have hJ : (univ.erase i₀).Nonempty := by
      rw [← card_pos, hJcard]
      by_contra h
      have h0 : p - 1 = 0 := by omega
      rw [h0, mul_zero] at hn
      omega
    refine hgen (univ.erase i₀) (fun i => roundNodes N (x i)) hJ
      (fun i _ => roundNodes_nonempty) ?_ ?_ ⟨w, fun i _ => ?_⟩
    · intro i _ j _ hij
      refine disjoint_left.mpr fun u hu hu' => hij ?_
      obtain ⟨θ, hθ, rfl⟩ := (mem_filter.mp hu).2
      obtain ⟨θ', -, h⟩ := (mem_filter.mp hu').2
      obtain ⟨v, -, hv⟩ : ∃ v ∈ univ, (roundNode N θ (x i) v : ℕ) ≠ 0 := by
        refine exists_ne_zero_of_sum_ne_zero ?_
        rw [sum_roundNode (hxF i).1 hθ]
        exact hN.ne'
      have h1 := hsupp i (ne_zero_of_roundNode (hxF i).1 hv)
      have h2 := hsupp j (ne_zero_of_roundNode (hxF j).1 (h ▸ hv))
      exact h1.symm.trans h2
    · have h1 : ∑ i ∈ univ.erase i₀, (roundNodes N (x i)).card ≤
          ∑ i ∈ univ.erase i₀, (univ.filter fun v => s v = i).card :=
        sum_le_sum fun i _ => (card_roundNodes_le (hxF i).1).trans (card_le_card (hxF i).2)
      rw [hJcard, ← hn]
      omega
    · rw [← hxw i]
      exact roundAverage_mem_convexHull y (x i)

/-- The Tverberg labelings of all maps close to `f` are Tverberg labelings of `f`. -/
theorem exists_forall_isGood_of_close [NeZero p] {f : (Fin (n + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (Simplex n)) : ∃ ε : ℝ, 0 < ε ∧ ∀ f' : (Fin (n + 1) → ℝ) → Fin d → ℝ,
      (∀ x ∈ Simplex n, dist (f' x) (f x) < ε) →
      ∀ s : Fin (n + 1) → Cp p, IsGood f' s → IsGood f s := by
  have key (s : Fin (n + 1) → Cp p) : ∃ ε : ℝ, 0 < ε ∧ ∀ f' : (Fin (n + 1) → ℝ) → Fin d → ℝ,
      (∀ x ∈ Simplex n, dist (f' x) (f x) < ε) → IsGood f' s → IsGood f s := by
    by_cases hs : IsGood f s
    · exact ⟨1, one_pos, fun _ _ _ => hs⟩
    let K : Set (Cp p → Fin (n + 1) → ℝ) :=
      Set.pi Set.univ fun i => face (univ.filter fun v => s v = i)
    have hK : IsCompact K := isCompact_univ_pi fun i => isCompact_face _
    have hKS {x : Cp p → Fin (n + 1) → ℝ} (hx : x ∈ K) (i : Cp p) : x i ∈ Simplex n :=
      (hx i (Set.mem_univ i)).1
    let g : (Cp p → Fin (n + 1) → ℝ) → ℝ := fun x =>
      dist (fun i => f (x i)) fun _ : Cp p => f (x 1)
    have hfi (i : Cp p) : ContinuousOn (fun x : Cp p → Fin (n + 1) → ℝ => f (x i)) K :=
      hf.comp (continuous_apply i).continuousOn fun x hx => hKS hx i
    have hg : ContinuousOn g K :=
      continuous_dist.comp_continuousOn
        ((continuousOn_pi.mpr hfi).prodMk (continuousOn_pi.mpr fun _ => hfi 1))
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · refine ⟨1, one_pos, fun f' _ ⟨w, hw⟩ => ?_⟩
      choose x hx _ using fun i => Set.mem_iInter.mp hw i
      have : x ∈ K := fun i _ => hx i
      rw [hKe] at this
      exact this.elim
    · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne hg
      have hpos : 0 < g x₀ := by
        refine dist_pos.mpr fun h => hs ⟨f (x₀ 1), Set.mem_iInter.mpr fun i =>
          ⟨x₀ i, hx₀ i (Set.mem_univ i), congrFun h i⟩⟩
      refine ⟨g x₀ / 2, half_pos hpos, fun f' hf' ⟨w, hw⟩ => ?_⟩
      choose x hx hxw using fun i => Set.mem_iInter.mp hw i
      have hxK : x ∈ K := fun i _ => hx i
      have hlt : g x < g x₀ := by
        refine (dist_pi_lt_iff hpos).mpr fun i => ?_
        have h1 := hf' _ (hKS hxK i)
        have h2 := hf' _ (hKS hxK 1)
        rw [hxw i] at h1
        rw [hxw 1] at h2
        rw [dist_comm] at h1
        linarith [dist_triangle (f (x i)) w (f (x 1))]
      exact absurd (hmin hxK) (not_le.mpr hlt)
  choose ε hε hgood using key
  obtain ⟨s₀, -, hs₀⟩ := exists_min_image univ ε univ_nonempty
  exact ⟨ε s₀, hε s₀, fun f' hf' s hs => hgood s f'
    (fun x hx => (hf' x hx).trans_le (hs₀ s (mem_univ s))) hs⟩

/-- For an odd prime `p` there are at least `p (p / π) ^ n` Tverberg labelings of the `n + 1`
vertices, `n = (d + 1) (p - 1)`, with at most `d + 1` vertices of every label. -/
theorem mul_div_pi_pow_le_card_isGood_small [Fact p.Prime] (hp : p ≠ 2)
    (hn : n = (d + 1) * (p - 1)) {f : (Fin (n + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (Simplex n)) :
    p * ((p : ℝ) / Real.pi) ^ n ≤ ((univ.filter fun s : Fin (n + 1) → Cp p =>
      IsGood f s ∧ ∀ i, (univ.filter fun v => s v = i).card ≤ d + 1).card : ℝ) := by
  obtain ⟨ε, hε, hclose⟩ := exists_forall_isGood_of_close (p := p) hf
  obtain ⟨f', hf', hf'ε, hsmall⟩ := exists_approximation (p := p) hn hf hε
  refine (mul_div_pi_pow_le_card_isGood hp hn hf'.continuousOn).trans ?_
  refine Nat.cast_le.mpr (card_le_card fun s hs => ?_)
  have hs' := (mem_filter.mp hs).2
  exact mem_filter.mpr ⟨mem_univ _, hclose f' hf'ε s hs', hsmall s hs'⟩

end TopComb.TverbergNumbers
