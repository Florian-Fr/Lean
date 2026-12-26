module

public import TopComb.Billiards.HardBalls

/-!
# The nondegeneracy condition for systems of balls

The walls of the billiard that describes a system of balls satisfy the nondegeneracy condition, for
all `ε` and with an explicit constant (`isNondegenerateWith_ballWall`). If some pairs of balls
almost touch each other, then there is a configuration nearby in which these pairs meet: in every
group of balls that are connected by such pairs one chooses a ball and contracts the group towards
its center.

It follows that a system of balls in which only two pairs interact has a bounded number of
collisions in infinite time (`encard_collisionTimes_le_of_two_pairs`).

The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Exercise 9.4.3.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace TopComb.Billiards

theorem IsNondegenerateWith.comp {E : Type*} [NormedAddCommGroup E] {ι κ : Type*} {B : ι → Set E}
    {c ε₀ : ℝ} (h : IsNondegenerateWith B c ε₀) (f : κ → ι) :
    IsNondegenerateWith (fun k ↦ B (f k)) c ε₀ := by
  intro J hJ ε h0 h1 p hp
  obtain ⟨z, hz, hpz⟩ := h (f '' J) (hJ.image f) ε h0 h1 p (by
    rintro _ ⟨k, hk, rfl⟩
    exact hp k hk)
  rw [mem_iInter₂] at hz
  exact ⟨z, mem_iInter₂.2 fun k hk ↦ hz _ (mem_image_of_mem f hk), hpz⟩

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {m r : ι → ℝ}

/-- **The nondegeneracy condition for systems of balls** (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Exercise 9.4.3), with an explicit constant. Let the balls have masses at
least `μ` and radii between `R` and `ρ`. The condition holds for all `ε`, with the constant
`2 (n - 1) (ρ / R) √((∑ i, m i) / μ)`, where `n` is the number of balls. -/
theorem isNondegenerateWith_ballWall {R ρ μ : ℝ} (hμ : 0 < μ) (hmμ : ∀ i, μ ≤ m i) (hR : 0 < R)
    (hrR : ∀ i, R ≤ r i) (hrρ : ∀ i, r i ≤ ρ) (ε₀ : ℝ) :
    IsNondegenerateWith (ballWall V m r)
      (2 * (Fintype.card ι - 1) * (ρ / R) * √((∑ i, m i) / μ)) ε₀ := by
  classical
  rintro J ⟨p₀, -⟩ ε hε - x hx
  have hm (i : ι) : 0 < m i := hμ.trans_le (hmμ i)
  have hRρ : R ≤ ρ := (hrR p₀.1.1).trans (hrρ _)
  have hρ : 0 < ρ := hR.trans_le hRρ
  have hsμ : 0 < √μ := Real.sqrt_pos.2 hμ
  have hcard : (0 : ℝ) ≤ Fintype.card ι - 1 := by
    have : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨p₀.1.1⟩
    exact sub_nonneg.2 (by exact_mod_cast this)
  obtain ⟨a, rfl⟩ := configPoint_surjective hm x
  set δ := 2 * (ε / √μ) with hδ
  have hδ0 : 0 < δ := by positivity
  -- the pairs in `J` almost touch each other
  have hpair (p : BallPair ι) (hp : p ∈ J) :
      ‖a p.1.1 - a p.1.2‖ ≤ r p.1.1 + r p.1.2 + δ := by
    obtain ⟨y, hy, hxy⟩ := hx p hp
    obtain ⟨b, rfl⟩ := configPoint_surjective hm y
    rw [configPoint_mem_ballWall_iff hm, dist_eq_norm] at hy
    have h1 (i : ι) : ‖a i - b i‖ ≤ ε / √μ := by
      rw [le_div_iff₀ hsμ]
      have h2 := (PiLp.norm_apply_le (configPoint m a - configPoint m b) i).trans
        ((dist_eq_norm _ _).symm.le.trans hxy)
      rw [configPoint_sub, configPoint_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        at h2
      refine le_trans ?_ h2
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hmμ i)) (norm_nonneg _)
    have e : a p.1.1 - a p.1.2 = (a p.1.1 - b p.1.1) + (b p.1.1 - b p.1.2) -
        (a p.1.2 - b p.1.2) := by abel
    rw [e]
    linarith [norm_sub_le ((a p.1.1 - b p.1.1) + (b p.1.1 - b p.1.2)) (a p.1.2 - b p.1.2),
      norm_add_le (a p.1.1 - b p.1.1) (b p.1.1 - b p.1.2), h1 p.1.1, h1 p.1.2]
  -- the graph of these pairs
  let G : SimpleGraph ι := SimpleGraph.fromRel fun i j ↦ ∃ h : i < j, (⟨(i, j), h⟩ : BallPair ι) ∈ J
  have hadj {i j : ι} (h : G.Adj i j) : ‖a i - a j‖ ≤ 2 * ρ + δ := by
    rw [SimpleGraph.fromRel_adj] at h
    rcases h.2 with ⟨h', hp⟩ | ⟨h', hp⟩
    · linarith [hpair _ hp, hrρ i, hrρ j]
    · rw [norm_sub_rev]
      linarith [hpair _ hp, hrρ i, hrρ j]
  have hwalk {i j : ι} (w : G.Walk i j) : ‖a i - a j‖ ≤ w.length * (2 * ρ + δ) := by
    induction w with
    | nil => simp
    | @cons i k j h w ih =>
      rw [SimpleGraph.Walk.length_cons, ← sub_add_sub_cancel (a i) (a k) (a j)]
      push_cast
      linarith [norm_add_le (a i - a k) (a k - a j), hadj h]
  -- the chosen ball in every connected component
  let c : ι → ι := fun i ↦ (G.connectedComponentMk i).out
  have hc1 (i : ι) : G.Reachable (c i) i :=
    SimpleGraph.ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk i))
  have hc2 {i j : ι} (h : G.Adj i j) : c i = c j :=
    congrArg Quot.out (SimpleGraph.ConnectedComponent.sound h.reachable)
  have hci (i : ι) : ‖a i - a (c i)‖ ≤ (Fintype.card ι - 1) * (2 * ρ + δ) := by
    obtain ⟨w, hw⟩ := (hc1 i).exists_isPath
    rw [norm_sub_rev]
    refine (hwalk w).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have := hw.length_lt
    rw [le_sub_iff_add_le]
    exact_mod_cast this
  -- the contraction
  set l := 2 * R / (2 * R + δ) with hl
  have hl0 : 0 ≤ l := by positivity
  have hl1 : 1 - l = δ / (2 * R + δ) := by
    rw [hl]
    field_simp
    ring
  let b : ι → V := fun i ↦ a (c i) + l • (a i - a (c i))
  refine ⟨configPoint m b, mem_iInter₂.2 fun p hp ↦ ?_, ?_⟩
  · rw [configPoint_mem_ballWall_iff hm, dist_eq_norm]
    have h1 : G.Adj p.1.1 p.1.2 := by
      rw [SimpleGraph.fromRel_adj]
      exact ⟨p.2.ne, .inl ⟨p.2, hp⟩⟩
    have h2 : b p.1.1 - b p.1.2 = l • (a p.1.1 - a p.1.2) := by
      simp only [b, hc2 h1]
      module
    rw [h2, norm_smul, Real.norm_of_nonneg hl0]
    refine (mul_le_mul_of_nonneg_left (hpair p hp) hl0).trans ?_
    rw [hl, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hδ0.le (by linarith [hrR p.1.1, hrR p.1.2] :
      0 ≤ r p.1.1 + r p.1.2 - 2 * R)]
  · set D := (Fintype.card ι - 1) * (ρ / R) * δ with hD
    have hD0 : 0 ≤ D := by positivity
    have h1 (i : ι) : ‖(a - b) i‖ ≤ D := by
      have h2 : (a - b) i = (1 - l) • (a i - a (c i)) := by
        simp only [Pi.sub_apply, b]
        module
      have h3 : 0 ≤ 1 - l := by rw [hl1]; positivity
      have h4 : (1 - l) * (2 * ρ + δ) ≤ ρ / R * δ := by
        rw [hl1, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hR]
        nlinarith [mul_nonneg (mul_nonneg hδ0.le hδ0.le) (sub_nonneg.2 hRρ)]
      rw [h2, norm_smul, Real.norm_of_nonneg h3]
      calc (1 - l) * ‖a i - a (c i)‖ ≤ (1 - l) * ((Fintype.card ι - 1) * (2 * ρ + δ)) :=
            mul_le_mul_of_nonneg_left (hci i) h3
        _ = (Fintype.card ι - 1) * ((1 - l) * (2 * ρ + δ)) := by ring
        _ ≤ (Fintype.card ι - 1) * (ρ / R * δ) := mul_le_mul_of_nonneg_left h4 hcard
        _ = D := by rw [hD]; ring
    have hM : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ ↦ (hm i).le
    have h2 : dist (configPoint m a) (configPoint m b) ≤ √(∑ i, m i) * D := by
      rw [dist_eq_norm, configPoint_sub]
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [norm_sq_configPoint hm, mul_pow, Real.sq_sqrt hM, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (h1 i) 2) (hm i).le
    refine h2.trans (le_of_eq ?_)
    rw [hD, hδ, Real.sqrt_div hM]
    ring

/-- The walls of a system of balls satisfy the nondegeneracy condition. -/
theorem isNondegenerate_ballWall (hm : ∀ i, 0 < m i) (hr : ∀ i, 0 < r i) :
    IsNondegenerate (ballWall V m r) := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨0, 1, one_pos, fun J ⟨p, _⟩ ↦ h.elim p.1.1⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min m
    obtain ⟨j, hj⟩ := Finite.exists_min r
    obtain ⟨k, hk⟩ := Finite.exists_max r
    exact (isNondegenerateWith_ballWall (hm i) hi (hr j) hj hk 1).isNondegenerate one_pos

/-- **Two pairs of balls.** Consider a system of balls with masses at least `μ` and radii between
`R` and `ρ` in which only the two pairs `p` and `q` interact, for instance three balls of which the
first and the third do not meet. There is a bound for the number of collisions in infinite time that
depends only on the number of balls, the masses, and the radii. -/
theorem encard_collisionTimes_le_of_two_pairs {R ρ μ : ℝ} (hμ : 0 < μ) (hmμ : ∀ i, μ ≤ m i)
    (hR : 0 < R) (hrR : ∀ i, R ≤ r i) (hrρ : ∀ i, r i ≤ ρ) {p q : BallPair ι} {I : Set ℝ}
    (hI : I.OrdConnected) {γ : ℝ → PiLp 2 fun _ : ι ↦ V}
    (h : IsTrajectoryOn (fun k : Fin 2 ↦ ballWall V m r (![p, q] k)) γ I) :
    (collisionTimes γ I).encard ≤
      ⌊2 * (2 * (Fintype.card ι - 1) * (ρ / R) * √((∑ i, m i) / μ) + 1) ^ 2 + 4⌋₊ :=
  h.encard_collisionTimes_le_of_forall (by simp) (fun _ ↦ convex_ballWall _)
    (fun ε₀ ↦ (isNondegenerateWith_ballWall hμ hmμ hR hrR hrρ ε₀).comp _) hI

end TopComb.Billiards
