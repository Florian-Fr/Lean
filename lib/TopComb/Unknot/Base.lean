module

public import TopComb.Unknot.Glue

@[expose] public section

/-!
# The base case `P₀` (A2)

This file proves `P₀` (`TopComb.unknotBallStmt_zero`): a proper `(q, 0)` ball pair, that is, a PL
`q`-ball with a point of its interior, is standard. In fact it holds for every `q ≥ 1`, with no
codimension condition (`TopComb.IsProperBallPair.isStdBallPair_zero`). With E1 it gives `S₀`
(`TopComb.unknotSphereStmt_zero`) from local flatness and `BallComplementStmt`.

## Route

Transport the pair to the cross-polytope, where the point becomes an interior point `c`
(`‖c‖₁ < 1`). The cross-polytope is the cone from `c` on its boundary, and coning the identity of
the boundary from the apexes `0` and `c` (`PLEquiv.exists_coneExtension`) gives a PL
homeomorphism of the cross-polytope sending `0` to `c` (A2 (a)).

## References

* E. C. Zeeman, *Seminar on combinatorial topology*, IHES (1963), Ch. IV (the case `m = 0`).
* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology* (1972), Ch. 1
  (cones; any two interior points of a ball are related by a homeomorphism fixed on the boundary).
-/

noncomputable section

open Set TauCeti

namespace TopComb

variable {q : ℕ}

/-! ### The cross-polytope is the cone from any interior point -/

theorem l1Norm_add_le (x y : Fin q → ℝ) : l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  rw [l1Norm, l1Norm, l1Norm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le _ _

theorem l1Norm_convex (x y : Fin q → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    l1Norm (t • x + (1 - t) • y) ≤ t * l1Norm x + (1 - t) * l1Norm y := by
  refine (l1Norm_add_le _ _).trans_eq ?_
  rw [l1Norm_smul, l1Norm_smul, abs_of_nonneg ht0, abs_of_nonneg (by linarith)]

/-- The cross-polytope is the cone on its boundary from any interior point. -/
theorem coneSet_crossSphere_of_lt (hq : 0 < q) {c : Fin q → ℝ} (hc : l1Norm c < 1) :
    coneSet c (crossSphere q) = crossBall q := by
  ext x
  constructor
  · rintro ⟨y, hy, t, ht, rfl⟩
    rw [mem_crossBall]
    refine (l1Norm_convex y c ht.1 ht.2).trans ?_
    rw [(mem_crossSphere.1 hy)]
    nlinarith [ht.1, ht.2]
  · intro hx
    by_cases hxc : x = c
    · obtain ⟨y, hy⟩ := crossSphere_nonempty hq
      exact ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simp [hxc]⟩
    · -- the ray from `c` through `x` leaves the ball at some `y = c + s • (x - c)`, `s ≥ 1`
      have hd : 0 < l1Norm (x - c) :=
        lt_of_le_of_ne (l1Norm_nonneg _) (Ne.symm (mt l1Norm_eq_zero_iff.1 (sub_ne_zero.2 hxc)))
      set f : ℝ → ℝ := fun s => l1Norm (c + s • (x - c)) with hf
      have hfc : Continuous f :=
        continuous_l1Norm.comp (continuous_const.add (continuous_id.smul continuous_const))
      set s₁ : ℝ := max 1 (2 / l1Norm (x - c))
      have hs₁ : 1 ≤ s₁ := le_max_left _ _
      have hf1 : f 1 ≤ 1 := by simp only [hf, one_smul, add_sub_cancel]; exact hx
      have hfs₁ : 1 ≤ f s₁ := by
        have h1 : l1Norm (s₁ • (x - c)) ≤ l1Norm (c + s₁ • (x - c)) + l1Norm c := by
          have := l1Norm_add_le (c + s₁ • (x - c)) (-c)
          rw [show c + s₁ • (x - c) + -c = s₁ • (x - c) by abel] at this
          have hneg : l1Norm (-c) = l1Norm c := by simp [l1Norm]
          linarith
        rw [l1Norm_smul, abs_of_nonneg (by linarith)] at h1
        have h2 : 2 ≤ s₁ * l1Norm (x - c) := by
          have := le_max_right 1 (2 / l1Norm (x - c))
          calc (2 : ℝ) = 2 / l1Norm (x - c) * l1Norm (x - c) := by field_simp
            _ ≤ s₁ * l1Norm (x - c) := by gcongr
        simp only [hf]
        linarith
      obtain ⟨s, ⟨hs1, -⟩, hfs⟩ := intermediate_value_Icc hs₁ hfc.continuousOn ⟨hf1, hfs₁⟩
      have hs0 : 0 < s := by linarith
      refine ⟨c + s • (x - c), hfs, s⁻¹, ⟨inv_nonneg.2 hs0.le, inv_le_one_of_one_le₀ hs1⟩, ?_⟩
      rw [smul_add, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul, sub_smul, one_smul]
      abel

/-- The apex `c` with `‖c‖₁ < 1` sees the boundary of the cross-polytope injectively. -/
theorem isConeInjective_crossSphere_of_lt {c : Fin q → ℝ} (hc : l1Norm c < 1) :
    IsConeInjective c (crossSphere q) := by
  -- a point `c + λ • (y - c)` with `0 ≤ λ < 1`, `y` on the sphere, is not on the sphere
  have key : ∀ y ∈ crossSphere q, ∀ y' ∈ crossSphere q, ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
      y' - c = l • (y - c) → l = 1 := by
    intro y hy y' hy' l hl0 hl1 h
    by_contra hne
    have hl : l < 1 := lt_of_le_of_ne hl1 hne
    have hy'' : y' = l • y + (1 - l) • c := by
      rw [sub_eq_iff_eq_add] at h
      rw [h, smul_sub, sub_smul, one_smul]
      abel
    have := l1Norm_convex y c hl0 hl1
    rw [← hy'', mem_crossSphere.1 hy', mem_crossSphere.1 hy] at this
    nlinarith
  intro y hy y' hy' t ht t' ht' h
  have h' : t • (y - c) = t' • (y' - c) := by
    rw [smul_sub, smul_sub]
    have := congrArg (· - c) h
    rw [show t • y + (1 - t) • c - c = t • y - t • c by rw [sub_smul, one_smul]; abel,
      show t' • y' + (1 - t') • c - c = t' • y' - t' • c by rw [sub_smul, one_smul]; abel] at this
    exact this
  have hyc : y ≠ c := fun hyc => by
    rw [hyc, mem_crossSphere] at hy
    linarith
  have hy'c : y' ≠ c := fun hyc => by
    rw [hyc, mem_crossSphere] at hy'
    linarith
  rcases eq_or_lt_of_le ht.1 with ht0 | ht0
  · subst ht0
    rw [zero_smul, eq_comm, smul_eq_zero] at h'
    rcases h' with h' | h'
    · exact Or.inl ⟨rfl, h'⟩
    · exact absurd (sub_eq_zero.1 h') hy'c
  rcases eq_or_lt_of_le ht'.1 with ht0' | ht0'
  · subst ht0'
    rw [zero_smul, smul_eq_zero] at h'
    rcases h' with h' | h'
    · exact absurd h' ht0.ne'
    · exact absurd (sub_eq_zero.1 h') hyc
  rcases le_total t t' with htt | htt
  · have h1 : y' - c = (t / t') • (y - c) := by
      rw [div_eq_inv_mul, ← smul_smul, h', smul_smul, inv_mul_cancel₀ ht0'.ne', one_smul]
    have := key y hy y' hy' (t / t') (div_nonneg ht0.le ht0'.le) ((div_le_one ht0').2 htt) h1
    have htt' : t = t' := by
      rw [div_eq_one_iff_eq ht0'.ne'] at this
      exact this
    subst htt'
    refine Or.inr ⟨rfl, ?_⟩
    rw [this, one_smul] at h1
    exact (sub_left_inj.1 h1).symm
  · have h1 : y - c = (t' / t) • (y' - c) := by
      rw [div_eq_inv_mul, ← smul_smul, ← h', smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
    have := key y' hy' y hy (t' / t) (div_nonneg ht0'.le ht0.le) ((div_le_one ht0).2 htt) h1
    have htt' : t' = t := by
      rw [div_eq_one_iff_eq ht0.ne'] at this
      exact this
    subst htt'
    refine Or.inr ⟨rfl, ?_⟩
    rw [this, one_smul] at h1
    exact sub_left_inj.1 h1

/-- **A2 (a)**: a PL homeomorphism of the cross-polytope moving `0` to any interior point `c`. -/
theorem exists_plEquiv_crossBall_apex (hq : 0 < q) {c : Fin q → ℝ} (hc : l1Norm c < 1) :
    ∃ Ψ : PLEquiv (crossBall q) (crossBall q),
      (Ψ.toHomeomorph ⟨0, by simp [mem_crossBall, l1Norm_zero]⟩ : Fin q → ℝ) = c := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  obtain ⟨Φ, hΦ⟩ := (PLEquiv.refl (crossSphere (m + 1))).exists_coneExtension
    (isPLSphere_crossSphere m) (isConeInjective_zero_crossSphere (m + 1))
    (isConeInjective_crossSphere_of_lt hc)
  have hX := coneSet_zero_crossSphere (q := m + 1) (Nat.succ_pos m)
  have hY := coneSet_crossSphere_of_lt (Nat.succ_pos m) hc
  refine ⟨Φ.cast hX hY, ?_⟩
  rw [PLEquiv.cast_apply]
  obtain ⟨y, hy⟩ := crossSphere_nonempty (q := m + 1) (Nat.succ_pos m)
  have hy0 : (0 : ℝ) • y + (1 - (0 : ℝ)) • (0 : Fin (m + 1) → ℝ) ∈ coneSet 0 (crossSphere (m + 1)) :=
    ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have := hΦ y hy 0 ⟨le_rfl, zero_le_one⟩ hy0
  simp only [zero_smul, sub_zero, one_smul, zero_add] at this hy0
  exact this

/-! ### `P₀` -/

section Zero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open TopComb in
theorem unitCube_zero_eq_univ : unitCube 0 = univ :=
  eq_univ_of_forall fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨le_rfl, zero_le_one⟩

/-- A PL `0`-ball is a point. -/
theorem IsPLBallE.eq_singleton_of_zero {D : Set E} (hD : IsPLBallE 0 D) : ∃ d, D = {d} := by
  obtain ⟨e⟩ := hD
  have h0 : (0 : Fin 0 → ℝ) ∈ TopComb.unitCube 0 := by
    rw [unitCube_zero_eq_univ]
    exact mem_univ _
  refine ⟨e.toHomeomorph ⟨0, h0⟩, Set.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · have : e.toHomeomorph.symm ⟨y, hy⟩ = ⟨0, h0⟩ := Subtype.ext (Subsingleton.elim _ _)
    rw [← this]
    simp
  · rw [hy]
    exact Subtype.coe_prop _

/-- The boundary of a PL `0`-ball is empty. -/
theorem plBoundary_zero (D : Set E) : plBoundary 0 D = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy => ?_
  obtain ⟨e, z, hz, -⟩ := hy
  have h0 : frontier (TopComb.unitCube 0) = ∅ := by
    rw [unitCube_zero_eq_univ, frontier_univ]
  rw [h0] at hz
  exact hz

/-- **`P₀` for one pair** (A2 (b)): a proper `(q, 0)` ball pair, `q ≥ 1`, is standard. -/
theorem IsProperBallPair.isStdBallPair_zero (hq : 0 < q) {B D : Set E}
    (h : IsProperBallPair q 0 B D) : IsStdBallPair q 0 B D := by
  obtain ⟨⟨hB, hD, hDB⟩, hprop⟩ := h
  obtain ⟨d, rfl⟩ := hD.eq_singleton_of_zero
  rw [plBoundary_zero] at hprop
  have hdB : d ∈ B := hDB rfl
  have hd : d ∉ plBoundary q B := fun hd => by
    have : d ∈ ({d} : Set E) ∩ plBoundary q B := ⟨rfl, hd⟩
    rw [hprop] at this
    exact this
  obtain ⟨e₀⟩ := hB
  obtain ⟨ec⟩ := isPLBall_crossBall q
  let e := ec.symm.trans e₀
  set c := e.toHomeomorph.symm ⟨d, hdB⟩ with hc
  have hc1 : l1Norm (c : Fin q → ℝ) < 1 := by
    refine lt_of_le_of_ne c.2 fun h1 => hd ?_
    have := (e.mapsPair_crossSphere_plBoundary c).2 h1
    rwa [hc, Homeomorph.apply_symm_apply] at this
  obtain ⟨Ψ, hΨ⟩ := exists_plEquiv_crossBall_apex hq hc1
  refine ⟨Nat.zero_le q, hDB, Ψ.trans e, fun x => ?_⟩
  rw [coordSub_zero, mem_singleton_iff, mem_singleton_iff]
  show (e.toHomeomorph (Ψ.toHomeomorph x) : E) = d ↔ _
  constructor
  · intro hx
    have h1 : e.toHomeomorph (Ψ.toHomeomorph x) = ⟨d, hdB⟩ := Subtype.ext hx
    rw [← Homeomorph.eq_symm_apply, ← hc] at h1
    have h2 : Ψ.toHomeomorph x = Ψ.toHomeomorph ⟨0, by simp [mem_crossBall, l1Norm_zero]⟩ :=
      Subtype.ext (h1.trans (Subtype.ext hΨ).symm |> congrArg Subtype.val)
    exact congrArg Subtype.val (Ψ.toHomeomorph.injective h2)
  · intro hx
    have : x = ⟨0, by simp [mem_crossBall, l1Norm_zero]⟩ := Subtype.ext hx
    rw [this]
    have h1 : Ψ.toHomeomorph ⟨0, by simp [mem_crossBall, l1Norm_zero]⟩ = c := Subtype.ext hΨ
    rw [h1, hc, Homeomorph.apply_symm_apply]

end Zero

/-- **`P₀`** (A2 (b), the base of Zeeman's induction). -/
theorem unknotBallStmt_zero : UnknotBallStmt 0 := fun q hq E _ _ _ _ _ h =>
  h.isStdBallPair_zero (by omega)

/-- **`S₀`** (A2 (d)) from local flatness of `(q, 0)` sphere pairs (B3 at `n = 0`) and the
complement of a ball in a sphere (RS 3.13), through E1. -/
theorem unknotSphereStmt_zero (hLF : LocallyFlatSphereStmt 0) (hBC : BallComplementStmt) :
    UnknotSphereStmt 0 :=
  unknotSphereStmt_of unknotBallStmt_zero hLF hBC

end TopComb
