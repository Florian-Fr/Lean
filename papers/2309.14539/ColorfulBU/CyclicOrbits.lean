module

public import ColorfulBU.CyclicCovers

@[expose] public section

/-!
# Orbits collapsed by a map from a `ℤ/p`-sphere

Corollary 6.4 and Remark 6.5 of arXiv:2309.14539. For `f : X → ℝᵈ` with `X ≅ Sⁿ`,
`n = (p − 1)d − 1`, let `A_i` be the points `x` where coordinate `i` has the largest spread on
the orbit of `x` and `f_i` takes its orbit maximum at `x`. These closed sets cover `X` with
their translates. Either some `A_i` has a whole orbit, and `f` is constant on it, or
Theorem 6.2 for `s = 1` gives an orbit on which `p − 1` points attain every coordinate maximum.
For `X ≅ Sⁿ` with `n ≥ (p − 1)d`, Remark 6.3 leaves only the first case: `f` collapses an orbit.
-/

noncomputable section

open Finset TopComb TopComb.Examples TopComb.JoinSphere
open scoped Pointwise

namespace ColorfulBU

variable {p d n : ℕ} [Fact p.Prime] {X : Type*} [MulAction (Cyc p) X]

variable (p) in
/-- Orbit maximum of the coordinate `i`. -/
def orbitMax (f : X → Fin d → ℝ) (i : Fin d) (x : X) : ℝ :=
  univ.sup' univ_nonempty fun k : ZMod p => f (Multiplicative.ofAdd k • x) i

variable (p) in
/-- Orbit minimum of the coordinate `i`. -/
def orbitMin (f : X → Fin d → ℝ) (i : Fin d) (x : X) : ℝ :=
  univ.inf' univ_nonempty fun k : ZMod p => f (Multiplicative.ofAdd k • x) i

variable (p) in
/-- Spread of the coordinate `i` on the orbit. -/
def spread (f : X → Fin d → ℝ) (i : Fin d) (x : X) : ℝ := orbitMax p f i x - orbitMin p f i x

theorem sup'_add_right (φ : ZMod p → ℝ) (c : ZMod p) :
    univ.sup' univ_nonempty (fun k => φ (k + c)) = univ.sup' univ_nonempty φ := by
  refine le_antisymm (sup'_le _ _ fun k _ => le_sup' φ (mem_univ _)) (sup'_le _ _ fun k _ => ?_)
  have := le_sup' (fun k => φ (k + c)) (mem_univ (k - c))
  simp only [sub_add_cancel] at this
  exact this

theorem inf'_add_right (φ : ZMod p → ℝ) (c : ZMod p) :
    univ.inf' univ_nonempty (fun k => φ (k + c)) = univ.inf' univ_nonempty φ := by
  refine le_antisymm (le_inf' _ _ fun k _ => ?_) (le_inf' _ _ fun k _ => inf'_le φ (mem_univ _))
  have := inf'_le (fun k => φ (k + c)) (mem_univ (k - c))
  simp only [sub_add_cancel] at this
  exact this

theorem ofAdd_smul_smul (k c : ZMod p) (x : X) :
    Multiplicative.ofAdd k • Multiplicative.ofAdd c • x = Multiplicative.ofAdd (k + c) • x := by
  rw [smul_smul, ← ofAdd_add]

theorem orbitMax_smul (f : X → Fin d → ℝ) (i : Fin d) (c : ZMod p) (x : X) :
    orbitMax p f i (Multiplicative.ofAdd c • x) = orbitMax p f i x := by
  simp only [orbitMax, ofAdd_smul_smul]
  exact sup'_add_right (fun k => f (Multiplicative.ofAdd k • x) i) c

theorem orbitMin_smul (f : X → Fin d → ℝ) (i : Fin d) (c : ZMod p) (x : X) :
    orbitMin p f i (Multiplicative.ofAdd c • x) = orbitMin p f i x := by
  simp only [orbitMin, ofAdd_smul_smul]
  exact inf'_add_right (fun k => f (Multiplicative.ofAdd k • x) i) c

theorem spread_smul (f : X → Fin d → ℝ) (i : Fin d) (c : ZMod p) (x : X) :
    spread p f i (Multiplicative.ofAdd c • x) = spread p f i x := by
  rw [spread, spread, orbitMax_smul, orbitMin_smul]

theorem le_orbitMax (f : X → Fin d → ℝ) (i : Fin d) (k : ZMod p) (x : X) :
    f (Multiplicative.ofAdd k • x) i ≤ orbitMax p f i x :=
  le_sup' (fun k : ZMod p => f (Multiplicative.ofAdd k • x) i) (mem_univ k)

theorem orbitMin_le (f : X → Fin d → ℝ) (i : Fin d) (k : ZMod p) (x : X) :
    orbitMin p f i x ≤ f (Multiplicative.ofAdd k • x) i :=
  inf'_le (fun k : ZMod p => f (Multiplicative.ofAdd k • x) i) (mem_univ k)

variable (p) in
/-- Points where coordinate `i` has the largest spread and its orbit maximum. -/
def maxSet (f : X → Fin d → ℝ) (i : Fin d) : Set X :=
  {x | (∀ j, spread p f j x ≤ spread p f i x) ∧
    ∀ k : ZMod p, f (Multiplicative.ofAdd k • x) i ≤ f x i}

theorem mem_maxSet_iff_max {f : X → Fin d → ℝ} {i : Fin d} {x : X} :
    x ∈ maxSet p f i ↔ (∀ j, spread p f j x ≤ spread p f i x) ∧ f x i = orbitMax p f i x := by
  refine and_congr_right fun _ => ⟨fun h => le_antisymm ?_ (sup'_le _ _ fun k _ => h k),
    fun h k => h ▸ le_orbitMax f i k x⟩
  simpa using le_orbitMax f i (0 : ZMod p) x

/-- A point of `⋂_c c • A_i` (the sets of `maxSet`) has its whole orbit mapped to one point:
`f_i` is constant on the orbit, and no coordinate spreads more than `f_i`. -/
theorem orbit_const_of_mem_iInter {f : X → Fin d → ℝ} {i : Fin d} {x : X}
    (hx : x ∈ ⋂ c : ZMod p, Multiplicative.ofAdd c • maxSet p f i) (k : ZMod p) :
    f (Multiplicative.ofAdd k • x) = f x := by
  rw [Set.mem_iInter] at hx
  have hmax : ∀ k : ZMod p, f (Multiplicative.ofAdd k • x) i = orbitMax p f i x := fun k => by
    have := (mem_maxSet_iff_max.mp ((Set.mem_smul_set_iff_inv_smul_mem).mp (hx (-k)))).2
    rwa [← ofAdd_neg, neg_neg, orbitMax_smul] at this
  have hi0 : spread p f i x = 0 := by
    obtain ⟨k, -, hk⟩ := exists_mem_eq_inf' univ_nonempty
      (fun k : ZMod p => f (Multiplicative.ofAdd k • x) i)
    rw [spread, orbitMin, hk, hmax, sub_self]
  have hsp := (mem_maxSet_iff_max.mp (by simpa using hx 0)).1
  funext j
  have h0 : spread p f j x = 0 := le_antisymm (hi0 ▸ hsp j)
    (sub_nonneg.mpr ((orbitMin_le f j (0 : ZMod p) x).trans (le_orbitMax f j (0 : ZMod p) x)))
  have h1 := orbitMin_le f j k x
  have h2 := le_orbitMax f j k x
  have h3 := orbitMin_le f j (0 : ZMod p) x
  have h4 := le_orbitMax f j (0 : ZMod p) x
  simp only [spread] at h0
  simp only [ofAdd_zero, one_smul] at h3 h4
  linarith

variable [TopologicalSpace X] [ContinuousConstSMul (Cyc p) X]

theorem continuous_orbitMax {f : X → Fin d → ℝ} (hf : Continuous f) (i : Fin d) :
    Continuous (orbitMax p f i) :=
  Continuous.finset_sup'_apply _ fun _ _ =>
    (continuous_apply i).comp (hf.comp (continuous_const_smul _))

theorem continuous_orbitMin {f : X → Fin d → ℝ} (hf : Continuous f) (i : Fin d) :
    Continuous (orbitMin p f i) :=
  Continuous.finset_inf'_apply _ fun _ _ =>
    (continuous_apply i).comp (hf.comp (continuous_const_smul _))

theorem continuous_spread {f : X → Fin d → ℝ} (hf : Continuous f) (i : Fin d) :
    Continuous (spread p f i) :=
  (continuous_orbitMax hf i).sub (continuous_orbitMin hf i)

theorem isClosed_maxSet {f : X → Fin d → ℝ} (hf : Continuous f) (i : Fin d) :
    IsClosed (maxSet p f i) := by
  simp only [maxSet, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun j => isClosed_le (continuous_spread hf j)
    (continuous_spread hf i)).inter (isClosed_iInter fun k => isClosed_le ?_ ?_)
  · exact (continuous_apply i).comp (hf.comp (continuous_const_smul _))
  · exact (continuous_apply i).comp hf

omit [TopologicalSpace X] [ContinuousConstSMul (Cyc p) X] in
theorem maxSet_cover [NeZero d] (f : X → Fin d → ℝ) (x : X) :
    ∃ (i : Fin d) (c : ZMod p), x ∈ Multiplicative.ofAdd c • maxSet p f i := by
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun j => spread p f j x) univ_nonempty
  obtain ⟨k, -, hk⟩ := exists_max_image univ
    (fun k : ZMod p => f (Multiplicative.ofAdd k • x) i) univ_nonempty
  refine ⟨i, -k, ?_⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem, ← ofAdd_neg, neg_neg]
  refine ⟨fun j => ?_, fun k' => ?_⟩
  · rw [spread_smul, spread_smul]
    exact hi j (mem_univ j)
  · rw [ofAdd_smul_smul]
    exact hk _ (mem_univ _)

/-- **Corollary 6.4** of arXiv:2309.14539. Let `X ≅ Sⁿ`, `n = (p − 1)d − 1`, carry a continuous
`ℤ/p`-action and let `f : X → ℝᵈ` be continuous. Some orbit `x, s x, …, s^{p−1} x` has `p − 1`
points mapped to one point `y` and the remaining point `s^{−1} x` mapped to `y − (α, …, α)`, with
`α ≥ 0`. -/
theorem corollary_6_4 [NeZero d] (e : X ≃ₜ Sphere ((p - 1) * d - 1)) (f : X → Fin d → ℝ)
    (hf : Continuous f) :
    ∃ (x : X) (y : Fin d → ℝ) (α : ℝ), 0 ≤ α ∧
      (∀ k : ZMod p, k ≠ -1 → f (Multiplicative.ofAdd k • x) = y) ∧
      f (Multiplicative.ofAdd (-1 : ZMod p) • x) = fun i => y i - α := by
  have hspread0 : ∀ i x, 0 ≤ spread p f i x := fun i x =>
    sub_nonneg.mpr ((orbitMin_le f i (0 : ZMod p) x).trans (le_orbitMax f i (0 : ZMod p) x))
  by_cases horb : ∃ i, (⋂ c : ZMod p, Multiplicative.ofAdd c • maxSet p f i).Nonempty
  · obtain ⟨i, x, hx⟩ := horb
    have hconst := orbit_const_of_mem_iInter hx
    exact ⟨x, f x, 0, le_rfl, fun k _ => hconst k, by rw [hconst]; simp⟩
  push Not at horb
  have hempty : ∀ i, ⋂ c : ZMod p, Multiplicative.ofAdd c • maxSet p f i = ∅ := horb
  obtain ⟨x, hx⟩ := theorem_6_2 e (maxSet p f) (isClosed_maxSet hf) (maxSet_cover f) hempty
    fun _ => 1
  have hmem : ∀ k : ZMod p, k ≠ -1 → ∀ i, Multiplicative.ofAdd k • x ∈ maxSet p f i := by
    intro k hk i
    have := (Set.mem_smul_set_iff_inv_smul_mem).mp (hx i (-k) (fun h => hk (by
      rw [← neg_neg k, h])))
    rwa [← ofAdd_neg, neg_neg] at this
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hspread : ∀ i j, spread p f i x = spread p f j x := fun i j => by
    have hi := (hmem 0 h1.symm i).1 j
    have hj := (hmem 0 h1.symm j).1 i
    rw [spread_smul, spread_smul] at hi hj
    exact le_antisymm hj hi
  let D := spread p f 0 x
  have hval : ∀ k : ZMod p, k ≠ -1 → ∀ i, f (Multiplicative.ofAdd k • x) i = orbitMax p f i x := by
    intro k hk i
    have := (mem_maxSet_iff_max.mp (hmem k hk i)).2
    rwa [orbitMax_smul] at this
  refine ⟨x, fun i => orbitMax p f i x, D, hspread0 0 x, fun k hk => funext (hval k hk), ?_⟩
  funext i
  have hD : spread p f i x = D := hspread i 0
  obtain ⟨k, -, hk⟩ := exists_mem_eq_inf' univ_nonempty
    (fun k : ZMod p => f (Multiplicative.ofAdd k • x) i)
  have hlo := orbitMin_le f i (-1 : ZMod p) x
  have hhi := le_orbitMax f i (-1 : ZMod p) x
  simp only [spread] at hD
  rw [orbitMin] at hD hlo
  by_cases hk1 : k = -1
  · subst hk1
    rw [hk] at hD hlo
    linarith
  · rw [hk, hval k hk1] at hD hlo
    linarith

/-- **Remark 6.5** of arXiv:2309.14539. For `p = 2`, an odd continuous map `f : X → ℝᵈ` from
`X ≅ S^{d−1}` with an involution hits the diagonal. -/
theorem remark_6_5 {X : Type*} [TopologicalSpace X] [MulAction (Cyc 2) X]
    [ContinuousConstSMul (Cyc 2) X] [NeZero d] (e : X ≃ₜ Sphere (d - 1)) (f : X → Fin d → ℝ)
    (hf : Continuous f) (hodd : ∀ x, f (Multiplicative.ofAdd (1 : ZMod 2) • x) = -f x) :
    ∃ (x : X) (a : ℝ), f x = fun _ => a := by
  have e' : X ≃ₜ Sphere ((2 - 1) * d - 1) := by rwa [show (2 - 1) * d - 1 = d - 1 by omega]
  obtain ⟨x, y, α, -, hy, hlast⟩ := corollary_6_4 (p := 2) e' f hf
  have h0 : f x = y := by simpa using hy 0 (by decide)
  have hm : (-1 : ZMod 2) = 1 := by decide
  rw [hm, hodd, h0] at hlast
  refine ⟨x, α / 2, ?_⟩
  funext i
  have := congrFun hlast i
  simp only [Pi.neg_apply] at this
  rw [h0]
  linarith

/-- **Remark 6.5**, second claim (Bourgin–Yang): let `X ≅ Sⁿ` with `n ≥ (p − 1)d` carry a
continuous `ℤ/p`-action. Every continuous `f : X → ℝᵈ` maps some whole orbit to one point. -/
theorem remark_6_5_orbit [NeZero d] (hn : (p - 1) * d ≤ n) (e : X ≃ₜ Sphere n)
    (f : X → Fin d → ℝ) (hf : Continuous f) :
    ∃ x : X, ∀ k : ZMod p, f (Multiplicative.ofAdd k • x) = f x := by
  obtain ⟨i, x, hx⟩ :=
    remark_6_3_covers_of_le hn e (maxSet p f) (isClosed_maxSet hf) (maxSet_cover f)
  exact ⟨x, orbit_const_of_mem_iInter hx⟩

end ColorfulBU
