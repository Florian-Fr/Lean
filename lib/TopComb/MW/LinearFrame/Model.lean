module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# The fiberwise ball-swap model as set identities

The local model of one surgery step of the PL-B route. Coordinates `(s, x, y, a, b)` with
`x ∈ ℝ^{k+1}`, `y ∈ ℝ^q` (`q = q′`), `a ∈ ℝ^{ca}` (`ca = c − 1`), `b ∈ ℝ^β`; all norms are sup
norms, and `|w| = max(|y|, |a|)` for `w = (y, a)`. `(s, a)` are the normal directions of the fixed
ball `σ` (the chart's `U`).

The swap box has bottom `s₀`: `s₀ = −1` in the untruncated model, `s₀ = −¼` after the truncation
used by LML-F. Everything lies in `{b = 0}`.

* `TopComb.MW.LinearFrame.Model.P0`: brim `{s = −1, |x| ≥ 1}` ∪ wall `{|x| = 1, −1 ≤ s ≤ 2}` ∪ lid
  `{|x| ≤ 1, s = 2}`, the frontier of `Ω₀ = {s ≤ −1} ∪ {|x| ≤ 1, s ≤ 2}` (given explicitly);
  `Q0 = {s = 0, a = 0}`; the swap box `X = {|x| ≤ 1, |w| ≤ 1, s₀ ≤ s ≤ 2}`; `Pstar`, the frontier
  of `Ω* = cl(Ω₀ − X)` (given explicitly).
* (B2) `P0_inter_Q0`: `P₀ ∩ Q₀ = {|x| = 1}`, the tube `∂I^{k+1} × I^q`.
* (B3) `mem_P0_iff_of_abs_s_le`: **exact verticality before the swap**: for `|s| ≤ ½` (indeed
  `−1 < s < 2`), `z ∈ P₀ ↔ b = 0 ∧ |x| = 1`, independently of `(s, a)`.
* (S1) `X_subset_Omega0`; (S2) `X_inter_P0`: `X ∩ P₀ = cup × E`.
* (A2, A3) `mem_Pstar_iff`: **exact verticality after the swap**: for `s₀ < s < 2` and `|a| < 1`,
  `z ∈ P* ↔ b = 0 ∧ ((|x| = 1 ∧ |y| ≥ 1) ∨ (|x| ≤ 1 ∧ |y| = 1))`. At `s = 0, a = 0` this is the
  surgered tube `∂I^{k+1} × (I^q_2 − int I^q_1) ∪ I^{k+1} × ∂I^q_1` (A2); independence of
  `(s, a) ∈ U₁` is A3 ("re-slicing in the model is the identity").
* (A4) `killing_disc_subset`: the sphere `u′ = ∂I^{k+1} × {y₁}`, `|y₁| = 3/2`, lies in
  `M₀ ∩ M₀*` and bounds in `M₀*` the disc `(∂I^{k+1} × [y₁, ŷ]) ∪ (I^{k+1} × {ŷ})`, `ŷ = ⅔ y₁`.
* (A5) `X_inter_Q0`: `X ∩ Q₀ ⊆ {s = 0, a = 0}` (immediate) and `X ⊆ {b = 0}`.

Not formalized here (PL statements): (B1) `P₀`, `Q₀` are PL balls, (S3) `H*` is a ball, (A1)
`P* ≅ P₀` rel the outside by cone extension (the model swap, `TopComb.MW.LinearFrame.Bridge.Swap`).
-/

namespace TopComb.MW.LinearFrame.Model

open Set

variable (k q ca β : ℕ)

/-- Model coordinates `(s, x, y, a, b)`. -/
abbrev Pt := ℝ × (Fin (k + 1) → ℝ) × (Fin q → ℝ) × (Fin ca → ℝ) × (Fin β → ℝ)

variable {k q ca β}

/-- The coordinate `s`. -/
abbrev Pt.s (z : Pt k q ca β) : ℝ := z.1
/-- The coordinate `x`. -/
abbrev Pt.x (z : Pt k q ca β) : Fin (k + 1) → ℝ := z.2.1
/-- The coordinate `y`. -/
abbrev Pt.y (z : Pt k q ca β) : Fin q → ℝ := z.2.2.1
/-- The coordinate `a`. -/
abbrev Pt.a (z : Pt k q ca β) : Fin ca → ℝ := z.2.2.2.1
/-- The coordinate `b`. -/
abbrev Pt.b (z : Pt k q ca β) : Fin β → ℝ := z.2.2.2.2
/-- `|w| = max(|y|, |a|)`. -/
abbrev Pt.w (z : Pt k q ca β) : ℝ := max ‖z.y‖ ‖z.a‖

variable (k q ca β)

/-- `Ω₀ = {s ≤ −1} ∪ {|x| ≤ 1, s ≤ 2}` in `{b = 0}`. -/
def Omega0 : Set (Pt k q ca β) := {z | z.b = 0 ∧ (z.s ≤ -1 ∨ (‖z.x‖ ≤ 1 ∧ z.s ≤ 2))}

/-- `P₀ = Fr Ω₀`: brim ∪ wall ∪ lid, in `{b = 0}`. -/
def P0 : Set (Pt k q ca β) :=
  {z | z.b = 0 ∧ ((z.s = -1 ∧ 1 ≤ ‖z.x‖) ∨ (‖z.x‖ = 1 ∧ -1 ≤ z.s ∧ z.s ≤ 2) ∨
    (‖z.x‖ ≤ 1 ∧ z.s = 2))}

/-- `Q₀ = {s = 0, a = 0}`, `b` free: the slice of the fixed ball. (Requiring also `b = 0` would
make `LMLFConclusion` unsatisfiable.) -/
def Q0 : Set (Pt k q ca β) := {z | z.s = 0 ∧ z.a = 0}

/-- The swap box `X = {|x| ≤ 1, |w| ≤ 1, s₀ ≤ s ≤ 2}` in `{b = 0}`. -/
def X (s₀ : ℝ) : Set (Pt k q ca β) :=
  {z | z.b = 0 ∧ ‖z.x‖ ≤ 1 ∧ z.w ≤ 1 ∧ s₀ ≤ z.s ∧ z.s ≤ 2}

/-- `cup × E`: `cup = ∂I^{k+1} × [s₀, 2] ∪ I^{k+1} × {2}`, `E = {|w| ≤ 1}`. -/
def cupE (s₀ : ℝ) : Set (Pt k q ca β) :=
  {z | z.b = 0 ∧ z.w ≤ 1 ∧ ((‖z.x‖ = 1 ∧ s₀ ≤ z.s ∧ z.s ≤ 2) ∨ (‖z.x‖ ≤ 1 ∧ z.s = 2))}

/-- `P* = Fr Ω*`, `Ω* = cl(Ω₀ − X)`: the brim, the wall below the swap, the wall and lid outside
`{|w| < 1}`, and `H* = I^{k+1} × ((E × {s₀}) ∪ (∂E × [s₀, 2]))`. -/
def Pstar (s₀ : ℝ) : Set (Pt k q ca β) :=
  {z | z.b = 0 ∧ ((z.s = -1 ∧ 1 ≤ ‖z.x‖) ∨ (‖z.x‖ = 1 ∧ -1 ≤ z.s ∧ z.s ≤ s₀) ∨
    (‖z.x‖ = 1 ∧ 1 ≤ z.w ∧ s₀ ≤ z.s ∧ z.s ≤ 2) ∨ (‖z.x‖ ≤ 1 ∧ 1 ≤ z.w ∧ z.s = 2) ∨
    (‖z.x‖ ≤ 1 ∧ z.w ≤ 1 ∧ z.s = s₀) ∨ (‖z.x‖ ≤ 1 ∧ z.w = 1 ∧ s₀ ≤ z.s ∧ z.s ≤ 2))}

variable {k q ca β}

/-- **(B3) Exact verticality before the swap**: for `−1 < s < 2` the slice of `P₀` is the tube
`{|x| = 1}`, independently of `(s, a)`. -/
theorem mem_P0_iff {z : Pt k q ca β} (hs1 : -1 < z.s) (hs2 : z.s < 2) :
    z ∈ P0 k q ca β ↔ z.b = 0 ∧ ‖z.x‖ = 1 := by
  simp only [P0, mem_ofPred_eq]
  constructor
  · rintro ⟨hb, h | h | h⟩
    · exact absurd h.1 hs1.ne'
    · exact ⟨hb, h.1⟩
    · exact absurd h.2 hs2.ne
  · rintro ⟨hb, hx⟩
    exact ⟨hb, Or.inr (Or.inl ⟨hx, hs1.le, hs2.le⟩)⟩

/-- (B3) in the form used by the chart: for `|s| ≤ ½`. -/
theorem mem_P0_iff_of_abs_s_le {z : Pt k q ca β} (hs : |z.s| ≤ 1 / 2) :
    z ∈ P0 k q ca β ↔ z.b = 0 ∧ ‖z.x‖ = 1 := by
  rw [abs_le] at hs
  exact mem_P0_iff (by linarith [hs.1]) (by linarith [hs.2])

/-- **(B2)** `P₀ ∩ Q₀ = {|x| = 1}` in `Q₀`: the tube `∂I^{k+1} × I^q`. -/
theorem P0_inter_Q0 :
    P0 k q ca β ∩ Q0 k q ca β = {z | z.b = 0 ∧ z.s = 0 ∧ z.a = 0 ∧ ‖z.x‖ = 1} := by
  ext z
  simp only [mem_inter_iff, Q0, mem_ofPred_eq]
  constructor
  · rintro ⟨hP, hs, ha⟩
    rw [mem_P0_iff (by rw [hs]; norm_num) (by rw [hs]; norm_num)] at hP
    exact ⟨hP.1, hs, ha, hP.2⟩
  · rintro ⟨hb, hs, ha, hx⟩
    refine ⟨?_, hs, ha⟩
    rw [mem_P0_iff (by rw [hs]; norm_num) (by rw [hs]; norm_num)]
    exact ⟨hb, hx⟩

/-- **(S1)** `X ⊆ Ω₀`. -/
theorem X_subset_Omega0 (s₀ : ℝ) : X k q ca β s₀ ⊆ Omega0 k q ca β := by
  rintro z ⟨hb, hx, -, -, hs⟩
  exact ⟨hb, Or.inr ⟨hx, hs⟩⟩

/-- **(S2)** `X ∩ P₀ = cup × E` (for `−1 ≤ s₀ ≤ 2`). -/
theorem X_inter_P0 {s₀ : ℝ} (hs₀ : -1 ≤ s₀) (hs₀2 : s₀ ≤ 2) :
    X k q ca β s₀ ∩ P0 k q ca β = cupE k q ca β s₀ := by
  ext z
  simp only [mem_inter_iff, X, P0, cupE, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hb, hx, hw, hs0, hs2⟩, -, h | h | h⟩
    · exact ⟨hb, hw, Or.inl ⟨le_antisymm hx h.2, hs0, hs2⟩⟩
    · exact ⟨hb, hw, Or.inl ⟨h.1, hs0, hs2⟩⟩
    · exact ⟨hb, hw, Or.inr h⟩
  · rintro ⟨hb, hw, h | h⟩
    · exact ⟨⟨hb, h.1.le, hw, h.2.1, h.2.2⟩, hb, Or.inr (Or.inl ⟨h.1, by linarith [h.2.1], h.2.2⟩)⟩
    · exact ⟨⟨hb, h.1, hw, by rw [h.2]; linarith, h.2.le⟩, hb, Or.inr (Or.inr h)⟩

/-- **(A2, A3) Exact verticality after the swap**: for `s₀ < s < 2` and `|a| < 1` (in particular
on `U₁ = [−½, ½] × I_{1/2}` for `s₀ = −1`, and `U₁ = [−⅛, ⅛] × I_{1/2}` for `s₀ = −¼`), the slice
of `P*` is the surgered tube `{|x| = 1, |y| ≥ 1} ∪ {|x| ≤ 1, |y| = 1}`, independently of `(s, a)`. -/
theorem mem_Pstar_iff {s₀ : ℝ} (hs₀ : -1 ≤ s₀) {z : Pt k q ca β} (hs1 : s₀ < z.s)
    (hs2 : z.s < 2) (ha : ‖z.a‖ < 1) :
    z ∈ Pstar k q ca β s₀ ↔
      z.b = 0 ∧ ((‖z.x‖ = 1 ∧ 1 ≤ ‖z.y‖) ∨ (‖z.x‖ ≤ 1 ∧ ‖z.y‖ = 1)) := by
  have hw1 : 1 ≤ z.w ↔ 1 ≤ ‖z.y‖ := by
    simp only [Pt.w, le_max_iff]
    constructor
    · rintro (h | h)
      · exact h
      · exact absurd h (not_le.2 ha)
    · exact Or.inl
  have hw2 : z.w = 1 ↔ ‖z.y‖ = 1 := by
    simp only [Pt.w]
    constructor
    · intro h
      rcases max_choice ‖z.y‖ ‖z.a‖ with h' | h'
      · rwa [h'] at h
      · rw [h'] at h
        exact absurd h ha.ne
    · intro h
      rw [h, max_eq_left ha.le]
  simp only [Pstar, mem_ofPred_eq, hw1, hw2]
  constructor
  · rintro ⟨hb, h | h | h | h | h | h⟩
    · exact absurd h.1 (by linarith)
    · exact absurd h.2.2 (by linarith)
    · exact ⟨hb, Or.inl ⟨h.1, h.2.1⟩⟩
    · exact absurd h.2.2 hs2.ne
    · exact absurd h.2.2 hs1.ne'
    · exact ⟨hb, Or.inr ⟨h.1, h.2.1⟩⟩
  · rintro ⟨hb, h | h⟩
    · exact ⟨hb, Or.inr (Or.inr (Or.inl ⟨h.1, h.2, hs1.le, hs2.le⟩))⟩
    · exact ⟨hb, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, h.2, hs1.le, hs2.le⟩))))⟩

/-- **(A2)** `P* ∩ Q₀` is the surgered tube (for `−1 ≤ s₀ < 0`). -/
theorem Pstar_inter_Q0 {s₀ : ℝ} (hs₀ : -1 ≤ s₀) (hs₀' : s₀ < 0) :
    Pstar k q ca β s₀ ∩ Q0 k q ca β = {z | z.b = 0 ∧ z.s = 0 ∧ z.a = 0 ∧
      ((‖z.x‖ = 1 ∧ 1 ≤ ‖z.y‖) ∨ (‖z.x‖ ≤ 1 ∧ ‖z.y‖ = 1))} := by
  ext z
  simp only [mem_inter_iff, Q0, mem_ofPred_eq]
  constructor
  · rintro ⟨hP, hs, ha⟩
    rw [mem_Pstar_iff hs₀ (by rw [hs]; exact hs₀') (by rw [hs]; norm_num)
      (by rw [ha, norm_zero]; norm_num)] at hP
    exact ⟨hP.1, hs, ha, hP.2⟩
  · rintro ⟨hb, hs, ha, h⟩
    refine ⟨?_, hs, ha⟩
    rw [mem_Pstar_iff hs₀ (by rw [hs]; exact hs₀') (by rw [hs]; norm_num)
      (by rw [ha, norm_zero]; norm_num)]
    exact ⟨hb, h⟩

/-- **(A5)** The swap box meets `Q₀` only in `{s = 0, a = 0}`, and lies in `{b = 0}`. -/
theorem X_subset_b_eq_zero (s₀ : ℝ) : X k q ca β s₀ ⊆ {z | z.b = 0} := fun _ h => h.1

/-- **(A4) Killing.** For `|y₁| = 3/2` and `ŷ = ⅔ y₁` (so `|ŷ| = 1`), the sphere
`u′ = ∂I^{k+1} × {y₁}` lies in both tubes, and the disc `(∂I^{k+1} × [ŷ, y₁]) ∪ (I^{k+1} × {ŷ})`
it bounds lies in the surgered tube: every point `(x, y)` of it has `|x| = 1, |y| ≥ 1` or
`|x| ≤ 1, |y| = 1`. -/
theorem killing_disc_subset {y₁ : Fin q → ℝ} (hy₁ : ‖y₁‖ = 3 / 2) :
    (∀ x : Fin (k + 1) → ℝ, ‖x‖ = 1 → (‖x‖ = 1 ∧ ‖y₁‖ ≤ 2) ∧ (‖x‖ = 1 ∧ 1 ≤ ‖y₁‖)) ∧
    (∀ x : Fin (k + 1) → ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ‖x‖ = 1 →
      ‖x‖ = 1 ∧ 1 ≤ ‖((2 / 3 : ℝ) + t / 3) • y₁‖) ∧
    (∀ x : Fin (k + 1) → ℝ, ‖x‖ ≤ 1 → ‖x‖ ≤ 1 ∧ ‖((2 / 3 : ℝ)) • y₁‖ = 1) := by
  refine ⟨fun x hx => ⟨⟨hx, by rw [hy₁]; norm_num⟩, ⟨hx, by rw [hy₁]; norm_num⟩⟩,
    fun x t ht hx => ⟨hx, ?_⟩, fun x hx => ⟨hx, ?_⟩⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1]), hy₁]
    nlinarith [ht.1]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hy₁]
    norm_num

end TopComb.MW.LinearFrame.Model
