module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import NormedGH.Jung

/-!
# Intersections of balls with the complement of a large ball

The geometric content of Lemmas 4.1 and 4.2 of arXiv:2607.18447: for a nonempty finite family of
open balls `B(xᵢ; rᵢ)` with `rᵢ ≤ ρ` and `t'` large compared with `ρ`, the set
`(⋂ᵢ B(xᵢ; rᵢ)) ∖ B̄(0; t')` is empty or contractible,
* in a real inner product space, for `t' > 2ρ`: inversion in the sphere of radius `t'` about `0`
  maps this set homeomorphically onto the intersection of `B(0; t')` with open balls, a convex
  set;
* in `ℝⁿ` with the sup-norm, for `t' > ρ`: the paper's argument, the set is star-shaped about a
  point of the box `⋂ᵢ B(xᵢ; rᵢ)` that is extreme in every coordinate in which the box leaves
  `B̄(0; t')`.
-/

@[expose] public section

noncomputable section

open Metric Set
open scoped RealInnerProductSpace

namespace NormedGH

/-! ### Inner product spaces, by inversion -/

section Inner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Inversion about `0` in the sphere of radius `t`. -/
lemma inversion_zero_apply (t : ℝ) (u : V) :
    EuclideanGeometry.inversion (0 : V) t u = (t ^ 2 / ‖u‖ ^ 2) • u := by
  simp [EuclideanGeometry.inversion, div_pow]

/-- The image of `u ≠ 0` under inversion in the sphere of radius `t` about `0` lies in the open
ball `B(c; r)` if and only if `t⁴ - 2t² ⟪u, c⟫ + (‖c‖² - r²) ‖u‖² < 0`. -/
lemma inversion_mem_ball_iff {c u : V} {r t : ℝ} (hr : 0 ≤ r) (hu : u ≠ 0) :
    EuclideanGeometry.inversion (0 : V) t u ∈ ball c r ↔
      t ^ 4 - 2 * t ^ 2 * ⟪u, c⟫ + (‖c‖ ^ 2 - r ^ 2) * ‖u‖ ^ 2 < 0 := by
  have ha : 0 < ‖u‖ ^ 2 := by positivity
  rw [mem_ball, dist_eq_norm, inversion_zero_apply, ← sq_lt_sq₀ (norm_nonneg _) hr,
    norm_sub_sq_real, norm_smul, inner_smul_left, mul_pow, Real.norm_eq_abs, sq_abs,
    RCLike.conj_to_real]
  have key : (t ^ 2 / ‖u‖ ^ 2) ^ 2 * ‖u‖ ^ 2 - 2 * (t ^ 2 / ‖u‖ ^ 2 * ⟪u, c⟫) + ‖c‖ ^ 2 - r ^ 2 =
      (t ^ 4 - 2 * t ^ 2 * ⟪u, c⟫ + (‖c‖ ^ 2 - r ^ 2) * ‖u‖ ^ 2) / ‖u‖ ^ 2 := by
    field_simp
    ring
  constructor
  · intro h
    have : (t ^ 4 - 2 * t ^ 2 * ⟪u, c⟫ + (‖c‖ ^ 2 - r ^ 2) * ‖u‖ ^ 2) / ‖u‖ ^ 2 < 0 := by
      linarith
    exact (div_neg_iff.mp this).elim (fun h ↦ absurd h.2 (not_lt.mpr ha.le)) And.left
  · intro h
    have : (t ^ 4 - 2 * t ^ 2 * ⟪u, c⟫ + (‖c‖ ^ 2 - r ^ 2) * ‖u‖ ^ 2) / ‖u‖ ^ 2 < 0 :=
      div_neg_of_neg_of_pos h ha
    linarith

/-- For `D = ‖c‖² - r² > 0`, the set `{u | t⁴ - 2t² ⟪u, c⟫ + D ‖u‖² < 0}` is an open ball. -/
lemma mem_ball_iff_quadratic_neg {c u : V} {D t : ℝ} (hD : 0 < D) :
    u ∈ ball ((t ^ 2 / D) • c) √((t ^ 2 / D) ^ 2 * ‖c‖ ^ 2 - t ^ 4 / D) ↔
      t ^ 4 - 2 * t ^ 2 * ⟪u, c⟫ + D * ‖u‖ ^ 2 < 0 := by
  rw [mem_ball, dist_eq_norm, Real.lt_sqrt (norm_nonneg _), norm_sub_sq_real, norm_smul,
    inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
  have key : ‖u‖ ^ 2 - 2 * (t ^ 2 / D * ⟪u, c⟫) + (t ^ 2 / D) ^ 2 * ‖c‖ ^ 2 -
      ((t ^ 2 / D) ^ 2 * ‖c‖ ^ 2 - t ^ 4 / D) =
      (t ^ 4 - 2 * t ^ 2 * ⟪u, c⟫ + D * ‖u‖ ^ 2) / D := by
    field_simp
    ring
  constructor
  · intro h
    have : (t ^ 4 - 2 * t ^ 2 * ⟪u, c⟫ + D * ‖u‖ ^ 2) / D < 0 := by linarith
    exact (div_neg_iff.mp this).elim (fun h ↦ absurd h.2 (not_lt.mpr hD.le)) And.left
  · intro h
    have : (t ^ 4 - 2 * t ^ 2 * ⟪u, c⟫ + D * ‖u‖ ^ 2) / D < 0 := div_neg_of_neg_of_pos h hD
    linarith

/-- **The geometric content of Lemma 4.1 of arXiv:2607.18447**, in a real inner product space.
For a nonempty finite family of open balls `B(cᵢ; rᵢ)` with `rᵢ ≤ ρ` and `2ρ < t`, the set
`(⋂ᵢ B(cᵢ; rᵢ)) ∖ B̄(0; t)`, if nonempty, is contractible: inversion in the sphere of radius `t`
about `0` maps it homeomorphically onto the convex set `B(0; t) ∩ ⋂ᵢ B(wᵢ; Rᵢ)`. -/
theorem contractibleSpace_iInter_ball_diff_closedBall_of_inner {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (c : ι → V) (r : ι → ℝ) {ρ t : ℝ} (hr : ∀ i ∈ s, r i ≤ ρ)
    (ht : 2 * ρ < t) (hne : ((⋂ i ∈ s, ball (c i) (r i)) \ closedBall 0 t).Nonempty) :
    ContractibleSpace ↥((⋂ i ∈ s, ball (c i) (r i)) \ closedBall 0 t) := by
  set S := (⋂ i ∈ s, ball (c i) (r i)) \ closedBall (0 : V) t with hSdef
  obtain ⟨x₀, hx₀⟩ := hne
  have hmemS : ∀ {x}, x ∈ S ↔ (∀ i ∈ s, dist x (c i) < r i) ∧ t < ‖x‖ := by
    intro x
    simp [hSdef]
  obtain ⟨hx₀b, hx₀t⟩ := hmemS.mp hx₀
  obtain ⟨i₀, hi₀⟩ := hs
  have hr0 : ∀ i ∈ s, 0 < r i := fun i hi ↦ dist_nonneg.trans_lt (hx₀b i hi)
  have ht0 : 0 < t := by linarith [hr0 i₀ hi₀, hr i₀ hi₀]
  -- Every center is farther from `0` than its radius.
  have hD : ∀ i ∈ s, 0 < ‖c i‖ ^ 2 - r i ^ 2 := by
    intro i hi
    have h1 : ‖x₀‖ ≤ dist x₀ (c i) + ‖c i‖ := by
      rw [dist_eq_norm]
      simpa using norm_add_le (x₀ - c i) (c i)
    have h2 : r i < ‖c i‖ := by linarith [hx₀b i hi, hr i hi]
    nlinarith [hr0 i hi]
  let inv := EuclideanGeometry.inversion (0 : V) t
  have hinv : ∀ u, inv (inv u) = u := EuclideanGeometry.inversion_inversion _ ht0.ne'
  have hnorm : ∀ u, ‖inv u‖ = t ^ 2 / ‖u‖ := fun u ↦ by
    simpa using EuclideanGeometry.dist_inversion_center (0 : V) u t
  have hinv0 : ∀ {u}, u ≠ 0 → inv u ≠ 0 := fun hu h ↦ by
    have := hnorm _ ▸ congrArg norm h
    simp only [norm_zero] at this
    exact (div_ne_zero (pow_ne_zero 2 ht0.ne') (norm_ne_zero_iff.mpr hu)) this
  set w : ι → V := fun i ↦ (t ^ 2 / (‖c i‖ ^ 2 - r i ^ 2)) • c i
  set R : ι → ℝ := fun i ↦
    (t ^ 2 / (‖c i‖ ^ 2 - r i ^ 2)) ^ 2 * ‖c i‖ ^ 2 - t ^ 4 / (‖c i‖ ^ 2 - r i ^ 2)
  set T := ball (0 : V) t ∩ ⋂ i ∈ s, ball (w i) √(R i) with hTdef
  have hmemT : ∀ {u}, u ∈ T ↔ ‖u‖ < t ∧ ∀ i ∈ s, u ∈ ball (w i) √(R i) := by
    intro u
    simp [hTdef]
  have hball : ∀ {u}, u ≠ 0 → ∀ i ∈ s, (inv u ∈ ball (c i) (r i) ↔ u ∈ ball (w i) √(R i)) :=
    fun hu i hi ↦ (inversion_mem_ball_iff (hr0 i hi).le hu).trans
      (mem_ball_iff_quadratic_neg (hD i hi)).symm
  have hS0 : ∀ {x}, x ∈ S → x ≠ 0 := fun hx h ↦ by
    have := (hmemS.mp hx).2
    rw [h, norm_zero] at this
    exact absurd this (not_lt.mpr ht0.le)
  have hT0 : ∀ {u}, u ∈ T → u ≠ 0 := fun hu h ↦ by
    have := (mem_ball_iff_quadratic_neg (t := t) (c := c i₀) (hD i₀ hi₀)).mp
      ((hmemT.mp hu).2 i₀ hi₀)
    rw [h] at this
    simp only [inner_zero_left, mul_zero, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero] at this
    exact absurd this (not_lt.mpr (by positivity))
  have hST : ∀ {x}, x ∈ S → inv x ∈ T := fun {x} hx ↦ by
    have hx0 := hS0 hx
    obtain ⟨hxb, hxt⟩ := hmemS.mp hx
    refine hmemT.mpr ⟨?_, fun i hi ↦ ?_⟩
    · rw [hnorm, div_lt_iff₀ (by linarith)]
      nlinarith
    · rw [← hball (hinv0 hx0) i hi, hinv]
      exact mem_ball.mpr (hxb i hi)
  have hTS : ∀ {u}, u ∈ T → inv u ∈ S := fun {u} hu ↦ by
    have hu0 := hT0 hu
    obtain ⟨hut, hub⟩ := hmemT.mp hu
    refine hmemS.mpr ⟨fun i hi ↦ mem_ball.mp ((hball hu0 i hi).mpr (hub i hi)), ?_⟩
    rw [hnorm, lt_div_iff₀ (norm_pos_iff.mpr hu0)]
    nlinarith
  have hcont : ContinuousOn inv {u | u ≠ 0} :=
    ContinuousOn.inversion continuousOn_const continuousOn_const continuousOn_id fun _ h ↦ h
  let e : S ≃ₜ T :=
    { toFun := fun x ↦ ⟨inv x, hST x.2⟩
      invFun := fun u ↦ ⟨inv u, hTS u.2⟩
      left_inv := fun x ↦ Subtype.ext (hinv x)
      right_inv := fun u ↦ Subtype.ext (hinv u)
      continuous_toFun := (hcont.comp_continuous continuous_subtype_val
        fun x ↦ hS0 x.2).subtype_mk _
      continuous_invFun := (hcont.comp_continuous continuous_subtype_val
        fun u ↦ hT0 u.2).subtype_mk _ }
  have hTc : Convex ℝ T := (convex_ball _ _).inter (convex_iInter₂ fun _ _ ↦ convex_ball _ _)
  have : ContractibleSpace T := hTc.contractibleSpace ⟨inv x₀, hST hx₀⟩
  exact e.contractibleSpace

end Inner

/-! ### The sup-norm, by the paper's argument -/

section Sup

variable {n : ℕ}

/-- For `0 ≤ t`, a point of `ℝⁿ` with the sup-norm lies outside `B̄(0; t)` exactly when one of its
coordinates has absolute value greater than `t`. -/
lemma lt_norm_iff_exists_lt_abs {t : ℝ} (ht : 0 ≤ t) (x : Fin n → ℝ) :
    t < ‖x‖ ↔ ∃ j, t < |x j| := by
  rw [← not_le, pi_norm_le_iff_of_nonneg ht]
  simp [Real.norm_eq_abs]

/-- In `ℝⁿ` with the sup-norm, for a nonempty finite family of open balls `B(cᵢ; rᵢ)` with
`rᵢ ≤ ρ < t`, the set `(⋂ᵢ B(cᵢ; rᵢ)) ∖ B̄(0; t)`, if nonempty, is star-convex. The intersection of
the balls is an open box `∏ⱼ (aⱼ, bⱼ)` of width less than `2t` in each coordinate, so it meets at
most one of the two half-spaces `{xⱼ > t}`, `{xⱼ < -t}` for each `j`; the set is star-shaped about
a point of the box whose `j`-th coordinate lies in that half-space whenever the box meets it. -/
theorem exists_starConvex_iInter_ball_diff_closedBall_pi {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (c : ι → Fin n → ℝ) (r : ι → ℝ) {ρ t : ℝ} (hr : ∀ i ∈ s, r i ≤ ρ)
    (ht : ρ < t) (hne : ((⋂ i ∈ s, ball (c i) (r i)) \ closedBall 0 t).Nonempty) :
    ∃ e, StarConvex ℝ e ((⋂ i ∈ s, ball (c i) (r i)) \ closedBall 0 t) := by
  set P := ⋂ i ∈ s, ball (c i) (r i) with hPdef
  obtain ⟨x₀, hx₀P, hx₀t⟩ := hne
  have hr0 : ∀ i ∈ s, 0 < r i := fun i hi ↦
    dist_nonneg.trans_lt (mem_ball.mp (mem_iInter₂.mp hx₀P i hi))
  obtain ⟨i₀, hi₀⟩ := hs
  have ht0 : 0 < t := by linarith [hr0 i₀ hi₀, hr i₀ hi₀]
  -- The box `P = ∏ⱼ (aⱼ, bⱼ)`.
  set a : Fin n → ℝ := fun j ↦ s.sup' ⟨i₀, hi₀⟩ fun i ↦ c i j - r i
  set b : Fin n → ℝ := fun j ↦ s.inf' ⟨i₀, hi₀⟩ fun i ↦ c i j + r i
  have ha_le : ∀ j, ∀ i ∈ s, c i j - r i ≤ a j := fun j i hi ↦
    Finset.le_sup' (fun i ↦ c i j - r i) hi
  have hle_b : ∀ j, ∀ i ∈ s, b j ≤ c i j + r i := fun j i hi ↦
    Finset.inf'_le (fun i ↦ c i j + r i) hi
  have ha_eq : ∀ j, ∃ i ∈ s, a j = c i j - r i := fun j ↦
    Finset.exists_mem_eq_sup' ⟨i₀, hi₀⟩ fun i ↦ c i j - r i
  have hb_eq : ∀ j, ∃ i ∈ s, b j = c i j + r i := fun j ↦
    Finset.exists_mem_eq_inf' ⟨i₀, hi₀⟩ fun i ↦ c i j + r i
  have hmemP : ∀ x : Fin n → ℝ, x ∈ P ↔ ∀ j, a j < x j ∧ x j < b j := by
    intro x
    simp only [hPdef, mem_iInter₂, mem_ball, dist_eq_norm]
    constructor
    · intro h j
      obtain ⟨i, hi, hai⟩ := ha_eq j
      obtain ⟨i', hi', hbi⟩ := hb_eq j
      have h1 := abs_sub_lt_iff.mp (by
        simpa [Real.norm_eq_abs] using (pi_norm_lt_iff (hr0 i hi)).mp (h i hi) j)
      have h2 := abs_sub_lt_iff.mp (by
        simpa [Real.norm_eq_abs] using (pi_norm_lt_iff (hr0 i' hi')).mp (h i' hi') j)
      constructor <;> linarith
    · intro h i hi
      refine (pi_norm_lt_iff (hr0 i hi)).mpr fun j ↦ ?_
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_lt_iff]
      constructor <;> linarith [(h j).1, (h j).2, ha_le j i hi, hle_b j i hi]
  have hmemS : ∀ x : Fin n → ℝ, x ∈ P \ closedBall 0 t ↔
      (∀ j, a j < x j ∧ x j < b j) ∧ ∃ j, t < |x j| := by
    intro x
    rw [mem_sdiff, hmemP, mem_closedBall, dist_zero_right, not_le,
      lt_norm_iff_exists_lt_abs ht0.le]
  have hab : ∀ j, a j < b j := fun j ↦ by
    have := ((hmemP x₀).mp hx₀P j)
    linarith [this.1, this.2]
  have hwidth : ∀ j, b j - a j < 2 * t := fun j ↦ by
    linarith [hr i₀ hi₀, ha_le j i₀ hi₀, hle_b j i₀ hi₀]
  -- The center of the star.
  set e : Fin n → ℝ := fun j ↦
    if t < b j then (max (a j) t + b j) / 2
    else if a j < -t then (a j + min (b j) (-t)) / 2 else (a j + b j) / 2
  have he : ∀ j, a j < e j ∧ e j < b j := fun j ↦ by
    simp only [e]
    split_ifs with h₁ h₂
    · constructor <;> [skip; skip] <;>
        linarith [le_max_left (a j) t, max_lt (hab j) h₁, le_max_left (a j) t]
    · constructor <;> linarith [min_le_left (b j) (-t), lt_min (hab j) h₂]
    · constructor <;> linarith [hab j]
  have he₁ : ∀ j, t < b j → t < e j := fun j h ↦ by
    simp only [e, h, ↓reduceIte]
    linarith [le_max_right (a j) t]
  have he₂ : ∀ j, a j < -t → e j < -t := fun j h ↦ by
    have hb : ¬ t < b j := by linarith [hwidth j]
    simp only [e, hb, h, ↓reduceIte]
    linarith [min_le_right (b j) (-t)]
  have hPc : Convex ℝ P := convex_iInter₂ fun _ _ ↦ convex_ball _ _
  have heP : e ∈ P := (hmemP e).mpr he
  have hstar : StarConvex ℝ e (P \ closedBall 0 t) := by
    intro y hy α β hα hβ hαβ
    obtain ⟨hyP, k, hk⟩ := (hmemS y).mp hy
    refine (hmemS _).mpr ⟨(hmemP _).mp (hPc heP ((hmemP y).mpr hyP) hα hβ hαβ), k, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases lt_abs.mp hk with hk | hk
    · have hek := he₁ k (by linarith [(hyP k).2])
      rw [lt_abs]
      left
      rcases hα.eq_or_lt with h0 | h0
      · subst h0; nlinarith
      · nlinarith [mul_pos h0 (sub_pos.mpr hek), mul_nonneg hβ (sub_pos.mpr hk).le]
    · have hek := he₂ k (by linarith [(hyP k).1])
      rw [lt_abs]
      right
      rcases hα.eq_or_lt with h0 | h0
      · subst h0; nlinarith
      · nlinarith [mul_pos h0 (sub_pos.mpr hek), mul_nonneg hβ (sub_pos.mpr hk).le]
  exact ⟨e, hstar⟩

/-- **The geometric content of Lemma 4.2 of arXiv:2607.18447.** In `ℝⁿ` with the sup-norm, for a
nonempty finite family of open balls `B(cᵢ; rᵢ)` with `rᵢ ≤ ρ < t`, the set
`(⋂ᵢ B(cᵢ; rᵢ)) ∖ B̄(0; t)`, if nonempty, is contractible, since it is star-convex
(`exists_starConvex_iInter_ball_diff_closedBall_pi`). -/
theorem contractibleSpace_iInter_ball_diff_closedBall_pi {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (c : ι → Fin n → ℝ) (r : ι → ℝ) {ρ t : ℝ} (hr : ∀ i ∈ s, r i ≤ ρ)
    (ht : ρ < t) (hne : ((⋂ i ∈ s, ball (c i) (r i)) \ closedBall 0 t).Nonempty) :
    ContractibleSpace ↥((⋂ i ∈ s, ball (c i) (r i)) \ closedBall 0 t) :=
  let ⟨_, he⟩ := exists_starConvex_iInter_ball_diff_closedBall_pi s hs c r hr ht hne
  he.contractibleSpace hne

end Sup

/-! ### Lemmas 4.1 and 4.2 -/

/-- Every real inner product space `V`, of any dimension, satisfies the intersection property,
with `t = 2ρ`. The proof uses inversion in the sphere of radius `t'`
(`contractibleSpace_iInter_ball_diff_closedBall_of_inner`). -/
theorem intersectionProperty_of_innerProductSpace (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : IntersectionProperty V := by
  intro ρ hρ
  refine ⟨2 * ρ, by positivity, fun t' ht' B hB hBρ ↦ ?_⟩
  rcases eq_empty_or_nonempty ((⋂ p ∈ B, ball p.1 p.2) \ closedBall (0 : V) t') with h | h
  · exact Or.inl h
  · exact Or.inr (contractibleSpace_iInter_ball_diff_closedBall_of_inner B hB Prod.fst Prod.snd
      hBρ ht' h)

/-- **Lemma 4.1 of arXiv:2607.18447.** Every finite-dimensional Euclidean space satisfies the
intersection property. -/
theorem lemma_4_1 (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IntersectionProperty V :=
  intersectionProperty_of_innerProductSpace V

/-- **Lemma 4.2 of arXiv:2607.18447.** `ℝⁿ` with the sup-norm satisfies the intersection property,
with `t = ρ`. -/
theorem lemma_4_2 (n : ℕ) : IntersectionProperty (Fin n → ℝ) := by
  intro ρ hρ
  refine ⟨ρ, hρ, fun t' ht' B hB hBρ ↦ ?_⟩
  rcases eq_empty_or_nonempty ((⋂ p ∈ B, ball p.1 p.2) \ closedBall (0 : Fin n → ℝ) t') with h | h
  · exact Or.inl h
  · exact Or.inr (contractibleSpace_iInter_ball_diff_closedBall_pi B hB Prod.fst Prod.snd hBρ ht' h)

end NormedGH
