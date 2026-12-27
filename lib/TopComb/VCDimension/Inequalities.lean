module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.RingTheory.MvPolynomial.Finrank
public import TopComb.Polytopes.AffineIsomorphism
public import TopComb.VCDimension.Basic

/-!
# The dimension of families of half-spaces, balls and polynomial inequalities

Let `W` be a vector space of dimension `m` that parametrizes functions `L w : X → ℝ` linearly, and
let `g : X → ℝ` be a fixed function. The sets `{x | 0 ≤ g x + L w x}`, `w ∈ W`, form a family of
Vapnik–Chervonenkis dimension at most `m`.

* `TopComb.VCDimension.vcDimLE_setOf_nonneg_add`: this bound.
* `TopComb.VCDimension.vcDimLE_closedHalfspaces`,
  `TopComb.VCDimension.isShattered_closedHalfspaces`: the closed half-spaces of a space of dimension
  `d ≥ 1` have the dimension `d + 1`; every affinely independent set is shattered.
* `TopComb.VCDimension.vcDimLE_closedBalls`: the closed balls of a Euclidean space of dimension `d`
  have dimension at most `d + 1`.
* `TopComb.VCDimension.vcDimLE_setOf_eval_nonneg`: the sets `{x | 0 ≤ p x}` for real polynomials `p`
  in `d` variables of degree at most `D` have dimension at most `C(d + D, d)`.

## The proof

For `m + 1` points `x` of `X` the functionals `w ↦ L w x` are linearly dependent, so there are
numbers `c x`, not all `0`, such that `∑ c x * L w x = 0` for all `w`. After a change of the sign
`∑ c x * g x ≤ 0`, and some `c x` is negative if this sum is `0`. If a set `{x | 0 ≤ g x + L w x}`
contained exactly those of the points with `c x ≥ 0`, then `∑ c x * (g x + L w x)` would be
nonnegative, and positive if some `c x` is negative.

## References

* R. M. Dudley, *Central limit theorems for empirical measures*, Ann. Probab. 6 (1978), 899–929.
* J. Matoušek, *Lectures on Discrete Geometry*, Section 10.3.
-/

@[expose] public section

open Finset Module TopComb.AbstractConvexity

namespace TopComb.VCDimension

variable {X W E : Type*}

/-- **Families of inequalities that depend linearly on `m` parameters** have dimension at most `m`.
Here `g` is a fixed function. -/
theorem vcDimLE_setOf_nonneg_add [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (g : X → ℝ)
    (L : W →ₗ[ℝ] X → ℝ) :
    VCDimLE (Set.range fun w => {x | 0 ≤ g x + L w x}) (finrank ℝ W) := by
  classical
  intro T hT
  let e (x : T) : Dual ℝ W := LinearMap.proj (x : X) ∘ₗ L
  have he : ¬ LinearIndependent ℝ e := fun h => by
    have := h.fintype_card_le_finrank
    rw [Subspace.dual_finrank_eq, Fintype.card_coe] at this
    omega
  -- a linear relation with the right sign
  obtain ⟨c, hc, hcg⟩ : ∃ c : T → ℝ, (∀ w, ∑ x, c x * L w x = 0) ∧
      (∑ x, c x * g x < 0 ∨ ∑ x, c x * g x = 0 ∧ ∃ x, c x < 0) := by
    obtain ⟨c, hc, y, hy⟩ := Fintype.not_linearIndependent_iff.1 he
    have hc' (w : W) : ∑ x, c x * L w x = 0 := by
      simpa [e] using LinearMap.congr_fun hc w
    have hneg (w : W) : ∑ x, -c x * L w x = 0 := by
      simp only [neg_mul, sum_neg_distrib, hc', neg_zero]
    have hneg' : ∑ x, -c x * g x = -∑ x, c x * g x := by
      simp only [neg_mul, sum_neg_distrib]
    rcases lt_trichotomy (∑ x, c x * g x) 0 with h | h | h
    · exact ⟨c, hc', Or.inl h⟩
    · rcases hy.lt_or_gt with h1 | h1
      · exact ⟨c, hc', Or.inr ⟨h, y, h1⟩⟩
      · exact ⟨fun x => -c x, hneg, Or.inr ⟨by rw [hneg', h, neg_zero], y, neg_neg_of_pos h1⟩⟩
    · exact ⟨fun x => -c x, hneg, Or.inl (by rw [hneg']; exact neg_neg_of_pos h)⟩
  refine ⟨({x | 0 ≤ c x} : Finset T).map (Function.Embedding.subtype _), fun x hx => ?_, ?_⟩
  · obtain ⟨y, -, rfl⟩ := mem_map.1 hx
    exact y.2
  rintro _ ⟨w, rfl⟩ h
  have h1 (x : T) : 0 ≤ g x + L w x ↔ 0 ≤ c x := by simpa using h x x.2
  have h2 (x : T) : 0 ≤ c x * (g x + L w x) := by
    rcases le_or_gt 0 (c x) with h3 | h3
    · exact mul_nonneg h3 ((h1 x).2 h3)
    · exact mul_nonneg_of_nonpos_of_nonpos h3.le (not_le.1 fun h4 => h3.not_ge ((h1 x).1 h4)).le
  have h3 : ∑ x, c x * (g x + L w x) = ∑ x, c x * g x := by
    simp only [mul_add, sum_add_distrib, hc, add_zero]
  rcases hcg with h4 | ⟨h4, x, hx⟩
  · exact absurd (sum_nonneg fun x _ => h2 x) (by rw [h3]; exact not_le.2 h4)
  · refine absurd (sum_pos' (fun x _ => h2 x) ⟨x, mem_univ x, ?_⟩)
      (by rw [h3, h4]; exact lt_irrefl _)
    exact mul_pos_of_neg_of_neg hx (not_le.1 fun h5 => hx.not_ge ((h1 x).1 h5))

/-! ### Half-spaces -/

section Halfspaces

variable [AddCommGroup E] [Module ℝ E]

variable (E) in
/-- The closed half-spaces `{x | φ x ≤ b}`, `φ ≠ 0`, of a real vector space. -/
def closedHalfspaces : Set (Set E) :=
  {S | ∃ (φ : Dual ℝ E) (b : ℝ), φ ≠ 0 ∧ S = {x | φ x ≤ b}}

/-- The closed half-spaces of a space of dimension `d` have the Vapnik–Chervonenkis dimension at
most `d + 1`. -/
theorem vcDimLE_closedHalfspaces [FiniteDimensional ℝ E] :
    VCDimLE (closedHalfspaces E) (finrank ℝ E + 1) := by
  let L : ℝ × Dual ℝ E →ₗ[ℝ] E → ℝ :=
    { toFun := fun w x => w.1 - w.2 x
      map_add' := fun v w => by
        ext x
        simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, Pi.add_apply]
        ring
      map_smul' := fun t w => by
        ext x
        simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
  have h := vcDimLE_setOf_nonneg_add 0 L
  rw [finrank_prod, finrank_self, Subspace.dual_finrank_eq, add_comm] at h
  refine h.anti ?_
  rintro _ ⟨φ, b, -, rfl⟩
  exact ⟨(b, φ), by ext x; simp [L]⟩

/-- **Affinely independent sets are shattered by the closed half-spaces**, if the space is not a
point. -/
theorem isShattered_closedHalfspaces [Nontrivial E] {A : Finset E}
    (hA : AffineIndependent ℝ ((↑) : A → E)) : IsShattered (closedHalfspaces E) A := by
  classical
  obtain ⟨φ₀, hφ₀⟩ := exists_ne (0 : Dual ℝ E)
  rw [isShattered_iff]
  intro B hB
  -- a half-space that contains all points or no point of `A`
  obtain ⟨M, hM⟩ := (A.image φ₀).bddAbove
  obtain ⟨m, hm⟩ := (A.image φ₀).bddBelow
  rcases B.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · refine ⟨_, ⟨φ₀, m - 1, hφ₀, rfl⟩, fun x hx => iff_of_false (fun h => ?_) (notMem_empty x)⟩
    have h1 := hm (mem_coe.2 (mem_image_of_mem φ₀ hx))
    have h2 : φ₀ x ≤ m - 1 := h
    linarith
  by_cases hBA : A ⊆ B
  · exact ⟨_, ⟨φ₀, M, hφ₀, rfl⟩, fun x hx =>
      iff_of_true (hM (mem_coe.2 (mem_image_of_mem φ₀ hx))) (hBA hx)⟩
  obtain ⟨z, hz, hzB⟩ := not_subset.1 hBA
  obtain ⟨φ, b, h⟩ : ∃ (φ : Dual ℝ E) (b : ℝ), ∀ x ∈ A, φ x + b = if x ∈ B then 0 else 1 := by
    obtain ⟨f, hf⟩ := Polytopes.exists_affineMap_eq hA fun x => if (x : E) ∈ B then (0 : ℝ) else 1
    refine ⟨f.linear, f 0, fun x hx => (hf ⟨x, hx⟩).symm.trans ?_ |>.symm⟩
    rw [f.decomp]
    simp
  refine ⟨_, ⟨φ, -b, ?_, rfl⟩, fun x hx => ?_⟩
  · rintro rfl
    have h1 := h y (hB hy)
    have h2 := h z hz
    simp only [ite_eq_left hy, ite_eq_right hzB, LinearMap.zero_apply] at h1 h2
    linarith
  · have h1 := h x hx
    change φ x ≤ -b ↔ x ∈ B
    by_cases hxB : x ∈ B
    · rw [ite_eq_left hxB] at h1
      exact iff_of_true (by linarith) hxB
    · rw [ite_eq_right hxB] at h1
      exact iff_of_false (by linarith) hxB

/-- **The closed half-spaces of a space of dimension `d ≥ 1` have the Vapnik–Chervonenkis dimension
`d + 1`** (J. Matoušek, *Lectures on Discrete Geometry*, Lemma 10.3.1). -/
theorem vcDimLE_closedHalfspaces_iff [FiniteDimensional ℝ E] [Nontrivial E] {k : ℕ} :
    VCDimLE (closedHalfspaces E) k ↔ finrank ℝ E + 1 ≤ k := by
  refine ⟨fun h => ?_, fun h => vcDimLE_closedHalfspaces.mono h⟩
  obtain ⟨s, b, hb⟩ := AffineBasis.exists_affineBasis ℝ E E
  lift s to Finset E using b.setFinite
  have h1 := vcDimLE_iff.1 h s (isShattered_closedHalfspaces (hb ▸ b.ind))
  have h2 : Fintype.card s = finrank ℝ E + 1 := b.card_eq_finrank_add_one
  rwa [← h2, Fintype.card_coe]

end Halfspaces

/-! ### Balls -/

/-- The closed balls of a Euclidean space of dimension `d` have the Vapnik–Chervonenkis dimension at
most `d + 1`. The set `{x | |x - c| ≤ r}` is given by the inequality
`0 ≤ -|x|² + 2 ⟪c, x⟫ + r² - |c|²`. -/
theorem vcDimLE_closedBalls [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    VCDimLE {S | ∃ (c : E) (r : ℝ), S = Metric.closedBall c r} (finrank ℝ E + 1) := by
  let L : ℝ × E →ₗ[ℝ] E → ℝ :=
    { toFun := fun w x => w.1 + inner ℝ w.2 x
      map_add' := fun v w => by
        ext x
        simp only [Prod.fst_add, Prod.snd_add, inner_add_left, Pi.add_apply]
        ring
      map_smul' := fun t w => by
        ext x
        simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
  have h := vcDimLE_setOf_nonneg_add (fun x : E => -‖x‖ ^ 2) L
  rw [finrank_prod, finrank_self, add_comm] at h
  refine h.anti ?_
  rintro _ ⟨c, r, rfl⟩
  rcases lt_or_ge r 0 with hr | hr
  · refine ⟨(-1, 0), ?_⟩
    rw [Metric.closedBall_eq_empty.2 hr]
    ext x
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, inner_zero_left, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_le]
    nlinarith [sq_nonneg ‖x‖]
  · refine ⟨(r ^ 2 - ‖c‖ ^ 2, (2 : ℝ) • c), ?_⟩
    ext x
    have h1 := norm_sub_sq_real x c
    rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr, h1]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, real_inner_smul_left, Set.mem_ofPred_eq,
      real_inner_comm x c]
    constructor <;> intro h2 <;> linarith

/-! ### Polynomial inequalities -/

open MvPolynomial in
/-- **Polynomial inequalities** (J. Matoušek, *Lectures on Discrete Geometry*, Proposition 10.3.2).
The sets `{x | 0 ≤ p x}` for the real polynomials `p` of degree at most `D` in `d` variables have
the Vapnik–Chervonenkis dimension at most `C(d + D, d)`. -/
theorem vcDimLE_setOf_eval_nonneg (σ : Type*) [Fintype σ] (D : ℕ) :
    VCDimLE {S : Set (σ → ℝ) | ∃ p : MvPolynomial σ ℝ, p.totalDegree ≤ D ∧ S = {x | 0 ≤ eval x p}}
      ((Fintype.card σ + D).choose (Fintype.card σ)) := by
  let L : restrictTotalDegree σ ℝ D →ₗ[ℝ] (σ → ℝ) → ℝ :=
    { toFun := fun p x => eval x (p : MvPolynomial σ ℝ)
      map_add' := fun p q => by
        ext x
        simp
      map_smul' := fun t p => by
        ext x
        simp [smul_eval] }
  have h := vcDimLE_setOf_nonneg_add 0 L
  rw [TauCeti.finrank_restrictTotalDegree, add_comm D] at h
  refine h.anti ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨⟨p, (mem_restrictTotalDegree _ _ _).2 hp⟩, by ext x; simp [L]⟩

end TopComb.VCDimension
