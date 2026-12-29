module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TopComb.Convex.DeepIndivisiblePoints

/-!
# Divisible points in the plane

Let `X` be a finite set of points in a real vector space of dimension `2`. The point `x` is
`r`-divisible if it belongs to the convex hulls of `r` pairwise disjoint subsets of `X`. Then every
closed halfplane that contains `x` contains at least `r` points of `X`.

* `TopComb.isDivisiblePoint_iff_forall_le_card`: **for sets with at least `3 r` points the converse
  holds**.
* `TopComb.exists_pentagon_not_isDivisiblePoint`: the condition on the number of points cannot be
  omitted: there are five points such that every closed halfplane that contains the origin has at
  least two of them, but the origin is not `2`-divisible.

In dimension at least `3` the converse does not hold, however large the set is, see
`TopComb.exists_deep_not_isDivisiblePoint`.

For the proof let `x` be the origin. If `X` has more than `3 r` points, then one of them can be
removed: otherwise every point of `X` belongs to a closed halfplane with exactly `r` points of `X`,
and by Helly's theorem three of these halfplanes cover `X`. For `3 r` points `p_0, p_1, …`, ordered
by their angles, the triangles `p_k p_{k+r} p_{k+2r}` contain the origin: a closed halfplane whose
complement contains the triangle would have fewer than `r` points, since the indices of its points
are cyclically consecutive.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 8.3.
* B. J. Birch, *On 3N points in a plane*, Proc. Cambridge Philos. Soc. 55 (1959), 289–293.
-/

public section

open Finset Module

namespace TopComb

/-! ### Angles -/

/-- The angles with positive cosine, or the other angles, between `-π` and `π`, form an interval,
also after a rotation. -/
private theorem cos_sub_pos_or {α : ℝ} (hα : α ∈ Set.Ioc (-Real.pi) Real.pi) :
    (∀ θ₁ ∈ Set.Ioc (-Real.pi) Real.pi, ∀ θ₂, ∀ θ₃ ∈ Set.Ioc (-Real.pi) Real.pi, θ₁ ≤ θ₂ →
      θ₂ ≤ θ₃ → 0 < Real.cos (θ₁ - α) → 0 < Real.cos (θ₃ - α) → 0 < Real.cos (θ₂ - α)) ∨
    ∀ θ₁ ∈ Set.Ioc (-Real.pi) Real.pi, ∀ θ₂, ∀ θ₃ ∈ Set.Ioc (-Real.pi) Real.pi, θ₁ ≤ θ₂ →
      θ₂ ≤ θ₃ → Real.cos (θ₁ - α) ≤ 0 → Real.cos (θ₃ - α) ≤ 0 → Real.cos (θ₂ - α) ≤ 0 := by
  have hpi := Real.pi_pos
  -- the case of a rotated angle in the middle
  have key : ∀ β, -(Real.pi / 2) < β → β ≤ Real.pi / 2 → ∀ θ ∈ Set.Ioc (-Real.pi) Real.pi,
      0 ≤ Real.cos (θ - β) → -(Real.pi / 2) ≤ θ - β ∧ θ - β ≤ Real.pi / 2 := by
    intro β h1 h2 θ hθ h
    constructor <;> by_contra! hlt
    · have h3 := Real.cos_neg_of_pi_div_two_lt_of_lt (x := -(θ - β)) (by linarith)
        (by linarith [hθ.1])
      rw [Real.cos_neg] at h3
      linarith
    · have h3 := Real.cos_neg_of_pi_div_two_lt_of_lt hlt (by linarith [hθ.2])
      linarith
  have key' : ∀ β, -(Real.pi / 2) < β → β ≤ Real.pi / 2 →
      ∀ θ₁ ∈ Set.Ioc (-Real.pi) Real.pi, ∀ θ₂, ∀ θ₃ ∈ Set.Ioc (-Real.pi) Real.pi, θ₁ ≤ θ₂ →
      θ₂ ≤ θ₃ → 0 ≤ Real.cos (θ₁ - β) → 0 ≤ Real.cos (θ₃ - β) → 0 ≤ Real.cos (θ₂ - β) := by
    intro β h1 h2 θ₁ hθ₁ θ₂ θ₃ hθ₃ h12 h23 h h'
    have h3 := key β h1 h2 θ₁ hθ₁ h
    have h4 := key β h1 h2 θ₃ hθ₃ h'
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  by_cases h1 : Real.pi / 2 < α
  · refine .inr fun θ₁ hθ₁ θ₂ θ₃ hθ₃ h12 h23 h h' => ?_
    have e : ∀ θ, Real.cos (θ - α) = -Real.cos (θ - (α - Real.pi)) := fun θ => by
      rw [← Real.cos_sub_pi]
      congr 1
      ring
    rw [e] at h h' ⊢
    have := key' (α - Real.pi) (by linarith) (by linarith [hα.2]) θ₁ hθ₁ θ₂ θ₃ hθ₃ h12 h23
      (by linarith) (by linarith)
    linarith
  by_cases h2 : α ≤ -(Real.pi / 2)
  · refine .inr fun θ₁ hθ₁ θ₂ θ₃ hθ₃ h12 h23 h h' => ?_
    have e : ∀ θ, Real.cos (θ - α) = -Real.cos (θ - (α + Real.pi)) := fun θ => by
      rw [← Real.cos_add_pi]
      congr 1
      ring
    rw [e] at h h' ⊢
    have := key' (α + Real.pi) (by linarith [hα.1]) (by linarith) θ₁ hθ₁ θ₂ θ₃ hθ₃ h12 h23
      (by linarith) (by linarith)
    linarith
  · push Not at h1 h2
    refine .inl fun θ₁ hθ₁ θ₂ θ₃ hθ₃ h12 h23 h h' => ?_
    have h3 := key α h2 h1 θ₁ hθ₁ h.le
    have h4 := key α h2 h1 θ₃ hθ₃ h'.le
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · refine lt_of_lt_of_le (lt_of_le_of_ne h3.1 fun h5 => ?_) (sub_le_sub_right h12 α)
      rw [← h5, Real.cos_neg, Real.cos_pi_div_two] at h
      exact lt_irrefl _ h
    · refine lt_of_le_of_lt (sub_le_sub_right h23 α) (lt_of_le_of_ne h4.2 fun h5 => ?_)
      rw [h5, Real.cos_pi_div_two] at h'
      exact lt_irrefl _ h'

/-- A linear functional on the plane in polar coordinates. -/
private theorem exists_eq_norm_mul_cos (φ : ℂ →ₗ[ℝ] ℝ) : ∃ (c : ℝ) (α : ℝ), 0 ≤ c ∧
    α ∈ Set.Ioc (-Real.pi) Real.pi ∧ ∀ z, φ z = c * (‖z‖ * Real.cos (z.arg - α)) := by
  let a : ℂ := ⟨φ 1, φ Complex.I⟩
  refine ⟨‖a‖, a.arg, norm_nonneg _, Complex.arg_mem_Ioc a, fun z => ?_⟩
  have h1 : φ z = z.re * a.re + z.im * a.im := by
    have : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [this, map_add, map_smul, map_smul]
    rfl
  rw [h1, Real.cos_sub, ← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z,
    ← Complex.norm_mul_cos_arg a, ← Complex.norm_mul_sin_arg a]
  ring

/-! ### Sets with `3 r` points -/

private theorem isDivisiblePoint_of_card_eq {r : ℕ} {X : Finset ℂ} (h0 : (0 : ℂ) ∉ X)
    (hX : #X = 3 * r) (hd : ∀ φ : ℂ →ₗ[ℝ] ℝ, r ≤ #{y ∈ X | 0 ≤ φ y}) :
    IsDivisiblePoint r X 0 := by
  classical
  -- the points in the order of their angles
  obtain ⟨p, hinj, hpX, hmono⟩ : ∃ p : Fin (3 * r) → ℂ, Function.Injective p ∧
      univ.image p = X ∧ Monotone fun i => (p i).arg := by
    let e : Fin (3 * r) ≃ X := (finCongr hX.symm).trans X.equivFin.symm
    let σ := Tuple.sort fun i => (e i : ℂ).arg
    refine ⟨fun i => e (σ i), fun i j h => σ.injective (e.injective (Subtype.ext h)), ?_,
      Tuple.monotone_sort fun i => (e i : ℂ).arg⟩
    ext z
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (e (σ i)).2
    · intro hz
      exact ⟨σ.symm (e.symm ⟨z, hz⟩), by simp⟩
  have hpmem : ∀ i, p i ∈ X := fun i => hpX ▸ mem_image_of_mem p (mem_univ i)
  have hpne : ∀ i, p i ≠ 0 := fun i h => h0 (h ▸ hpmem i)
  let q : Fin r → Fin 3 → Fin (3 * r) := fun k j => ⟨k + j * r, by
    have h1 := k.2
    have h2 : (j : ℕ) * r ≤ 2 * r := Nat.mul_le_mul_right r (by omega)
    omega⟩
  have hq : ∀ k l i j, q k i = q l j → k = l := fun k l i j h => by
    have h1 : (k : ℕ) + i * r = l + j * r := congrArg Fin.val h
    have h2 := congrArg (· % r) h1
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.2, Nat.mod_eq_of_lt l.2] at h2
    exact Fin.ext h2
  refine ⟨fun k => univ.image fun j => p (q k j), fun k y hy => ?_, fun k l hkl => ?_,
    fun k => ?_⟩
  · obtain ⟨j, -, rfl⟩ := mem_image.1 hy
    exact hpmem _
  · refine Finset.disjoint_left.2 fun y hy hy' => hkl ?_
    obtain ⟨i, -, rfl⟩ := mem_image.1 hy
    obtain ⟨j, -, h⟩ := mem_image.1 hy'
    exact (hq _ _ _ _ (hinj h)).symm
  by_contra hnot
  -- a functional that is positive on the triangle
  obtain ⟨f, u, hu0, hu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((Finset.finite_toSet _).isCompact_convexHull ℝ).isClosed hnot
  have hpos : ∀ j, 0 < f (p (q k j)) := fun j => by
    have h1 := hu _ (subset_convexHull ℝ _ (mem_coe.2 (mem_image_of_mem _ (mem_univ j))))
    rw [map_zero] at hu0
    exact hu0.trans h1
  obtain ⟨c, α, hc, hα, hf⟩ := exists_eq_norm_mul_cos (f : ℂ →ₗ[ℝ] ℝ)
  have hc0 : 0 < c := by
    refine hc.lt_of_ne fun h => ?_
    have h1 := hpos 0
    have h2 := hf (p (q k 0))
    rw [← h, zero_mul] at h2
    exact absurd h2 (ne_of_gt h1)
  have hsign : ∀ i, 0 < f (p i) ↔ 0 < Real.cos ((p i).arg - α) := fun i => by
    change 0 < (f : ℂ →ₗ[ℝ] ℝ) (p i) ↔ _
    rw [hf, mul_pos_iff_of_pos_left hc0, mul_pos_iff_of_pos_left (norm_pos_iff.2 (hpne i))]
  let J : Finset (Fin (3 * r)) := {i | ¬ 0 < f (p i)}
  have hmemJ : ∀ i, i ∈ J ↔ ¬ 0 < f (p i) := fun i => by simp [J]
  have hJ : r ≤ #J := by
    refine (hd (-(f : ℂ →ₗ[ℝ] ℝ))).trans ?_
    rw [← card_image_of_injective J hinj]
    refine card_le_card fun y hy => ?_
    obtain ⟨hyX, hy0⟩ := mem_filter.1 hy
    obtain ⟨i, -, rfl⟩ := mem_image.1 (hpX.symm ▸ hyX)
    refine mem_image_of_mem p ((hmemJ i).2 (not_lt.2 ?_))
    simpa using hy0
  have harg : ∀ i, (p i).arg ∈ Set.Ioc (-Real.pi) Real.pi := fun i => Complex.arg_mem_Ioc _
  have hkr := k.2
  rcases cos_sub_pos_or hα with h | h
  · -- the points with positive values are consecutive
    have h1 : J ⊆ univ \ Icc (q k 0) (q k 2) := fun i hi => by
      refine mem_sdiff.2 ⟨mem_univ i, fun hi' => (hmemJ i).1 hi ?_⟩
      rw [mem_Icc] at hi'
      exact (hsign i).2 (h _ (harg _) _ _ (harg _) (hmono hi'.1) (hmono hi'.2)
        ((hsign _).1 (hpos 0)) ((hsign _).1 (hpos 2)))
    have h2 := card_le_card h1
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, Fin.card_Icc] at h2
    simp only [q, Fin.val_zero, Fin.val_two, zero_mul, add_zero] at h2
    omega
  · -- the other points are consecutive
    have hne : J.Nonempty := card_pos.1 (by omega)
    have h1 : J ⊆ Icc (J.min' hne) (J.max' hne) := fun i hi =>
      mem_Icc.2 ⟨J.min'_le i hi, J.le_max' i hi⟩
    have h2 := card_le_card h1
    rw [Fin.card_Icc] at h2
    have h3 : ∀ j, ¬ (J.min' hne ≤ q k j ∧ q k j ≤ J.max' hne) := fun j hj => by
      have h4 := h _ (harg _) _ _ (harg _) (hmono hj.1) (hmono hj.2)
        (not_lt.1 (mt (hsign _).2 ((hmemJ _).1 (J.min'_mem hne))))
        (not_lt.1 (mt (hsign _).2 ((hmemJ _).1 (J.max'_mem hne))))
      exact absurd ((hsign _).1 (hpos j)) (not_lt.2 h4)
    have h5 := h3 0
    have h6 := h3 1
    have h7 := h3 2
    simp only [q, Fin.le_def, Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul,
      add_zero] at h5 h6 h7
    have h8 := (J.max' hne).2
    omega

/-! ### Removal of a point -/

private theorem exists_forall_le_card_erase {r : ℕ} {X : Finset ℂ} (hX : 3 * r < #X)
    (hd : ∀ φ : ℂ →ₗ[ℝ] ℝ, r ≤ #{y ∈ X | 0 ≤ φ y}) :
    ∃ p ∈ X, ∀ φ : ℂ →ₗ[ℝ] ℝ, r ≤ #{y ∈ X.erase p | 0 ≤ φ y} := by
  classical
  by_contra! hcon
  choose! φ hφ using hcon
  -- the halfplane of `p` contains `p` and has exactly `r` points
  have hp : ∀ p ∈ X, 0 ≤ φ p p ∧ #{y ∈ X | 0 ≤ φ p y} ≤ r := by
    intro p hpX
    have h1 := hd (φ p)
    have h2 := hφ p hpX
    rw [filter_erase] at h2
    have h3 : p ∈ ({y ∈ X | 0 ≤ φ p y} : Finset ℂ) := by
      by_contra h
      rw [erase_eq_of_notMem h] at h2
      omega
    rw [card_erase_of_mem h3] at h2
    exact ⟨(mem_filter.1 h3).2, by omega⟩
  have hcover : ∀ T ⊆ X, #T ≤ 3 → ¬ ∀ z ∈ X, ∃ p ∈ T, 0 ≤ φ p z := by
    intro T hT hT3 h
    have h1 : X ⊆ T.biUnion fun p => {y ∈ X | 0 ≤ φ p y} := fun z hz => by
      obtain ⟨p, hp, hpz⟩ := h z hz
      exact mem_biUnion.2 ⟨p, hp, mem_filter.2 ⟨hz, hpz⟩⟩
    have h2 := (card_le_card h1).trans (card_biUnion_le_card_mul _ _ r fun p hpT =>
      (hp p (hT hpT)).2)
    have := h2.trans (Nat.mul_le_mul_right r hT3)
    omega
  obtain ⟨y, hy⟩ : (⋂ p ∈ X, {y : ℂ | φ p y < 0}).Nonempty := by
    refine Convex.helly_theorem' (𝕜 := ℝ) (fun p _ => convex_halfSpace_lt (φ p).isLinear 0)
      fun T hT hc => ?_
    rw [Complex.finrank_real_complex] at hc
    by_contra hempty
    refine hcover T hT hc fun z _ => ?_
    by_contra! hz
    exact hempty ⟨z, Set.mem_iInter₂.2 hz⟩
  rw [Set.mem_iInter₂] at hy
  have hne : X.Nonempty := card_pos.1 (by omega)
  have hy0 : y ≠ 0 := by
    rintro rfl
    obtain ⟨p, hpX⟩ := hne
    have : φ p 0 < 0 := hy p hpX
    simp at this
  -- two extreme halfplanes cover all points
  let t : ℂ → ℝ := fun p => φ p (y * Complex.I) / (-φ p y)
  have hφt : ∀ p ∈ X, ∀ z, φ p z = -φ p y * (-(z / y).re + (z / y).im * t p) := by
    intro p hpX z
    have h1 : -φ p y ≠ 0 := (neg_pos.2 (hy p hpX)).ne'
    have h2 : z = (z / y).re • y + (z / y).im • (y * Complex.I) := by
      rw [Complex.real_smul, Complex.real_smul]
      calc z = z / y * y := (div_mul_cancel₀ z hy0).symm
        _ = ((z / y).re + (z / y).im * Complex.I) * y := by rw [Complex.re_add_im]
        _ = _ := by ring
    have h3 : φ p z = (z / y).re * φ p y + (z / y).im * φ p (y * Complex.I) := by
      conv_lhs => rw [h2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [h3, mul_add, mul_left_comm, mul_div_cancel₀ _ h1]
    ring
  obtain ⟨a, haX, ha⟩ := X.exists_min_image t hne
  obtain ⟨b, hbX, hb⟩ := X.exists_max_image t hne
  refine hcover {a, b} (insert_subset haX (singleton_subset_iff.2 hbX))
    (card_le_two.trans (by omega)) fun z hz => ?_
  have h1 := (hp z hz).1
  rw [hφt z hz, mul_nonneg_iff_of_pos_left (neg_pos.2 (hy z hz))] at h1
  rcases le_total 0 (z / y).im with h2 | h2
  · refine ⟨b, by simp, ?_⟩
    rw [hφt b hbX, mul_nonneg_iff_of_pos_left (neg_pos.2 (hy b hbX))]
    linarith [mul_le_mul_of_nonneg_left (hb z hz) h2]
  · refine ⟨a, by simp, ?_⟩
    rw [hφt a haX, mul_nonneg_iff_of_pos_left (neg_pos.2 (hy a haX))]
    linarith [mul_le_mul_of_nonpos_left (ha z hz) h2]

/-! ### The theorem -/

private theorem isDivisiblePoint_of_zero_notMem {r : ℕ} {X : Finset ℂ} (h0 : (0 : ℂ) ∉ X)
    (hX : 3 * r ≤ #X) (hd : ∀ φ : ℂ →ₗ[ℝ] ℝ, r ≤ #{y ∈ X | 0 ≤ φ y}) :
    IsDivisiblePoint r X 0 := by
  classical
  induction hn : #X generalizing X with
  | zero => exact isDivisiblePoint_of_card_eq h0 (by omega) hd
  | succ n ih =>
    rcases hX.eq_or_lt with h | h
    · exact isDivisiblePoint_of_card_eq h0 h.symm hd
    · obtain ⟨p, hp, hpd⟩ := exists_forall_le_card_erase h hd
      have h1 := card_erase_of_mem hp
      obtain ⟨A, hA, h2⟩ := ih (fun h => h0 (mem_of_mem_erase h)) (by omega) hpd (by omega)
      exact ⟨A, fun k => (hA k).trans (erase_subset p X), h2⟩

private theorem isDivisiblePoint_complex {r : ℕ} {X : Finset ℂ} (hX : 3 * r ≤ #X)
    (hd : ∀ φ : ℂ →ₗ[ℝ] ℝ, r ≤ #{y ∈ X | 0 ≤ φ y}) : IsDivisiblePoint r X 0 := by
  classical
  by_cases h0 : (0 : ℂ) ∈ X
  swap
  · exact isDivisiblePoint_of_zero_notMem h0 hX hd
  rcases r with _ | r
  · exact ⟨Fin.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0⟩
  -- the origin is one of the parts
  obtain ⟨A, hA, hdisj, hx⟩ := isDivisiblePoint_of_zero_notMem (r := r) (notMem_erase 0 X)
    (by rw [card_erase_of_mem h0]; omega) fun φ => by
      have h1 := hd φ
      rw [filter_erase]
      have := pred_card_le_card_erase (s := {y ∈ X | 0 ≤ φ y}) (a := 0)
      omega
  have h1 : ∀ k, Disjoint {0} (A k) := fun k =>
    disjoint_singleton_left.2 fun h => notMem_erase 0 X (hA k h)
  refine ⟨Fin.cons {0} A, fun k => ?_, fun k l hkl => ?_, fun k => ?_⟩
  · induction k using Fin.cases with
    | zero => simpa using h0
    | succ k => simpa only [Fin.cons_succ] using (hA k).trans (erase_subset 0 X)
  · induction k using Fin.cases with
    | zero =>
      induction l using Fin.cases with
      | zero => exact (hkl rfl).elim
      | succ l => simpa only [Fin.cons_succ, Fin.cons_zero] using h1 l
    | succ k =>
      induction l using Fin.cases with
      | zero => simpa only [Fin.cons_succ, Fin.cons_zero] using (h1 k).symm
      | succ l => simpa only [Fin.cons_succ] using hdisj k l fun h => hkl (h ▸ rfl)
  · induction k using Fin.cases with
    | zero => simp
    | succ k => simpa only [Fin.cons_succ] using hx k

/-- **Divisible points in the plane.** Let `X` be a set of at least `3 r` points in a real vector
space of dimension `2`. A point `x` belongs to the convex hulls of `r` pairwise disjoint subsets of
`X` if and only if every closed halfplane that contains `x` contains at least `r` points of `X`. -/
theorem isDivisiblePoint_iff_forall_le_card {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hV : finrank ℝ V = 2) {r : ℕ} {X : Finset V} (hX : 3 * r ≤ #X) {x : V} :
    IsDivisiblePoint r X x ↔
      ∀ (φ : V →ₗ[ℝ] ℝ) (b : ℝ), b ≤ φ x → r ≤ #{y ∈ X | b ≤ φ y} := by
  classical
  refine ⟨fun h φ b hb => h.le_card_halfspace φ hb, fun h => ?_⟩
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  let e : V ≃ₗ[ℝ] ℂ := LinearEquiv.ofFinrankEq V ℂ (by rw [hV, Complex.finrank_real_complex])
  let f : V →ᵃ[ℝ] ℂ := e.toLinearMap.toAffineMap - AffineMap.const ℝ V (e x)
  have hf : ∀ y, f y = e y - e x := fun y => by simp [f]
  have hinj : Function.Injective f := fun y z hyz => by
    rw [hf, hf, sub_left_inj] at hyz
    exact e.injective hyz
  refine (isDivisiblePoint_map_iff f hinj).1 ?_
  rw [hf x, sub_self]
  refine isDivisiblePoint_complex (by rwa [card_map]) fun φ => ?_
  refine (h (φ ∘ₗ e.toLinearMap) _ le_rfl).trans_eq ?_
  rw [filter_map, card_map]
  congr 1
  ext y
  simp only [mem_filter, LinearMap.comp_apply, LinearEquiv.coe_coe, Function.comp_apply,
    Function.Embedding.coeFn_mk, hf, map_sub, sub_nonneg]

/-- **Five points in the plane.** Every closed halfplane that contains the origin has at least two
of the points `(0, 3)`, `(3, 1)`, `(2, -3)`, `(-2, -3)`, `(-3, 1)`, but there are no two disjoint
sets of these points whose convex hulls contain the origin. -/
theorem exists_pentagon_not_isDivisiblePoint : ∃ X : Finset (Fin 2 → ℝ), #X = 5 ∧
    (∀ (φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (b : ℝ), b ≤ φ 0 → 2 ≤ #{y ∈ X | b ≤ φ y}) ∧
      ¬ IsDivisiblePoint 2 X 0 := by
  classical
  let p : Fin 5 → Fin 2 → ℝ := ![![0, 3], ![3, 1], ![2, -3], ![-2, -3], ![-3, 1]]
  have hinj : Function.Injective p := by
    intro i j h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [p] at h0)
  refine ⟨univ.map ⟨p, hinj⟩, by simp, fun φ b hb => ?_, ?_⟩
  · rw [map_zero] at hb
    obtain ⟨s, t, hst⟩ : ∃ s t : ℝ, ∀ y : Fin 2 → ℝ, φ y = y 0 * s + y 1 * t := by
      refine ⟨φ (Pi.single 0 1), φ (Pi.single 1 1), fun y => ?_⟩
      have h1 : y = y 0 • Pi.single 0 1 + y 1 • Pi.single 1 1 := by
        ext i
        fin_cases i <;> simp
      conv_lhs => rw [h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [filter_map, card_map]
    by_contra! hlt
    -- all values with at most one exception are negative
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, ∀ i ≠ i₀, φ (p i) < 0 := by
      by_cases h : ∃ i, 0 ≤ φ (p i)
      · obtain ⟨i, hi⟩ := h
        refine ⟨i, fun j hj => ?_⟩
        by_contra! hj0
        refine absurd hlt (not_lt.2 ?_)
        refine (card_pair hj).symm.trans_le (card_le_card fun k hk => mem_filter.2 ⟨mem_univ _, ?_⟩)
        rcases mem_insert.1 hk with rfl | hk
        · exact hb.trans hj0
        · exact mem_singleton.1 hk ▸ hb.trans hi
      · push Not at h
        exact ⟨0, fun i _ => h i⟩
    have h0 := hi₀ 0
    have h1 := hi₀ 1
    have h2 := hi₀ 2
    have h3 := hi₀ 3
    have h4 := hi₀ 4
    simp only [hst, p, Matrix.cons_val] at h0 h1 h2 h3 h4
    fin_cases i₀ <;> simp at h0 h1 h2 h3 h4 <;> linarith
  · rintro ⟨A, hA, hdisj, h0⟩
    -- a set whose convex hull contains the origin has at least three points
    have key : ∀ k, 3 ≤ #(A k) := by
      intro k
      by_contra! hlt
      have hne : (A k).Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro h
        simpa [h] using h0 k
      obtain ⟨x, y, hxy⟩ : ∃ x y, A k = {x, y} := by
        have := card_pos.2 hne
        rcases (by omega : #(A k) = 1 ∨ #(A k) = 2) with h | h
        · obtain ⟨x, hx⟩ := card_eq_one.1 h
          exact ⟨x, x, by rw [hx, pair_eq_singleton]⟩
        · obtain ⟨x, y, -, h⟩ := card_eq_two.1 h
          exact ⟨x, y, h⟩
      obtain ⟨i, -, rfl⟩ := mem_map.1 (hA k (hxy ▸ mem_insert_self x {y}))
      obtain ⟨j, -, rfl⟩ := mem_map.1 (hA k (hxy ▸ mem_insert_of_mem (mem_singleton_self y)))
      have h1 := h0 k
      rw [hxy, coe_pair, convexHull_pair] at h1
      obtain ⟨a, b, ha, hb, hab, h2⟩ := h1
      have h3 := congrFun h2 0
      have h4 := congrFun h2 1
      simp only [Function.Embedding.coeFn_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at h3 h4
      fin_cases i <;> fin_cases j <;> simp [p] at h3 h4 <;> linarith
    have h1 := card_le_card (union_subset (hA 0) (hA 1))
    rw [card_union_of_disjoint (hdisj 0 1 (by decide)), card_map, card_univ,
      Fintype.card_fin] at h1
    have := key 0
    have := key 1
    omega

end TopComb
