module

public import TopComb.OrthogonalFrames.Cuts
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

/-!
# Orthogonal points with equal values

Let `X` be a free `ℤ/2`-space with `w₁^k ≠ 0`, `φ` an odd map from `X` to the unit sphere of a real
inner product space, and `g : X → ℝ` even.

* `TopComb.Z2.HeightGE.exists_almost_orthogonal`: if `g` is bounded and `ε > 0`, there are
  `x₀, …, x_k ∈ X` with `|⟪φ xᵢ, φ xⱼ⟫| < ε` and `|g xᵢ - g xⱼ| < ε` for `i ≠ j`.
* `TopComb.Z2.HeightGE.exists_orthonormal`: if `X` is compact, there are `x₀, …, x_k ∈ X` with
  `φ x₀, …, φ x_k` orthonormal and `g x₀ = ⋯ = g x_k`.
  `TopComb.Z2.HeightGE.exists_orthonormal_eq` is the version for functions that are not even.
* `TopComb.Z2.HeightGE.exists_orthonormal_orbits`: if `X` is compact with `w₁^{dn} ≠ 0`, where
  `d, n ≥ 1`, and `f : X → ℝ^d` is continuous, there are `n` points `xᵢ` with orthonormal images
  `φ xᵢ` such that `f` has one value on all `2 n` points `± xᵢ`.

The first statement is proved by induction on `k`. Let `γ` be a path from a point where `g` is
almost minimal to a point where `g` is almost maximal. The pairs `(t, y)` with `φ y ⊥ φ (γ t)` and
`g y = g (γ t)` form a set of height at least `k - 1` for the involution of `y`, by
`TopComb.Z2.HeightGE.slab`. The induction hypothesis for this set and the function `t` gives `k`
points `yᵢ` with one value of `t`, and `γ t` is the last point.
-/

noncomputable section

open Set Topology
open scoped unitInterval RealInnerProductSpace

namespace TopComb.Z2

open Examples

/-! ### A function on the circle -/

/-- For `a ≥ 0` the difference of `v` and the value of `G` at time `1 - a`, with a correction of
size `δ`; for `a ≤ 0` an interpolation from its value at `a = 0` to minus its value at `a = 1`. -/
private def arc (G : ℝ → ℝ) (δ a v : ℝ) : ℝ :=
  (1 + min a 0) * (v - G (1 - max a 0) + δ * (2 * max a 0 - 1)) + min a 0 * (v - G 0 + δ)

private theorem arc_of_nonneg (G : ℝ → ℝ) (δ : ℝ) {a : ℝ} (v : ℝ) (ha : 0 ≤ a) :
    arc G δ a v = v - G (1 - a) + δ * (2 * a - 1) := by
  rw [arc, min_eq_right ha, max_eq_left ha]; ring

private theorem arc_of_nonpos {G : ℝ → ℝ} {δ a v : ℝ} (ha : a ≤ 0) (ha' : -1 ≤ a)
    (h0 : G 0 < v + δ / 2) (h1 : v - δ / 2 < G 1) : arc G δ a v ≤ -(δ / 2) := by
  rw [arc, min_eq_left ha, max_eq_right ha, sub_zero]
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + a) (by linarith : 0 ≤ G 1 + δ / 2 - v),
    mul_nonneg (neg_nonneg.2 ha) (by linarith : 0 ≤ v + δ / 2 - G 0)]

private theorem arc_neg_one (G : ℝ → ℝ) (δ v : ℝ) : arc G δ (-1) v = -arc G δ 1 v := by
  have h : (-1 : ℝ) ≤ 0 := by norm_num
  simp only [arc, min_eq_left h, max_eq_right h, min_eq_right (zero_le_one' ℝ),
    max_eq_left (zero_le_one' ℝ)]
  ring_nf

/-- The function `arc` on the upper half of the circle, extended to an odd function. -/
private def loop (G : ℝ → ℝ) (δ : ℝ) (z : (ℝ × ℝ) × ℝ) : ℝ :=
  if 0 ≤ z.1.2 then arc G δ z.1.1 z.2 else -arc G δ (-z.1.1) z.2

private theorem continuous_loop {Z : Type*} [TopologicalSpace Z] {G : ℝ → ℝ} (hG : Continuous G)
    (δ : ℝ) {f : Z → (ℝ × ℝ) × ℝ} (hf : Continuous f)
    (h : ∀ z, (f z).1.1 ^ 2 + (f z).1.2 ^ 2 = 1) : Continuous fun z => loop G δ (f z) := by
  have ha : Continuous fun z : (ℝ × ℝ) × ℝ => arc G δ z.1.1 z.2 := by unfold arc; fun_prop
  have hb : Continuous fun z : (ℝ × ℝ) × ℝ => -arc G δ (-z.1.1) z.2 := by unfold arc; fun_prop
  refine (ha.comp hf).if_le (hb.comp hf) continuous_const (by fun_prop) fun z hz => ?_
  have h1 := h z
  rw [← hz] at h1
  change arc G δ (f z).1.1 _ = -arc G δ (-(f z).1.1) _
  rcases mul_self_eq_one_iff.1 (by linarith : (f z).1.1 * (f z).1.1 = 1) with h2 | h2
  · rw [h2, arc_neg_one, neg_neg]
  · rw [h2, neg_neg, arc_neg_one]

private theorem loop_neg (G : ℝ → ℝ) (δ a b v : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    loop G δ ((-a, -b), v) = -loop G δ ((a, b), v) := by
  unfold loop
  dsimp only
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith), neg_neg]
  · rw [neg_zero, ite_eq_left le_rfl]
    rcases mul_self_eq_one_iff.1 (by linarith : a * a = 1) with rfl | rfl
    · rw [ite_eq_left le_rfl]; exact arc_neg_one G δ v
    · rw [ite_eq_left le_rfl, arc_neg_one, neg_neg, neg_neg]
  · rw [ite_eq_right (by linarith), ite_eq_left hb.le, neg_neg]

/-- Where `loop` is small, both coordinates have the same sign. -/
private theorem loop_large {G : ℝ → ℝ} {δ a b v : ℝ} (hab : a ^ 2 + b ^ 2 = 1)
    (h0 : G 0 < v + δ / 2) (h1 : v - δ / 2 < G 1) (hs : a * b ≤ 0) :
    δ / 2 ≤ |loop G δ ((a, b), v)| := by
  have h2 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have h3 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have key {a : ℝ} (ha : a ≤ 0) (ha' : -1 ≤ a) : δ / 2 ≤ |arc G δ a v| :=
    (le_neg_of_le_neg (arc_of_nonpos ha ha' h0 h1)).trans (neg_le_abs _)
  unfold loop
  dsimp only
  split_ifs with hb
  · rcases hb.eq_or_lt with rfl | hb
    · rcases mul_self_eq_one_iff.1 (by linarith : a * a = 1) with rfl | rfl
      · rw [← abs_neg, ← arc_neg_one]
        exact key (by norm_num) le_rfl
      · exact key (by norm_num) le_rfl
    · exact key (by nlinarith) h2
  · rw [abs_neg]
    exact key (by nlinarith) (by linarith)

/-! ### Almost orthogonal points -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem sphere_coord (s : Sphere 1) : (s : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 +
    (s : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq (s : EuclideanSpace ℝ (Fin 2))
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs] at h
  linarith

private theorem sphere_smul (s : Sphere 1) (i : Fin 2) :
    ((((-1 : ℤˣ) • s : Sphere 1) : EuclideanSpace ℝ (Fin 2)) i) =
      -(s : EuclideanSpace ℝ (Fin 2)) i := by
  rw [TauCeti.Sphere.neg_one_smul]
  rfl

/-- The inductive step, for a path along which the bounded even function `g` is almost minimal at
the start and almost maximal at the end. -/
private theorem step {k : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [MulAction ℤˣ Y] [ContinuousConstSMul ℤˣ Y] [IsCancelSMul ℤˣ Y] (hY : HeightGE Y (k + 1))
    (i : C(Y, X)) {φ : X → E} (hφ : Continuous φ)
    (hodd : ∀ y, φ (i ((-1 : ℤˣ) • y)) = -φ (i y)) (hn : ∀ x, ‖φ x‖ = 1) {g : X → ℝ}
    (hg : Continuous g) (heven : ∀ y, g (i ((-1 : ℤˣ) • y)) = g (i y)) (γ : C(I, X)) {δ : ℝ}
    (hδ : 0 < δ) (h0 : ∀ y, g (γ 0) < g (i y) + δ / 2) (h1 : ∀ y, g (i y) - δ / 2 < g (γ 1))
    (ih : ∀ {Z : Type} [TopologicalSpace Z] [T2Space Z] [MulAction ℤˣ Z]
      [ContinuousConstSMul ℤˣ Z] [IsCancelSMul ℤˣ Z], HeightGE Z k → ∀ {ψ : Z → E},
      Continuous ψ → (∀ z, ψ ((-1 : ℤˣ) • z) = -ψ z) → (∀ z, ‖ψ z‖ = 1) → ∀ {u : Z → ℝ},
      Continuous u → (∀ z, u ((-1 : ℤˣ) • z) = u z) → (∀ z, |u z| ≤ 1) → ∀ ε > 0,
      ∃ z : Fin (k + 1) → Z, ∀ i j, i ≠ j → |⟪ψ (z i), ψ (z j)⟫| < ε ∧ |u (z i) - u (z j)| < ε) :
    ∃ x : Fin (k + 2) → X, ∀ i j, i ≠ j →
      |⟪φ (x i), φ (x j)⟫| < 5 * δ ∧ |g (x i) - g (x j)| < 5 * δ := by
  -- The path as a function of a real time, and its values.
  let Γ : C(ℝ, X) := γ.comp ⟨projIcc 0 1 zero_le_one, continuous_projIcc⟩
  let G : ℝ → ℝ := fun t => g (Γ t)
  have hG : Continuous G := hg.comp Γ.continuous
  have hG0 : G 0 = g (γ 0) := by
    change g (γ (projIcc 0 1 zero_le_one 0)) = _
    rw [projIcc_left]; rfl
  have hG1 : G 1 = g (γ 1) := by
    change g (γ (projIcc 0 1 zero_le_one 1)) = _
    rw [projIcc_right]; rfl
  let a (s : Sphere 1) : ℝ := (s : EuclideanSpace ℝ (Fin 2)) 0
  let b (s : Sphere 1) : ℝ := (s : EuclideanSpace ℝ (Fin 2)) 1
  have ha : Continuous a := (EuclideanSpace.proj 0).continuous.comp continuous_subtype_val
  have hb : Continuous b := (EuclideanSpace.proj 1).continuous.comp continuous_subtype_val
  have hab (s) : a s ^ 2 + b s ^ 2 = 1 := sphere_coord s
  have hac (s) : a ((-1 : ℤˣ) • s) = -a s := sphere_smul s 0
  have hbc (s) : b ((-1 : ℤˣ) • s) = -b s := sphere_smul s 1
  have ha1 (s) : |a s| ≤ 1 :=
    abs_le_one_iff_mul_self_le_one.2 (by nlinarith [hab s, sq_nonneg (b s)])
  -- The two functions on the product of the circle and `Y`.
  let h : Sphere 1 × Y → ℝ := fun z => loop G δ ((a z.1, b z.1), g (i z.2))
  let q : Sphere 1 × Y → ℝ := fun z => ⟪φ (i z.2), φ (Γ (1 - |a z.1|))⟫
  have hh : Continuous h := continuous_loop hG δ
    (f := fun z : Sphere 1 × Y => ((a z.1, b z.1), g (i z.2)))
    (((ha.comp continuous_fst).prodMk (hb.comp continuous_fst)).prodMk
      (hg.comp (i.continuous.comp continuous_snd))) fun z => hab z.1
  have hq : Continuous q := by fun_prop
  have hhS (s y) : h ((-1 : ℤˣ) • s, y) = -h (s, y) := by
    change loop G δ ((a _, b _), _) = _
    rw [hac, hbc]
    exact loop_neg G δ _ _ _ (hab s)
  have hhY (s y) : h (s, (-1 : ℤˣ) • y) = h (s, y) := by
    change loop G δ (_, g (i _)) = _
    rw [heven]
  have hqS (s y) : q ((-1 : ℤˣ) • s, y) = q (s, y) := by
    change ⟪_, φ (Γ (1 - |a _|))⟫ = _
    rw [hac, abs_neg]
  have hqY (s y) : q (s, (-1 : ℤˣ) • y) = -q (s, y) := by
    change ⟪φ (i _), _⟫ = _
    rw [hodd, inner_neg_left]
  have hlarge (s y) (hs : a s * b s ≤ 0) : δ / 2 ≤ |h (s, y)| :=
    loop_large (hab s) (by rw [hG0]; exact h0 y) (by rw [hG1]; exact h1 y) hs
  let P : Set (Sphere 1 × Y) := {z | 0 < a z.1 + b z.1 ∧ |h z| < δ / 2 ∧ |q z| < δ}
  have hPo : IsOpen P := by
    refine (isOpen_lt continuous_const
      ((ha.comp continuous_fst).add (hb.comp continuous_fst))).inter
      ((isOpen_lt hh.abs continuous_const).inter (isOpen_lt hq.abs continuous_const))
  have hP (c : ℤˣ) (s y) (hz : (s, y) ∈ P) : (s, c • y) ∈ P := by
    rcases Int.units_eq_one_or c with rfl | rfl
    · rwa [one_smul]
    · refine ⟨hz.1, ?_, ?_⟩
      · rw [hhY]; exact hz.2.1
      · rw [hqY, abs_neg]; exact hz.2.2
  have hk : HeightGE (Slab P hP) k := by
    refine HeightGE.slab (coindexGE_sphere 1).heightGE hY hh hq hhS hhY hqS hqY hPo hP ?_ ?_
    · rintro s y ⟨h1, -⟩ ⟨h2, -⟩
      change 0 < a _ + b _ at h2
      rw [hac, hbc] at h2
      change 0 < a s + b s at h1
      linarith
    · intro s y h1 h2
      rcases lt_trichotomy (a s + b s) 0 with h3 | h3 | h3
      · refine Or.inr ⟨?_, ?_, ?_⟩
        · rw [hac, hbc]; linarith
        · rw [hhS, h1, neg_zero, abs_zero]; linarith
        · rw [hqS, h2, abs_zero]; exact hδ
      · have := hlarge s y (by rw [eq_neg_of_add_eq_zero_left h3]; nlinarith [sq_nonneg (b s)])
        rw [h1, abs_zero] at this
        linarith
      · exact Or.inl ⟨h3, by rw [h1, abs_zero]; linarith, by rw [h2, abs_zero]; exact hδ⟩
  -- Uniform continuity along the path.
  obtain ⟨η, hη, hu⟩ : ∃ η > 0, ∀ s t : ℝ, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → |s - t| < η →
      |G (1 - s) - G (1 - t)| < δ ∧ ‖φ (Γ (1 - s)) - φ (Γ (1 - t))‖ < δ := by
    have h1 : ContinuousOn (fun t : ℝ => (G (1 - t), φ (Γ (1 - t)))) (Icc 0 1) := by
      exact (Continuous.prodMk (by fun_prop) (by fun_prop)).continuousOn
    obtain ⟨η, hη, h2⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous h1) δ hδ
    refine ⟨η, hη, fun s t hs ht hst => ?_⟩
    have h3 := h2 s hs t ht hst
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm] at h3
    exact h3
  obtain ⟨z, hz⟩ := ih hk (ψ := fun z => φ (i z.val.2)) (by fun_prop) (fun z => hodd _)
    (fun z => hn _) (u := fun z => |a z.val.1|) (by fun_prop) (fun z => rfl)
    (fun z => by rw [abs_abs]; exact ha1 _) (min δ η) (lt_min hδ hη)
  let t (j : Fin (k + 1)) : ℝ := |a (z j).val.1|
  let y (j : Fin (k + 1)) : Y := (z j).val.2
  have ht (j) : t j ∈ Icc (0 : ℝ) 1 := ⟨abs_nonneg _, ha1 _⟩
  have ht0 (j) : |t j - t 0| < η := by
    by_cases hj : j = 0
    · rw [hj, sub_self, abs_zero]; exact hη
    · exact (hz j 0 hj).2.trans_le (min_le_right _ _)
  -- The points `y j` have almost the value of `g` on the path, and are almost orthogonal to it.
  have hval (j) : |g (i (y j)) - G (1 - t 0)| < 5 / 2 * δ := by
    obtain ⟨h1, h2, -⟩ := (z j).val_mem
    change 0 < a (z j).val.1 + b (z j).val.1 at h1
    have h3 : 0 < a (z j).val.1 * b (z j).val.1 := by
      by_contra! h3
      exact (hlarge _ (y j) h3).not_gt h2
    have h4 : 0 < a (z j).val.1 ∧ 0 < b (z j).val.1 := by
      rcases mul_pos_iff.1 h3 with h | h
      · exact h
      · linarith
    have h5 : h (z j).val = g (i (y j)) - G (1 - t j) + δ * (2 * t j - 1) := by
      change (if 0 ≤ b (z j).val.1 then _ else _) = _
      rw [ite_eq_left h4.2.le]
      have h6 : t j = a (z j).val.1 := abs_of_pos h4.1
      rw [h6]
      exact arc_of_nonneg _ _ _ h4.1.le
    have h7 := abs_lt.1 (hu _ _ (ht j) (ht 0) (ht0 j)).1
    have h8 := abs_lt.1 h2
    rw [h5] at h8
    have h9 := ht j
    rw [abs_lt]
    constructor <;> nlinarith [h9.1, h9.2]
  have horth (j) : |⟪φ (i (y j)), φ (Γ (1 - t 0))⟫| < 2 * δ := by
    have h1 : |⟪φ (i (y j)), φ (Γ (1 - t j))⟫| < δ := (z j).val_mem.2.2
    have h2 : |⟪φ (i (y j)), φ (Γ (1 - t j)) - φ (Γ (1 - t 0))⟫| < δ :=
      (abs_real_inner_le_norm _ _).trans_lt (by
        rw [hn, one_mul]; exact (hu _ _ (ht j) (ht 0) (ht0 j)).2)
    rw [inner_sub_right] at h2
    have h3 := abs_lt.1 h1
    have h4 := abs_lt.1 h2
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨Fin.cons (Γ (1 - t 0)) fun j => i (y j), fun j l hjl => ?_⟩
  induction j using Fin.cases with
  | zero =>
    induction l using Fin.cases with
    | zero => exact absurd rfl hjl
    | succ l =>
      rw [Fin.cons_zero, Fin.cons_succ, real_inner_comm, abs_sub_comm]
      exact ⟨(horth l).trans (by linarith), (hval l).trans (by linarith)⟩
  | succ j =>
    induction l using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, Fin.cons_succ]
      exact ⟨(horth j).trans (by linarith), (hval j).trans (by linarith)⟩
    | succ l =>
      rw [Fin.cons_succ, Fin.cons_succ]
      refine ⟨(hz j l fun h => hjl (congrArg _ h)).1.trans_le ((min_le_left _ _).trans
        (by linarith)), ?_⟩
      have h1 := abs_lt.1 (hval j)
      have h2 := abs_lt.1 (hval l)
      rw [abs_lt]
      constructor <;> linarith

/-- **Almost orthogonal points with almost equal values.** Let `X` be a free `ℤ/2`-space of height
at least `k`, `φ` an odd map from `X` to the unit sphere of an inner product space and `g : X → ℝ`
continuous, even and bounded. For each `ε > 0` there are `k + 1` points of `X` whose images under
`φ` are orthogonal up to `ε` and whose values under `g` agree up to `ε`. -/
theorem HeightGE.exists_almost_orthogonal {k : ℕ} : ∀ {X : Type} [TopologicalSpace X] [T2Space X]
    [MulAction ℤˣ X] [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X], HeightGE X k →
    ∀ {φ : X → E}, Continuous φ → (∀ x, φ ((-1 : ℤˣ) • x) = -φ x) → (∀ x, ‖φ x‖ = 1) →
    ∀ {g : X → ℝ}, Continuous g → (∀ x, g ((-1 : ℤˣ) • x) = g x) → (∃ C, ∀ x, |g x| ≤ C) →
    ∀ ε > 0, ∃ x : Fin (k + 1) → X, ∀ i j, i ≠ j →
      |⟪φ (x i), φ (x j)⟫| < ε ∧ |g (x i) - g (x j)| < ε := by
  induction k with
  | zero =>
    intro X _ _ _ _ _ hX _ _ _ _ _ _ _ _ _ _
    obtain ⟨-, ⟨x⟩, -⟩ := hX
    exact ⟨fun _ => x, fun i j hij => absurd (Subsingleton.elim (α := Fin 1) i j) hij⟩
  | succ k ih =>
    intro X _ _ _ _ _ hX φ hφ hodd hn g hg heven ⟨C, hC⟩ ε hε
    obtain ⟨b, hb⟩ := hX.exists_orbitComponent
    let Y := orbitPreimage (X := X) (pathComponent b)
    have : Nonempty Y := hb.choose_spec.1
    have hbelow : BddBelow (range fun y : Y => g y) :=
      ⟨-C, by rintro _ ⟨y, rfl⟩; exact (abs_le.1 (hC y)).1⟩
    have habove : BddAbove (range fun y : Y => g y) :=
      ⟨C, by rintro _ ⟨y, rfl⟩; exact (abs_le.1 (hC y)).2⟩
    obtain ⟨y0, hy0⟩ := exists_lt_of_ciInf_lt (f := fun y : Y => g y)
      (lt_add_of_pos_right _ (by linarith : 0 < ε / 5 / 2))
    obtain ⟨y1, hy1⟩ := exists_lt_of_lt_ciSup (f := fun y : Y => g y)
      (sub_lt_self _ (by linarith : 0 < ε / 5 / 2))
    obtain ⟨γ, h0, h1⟩ := exists_path_of_mem_orbitComponent y0.2 y1.2
    have h1' : g (γ 1) = g y1 := by
      rcases h1 with h1 | h1
      · rw [h1]
      · rw [h1, heven]
    obtain ⟨x, hx⟩ := step hb (ContinuousMap.subtypeVal _) hφ (fun y => hodd y) hn hg
      (fun y => heven y) γ (by linarith : 0 < ε / 5)
      (fun y => by rw [h0]; exact hy0.trans_le (add_le_add_left (ciInf_le hbelow y) _))
      (fun y => by rw [h1']; exact (sub_le_sub_right (le_ciSup habove y) _).trans_lt hy1)
      (fun {Z} _ _ _ _ _ hZ ψ hψ hψo hψn u hu hue hub ε hε =>
        ih hZ hψ hψo hψn hu hue ⟨1, hub⟩ ε hε)
    refine ⟨x, fun i j hij => ?_⟩
    have := hx i j hij
    rwa [mul_div_cancel₀ _ (by norm_num : (5 : ℝ) ≠ 0)] at this

/-! ### Compact spaces -/

/-- A continuous map from a compact space to a normed group with arbitrarily small values has a
zero. -/
theorem exists_eq_zero_of_forall_norm_lt {Z W : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [NormedAddCommGroup W] {Φ : Z → W} (hΦ : Continuous Φ) (h : ∀ ε > 0, ∃ z, ‖Φ z‖ < ε) :
    ∃ z, Φ z = 0 := by
  have h1 : (0 : W) ∈ closure (range Φ) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨z, hz⟩ := h ε hε
    exact ⟨Φ z, mem_range_self z, by rwa [dist_zero_left]⟩
  rwa [(isCompact_range hΦ).isClosed.closure_eq] at h1

section Compact

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction ℤˣ X]
  [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X]

/-- **Orthonormal points with equal values.** Let `X` be a compact free `ℤ/2`-space of height at
least `k`, `φ` an odd map from `X` to the unit sphere of an inner product space and `g : X → ℝ`
continuous and even. There are `k + 1` points of `X` whose images under `φ` are orthonormal and at
which `g` has the same value. -/
theorem HeightGE.exists_orthonormal {k : ℕ} (h : HeightGE X k) {φ : X → E} (hφ : Continuous φ)
    (hodd : ∀ x, φ ((-1 : ℤˣ) • x) = -φ x) (hn : ∀ x, ‖φ x‖ = 1) {g : X → ℝ} (hg : Continuous g)
    (heven : ∀ x, g ((-1 : ℤˣ) • x) = g x) :
    ∃ x : Fin (k + 1) → X, Orthonormal ℝ (fun i => φ (x i)) ∧ ∀ i j, g (x i) = g (x j) := by
  let Φ (x : Fin (k + 1) → X) : Fin (k + 1) → Fin (k + 1) → ℝ × ℝ := fun i j =>
    if i = j then 0 else (⟪φ (x i), φ (x j)⟫, g (x i) - g (x j))
  have hΦ : Continuous Φ := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    by_cases hij : i = j
    · simp only [Φ, hij, ite_true]; exact continuous_const
    · simp only [Φ, hij, ite_false]; fun_prop
  obtain ⟨C, hC⟩ := (isCompact_range hg.abs).bddAbove
  obtain ⟨x, hx⟩ := exists_eq_zero_of_forall_norm_lt hΦ fun ε hε => by
    obtain ⟨x, hx⟩ := h.exists_almost_orthogonal hφ hodd hn hg heven
      ⟨C, fun x => hC (mem_range_self x)⟩ ε hε
    refine ⟨x, (pi_norm_lt_iff hε).2 fun i => (pi_norm_lt_iff hε).2 fun j => ?_⟩
    by_cases hij : i = j
    · simp only [Φ, hij, ite_true, norm_zero]; exact hε
    · simp only [Φ, hij, ite_false]
      exact max_lt (hx i j hij).1 (hx i j hij).2
  have hx' (i j) (hij : i ≠ j) : ⟪φ (x i), φ (x j)⟫ = 0 ∧ g (x i) - g (x j) = 0 := by
    have h1 : Φ x i j = 0 := by rw [hx]; rfl
    simp only [Φ, hij, ite_false] at h1
    exact Prod.ext_iff.1 h1
  refine ⟨x, ⟨fun i => hn _, fun i j hij => (hx' i j hij).1⟩, fun i j => ?_⟩
  by_cases hij : i = j
  · rw [hij]
  · exact sub_eq_zero.1 (hx' i j hij).2

/-- **Orthonormal points with equal values**, for a function `f` that need not be even: apply
`TopComb.Z2.HeightGE.exists_orthonormal` to the larger one of the two values of `f` on an orbit. -/
theorem HeightGE.exists_orthonormal_eq {k : ℕ} (h : HeightGE X k) {φ : X → E} (hφ : Continuous φ)
    (hodd : ∀ x, φ ((-1 : ℤˣ) • x) = -φ x) (hn : ∀ x, ‖φ x‖ = 1) {f : X → ℝ} (hf : Continuous f) :
    ∃ x : Fin (k + 1) → X, Orthonormal ℝ (fun i => φ (x i)) ∧ ∀ i j, f (x i) = f (x j) := by
  obtain ⟨x, hx, hg⟩ := h.exists_orthonormal hφ hodd hn
    (g := fun x => max (f x) (f ((-1 : ℤˣ) • x))) (by fun_prop) fun x => by
      rw [smul_smul, show (-1 : ℤˣ) * -1 = 1 from rfl, one_smul, max_comm]
  have hy (i) : ∃ y : X, (φ y = φ (x i) ∨ φ y = -φ (x i)) ∧
      f y = max (f (x i)) (f ((-1 : ℤˣ) • x i)) := by
    rcases max_choice (f (x i)) (f ((-1 : ℤˣ) • x i)) with h | h
    · exact ⟨x i, Or.inl rfl, h.symm⟩
    · exact ⟨(-1 : ℤˣ) • x i, Or.inr (hodd _), h.symm⟩
  choose y hy hfy using hy
  refine ⟨y, ⟨fun i => hn _, fun i j hij => ?_⟩, fun i j => by rw [hfy, hfy, hg i j]⟩
  have h1 : ⟪φ (x i), φ (x j)⟫ = 0 := hx.2 hij
  rcases hy i with h2 | h2 <;> rcases hy j with h3 | h3 <;>
    simp only [h2, h3, inner_neg_left, inner_neg_right, h1, neg_zero]

/-- A continuous real function on an interval without integer values changes by less than one. -/
theorem abs_sub_lt_one_of_forall_ne_intCast {u : I → ℝ} (hu : Continuous u)
    (h : ∀ t (z : ℤ), u t ≠ z) (s t : I) : |u s - u t| < 1 := by
  have key (s t : I) : u s - u t < 1 := by
    by_contra! h1
    have h2 : (⌊u t⌋ : ℝ) + 1 ∈ Icc (u t) (u s) :=
      ⟨(Int.lt_floor_add_one _).le, by linarith [Int.floor_le (u t)]⟩
    obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hu ⟨t, h2.1⟩ ⟨s, h2.2⟩
    exact h r (⌊u t⌋ + 1) (by rw [hr]; push_cast; rfl)
  exact abs_lt.2 ⟨by linarith [key t s], key s t⟩

/-- **Orthonormal orbits with one value.** Let `X` be a compact free `ℤ/2`-space of height at least
`d n`, where `d, n ≥ 1`, let `φ` be an odd map from `X` to the unit sphere of an inner product space
and `f : X → ℝ^d` continuous. There are `n` points `xᵢ` of `X` whose images under `φ` are
orthonormal, such that `f` has the same value at all `2 n` points `xᵢ` and `-xᵢ`. The statement is
for `n = m + 1`. -/
theorem HeightGE.exists_orthonormal_orbits {d m : ℕ} (hd : 0 < d) (h : HeightGE X (d * (m + 1)))
    {φ : X → E} (hφ : Continuous φ) (hodd : ∀ x, φ ((-1 : ℤˣ) • x) = -φ x)
    (hn : ∀ x, ‖φ x‖ = 1) {f : X → Fin d → ℝ} (hf : Continuous f) :
    ∃ x : Fin (m + 1) → X, Orthonormal ℝ (fun i => φ (x i)) ∧
      ∃ c, ∀ i, f (x i) = c ∧ f ((-1 : ℤˣ) • x i) = c := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  -- The even part of `f`.
  let F (i : Fin (e + 1)) (x : X) : ℝ := (f x i + f ((-1 : ℤˣ) • x) i) / 2
  have hneg (x : X) : (-1 : ℤˣ) • (-1 : ℤˣ) • x = x := by
    rw [smul_smul, show (-1 : ℤˣ) * -1 = 1 from rfl, one_smul]
  have hσ : Continuous fun x : X => (-1 : ℤˣ) • x := continuous_const_smul _
  have hF (i) : Continuous (F i) := by
    have := (continuous_pi_iff.1 (hf.comp hσ)) i
    exact ((continuous_pi_iff.1 hf i).add this).div_const _
  have hFe (i x) : F i ((-1 : ℤˣ) • x) = F i x := by
    change (_ + f ((-1 : ℤˣ) • (-1 : ℤˣ) • x) i) / 2 = _
    rw [hneg, add_comm]
  -- It suffices to find approximate solutions.
  let Φ (x : Fin (m + 1) → X) : Fin (m + 1) → Fin (m + 1) → ℝ × (Fin (e + 1) → ℝ) ×
      (Fin (e + 1) → ℝ) := fun i j => (if i = j then 0 else ⟪φ (x i), φ (x j)⟫,
        fun l => F l (x i) - F l (x j), f (x i) - f ((-1 : ℤˣ) • x i))
  have hΦ : Continuous Φ := by
    refine continuous_pi fun i => continuous_pi fun j => .prodMk ?_ (.prodMk ?_ ?_)
    · by_cases hij : i = j
      · simp only [hij, ite_true]; exact continuous_const
      · simp only [hij, ite_false]; fun_prop
    · exact continuous_pi fun l => ((hF l).comp (continuous_apply i)).sub
        ((hF l).comp (continuous_apply j))
    · exact (hf.comp (continuous_apply i)).sub ((hf.comp hσ).comp (continuous_apply i))
  obtain ⟨x, hx⟩ : ∃ x, Φ x = 0 := by
    refine exists_eq_zero_of_forall_norm_lt hΦ fun ε hε => ?_
    -- The points at which `f` almost identifies the orbit.
    let A : SubMulAction ℤˣ X := ⟨{x | ‖f x - f ((-1 : ℤˣ) • x)‖ < ε}, fun c x hx => by
      rcases Int.units_eq_one_or c with rfl | rfl
      · rwa [one_smul]
      · change ‖f ((-1 : ℤˣ) • x) - f ((-1 : ℤˣ) • (-1 : ℤˣ) • x)‖ < ε
        rw [hneg, norm_sub_rev]
        exact hx⟩
    have hA : HeightGE A ((e + 1) * m) := by
      refine HeightGE.of_odd_map (f := fun x => f x - f ((-1 : ℤˣ) • x))
        (by rwa [show (e + 1) * m + (e + 1) = (e + 1) * (m + 1) by ring]) (hf.sub (hf.comp hσ))
        (fun x => ?_) (isOpen_lt (hf.sub (hf.comp hσ)).norm continuous_const) fun x hx => ?_
      · rw [hneg, neg_sub]
      · change ‖f x - f ((-1 : ℤˣ) • x)‖ < ε
        rw [hx, norm_zero]
        exact hε
    -- Shifted grids: each point avoids one of `e + 1` grids in `ℝ^e`.
    let V (c : Fin (e + 1)) (i : Fin e) (x : A) : ℝ := F i.castSucc x / ε - c / (e + 1)
    have hV (c i) : Continuous (V c i) :=
      (((hF _).comp continuous_subtype_val).div_const _).sub continuous_const
    let W (c : Fin (e + 1)) : SubMulAction ℤˣ A :=
      ⟨{x | ∀ i, V c i x ∈ (range ((↑) : ℤ → ℝ))ᶜ}, fun g x hx i => by
        rcases Int.units_eq_one_or g with rfl | rfl
        · rw [one_smul]; exact hx i
        · have : V c i ((-1 : ℤˣ) • x) = V c i x := by
            change F _ ((-1 : ℤˣ) • x.1) / ε - _ = _
            rw [hFe]
          rw [this]; exact hx i⟩
    obtain ⟨c, hc⟩ := hA.exists_of_open_cover (Nat.succ_ne_zero e) (U := W)
      (fun c => by
        rw [show (W c : Set A) = ⋂ i, V c i ⁻¹' (range ((↑) : ℤ → ℝ))ᶜ by
          ext x
          rw [mem_iInter]
          rfl]
        exact isOpen_iInter_of_finite fun i =>
          Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl.preimage (hV c i))
      fun x => by
        by_contra! hW
        have h1 (c) : ∃ i, ∃ z : ℤ, (z : ℝ) = V c i x := by
          by_contra! h2
          exact hW c fun i ⟨z, hz⟩ => h2 i z hz
        choose p z hz using h1
        obtain ⟨c, c', hcc, hp⟩ := Fintype.exists_ne_map_eq_of_card_lt p (by simp)
        have h2 := hz c
        have h3 := hz c'
        rw [← hp] at h3
        have he : (0 : ℝ) < e + 1 := by positivity
        have h4 : ((c : ℕ) : ℝ) - (c' : ℕ) = ((z c' - z c : ℤ) : ℝ) * (e + 1) := by
          push_cast
          rw [h2, h3]
          simp only [V]
          field_simp
          ring
        have h5 : ((c : ℕ) : ℤ) - (c' : ℕ) = (z c' - z c) * (e + 1) := by exact_mod_cast h4
        have h6 : z c' - z c = 0 := by
          have h7 := c.2
          have h8 := c'.2
          by_contra h9
          rcases lt_or_gt_of_ne h9 with h9 | h9 <;> nlinarith
        rw [h6, zero_mul] at h5
        exact hcc (Fin.ext (by omega))
    -- On a path component of such a piece the first coordinates are almost constant.
    obtain ⟨b, hb⟩ := hc.exists_orbitComponent
    let Y := orbitPreimage (X := W c) (pathComponent b)
    have hY (y y' : Y) (i : Fin e) : |F i.castSucc y.1.1.1 - F i.castSucc y'.1.1.1| < ε := by
      obtain ⟨γ, h0, h1⟩ := exists_path_of_mem_orbitComponent y.2 y'.2
      have h2 := abs_sub_lt_one_of_forall_ne_intCast (u := fun t => V c i (γ t).1)
        ((hV c i).comp (continuous_subtype_val.comp γ.continuous))
        (fun t z hz => (γ t).2 i ⟨z, hz.symm⟩) 0 1
      have h3 : F i.castSucc (γ 1).1.1 = F i.castSucc y'.1.1.1 := by
        rcases h1 with h1 | h1
        · rw [h1]
        · rw [h1]; exact hFe _ _
      have h4 : V c i (γ 0).1 - V c i (γ 1).1 =
          (F i.castSucc y.1.1.1 - F i.castSucc y'.1.1.1) / ε := by
        simp only [V]
        rw [h3, h0]
        ring
      rw [h4, abs_div, abs_of_pos hε, div_lt_one hε] at h2
      exact h2
    obtain ⟨C, hC⟩ := (isCompact_range (hF (Fin.last e)).abs).bddAbove
    have hval : Continuous fun y : Y => y.1.1.1 :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
    obtain ⟨y, hy⟩ := hb.exists_almost_orthogonal (φ := fun y => φ y.1.1.1) (hφ.comp hval)
      (fun y => hodd _) (fun y => hn _) (g := fun y => F (Fin.last e) y.1.1.1)
      ((hF _).comp hval) (fun y => hFe _ _) ⟨C, fun y => hC (mem_range_self _)⟩ ε hε
    refine ⟨fun i => (y i).1.1.1, (pi_norm_lt_iff hε).2 fun i => (pi_norm_lt_iff hε).2 fun j => ?_⟩
    refine max_lt ?_ (max_lt ((pi_norm_lt_iff hε).2 fun l => ?_) (y i).1.1.2)
    · change ‖(if i = j then 0 else ⟪φ (y i).1.1.1, φ (y j).1.1.1⟫ : ℝ)‖ < ε
      split_ifs with hij
      · rwa [norm_zero]
      · exact (hy i j hij).1
    · induction l using Fin.lastCases with
      | last =>
        change ‖F (Fin.last e) (y i).1.1.1 - F (Fin.last e) (y j).1.1.1‖ < ε
        by_cases hij : i = j
        · rwa [hij, sub_self, norm_zero]
        · exact (hy i j hij).2
      | cast l => exact hY (y i) (y j) l
  -- Read off the exact solution.
  have hx' (i j) : Φ x i j = 0 := by rw [hx]; rfl
  have h1 (i) : f ((-1 : ℤˣ) • x i) = f (x i) :=
    (sub_eq_zero.1 (congrArg (fun p => p.2.2) (hx' i i))).symm
  have h2 (l i) : F l (x i) = f (x i) l := by
    change (_ + f ((-1 : ℤˣ) • x i) l) / 2 = _
    rw [h1]; ring
  have h3 (i) : f (x i) = f (x 0) := funext fun l => by
    rw [← h2, ← h2]
    exact sub_eq_zero.1 (congrFun (congrArg (fun p => p.2.1) (hx' i 0)) l)
  refine ⟨x, ⟨fun i => hn _, fun i j hij => ?_⟩, f (x 0), fun i => ⟨h3 i, (h1 i).trans (h3 i)⟩⟩
  have h4 : (if i = j then 0 else ⟪φ (x i), φ (x j)⟫ : ℝ) = 0 := congrArg (fun p => p.1) (hx' i j)
  rwa [ite_eq_right hij] at h4

end Compact

end TopComb.Z2
