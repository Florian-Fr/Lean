module

public import TopComb.Manifold.TopologicalSurface.WordMoves
public import TopComb.Manifold.TopologicalSurface.Compact
public import TopComb.Cech.DoubleCoverCohomology

/-!
# Compact surfaces without first cohomology

A compact connected surface with boundary whose first Čech cohomology with coefficients in `ℤ₂`
vanishes is homeomorphic to the sphere, if its boundary is empty, or to the closed disc, if its
boundary is not empty (`TopComb.Surface.nonempty_homeomorph_sphere_of_subsingleton_cohomology_one`,
`TopComb.Surface.nonempty_homeomorph_closedBall_of_subsingleton_cohomology_one`). The surface has
a polygon model, which can be merged to one polygon with some of its sides glued in pairs
(`TopComb.Surface.PolyComplex.exists_homeomorph_word`), and such a polygon without nontrivial double
covers is a disc or a sphere (`TopComb.Surface.Word.disk_or_sphere`).
-/

@[expose] public section

open Set Topology Function

noncomputable section

universe u

namespace TopComb.Surface

/-! ### The disc with its boundary circle folded -/

/-- A map of the closed disc onto a surface around the origin of `ℝ³`, which folds the boundary
circle to an arc. -/
def spindle (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[z.re, 2 * z.im * √(1 - z.re ^ 2 - z.im ^ 2), 1 - z.re ^ 2 - 2 * z.im ^ 2]

theorem continuous_spindle : Continuous spindle := by
  unfold spindle
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have h1 := Complex.continuous_re
  have h2 := Complex.continuous_im
  fin_cases i <;> simp <;> fun_prop

theorem norm_sq_disk {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ 1 - z.re ^ 2 - z.im ^ 2 := by
  have h := Complex.sq_norm z
  rw [Complex.normSq_apply] at h
  nlinarith [norm_nonneg z]

theorem spindle_sq {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (spindle z 1) ^ 2 + (spindle z 2) ^ 2 = (1 - z.re ^ 2) ^ 2 := by
  have h := Real.sq_sqrt (norm_sq_disk hz)
  simp only [spindle, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons]
  rw [mul_pow, h]; ring

theorem spindle_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1) : spindle z ≠ 0 := by
  intro h
  have h1 := spindle_sq hz
  have h2 : spindle z 0 = z.re := rfl
  rw [h] at h1 h2
  simp only [PiLp.zero_apply] at h1 h2
  rw [← h2] at h1
  norm_num at h1

/-- The points of the disc over a point of the sphere. -/
theorem spindle_fiber {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) {l : ℝ} (hl : 0 < l)
    (h : spindle z = l • spindle w) :
    z = w ∨ ‖z‖ = 1 ∧ w = (starRingEnd ℂ) z := by
  have h0 : z.re = l * w.re := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 : spindle z 1 = l * spindle w 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 : spindle z 2 = l * spindle w 2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  have e1 := spindle_sq hz
  have e2 := spindle_sq hw
  have n1 := norm_sq_disk hz
  have n2 := norm_sq_disk hw
  have h3 : 1 - z.re ^ 2 = l * (1 - w.re ^ 2) := by
    refine (sq_eq_sq₀ (by nlinarith [sq_nonneg z.im])
      (mul_nonneg hl.le (by nlinarith [sq_nonneg w.im]))).1 ?_
    rw [← e1, h1, h2]
    linear_combination l ^ 2 * e2
  have h4 : (1 - l) * (1 + l * w.re ^ 2) = 0 := by
    rw [h0] at h3; linear_combination h3
  have h5 : l = 1 := by
    rcases mul_eq_zero.1 h4 with h5 | h5
    · linarith
    · have : 0 ≤ l * w.re ^ 2 := by positivity
      linarith
  subst h5
  rw [one_mul] at h0 h1 h2
  have h6 : 1 - z.re ^ 2 - 2 * z.im ^ 2 = 1 - w.re ^ 2 - 2 * w.im ^ 2 := h2
  have h7 : 2 * z.im * √(1 - z.re ^ 2 - z.im ^ 2) = 2 * w.im * √(1 - w.re ^ 2 - w.im ^ 2) := h1
  have h8 : z.im ^ 2 = w.im ^ 2 := by rw [h0] at h6; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h8 with h9 | h9
  · exact .inl (Complex.ext h0 h9)
  · rw [← h8, ← h0] at h7
    have h10 : w.im = -z.im := by linarith
    rw [h10] at h7
    have h11 : z.im * √(1 - z.re ^ 2 - z.im ^ 2) = 0 := by linarith
    rcases mul_eq_zero.1 h11 with h12 | h12
    · exact .inl (Complex.ext h0 (by rw [h9, h10, h12]; simp))
    · refine .inr ⟨?_, Complex.ext (by rw [Complex.conj_re, h0]) (by rw [Complex.conj_im, h10])⟩
      have h13 := (Real.sqrt_eq_zero n1).1 h12
      have h14 := Complex.sq_norm z
      rw [Complex.normSq_apply] at h14
      have : ‖z‖ ^ 2 = 1 := by nlinarith
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 this

theorem spindle_conj (z : ℂ) (hz : ‖z‖ = 1) : spindle ((starRingEnd ℂ) z) = spindle z := by
  have h := Complex.sq_norm z
  rw [Complex.normSq_apply, hz] at h
  have h1 : 1 - z.re ^ 2 - z.im ^ 2 = 0 := by nlinarith
  unfold spindle
  simp only [Complex.conj_re, Complex.conj_im, neg_sq, h1, Real.sqrt_zero, mul_zero]

/-- Every direction in `ℝ³` meets the image of the disc. -/
theorem exists_spindle {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ ∃ l : ℝ, 0 < l ∧ spindle z = l • v := by
  have hv2 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq v
    rw [hv, Fin.sum_univ_three] at this
    simp only [Real.norm_eq_abs, sq_abs] at this
    linarith
  set a := v 0
  set b := v 1
  set c := v 2
  set r := √(1 - a ^ 2)
  have hr : r ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg b, sq_nonneg c])
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := by nlinarith [sq_nonneg a]
  obtain ⟨l, hl, hl1⟩ : ∃ l ∈ Icc (0 : ℝ) 2, a ^ 2 * l ^ 2 + l * r = 1 := by
    have hc : ContinuousOn (fun l : ℝ => a ^ 2 * l ^ 2 + l * r) (Icc 0 2) := by fun_prop
    have := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2) hc
    exact this ⟨by norm_num, by nlinarith⟩
  have hl0 : 0 < l := by
    rcases hl.1.eq_or_lt with h | h
    · rw [← h] at hl1; norm_num at hl1
    · exact h
  have hc : |c| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg b]) hr0
  rw [abs_le] at hc
  have p1 : 0 ≤ (l * r - l * c) / 2 := by
    have := mul_le_mul_of_nonneg_left hc.2 hl0.le; linarith
  have p2 : 0 ≤ (l * r + l * c) / 2 := by
    have := mul_le_mul_of_nonneg_left hc.1 hl0.le; linarith
  have q1 := Real.sq_sqrt p1
  have hprod : 2 * (√((l * r - l * c) / 2) * √((l * r + l * c) / 2)) = l * |b| := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, q1, Real.sq_sqrt p2, mul_pow, sq_abs]
    linear_combination l ^ 2 * hr - l ^ 2 * hv2
  obtain ⟨y, hy, hy2⟩ : ∃ y : ℝ, y ^ 2 = (l * r - l * c) / 2 ∧
      2 * y * √((l * r + l * c) / 2) = l * b := by
    rcases le_total 0 b with h | h
    · refine ⟨_, q1, ?_⟩
      rw [abs_of_nonneg h] at hprod; linarith
    · refine ⟨-√((l * r - l * c) / 2), by rw [neg_sq, q1], ?_⟩
      rw [abs_of_nonpos h] at hprod; linarith
  have e : 1 - (l * a) ^ 2 - y ^ 2 = (l * r + l * c) / 2 := by rw [hy]; nlinarith
  refine ⟨⟨l * a, y⟩, ?_, l, hl0, ?_⟩
  · have := Complex.sq_norm ⟨l * a, y⟩
    rw [Complex.normSq_mk] at this
    nlinarith [norm_nonneg (⟨l * a, y⟩ : ℂ)]
  · ext i
    fin_cases i
    · rfl
    · change 2 * y * √(1 - (l * a) ^ 2 - y ^ 2) = l * b
      rw [e, hy2]
    · change 1 - (l * a) ^ 2 - 2 * y ^ 2 = l * c
      rw [hy]; nlinarith

namespace Word

variable {W : Word}

/-- **The sphere as a polygon with two sides.** The disc with two sides that are glued to each other
with opposite directions is a sphere. -/
theorem nonempty_homeomorph_sphere (hN : W.N = 2) (h : W.pair 0 = 1) (hinv : W.inv 0 = true) :
    Nonempty (W.Space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hz : ∀ z : Disk, ‖(z : ℂ)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
  let g : Disk → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z =>
    ⟨‖spindle z‖⁻¹ • spindle z, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (spindle_ne_zero (hz z)))]⟩
  have hg : Continuous g := by
    have h1 : Continuous fun z : Disk => spindle z := continuous_spindle.comp continuous_subtype_val
    exact ((h1.norm.inv₀ fun z => norm_ne_zero_iff.2 (spindle_ne_zero (hz z))).smul h1).subtype_mk _
  have hgs : Surjective g := by
    intro v
    obtain ⟨z, hz1, l, hl, h1⟩ := exists_spindle (mem_sphere_zero_iff_norm.1 v.2)
    refine ⟨⟨z, mem_closedBall_zero_iff.2 hz1⟩, Subtype.ext ?_⟩
    change ‖spindle z‖⁻¹ • spindle z = v
    rw [h1, norm_smul, mem_sphere_zero_iff_norm.1 v.2, mul_one, Real.norm_of_nonneg hl.le,
      smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
  have hconj : ∀ t : ℝ, circ (1 - t) = (starRingEnd ℂ) (circ t) := fun t => by
    rw [conj_circ, ← circ_add_one (-t)]; congr 1; ring
  have hedge : ∀ τ : ℝ, (edgeDisk 2 0 τ : ℂ) = circ (τ / 2) ∧
      (edgeDisk 2 1 (1 - τ) : ℂ) = (starRingEnd ℂ) (circ (τ / 2)) := fun τ => by
    refine ⟨by rw [coe_edgeDisk]; congr 1; push_cast; ring, ?_⟩
    rw [coe_edgeDisk, ← hconj]; congr 1; push_cast; ring
  have hrel : ∀ τ ∈ Icc (0 : ℝ) 1, W.Rel (edgeDisk 2 0 τ) (edgeDisk 2 1 (1 - τ)) := fun τ hτ =>
    ⟨0, W.pos, by omega, τ, hτ, by rw [hN], by rw [hN, h, hinv]; rfl⟩
  have hgrel : ∀ a b, W.Rel a b → g a = g b := by
    have key : ∀ τ, g (edgeDisk 2 0 τ) = g (edgeDisk 2 1 (1 - τ)) := fun τ => by
      have : spindle (edgeDisk 2 1 (1 - τ)) = spindle (edgeDisk 2 0 τ) := by
        rw [(hedge τ).1, (hedge τ).2, spindle_conj _ (norm_circ _)]
      apply Subtype.ext
      simp only [g, this]
    rintro a b ⟨k, hk, hne, τ, hτ, rfl, rfl⟩
    rw [hN] at hk ⊢
    have h10 : W.pair 1 = 0 := by rw [← h, W.pair_pair 0 W.pos]
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [h, hinv]; exact key τ
    · have h3 : W.inv 1 = true := by rw [← h, W.inv_pair 0 W.pos, hinv]
      rw [h10, h3, flipParam_true, key (1 - τ), sub_sub_cancel]
  refine ⟨homeomorphOfFibers (Quot.mk W.Rel) g isQuotientMap_quot_mk
    (isQuotientMap_of_compact hg hgs) fun z w => ?_⟩
  constructor
  · intro hzw
    have hzw' := Quot.eqvGen_exact hzw
    clear hzw
    induction hzw' with
    | rel a b h => exact hgrel a b h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro hzw
    have h1 : ‖spindle z‖⁻¹ • spindle z = ‖spindle w‖⁻¹ • spindle w := congrArg Subtype.val hzw
    have hz0 := norm_pos_iff.2 (spindle_ne_zero (hz z))
    have hw0 := norm_pos_iff.2 (spindle_ne_zero (hz w))
    have h2 : spindle z = (‖spindle z‖ * ‖spindle w‖⁻¹) • spindle w := by
      rw [← smul_smul, ← h1, smul_smul, mul_inv_cancel₀ hz0.ne', one_smul]
    rcases spindle_fiber (hz z) (hz w) (by positivity) h2 with h3 | ⟨h3, h4⟩
    · rw [Subtype.ext h3]
    · obtain ⟨t, ht, rfl⟩ := exists_circPt 0 h3
      rw [zero_add] at ht
      rcases le_total t (1 / 2) with h5 | h5
      · have h6 := hrel (2 * t) ⟨by linarith [ht.1], by linarith⟩
        have e1 : edgeDisk 2 0 (2 * t) = circPt t := Subtype.ext (by
          rw [(hedge _).1, coe_circPt]; congr 1; ring)
        have e2 : edgeDisk 2 1 (1 - 2 * t) = w := Subtype.ext (by
          rw [(hedge _).2, h4, coe_circPt]; congr 2; ring)
        rw [e1, e2] at h6
        exact Quot.sound h6
      · have h6 := hrel (2 * (1 - t)) ⟨by linarith [ht.2], by linarith⟩
        have e1 : edgeDisk 2 0 (2 * (1 - t)) = w := Subtype.ext (by
          rw [(hedge _).1, h4, coe_circPt, ← hconj]; congr 1; ring)
        have e2 : edgeDisk 2 1 (1 - 2 * (1 - t)) = circPt t := Subtype.ext (by
          rw [(hedge _).2, coe_circPt, ← hconj]; congr 1; ring)
        rw [e1, e2] at h6
        exact (Quot.sound h6).symm

/-- **Polygons without double covers.** The space of a polygon with some of its sides glued in pairs
that has only trivial double covers is a closed disc or a sphere. -/
theorem disk_or_sphere (n : ℕ) : ∀ W : Word, W.N = n →
    Cech.TrivialDoubleCoversOn (univ : Set W.Space) → Nonempty (W.Space ≃ₜ Disk) ∨
      Nonempty (W.Space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W hn hT
    by_cases hpair : ∃ k < W.N, W.pair k ≠ k
    · obtain ⟨k, hk, hne⟩ := hpair
      obtain ⟨W', m, h1, h2, ⟨e⟩, h3, h4⟩ := exists_adjacent hT hk hne
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · obtain ⟨e'⟩ := nonempty_homeomorph_sphere h1 h3 h4
        exact .inr ⟨e.trans e'⟩
      · obtain ⟨e'⟩ := fold_homeomorph W' hm h1 h3 h4
        rcases ih m (by omega) (W'.fold hm h1 h3) rfl
          (trivialDoubleCoversOn_congr (e.trans e') hT) with ⟨⟨e₁⟩⟩ | ⟨⟨e₁⟩⟩
        · exact .inl ⟨(e.trans e').trans e₁⟩
        · exact .inr ⟨(e.trans e').trans e₁⟩
    · have hrel : ∀ a b, ¬ W.Rel a b := fun a b ⟨k, hk, hne, _⟩ => hpair ⟨k, hk, hne⟩
      refine .inl ⟨homeomorphOfFibers (Quot.mk W.Rel) id isQuotientMap_quot_mk .id fun z w =>
        ⟨fun h => ?_, fun h => by rw [show z = w from h]⟩⟩
      have h' := Quot.eqvGen_exact h
      clear h
      induction h' with
      | rel a b h => exact absurd h (hrel a b)
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Word

/-! ### Reduction to one polygon -/

namespace PolyComplex

variable (P : PolyComplex)

/-- A glued edge between two different discs, reversing the direction, can be brought into the
position of a merge; the complex may have free edges. -/
theorem exists_mergeData_free_of_inv (h2 : ∀ j, 2 ≤ P.e j) {y : P.ι × ℕ}
    (hy : P.IsEdge y) (hcross : (P.pair y).1 ≠ y.1) (hinv : P.inv y = true) :
    ∃ (P' : PolyComplex) (_ : MergeData P'), Nonempty (P.Space ≃ₜ P'.Space) ∧
      (∀ j, 2 ≤ P'.e j) ∧ Fintype.card P'.ι = Fintype.card P.ι := by
  obtain ⟨j₁, i₁⟩ := y
  obtain ⟨⟨j₂, i₂⟩, hp⟩ : ∃ z, P.pair (j₁, i₁) = z := ⟨_, rfl⟩
  rw [hp] at hcross
  simp only at hcross
  have hy₂ : P.IsEdge (j₂, i₂) := hp ▸ P.isEdge_pair hy
  unfold IsEdge at hy hy₂
  simp only at hy hy₂
  have hr₁ : P.e j₁ - 1 - i₁ < P.e j₁ := by omega
  set P₁ := P.rotate j₁ (P.e j₁ - 1 - i₁) hr₁ with hP₁
  have hp₁ : P₁.pair (j₁, P.e j₁ - 1) = (j₂, i₂) := by
    rw [← P.rotEdge_self_last hy, P.rotate_pair_rotEdge hr₁ (x := (j₁, i₁)) hy, hp,
      P.rotEdge_of_ne hcross]
  have hinv₁ : P₁.inv (j₁, P.e j₁ - 1) = true := by
    rw [← P.rotEdge_self_last hy, P.rotate_inv_rotEdge hr₁ (x := (j₁, i₁)) hy, hinv]
  have hr₂ : P₁.e j₂ - 1 - i₂ < P₁.e j₂ := by change P.e j₂ - 1 - i₂ < P.e j₂; omega
  have hy₁ : P₁.IsEdge (j₁, P.e j₁ - 1) := by
    change P.e j₁ - 1 < P.e j₁; omega
  set P₂ := P₁.rotate j₂ (P₁.e j₂ - 1 - i₂) hr₂ with hP₂
  have hfix : P₁.rotEdge j₂ (P₁.e j₂ - 1 - i₂) (j₁, P.e j₁ - 1) = (j₁, P.e j₁ - 1) :=
    P₁.rotEdge_of_ne (Ne.symm hcross)
  have hp₂ : P₂.pair (j₁, P₂.e j₁ - 1) = (j₂, P₂.e j₂ - 1) := by
    change P₂.pair (j₁, P.e j₁ - 1) = (j₂, P.e j₂ - 1)
    rw [← hfix, P₁.rotate_pair_rotEdge hr₂ hy₁, hp₁]
    exact P₁.rotEdge_self_last (j₀ := j₂) (i := i₂) hy₂
  have hinv₂ : P₂.inv (j₁, P₂.e j₁ - 1) = true := by
    change P₂.inv (j₁, P.e j₁ - 1) = true
    rw [← hfix, P₁.rotate_inv_rotEdge hr₂ hy₁, hinv₁]
  exact ⟨P₂, ⟨j₁, j₂, Ne.symm hcross, h2 j₁, h2 j₂, hp₂, hinv₂⟩,
    ⟨(P.rotateHomeomorph j₁ _ hr₁).trans (P₁.rotateHomeomorph j₂ _ hr₂)⟩, h2, rfl⟩

/-- Any glued edge between two different discs can be brought into the position of a merge; the
complex may have free edges. -/
theorem exists_mergeData_free (h2 : ∀ j, 2 ≤ P.e j) {y : P.ι × ℕ}
    (hy : P.IsEdge y) (hcross : (P.pair y).1 ≠ y.1) :
    ∃ (P' : PolyComplex) (_ : MergeData P'), Nonempty (P.Space ≃ₜ P'.Space) ∧
      (∀ j, 2 ≤ P'.e j) ∧ Fintype.card P'.ι = Fintype.card P.ι := by
  by_cases hi : P.inv y = true
  · exact P.exists_mergeData_free_of_inv h2 hy hcross hi
  · have hcross' : ((P.reflect (P.pair y).1).pair y).1 ≠ y.1 := by
      change (P.reflEdge _ (P.pair (P.reflEdge _ y))).1 ≠ y.1
      rw [P.reflEdge_fst, P.reflEdge_of_ne (Ne.symm hcross)]
      exact hcross
    have hinv' : (P.reflect (P.pair y).1).inv y = true := by
      change xor (P.inv (P.reflEdge _ y)) (xor (decide (y.1 = (P.pair y).1))
        (decide ((P.pair (P.reflEdge _ y)).1 = (P.pair y).1))) = true
      rw [P.reflEdge_of_ne (Ne.symm hcross)]
      simp [Ne.symm hcross, hi]
    obtain ⟨P', M, ⟨e⟩, h2', hcard⟩ := (P.reflect (P.pair y).1).exists_mergeData_free_of_inv
      h2 hy hcross' hinv'
    exact ⟨P', M, ⟨(P.reflectHomeomorph _).trans e⟩, h2', hcard⟩

/-- A polygon complex with one disc is a polygon with some of its sides glued in pairs. -/
theorem exists_homeomorph_word_of_forall_eq {j₀ : P.ι} (hj : ∀ j, j = j₀) :
    ∃ W : Word, Nonempty (P.Space ≃ₜ W.Space) := by
  have hpe : ∀ k, P.pair (j₀, k) = (j₀, (P.pair (j₀, k)).2) := fun k => Prod.ext (hj _) rfl
  let W : Word :=
    { N := P.e j₀
      pos := P.e_pos j₀
      pair := fun k => (P.pair (j₀, k)).2
      inv := fun k => P.inv (j₀, k)
      pair_lt := fun k hk => by
        have := P.pair_lt (j₀, k) hk
        rwa [hj (P.pair (j₀, k)).1] at this
      pair_pair := fun k hk => by rw [← hpe, P.pair_pair _ hk]
      inv_pair := fun k hk => by rw [← hpe, P.inv_pair _ hk] }
  refine ⟨W, ⟨quotHomeomorphOfMap (fun p : P.Pt => p.2) (isQuotientMap_of_compact
    (continuous_sigma fun _ => continuous_id) fun z => ⟨⟨j₀, z⟩, rfl⟩) ?_ ?_ ?_⟩⟩
  · rintro ⟨ja, za⟩ ⟨jb, zb⟩ h
    obtain rfl := hj ja
    obtain rfl := hj jb
    change za = zb at h
    subst h
    exact .refl _
  · rintro a b ⟨⟨j, k⟩, hy, hne, τ, hτ, rfl, rfl⟩
    obtain rfl := hj j
    refine .rel _ _ ⟨k, hy, fun h => hne ?_, τ, hτ, rfl, ?_⟩
    · rw [hpe]; exact Prod.ext rfl h
    · change edgeDisk (P.e (P.pair (j, k)).1) _ _ = _
      rw [hj (P.pair (j, k)).1]
  · rintro c d ⟨k, hk, hne, τ, hτ, rfl, rfl⟩
    refine ⟨P.point (j₀, k) τ, P.point (P.pair (j₀, k)) (flipParam (P.inv (j₀, k)) τ), rfl, ?_,
      .rel _ _ ⟨(j₀, k), hk, fun h => hne (congrArg Prod.snd h), τ, hτ, rfl, rfl⟩⟩
    change edgeDisk (P.e (P.pair (j₀, k)).1) _ _ = _
    rw [hj (P.pair (j₀, k)).1]

/-- **One polygon.** The space of a connected polygon complex with at least two edges on each disc
is homeomorphic to one polygon with some of its sides glued in pairs. -/
theorem exists_homeomorph_word [ConnectedSpace P.Space] (h2 : ∀ j, 2 ≤ P.e j) :
    ∃ W : Word, Nonempty (P.Space ≃ₜ W.Space) := by
  suffices H : ∀ k (Q : PolyComplex), Fintype.card Q.ι = k → ConnectedSpace Q.Space →
      (∀ j, 2 ≤ Q.e j) → ∃ W : Word, Nonempty (Q.Space ≃ₜ W.Space) from
    H _ P rfl inferInstance h2
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro Q hk hconn h2
    obtain ⟨q⟩ := hconn.toNonempty
    obtain ⟨⟨j₀, _⟩, -⟩ := Q.surjective_proj q
    by_cases hsub : ∃ j₁ : Q.ι, j₁ ≠ j₀
    · obtain ⟨j₁, hne⟩ := hsub
      obtain ⟨y, hy, hcross⟩ := Q.exists_cross_edge hne
      obtain ⟨P', M, ⟨e⟩, h2', hcard⟩ := Q.exists_mergeData_free h2 hy hcross
      have : ConnectedSpace P'.Space := e.surjective.connectedSpace e.continuous
      have hc : ConnectedSpace M.toComplex.Space :=
        M.mergeHomeomorph.surjective.connectedSpace M.mergeHomeomorph.continuous
      obtain ⟨W, ⟨e'⟩⟩ := ih _ (by rw [← hk, ← hcard]; exact M.card_toComplex_lt)
        M.toComplex rfl hc (M.toComplex_two_le h2')
      exact ⟨W, ⟨e.trans (M.mergeHomeomorph.trans e')⟩⟩
    · exact Q.exists_homeomorph_word_of_forall_eq (fun j => by_contra fun h => hsub ⟨j, h⟩)

end PolyComplex

/-! ### The theorem -/

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- A compact connected surface with boundary that has only trivial double covers is a closed disc
or a sphere. -/
theorem disk_or_sphere_of_trivialDoubleCovers (h : IsManifoldWithBoundaryOfDim M 1)
    (hT : Cech.TrivialDoubleCoversOn (univ : Set M)) : Nonempty (M ≃ₜ Disk) ∨
      Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨m⟩ := hasModel_of_isManifoldWithBoundaryOfDim h
  have : ConnectedSpace m.C.Space := m.e.surjective.connectedSpace m.e.continuous
  obtain ⟨W, ⟨e⟩⟩ := m.C.exists_homeomorph_word m.two
  rcases Word.disk_or_sphere _ W rfl (Word.trivialDoubleCoversOn_congr (m.e.trans e) hT) with
    ⟨⟨e'⟩⟩ | ⟨⟨e'⟩⟩
  · exact .inl ⟨(m.e.trans e).trans e'⟩
  · exact .inr ⟨(m.e.trans e).trans e'⟩

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- **Points with a plane neighbourhood are interior points**: the image of an open embedding of the
plane into a surface with boundary does not meet the boundary. -/
theorem disjoint_manifoldBoundary_range {φ : ℂ → M} (hφ : IsOpenEmbedding φ) :
    Disjoint (manifoldBoundary M 1) (range φ) := by
  rw [disjoint_right]
  rintro _ ⟨z, rfl⟩ hz
  obtain ⟨c, hc, h0⟩ := mem_manifoldBoundary_iff_exists_chart.1 hz
  let f : ℂ → EuclideanSpace ℝ (Fin 2) := fun y => (c (φ y)).1
  have hV : IsOpen (φ ⁻¹' c.source) := c.open_source.preimage hφ.continuous
  have hf : ContinuousOn f (φ ⁻¹' c.source) := continuous_subtype_val.comp_continuousOn
    (c.continuousOn.comp hφ.continuous.continuousOn fun _ h => h)
  have hfi : InjOn f (φ ⁻¹' c.source) := fun a ha b hb hab =>
    hφ.injective (c.injOn ha hb (Subtype.ext hab))
  have ho := hV.image_of_continuousOn_of_injOn (E := ℂ) (F := EuclideanSpace ℝ (Fin 2)) hf hfi
    (by rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin])
  have hmem : f z ∈ f '' (φ ⁻¹' c.source) := ⟨z, hc, rfl⟩
  have hcont : Continuous fun t : ℝ => f z - t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), f z - t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      f '' (φ ⁻¹' c.source) := hcont.continuousAt.eventually_mem (by
    rw [zero_smul, sub_zero]; exact ho.mem_nhds hmem)
  obtain ⟨t, ⟨y, -, hy⟩, ht⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have h1 : 0 ≤ (f y) 0 := (c (φ y)).2
  have h2 : (f z) 0 = 0 := h0
  have ht : 0 < t := ht
  rw [hy] at h1
  have h3 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by simp
  simp only [PiLp.sub_apply, PiLp.smul_apply, h2, h3, smul_eq_mul, mul_one, zero_sub] at h1
  linarith

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- A surface homeomorphic to the sphere has empty boundary. -/
theorem manifoldBoundary_eq_empty_of_sphere
    (e : M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : manifoldBoundary M 1 = ∅ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  refine eq_empty_of_forall_notMem fun x hx => ?_
  let c := stereographic' 2 (-(e x))
  have hc : IsOpenEmbedding c.symm := c.symm.isOpenEmbedding (stereographic'_target _)
  let k : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
  have hφ := (e.symm.isOpenEmbedding.comp hc).comp k.isOpenEmbedding
  refine disjoint_left.1 (disjoint_manifoldBoundary_range hφ) hx ⟨k.symm (c (e x)), ?_⟩
  have h1 : e x ∈ c.source := by
    rw [stereographic'_source]
    exact fun h => ne_neg_of_mem_unit_sphere ℝ (e x) h
  simp only [comp_apply, k.apply_symm_apply, c.left_inv h1, e.symm_apply_apply]

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- A surface homeomorphic to the closed disc has nonempty boundary. -/
theorem manifoldBoundary_nonempty_of_disk (h : IsManifoldWithBoundaryOfDim M 1) (e : M ≃ₜ Disk) :
    (manifoldBoundary M 1).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have ho : IsOpen (Metric.closedBall (0 : ℂ) 1) := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨φ, h1, h2, -, -⟩ := exists_planeChart h (x := e.symm ⟨z, hz⟩) (by simp [hne])
      isOpen_univ (mem_univ _)
    let f : ℂ → ℂ := fun y => e (φ y)
    have hf : Continuous f := continuous_subtype_val.comp (e.continuous.comp h1.continuous)
    have hfi : Injective f := Subtype.val_injective.comp (e.injective.comp h1.injective)
    have h3 := (hf.isOpenEmbedding_of_injective (E := ℂ) (F := ℂ) hfi rfl).isOpen_range
    refine Filter.mem_of_superset (h3.mem_nhds ⟨0, ?_⟩) ?_
    · simp only [f, h2, e.apply_symm_apply]
    · rintro _ ⟨y, rfl⟩; exact (e (φ y)).2
  have h1 : Metric.closedBall (0 : ℂ) 1 = univ :=
    IsClopen.eq_univ ⟨Metric.isClosed_closedBall, ho⟩ ⟨0, by simp⟩
  have h2 : (2 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := h1 ▸ mem_univ _
  rw [mem_closedBall_zero_iff] at h2
  norm_num at h2

/-- **Compact surfaces without boundary and without first cohomology are spheres.** A compact
connected surface `M` with empty boundary and `Ȟ¹(M; ℤ₂) = 0` is homeomorphic to `S²`. -/
theorem nonempty_homeomorph_sphere_of_subsingleton_cohomology_one
    (h : IsManifoldWithBoundaryOfDim M 1) (hb : manifoldBoundary M 1 = ∅)
    (hM : Subsingleton (Cech.cohomology PUnit.{1} M ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) 1)) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rcases disk_or_sphere_of_trivialDoubleCovers h
    (Cech.trivialDoubleCoversOn_of_subsingleton_cohomology_one hM) with ⟨⟨e⟩⟩ | h'
  · exact absurd hb (manifoldBoundary_nonempty_of_disk h e).ne_empty
  · exact h'

/-- **Compact surfaces with boundary and without first cohomology are discs.** A compact connected
surface `M` with nonempty boundary and `Ȟ¹(M; ℤ₂) = 0` is homeomorphic to `D²`. -/
theorem nonempty_homeomorph_closedBall_of_subsingleton_cohomology_one
    (h : IsManifoldWithBoundaryOfDim M 1) (hb : (manifoldBoundary M 1).Nonempty)
    (hM : Subsingleton (Cech.cohomology PUnit.{1} M ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) 1)) :
    Nonempty (M ≃ₜ Metric.closedBall (0 : ℂ) 1) := by
  rcases disk_or_sphere_of_trivialDoubleCovers h
    (Cech.trivialDoubleCoversOn_of_subsingleton_cohomology_one hM) with h' | ⟨⟨e⟩⟩
  · exact h'
  · exact absurd (manifoldBoundary_eq_empty_of_sphere e) hb.ne_empty

end TopComb.Surface
