module

public import TopComb.TransformationGroups.KnotManifoldGram
public import TopComb.TransformationGroups.KnotSpaceHalfBallTheorem

/-!
# Families of affine quadrics as `O(n)`-spaces over the half ball

Let `f : ℂ → ℂ` and `b : ℂ → ℝ` be maps. The group `O(n)` acts on the last `n` coordinates of
`TopComb.QuadricSpace n f b = {(z₀, z) ∈ ℂ × ℂⁿ | f(z₀) + ∑ zⱼ² = 0, ‖z‖² ≤ b(z₀)}`. The orbit of
`(z₀, z)` is determined by `z₀` and `r = ‖z‖²`, and the pairs `(z₀, r)` form the set
`{|f(z₀)| ≤ r ≤ b(z₀)}`. If the region `{|f| ≤ b}` of the plane is a disk with boundary
`{|f| = b}`, given by a parametrization `ψ : D² → ℂ`, then this set is a half ball `D³₊`, the
spherical part of its boundary corresponding to `r = |f(z₀)|` and the flat part to `r = b(z₀)`
(`TopComb.IsDiskRegion.quadricHomeo`).

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 286.
-/

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace MulAction Matrix Metric

namespace TopComb

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-! ### The space -/

/-- The set `{(z₀, z) ∈ ℂ × ℂⁿ | f(z₀) + ∑ zⱼ² = 0, ‖z‖² ≤ b(z₀)}`. -/
def quadricSet (n : ℕ) (f : ℂ → ℂ) (b : ℂ → ℝ) : Set (ℂ × EuclideanSpace ℂ (Fin n)) :=
  {p | f p.1 + ∑ j, p.2 j ^ 2 = 0 ∧ ‖p.2‖ ^ 2 ≤ b p.1}

/-- **The `O(n)`-space `{f(z₀) + z₁² + ⋯ + zₙ² = 0, ‖z‖² ≤ b(z₀)}`**. -/
abbrev QuadricSpace (n : ℕ) (f : ℂ → ℂ) (b : ℂ → ℝ) : Type := ↥(quadricSet n f b)

namespace QuadricSpace

variable {n : ℕ} {f : ℂ → ℂ} {b : ℂ → ℝ}

/-- `O(n)` acts on the coordinates `z₁, …, zₙ`. -/
instance : MulAction (orthogonalGroup (Fin n) ℝ) (QuadricSpace n f b) where
  smul A w := ⟨(w.1.1, orthSmul A w.1.2), by
    rw [sum_sq_orthSmul]; exact w.2.1, by
    rw [norm_orthSmul]; exact w.2.2⟩
  one_smul w := Subtype.ext (Prod.ext rfl (orthSmul_one _))
  mul_smul A B w := Subtype.ext (Prod.ext rfl (orthSmul_mul A B _))

theorem coe_smul (A : orthogonalGroup (Fin n) ℝ) (w : QuadricSpace n f b) :
    ((A • w : QuadricSpace n f b) : ℂ × EuclideanSpace ℂ (Fin n)) = (w.1.1, orthSmul A w.1.2) :=
  rfl

instance : ContinuousSMul (orthogonalGroup (Fin n) ℝ) (QuadricSpace n f b) := by
  refine ⟨Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _⟩
  · exact continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  · exact continuous_orthSmul.comp (continuous_fst.prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))

end QuadricSpace

/-- The Gram matrix of the real and imaginary part of `z ∈ ℂⁿ`. -/
theorem pairGram_reImPair_eq {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    pairGram (reImPair z) = (‖z‖ ^ 2, ∑ j, z j ^ 2) := by
  rw [pairGram_reImPair, EuclideanSpace.norm_sq_eq]

/-! ### The vertical coordinate of the half ball -/

namespace HalfBall

/-- The projection `D³₊ → D²`, `(x, t) ↦ x`. -/
def toDisk : C(HalfBall, closedBall (0 : ℂ) 1) :=
  ⟨fun p => ⟨p.1.1, mem_closedBall_zero_iff.2 (by
    have h : ‖p.1.1‖ ^ 2 + p.1.2 ^ 2 ≤ 1 := p.2.1
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
      (by nlinarith [sq_nonneg p.1.2]))⟩, by fun_prop⟩

/-- The relative height `t/√(1 - |x|²)` of a point of the half ball, zero for `|x| = 1`. -/
def relHeight (p : HalfBall) : ℝ := p.1.2 / √(1 - ‖p.1.1‖ ^ 2)

theorem snd_le_sqrt (p : HalfBall) : p.1.2 ≤ √(1 - ‖p.1.1‖ ^ 2) := by
  have h : ‖p.1.1‖ ^ 2 + p.1.2 ^ 2 ≤ 1 := p.2.1
  exact Real.le_sqrt_of_sq_le (by linarith)

theorem relHeight_nonneg (p : HalfBall) : 0 ≤ relHeight p := div_nonneg p.2.2 (Real.sqrt_nonneg _)

theorem relHeight_le_one (p : HalfBall) : relHeight p ≤ 1 :=
  div_le_one_of_le₀ (snd_le_sqrt p) (Real.sqrt_nonneg _)

theorem sqrt_pos_of_norm_ne_one {p : HalfBall} (h : ‖p.1.1‖ ≠ 1) : 0 < √(1 - ‖p.1.1‖ ^ 2) := by
  have h₁ : ‖p.1.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 (toDisk p).2) h
  exact Real.sqrt_pos.2 (by nlinarith [norm_nonneg p.1.1])

theorem snd_eq_zero_of_norm_eq_one {p : HalfBall} (h : ‖p.1.1‖ = 1) : p.1.2 = 0 := by
  have h₁ := snd_le_sqrt p
  rw [h, one_pow, sub_self, Real.sqrt_zero] at h₁
  exact le_antisymm h₁ p.2.2

/-- Off the circle, the spherical part of the boundary is given by the relative height one. -/
theorem relHeight_eq_one_iff {p : HalfBall} (h : ‖p.1.1‖ ≠ 1) : relHeight p = 1 ↔ p ∈ cap := by
  have h₁ := sqrt_pos_of_norm_ne_one h
  rw [relHeight, div_eq_one_iff_eq h₁.ne']
  change _ ↔ ‖p.1.1‖ ^ 2 + p.1.2 ^ 2 = 1
  have h₂ : 0 < 1 - ‖p.1.1‖ ^ 2 := Real.sqrt_pos.1 h₁
  rw [eq_comm, Real.sqrt_eq_iff_eq_sq h₂.le p.2.2]
  constructor <;> intro h <;> linarith

theorem relHeight_eq_zero_iff {p : HalfBall} (h : ‖p.1.1‖ ≠ 1) : relHeight p = 0 ↔ p ∈ flat := by
  rw [relHeight, div_eq_zero_iff, or_iff_left (sqrt_pos_of_norm_ne_one h).ne']
  rfl

theorem mem_cap_of_norm_eq_one {p : HalfBall} (h : ‖p.1.1‖ = 1) : p ∈ cap := by
  change ‖p.1.1‖ ^ 2 + p.1.2 ^ 2 = 1
  rw [h, snd_eq_zero_of_norm_eq_one h]
  norm_num

/-- The product of the relative height and a function vanishing for `|x| = 1` is continuous. -/
theorem continuous_relHeight_mul {q : closedBall (0 : ℂ) 1 → ℝ} (hq : Continuous q)
    (h : ∀ y : closedBall (0 : ℂ) 1, ‖(y : ℂ)‖ = 1 → q y = 0) :
    Continuous fun p : HalfBall => relHeight p * q (toDisk p) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : ‖p.1.1‖ = 1
  · have h₀ : q (toDisk p) = 0 := h _ hp
    rw [ContinuousAt, h₀, mul_zero]
    refine squeeze_zero_norm (fun p' => ?_)
      ((hq.comp toDisk.continuous).norm.tendsto' p 0 (by
        rw [Function.comp_apply, h₀, norm_zero]))
    rw [norm_mul, Real.norm_of_nonneg (relHeight_nonneg p')]
    exact mul_le_of_le_one_left (norm_nonneg _) (relHeight_le_one p')
  · refine ContinuousAt.mul (ContinuousAt.div ?_ ?_ (sqrt_pos_of_norm_ne_one hp).ne')
      (hq.comp toDisk.continuous).continuousAt <;> fun_prop

end HalfBall

open HalfBall

/-! ### The orbit space -/

/-- **A disk region**: the map `ψ` is a homeomorphism of `D²` onto the region `{|f| ≤ b}` of the
plane, carrying the circle `S¹` to `{|f| = b}`, and `f` has no zeros on the image of the circle. -/
structure IsDiskRegion (f : C(ℂ, ℂ)) (b : C(ℂ, ℝ)) (ψ : C(closedBall (0 : ℂ) 1, ℂ)) : Prop where
  injective : Injective ψ
  range_eq : range ψ = {z | ‖f z‖ ≤ b z}
  norm_eq_iff (y : closedBall (0 : ℂ) 1) : ‖f (ψ y)‖ = b (ψ y) ↔ ‖(y : ℂ)‖ = 1
  ne_zero (y : closedBall (0 : ℂ) 1) : ‖(y : ℂ)‖ = 1 → f (ψ y) ≠ 0

namespace IsDiskRegion

variable {f : C(ℂ, ℂ)} {b : C(ℂ, ℝ)} {ψ : C(closedBall (0 : ℂ) 1, ℂ)} (h : IsDiskRegion f b ψ)

include h

theorem norm_le (y : closedBall (0 : ℂ) 1) : ‖f (ψ y)‖ ≤ b (ψ y) :=
  h.range_eq.subset (mem_range_self y)

/-- The value `r = ‖z‖²` over a point of the half ball. -/
def radius (_ : IsDiskRegion f b ψ) (p : HalfBall) : ℝ :=
  b (ψ (toDisk p)) - relHeight p * (b (ψ (toDisk p)) - ‖f (ψ (toDisk p))‖)

theorem radius_le (p) : h.radius p ≤ b (ψ (toDisk p)) :=
  sub_le_self _ (mul_nonneg (relHeight_nonneg p) (sub_nonneg.2 (h.norm_le _)))

theorem le_radius (p) : ‖f (ψ (toDisk p))‖ ≤ h.radius p := by
  have := mul_le_of_le_one_left (sub_nonneg.2 (h.norm_le (toDisk p))) (relHeight_le_one p)
  unfold radius
  linarith

theorem radius_of_norm_eq_one {p : HalfBall} (hp : ‖p.1.1‖ = 1) :
    h.radius p = b (ψ (toDisk p)) := by
  rw [radius, (h.norm_eq_iff _).2 hp, sub_self, mul_zero, sub_zero]

theorem sub_pos_of_norm_ne_one {y : closedBall (0 : ℂ) 1} (hy : ‖(y : ℂ)‖ ≠ 1) :
    0 < b (ψ y) - ‖f (ψ y)‖ :=
  sub_pos.2 (lt_of_le_of_ne (h.norm_le y) fun h' => hy ((h.norm_eq_iff y).1 h'))

theorem radius_eq_norm_iff (p) : ‖f (ψ (toDisk p))‖ = h.radius p ↔ p ∈ cap := by
  by_cases hp : ‖p.1.1‖ = 1
  · exact iff_of_true (by rw [h.radius_of_norm_eq_one hp]; exact (h.norm_eq_iff _).2 hp)
      (mem_cap_of_norm_eq_one hp)
  · rw [← relHeight_eq_one_iff hp]
    have h₁ := h.sub_pos_of_norm_ne_one (y := toDisk p) hp
    unfold radius
    constructor
    · intro h₂
      exact mul_right_cancel₀ h₁.ne' (by linarith)
    · intro h₂
      rw [h₂]
      ring

theorem radius_eq_iff (p) : h.radius p = b (ψ (toDisk p)) ↔ p ∈ flat := by
  by_cases hp : ‖p.1.1‖ = 1
  · exact iff_of_true (h.radius_of_norm_eq_one hp) (snd_eq_zero_of_norm_eq_one hp)
  · rw [← relHeight_eq_zero_iff hp, radius, sub_eq_self, mul_eq_zero,
      or_iff_left (h.sub_pos_of_norm_ne_one (y := toDisk p) hp).ne']

theorem continuous_radius : Continuous h.radius :=
  ((b.continuous.comp ψ.continuous).comp toDisk.continuous).sub
    (continuous_relHeight_mul (q := fun y : closedBall (0 : ℂ) 1 => b (ψ y) - ‖f (ψ y)‖)
      (by fun_prop)
      fun y hy => by rw [(h.norm_eq_iff y).2 hy, sub_self])

/-- **The family of Gram matrices** `(r, -f(z₀))` over the half ball. -/
def family : C(HalfBall, gramCone) :=
  ⟨fun p => ⟨(h.radius p, -f (ψ (toDisk p))), by
    change ‖-f _‖ ≤ _
    rw [norm_neg]
    exact h.le_radius p⟩, by
    have := h.continuous_radius
    fun_prop⟩

/-- The points of the half ball over which `z = 0`. -/
def zeros (_ : IsDiskRegion f b ψ) : Set HalfBall := {p | p ∈ cap ∧ f (ψ (toDisk p)) = 0}

theorem snd_pos_of_mem_zeros {p : HalfBall} (hp : p ∈ h.zeros) : 0 < p.1.2 := by
  refine lt_of_le_of_ne p.2.2 fun h₀ => h.ne_zero (toDisk p) ?_ hp.2
  have h₁ : ‖p.1.1‖ ^ 2 + p.1.2 ^ 2 = 1 := hp.1
  rw [← h₀, zero_pow two_ne_zero, add_zero] at h₁
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h₁

theorem isGramFamily : IsGramFamily cap h.zeros h.family where
  zero p hp := by
    change h.radius p = 0
    rw [← (h.radius_eq_norm_iff p).2 hp.1, hp.2, norm_zero]
  pos p hp := by
    change 0 < h.radius p
    refine lt_of_le_of_ne ((norm_nonneg _).trans (h.le_radius p)) fun h₀ => hp ?_
    have h₁ : ‖f (ψ (toDisk p))‖ = 0 := le_antisymm (h₀ ▸ h.le_radius p) (norm_nonneg _)
    exact ⟨(h.radius_eq_norm_iff p).1 (h₁.trans h₀), norm_eq_zero.1 h₁⟩
  boundary p hp := by
    change ‖-f _‖ = h.radius p
    rw [norm_neg]
    exact (h.radius_eq_norm_iff p).2 hp
  interior p hp := by
    change ‖-f _‖ < h.radius p
    rw [norm_neg]
    exact lt_of_le_of_ne (h.le_radius p) fun h₀ => hp ((h.radius_eq_norm_iff p).1 h₀)

/-- A point of the half ball is determined by `z₀` and `r`. -/
theorem eq_of_radius_eq {p q : HalfBall} (h₁ : ψ (toDisk p) = ψ (toDisk q))
    (h₂ : h.radius p = h.radius q) : p = q := by
  have h₃ : toDisk p = toDisk q := h.injective h₁
  have h₄ : p.1.1 = q.1.1 := congrArg Subtype.val h₃
  refine Subtype.ext (Prod.ext h₄ ?_)
  by_cases hp : ‖p.1.1‖ = 1
  · rw [snd_eq_zero_of_norm_eq_one hp, snd_eq_zero_of_norm_eq_one (h₄ ▸ hp)]
  · rw [radius, radius, h₃, sub_right_inj] at h₂
    have h₅ := mul_right_cancel₀ (h.sub_pos_of_norm_ne_one (y := toDisk q)
      (by rw [← h₃]; exact hp)).ne' h₂
    rw [relHeight, relHeight, h₄] at h₅
    exact (div_left_inj₀ (h₄ ▸ sqrt_pos_of_norm_ne_one hp).ne').1 h₅

/-- Every pair `(z₀, r)` with `|f(z₀)| ≤ r ≤ b(z₀)` is given by a point of the half ball. -/
theorem exists_radius_eq {z : ℂ} {r : ℝ} (h₁ : ‖f z‖ ≤ r) (h₂ : r ≤ b z) :
    ∃ p : HalfBall, ψ (toDisk p) = z ∧ h.radius p = r := by
  obtain ⟨y, rfl⟩ : z ∈ range ψ := h.range_eq ▸ (h₁.trans h₂ : z ∈ {z | ‖f z‖ ≤ b z})
  have hy₁ : ‖(y : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
  have hs : 0 ≤ 1 - ‖(y : ℂ)‖ ^ 2 := sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) hy₁)
  let σ : ℝ := (b (ψ y) - r) / (b (ψ y) - ‖f (ψ y)‖)
  have hσ₀ : 0 ≤ σ := div_nonneg (sub_nonneg.2 h₂) (sub_nonneg.2 (h.norm_le y))
  have hσ₁ : σ ≤ 1 := div_le_one_of_le₀ (by linarith) (sub_nonneg.2 (h.norm_le y))
  let p : HalfBall := ⟨(y, σ * √(1 - ‖(y : ℂ)‖ ^ 2)), by
    change ‖(y : ℂ)‖ ^ 2 + (σ * √(1 - ‖(y : ℂ)‖ ^ 2)) ^ 2 ≤ 1
    rw [mul_pow, Real.sq_sqrt hs]
    nlinarith [mul_le_of_le_one_left hs (pow_le_one₀ hσ₀ hσ₁ (n := 2))],
    mul_nonneg hσ₀ (Real.sqrt_nonneg _)⟩
  have hp : toDisk p = y := rfl
  refine ⟨p, congrArg ψ hp, ?_⟩
  by_cases hy : ‖(y : ℂ)‖ = 1
  · rw [h.radius_of_norm_eq_one hy, hp]
    have := (h.norm_eq_iff y).2 hy
    linarith
  · have h₃ : relHeight p = σ := mul_div_cancel_right₀ _ (sqrt_pos_of_norm_ne_one (p := p) hy).ne'
    rw [radius, h₃, hp, div_mul_cancel₀ _ (h.sub_pos_of_norm_ne_one hy).ne']
    ring

variable {n : ℕ} (hn : 2 ≤ n)

theorem snd_family (q : GramSpace hn h.family) :
    (‖ofReIm (Pullback.snd _ q).1 (Pullback.snd _ q).2‖ ^ 2,
      ∑ j, ofReIm (Pullback.snd _ q).1 (Pullback.snd _ q).2 j ^ 2) =
      (h.radius (Pullback.fst _ q), -f (ψ (toDisk (Pullback.fst _ q)))) :=
  (pairGram_reImPair_eq _).symm.trans (GramSpace.pairGram_snd q)

/-- The map `W(S) → {f(z₀) + ∑ zⱼ² = 0, ‖z‖² ≤ b(z₀)}`. -/
def quadricMap (q : GramSpace hn h.family) : QuadricSpace n f b :=
  ⟨(ψ (toDisk (Pullback.fst _ q)), ofReIm (Pullback.snd _ q).1 (Pullback.snd _ q).2),
    (congrArg (f (ψ (toDisk (Pullback.fst _ q))) + ·)
      (congrArg Prod.snd (h.snd_family hn q))).trans (add_neg_cancel _),
    (congrArg Prod.fst (h.snd_family hn q)).trans_le (h.radius_le _)⟩

theorem norm_sq_quadricMap (q : GramSpace hn h.family) :
    ‖(h.quadricMap hn q).1.2‖ ^ 2 = h.radius (Pullback.fst _ q) :=
  congrArg Prod.fst (h.snd_family hn q)

theorem continuous_quadricMap : Continuous (h.quadricMap hn) :=
  ((ψ.continuous.comp (toDisk.continuous.comp (Pullback.fst _).continuous)).prodMk
    (continuous_ofReIm.comp (Pullback.snd _).continuous)).subtype_mk _

theorem bijective_quadricMap : Bijective (h.quadricMap hn) := by
  constructor
  · intro q q' hq
    have h₁ : ψ (toDisk (Pullback.fst _ q)) = ψ (toDisk (Pullback.fst _ q')) :=
      congrArg (fun w => w.1.1) hq
    have h₂ : ofReIm (Pullback.snd _ q).1 (Pullback.snd _ q).2 =
        ofReIm (Pullback.snd _ q').1 (Pullback.snd _ q').2 := congrArg (fun w => w.1.2) hq
    refine Pullback.ext (h.eq_of_radius_eq h₁ ?_)
      (Prod.ext (congrArg reVec h₂) (congrArg imVec h₂))
    rw [← h.norm_sq_quadricMap hn, ← h.norm_sq_quadricMap hn, hq]
  · intro w
    have h₀ : pairGram (reImPair w.1.2) = (‖w.1.2‖ ^ 2, -f w.1.1) := by
      rw [pairGram_reImPair_eq, eq_neg_of_add_eq_zero_right w.2.1]
    have h₁ : ‖f w.1.1‖ ≤ ‖w.1.2‖ ^ 2 := by
      have := pairGram_mem (reImPair w.1.2)
      rw [h₀] at this
      rwa [← norm_neg]
    obtain ⟨p, hp, hr⟩ := h.exists_radius_eq h₁ w.2.2
    exact ⟨GramSpace.mk p (reImPair w.1.2) (h₀.trans (Prod.ext hr.symm (congrArg (-f ·) hp.symm))),
      Subtype.ext (Prod.ext hp (ofReIm_reVec_imVec _))⟩

/-- **The affine quadrics over a disk region are the space of a family of Gram matrices over the
half ball.** -/
def quadricHomeo : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (GramSpace hn h.family)
    (QuadricSpace n f b) :=
  { Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (h.bijective_quadricMap hn))
      (h.continuous_quadricMap hn) with
    map_smul' := fun _ _ => rfl }

theorem quadricHomeo_apply (q) : h.quadricHomeo hn q = h.quadricMap hn q := rfl

end IsDiskRegion

end TopComb
