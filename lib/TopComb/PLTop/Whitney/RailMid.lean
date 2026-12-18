module

public import TopComb.PLTop.Whitney.RailLift
public import TopComb.PLTop.Whitney.GenericCore

@[expose] public section

/-!
# The middle of the core: the generic segment rail

In the middle of the core of the injective Whitney move (`PLTop/Whitney/InjStatement.lean`) the
`c`-rail is a segment `A₁ t = c' + (t - t₃) e'` near the cone apex, for a generic parameter
`π = (c', e')`; near the ends it is the lifted planar rail (`PLTop/Whitney/RailLift.lean`). This
file proves the pointwise condition of `injOn_railTube` (`PLTop/Whitney/RailTube.lean`) on the
two rigid edges of the middle and at the junctions, for `π` outside sets of small dimension.

* **The edge `σ = 0`** (the arc `α` of `F`). The frame is `D t`; mixtures of one-sided slopes of
  `α` are transverse to `D t` (`mix_transverse`, from the transversality of short secants), so the
  condition holds when `A₁ t - α t` is not in the span of a mixture and `D t`
  (`frameMap_eq_zero_of_notMem`).
* **The edge `σ = 2`** (the first slab rail `A₂`). The frame is the tail of the slab frame; the
  condition holds when `A₁ t - A₂ t` is not in the span of a mixture, the first column and the
  frame (`frameMap_mix_eq_zero`).
* **Generic segments.** The parameters `π` violating one of these conditions form a set of
  Hausdorff dimension `≤ dim V + dim Z + 2` (`exists_bad_rail`): on each piece the bad `π` are
  the image of `ℝ × V × ℝ × Z` under a map that is affine in the last factors and Lipschitz in the
  first (`dimH_image_lin_le`). For `Z = ℝ^p` and `V = ℝ^d`, `p + 3 ≤ d`, this is `< 2d`.
* **Junctions.** Where the lifted planar rail turns into the segment, the slopes of the segment
  rail differ from the lifted ones by a vector `w`; if `w` is independent of the plane, the lift
  direction and the frame, the condition holds (`junction_frameMap_eq_zero`). The bad `π` for
  this independence form a set of dimension `≤ dim V + dim Z + 3` (`exists_bad_junction`).
-/

noncomputable section

open Set Metric Module
open scoped NNReal ENNReal

namespace TopComb

namespace InjMove

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-! ### Reductions of the pointwise condition -/

/-- **A transverse `σ`-direction.** If `(v, z) ↦ v c₁ + M z` is injective and `c₂` is not in its
range, the frame map of `c₁`, `c₂` and `M` is injective. -/
theorem frameMap_eq_zero_of_notMem {c₁ c₂ : V} {M : Z →L[ℝ] V}
    (hinj : ∀ (v : ℝ) (z : Z), v • c₁ + M z = 0 → v = 0 ∧ z = 0)
    (hc : ∀ (v : ℝ) (z : Z), c₂ ≠ v • c₁ + M z) {v : ℝ × ℝ} {z : Z}
    (h : frameMap c₁ c₂ M v z = 0) : v = 0 ∧ z = 0 := by
  unfold frameMap at h
  have hv2 : v.2 = 0 := by
    by_contra hne
    apply hc (-(v.2)⁻¹ * v.1) (-(v.2)⁻¹ • z)
    have e : v.2 • c₂ = -(v.1 • c₁ + M z) := by
      rw [← sub_eq_zero, sub_neg_eq_add, ← h]; abel
    calc c₂ = (v.2)⁻¹ • (v.2 • c₂) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = _ := by rw [e, map_smul]; module
  rw [hv2, zero_smul, add_zero] at h
  obtain ⟨h1, h2⟩ := hinj v.1 z h
  exact ⟨Prod.ext h1 hv2, h2⟩

/-- **A mixture with a transverse direction.** If the frame map of `c₁`, `e` and `M` is injective
and `c` is not in the span of `c₁`, `e` and the range of `M`, then the frame map of `c₁`,
`θ' c + (1 - θ') e` and `M` is injective, for every `θ'`. -/
theorem frameMap_mix_eq_zero {c₁ e c : V} {M : Z →L[ℝ] V}
    (hinj : ∀ v z, frameMap c₁ e M v z = 0 → v = 0 ∧ z = 0)
    (hc : ∀ (a b : ℝ) (z : Z), c ≠ a • c₁ + b • e + M z) (θ' : ℝ) {v : ℝ × ℝ} {z : Z}
    (h : frameMap c₁ (θ' • c + (1 - θ') • e) M v z = 0) : v = 0 ∧ z = 0 := by
  unfold frameMap at h
  have h0 : v.2 * θ' = 0 := by
    by_contra hne
    apply hc (-(v.2 * θ')⁻¹ * v.1) (-(v.2 * θ')⁻¹ * (v.2 * (1 - θ'))) (-(v.2 * θ')⁻¹ • z)
    have e1 : (v.2 * θ') • c = -(v.1 • c₁ + (v.2 * (1 - θ')) • e + M z) := by
      rw [← sub_eq_zero, sub_neg_eq_add, ← h]; module
    calc c = (v.2 * θ')⁻¹ • ((v.2 * θ') • c) := by
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = _ := by rw [e1, map_smul]; module
  have h' : frameMap c₁ e M (v.1, v.2 * (1 - θ')) z = 0 := by
    unfold frameMap
    calc _ = v.1 • c₁ + v.2 • (θ' • c + (1 - θ') • e) + M z - (v.2 * θ') • c := by
          simp only; module
      _ = 0 := by rw [h, h0, zero_smul, sub_zero]
  obtain ⟨h1, h2⟩ := hinj _ _ h'
  have h3 : v.1 = 0 ∧ v.2 * (1 - θ') = 0 := by simpa [Prod.ext_iff] using h1
  have h4 : v.2 = 0 := by linear_combination h0 + h3.2
  exact ⟨Prod.ext h3.1 h4, h2⟩

/-- **Mixtures of one-sided slopes are transverse.** If `α` is affine with slope `a k` on the
pieces and short secants of `α` around `t` are transverse to `D` (`exists_fbox_ends`), then every
mixture of the one-sided slopes at `t` is transverse to `D`. -/
theorem mix_transverse {α : ℝ → V} {D : Z →ₗ[ℝ] V} {a : ℕ → V} {τ : ℕ → ℝ} {N : ℕ} {g r : ℝ}
    (hg : 0 < g) (hr : 0 < r) (hgap : ∀ k < N, g ≤ τ (k + 1) - τ k)
    (hα : ∀ k < N, ∀ x ∈ Icc (τ k) (τ (k + 1)), α x = α (τ k) + (x - τ k) • a k) {t : ℝ}
    (htr : ∀ t₁ t₂ : ℝ, |t₁ - t| < r → |t₂ - t| < r → t₁ ≠ t₂ → ∀ (v : ℝ) (w : Z),
      v • (α t₂ - α t₁) + D w = 0 → v = 0 ∧ w = 0)
    {k k' : ℕ} (hk : k < N) (hk' : k' < N) (ht : t ∈ Icc (τ k) (τ (k + 1)))
    (ht' : t ∈ Icc (τ k') (τ (k' + 1))) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (v : ℝ) (w : Z)
    (h : v • (θ • a k + (1 - θ) • a k') + D w = 0) : v = 0 ∧ w = 0 := by
  set h₀ := min (g / 2) (r / 2) with hh₀
  have hh₀0 : 0 < h₀ := lt_min (by positivity) (by positivity)
  have hh₀g : 2 * h₀ ≤ g := by have := min_le_left (g / 2) (r / 2); linarith
  have hh₀r : h₀ < r := by have := min_le_right (g / 2) (r / 2); linarith
  obtain ⟨t₁, t₂, -, -, h21, h1t, h2t, hf⟩ :=
    exists_secant_of_mix hg hgap hα hk hk' ht ht' hθ hh₀0 hh₀g
  have hne : t₁ ≠ t₂ := fun he => by rw [he, sub_self] at h21; linarith
  have e : (v / h₀) • (α t₂ - α t₁) + D w = 0 := by
    rw [hf, smul_smul, div_mul_cancel₀ v hh₀0.ne']; exact h
  obtain ⟨h1, h2⟩ := htr t₁ t₂ (h1t.trans_lt hh₀r) (h2t.trans_lt hh₀r) hne _ _ e
  exact ⟨by rwa [div_eq_zero_iff, or_iff_left hh₀0.ne'] at h1, h2⟩

/-! ### Dimension counts -/

/-- **Images of bundles of linear maps.** If `A x` is linear, Lipschitz in `x` and bounded, and
`b` is Lipschitz on `P`, the set of values `A x y + b x` (`x ∈ P`, `y ∈ W`) has Hausdorff
dimension at most `dim X + dim W`. -/
theorem dimH_image_lin_le {X W E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set X} {A : X → W →ₗ[ℝ] E} {b : X → E}
    {LA MA Lb : ℝ} (hLA : 0 ≤ LA) (hMA : 0 ≤ MA) (hLb : 0 ≤ Lb)
    (hA : ∀ x ∈ P, ∀ x' ∈ P, ∀ y, ‖A x y - A x' y‖ ≤ LA * dist x x' * ‖y‖)
    (hAM : ∀ x ∈ P, ∀ y, ‖A x y‖ ≤ MA * ‖y‖)
    (hb : ∀ x ∈ P, ∀ x' ∈ P, ‖b x - b x'‖ ≤ Lb * dist x x') :
    dimH {e : E | ∃ x ∈ P, ∃ y, e = A x y + b x} ≤ (finrank ℝ X + finrank ℝ W : ℕ) := by
  have hsub : {e : E | ∃ x ∈ P, ∃ y, e = A x y + b x} ⊆
      (fun z : X × W => A z.1 z.2 + b z.1) '' (P ×ˢ univ) := by
    rintro e ⟨x, hx, y, rfl⟩; exact ⟨(x, y), ⟨hx, mem_univ _⟩, rfl⟩
  refine (dimH_mono hsub).trans ((dimH_image_le_of_locally_lipschitzOn fun z hz => ?_).trans ?_)
  · set C : ℝ := LA * (‖z.2‖ + 1) + MA + Lb with hC
    have hC0 : 0 ≤ C := by positivity
    refine ⟨C.toNNReal, P ×ˢ ball z.2 1, ?_, LipschitzOnWith.of_dist_le_mul fun w hw w' hw' => ?_⟩
    · refine mem_nhdsWithin.2 ⟨univ ×ˢ ball z.2 1, isOpen_univ.prod isOpen_ball,
        ⟨mem_univ _, mem_ball_self one_pos⟩, fun w hw => ⟨hw.2.1, hw.1.2⟩⟩
    rw [Real.coe_toNNReal _ hC0]
    set D := dist w w' with hD
    have hD1 : dist w.1 w'.1 ≤ D := dist_fst_le' w w'
    have hD2 : ‖w.2 - w'.2‖ ≤ D := by rw [← dist_eq_norm]; exact dist_snd_le' w w'
    have hy : ‖w.2‖ ≤ ‖z.2‖ + 1 := by
      have := norm_le_norm_add_norm_sub' w.2 z.2
      have h2 := hw.2; rw [mem_ball, dist_eq_norm] at h2
      linarith
    have e : A w.1 w.2 + b w.1 - (A w'.1 w'.2 + b w'.1) =
        (A w.1 w.2 - A w'.1 w.2) + A w'.1 (w.2 - w'.2) + (b w.1 - b w'.1) := by
      rw [map_sub]; abel
    rw [dist_eq_norm, e]
    have t1 : ‖A w.1 w.2 - A w'.1 w.2‖ ≤ LA * D * (‖z.2‖ + 1) :=
      (hA _ hw.1 _ hw'.1 _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hD1 hLA) hy
        (norm_nonneg _) (by positivity))
    have t2 : ‖A w'.1 (w.2 - w'.2)‖ ≤ MA * D :=
      (hAM _ hw'.1 _).trans (mul_le_mul_of_nonneg_left hD2 hMA)
    have t3 : ‖b w.1 - b w'.1‖ ≤ Lb * D :=
      (hb _ hw.1 _ hw'.1).trans (mul_le_mul_of_nonneg_left hD1 hLb)
    calc _ ≤ ‖A w.1 w.2 - A w'.1 w.2‖ + ‖A w'.1 (w.2 - w'.2)‖ + ‖b w.1 - b w'.1‖ :=
          norm_add₃_le
      _ ≤ LA * D * (‖z.2‖ + 1) + MA * D + Lb * D := add_le_add (add_le_add t1 t2) t3
      _ = C * D := by rw [hC]; ring
  · calc dimH (P ×ˢ (univ : Set W)) ≤ dimH (univ : Set (X × W)) := dimH_mono (subset_univ _)
      _ = (finrank ℝ (X × W) : ℝ≥0∞) := Real.dimH_univ_eq_finrank _
      _ = ((finrank ℝ X + finrank ℝ W : ℕ) : ℝ≥0∞) := by rw [Module.finrank_prod]

/-- The linear map `(e', v, z) ↦ (-s e' + v c + M z, e')`. -/
def segLin (s : ℝ) (c : V) (M : Z →ₗ[ℝ] V) : V × ℝ × Z →ₗ[ℝ] V × V where
  toFun y := (-s • y.1 + y.2.1 • c + M y.2.2, y.1)
  map_add' y y' := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk, Prod.mk.injEq, and_true]
    module
  map_smul' a y := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, Prod.smul_mk,
      Prod.mk.injEq, and_true, smul_eq_mul]
    module

theorem segLin_apply (s : ℝ) (c : V) (M : Z →ₗ[ℝ] V) (y : V × ℝ × Z) :
    segLin s c M y = (-s • y.1 + y.2.1 • c + M y.2.2, y.1) := rfl

omit [NormedSpace ℝ V] [NormedSpace ℝ Z] in
theorem norm_le_of_prod3 (y : V × ℝ × Z) : ‖y.1‖ ≤ ‖y‖ ∧ |y.2.1| ≤ ‖y‖ ∧ ‖y.2.2‖ ≤ ‖y‖ :=
  ⟨norm_fst_le y, by rw [← Real.norm_eq_abs]; exact (norm_fst_le y.2).trans (norm_snd_le y),
    (norm_snd_le y.2).trans (norm_snd_le y)⟩

/-- **Bad segment parameters over one family.** Let `s`, `c`, `M`, `q` be Lipschitz and bounded on
`P ⊆ ℝ`. The parameters `π` with `π.1 + s x π.2 - q x = v c x + M x z` for some `x ∈ P`, `v`, `z`
form a set of Hausdorff dimension `≤ dim V + dim Z + 2`. -/
theorem dimH_bad_seg_le [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z] {P : Set ℝ}
    {s : ℝ → ℝ} {c q : ℝ → V} {M : ℝ → Z →ₗ[ℝ] V} {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hs : ∀ x ∈ P, ∀ x' ∈ P, |s x - s x'| ≤ L * |x - x'|)
    (hc : ∀ x ∈ P, ∀ x' ∈ P, ‖c x - c x'‖ ≤ L * |x - x'|)
    (hq : ∀ x ∈ P, ∀ x' ∈ P, ‖q x - q x'‖ ≤ L * |x - x'|)
    (hM : ∀ x ∈ P, ∀ x' ∈ P, ∀ z, ‖M x z - M x' z‖ ≤ L * |x - x'| * ‖z‖)
    (hsb : ∀ x ∈ P, |s x| ≤ C) (hcb : ∀ x ∈ P, ‖c x‖ ≤ C) (hMb : ∀ x ∈ P, ∀ z, ‖M x z‖ ≤ C * ‖z‖) :
    dimH {π : V × V | ∃ x ∈ P, ∃ (v : ℝ) (z : Z), π.1 + s x • π.2 - q x = v • c x + M x z} ≤
      (finrank ℝ V + finrank ℝ Z + 2 : ℕ) := by
  have hsub : {π : V × V | ∃ x ∈ P, ∃ (v : ℝ) (z : Z), π.1 + s x • π.2 - q x = v • c x + M x z} ⊆
      {e | ∃ x ∈ P, ∃ y, e = segLin (s x) (c x) (M x) y + (q x, 0)} := by
    rintro π ⟨x, hx, v, z, he⟩
    refine ⟨x, hx, (π.2, v, z), ?_⟩
    rw [segLin_apply, Prod.mk_add_mk, add_zero]
    refine Prod.ext ?_ rfl
    show π.1 = -s x • π.2 + v • c x + M x z + q x
    rw [add_assoc (-s x • π.2) (v • c x) (M x z), ← he]
    module
  refine (dimH_mono hsub).trans ((dimH_image_lin_le (LA := 3 * L) (MA := 3 * C + 1) (Lb := L)
    (by positivity) (by positivity) hL ?_ ?_ ?_).trans ?_)
  · intro x hx x' hx' y
    obtain ⟨h1, h2, h3⟩ := norm_le_of_prod3 y
    rw [segLin_apply, segLin_apply, Prod.mk_sub_mk, sub_self, Real.dist_eq]
    have e : -s x • y.1 + y.2.1 • c x + M x y.2.2 - (-s x' • y.1 + y.2.1 • c x' + M x' y.2.2) =
        -(s x - s x') • y.1 + y.2.1 • (c x - c x') + (M x y.2.2 - M x' y.2.2) := by module
    rw [e, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    have t1 : ‖-(s x - s x') • y.1‖ ≤ L * |x - x'| * ‖y‖ := by
      rw [norm_smul, norm_neg, Real.norm_eq_abs]
      exact mul_le_mul (hs x hx x' hx') h1 (norm_nonneg _) (by positivity)
    have t2 : ‖y.2.1 • (c x - c x')‖ ≤ L * |x - x'| * ‖y‖ := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul (hc x hx x' hx') h2 (abs_nonneg _) (by positivity)
    have t3 : ‖M x y.2.2 - M x' y.2.2‖ ≤ L * |x - x'| * ‖y‖ :=
      (hM x hx x' hx' _).trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    calc _ ≤ ‖-(s x - s x') • y.1‖ + ‖y.2.1 • (c x - c x')‖ + ‖M x y.2.2 - M x' y.2.2‖ :=
          norm_add₃_le
      _ ≤ _ := by linarith
  · intro x hx y
    obtain ⟨h1, h2, h3⟩ := norm_le_of_prod3 y
    rw [segLin_apply, Prod.norm_def]
    refine max_le ?_ (h1.trans (by nlinarith [norm_nonneg y]))
    have t1 : ‖-s x • y.1‖ ≤ C * ‖y‖ := by
      rw [norm_smul, norm_neg, Real.norm_eq_abs]
      exact mul_le_mul (hsb x hx) h1 (norm_nonneg _) hC
    have t2 : ‖y.2.1 • c x‖ ≤ C * ‖y‖ := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul (hcb x hx) h2 (abs_nonneg _) hC
    have t3 : ‖M x y.2.2‖ ≤ C * ‖y‖ := (hMb x hx _).trans (mul_le_mul_of_nonneg_left h3 hC)
    calc _ ≤ ‖-s x • y.1‖ + ‖y.2.1 • c x‖ + ‖M x y.2.2‖ := norm_add₃_le
      _ ≤ _ := by nlinarith [norm_nonneg y]
  · intro x hx x' hx'
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
      Real.dist_eq]
    exact hq x hx x' hx'
  · refine le_of_eq ?_
    rw [Module.finrank_self, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
    congr 1
    ring

/-- **Generic segment rails.** Let `q` and `M` be Lipschitz on `[τ₀, τ_N]`, `M` bounded, with
pieces of length `≥ g`. Outside a set of parameters `π` of Hausdorff dimension
`≤ dim V + dim Z + 2`, the segment `π.1 + (t - t₀) π.2` is never in `q t` plus the span of a
mixture of the slopes `c k`, `c k'` at `t` and the range of `M t`. -/
theorem exists_bad_rail [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]
    {q : ℝ → V} {M : ℝ → Z →ₗ[ℝ] V} {c : ℕ → V} {τ : ℕ → ℝ} {N : ℕ} {g : ℝ} (hg : 0 < g)
    (hgap : ∀ k < N, g ≤ τ (k + 1) - τ k) {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hq : ∀ t ∈ Icc (τ 0) (τ N), ∀ t' ∈ Icc (τ 0) (τ N), ‖q t - q t'‖ ≤ L * |t - t'|)
    (hM : ∀ t ∈ Icc (τ 0) (τ N), ∀ t' ∈ Icc (τ 0) (τ N), ∀ z,
      ‖M t z - M t' z‖ ≤ L * |t - t'| * ‖z‖)
    (hMb : ∀ t ∈ Icc (τ 0) (τ N), ∀ z, ‖M t z‖ ≤ C * ‖z‖) (t₀ : ℝ) :
    ∃ B : Set (V × V), dimH B ≤ (finrank ℝ V + finrank ℝ Z + 2 : ℕ) ∧
      ∀ π ∉ B, ∀ k < N, ∀ k' < N, ∀ t ∈ Icc (τ k) (τ (k + 1)) ∩ Icc (τ k') (τ (k' + 1)),
        ∀ θ ∈ Icc (0 : ℝ) 1, ∀ (v : ℝ) (z : Z),
          π.1 + (t - t₀) • π.2 - q t ≠ v • (θ • c k + (1 - θ) • c k') + M t z := by
  set B₁ : ℕ → Set (V × V) := fun k => {π | ∃ x ∈ Icc (τ k) (τ (k + 1)), ∃ (v : ℝ) (z : Z),
    π.1 + (x - t₀) • π.2 - q x = v • c k + M x z} with hB₁
  set B₂ : ℕ → Set (V × V) := fun k => {π | ∃ θ ∈ Icc (0 : ℝ) 1, ∃ (v : ℝ) (z : Z),
    π.1 + (τ (k + 1) - t₀) • π.2 - q (τ (k + 1)) =
      v • (θ • c k + (1 - θ) • c (k + 1)) + M (τ (k + 1)) z} with hB₂
  refine ⟨⋃ k : Fin N, (B₁ k ∪ B₂ k), ?_, ?_⟩
  · rw [dimH_iUnion]
    refine iSup_le fun ⟨k, hk⟩ => ?_
    have hsub : Icc (τ k) (τ (k + 1)) ⊆ Icc (τ 0) (τ N) := fun x hx =>
      ⟨(tau_mono hgap hg (Nat.zero_le k) hk.le).trans hx.1,
        hx.2.trans (tau_mono hgap hg (show k + 1 ≤ N by omega) le_rfl)⟩
    have hk1 : τ (k + 1) ∈ Icc (τ 0) (τ N) := hsub ⟨by linarith [hgap k hk], le_rfl⟩
    set L' := L + 1 + ‖c k‖ + ‖c (k + 1)‖ with hL'
    set C' := C + 1 + |τ k - t₀| + |τ (k + 1) - t₀| + ‖c k‖ + ‖c (k + 1)‖ with hC'
    have hL'0 : 0 ≤ L' := by positivity
    have hC'0 : 0 ≤ C' := by positivity
    have hLL : L ≤ L' := by rw [hL']; linarith [norm_nonneg (c k), norm_nonneg (c (k + 1))]
    have hCC : C ≤ C' := by
      rw [hC']; linarith [norm_nonneg (c k), norm_nonneg (c (k + 1)), abs_nonneg (τ k - t₀),
        abs_nonneg (τ (k + 1) - t₀)]
    rw [dimH_union]
    refine max_le (dimH_bad_seg_le hL'0 hC'0 (fun x _ x' _ => ?_) (fun x _ x' _ => ?_)
      (fun x hx x' hx' => (hq x (hsub hx) x' (hsub hx')).trans
        (mul_le_mul_of_nonneg_right hLL (abs_nonneg _)))
      (fun x hx x' hx' z => (hM x (hsub hx) x' (hsub hx') z).trans (by gcongr))
      (fun x hx => ?_) (fun x _ => ?_) (fun x hx z => (hMb x (hsub hx) z).trans (by gcongr)))
      (dimH_bad_seg_le hL'0 hC'0 (fun x _ x' _ => ?_) (fun x _ x' _ => ?_)
      (fun x _ x' _ => ?_) (fun x _ x' _ z => ?_) (fun x _ => ?_) (fun x hx => ?_)
      (fun x _ z => (hMb _ hk1 z).trans (by gcongr)))
    · rw [sub_sub_sub_cancel_right]
      have h1 : 1 ≤ L' := by
        rw [hL']; linarith [norm_nonneg (c k), norm_nonneg (c (k + 1))]
      exact le_mul_of_one_le_left (abs_nonneg _) h1
    · rw [sub_self, norm_zero]; positivity
    · rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, neg_abs_le (τ k - t₀), le_abs_self (τ (k + 1) - t₀),
        abs_nonneg (τ k - t₀), abs_nonneg (τ (k + 1) - t₀), norm_nonneg (c k),
        norm_nonneg (c (k + 1))]
    · rw [hC']; linarith [norm_nonneg (c (k + 1)), abs_nonneg (τ k - t₀),
        abs_nonneg (τ (k + 1) - t₀)]
    · rw [sub_self, abs_zero]; positivity
    · have e : x • c k + (1 - x) • c (k + 1) - (x' • c k + (1 - x') • c (k + 1)) =
          (x - x') • (c k - c (k + 1)) := by module
      rw [e, norm_smul, Real.norm_eq_abs, mul_comm]
      refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
      rw [hL']; linarith
    · rw [sub_self, norm_zero]; positivity
    · rw [sub_self, norm_zero]; positivity
    · rw [hC']; linarith [norm_nonneg (c k), norm_nonneg (c (k + 1)), abs_nonneg (τ k - t₀),
        le_abs_self (τ (k + 1) - t₀), neg_abs_le (τ (k + 1) - t₀), abs_nonneg (τ (k + 1) - t₀)]
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hx.1, Real.norm_of_nonneg (sub_nonneg.2 hx.2)]
      have h1 : x * ‖c k‖ ≤ ‖c k‖ := mul_le_of_le_one_left (norm_nonneg _) hx.2
      have h2 : (1 - x) * ‖c (k + 1)‖ ≤ ‖c (k + 1)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (by linarith [hx.1])
      rw [hC']; linarith [abs_nonneg (τ k - t₀), abs_nonneg (τ (k + 1) - t₀)]
  · intro π hπ k hk k' hk' t ⟨ht, ht'⟩ θ hθ v z he
    rcases lt_trichotomy k k' with hlt | rfl | hgt
    · obtain ⟨rfl, rfl⟩ := piece_adj hg hgap hk' hlt ht ht'
      exact hπ (mem_iUnion.2 ⟨⟨k, hk⟩, Or.inr ⟨θ, hθ, v, z, he⟩⟩)
    · rw [← add_smul, add_sub_cancel, one_smul] at he
      exact hπ (mem_iUnion.2 ⟨⟨k, hk⟩, Or.inl ⟨t, ht, v, z, he⟩⟩)
    · obtain ⟨rfl, rfl⟩ := piece_adj hg hgap hk hgt ht' ht
      refine hπ (mem_iUnion.2 ⟨⟨k', hk'⟩, Or.inr ⟨1 - θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩,
        v, z, ?_⟩⟩)
      rw [he, sub_sub_cancel, add_comm (θ • c (k' + 1))]

/-! ### Junctions -/

theorem railS_add_rail1 {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℕ → V) (w : V) (k : ℕ) (σ : ℝ) :
    railS N (fun κ i => a κ i + (if i = 1 then (1 : ℝ) else 0) • w) k σ =
      railS N a k σ + tent (σ - 1) • w := by
  simp only [railS, smul_add, Finset.sum_add_distrib, smul_smul]
  rw [← Finset.sum_smul, sum_tent_ite hN, mul_one]

/-- **The pointwise condition at a junction.** On the piece `k` the rails are the lifted planar
rails; on the piece `k'` the slope of the rail `1` differs from the lifted one by `w`. If
`(a, b, r, s, z) ↦ a g + b n + r ν + s w + E z` is injective, the frame map of the mixtures with
the frame `E` is injective wherever the planar condition holds. -/
theorem junction_frameMap_eq_zero {X g n ν w : V} {E : Z →L[ℝ] V}
    (hE : ∀ (a b r s : ℝ) (z : Z), a • g + b • n + r • ν + s • w + E z = 0 →
      a = 0 ∧ b = 0 ∧ r = 0 ∧ s = 0 ∧ z = 0)
    {r : ℕ → ℕ → ℝ × ℝ} {ℓ : ℕ → ℝ} {R : ℕ → ℝ → ℝ × ℝ} {lam : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    {k k' : ℕ} (hk : PlanarSlopes (r k)) (hk' : PlanarSlopes (r k')) {t : ℝ}
    (hR : PlanarRails (fun i => R i t) μ) {j j' : ℕ} (hj : j < 3) (hj' : j' < 3) {σ : ℝ}
    (hσ : σ ∈ Icc (j : ℝ) (j + 1) ∩ Icc (j' : ℝ) (j' + 1)) {θ θ' : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hθ' : θ' ∈ Icc (0 : ℝ) 1) {v : ℝ × ℝ} {z : Z}
    (h : frameMap (θ • railS 3 (liftSlopes g n ν r ℓ) k σ +
        (1 - θ) • railS 3 (fun κ i => liftSlopes g n ν r ℓ κ i +
          (if i = 1 then (1 : ℝ) else 0) • w) k' σ)
      (θ' • railU (liftRails X g n ν R lam) j t +
        (1 - θ') • railU (liftRails X g n ν R lam) j' t) E v z = 0) :
    v = 0 ∧ z = 0 := by
  set E' : ℝ × Z →L[ℝ] V := (ContinuousLinearMap.fst ℝ ℝ Z).smulRight w +
    E.comp (ContinuousLinearMap.snd ℝ ℝ Z) with hE'
  have hE'a : ∀ y : ℝ × Z, E' y = y.1 • w + E y.2 := fun y => by simp [hE']
  have hE'inj : ∀ (a b r : ℝ) (y : ℝ × Z), a • g + b • n + r • ν + E' y = 0 →
      a = 0 ∧ b = 0 ∧ r = 0 ∧ y = 0 := by
    intro a b r y hy
    rw [hE'a, ← add_assoc] at hy
    obtain ⟨h1, h2, h3, h4, h5⟩ := hE a b r y.1 y.2 hy
    exact ⟨h1, h2, h3, Prod.ext h4 h5⟩
  rw [railS_add_rail1 (by norm_num)] at h
  set c₂ := θ' • railU (liftRails X g n ν R lam) j t +
    (1 - θ') • railU (liftRails X g n ν R lam) j' t with hc₂
  have e : frameMap (θ • railS 3 (liftSlopes g n ν r ℓ) k σ +
        (1 - θ) • (railS 3 (liftSlopes g n ν r ℓ) k' σ + tent (σ - 1) • w)) c₂ E v z =
      frameMap (θ • railS 3 (liftSlopes g n ν r ℓ) k σ +
        (1 - θ) • railS 3 (liftSlopes g n ν r ℓ) k' σ) c₂ E' v
        (v.1 * ((1 - θ) * tent (σ - 1)), z) := by
    simp only [frameMap, hE'a]
    module
  rw [e] at h
  obtain ⟨hv, hy⟩ := lift_frameMap_eq_zero hE'inj hμ hk hk' hR hj hj' hσ hθ hθ' h
  exact ⟨hv, (by simpa [Prod.ext_iff] using hy : _ ∧ z = 0).2⟩

/-- **Generic junctions.** If `(a, b, z) ↦ a g + b n + E z` is injective, then outside a set of
parameters `π` of Hausdorff dimension `≤ dim V + dim Z + 3`, the map
`(a, b, r, s, z) ↦ a g + b n + r (π.1 - m) + s π.2 + E z` is injective. -/
theorem exists_bad_junction [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z] (g n m : V)
    (E : Z →L[ℝ] V) (hE : ∀ (a b : ℝ) (z : Z), a • g + b • n + E z = 0 → a = 0 ∧ b = 0 ∧ z = 0) :
    ∃ B : Set (V × V), dimH B ≤ (finrank ℝ V + finrank ℝ Z + 3 : ℕ) ∧
      ∀ π ∉ B, ∀ (a b r s : ℝ) (z : Z), a • g + b • n + r • (π.1 - m) + s • π.2 + E z = 0 →
        a = 0 ∧ b = 0 ∧ r = 0 ∧ s = 0 ∧ z = 0 := by
  set K : ℝ × ℝ × Z →L[ℝ] V := (ContinuousLinearMap.fst ℝ ℝ (ℝ × Z)).smulRight g +
    ((ContinuousLinearMap.fst ℝ ℝ Z).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Z))).smulRight n +
    E.comp ((ContinuousLinearMap.snd ℝ ℝ Z).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Z))) with hK
  have hKa : ∀ y : ℝ × ℝ × Z, K y = y.1 • g + y.2.1 • n + E y.2.2 := fun y => by simp [hK]
  set Ba : Set (V × V) := {π | ∃ x ∈ Icc (-1 : ℝ) 1, ∃ y, π.2 = x • (π.1 - m) + K y} with hBa
  set Bb : Set (V × V) := {π | ∃ x ∈ Icc (-1 : ℝ) 1, ∃ y, π.1 - m = x • π.2 + K y} with hBb
  set A : ℝ → V × (ℝ × ℝ × Z) →ₗ[ℝ] V × V := fun x =>
    (LinearMap.fst ℝ V (ℝ × ℝ × Z)).prod (x • LinearMap.fst ℝ V (ℝ × ℝ × Z) +
      (K : ℝ × ℝ × Z →ₗ[ℝ] V).comp (LinearMap.snd ℝ V (ℝ × ℝ × Z))) with hA
  have hAa : ∀ x (y : V × (ℝ × ℝ × Z)), A x y = (y.1, x • y.1 + K y.2) := fun x y => by
    simp [hA]
  have hdimA : dimH Ba ≤ (finrank ℝ V + finrank ℝ Z + 3 : ℕ) := by
    have hsub : Ba ⊆ {e | ∃ x ∈ Icc (-1 : ℝ) 1, ∃ y, e = A x y + (0, -x • m)} := by
      rintro π ⟨x, hx, y, he⟩
      refine ⟨x, hx, (π.1, y), ?_⟩
      rw [hAa, Prod.mk_add_mk, add_zero]
      refine Prod.ext rfl ?_
      show π.2 = x • π.1 + K y + -x • m
      rw [he]; module
    refine (dimH_mono hsub).trans ((dimH_image_lin_le (LA := 1) (MA := 2 + ‖K‖) (Lb := ‖m‖)
      zero_le_one (by positivity) (norm_nonneg _) ?_ ?_ ?_).trans (le_of_eq ?_))
    · intro x _ x' _ y
      rw [hAa, hAa, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero,
        max_eq_right (norm_nonneg _), add_sub_add_right_eq_sub, ← sub_smul, norm_smul,
        Real.norm_eq_abs, Real.dist_eq, one_mul]
      exact mul_le_mul_of_nonneg_left (norm_fst_le y) (abs_nonneg _)
    · intro x hx y
      rw [hAa, Prod.norm_def]
      have h1 := norm_fst_le y
      have h2 := norm_snd_le y
      have h3 : |x| ≤ 1 := abs_le.2 hx
      refine max_le (by nlinarith [norm_nonneg K, norm_nonneg y]) ?_
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have h4 : ‖K y.2‖ ≤ ‖K‖ * ‖y‖ := (K.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      nlinarith [norm_nonneg K, norm_nonneg y, abs_nonneg x, norm_nonneg y.1]
    · intro x _ x' _
      rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _),
        ← sub_smul, norm_smul, Real.norm_eq_abs, Real.dist_eq, mul_comm,
        show -x - -x' = -(x - x') by ring, abs_neg]
    · rw [Module.finrank_self, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
        Module.finrank_self]
      congr 1; ring
  set f : V × V → V × V := fun π => (π.2 + m, π.1 - m) with hf
  have hfL : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun π π' => by
    rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq, dist_add_right, dist_sub_right,
      max_comm]
  have hBb : Bb ⊆ f '' Ba := by
    rintro π ⟨x, hx, y, he⟩
    refine ⟨(π.2 + m, π.1 - m), ⟨x, hx, y, ?_⟩, ?_⟩
    · simp only [add_sub_cancel_right]; exact he
    · simp only [hf, add_sub_cancel_right, sub_add_cancel]
  refine ⟨Ba ∪ Bb, ?_, fun π hπ a b r s z h0 => ?_⟩
  · rw [dimH_union]
    exact max_le hdimA ((dimH_mono hBb).trans ((hfL.dimH_image_le Ba).trans hdimA))
  by_cases hrs : r = 0 ∧ s = 0
  · obtain ⟨rfl, rfl⟩ := hrs
    simp only [zero_smul, add_zero] at h0
    obtain ⟨h1, h2, h3⟩ := hE a b z h0
    exact ⟨h1, h2, rfl, rfl, h3⟩
  exfalso
  rcases le_total |r| |s| with hle | hle
  · have hs : s ≠ 0 := by
      intro h; apply hrs; refine ⟨?_, h⟩
      rw [h, abs_zero] at hle; exact abs_nonpos_iff.1 hle
    refine hπ (Or.inl ⟨-r / s, ?_, (-a / s, -b / s, -(1 / s) • z), ?_⟩)
    · rw [mem_Icc, ← abs_le, abs_div, abs_neg]
      exact (div_le_one (abs_pos.2 hs)).2 hle
    · have e1 : s • π.2 = -(a • g + b • n + r • (π.1 - m) + E z) := by
        rw [← sub_eq_zero, sub_neg_eq_add, ← h0]; abel
      calc π.2 = s⁻¹ • (s • π.2) := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
        _ = _ := by rw [e1, hKa, map_smul]; simp only; module
  · have hr : r ≠ 0 := by
      intro h; apply hrs; refine ⟨h, ?_⟩
      rw [h, abs_zero] at hle; exact abs_nonpos_iff.1 hle
    refine hπ (Or.inr ⟨-s / r, ?_, (-a / r, -b / r, -(1 / r) • z), ?_⟩)
    · rw [mem_Icc, ← abs_le, abs_div, abs_neg]
      exact (div_le_one (abs_pos.2 hr)).2 hle
    · have e1 : r • (π.1 - m) = -(a • g + b • n + s • π.2 + E z) := by
        rw [← sub_eq_zero, sub_neg_eq_add, ← h0]; abel
      calc π.1 - m = r⁻¹ • (r • (π.1 - m)) := by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
        _ = _ := by rw [e1, hKa, map_smul]; simp only; module

end InjMove

end TopComb
