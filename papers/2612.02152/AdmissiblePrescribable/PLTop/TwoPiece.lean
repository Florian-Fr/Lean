module

public import AdmissiblePrescribable.PLTop.ApexPiece

@[expose] public section

/-!
# PL maps that are two-piece at a point (for C1♭ when `q = d - 2`)

`TwoPieceAt f x e`: near `x`, `f` is affine on each closed side of a hyperplane `{φ = 0}`
through `x` that is transverse to the direction `e` (`φ.linear e ≠ 0`); the affine case is
`A₁ = A₂`.

* `TwoPieceAt.of_eventually_eq_affine`, `.smul`, `.comp_affine_right` (pull back by a map that
  is affine near `x`), `.comp_affine_left` (push forward by a map that is affine near `f x`).
* `exists_walls`: a PL map `δ` on `I^k` has finitely many *walls*, nonconstant affine functionals
  `f i`, such that at a point `y` of `int I^k` whose walls (those vanishing at `y`) are all
  multiples of one of them and transverse to `e`, `δ` is two-piece along `e`. The walls are the
  nonconstant inequalities of the cells of a PL decomposition of `δ`.
-/

noncomputable section

open Set Filter Topology Module

namespace AdmissiblePrescribable

variable {k k' d : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- `f` is *two-piece at `x` along `e`*: near `x` it is affine on each closed side of a
hyperplane through `x` transverse to `e`. -/
def TwoPieceAt (f : (Fin k → ℝ) → F) (x e : Fin k → ℝ) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ (A₁ A₂ : (Fin k → ℝ) →ᵃ[ℝ] F) (φ : (Fin k → ℝ) →ᵃ[ℝ] ℝ),
    φ.linear e ≠ 0 ∧ φ x = 0 ∧ (∀ w ∈ U, 0 ≤ φ w → f w = A₁ w) ∧
      (∀ w ∈ U, φ w ≤ 0 → f w = A₂ w)

/-- A map affine near `x` is two-piece at `x` along every `e ≠ 0`. -/
theorem TwoPieceAt.of_eventually_eq_affine {f : (Fin k → ℝ) → F} {x e : Fin k → ℝ}
    (he : e ≠ 0) {B : (Fin k → ℝ) →ᵃ[ℝ] F} (h : ∀ᶠ w in 𝓝 x, f w = B w) : TwoPieceAt f x e := by
  obtain ⟨j, hj⟩ : ∃ j, e j ≠ 0 := by
    by_contra hc
    exact he (funext fun j => by simpa using not_exists.1 hc j)
  let φ : (Fin k → ℝ) →ᵃ[ℝ] ℝ :=
    (LinearMap.proj j : (Fin k → ℝ) →ₗ[ℝ] ℝ).toAffineMap - AffineMap.const ℝ _ (x j)
  refine ⟨_, h, B, B, φ, ?_, ?_, fun w hw _ => hw, fun w hw _ => hw⟩
  · simpa [φ] using hj
  · simp [φ]

/-- The direction may be scaled. -/
theorem TwoPieceAt.smul {f : (Fin k → ℝ) → F} {x e : Fin k → ℝ} (h : TwoPieceAt f x e)
    {c : ℝ} (hc : c ≠ 0) : TwoPieceAt f x (c • e) := by
  obtain ⟨U, hU, A₁, A₂, φ, h1, h2, h3, h4⟩ := h
  exact ⟨U, hU, A₁, A₂, φ, by rw [map_smul]; exact smul_ne_zero hc h1, h2, h3, h4⟩

/-- **Pull-back** by a map that agrees with an affine map `T` near `x`. -/
theorem TwoPieceAt.comp_affine_right {g : (Fin k' → ℝ) → F} {T' : (Fin k → ℝ) → Fin k' → ℝ}
    {T : (Fin k → ℝ) →ᵃ[ℝ] (Fin k' → ℝ)} {x e : Fin k → ℝ} (hT : ∀ᶠ w in 𝓝 x, T' w = T w)
    (h : TwoPieceAt g (T x) (T.linear e)) : TwoPieceAt (fun w => g (T' w)) x e := by
  obtain ⟨U, hU, A₁, A₂, φ, h1, h2, h3, h4⟩ := h
  have hTc : Continuous T := T.continuous_of_finiteDimensional
  refine ⟨T ⁻¹' U ∩ {w | T' w = T w}, inter_mem (hTc.continuousAt.preimage_mem_nhds hU) hT,
    A₁.comp T, A₂.comp T, φ.comp T, h1, h2, ?_, ?_⟩
  · rintro w ⟨hwU, hw⟩ hφ
    simp only [mem_ofPred_eq] at hw
    simp only [hw]
    exact h3 _ hwU hφ
  · rintro w ⟨hwU, hw⟩ hφ
    simp only [mem_ofPred_eq] at hw
    simp only [hw]
    exact h4 _ hwU hφ

/-- **Push-forward** by a map that agrees with an affine map `B` near `f x`. -/
theorem TwoPieceAt.comp_affine_left {f : (Fin k → ℝ) → Fin k' → ℝ} {g : (Fin k' → ℝ) → F}
    {B : (Fin k' → ℝ) →ᵃ[ℝ] F} {x e : Fin k → ℝ} (h : TwoPieceAt f x e)
    (hf : ContinuousAt f x) (hg : ∀ᶠ y in 𝓝 (f x), g y = B y) :
    TwoPieceAt (fun w => g (f w)) x e := by
  obtain ⟨U, hU, A₁, A₂, φ, h1, h2, h3, h4⟩ := h
  refine ⟨U ∩ f ⁻¹' {y | g y = B y}, inter_mem hU (hf.preimage_mem_nhds hg), B.comp A₁,
    B.comp A₂, φ, h1, h2, ?_, ?_⟩
  · rintro w ⟨hwU, hw⟩ hφ
    simp only [mem_preimage, mem_ofPred_eq] at hw
    show g (f w) = B (A₁ w)
    rw [hw, h3 w hwU hφ]
  · rintro w ⟨hwU, hw⟩ hφ
    simp only [mem_preimage, mem_ofPred_eq] at hw
    show g (f w) = B (A₂ w)
    rw [hw, h4 w hwU hφ]

/-! ### Walls -/

/-- An affine functional without zero on a convex set has constant sign there. -/
private theorem sign_of_no_zero (g : (Fin k → ℝ) →ᵃ[ℝ] ℝ) {S : Set (Fin k → ℝ)}
    (hS : Convex ℝ S) (h : ∀ w ∈ S, g w ≠ 0) :
    ∀ p ∈ S, ∀ q ∈ S, g p ≤ 0 → g q ≤ 0 := by
  intro p hp q hq hgp
  by_contra hgq
  push Not at hgq
  have hgp' : g p < 0 := lt_of_le_of_ne hgp (h p hp)
  set s := g p / (g p - g q)
  have hs0 : 0 ≤ s := div_nonneg_of_nonpos hgp'.le (by linarith)
  have hs1 : s ≤ 1 := by
    rw [div_le_one_of_neg (by linarith)]
    linarith
  refine h _ (hS.lineMap_mem hp hq ⟨hs0, hs1⟩) ?_
  have hne : g p - g q ≠ 0 := by linarith
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module', smul_eq_mul]
  simp only [s]
  field_simp
  ring

/-- A multiple of a functional of constant strict sign on `S` has constant sign there. -/
private theorem sign_of_smul {g φ : (Fin k → ℝ) →ᵃ[ℝ] ℝ} {c : ℝ} (hg : g = c • φ)
    {S : Set (Fin k → ℝ)} (hpos : ∀ w ∈ S, 0 < φ w) :
    ∀ p ∈ S, ∀ q ∈ S, g p ≤ 0 → g q ≤ 0 := by
  intro p hp q hq hgp
  subst hg
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hgp ⊢
  have hc : c ≤ 0 := by
    by_contra hc
    push Not at hc
    linarith [mul_pos hc (hpos p hp)]
  exact mul_nonpos_of_nonpos_of_nonneg hc (hpos q hq).le

/-- A functional with zero linear part is constant. -/
private theorem eq_of_linear_eq_zero {g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hg : g.linear = 0)
    (p q : Fin k → ℝ) : g p = g q := by
  have := g.linear_apply_vsub p q
  rw [hg, LinearMap.zero_apply, vsub_eq_sub] at this
  exact sub_eq_zero.1 this.symm

/-- On one closed side `{φ ≥ 0}` of a hyperplane through `y`, in a small ball, the PL map is
affine, provided every inequality of the cells is constant, has no zero in the ball, or is a
multiple of `φ`. -/
private theorem side {n : ℕ} {mm : Fin n → ℕ} (G : ∀ c, Fin (mm c) → (Fin k → ℝ) →ᵃ[ℝ] ℝ)
    (A : Fin n → (Fin k → ℝ) →ᴬ[ℝ] Fin d → ℝ) {δ : (Fin k → ℝ) → Fin d → ℝ}
    (hδc : ContinuousOn δ (unitCube k))
    (hcov : unitCube k ⊆ ⋃ c, {x | ∀ l, G c l x ≤ 0})
    (heq : ∀ c, EqOn δ (A c) (unitCube k ∩ {x | ∀ l, G c l x ≤ 0}))
    {y : Fin k → ℝ} {ε : ℝ} (hball : Metric.ball y ε ⊆ unitCube k) {φ : (Fin k → ℝ) →ᵃ[ℝ] ℝ}
    (hfar : ∀ c l, (G c l).linear = 0 ∨ (∀ w ∈ Metric.ball y ε, G c l w ≠ 0) ∨
      ∃ c' : ℝ, G c l = c' • φ)
    {p₀ : Fin k → ℝ} (hp₀ : p₀ ∈ Metric.ball y ε) (hφp₀ : 0 < φ p₀) :
    ∃ c, EqOn δ (A c) (Metric.ball y ε ∩ {w | 0 ≤ φ w}) := by
  set R := Metric.ball y ε ∩ {w | 0 < φ w}
  have hRc : Convex ℝ R := (convex_ball y ε).inter ((convex_Ioi (0 : ℝ)).affine_preimage φ)
  -- every inequality of the cells has constant sign on `R`
  have hsign : ∀ c l, ∀ p ∈ R, ∀ q ∈ R, G c l p ≤ 0 → G c l q ≤ 0 := by
    intro c l
    rcases hfar c l with h0 | hnz | ⟨c', hc'⟩
    · intro p _ q _ hp
      rwa [eq_of_linear_eq_zero h0 q p]
    · exact sign_of_no_zero _ hRc fun w hw => hnz w hw.1
    · exact sign_of_smul hc' fun w hw => hw.2
  -- so `R` lies in one cell
  have hR0 : p₀ ∈ R := ⟨hp₀, hφp₀⟩
  obtain ⟨c, hc⟩ := mem_iUnion.1 (hcov (hball hp₀))
  have hRC : EqOn δ (A c) R := fun q hq =>
    heq c ⟨hball hq.1, fun l => hsign c l p₀ hR0 q hq (hc l)⟩
  refine ⟨c, hRC.of_subset_closure (hδc.mono fun w hw => hball hw.1)
    (A c).continuous.continuousOn (fun w hw => ⟨hw.1, by
      have h : 0 < φ w := hw.2
      simp only [mem_ofPred_eq]
      exact h.le⟩) ?_⟩
  -- and the closed side is in the closure of `R`: segments towards `p₀`
  intro w hw
  have hlim : Tendsto (fun s : ℝ => AffineMap.lineMap w p₀ s) (𝓝[>] 0) (𝓝 w) :=
    ((AffineMap.lineMap_continuous (p := w) (q := p₀)).tendsto' 0 w
      (AffineMap.lineMap_apply_zero _ _)).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
  refine ⟨(convex_ball y ε).lineMap_mem hw.1 hp₀ ⟨hs.1.le, hs.2.le⟩, ?_⟩
  show 0 < φ (AffineMap.lineMap w p₀ s)
  have hw2 : 0 ≤ φ w := hw.2
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module', smul_eq_mul]
  nlinarith [hs.1, hs.2]

/-- **The walls of a PL map.** A PL map `δ` on `I^k` has finitely many nonconstant affine
functionals `f i` (the nonconstant inequalities of the cells of a PL decomposition) such that
`δ` is two-piece along `e ≠ 0` at every point `y ∈ int I^k` whose walls (the `f i` vanishing at
`y`) are transverse to `e` and multiples of one another. -/
theorem exists_walls {δ : (Fin k → ℝ) → Fin d → ℝ}
    (hδ : TauCeti.IsPiecewiseAffineOn δ (unitCube k)) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → (Fin k → ℝ) →ᵃ[ℝ] ℝ), (∀ i, (f i).linear ≠ 0) ∧
      ∀ y ∈ interior (unitCube k),
        ((∀ i, f i y ≠ 0) → ∃ B : (Fin k → ℝ) →ᵃ[ℝ] Fin d → ℝ, ∀ᶠ w in 𝓝 y, δ w = B w) ∧
        ∀ e : Fin k → ℝ, e ≠ 0 → (∀ i, f i y = 0 → (f i).linear e ≠ 0) →
          (∀ i j, f i y = 0 → f j y = 0 → ∃ c : ℝ, f j = c • f i) → TwoPieceAt δ y e := by
  classical
  obtain ⟨n, C, A, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hδ
  have hC' := fun c => TauCeti.isConvexPolyhedron_iff.1 (hC c)
  choose mm g hg using hC'
  set G : ∀ c, Fin (mm c) → (Fin k → ℝ) →ᵃ[ℝ] ℝ := fun c l => (g c l).toAffineMap
  have hCG : ∀ c, C c = {x | ∀ l, G c l x ≤ 0} := fun c => hg c
  have hcov' : unitCube k ⊆ ⋃ c, {x | ∀ l, G c l x ≤ 0} := by
    intro x hx
    obtain ⟨c, hc⟩ := mem_iUnion.1 (hcov hx)
    exact mem_iUnion.2 ⟨c, by rw [← hCG]; exact hc⟩
  have heq' : ∀ c, EqOn δ (A c) (unitCube k ∩ {x | ∀ l, G c l x ≤ 0}) := fun c => by
    rw [← hCG]
    exact heq c
  refine ⟨{p : Σ c, Fin (mm c) // (G p.1 p.2).linear ≠ 0}, inferInstance,
    fun p => G p.1.1 p.1.2, fun p => p.2, ?_⟩
  intro y hy
  have hδc := hδ.continuousOn
  -- a ball around `y` that meets no inequality missing `y`
  have hev : ∀ᶠ w in 𝓝 y, w ∈ unitCube k ∧ ∀ c l, G c l y ≠ 0 → G c l w ≠ 0 := by
    refine Filter.Eventually.and (p := fun w => w ∈ unitCube k)
      (mem_interior_iff_mem_nhds.1 hy) ?_
    rw [Filter.eventually_all]
    intro c
    rw [Filter.eventually_all]
    intro l
    by_cases h0 : G c l y = 0
    · exact Filter.Eventually.of_forall fun w h => absurd h0 h
    · filter_upwards [((G c l).continuous_of_finiteDimensional.continuousAt).eventually_ne h0]
        with w hw _ using hw
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hballI : Metric.ball y ε ⊆ unitCube k := fun w hw => (hball w hw).1
  have hfar0 : ∀ c l, G c l y ≠ 0 → ∀ w ∈ Metric.ball y ε, G c l w ≠ 0 :=
    fun c l h w hw => (hball w hw).2 c l h
  -- no wall through `y`: affine near `y`
  have haff : (∀ i : {p : Σ c, Fin (mm c) // (G p.1 p.2).linear ≠ 0}, G i.1.1 i.1.2 y ≠ 0) →
      ∃ B : (Fin k → ℝ) →ᵃ[ℝ] Fin d → ℝ, ∀ᶠ w in 𝓝 y, δ w = B w := by
    intro hJ
    have hnear : ∀ c l, (G c l).linear = 0 ∨ (∀ w ∈ Metric.ball y ε, G c l w ≠ 0) ∨
        ∃ c' : ℝ, G c l = c' • AffineMap.const ℝ (Fin k → ℝ) (1 : ℝ) := by
      intro c l
      by_cases h0 : (G c l).linear = 0
      · exact Or.inl h0
      · exact Or.inr (Or.inl (hfar0 c l (hJ ⟨⟨c, l⟩, h0⟩)))
    obtain ⟨c₁, h₁⟩ := side G A hδc hcov' heq' hballI hnear (Metric.mem_ball_self hε)
      (by simp)
    refine ⟨(A c₁).toAffineMap, ?_⟩
    filter_upwards [Metric.ball_mem_nhds y hε] with w hw
    exact h₁ ⟨hw, by simp⟩
  refine ⟨haff, fun e he htr hprop => ?_⟩
  by_cases hJ : ∃ i : {p : Σ c, Fin (mm c) // (G p.1 p.2).linear ≠ 0}, G i.1.1 i.1.2 y = 0
  · -- a wall through `y`: two pieces
    obtain ⟨i₀, hi₀⟩ := hJ
    set f₀ := G i₀.1.1 i₀.1.2
    have hf₀e : f₀.linear e ≠ 0 := htr i₀ hi₀
    have hnear : ∀ c l, (G c l).linear = 0 ∨ (∀ w ∈ Metric.ball y ε, G c l w ≠ 0) ∨
        ∃ c' : ℝ, G c l = c' • f₀ := by
      intro c l
      by_cases h0 : (G c l).linear = 0
      · exact Or.inl h0
      by_cases hy0 : G c l y = 0
      · exact Or.inr (Or.inr (hprop i₀ ⟨⟨c, l⟩, h0⟩ hi₀ hy0))
      · exact Or.inr (Or.inl (hfar0 c l hy0))
    have hnear' : ∀ c l, (G c l).linear = 0 ∨ (∀ w ∈ Metric.ball y ε, G c l w ≠ 0) ∨
        ∃ c' : ℝ, G c l = c' • (-f₀) := by
      intro c l
      rcases hnear c l with h | h | ⟨c', hc'⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨-c', by rw [hc', neg_smul, smul_neg, neg_neg]⟩)
    -- a point on each side
    set v := f₀.linear e • e
    have hv : 0 < f₀.linear v := by
      simp only [v, map_smul, smul_eq_mul]
      exact mul_self_pos.2 hf₀e
    set t : ℝ := ε / (2 * (‖v‖ + 1))
    have ht0 : 0 < t := by positivity
    have htv : t * ‖v‖ < ε := by
      have : t * ‖v‖ = ε * (‖v‖ / (2 * (‖v‖ + 1))) := by ring
      rw [this]
      have h1 : ‖v‖ / (2 * (‖v‖ + 1)) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith [norm_nonneg v]
      nlinarith
    have hp : y + t • v ∈ Metric.ball y ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
      exact htv
    have hm : y - t • v ∈ Metric.ball y ε := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg ht0.le]
      exact htv
    have hval : ∀ s : ℝ, f₀ (y + s • v) = s * f₀.linear v := by
      intro s
      rw [add_comm, ← vadd_eq_add, AffineMap.map_vadd, vadd_eq_add, map_smul, smul_eq_mul]
      rw [show f₀ y = 0 from hi₀, add_zero]
    have hφp : 0 < f₀ (y + t • v) := by rw [hval]; positivity
    have hφm : 0 < (-f₀) (y - t • v) := by
      rw [FunLike.coe_neg, Pi.neg_apply, sub_eq_add_neg, ← neg_smul, hval]
      nlinarith
    obtain ⟨c₁, h₁⟩ := side G A hδc hcov' heq' hballI hnear hp hφp
    obtain ⟨c₂, h₂⟩ := side G A hδc hcov' heq' hballI hnear' hm hφm
    refine ⟨Metric.ball y ε, Metric.ball_mem_nhds y hε, (A c₁).toAffineMap, (A c₂).toAffineMap,
      f₀, hf₀e, hi₀, fun w hw h => h₁ ⟨hw, h⟩, fun w hw h => h₂ ⟨hw, ?_⟩⟩
    show 0 ≤ (-f₀) w
    rw [FunLike.coe_neg, Pi.neg_apply]
    linarith
  · push Not at hJ
    obtain ⟨B, hB⟩ := haff hJ
    exact TwoPieceAt.of_eventually_eq_affine he hB

/-! ### Zero sets of walls -/

/-- A nonconstant affine functional has a nonzero value of its linear part. -/
private theorem exists_linear_ne_zero {f : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hf : f.linear ≠ 0) :
    ∃ v, f.linear v ≠ 0 := by
  by_contra h
  push Not at h
  exact hf (LinearMap.ext h)

/-- The zero set of a nonconstant affine functional is an affine subspace of positive
codimension. -/
theorem exists_affineSubspace_eq_zero {f : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hf : f.linear ≠ 0) :
    ∃ Q : AffineSubspace ℝ (Fin k → ℝ), Q.direction ≠ ⊤ ∧ ∀ w, w ∈ Q ↔ f w = 0 := by
  obtain ⟨v, hv⟩ := exists_linear_ne_zero hf
  set p : Fin k → ℝ := (-(f 0 / f.linear v)) • v
  have hp : f p = 0 := by
    have h := f.linear_apply_vsub p 0
    rw [vsub_eq_sub, vsub_eq_sub, sub_zero] at h
    have h2 : f.linear p = -f 0 := by
      simp only [p, map_smul, smul_eq_mul]
      field_simp
    linarith
  refine ⟨AffineSubspace.mk' p (LinearMap.ker f.linear), ?_, fun w => ?_⟩
  · rw [AffineSubspace.direction_mk']
    intro h
    exact hv (show v ∈ LinearMap.ker f.linear by rw [h]; exact Submodule.mem_top)
  · rw [AffineSubspace.mem_mk', LinearMap.mem_ker, f.linear_apply_vsub, hp, vsub_eq_sub,
      sub_zero]

/-- The common zeros of two walls that are not multiples of each other have codimension
`≥ 2`. -/
theorem dimLE_zero_inter {f g : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hf : f.linear ≠ 0)
    (hfg : ¬ ∃ c : ℝ, g = c • f) : DimLE {w | f w = 0 ∧ g w = 0} ((k : ℤ) - 2) := by
  rcases Set.eq_empty_or_nonempty {w | f w = 0 ∧ g w = 0} with h | ⟨p, hpf, hpg⟩
  · rw [h]
    exact dimLE_empty _
  refine dimLE_of_subset
    (P := AffineSubspace.mk' p (LinearMap.ker f.linear ⊓ LinearMap.ker g.linear)) ?_ ?_
  · rintro w ⟨hwf, hwg⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_inf, LinearMap.mem_ker,
      LinearMap.mem_ker, f.linear_apply_vsub, g.linear_apply_vsub, hwf, hwg, hpf, hpg]
    exact ⟨vsub_self _, vsub_self _⟩
  · rw [AffineSubspace.direction_mk']
    have hrk := LinearMap.finrank_range_add_finrank_ker f.linear
    have hr1 : finrank ℝ (LinearMap.range f.linear) = 1 := by
      have h1 := Submodule.finrank_le (LinearMap.range f.linear)
      rw [Module.finrank_self] at h1
      have h2 : LinearMap.range f.linear ≠ ⊥ := by
        rw [Ne, LinearMap.range_eq_bot]
        exact hf
      have h3 : finrank ℝ (LinearMap.range f.linear) ≠ 0 := fun h0 =>
        h2 (Submodule.finrank_eq_zero.1 h0)
      omega
    rw [Module.finrank_fin_fun, hr1] at hrk
    have hlt : finrank ℝ ↥(LinearMap.ker f.linear ⊓ LinearMap.ker g.linear) <
        finrank ℝ (LinearMap.ker f.linear) := by
      refine lt_of_le_of_ne (Submodule.finrank_mono inf_le_left) fun heq => hfg ?_
      have hle : LinearMap.ker f.linear ≤ LinearMap.ker g.linear := by
        have := Submodule.eq_of_le_of_finrank_eq inf_le_left heq
        rw [← this]
        exact inf_le_right
      obtain ⟨v, hv⟩ := exists_linear_ne_zero hf
      refine ⟨g.linear v / f.linear v, AffineMap.ext_linear (p := p) ?_ ?_⟩
      · refine LinearMap.ext fun w => ?_
        have hw : w - (f.linear w / f.linear v) • v ∈ LinearMap.ker f.linear := by
          rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, sub_self]
        have h1 := hle hw
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h1
        rw [AffineMap.smul_linear, LinearMap.smul_apply, smul_eq_mul, h1]
        field_simp
      · simp [hpf, hpg]
    omega

/-! ### The axis of a tube -/

/-- **The composite along the axis of a tube.** Let `T` be two-piece across `{φ = 0}`, with
pieces `T₁` on `{φ ≤ 0}` and `T₂` on `{φ ≥ 0}`, mapping the axis `[uA, uB]` onto the path
`a → c → b` (the bend at `φ = 0`). If `δ` is affine near `a`, `b`, `c` and two-piece along the
legs at their interior points, then `δ ∘ T` is two-piece along the axis at each of its points. -/
theorem twoPieceAt_axis {q : ℕ} {δ : (Fin q → ℝ) → Fin d → ℝ} {T : (Fin q → ℝ) → Fin q → ℝ}
    (hTc : Continuous T) {uA uB a b c : Fin q → ℝ}
    (φ : (Fin q → ℝ) →ᵃ[ℝ] ℝ) (T₁ T₂ : (Fin q → ℝ) →ᵃ[ℝ] (Fin q → ℝ))
    (hφe : φ.linear (uB - uA) ≠ 0) (hT₁ : ∀ x, φ x ≤ 0 → T x = T₁ x)
    (hT₂ : ∀ x, 0 ≤ φ x → T x = T₂ x)
    (hφt : ∀ t : ℝ, φ (AffineMap.lineMap uA uB t) = 2 * t - 1)
    (hTt₁ : ∀ t : ℝ, t ≤ 1 / 2 → T (AffineMap.lineMap uA uB t) = AffineMap.lineMap a c (2 * t))
    (hTt₂ : ∀ t : ℝ, 1 / 2 ≤ t →
      T (AffineMap.lineMap uA uB t) = AffineMap.lineMap c b (2 * t - 1))
    (ha : ∃ B : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ, ∀ᶠ w in 𝓝 a, δ w = B w)
    (hb : ∃ B : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ, ∀ᶠ w in 𝓝 b, δ w = B w)
    (hc : ∃ B : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ, ∀ᶠ w in 𝓝 c, δ w = B w)
    (h₁ : ∀ t ∈ Ioo (0 : ℝ) 1, TwoPieceAt δ (AffineMap.lineMap a c t) (c - a))
    (h₂ : ∀ t ∈ Ioo (0 : ℝ) 1, TwoPieceAt δ (AffineMap.lineMap c b t) (b - c)) :
    ∀ v ∈ segment ℝ uA uB, TwoPieceAt (fun w => δ (T w)) v (uB - uA) := by
  intro v hv
  rw [segment_eq_image_lineMap] at hv
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hv
  have he : uB - uA ≠ 0 := fun h => hφe (by rw [h, map_zero])
  have hlin : ∀ S : (Fin q → ℝ) →ᵃ[ℝ] (Fin q → ℝ), ∀ s : ℝ,
      S (AffineMap.lineMap uA uB s) = s • S.linear (uB - uA) + S uA := by
    intro S s
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module', ← vsub_eq_sub (S uB),
      ← S.linear_apply_vsub, vsub_eq_sub]
  -- the linear parts of the pieces along the axis
  have key₁ : ∀ s : ℝ, s ≤ 1 / 2 →
      T₁ (AffineMap.lineMap uA uB s) = AffineMap.lineMap a c (2 * s) := fun s hs =>
    (hT₁ _ (by rw [hφt]; linarith)).symm.trans (hTt₁ s hs)
  have key₂ : ∀ s : ℝ, 1 / 2 ≤ s →
      T₂ (AffineMap.lineMap uA uB s) = AffineMap.lineMap c b (2 * s - 1) := fun s hs =>
    (hT₂ _ (by rw [hφt]; linarith)).symm.trans (hTt₂ s hs)
  have hL₁ : T₁.linear (uB - uA) = (2 : ℝ) • (c - a) := by
    have h0 := key₁ 0 (by norm_num)
    have hh := key₁ (1 / 2) (by norm_num)
    rw [hlin] at h0 hh
    rw [zero_smul, zero_add, mul_zero, AffineMap.lineMap_apply_zero] at h0
    rw [h0, show (2 : ℝ) * (1 / 2) = 1 by norm_num, AffineMap.lineMap_apply_one] at hh
    rw [← hh]
    module
  have hL₂ : T₂.linear (uB - uA) = (2 : ℝ) • (b - c) := by
    have h0 := key₂ (1 / 2) (by norm_num)
    have hh := key₂ 1 (by norm_num)
    rw [hlin] at h0 hh
    rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, AffineMap.lineMap_apply_zero] at h0
    rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, AffineMap.lineMap_apply_one, one_smul] at hh
    have h2 : T₂.linear (uB - uA) = b - T₂ uA := eq_sub_of_add_eq hh
    rw [← h0, h2]
    module
  rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
  · -- first leg: `T = T₁` near the point
    have hneg : φ (AffineMap.lineMap uA uB t) < 0 := by rw [hφt]; linarith
    have hev : ∀ᶠ w in 𝓝 (AffineMap.lineMap uA uB t), T w = T₁ w := by
      filter_upwards [(φ.continuous_of_finiteDimensional.continuousAt).eventually_lt
        continuousAt_const hneg] with w hw using hT₁ w hw.le
    have hTv := key₁ t ht.le
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · obtain ⟨B, hB⟩ := ha
      refine TwoPieceAt.of_eventually_eq_affine he (B := B.comp T₁) ?_
      have hcont : Tendsto T₁ (𝓝 (AffineMap.lineMap uA uB (0 : ℝ))) (𝓝 a) := by
        have := T₁.continuous_of_finiteDimensional.tendsto (AffineMap.lineMap uA uB (0 : ℝ))
        rw [hTv] at this
        simpa using this
      filter_upwards [hev, hcont.eventually hB] with w hw1 hw2
      show δ (T w) = B (T₁ w)
      rw [hw1, hw2]
    · refine TwoPieceAt.comp_affine_right hev ?_
      rw [hTv, hL₁]
      exact (h₁ (2 * t) ⟨by linarith, by linarith⟩).smul two_ne_zero
  · -- the bend: `δ` affine near `c`, `T` two-piece
    obtain ⟨B, hB⟩ := hc
    have hTv : T (AffineMap.lineMap uA uB (1 / 2 : ℝ)) = c := by
      rw [hTt₁ _ le_rfl, show (2 : ℝ) * (1 / 2) = 1 by norm_num, AffineMap.lineMap_apply_one]
    have htwo : TwoPieceAt T (AffineMap.lineMap uA uB (1 / 2 : ℝ)) (uB - uA) :=
      ⟨univ, univ_mem, T₂, T₁, φ, hφe, by rw [hφt]; norm_num, fun w _ hw => hT₂ w hw,
        fun w _ hw => hT₁ w hw⟩
    refine htwo.comp_affine_left (B := B) hTc.continuousAt ?_
    rw [hTv]
    exact hB
  · -- second leg: `T = T₂` near the point
    have hpos : 0 < φ (AffineMap.lineMap uA uB t) := by rw [hφt]; linarith
    have hev : ∀ᶠ w in 𝓝 (AffineMap.lineMap uA uB t), T w = T₂ w := by
      filter_upwards [continuousAt_const.eventually_lt
        (φ.continuous_of_finiteDimensional.continuousAt) hpos] with w hw using hT₂ w hw.le
    have hTv := key₂ t ht.le
    rcases eq_or_lt_of_le ht1 with rfl | ht1'
    · obtain ⟨B, hB⟩ := hb
      refine TwoPieceAt.of_eventually_eq_affine he (B := B.comp T₂) ?_
      have hcont : Tendsto T₂ (𝓝 (AffineMap.lineMap uA uB (1 : ℝ))) (𝓝 b) := by
        have := T₂.continuous_of_finiteDimensional.tendsto (AffineMap.lineMap uA uB (1 : ℝ))
        rw [hTv] at this
        convert this using 2
        norm_num
      filter_upwards [hev, hcont.eventually hB] with w hw1 hw2
      show δ (T w) = B (T₂ w)
      rw [hw1, hw2]
    · refine TwoPieceAt.comp_affine_right hev ?_
      rw [hTv, hL₂]
      exact (h₂ (2 * t - 1) ⟨by linarith, by linarith⟩).smul two_ne_zero

end AdmissiblePrescribable
