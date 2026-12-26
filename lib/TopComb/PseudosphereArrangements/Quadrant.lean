module

public import TopComb.PseudosphereArrangements.QuadrantModel
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The quadrant theorem

Let a sphere of dimension `n = k + 1` be the union of two balls `S₁`, `S₂` with the common boundary
`S`, and also the union of two balls `T₁`, `T₂` with the common boundary `T`. Assume that `S ∩ T₁`,
`S ∩ T₂`, `T ∩ S₁`, `T ∩ S₂` are balls of dimension `k` with the common boundary `S ∩ T`. Then
`S₁ ∩ T₁` is homeomorphic to a ball (`nonempty_homeomorph_inter_of_isBallPair`).

This statement is about topological balls and does not assume that the two spheres `S` and `T` can
be straightened at the same time. It replaces the appeal to piecewise linear structures in the
theory of arrangements of pseudospheres.
-/

@[expose] public section

open Set Metric Filter Topology

namespace TopComb.PseudosphereArrangements

/-! ### Balls in the model -/

section Model

variable {Q : Type*} [NormedAddCommGroup Q]

/-- The half-disk of the angle `0` for `s = 1` and of the angle `π` for `s = -1`. -/
def joinHalfDisk (Q : Type*) [NormedAddCommGroup Q] (s : ℝ) : Set (Q × ℂ) :=
  {z ∈ joinSphere Q | z.2.im = 0 ∧ 0 ≤ s * z.2.re}

/-- The two half-spheres of `joinSphere Q`. -/
def joinHalfSphere (Q : Type*) [NormedAddCommGroup Q] (s : ℝ) : Set (Q × ℂ) :=
  {z ∈ joinSphere Q | 0 ≤ s * z.2.im}

/-- The equator of `joinSphere Q`. -/
def joinEquator (Q : Type*) [NormedAddCommGroup Q] : Set (Q × ℂ) :=
  {z ∈ joinSphere Q | z.2.im = 0}

/-- The points of `joinSphere Q` without angle. -/
def joinAxis (Q : Type*) [NormedAddCommGroup Q] : Set (Q × ℂ) := {z ∈ joinSphere Q | z.2 = 0}

theorem joinHalfDisk_union : joinHalfDisk Q 1 ∪ joinHalfDisk Q (-1) = joinEquator Q := by
  ext z
  constructor
  · rintro (h | h) <;> exact ⟨h.1, h.2.1⟩
  · rintro ⟨h1, h2⟩
    rcases le_total 0 z.2.re with h | h
    · exact Or.inl ⟨h1, h2, by linarith⟩
    · exact Or.inr ⟨h1, h2, by linarith⟩

theorem joinHalfDisk_inter : joinHalfDisk Q 1 ∩ joinHalfDisk Q (-1) = joinAxis Q := by
  ext z
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, -, -, h4⟩
    exact ⟨h1, Complex.ext (by simp only [Complex.zero_re]; linarith) h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, by simp [h2], by simp [h2]⟩, h1, by simp [h2], by simp [h2]⟩

theorem joinHalfSphere_union : joinHalfSphere Q 1 ∪ joinHalfSphere Q (-1) = joinSphere Q := by
  ext z
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h1
    rcases le_total 0 z.2.im with h | h
    · exact Or.inl ⟨h1, by linarith⟩
    · exact Or.inr ⟨h1, by linarith⟩

theorem joinHalfSphere_inter : joinHalfSphere Q 1 ∩ joinHalfSphere Q (-1) = joinEquator Q := by
  ext z
  constructor
  · rintro ⟨⟨h1, h2⟩, -, h3⟩
    exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, by simp [h2]⟩, h1, by simp [h2]⟩

theorem isBallPair_joinHalfDisk (k : ℕ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    IsBallPair k (joinHalfDisk (EuclideanSpace ℝ (Fin k)) s)
      (joinAxis (EuclideanSpace ℝ (Fin k))) := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsa : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h0 : IsBallPair k (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) (sphere 0 1) :=
    ⟨sphere_subset_closedBall, Homeomorph.refl _, fun x => mem_sphere_zero_iff_norm⟩
  let f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) × ℂ :=
    fun p => (p, ((s * (1 - ‖p‖) : ℝ) : ℂ))
  have hf : Continuous f := continuous_id.prodMk
    (Complex.continuous_ofReal.comp (by fun_prop))
  have hn : ∀ p : EuclideanSpace ℝ (Fin k), ‖p‖ ≤ 1 → ‖(f p).2‖ = 1 - ‖p‖ := fun p hp => by
    change ‖((s * (1 - ‖p‖) : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hsa, one_mul, abs_of_nonneg (by linarith)]
  refine h0.image (f := f) hf.continuousOn ⟨?_, ?_, ?_⟩ ?_ ?_
  · intro p hp
    rw [mem_closedBall_zero_iff] at hp
    refine ⟨?_, Complex.ofReal_im _, ?_⟩
    · rw [mem_joinSphere, hn p hp]
      exact add_sub_cancel _ _
    · change 0 ≤ s * (s * (1 - ‖p‖))
      rw [← mul_assoc, hs2]
      linarith
  · exact fun p _ q _ h => congrArg Prod.fst h
  · rintro ⟨p, w⟩ ⟨h1, h2, h3⟩
    rw [mem_joinSphere] at h1
    dsimp only at h1 h2 h3
    refine ⟨p, mem_closedBall_zero_iff.2 (by linarith [norm_nonneg w]), Prod.ext rfl ?_⟩
    have h4 : w = (w.re : ℂ) := Complex.ext rfl h2
    have h5 : ‖w‖ = s * w.re := by
      rw [h4, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re, ← abs_of_nonneg h3, abs_mul,
        hsa, one_mul]
    change ((s * (1 - ‖p‖) : ℝ) : ℂ) = w
    rw [show 1 - ‖p‖ = s * w.re by linarith, ← mul_assoc, hs2, one_mul]
    exact h4.symm
  · intro p hp
    rw [mem_closedBall_zero_iff] at hp
    rw [mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨-, h⟩
      have h1 := hn p hp
      rw [h, norm_zero] at h1
      linarith
    · intro h
      have h1 : (f p).2 = 0 := norm_eq_zero.1 (by rw [hn p hp, h, sub_self])
      refine ⟨?_, h1⟩
      rw [mem_joinSphere, h1, norm_zero, add_zero]
      exact h
  · rintro z ⟨h1, h2⟩
    exact ⟨h1, by simp [h2], by simp [h2]⟩

/-- The unit ball of `Q × ℝ` for the sum of the norms. -/
private theorem isBallPair_sumBall (k : ℕ) :
    IsBallPair (k + 1) {x : EuclideanSpace ℝ (Fin k) × ℝ | ‖x.1‖ + |x.2| ≤ 1}
      {x : EuclideanSpace ℝ (Fin k) × ℝ | ‖x.1‖ + |x.2| = 1} := by
  set A : Set (EuclideanSpace ℝ (Fin k) × ℝ) := {x | ‖x.1‖ + |x.2| ≤ 1}
  have hN : Continuous fun x : EuclideanSpace ℝ (Fin k) × ℝ => ‖x.1‖ + |x.2| := by fun_prop
  have hAc : IsClosed A := isClosed_le hN continuous_const
  have hAb : Bornology.IsBounded A := isBounded_iff_forall_norm_le.2 ⟨1, fun x hx => by
    have h1 : ‖x.1‖ + |x.2| ≤ 1 := hx
    exact max_le (by linarith [abs_nonneg x.2])
      (by rw [Real.norm_eq_abs]; linarith [norm_nonneg x.1])⟩
  have hAv : Convex ℝ A := by
    rintro x hx y hy a b ha hb hab
    have h1 : ‖a • x.1 + b • y.1‖ ≤ a * ‖x.1‖ + b * ‖y.1‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
    have h2 : |a • x.2 + b • y.2| ≤ a * |x.2| + b * |y.2| :=
      (abs_add_le _ _).trans_eq (by
        rw [smul_eq_mul, smul_eq_mul, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have h3 : ‖x.1‖ + |x.2| ≤ 1 := hx
    have h4 : ‖y.1‖ + |y.2| ≤ 1 := hy
    change ‖a • x.1 + b • y.1‖ + |a • x.2 + b • y.2| ≤ 1
    nlinarith
  have hAo : {x : EuclideanSpace ℝ (Fin k) × ℝ | ‖x.1‖ + |x.2| < 1} ⊆ interior A :=
    (isOpen_lt hN continuous_const).subset_interior_iff.2 fun x hx => le_of_lt hx
  have hfr : frontier A = {x | ‖x.1‖ + |x.2| = 1} := by
    refine Subset.antisymm (frontier_le_subset_eq hN continuous_const) fun x hx => ?_
    have hx' : ‖x.1‖ + |x.2| = 1 := hx
    refine ⟨subset_closure (le_of_eq hx'), fun h => ?_⟩
    have h1 : Tendsto (fun t : ℝ => (1 + t) • x) (𝓝[>] 0) (𝓝 x) := by
      have h2 : Tendsto (fun t : ℝ => (1 + t) • x) (𝓝 0) (𝓝 ((1 + 0 : ℝ) • x)) :=
        ((continuous_const.add continuous_id).smul continuous_const).tendsto 0
      rw [add_zero, one_smul] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0⟩ := ((h1.eventually (mem_interior_iff_mem_nhds.1 h)).and
      self_mem_nhdsWithin).exists
    have ht1 : (0 : ℝ) < t := ht0
    have h3 : ‖(1 + t) • x.1‖ + |(1 + t) • x.2| ≤ 1 := ht
    rw [norm_smul, smul_eq_mul, abs_mul, Real.norm_eq_abs, abs_of_pos (by linarith), ← mul_add,
      hx'] at h3
    linarith
  let L : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨h, -, h2, h3⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := L '' A) (hAv.linear_image L.toLinearMap)
    (by
      have h3 := L.toHomeomorph.image_interior A
      exact h3 ▸ ⟨_, mem_image_of_mem _ (hAo (show ‖((0 : EuclideanSpace ℝ (Fin k) × ℝ)).1‖ +
        |((0 : EuclideanSpace ℝ (Fin k) × ℝ)).2| < 1 by simp))⟩)
    (L.toContinuousLinearMap.lipschitzWith.isBounded_image hAb)
  have h4 : IsClosed (L '' A) := L.toHomeomorph.isClosedMap _ hAc
  have h5 : L '' frontier A = frontier (L '' A) := L.toHomeomorph.image_frontier A
  rw [h4.closure_eq] at h2
  rw [← h5, hfr] at h3
  let E : (EuclideanSpace ℝ (Fin k) × ℝ) ≃ₜ EuclideanSpace ℝ (Fin (k + 1)) := L.toHomeomorph.trans h
  have hE1 : E '' A = closedBall 0 1 := by rw [← h2, image_image]; rfl
  have hE2 : E '' {x | ‖x.1‖ + |x.2| = 1} = sphere 0 1 := by rw [← h3, image_image]; rfl
  refine ⟨fun x hx => le_of_eq hx, ((E.image A).trans (Homeomorph.setCongr hE1)).symm, fun x => ?_⟩
  set y := ((E.image A).trans (Homeomorph.setCongr hE1)).symm x
  have hy : E y = x.1 := congrArg Subtype.val
    (((E.image A).trans (Homeomorph.setCongr hE1)).apply_symm_apply x)
  rw [← mem_sphere_zero_iff_norm, ← hE2, ← hy, E.injective.mem_set_image]

theorem isBallPair_joinHalfSphere (k : ℕ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    IsBallPair (k + 1) (joinHalfSphere (EuclideanSpace ℝ (Fin k)) s)
      (joinEquator (EuclideanSpace ℝ (Fin k))) := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  let u : EuclideanSpace ℝ (Fin k) × ℝ → ℝ := fun x => √((1 - ‖x.1‖) ^ 2 - x.2 ^ 2)
  let f : EuclideanSpace ℝ (Fin k) × ℝ → EuclideanSpace ℝ (Fin k) × ℂ :=
    fun x => (x.1, (x.2 : ℂ) + ((s * u x : ℝ) : ℂ) * Complex.I)
  have hu : Continuous u := by fun_prop
  have hf : Continuous f := continuous_fst.prodMk
    ((Complex.continuous_ofReal.comp continuous_snd).add
      ((Complex.continuous_ofReal.comp (continuous_const.mul hu)).mul continuous_const))
  have hre : ∀ x, (f x).2.re = x.2 := fun x => by simp [f]
  have him : ∀ x, (f x).2.im = s * u x := fun x => by simp [f]
  have hnn : ∀ x : EuclideanSpace ℝ (Fin k) × ℝ, ‖x.1‖ + |x.2| ≤ 1 →
      0 ≤ (1 - ‖x.1‖) ^ 2 - x.2 ^ 2 := fun x hx => by
    have h1 := abs_nonneg x.2
    have h2 := sq_abs x.2
    nlinarith
  have hM : ∀ x : EuclideanSpace ℝ (Fin k) × ℝ, ‖x.1‖ + |x.2| ≤ 1 →
      f x ∈ joinSphere (EuclideanSpace ℝ (Fin k)) := fun x hx => by
    have h1 : ‖(f x).2‖ = 1 - ‖x.1‖ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him, mul_pow, sq s, hs2, one_mul,
        Real.sq_sqrt (hnn x hx), add_sub_cancel, Real.sqrt_sq (by linarith [abs_nonneg x.2])]
    rw [mem_joinSphere, h1]
    exact add_sub_cancel _ _
  refine (isBallPair_sumBall k).image (f := f) hf.continuousOn ⟨?_, ?_, ?_⟩ ?_ ?_
  · intro x hx
    refine ⟨hM x hx, ?_⟩
    rw [him, ← mul_assoc, hs2, one_mul]
    exact Real.sqrt_nonneg _
  · intro x _ y _ h
    refine Prod.ext (congrArg Prod.fst h :) ?_
    rw [← hre x, ← hre y, h]
  · rintro ⟨p, w⟩ ⟨h1, h2⟩
    rw [mem_joinSphere] at h1
    dsimp only at h1 h2
    have h3 : (1 - ‖p‖) ^ 2 - w.re ^ 2 = (s * w.im) ^ 2 := by
      have h4 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity)]
      rw [mul_pow, sq s, hs2, one_mul, show 1 - ‖p‖ = ‖w‖ by linarith, h4]
      ring
    refine ⟨(p, w.re), ?_, ?_⟩
    · change ‖p‖ + |w.re| ≤ 1
      linarith [Complex.abs_re_le_norm w]
    · refine Prod.ext rfl (Complex.ext (hre _) ?_)
      rw [him]
      change s * √((1 - ‖p‖) ^ 2 - w.re ^ 2) = w.im
      rw [h3, Real.sqrt_sq h2, ← mul_assoc, hs2, one_mul]
  · intro x hx
    have h1 := hnn x hx
    have hx1 : ‖x.1‖ + |x.2| ≤ 1 := hx
    constructor
    · rintro ⟨-, h⟩
      rw [him, mul_eq_zero, or_iff_right hs0] at h
      have h2 : (1 - ‖x.1‖) ^ 2 - x.2 ^ 2 = 0 := (Real.sqrt_eq_zero h1).1 h
      have h3 : |1 - ‖x.1‖| = |x.2| := (sq_eq_sq_iff_abs_eq_abs _ _).1 (by linarith)
      rw [abs_of_nonneg (by linarith [abs_nonneg x.2])] at h3
      change ‖x.1‖ + |x.2| = 1
      linarith
    · intro h
      refine ⟨hM x hx, ?_⟩
      have h3 : ‖x.1‖ + |x.2| = 1 := h
      have h2 : 1 - ‖x.1‖ = |x.2| := by linarith
      rw [him]
      change s * √((1 - ‖x.1‖) ^ 2 - x.2 ^ 2) = 0
      rw [h2, sq_abs, sub_self, Real.sqrt_zero, mul_zero]
  · rintro z ⟨h1, h2⟩
    exact ⟨h1, by rw [h2, mul_zero]⟩

end Model

/-! ### Coordinates that are adapted to one of the two spheres -/

variable {X : Type*} [TopologicalSpace X] [T2Space X]

omit [TopologicalSpace X] [T2Space X] in
private theorem mem_iff_of_bijOn {Y : Type*} {f f₀ : Y → X} {C B : Set Y} {C' B' : Set X}
    (hf : BijOn f C C') (h₀ : BijOn f₀ B B') (h : EqOn f f₀ B) (hB : B ⊆ C) {x : Y} (hx : x ∈ C) :
    f x ∈ B' ↔ x ∈ B := by
  constructor
  · intro h1
    obtain ⟨y, hy, hyx⟩ := h₀.surjOn h1
    rw [← h hy] at hyx
    exact hf.injOn (hB hy) hx hyx ▸ hy
  · exact fun h1 => h h1 ▸ h₀.mapsTo h1

/-- **Adapted coordinates.** Let `B₁`, `B₂` be balls of dimension `k + 1` that intersect in their
common boundary `A₁ ∪ A₂`, where `A₁`, `A₂` are balls of dimension `k` that intersect in their
common boundary `c`. A homeomorphism of the axis of `joinSphere` with `c` extends to a homeomorphism
of `joinSphere` with `B₁ ∪ B₂` that respects the half-disks and the half-spheres. -/
theorem exists_adapted_homeomorph {k : ℕ} {c A₁ A₂ B₁ B₂ : Set X} (hA₁ : IsBallPair k A₁ c)
    (hA₂ : IsBallPair k A₂ c) (hA : A₁ ∩ A₂ = c) (hB₁ : IsBallPair (k + 1) B₁ (A₁ ∪ A₂))
    (hB₂ : IsBallPair (k + 1) B₂ (A₁ ∪ A₂)) (hB : B₁ ∩ B₂ = A₁ ∪ A₂)
    {f₀ : EuclideanSpace ℝ (Fin k) × ℂ → X} (hf₀ : ContinuousOn f₀ (joinAxis _))
    (hb₀ : BijOn f₀ (joinAxis _) c) :
    ∃ f : EuclideanSpace ℝ (Fin k) × ℂ → X, ContinuousOn f (joinSphere _) ∧
      BijOn f (joinSphere _) (B₁ ∪ B₂) ∧ EqOn f f₀ (joinAxis _) ∧
      BijOn f (joinHalfDisk _ 1) A₁ ∧ BijOn f (joinHalfDisk _ (-1)) A₂ ∧
      BijOn f (joinHalfSphere _ 1) B₁ ∧ BijOn f (joinHalfSphere _ (-1)) B₂ := by
  have d₁ := isBallPair_joinHalfDisk k (Or.inl (rfl : (1 : ℝ) = 1))
  have d₂ := isBallPair_joinHalfDisk k (Or.inr (rfl : (-1 : ℝ) = -1))
  have s₁ := isBallPair_joinHalfSphere k (Or.inl (rfl : (1 : ℝ) = 1))
  have s₂ := isBallPair_joinHalfSphere k (Or.inr (rfl : (-1 : ℝ) = -1))
  -- the two half-disks
  obtain ⟨f₁, hf₁, hb₁, he₁⟩ := d₁.exists_extension hA₁ hf₀ hb₀
  obtain ⟨f₂, hf₂, hb₂, he₂⟩ := d₂.exists_extension hA₂ hf₀ hb₀
  obtain ⟨f₃, hf₃, hb₃, he₃₁, he₃₂⟩ := exists_union d₁.isCompact.isClosed d₂.isCompact.isClosed
    hf₁ hf₂ hb₁ hb₂ (by
      rw [joinHalfDisk_inter]
      exact he₁.trans he₂.symm) (fun x hx hx' => by
      have h1 : f₁ x ∈ c := hA ▸ ⟨hb₁.mapsTo hx, hx'⟩
      exact d₂.subset ((mem_iff_of_bijOn hb₁ hb₀ he₁ d₁.subset hx).1 h1))
  rw [joinHalfDisk_union] at hf₃ hb₃
  -- the two half-spheres
  have hD₁ : joinHalfDisk (EuclideanSpace ℝ (Fin k)) 1 ⊆ joinEquator _ :=
    fun _ hz => ⟨hz.1, hz.2.1⟩
  have hD₂ : joinHalfDisk (EuclideanSpace ℝ (Fin k)) (-1) ⊆ joinEquator _ :=
    fun _ hz => ⟨hz.1, hz.2.1⟩
  obtain ⟨g₁, hg₁, hc₁, hu₁⟩ := s₁.exists_extension hB₁ hf₃ hb₃
  obtain ⟨g₂, hg₂, hc₂, hu₂⟩ := s₂.exists_extension hB₂ hf₃ hb₃
  obtain ⟨f, hf, hbf, he₁', he₂'⟩ := exists_union s₁.isCompact.isClosed s₂.isCompact.isClosed
    hg₁ hg₂ hc₁ hc₂ (by
      rw [joinHalfSphere_inter]
      exact hu₁.trans hu₂.symm) (fun x hx hx' => by
      have h1 : g₁ x ∈ A₁ ∪ A₂ := hB ▸ ⟨hc₁.mapsTo hx, hx'⟩
      exact s₂.subset ((mem_iff_of_bijOn hc₁ hb₃ hu₁ s₁.subset hx).1 h1))
  rw [joinHalfSphere_union] at hf hbf
  have hE : EqOn f f₃ (joinEquator _) := fun x hx => (he₁' (s₁.subset hx)).trans (hu₁ hx)
  have h₁ : EqOn f f₁ (joinHalfDisk _ 1) := (hE.mono hD₁).trans he₃₁
  have h₂ : EqOn f f₂ (joinHalfDisk _ (-1)) := (hE.mono hD₂).trans he₃₂
  have h₀ : EqOn f f₀ (joinAxis _) := (h₁.mono d₁.subset).trans he₁
  exact ⟨f, hf, hbf, h₀, h₁.bijOn_iff.2 hb₁, h₂.bijOn_iff.2 hb₂,
    he₁'.bijOn_iff.2 hc₁, he₂'.bijOn_iff.2 hc₂⟩

/-- **The quadrant theorem.** Let a space be the union of two balls `S₁`, `S₂` of dimension `k + 1`
that intersect in their common boundary `S`, and also the union of two balls `T₁`, `T₂` of dimension
`k + 1` that intersect in their common boundary `T`. If `S ∩ T₁`, `S ∩ T₂`, `T ∩ S₁` and `T ∩ S₂`
are balls of dimension `k` with the boundary `S ∩ T`, then `S₁ ∩ T₁` is homeomorphic to a ball of
dimension `k + 1`. -/
theorem nonempty_homeomorph_inter_of_isBallPair {k : ℕ} {S T S₁ S₂ T₁ T₂ : Set X}
    (hS₁ : IsBallPair (k + 1) S₁ S) (hS₂ : IsBallPair (k + 1) S₂ S) (hS : S₁ ∩ S₂ = S)
    (hT₁ : IsBallPair (k + 1) T₁ T) (hT₂ : IsBallPair (k + 1) T₂ T) (hT : T₁ ∩ T₂ = T)
    (hST : S₁ ∪ S₂ = T₁ ∪ T₂) (h₁ : IsBallPair k (S ∩ T₁) (S ∩ T))
    (h₂ : IsBallPair k (S ∩ T₂) (S ∩ T))
    (h₃ : IsBallPair k (T ∩ S₁) (S ∩ T)) (h₄ : IsBallPair k (T ∩ S₂) (S ∩ T)) :
    Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ≃ₜ (S₁ ∩ T₁ : Set X)) := by
  have hSs : S ⊆ T₁ ∪ T₂ := fun x hx => hST ▸ Or.inl (hS₁.subset hx)
  have hTs : T ⊆ S₁ ∪ S₂ := fun x hx => hST ▸ Or.inl (hT₁.subset hx)
  have hSu : S ∩ T₁ ∪ S ∩ T₂ = S := by
    rw [← inter_union_distrib_left]; exact inter_eq_left.2 hSs
  have hTu : T ∩ S₁ ∪ T ∩ S₂ = T := by
    rw [← inter_union_distrib_left]; exact inter_eq_left.2 hTs
  -- a homeomorphism of the axis
  obtain ⟨f₀, hf₀, hb₀⟩ : ∃ f₀ : EuclideanSpace ℝ (Fin k) × ℂ → X,
      ContinuousOn f₀ (joinAxis _) ∧ BijOn f₀ (joinAxis _) (S ∩ T) := by
    obtain ⟨-, e, -⟩ := (isBallPair_joinHalfDisk k (Or.inl (rfl : (1 : ℝ) = 1))).exists_boundary
    obtain ⟨-, e', -⟩ := h₁.exists_boundary
    rcases (S ∩ T).eq_empty_or_nonempty with h | h
    · have h1 : joinAxis (EuclideanSpace ℝ (Fin k)) = ∅ :=
        eq_empty_of_forall_notMem fun x hx => h.subset (e' (e.symm ⟨x, hx⟩)).2
      obtain ⟨x, -⟩ := hS₁.nonempty
      rw [h, h1]
      exact ⟨fun _ => x, continuousOn_empty _, bijOn_empty _⟩
    · obtain ⟨f₀, h1, h2, -⟩ := exists_bijOn_of_homeomorph (e.symm.trans e') h
      exact ⟨f₀, h1, h2⟩
  -- coordinates that are adapted to `T` and to `S`
  obtain ⟨f, hf, hfb, hf0, hf1, hf2, hf3, hf4⟩ := exists_adapted_homeomorph h₃ h₄
    (by rw [← inter_inter_distrib_left, hS, inter_comm]) (hTu.symm ▸ hT₁) (hTu.symm ▸ hT₂)
    (hTu.symm ▸ hT) hf₀ hb₀
  obtain ⟨g, hg, hgb, hg0, hg1, hg2, hg3, hg4⟩ := exists_adapted_homeomorph h₁ h₂
    (by rw [← inter_inter_distrib_left, hT]) (hSu.symm ▸ hS₂) (hSu.symm ▸ hS₁)
    (by rw [hSu, inter_comm, hS]) hf₀ hb₀
  rw [union_comm S₂, hST] at hgb
  obtain ⟨ef, hef⟩ := exists_homeomorph_of_bijOn isCompact_joinSphere hf hfb
  obtain ⟨eg, heg⟩ := exists_homeomorph_of_bijOn isCompact_joinSphere hg hgb
  obtain ⟨z₀, hz₀⟩ : (joinSphere (EuclideanSpace ℝ (Fin k))).Nonempty :=
    joinHalfSphere_union (Q := EuclideanSpace ℝ (Fin k)) ▸
      (isBallPair_joinHalfSphere k (Or.inl (rfl : (1 : ℝ) = 1))).nonempty.inl
  obtain ⟨H, hH, hHb, hHe⟩ := exists_bijOn_of_homeomorph (eg.trans ef.symm) ⟨z₀, hz₀⟩
  have hfH : ∀ z ∈ joinSphere (EuclideanSpace ℝ (Fin k)), f (H z) = g z := fun z hz => by
    rw [hHe ⟨z, hz⟩, ← hef, Homeomorph.trans_apply, ef.apply_symm_apply, heg]
  -- the coordinates of points in the balls
  have hm : ∀ {u : EuclideanSpace ℝ (Fin k) × ℂ → X} {U : Set (EuclideanSpace ℝ (Fin k) × ℂ)}
      {B : Set X}, BijOn u (joinSphere _) (T₁ ∪ T₂) → BijOn u U B → U ⊆ joinSphere _ →
      ∀ z ∈ joinSphere (EuclideanSpace ℝ (Fin k)), u z ∈ B ↔ z ∈ U :=
    fun h h' hU z hz => mem_iff_of_bijOn h h' (fun _ _ => rfl) hU hz
  have f3 := hm hfb hf3 fun z hz => hz.1
  have f4 := hm hfb hf4 fun z hz => hz.1
  have f1 := hm hfb hf1 fun z hz => hz.1
  have f2 := hm hfb hf2 fun z hz => hz.1
  have g1 := hm hgb hg1 fun z hz => hz.1
  have g2 := hm hgb hg2 fun z hz => hz.1
  have g3 := hm hgb hg3 fun z hz => hz.1
  have g4 := hm hgb hg4 fun z hz => hz.1
  obtain ⟨e⟩ := nonempty_homeomorph_quadrant hH hHb
    (fun z hz h => hfb.injOn (hHb.mapsTo hz) hz (by
      rw [hfH z hz, hg0 ⟨hz, h⟩, hf0 ⟨hz, h⟩]))
    (fun z hz h h' => by
      have h1 := hg1.mapsTo (⟨hz, h, by linarith⟩ : z ∈ joinHalfDisk _ 1)
      by_contra! h2
      have h3 := (f4 _ (hHb.mapsTo hz)).2 ⟨hHb.mapsTo hz, by linarith⟩
      rw [hfH z hz] at h3
      have h4 := ((g2 z hz).1 ⟨h1.1, h3⟩).2.2
      linarith)
    (fun z hz h h' => by
      have h1 := hg2.mapsTo (⟨hz, h, by linarith⟩ : z ∈ joinHalfDisk _ (-1))
      by_contra! h2
      have h3 := (f3 _ (hHb.mapsTo hz)).2 ⟨hHb.mapsTo hz, by linarith⟩
      rw [hfH z hz] at h3
      have h4 := ((g1 z hz).1 ⟨h1.1, h3⟩).2.2
      linarith)
    (fun z hz h h' => by
      by_contra! h2
      have h3 := (f1 _ (hHb.mapsTo hz)).2 ⟨hHb.mapsTo hz, h', by linarith⟩
      rw [hfH z hz] at h3
      have h4 := ((g4 z hz).1 h3.2).2
      linarith)
    (fun z hz h h' => by
      by_contra! h2
      have h3 := (f2 _ (hHb.mapsTo hz)).2 ⟨hHb.mapsTo hz, h', by linarith⟩
      rw [hfH z hz] at h3
      have h4 := ((g3 z hz).1 h3.2).2
      linarith) (n := k + 1) (by simp)
  have hK := isCompact_iff_compactSpace.2 e.compactSpace
  have hbij : BijOn f {z ∈ joinSphere (EuclideanSpace ℝ (Fin k)) | 0 ≤ z.2.im ∧
      ∃ y ∈ joinSphere (EuclideanSpace ℝ (Fin k)), y.2.im ≤ 0 ∧ H y = z} (S₁ ∩ T₁) := by
    refine ⟨?_, hfb.injOn.mono fun z hz => hz.1, ?_⟩
    · rintro z ⟨hz, h1, y, hy, h2, rfl⟩
      refine ⟨?_, (f3 _ hz).2 ⟨hz, by linarith⟩⟩
      rw [hfH y hy]
      exact (g4 y hy).2 ⟨hy, by linarith⟩
    · rintro x ⟨hx1, hx2⟩
      obtain ⟨y, hy, rfl⟩ := hgb.surjOn (Or.inl hx2 : x ∈ T₁ ∪ T₂)
      have h1 := ((g4 y hy).1 hx1).2
      rw [← hfH y hy] at hx2 ⊢
      have h2 := ((f3 _ (hHb.mapsTo hy)).1 hx2).2
      exact ⟨H y, ⟨hHb.mapsTo hy, by linarith, y, hy, by linarith, rfl⟩, rfl⟩
  exact ⟨e.trans (exists_homeomorph_of_bijOn hK (hf.mono fun z hz => hz.1) hbij).choose⟩

end TopComb.PseudosphereArrangements
