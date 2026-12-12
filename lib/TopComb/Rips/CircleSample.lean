module

public import TopComb.Rips.Basic
public import TopComb.Nerve.Circular.Clique
public import TopComb.Nerve.Stable
public import TopComb.Index.Conn
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Evenly spaced samples of the circle

* `TopComb.Rips.circlePoint t`: the point `(cos t, sin t)` of the unit circle `S 1`;
  `TopComb.Rips.angle_circlePoint`: the angle between two such points;
  `TopComb.Rips.circlePoint_surjective`: every point of `S 1` is of this form.
* `TopComb.Rips.circleSample N`: the `N` points `TopComb.Rips.samplePoint N t` at the angles
  `2πt/N`, closed under the antipodal map for even `N` (`TopComb.Rips.neg_mem_circleSample`).
* `TopComb.Rips.angle_samplePoint`: two sample points at cyclic distance `d` span the angle
  `2πd/N`.
* `TopComb.Rips.vr_circleSample_eq_map`: for `2πj/N ≤ r < 2π(j+1)/N`, the Vietoris–Rips complex
  of the sample at scale `r` (geodesic metric of circumference `2π`, edges at distance `≤ r`) is
  the clique complex `N̄(N, j)` of arXiv:1410.4336, relabeled along
  `TopComb.Rips.circleSampleEquiv N` (equation (3) of arXiv:1410.4336, there for circumference
  `1`).
* `TopComb.Rips.connectedBelow_vr_circleSample`: in the odd regime of Theorem 8.2 of
  arXiv:1410.4336 this Rips complex is a `(2l+1)`-sphere up to homotopy, hence `2l`-connected.
-/

@[expose] public section

noncomputable section

open Real AbstractSimplicialComplex ContinuousMap

namespace TopComb.Rips

open Examples

/-- The point at angle `t` of the unit circle. -/
def circlePoint (t : ℝ) : S 1 :=
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![cos t, sin t]
  ⟨v, mem_sphere_zero_iff_norm.mpr (by
    have hs := EuclideanSpace.real_norm_sq_eq v
    simp [v, Fin.sum_univ_two] at hs
    exact hs.resolve_right (by change ‖v‖ ≠ -1; linarith [norm_nonneg v]))⟩

/-- Every point of the unit circle is `circlePoint t` for some angle `t`. -/
theorem circlePoint_surjective : Function.Surjective circlePoint := by
  intro x
  let z : ℂ := ⟨x.val 0,x.val 1⟩
  have hz : ‖z‖ = 1 := by
    have hu := EuclideanSpace.real_norm_sq_eq x.val
    change ‖x.val‖ ^ 2 = ∑ i : Fin 2, x.val i ^ 2 at hu
    rw [unit] at hu
    simp only [Fin.sum_univ_two, one_pow] at hu
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    change x.val 0 * x.val 0 + x.val 1 * x.val 1 = 1 ^ 2
    nlinarith
  have hc := Complex.norm_mul_cos_arg z
  have hs := Complex.norm_mul_sin_arg z
  rw [hz,one_mul] at hc hs
  refine ⟨z.arg, Subtype.ext ?_⟩
  ext i
  fin_cases i
  · exact hc
  · exact hs

theorem inner_circlePoint (s t : ℝ) :
    inner ℝ (circlePoint s).val (circlePoint t).val = cos (s - t) := by
  simp [circlePoint, PiLp.inner_apply, Fin.sum_univ_two, cos_sub]
  ring

theorem angle_circlePoint_eq_arccos (s t : ℝ) :
    θ (circlePoint s) (circlePoint t) = arccos (cos (s - t)) := by
  rw [angle_formula, inner_circlePoint]

/-- Geodesic length along a circular arc of at most a half turn. -/
theorem angle_circlePoint {s t : ℝ} (hst : s ≤ t) (hπ : t - s ≤ π) :
    θ (circlePoint s) (circlePoint t) = t - s := by
  rw [angle_circlePoint_eq_arccos, ← cos_neg, neg_sub, arccos_cos (sub_nonneg.mpr hst) hπ]

theorem circlePoint_add_pi (t : ℝ) : circlePoint (t + π) = -circlePoint t := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [circlePoint, cos_add_pi, sin_add_pi]

theorem circlePoint_sub_two_pi (t : ℝ) : circlePoint (t - 2 * π) = circlePoint t := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [circlePoint, cos_sub_two_pi, sin_sub_two_pi]

/-- The `t`-th of `N` evenly spaced points of the circle, at the angle `2πt/N`. -/
def samplePoint (N : ℕ) (t : Fin N) : S 1 :=
  circlePoint (2 * π * t.val / N)

/-- `N` evenly spaced points of the circle. -/
def circleSample (N : ℕ) : Finset (S 1) :=
  Finset.univ.image (samplePoint N)

theorem samplePoint_mem_circleSample (N : ℕ) (t : Fin N) : samplePoint N t ∈ circleSample N :=
  Finset.mem_image_of_mem _ (Finset.mem_univ t)

theorem val_sub_add_val_sub {N : ℕ} {s t : Fin N} (h : s ≠ t) :
    (s - t).val + (t - s).val = N := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [Fin.coe_sub_iff_lt.2 h, Fin.sub_val_of_le h.le]
    have := Fin.lt_def.1 h
    omega
  · rw [Fin.coe_sub_iff_lt.2 h, Fin.sub_val_of_le h.le]
    have := Fin.lt_def.1 h
    omega

/-- Two sample points at cyclic distance `d` span the angle `2πd/N`. -/
theorem angle_samplePoint {N : ℕ} [NeZero N] (s t : Fin N) :
    θ (samplePoint N s) (samplePoint N t) = 2 * π * (min (s - t).val (t - s).val : ℕ) / N := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [samplePoint, samplePoint, angle_circlePoint_eq_arccos]
  have hcos : cos (2 * π * s.val / N - 2 * π * t.val / N) = cos (2 * π * (s - t).val / N) := by
    rcases le_or_gt t s with h | h
    · rw [Fin.sub_val_of_le h, Nat.cast_sub (Fin.le_def.1 h)]
      congr 1
      ring
    · rw [Fin.coe_sub_iff_lt.2 h, Nat.cast_sub (by have := t.isLt; omega), Nat.cast_add,
        show 2 * π * ((N : ℝ) + s.val - t.val) / N =
          (2 * π * s.val / N - 2 * π * t.val / N) + 2 * π by field_simp; ring, cos_add_two_pi]
  rw [hcos]
  rcases eq_or_ne s t with rfl | hst
  · simp
  have hsum := val_sub_add_val_sub hst
  rcases le_total (s - t).val (t - s).val with h | h
  · rw [min_eq_left h, arccos_cos (by positivity)]
    rw [div_le_iff₀ hN]
    have : (2 * (s - t).val : ℝ) ≤ N := by exact_mod_cast (by omega : 2 * (s - t).val ≤ N)
    nlinarith [pi_pos]
  · rw [min_eq_right h]
    have he : ((s - t).val : ℝ) = N - (t - s).val := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast hsum
    rw [he, show 2 * π * ((N : ℝ) - (t - s).val) / N = 2 * π - 2 * π * (t - s).val / N by
      field_simp, cos_two_pi_sub, arccos_cos (by positivity)]
    rw [div_le_iff₀ hN]
    have : (2 * (t - s).val : ℝ) ≤ N := by exact_mod_cast (by omega : 2 * (t - s).val ≤ N)
    nlinarith [pi_pos]

theorem samplePoint_injective (N : ℕ) [NeZero N] : Function.Injective (samplePoint N) := by
  intro s t h
  by_contra hst
  have hsum := val_sub_add_val_sub hst
  have h₁ : (s - t).val ≠ 0 := fun h' => hst (sub_eq_zero.1 (Fin.ext h'))
  have h₂ : (t - s).val ≠ 0 := fun h' => hst (sub_eq_zero.1 (Fin.ext h')).symm
  have hθ := angle_samplePoint s t
  rw [h, self] at hθ
  have hpos : (0 : ℝ) < (min (s - t).val (t - s).val : ℕ) := by
    exact_mod_cast Nat.lt_min.2 ⟨Nat.pos_of_ne_zero h₁, Nat.pos_of_ne_zero h₂⟩
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have : 0 < 2 * π * (min (s - t).val (t - s).val : ℕ) / N := by positivity
  linarith

/-- For even `N = 2M`, the antipode of the `t`-th sample point is the `(t + M)`-th. -/
theorem neg_samplePoint {N M : ℕ} (hM : N = M + M) (t : Fin N) :
    -samplePoint N t = samplePoint N (t + ⟨M, by have := t.isLt; omega⟩) := by
  have ht := t.isLt
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hMN : (M : ℝ) = N / 2 := by rw [hM, Nat.cast_add]; ring
  rw [samplePoint, samplePoint, Fin.val_add, ← circlePoint_add_pi]
  rcases lt_or_ge (t.val + M) N with h | h
  · rw [Nat.mod_eq_of_lt h, Nat.cast_add, hMN]
    congr 1
    field_simp
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega), Nat.cast_sub h, Nat.cast_add, hMN,
      ← circlePoint_sub_two_pi]
    congr 1
    field_simp

theorem neg_mem_circleSample {N : ℕ} (hN : Even N) : ∀ x ∈ circleSample N, -x ∈ circleSample N := by
  obtain ⟨M, hM⟩ := hN
  intro x hx
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hx
  rw [neg_samplePoint hM]
  exact samplePoint_mem_circleSample N _

/-- The labeling of the circle sample by `Fin N`. -/
def circleSampleEquiv (N : ℕ) [NeZero N] : Fin N ≃ ↥(circleSample N) :=
  Equiv.ofBijective (fun t => ⟨samplePoint N t, samplePoint_mem_circleSample N t⟩)
    ⟨fun _ _ h => samplePoint_injective N (congrArg Subtype.val h), fun x => by
      obtain ⟨t, -, ht⟩ := Finset.mem_image.1 x.2
      exact ⟨t, Subtype.ext ht⟩⟩

@[simp]
theorem circleSampleEquiv_apply (N : ℕ) [NeZero N] (t : Fin N) :
    (circleSampleEquiv N t).val = samplePoint N t :=
  rfl

/-- Two sample points span an angle at most `r` exactly when their cyclic distance is at most `j`,
for `2πj/N ≤ r < 2π(j+1)/N`. -/
theorem angle_samplePoint_le_iff {N : ℕ} [NeZero N] {j : ℕ} {r : ℝ} (h₁ : 2 * π * j / N ≤ r)
    (h₂ : r < 2 * π * (j + 1) / N) (s t : Fin N) :
    θ (samplePoint N s) (samplePoint N t) ≤ r ↔ (t - s).val ≤ j ∨ (s - t).val ≤ j := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [angle_samplePoint, or_comm, ← min_le_iff]
  constructor
  · intro h
    by_contra hc
    have hc' : ((j + 1 : ℕ) : ℝ) ≤ (min (s - t).val (t - s).val : ℕ) := by
      exact_mod_cast (by omega : j + 1 ≤ min (s - t).val (t - s).val)
    have : 2 * π * (j + 1) / N ≤ 2 * π * (min (s - t).val (t - s).val : ℕ) / N := by
      gcongr
      exact_mod_cast hc'
    linarith
  · intro h
    refine le_trans ?_ h₁
    have h' : ((min (s - t).val (t - s).val : ℕ) : ℝ) ≤ j := by exact_mod_cast h
    gcongr

open scoped Classical in
/-- For `2πj/N ≤ r < 2π(j+1)/N`, the Vietoris–Rips complex at scale `r` of `N` evenly spaced
points of the circle is the clique complex `N̄(N, j)` of arXiv:1410.4336 (equation (3) there). -/
theorem vr_circleSample_eq_map {N : ℕ} [NeZero N] (hN : Even N) {j : ℕ} {r : ℝ} (hr : r < π)
    (h0 : 0 ≤ r) (h₁ : 2 * π * j / N ≤ r) (h₂ : r < 2 * π * (j + 1) / N) :
    (vr (sample (circleSample N) (neg_mem_circleSample hN)) hr h0).toPreAbstractSimplicialComplex =
      (Nerve.Circular.cliquePre N j).map (circleSampleEquiv N) := by
  refine SetLike.ext fun τ => ?_
  rw [Nerve.mem_map_equiv, Nerve.Circular.mem_cliqueComplex, Finset.image_nonempty]
  change (τ.Nonempty ∧ ∀ x ∈ τ, ∀ y ∈ τ, θ x.val y.val ≤ r) ↔ _
  refine and_congr_right fun _ => ?_
  simp only [Finset.forall_mem_image]
  refine forall₂_congr fun x _ => forall₂_congr fun y _ => ?_
  rw [← angle_samplePoint_le_iff h₁ h₂, ← circleSampleEquiv_apply, ← circleSampleEquiv_apply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

open scoped Classical in
/-- If `N̄(N, j)` is homotopy equivalent to `S^{m+1}`, the Vietoris–Rips complex of the circle
sample at a scale `2πj/N ≤ r < 2π(j+1)/N` is `m`-connected. -/
theorem connectedBelow_vr_circleSample_of_homotopyEquiv {N : ℕ} [NeZero N] (hN : Even N) {j m : ℕ}
    {r : ℝ} (hr : r < π) (h0 : 0 ≤ r) (h₁ : 2 * π * j / N ≤ r) (h₂ : r < 2 * π * (j + 1) / N)
    (h : Nonempty (Realization (Nerve.Circular.cliqueComplex N j) ≃ₕ Sphere (m + 1))) :
    ConnectedCover.ConnectedBelow
      (Realization (vr (sample (circleSample N) (neg_mem_circleSample hN)) hr h0)) (m + 1) := by
  obtain ⟨e⟩ := h
  let f : Realization (vr (sample (circleSample N) (neg_mem_circleSample hN)) hr h0) ≃ₜ
      Realization (Nerve.Circular.cliqueComplex N j) :=
    (Nerve.realizationHomeomorph _).trans
      ((Nerve.congrHomeomorph (vr_circleSample_eq_map hN hr h0 h₁ h₂)).trans
        ((Nerve.relabelHomeomorph _ (circleSampleEquiv N).toEmbedding).symm.trans
          (Nerve.realizationHomeomorph _).symm))
  exact (ConnGE.of_homotopyEquiv (f.toHomotopyEquiv.trans e)
    (ConnectedCover.sphere_connectivity m).connGE).connectedBelow (by omega)

open scoped Classical in
/-- For even `N`, `2πj/N ≤ r < 2π(j+1)/N` and `l/(2l+1) < j/N < (l+1)/(2l+3)`, the
Vietoris–Rips complex at scale `r` of `N` evenly spaced points of the circle is homotopy
equivalent to `S^{2l+1}` (Theorem 8.2 of arXiv:1410.4336 with `vr_circleSample_eq_map`), hence
`2l`-connected. This is the finite form of Theorem 8 of arXiv:1907.06276 used for its
Theorems 1 and 2. -/
theorem connectedBelow_vr_circleSample {N : ℕ} [NeZero N] (hN : Even N) {j : ℕ} (l : ℕ)
    (hl₁ : l * N < j * (2 * l + 1)) (hl₂ : j * (2 * l + 3) < (l + 1) * N) {r : ℝ} (hr : r < π)
    (h0 : 0 ≤ r) (h₁ : 2 * π * j / N ≤ r) (h₂ : r < 2 * π * (j + 1) / N) :
    ConnectedCover.ConnectedBelow
      (Realization (vr (sample (circleSample N) (neg_mem_circleSample hN)) hr h0)) (2 * l + 1) :=
  connectedBelow_vr_circleSample_of_homotopyEquiv hN hr h0 h₁ h₂
    (Nerve.Circular.nonempty_homotopyEquiv_cliqueComplex_odd (by nlinarith) l hl₁ hl₂)

end TopComb.Rips
