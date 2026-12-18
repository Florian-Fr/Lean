module

public import TopComb.Manifold.StrongWhitney.KinkGlue
public import TopComb.Manifold.StrongWhitney.DimLE
public import TopComb.PLTop.Whitney.GlobalMove
public import TopComb.PLTop.PLKit.BlockDet

@[expose] public section

/-!
# Whitney pairs in chart form

2107.09816, Theorem 1.7(b), track S3: the pairing of the double points of a self-transverse
immersion `f : M → ℝ^{2p}`, `p ≥ 3`, by Whitney arcs that are disjoint chords in one chart
(`StrongWhitney.IsWhitneyPaired`, `PLTop`-free) gives Whitney pairs in chart form
(`WhitneyChartPair.IsFor`, `PLTop/Whitney/GlobalMove.lean`), with pairwise disjoint chart cubes
and pairwise disjoint cones, which is the input of `exists_injective_of_whitneyChartPairs`.

* The chart cubes are thin affine boxes around the chords (`exists_box`), read through the chart:
  the box of `[a, c]` is `u ↦ a + Λ (u - u_X)`, with `u_X ↦ a`, `u_Y ↦ c`, inside a thickening of
  the chord that misses the other chords and stays in the chart.
* The signs: the linear part `Λ` of a box is the same at both ends, so the relation
  `[Df(c) | Df(d)] = [Df(a) | Df(b)] ∘ S`, `det S < 0`, of the pairing gives opposite
  2-intersection signs (`sign₂_eq_neg_of_coprod`).
* The apices: the apices `c` from which the cone over a Whitney circle `C` meets a set `A` off
  `C` form a set of dimension at most `dim A + dim C + 1` (`smoothDimLE_badApex`), so a generic
  apex works when `p + 2 < 2p` (the cone meets `f(M)` only in the circle) and `2 + 2 < 2p` (the
  cones are pairwise disjoint); the apices are chosen one at a time (`exists_apices`).

Main result: `exists_whitneyChartPairs`.
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace TopComb

/-- The splitting `ℝ^d ≅ ℝ^p × ℝ^q` of the columns of `sign₂`. -/
def blkSplit {p q d : ℕ} (h : p + q = d) : (Fin d → ℝ) ≃ₗ[ℝ] (Fin p → ℝ) × (Fin q → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (blkEquiv h).symm).trans
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ)

theorem toLin'_blk {p q d : ℕ} (h : p + q = d) (A : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ)
    (B : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ) :
    Matrix.toLin' (blk h (LinearMap.toMatrix' A) (LinearMap.toMatrix' B)) =
      A.coprod B ∘ₗ (blkSplit h : (Fin d → ℝ) →ₗ[ℝ] (Fin p → ℝ) × (Fin q → ℝ)) := by
  refine LinearMap.ext fun v => ?_
  have hv : Sum.elim (fun i => v ((blkEquiv h).symm (Sum.inl i)))
      (fun j => v ((blkEquiv h).symm (Sum.inr j))) ∘ blkEquiv h = v := by
    ext k
    simp only [comp_apply]
    rcases hk : blkEquiv h k with i | j
    · simp only [Sum.elim_inl]; rw [← hk, Equiv.symm_apply_apply]
    · simp only [Sum.elim_inr]; rw [← hk, Equiv.symm_apply_apply]
  have key := blk_mulVec h (LinearMap.toMatrix' A) (LinearMap.toMatrix' B)
    (fun i => v ((blkEquiv h).symm (Sum.inl i))) (fun j => v ((blkEquiv h).symm (Sum.inr j)))
  rw [hv] at key
  rw [Matrix.toLin'_apply, key]
  simp only [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl

/-- **Opposite signs.** If `[A' | B'] = [A | B] ∘ T` with `det T < 0`, the 2-intersection signs
of `(A, B)` and `(A', B')` are opposite. -/
theorem sign₂_eq_neg_of_coprod {p q d : ℕ} (h : p + q = d) {A A' : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ}
    {B B' : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ}
    {T : ((Fin p → ℝ) × (Fin q → ℝ)) →ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))}
    (hT : LinearMap.det T < 0) (hAB : A'.coprod B' = A.coprod B ∘ₗ T) :
    sign₂ A B = -sign₂ A' B' := by
  set J := blkSplit h
  have hdet : (blk h (LinearMap.toMatrix' A') (LinearMap.toMatrix' B')).det =
      (blk h (LinearMap.toMatrix' A) (LinearMap.toMatrix' B)).det * LinearMap.det T := by
    rw [← LinearMap.det_toLin', ← LinearMap.det_toLin', toLin'_blk, toLin'_blk, hAB]
    have : A.coprod B ∘ₗ T ∘ₗ (J : (Fin d → ℝ) →ₗ[ℝ] _) =
        (A.coprod B ∘ₗ (J : (Fin d → ℝ) →ₗ[ℝ] _)) ∘ₗ
          ((J.symm : _ →ₗ[ℝ] (Fin d → ℝ)) ∘ₗ T ∘ₗ (J : (Fin d → ℝ) →ₗ[ℝ] _)) := by
      refine LinearMap.ext fun v => ?_; simp
    rw [LinearMap.comp_assoc, this, LinearMap.det_comp]
    congr 1
    have := LinearMap.det_conj T J.symm
    simpa using this
  rw [sign₂_eq_sign_det h, sign₂_eq_sign_det h, hdet]
  set x := (blk h (LinearMap.toMatrix' A) (LinearMap.toMatrix' B)).det
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [sign_neg hx, sign_pos (mul_pos_of_neg_of_neg hx hT)]; rfl
  · rw [hx, zero_mul, sign_zero]; rfl
  · rw [sign_pos hx, sign_neg (mul_neg_of_pos_of_neg hx hT)]; rfl


namespace StrongWhitney

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

section Box

variable {p : ℕ}

theorem mem_interior_unitCube {u : Fin p → ℝ} (h : ∀ i, 0 < u i ∧ u i < 1) :
    u ∈ interior (unitCube p) := by
  rw [unitCube, ← pi_univ_Icc, interior_pi_set finite_univ]
  intro i _
  simpa using h i

/-- The linear part of the box around a segment: `u ↦ (u_k / (1 - 2ε)) z + ε (u - u_k e_k)`. -/
def boxLin (k : Fin p) (z : Fin p → ℝ) (ε : ℝ) : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ) where
  toFun u := (u k / (1 - 2 * ε)) • z + ε • (u - Pi.single k (u k))
  map_add' u v := by
    simp only [Pi.add_apply, add_div, add_smul, Pi.single_add]
    module
  map_smul' c u := by
    ext j
    by_cases hj : j = k
    · subst hj; simp; ring
    · simp [hj]; ring

theorem boxLin_apply (k : Fin p) (z : Fin p → ℝ) (ε : ℝ) (u : Fin p → ℝ) :
    boxLin k z ε u = (u k / (1 - 2 * ε)) • z + ε • (u - Pi.single k (u k)) := rfl

theorem boxLin_injective {k : Fin p} {z : Fin p → ℝ} {ε : ℝ} (hz : z k ≠ 0) (hε : ε ≠ 0)
    (hs : 1 - 2 * ε ≠ 0) : Injective (boxLin k z ε) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  rw [boxLin_apply] at hu
  have hk : u k = 0 := by
    have := congrFun hu k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, sub_self,
      smul_eq_mul, mul_zero, add_zero, Pi.zero_apply, mul_eq_zero, div_eq_zero_iff] at this
    tauto
  rw [hk, zero_div, zero_smul, zero_add, Pi.single_zero, sub_zero] at hu
  exact (smul_eq_zero.1 hu).resolve_left hε

/-- **A thin box around a segment.** For `a ≠ c` in `ℝ^p` and `r > 0` there are a linear
isomorphism `Λ` and interior points `u_X, u_Y` of `I^p` such that `u ↦ a + Λ (u - u_X)` maps
`u_Y` to `c` and `I^p` into the `r`-thickening of `[a, c]`. -/
theorem exists_box {a c : E p} (hac : a ≠ c) {r : ℝ} (hr : 0 < r) :
    ∃ (Λ : (Fin p → ℝ) ≃L[ℝ] E p) (uX uY : Fin p → ℝ), uX ∈ interior (unitCube p) ∧
      uY ∈ interior (unitCube p) ∧ a + Λ (uY - uX) = c ∧
      ∀ u ∈ unitCube p, a + Λ (u - uX) ∈ thickening r (segment ℝ a c) := by
  classical
  set e := EuclideanSpace.equiv (Fin p) ℝ
  set z : Fin p → ℝ := e (c - a) with hzdef
  have hz0 : z ≠ 0 := fun h0 =>
    hac (sub_eq_zero.1 (e.injective (by rw [← hzdef, h0, map_zero]))).symm
  obtain ⟨k, hk⟩ : ∃ k, z k ≠ 0 := by simpa using Function.ne_iff.1 hz0
  set K := ‖(e.symm : (Fin p → ℝ) →L[ℝ] E p)‖
  set R := 2 * ‖c - a‖ + K + 1
  have hR : 0 < R := by positivity
  set ε := min (1 / 4) (r / (2 * R))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε4 : ε ≤ 1 / 4 := min_le_left _ _
  have hεR : ε * R ≤ r / 2 := by
    have := min_le_right (1 / 4 : ℝ) (r / (2 * R))
    calc ε * R ≤ r / (2 * R) * R := by gcongr
      _ = r / 2 := by field_simp
  set s := 1 - 2 * ε
  have hs : 1 / 2 ≤ s := by linarith
  have hinj := boxLin_injective hk hε.ne' (by linarith : s ≠ 0)
  set Λ : (Fin p → ℝ) ≃L[ℝ] E p :=
    (LinearEquiv.ofInjectiveEndo (boxLin k z ε) hinj).toContinuousLinearEquiv.trans e.symm
  have hΛ : ∀ v, Λ v = e.symm (boxLin k z ε v) := fun v => rfl
  refine ⟨Λ, update (fun _ => 1 / 2) k ε, update (fun _ => 1 / 2) k (1 - ε), ?_, ?_, ?_, ?_⟩
  · refine mem_interior_unitCube fun j => ?_
    by_cases hj : j = k
    · subst hj; simp only [update_self]; constructor <;> linarith
    · simp only [update_of_ne hj]; norm_num
  · refine mem_interior_unitCube fun j => ?_
    by_cases hj : j = k
    · subst hj; simp only [update_self]; constructor <;> linarith
    · simp only [update_of_ne hj]; norm_num
  · have h1 : update (fun _ => (1 : ℝ) / 2) k (1 - ε) - update (fun _ => 1 / 2) k ε =
        Pi.single k s := by
      ext j
      by_cases hj : j = k
      · subst hj; simp [s]; ring
      · simp [hj]
    rw [h1, hΛ, boxLin_apply, Pi.single_eq_same, div_self (by linarith : s ≠ 0), one_smul,
      sub_self, smul_zero, add_zero, hzdef, ContinuousLinearEquiv.symm_apply_apply]
    abel
  · intro u hu
    set uX := update (fun _ => (1 : ℝ) / 2) k ε
    set v := u - uX
    set w := v - Pi.single k (v k)
    set l := v k / s
    have hu0 : 0 ≤ u k := hu.1 k
    have hu1 : u k ≤ 1 := hu.2 k
    have hvk : v k = u k - ε := by simp [v, uX]
    have hls : l * s = u k - ε := by
      rw [div_mul_cancel₀ _ (by linarith : s ≠ 0), hvk]
    have hl1 : -(2 * ε) ≤ l := by nlinarith
    have hl2 : l ≤ 1 + 2 * ε := by nlinarith
    have hw : ‖w‖ ≤ 1 / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_
      by_cases hj : j = k
      · subst hj; simp [w]
      · have hj0 := hu.1 j
        have hj1 := hu.2 j
        simp only [w, v, uX, Pi.sub_apply, Pi.single_apply, hj, ↓reduceIte, sub_zero,
          update_of_ne hj, Real.norm_eq_abs, abs_le]
        simp only [Pi.zero_apply, Pi.one_apply] at hj0 hj1
        constructor <;> linarith
    set l' := max 0 (min 1 l)
    have hl' : l' ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hll : |l - l'| ≤ 2 * ε := by
      rw [abs_le]
      rcases le_total l 0 with h0 | h0
      · have : l' = 0 := by simp [l', min_eq_right (h0.trans zero_le_one), h0]
        rw [this]; constructor <;> linarith
      rcases le_total l 1 with h1 | h1
      · have : l' = l := by simp [l', min_eq_right h1, h0]
        rw [this]; constructor <;> linarith
      · have : l' = 1 := by simp [l', min_eq_left h1]
        rw [this]; constructor <;> linarith
    refine mem_thickening_iff.2 ⟨a + l' • (c - a), ?_, ?_⟩
    · rw [segment_eq_image']
      exact ⟨l', hl', rfl⟩
    · have hΛv : Λ v = l • (c - a) + ε • e.symm w := by
        rw [hΛ, boxLin_apply, map_add, map_smul, map_smul, hzdef,
          ContinuousLinearEquiv.symm_apply_apply]
      rw [dist_eq_norm, hΛv]
      have heq : a + (l • (c - a) + ε • e.symm w) - (a + l' • (c - a)) =
          (l - l') • (c - a) + ε • e.symm w := by
        rw [sub_smul]; abel
      rw [heq]
      have hK : ‖e.symm w‖ ≤ K * (1 / 2) := by
        calc ‖e.symm w‖ ≤ K * ‖w‖ := (e.symm : (Fin p → ℝ) →L[ℝ] E p).le_opNorm w
          _ ≤ K * (1 / 2) := by gcongr
      have hK0 : 0 ≤ K := norm_nonneg _
      calc ‖(l - l') • (c - a) + ε • e.symm w‖
          ≤ ‖(l - l') • (c - a)‖ + ‖ε • e.symm w‖ := norm_add_le _ _
        _ = |l - l'| * ‖c - a‖ + ε * ‖e.symm w‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε]
        _ ≤ 2 * ε * ‖c - a‖ + ε * (K * (1 / 2)) := by gcongr
        _ < ε * R := by
          have : 0 < ε := hε
          simp only [R]; nlinarith [norm_nonneg (c - a)]
        _ ≤ r / 2 := hεR
        _ < r := by linarith

end Box

section Apex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The apices `c` from which a segment `[c, z]`, `z ∈ C`, meets `A` before its end `z`. -/
def badApex (A C : Set V) : Set V :=
  {c | ∃ w ∈ A, ∃ z ∈ C, ∃ t ∈ Ico (0 : ℝ) 1, w = AffineMap.lineMap c z t}

/-- From an apex off `badApex A C`, the cone over `C` meets `A` only in `A ∩ C`. -/
theorem coneOver_inter_subset {A B C : Set V} {c : V} (hc : c ∉ badApex A C)
    (hAC : A ∩ C ⊆ B) : coneOver c C ∩ A ⊆ B := by
  rintro w ⟨⟨z, hz, t, ht, rfl⟩, hw⟩
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [AffineMap.lineMap_apply_one] at hw ⊢
    exact hAC ⟨hw, hz⟩
  · exact absurd ⟨_, hw, z, hz, t, ⟨ht.1, ht1⟩, rfl⟩ hc

/-- **Bad apices have small dimension**: at most `dim A + dim C + 1`. -/
theorem smoothDimLE_badApex {A C : Set V} {α β : ℕ} (hA : SmoothDimLE A α)
    (hC : SmoothDimLE C β) : SmoothDimLE (badApex A C) (α + (β + 1)) := by
  have hI : SmoothDimLE (Iio (1 : ℝ)) 1 := smoothDimLE_of_finrank_le (by simp) _
  have hP := hA.prod (hC.prod hI)
  set Φ : V × V × ℝ → V := fun x => (1 - x.2.2)⁻¹ • (x.1 - x.2.2 • x.2.1)
  have hO : IsOpen ((univ : Set V) ×ˢ ((univ : Set V) ×ˢ Iio (1 : ℝ))) :=
    isOpen_univ.prod (isOpen_univ.prod isOpen_Iio)
  have hΦ : ContDiffOn ℝ 1 Φ (univ ×ˢ (univ ×ˢ Iio 1)) := by
    have h1 : ContDiffOn ℝ 1 (fun x : V × V × ℝ => (1 - x.2.2)⁻¹) (univ ×ˢ (univ ×ˢ Iio 1)) :=
      ContDiffOn.inv (f := fun x : V × V × ℝ => 1 - x.2.2) (by fun_prop) fun x hx => by
        have : x.2.2 < 1 := hx.2.2
        exact sub_ne_zero.2 (ne_of_gt this)
    exact h1.smul (by fun_prop)
  refine (hP.image hO (fun x hx => ⟨mem_univ _, mem_univ _, hx.2.2⟩) hΦ).mono ?_
  rintro c ⟨w, hw, z, hz, t, ht, rfl⟩
  refine ⟨(AffineMap.lineMap c z t, z, t), ⟨hw, hz, ht.2⟩, ?_⟩
  have h1 : (1 - t) ≠ 0 := by linarith [ht.2]
  simp only [Φ, AffineMap.lineMap_apply_module, add_sub_cancel_right, smul_smul,
    inv_mul_cancel₀ h1, one_smul]

/-- Cones over sets of dimension `β` have dimension `β + 1`. -/
theorem smoothDimLE_coneOver {C : Set V} {β : ℕ} (hC : SmoothDimLE C β) (c : V) :
    SmoothDimLE (coneOver c C) (β + 1) := by
  have hI : SmoothDimLE (Icc (0 : ℝ) 1) 1 := smoothDimLE_of_finrank_le (by simp) _
  refine ((hC.prod hI).image (g := fun x : V × ℝ => c + x.2 • (x.1 - c)) isOpen_univ
    (subset_univ _) (by fun_prop)).mono ?_
  rintro w ⟨z, hz, t, ht, rfl⟩
  refine ⟨(z, t), ⟨hz, ht⟩, ?_⟩
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  abel

/-- The image of a segment inside an open set on which `G` is `C¹` has dimension one. -/
theorem smoothDimLE_image_segment {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : W → V} {T : Set W} (hT : IsOpen T) (hG : ContDiffOn ℝ 1 G T) {a c : W}
    (hac : segment ℝ a c ⊆ T) : SmoothDimLE (G '' segment ℝ a c) 1 := by
  have hγ : Continuous fun t : ℝ => a + t • (c - a) := by fun_prop
  refine smoothDimLE_of_cover (F := ℝ) (ι := Unit) (by simp)
    (fun _ => (fun t : ℝ => a + t • (c - a)) ⁻¹' T) (fun _ => G ∘ fun t : ℝ => a + t • (c - a))
    (fun _ => hT.preimage hγ) (fun _ => hG.comp (by fun_prop) fun t ht => ht) ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [segment_eq_image'] at hy hac
  obtain ⟨t, ht, rfl⟩ := hy
  exact mem_iUnion.2 ⟨(), t, hac ⟨t, ht, rfl⟩, rfl⟩

end Apex

section Range

variable {p : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E p) M]
  [IsManifold 𝓘(ℝ, E p) ∞ M] [CompactSpace M]

/-- The image of a compact `p`-manifold under a smooth map has dimension `p`. -/
theorem smoothDimLE_range {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → E (2 * p)} (hf : ContMDiff 𝓘(ℝ, E p) 𝓘(ℝ, E (2 * p)) ∞ f) (L : E (2 * p) →L[ℝ] F) :
    SmoothDimLE (range (L ∘ f)) p := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : M => (chartAt (E p) x).source)
    (fun x => (chartAt (E p) x).open_source)
    (fun x _ => mem_iUnion.2 ⟨x, mem_chart_source (E p) x⟩)
  refine smoothDimLE_of_cover (F := E p) (ι := t) (by simp)
    (fun x => (extChartAt 𝓘(ℝ, E p) (x : M)).target)
    (fun x => L ∘ f ∘ (extChartAt 𝓘(ℝ, E p) (x : M)).symm)
    (fun x => isOpen_extChartAt_target _)
    (fun x => L.contDiff.comp_contDiffOn
      ((contDiffOn_comp_extChartAt_symm hf (x : M)).of_le (by simp))) ?_
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  have hy : y ∈ (extChartAt 𝓘(ℝ, E p) x).source := by rwa [extChartAt_source]
  refine mem_iUnion.2 ⟨⟨x, hx⟩, extChartAt 𝓘(ℝ, E p) x y,
    (extChartAt 𝓘(ℝ, E p) x).map_source hy, ?_⟩
  simp only [comp_apply, (extChartAt 𝓘(ℝ, E p) x).left_inv hy]

end Range

section Apices

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Generic apices.** Let `C i` (`i < n`) be pairwise disjoint subsets of dimension one of a set
`R` of dimension `a` in `V`, with `a + 2 < dim V` and `4 < dim V`. Then there are apices `c i`
such that the cone from `c i` over `C i` meets `R` only in `C i`, and the cones are pairwise
disjoint. -/
theorem exists_apices {n a : ℕ} {R : Set V} (hR : SmoothDimLE R a) {C : Fin n → Set V}
    (hC : ∀ i, SmoothDimLE (C i) 1) (hCR : ∀ i, C i ⊆ R)
    (hCC : ∀ i j, i ≠ j → Disjoint (C i) (C j)) (ha : a + 2 < Module.finrank ℝ V)
    (h4 : 4 < Module.finrank ℝ V) :
    ∃ c : Fin n → V, (∀ i, coneOver (c i) (C i) ∩ R ⊆ C i) ∧
      ∀ i j, i ≠ j → Disjoint (coneOver (c i) (C i)) (coneOver (c j) (C j)) := by
  suffices H : ∀ k ≤ n, ∃ c : Fin n → V,
      (∀ i : Fin n, (i : ℕ) < k → coneOver (c i) (C i) ∩ R ⊆ C i) ∧
      ∀ i j : Fin n, (i : ℕ) < k → (j : ℕ) < k → i ≠ j →
        Disjoint (coneOver (c i) (C i)) (coneOver (c j) (C j)) by
    obtain ⟨c, h1, h2⟩ := H n le_rfl
    exact ⟨c, fun i => h1 i i.2, fun i j hij => h2 i j i.2 j.2 hij⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨c, h1, h2⟩ := ih (by omega)
    set j₀ : Fin n := ⟨k, by omega⟩
    set S := badApex R (C j₀) ∪ ⋃ i, badApex (coneOver (c i) (C i)) (C j₀)
    have hS : SmoothDimLE S (Module.finrank ℝ V - 1) :=
      ((smoothDimLE_badApex hR (hC j₀)).mono_dim (by omega)).union
        (SmoothDimLE.iUnion fun i =>
          (smoothDimLE_badApex (smoothDimLE_coneOver (hC i) _) (hC j₀)).mono_dim (by omega))
    obtain ⟨c', hc'⟩ := (hS.dense_compl (by omega)).nonempty
    have hc'1 : c' ∉ badApex R (C j₀) := fun h => hc' (.inl h)
    have hc'2 : ∀ i, c' ∉ badApex (coneOver (c i) (C i)) (C j₀) := fun i h =>
      hc' (.inr (mem_iUnion.2 ⟨i, h⟩))
    have hne : ∀ i : Fin n, (i : ℕ) < k → i ≠ j₀ := fun i hi h => by
      rw [h] at hi; exact lt_irrefl _ hi
    have hnew : ∀ i : Fin n, (i : ℕ) < k →
        Disjoint (coneOver c' (C j₀)) (coneOver (c i) (C i)) := fun i hi => by
      rw [Set.disjoint_iff]
      refine coneOver_inter_subset (hc'2 i) fun w ⟨hw, hwj⟩ => ?_
      exact Set.disjoint_left.1 (hCC i j₀ (hne i hi)) (h1 i hi ⟨hw, hCR j₀ hwj⟩) hwj
    refine ⟨update c j₀ c', fun i hi => ?_, fun i j hi hj hij => ?_⟩
    · by_cases h : i = j₀
      · subst h
        rw [update_self]
        exact coneOver_inter_subset hc'1 inter_subset_right
      · rw [update_of_ne h]
        refine h1 i (lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) fun h' => h (Fin.ext h'))
    · by_cases hi' : i = j₀
      · subst hi'
        have hj' : j ≠ j₀ := Ne.symm hij
        rw [update_self, update_of_ne hj']
        exact hnew j (lt_of_le_of_ne (Nat.lt_succ_iff.1 hj) fun h' => hj' (Fin.ext h'))
      by_cases hj' : j = j₀
      · subst hj'
        rw [update_self, update_of_ne hi']
        exact (hnew i (lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) fun h' => hi' (Fin.ext h'))).symm
      · rw [update_of_ne hi', update_of_ne hj']
        exact h2 i j (lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) fun h' => hi' (Fin.ext h'))
          (lt_of_le_of_ne (Nat.lt_succ_iff.1 hj) fun h' => hj' (Fin.ext h')) hij

end Apices

section ChartForm

variable {p : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E p) M]
  [IsManifold 𝓘(ℝ, E p) ∞ M]

/-- **Whitney pairs in chart form.** Let `f : M → ℝ^{2p}`, `p ≥ 3`, be a self-transverse immersion
of a compact manifold whose double points are paired by Whitney arcs in one chart
(`IsWhitneyPaired`), and `L : ℝ^{2p} ≅ ℝ^{p+p}` a linear isomorphism. Then `L ∘ f` has finitely
many Whitney pairs in chart form, with pairwise disjoint cubes and pairwise disjoint cones, and
every double point is one of the pairs. -/
theorem exists_whitneyChartPairs [CompactSpace M] (hp : 3 ≤ p) {f : M → E (2 * p)}
    (hf : IsSelfTransverseImmersion p f) (hW : IsWhitneyPaired p f)
    (L : E (2 * p) ≃L[ℝ] (Fin (p + p) → ℝ)) :
    ∃ (n : ℕ) (P : Fin n → WhitneyChartPair p (p + p) M),
      (∀ i, (P i).IsFor (L ∘ f)) ∧ (∀ i j, i ≠ j → Disjoint (P i).cubes (P j).cubes) ∧
      (∀ i j, i ≠ j → Disjoint ((P i).cone (L ∘ f)) ((P j).cone (L ∘ f))) ∧
      ∀ x y, x ≠ y → (L ∘ f) x = (L ∘ f) y → ∃ i, (P i).IsPairOf x y := by
  classical
  obtain ⟨x₀, n, a, b, c, d, hseg, hdp, hdisj, -, -, hS⟩ := hW
  set φ := extChartAt 𝓘(ℝ, E p) x₀ with hφ
  set T := φ.target with hTdef
  have hT : IsOpen T := isOpen_extChartAt_target x₀
  have hTc : T = (chartAt (E p) x₀).target := by simp [hTdef, φ]
  have hφs : ⇑φ.symm = (chartAt (E p) x₀).symm := by simp [φ]
  have hinjT : InjOn φ.symm T := by
    have := φ.symm.injOn; rwa [PartialEquiv.symm_source] at this
  set g := f ∘ φ.symm with hgdef
  have hg : ContDiffOn ℝ ∞ g T := contDiffOn_comp_extChartAt_symm hf.contMDiff x₀
  have hmd : ∀ x, MDifferentiableAt 𝓘(ℝ, E p) 𝓘(ℝ, E (2 * p)) f x :=
    fun x => hf.contMDiff.mdifferentiableAt (by simp)
  have hgd : ∀ y ∈ T, HasFDerivAt g (fderiv ℝ g y) y := fun y hy =>
    ((hg.differentiableOn (by simp)).differentiableAt (hT.mem_nhds hy)).hasFDerivAt
  have hDinj : ∀ y ∈ T, Injective (fderiv ℝ g y) := fun y hy =>
    (injective_fderiv_comp_extChartAt_symm_iff hy (hmd _)).2 (hf.injective_mfderiv _)
  -- the chords, indexed by `Fin n ⊕ Fin n`
  set st : Fin n ⊕ Fin n → E p := Sum.elim a b with hstdef
  set en : Fin n ⊕ Fin n → E p := Sum.elim c d with hendef
  set σ : Fin n ⊕ Fin n → Set (E p) :=
    Sum.elim (fun i => segment ℝ (a i) (c i)) (fun i => segment ℝ (b i) (d i)) with hσdef
  have hσ : ∀ ι, σ ι = segment ℝ (st ι) (en ι) := by rintro (i | i) <;> rfl
  have hσT : ∀ ι, σ ι ⊆ T := by rintro (i | i); exacts [(hseg i).1, (hseg i).2.1]
  have hne : ∀ ι, st ι ≠ en ι := by rintro (i | i); exacts [(hseg i).2.2.1, (hseg i).2.2.2]
  have hσc : ∀ ι, IsCompact (σ ι) := fun ι => hσ ι ▸ isCompact_segment_real _ _
  have hstσ : ∀ ι, st ι ∈ σ ι := fun ι => hσ ι ▸ left_mem_segment ℝ _ _
  have henσ : ∀ ι, en ι ∈ σ ι := fun ι => hσ ι ▸ right_mem_segment ℝ _ _
  have hσι : ∀ ι ι' y, y ∈ σ ι → y ∈ σ ι' → ι = ι' := fun ι ι' y hy hy' => by
    by_contra h
    exact Set.disjoint_left.1 (hdisj h) hy hy'
  -- a common thickening of the chords inside the chart, with disjoint thickenings
  have e1 : ∀ ι, ∀ᶠ r in 𝓝[>] (0 : ℝ), thickening r (σ ι) ⊆ T := fun ι => by
    obtain ⟨δ, hδ, hsub⟩ := (hσc ι).exists_thickening_subset_open hT (hσT ι)
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr using (thickening_mono hr.2.le _).trans hsub
  have e2 : ∀ q : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n), ∀ᶠ r in 𝓝[>] (0 : ℝ),
      q.1 ≠ q.2 → Disjoint (thickening r (σ q.1)) (thickening r (σ q.2)) := by
    rintro ⟨ι, ι'⟩
    by_cases h : ι = ι'
    · exact Eventually.of_forall fun _ h' => absurd h h'
    obtain ⟨δ, hδ, hD⟩ := Disjoint.exists_thickenings (hdisj h) (hσc ι) (hσc ι').isClosed
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr _ using
      hD.mono (thickening_mono hr.2.le _) (thickening_mono hr.2.le _)
  obtain ⟨r, h1, h2, hr⟩ := ((eventually_all.2 e1).and
    ((eventually_all.2 e2).and self_mem_nhdsWithin)).exists
  -- the boxes
  choose Λ uX uY huX huY hY hthick using fun ι => exists_box (hne ι) hr
  set A : Fin n ⊕ Fin n → (Fin p → ℝ) ≃ₜ E p := fun ι =>
    (Λ ι).toHomeomorph.trans (Homeomorph.addLeft (st ι - Λ ι (uX ι))) with hAdef
  have hA : ∀ ι u, A ι u = st ι + Λ ι (u - uX ι) := fun ι u => by
    simp only [hAdef, Homeomorph.trans_apply, Homeomorph.coe_addLeft,
      ContinuousLinearEquiv.coe_toHomeomorph, map_sub]
    abel
  have hAX : ∀ ι, A ι (uX ι) = st ι := fun ι => by rw [hA, sub_self, map_zero, add_zero]
  have hAY : ∀ ι, A ι (uY ι) = en ι := fun ι => by rw [hA, hY]
  have hAthick : ∀ ι, ∀ u ∈ unitCube p, A ι u ∈ thickening r (σ ι) := fun ι u hu => by
    rw [hA, hσ]; exact hthick ι u hu
  have hAT : ∀ ι, ∀ u ∈ unitCube p, A ι u ∈ T := fun ι u hu => h1 ι (hAthick ι u hu)
  have hAd : ∀ ι u, HasFDerivAt (A ι) (Λ ι : (Fin p → ℝ) →L[ℝ] E p) u := fun ι u => by
    have : ⇑(A ι) = fun u => (st ι - Λ ι (uX ι)) + Λ ι u := funext fun u => by
      rw [hA, map_sub]; abel
    rw [this]
    exact (Λ ι).hasFDerivAt.const_add _
  have hAc : ∀ ι, ContDiff ℝ 1 (A ι) := fun ι => by
    have : ⇑(A ι) = fun u => (st ι - Λ ι (uX ι)) + Λ ι u := funext fun u => by
      rw [hA, map_sub]; abel
    rw [this]
    exact contDiff_const.add (Λ ι).contDiff
  -- the charts
  set e : Fin n ⊕ Fin n → OpenPartialHomeomorph (Fin p → ℝ) M := fun ι =>
    (A ι).toOpenPartialHomeomorph.trans (chartAt (E p) x₀).symm with hedef
  have he : ∀ ι u, e ι u = φ.symm (A ι u) := fun ι u => by simp [hedef, hφs]
  have hesrc : ∀ ι, unitCube p ⊆ (e ι).source := fun ι u hu => by
    simp only [hedef, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      OpenPartialHomeomorph.symm_source, univ_inter, mem_preimage,
      Homeomorph.toOpenPartialHomeomorph_apply]
    rw [← hTc]; exact hAT ι u hu
  have hfe : ∀ ι, (L ∘ f) ∘ e ι = L ∘ g ∘ A ι := fun ι => funext fun u => by
    simp only [comp_apply, he, hgdef]
  have heinj : ∀ ι ι', ∀ u ∈ unitCube p, ∀ u' ∈ unitCube p, e ι u = e ι' u' → ι = ι' ∧ u = u' := by
    intro ι ι' u hu u' hu' h
    rw [he, he] at h
    have h' := hinjT (hAT ι u hu) (hAT ι' u' hu') h
    have hii : ι = ι' := by
      by_contra hii
      exact Set.disjoint_left.1 (h2 (ι, ι') hii) (hAthick ι u hu) (h' ▸ hAthick ι' u' hu')
    subst hii
    exact ⟨rfl, (A ι).injective h'⟩
  have heX : ∀ ι, e ι (uX ι) = φ.symm (st ι) := fun ι => by rw [he, hAX]
  have heY : ∀ ι, e ι (uY ι) = φ.symm (en ι) := fun ι => by rw [he, hAY]
  -- derivatives
  have hcube : UniqueDiffOn ℝ (unitCube p) := uniqueDiffOn_convex (convex_unitCube p)
    ⟨fun _ => 1 / 2, mem_interior_unitCube fun _ => by norm_num⟩
  have hD : ∀ ι, ∀ u ∈ unitCube p, fderivWithin ℝ ((L ∘ f) ∘ e ι) (unitCube p) u =
      (L : E (2 * p) →L[ℝ] _).comp ((fderiv ℝ g (A ι u)).comp (Λ ι : (Fin p → ℝ) →L[ℝ] E p)) := by
    intro ι u hu
    rw [hfe]
    exact ((L.hasFDerivAt.comp u ((hgd _ (hAT ι u hu)).comp u (hAd ι u))).hasFDerivWithinAt
      ).fderivWithin (hcube u hu)
  -- double points
  have hpts : ∀ k, a k ∈ T ∧ b k ∈ T ∧ c k ∈ T ∧ d k ∈ T := fun k =>
    ⟨(hseg k).1 (left_mem_segment ℝ _ _), (hseg k).2.1 (left_mem_segment ℝ _ _),
      (hseg k).1 (right_mem_segment ℝ _ _), (hseg k).2.1 (right_mem_segment ℝ _ _)⟩
  have hdpmem : ∀ x y : M, x ≠ y → f x = f y → ∃ k,
      (x = φ.symm (a k) ∧ y = φ.symm (b k)) ∨ (x = φ.symm (b k) ∧ y = φ.symm (a k)) ∨
      (x = φ.symm (c k) ∧ y = φ.symm (d k)) ∨ (x = φ.symm (d k) ∧ y = φ.symm (c k)) := by
    intro x y hxy hfxy
    have hm : (x, y) ∈ {q : M × M | q.1 ≠ q.2 ∧ f q.1 = f q.2} := ⟨hxy, hfxy⟩
    rw [hdp] at hm
    obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hk
    exact ⟨k, hk⟩
  have hdpX : ∀ k, f (φ.symm (a k)) = f (φ.symm (b k)) := fun k => by
    have : (φ.symm (a k), φ.symm (b k)) ∈ {q : M × M | q.1 ≠ q.2 ∧ f q.1 = f q.2} := by
      rw [hdp]; exact mem_iUnion.2 ⟨k, by simp⟩
    exact this.2
  have hdpY : ∀ k, f (φ.symm (c k)) = f (φ.symm (d k)) := fun k => by
    have : (φ.symm (c k), φ.symm (d k)) ∈ {q : M × M | q.1 ≠ q.2 ∧ f q.1 = f q.2} := by
      rw [hdp]; exact mem_iUnion.2 ⟨k, by simp⟩
    exact this.2
  have hdpXne : ∀ k, φ.symm (a k) ≠ φ.symm (b k) := fun k => by
    have : (φ.symm (a k), φ.symm (b k)) ∈ {q : M × M | q.1 ≠ q.2 ∧ f q.1 = f q.2} := by
      rw [hdp]; exact mem_iUnion.2 ⟨k, by simp⟩
    exact this.1
  have hdpYne : ∀ k, φ.symm (c k) ≠ φ.symm (d k) := fun k => by
    have : (φ.symm (c k), φ.symm (d k)) ∈ {q : M × M | q.1 ≠ q.2 ∧ f q.1 = f q.2} := by
      rw [hdp]; exact mem_iUnion.2 ⟨k, by simp⟩
    exact this.1
  -- points of the chords with equal images lie on the two chords of one pair
  set pidx : Fin n ⊕ Fin n → Fin n := Sum.elim id id with hpidx
  have hkey : ∀ ι ι' y y', y ∈ σ ι → y' ∈ σ ι' → f (φ.symm y) = f (φ.symm y') →
      pidx ι = pidx ι' := by
    intro ι ι' y y' hy hy' hfy
    by_cases hyy : φ.symm y = φ.symm y'
    · rw [hσι ι ι' y hy (hinjT (hσT ι hy) (hσT ι' hy') hyy ▸ hy')]
    obtain ⟨k, hk⟩ := hdpmem _ _ hyy hfy
    have hTy := hσT ι hy
    have hTy' := hσT ι' hy'
    obtain ⟨haT, hbT, hcT, hdT⟩ := hpts k
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hinjT hTy haT h1] at hy; rw [hinjT hTy' hbT h2] at hy'
      rw [hσι ι (.inl k) _ hy (hstσ (.inl k)), hσι ι' (.inr k) _ hy' (hstσ (.inr k))]; rfl
    · rw [hinjT hTy hbT h1] at hy; rw [hinjT hTy' haT h2] at hy'
      rw [hσι ι (.inr k) _ hy (hstσ (.inr k)), hσι ι' (.inl k) _ hy' (hstσ (.inl k))]; rfl
    · rw [hinjT hTy hcT h1] at hy; rw [hinjT hTy' hdT h2] at hy'
      rw [hσι ι (.inl k) _ hy (henσ (.inl k)), hσι ι' (.inr k) _ hy' (henσ (.inr k))]; rfl
    · rw [hinjT hTy hdT h1] at hy; rw [hinjT hTy' hcT h2] at hy'
      rw [hσι ι (.inr k) _ hy (henσ (.inr k)), hσι ι' (.inl k) _ hy' (henσ (.inl k))]; rfl
  -- the Whitney circles
  set G : E p → Fin (p + p) → ℝ := L ∘ g with hGdef
  have hGc : ContDiffOn ℝ 1 G T := L.contDiff.comp_contDiffOn (hg.of_le (by simp))
  set Cc : Fin n → Set (Fin (p + p) → ℝ) := fun i => G '' σ (.inl i) ∪ G '' σ (.inr i)
    with hCcdef
  have hCdim : ∀ i, SmoothDimLE (Cc i) 1 := fun i =>
    (smoothDimLE_image_segment hT hGc (hσ (.inl i) ▸ hσT (.inl i))).union
      (smoothDimLE_image_segment hT hGc (hσ (.inr i) ▸ hσT (.inr i)))
  have hCR : ∀ i, Cc i ⊆ range (L ∘ f) := fun i => by
    rintro _ (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩) <;> exact ⟨φ.symm y, rfl⟩
  have hCC : ∀ i j, i ≠ j → Disjoint (Cc i) (Cc j) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    have hG : ∀ y y', G y = G y' → f (φ.symm y) = f (φ.symm y') := fun y y' h => L.injective h
    rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) (⟨y', hy', hyy⟩ | ⟨y', hy', hyy⟩)
    · exact hij (hkey (.inl i) (.inl j) y y' hy hy' (hG _ _ hyy.symm))
    · exact hij (hkey (.inl i) (.inr j) y y' hy hy' (hG _ _ hyy.symm))
    · exact hij (hkey (.inr i) (.inl j) y y' hy hy' (hG _ _ hyy.symm))
    · exact hij (hkey (.inr i) (.inr j) y y' hy hy' (hG _ _ hyy.symm))
  have hfin : Module.finrank ℝ (Fin (p + p) → ℝ) = p + p := Module.finrank_fin_fun ℝ
  obtain ⟨apex, hapex1, hapex2⟩ := exists_apices (smoothDimLE_range hf.contMDiff L) hCdim hCR
    hCC (by omega) (by omega)
  -- the pairs
  set P : Fin n → WhitneyChartPair p (p + p) M := fun i =>
    { eF := e (.inl i), eG := e (.inr i), uX := uX (.inl i), uY := uY (.inl i),
      vX := uX (.inr i), vY := uY (.inr i), c := apex i } with hPdef
  have hcirc : ∀ ι, ((L ∘ f) ∘ e ι) '' segment ℝ (uX ι) (uY ι) = G '' σ ι := fun ι => by
    rw [hfe, hσ, segment_eq_image', segment_eq_image', image_image, image_image]
    refine image_congr fun t _ => ?_
    simp only [comp_apply, hGdef]
    congr 2
    rw [hA, add_sub_cancel_left, map_smul, ← hY ι, add_sub_cancel_left]
  have hPcirc : ∀ i, (P i).circle (L ∘ f) = Cc i := fun i => by
    simp only [WhitneyChartPair.circle, hPdef, hCcdef]
    rw [← hcirc, ← hcirc]
  -- derivatives at the ends, transversality
  have hcd : ∀ ι, ContDiffOn ℝ 1 ((L ∘ f) ∘ e ι) (unitCube p) := fun ι => by
    rw [hfe]
    exact L.contDiff.comp_contDiffOn ((hg.of_le (by simp)).comp (hAc ι).contDiffOn
      fun u hu => hAT ι u hu)
  have hinjD : ∀ ι, ∀ u ∈ unitCube p,
      Injective (fderivWithin ℝ ((L ∘ f) ∘ e ι) (unitCube p) u) := fun ι u hu => by
    rw [hD ι u hu]
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe]
    exact L.injective.comp ((hDinj _ (hAT ι u hu)).comp (Λ ι).injective)
  have hDX : ∀ ι, fderivWithin ℝ ((L ∘ f) ∘ e ι) (unitCube p) (uX ι) =
      (L : E (2 * p) →L[ℝ] _).comp ((fderiv ℝ g (st ι)).comp (Λ ι : (Fin p → ℝ) →L[ℝ] E p)) :=
    fun ι => by rw [hD ι _ (interior_subset (huX ι)), hAX]
  have hDY : ∀ ι, fderivWithin ℝ ((L ∘ f) ∘ e ι) (unitCube p) (uY ι) =
      (L : E (2 * p) →L[ℝ] _).comp ((fderiv ℝ g (en ι)).comp (Λ ι : (Fin p → ℝ) →L[ℝ] E p)) :=
    fun ι => by rw [hD ι _ (interior_subset (huY ι)), hAY]
  have htr : ∀ y y', y ∈ T → y' ∈ T → φ.symm y ≠ φ.symm y' → f (φ.symm y) = f (φ.symm y') →
      ∀ ι ι', LinearMap.range (((L : E (2 * p) →L[ℝ] Fin (p + p) → ℝ).comp
          ((fderiv ℝ g y).comp (Λ ι : (Fin p → ℝ) →L[ℝ] E p)) :
            (Fin p → ℝ) →L[ℝ] Fin (p + p) → ℝ) : (Fin p → ℝ) →ₗ[ℝ] Fin (p + p) → ℝ) ⊔
        LinearMap.range (((L : E (2 * p) →L[ℝ] Fin (p + p) → ℝ).comp
          ((fderiv ℝ g y').comp (Λ ι' : (Fin p → ℝ) →L[ℝ] E p)) :
            (Fin p → ℝ) →L[ℝ] Fin (p + p) → ℝ) : (Fin p → ℝ) →ₗ[ℝ] Fin (p + p) → ℝ) = ⊤ := by
    intro y y' hy hy' hne hfy ι ι'
    refine Submodule.eq_top_iff'.2 fun v => ?_
    obtain ⟨s, t, hst⟩ := hf.transverse _ _ hne hfy (L.symm v)
    have hra : range (fderiv ℝ g y) = range (mvfderiv 𝓘(ℝ, E p) f (φ.symm y)) :=
      range_fderiv_comp_extChartAt_symm hy (hmd _)
    have hrb : range (fderiv ℝ g y') = range (mvfderiv 𝓘(ℝ, E p) f (φ.symm y')) :=
      range_fderiv_comp_extChartAt_symm hy' (hmd _)
    obtain ⟨s', hs'⟩ : mvfderiv 𝓘(ℝ, E p) f (φ.symm y) s ∈ range (fderiv ℝ g y) :=
      hra ▸ ⟨s, rfl⟩
    obtain ⟨t', ht'⟩ : mvfderiv 𝓘(ℝ, E p) f (φ.symm y') t ∈ range (fderiv ℝ g y') :=
      hrb ▸ ⟨t, rfl⟩
    have hv : v = L (fderiv ℝ g y (Λ ι ((Λ ι).symm s'))) +
        L (fderiv ℝ g y' (Λ ι' ((Λ ι').symm t'))) := by
      rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, hs', ht',
        ← map_add, hst, ContinuousLinearEquiv.apply_symm_apply]
    rw [hv]
    exact Submodule.add_mem_sup ⟨(Λ ι).symm s', rfl⟩ ⟨(Λ ι').symm t', rfl⟩
  have hIsFor : ∀ i, (P i).IsFor (L ∘ f) := by
    intro i
    obtain ⟨haT, hbT, hcT, hdT⟩ := hpts i
    refine
      { sourceF := hesrc (.inl i)
        sourceG := hesrc (.inr i)
        disjoint := ?_
        uX_mem := huX (.inl i)
        uY_mem := huY (.inl i)
        vX_mem := huX (.inr i)
        vY_mem := huY (.inr i)
        contDiffF := hcd (.inl i)
        contDiffG := hcd (.inr i)
        injF := hinjD (.inl i)
        injG := hinjD (.inr i)
        eqX := ?_
        eqY := ?_
        neXY := ?_
        transX := ?_
        transY := ?_
        sign := ?_
        cone_inter := ?_ }
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', h⟩
      exact Sum.inl_ne_inr (heinj _ _ _ hu _ hu' h.symm).1
    · show (L ∘ f) (e (.inl i) (uX (.inl i))) = (L ∘ f) (e (.inr i) (uX (.inr i)))
      rw [heX, heX]
      exact congrArg L (hdpX i)
    · show (L ∘ f) (e (.inl i) (uY (.inl i))) = (L ∘ f) (e (.inr i) (uY (.inr i)))
      rw [heY, heY]
      exact congrArg L (hdpY i)
    · show (L ∘ f) (e (.inl i) (uX (.inl i))) ≠ (L ∘ f) (e (.inl i) (uY (.inl i)))
      rw [heX, heY]
      intro h
      have hne' : φ.symm (a i) ≠ φ.symm (c i) := fun h' => (hseg i).2.2.1 (hinjT haT hcT h')
      obtain ⟨k, hk⟩ := hdpmem _ _ hne' (L.injective h)
      obtain ⟨-, hbk, -, hdk⟩ := hpts k
      have hai : a i ∈ σ (.inl i) := hstσ (.inl i)
      have hci : c i ∈ σ (.inl i) := henσ (.inl i)
      rcases hk with ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨h1, -⟩
      · rw [hinjT hcT hbk h2] at hci
        exact Sum.inl_ne_inr (hσι _ _ _ hci (hstσ (.inr k)))
      · rw [hinjT haT hbk h1] at hai
        exact Sum.inl_ne_inr (hσι _ _ _ hai (hstσ (.inr k)))
      · rw [hinjT hcT hdk h2] at hci
        exact Sum.inl_ne_inr (hσι _ _ _ hci (henσ (.inr k)))
      · rw [hinjT haT hdk h1] at hai
        exact Sum.inl_ne_inr (hσι _ _ _ hai (henσ (.inr k)))
    · show LinearMap.range (fderivWithin ℝ ((L ∘ f) ∘ e (.inl i)) (unitCube p) (uX (.inl i)) :
          (Fin p → ℝ) →ₗ[ℝ] Fin (p + p) → ℝ) ⊔ LinearMap.range (fderivWithin ℝ
          ((L ∘ f) ∘ e (.inr i)) (unitCube p) (uX (.inr i)) : (Fin p → ℝ) →ₗ[ℝ] Fin (p + p) → ℝ) = ⊤
      rw [hDX, hDX]
      exact htr _ _ haT hbT (hdpXne i) (hdpX i) _ _
    · show LinearMap.range (fderivWithin ℝ ((L ∘ f) ∘ e (.inl i)) (unitCube p) (uY (.inl i)) :
          (Fin p → ℝ) →ₗ[ℝ] Fin (p + p) → ℝ) ⊔ LinearMap.range (fderivWithin ℝ
          ((L ∘ f) ∘ e (.inr i)) (unitCube p) (uY (.inr i)) : (Fin p → ℝ) →ₗ[ℝ] Fin (p + p) → ℝ) = ⊤
      rw [hDY, hDY]
      exact htr _ _ hcT hdT (hdpYne i) (hdpY i) _ _
    · show sign₂ (fderivWithin ℝ ((L ∘ f) ∘ e (.inl i)) (unitCube p) (uX (.inl i)) :
          (Fin p → ℝ) →ₗ[ℝ] Fin (p + p) → ℝ) (fderivWithin ℝ ((L ∘ f) ∘ e (.inr i)) (unitCube p)
          (uX (.inr i)) : (Fin p → ℝ) →ₗ[ℝ] Fin (p + p) → ℝ) =
        -sign₂ (fderivWithin ℝ ((L ∘ f) ∘ e (.inl i)) (unitCube p) (uY (.inl i)) :
          (Fin p → ℝ) →ₗ[ℝ] Fin (p + p) → ℝ) (fderivWithin ℝ ((L ∘ f) ∘ e (.inr i)) (unitCube p)
          (uY (.inr i)) : (Fin p → ℝ) →ₗ[ℝ] Fin (p + p) → ℝ)
      rw [hDX, hDX, hDY, hDY]
      obtain ⟨S, hSd, hSeq⟩ := hS i
      set Pq : ((Fin p → ℝ) × (Fin p → ℝ)) ≃ₗ[ℝ] (E p × E p) :=
        (Λ (.inl i)).toLinearEquiv.prodCongr (Λ (.inr i)).toLinearEquiv with hPq
      refine sign₂_eq_neg_of_coprod rfl
        (T := (Pq.symm : (E p × E p) →ₗ[ℝ] _) ∘ₗ (S : (E p × E p) →ₗ[ℝ] (E p × E p)) ∘ₗ
          (Pq : _ →ₗ[ℝ] (E p × E p))) ?_ ?_
      · have := LinearMap.det_conj (S : (E p × E p) →ₗ[ℝ] (E p × E p)) Pq.symm
        rw [LinearEquiv.symm_symm] at this
        rw [this]
        exact hSd
      · refine LinearMap.ext fun x => ?_
        have := congrArg (fun F : (E p × E p) →L[ℝ] E (2 * p) =>
          L (F (Λ (.inl i) x.1, Λ (.inr i) x.2))) hSeq
        simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply,
          map_add] at this
        have hsy : ∀ ι y, Λ ι ((Λ ι).toLinearEquiv.symm y) = y := fun ι y =>
          (Λ ι).toLinearEquiv.apply_symm_apply y
        simp only [LinearMap.coprod_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_comp,
          ContinuousLinearMap.coe_coe, comp_apply, ContinuousLinearEquiv.coe_coe, hPq,
          LinearEquiv.prodCongr_apply, LinearEquiv.prodCongr_symm, LinearEquiv.coe_coe,
          ContinuousLinearEquiv.coe_toLinearEquiv, hsy, hstdef, hendef, Sum.elim_inl,
          Sum.elim_inr]
        exact this
    · show coneOver (apex i) ((P i).circle (L ∘ f)) ∩ range (L ∘ f) ⊆ (P i).circle (L ∘ f)
      rw [hPcirc]
      exact hapex1 i
  refine ⟨n, P, hIsFor, fun i j hij => ?_, fun i j hij => ?_, fun x y hxy hfxy => ?_⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) (⟨u', hu', h⟩ | ⟨u', hu', h⟩)
    · exact hij (Sum.inl_injective (heinj _ _ _ hu' _ hu h).1).symm
    · exact Sum.inr_ne_inl (heinj _ _ _ hu' _ hu h).1
    · exact Sum.inl_ne_inr (heinj _ _ _ hu' _ hu h).1
    · exact hij (Sum.inr_injective (heinj _ _ _ hu' _ hu h).1).symm
  · show Disjoint (coneOver (apex i) ((P i).circle (L ∘ f)))
      (coneOver (apex j) ((P j).circle (L ∘ f)))
    rw [hPcirc, hPcirc]
    exact hapex2 i j hij
  · obtain ⟨k, hk⟩ := hdpmem x y hxy (L.injective hfxy)
    refine ⟨k, ?_⟩
    show ({x, y} : Set M) = {e (.inl k) (uX (.inl k)), e (.inr k) (uX (.inr k))} ∨
      ({x, y} : Set M) = {e (.inl k) (uY (.inl k)), e (.inr k) (uY (.inr k))}
    rw [heX, heX, heY, heY]
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl rfl, .inl (pair_comm _ _), .inr rfl, .inr (pair_comm _ _)]
end ChartForm



end StrongWhitney

end TopComb
