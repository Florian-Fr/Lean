module

public import TopComb.Index.Conn
public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Complements of arrangements of affine subspaces

Let `F` be a finite-dimensional real normed space and `A = ⋃ i, (a i + W i)` a finite union of
affine subspaces. If every `W i` has codimension at least `m + 2`, then `F ∖ A` is `m`-connected
(`connGE_compl_arr`). The proof is by general position: a map `g : S^k → F ∖ A` with
`k ≤ m` is first moved to a differentiable map `G` (`Continuous.exists_contDiff_approx`), and
`x ↦ G (t • x) + (1 - t²) • v` then contracts it in `F ∖ A` for every `v` outside the ranges of
the differentiable maps `(z, w) ↦ (1 + ‖z‖²) • (a i + w - G (r z))` on `E × W i`, which have
dimension less than `dim F` (a weak form of Sard's theorem: images of differentiable maps from
lower-dimensional spaces have dense complement, `Differentiable.dimH_range_le` and
`dense_compl_of_dimH_lt_finrank`). Here `r z = z / √(1 + ‖z‖²)` maps `E` onto the open unit
ball.

## Main results

* `nullhomotopic_of_arrangement`: a map from the unit sphere of `E` to `F ∖ A` is null-homotopic
  if `dim E + dim W i < dim F` for every `i`;
* `connGE_compl_arr`: `conn (F ∖ A) ≥ m` if `m + 2 + dim W i ≤ dim F` for every `i`.
-/

noncomputable section

open Set Metric Module TopologicalSpace
open scoped unitInterval

namespace TopComb.Arrangement

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Finite ι]

/-- The union `⋃ i, (a i + W i)` of affine subspaces. -/
def arr (a : ι → F) (W : ι → Submodule ℝ F) : Set F := {x | ∃ i, x - a i ∈ W i}

omit [Finite ι] [FiniteDimensional ℝ F] in
theorem mem_arr {a : ι → F} {W : ι → Submodule ℝ F} {x : F} :
    x ∈ arr a W ↔ ∃ i, x - a i ∈ W i := Iff.rfl

theorem isClosed_arr (a : ι → F) (W : ι → Submodule ℝ F) : IsClosed (arr a W) := by
  have : arr a W = ⋃ i, (fun x => x - a i) ⁻¹' (W i : Set F) := by
    ext x; simp [arr]
  rw [this]
  exact isClosed_iUnion_of_finite fun i =>
    (W i).isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)

/-- The map `z ↦ z / √(1 + ‖z‖²)` of an inner product space onto its open unit ball. -/
private def toBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z : E) : E :=
  (√(1 + ‖z‖ ^ 2))⁻¹ • z

section Ball

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem differentiable_toBall : Differentiable ℝ (toBall (E := E)) := by
  intro z
  have hn : Differentiable ℝ fun z : E => 1 + ‖z‖ ^ 2 :=
    (differentiable_const _).add ((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero)
  have hpos : ∀ z : E, 0 < 1 + ‖z‖ ^ 2 := fun z => by positivity
  refine DifferentiableAt.smul ?_ differentiableAt_id
  exact ((hn z).sqrt (hpos z).ne').inv (Real.sqrt_pos.mpr (hpos z)).ne'

/-- For `‖y‖ < 1`, the point `z = y / √(1 - ‖y‖²)` has `toBall z = y` and
`1 + ‖z‖² = (1 - ‖y‖²)⁻¹`. -/
private theorem toBall_preimage {y : E} (hy : ‖y‖ < 1) :
    toBall ((√(1 - ‖y‖ ^ 2))⁻¹ • y) = y ∧
      1 + ‖(√(1 - ‖y‖ ^ 2))⁻¹ • y‖ ^ 2 = (1 - ‖y‖ ^ 2)⁻¹ := by
  have hq : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hs : 0 < √(1 - ‖y‖ ^ 2) := Real.sqrt_pos.mpr hq
  have hsq : √(1 - ‖y‖ ^ 2) ^ 2 = 1 - ‖y‖ ^ 2 := Real.sq_sqrt hq.le
  have h2 : 1 + ‖(√(1 - ‖y‖ ^ 2))⁻¹ • y‖ ^ 2 = (1 - ‖y‖ ^ 2)⁻¹ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, mul_pow, inv_pow, hsq]
    field_simp
    ring
  refine ⟨?_, h2⟩
  rw [toBall, h2, Real.sqrt_inv, inv_inv, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

end Ball

omit [FiniteDimensional ℝ F] in
/-- Choice of the vector `v`: avoid the ranges of finitely many differentiable maps from spaces of
smaller dimension. -/
theorem exists_notMem_ranges {κ : ι → Type*} [∀ i, NormedAddCommGroup (κ i)]
    [∀ i, NormedSpace ℝ (κ i)] [∀ i, FiniteDimensional ℝ (κ i)] (Φ : ∀ i, κ i → F)
    (hΦ : ∀ i, Differentiable ℝ (Φ i)) (hdim : ∀ i, finrank ℝ (κ i) < finrank ℝ F) :
    ∃ v : F, ∀ i x, Φ i x ≠ v := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => isEmptyElim i⟩
  have hN : 0 < finrank ℝ F := lt_of_le_of_lt (Nat.zero_le _) (hdim i₀)
  have hle : dimH (⋃ i, range (Φ i)) < finrank ℝ F := by
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (iSup_le fun i => ?_) (?_ : (((finrank ℝ F - 1 : ℕ)) : ENNReal) < _)
    · refine (hΦ i).dimH_range_le.trans ?_
      exact_mod_cast Nat.le_sub_one_of_lt (hdim i)
    · exact_mod_cast Nat.sub_one_lt hN.ne'
  obtain ⟨v, hv⟩ := (dense_compl_of_dimH_lt_finrank hle).nonempty
  refine ⟨v, fun i x hx => hv ?_⟩
  exact mem_iUnion.mpr ⟨i, x, hx⟩

section Main

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (a : ι → F) (W : ι → Submodule ℝ F)

/-- The maps whose ranges `v` has to avoid. -/
private def badMap (G : E → F) (i : ι) (p : E × W i) : F :=
  (1 + ‖p.1‖ ^ 2) • (a i + (p.2 : F) - G (toBall p.1))

omit [Finite ι] [FiniteDimensional ℝ F] in
private theorem differentiable_badMap {G : E → F} (hG : Differentiable ℝ G) (i : ι) :
    Differentiable ℝ (badMap a W G i) := by
  have hn : Differentiable ℝ fun z : E => ‖z‖ ^ 2 :=
    (contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero
  refine ((differentiable_const _).add (hn.comp differentiable_fst)).smul ?_
  refine ((differentiable_const _).add
    ((W i).subtypeL.differentiable.comp differentiable_snd)).sub ?_
  exact hG.comp (differentiable_toBall.comp differentiable_fst)

omit [Finite ι] [FiniteDimensional ℝ F] in
/-- If `v` avoids the ranges of the maps `badMap`, then `G y + (1 - ‖y‖²) • v` avoids the
arrangement for `‖y‖ < 1`. -/
private theorem notMem_arr_of_avoid {G : E → F} {v : F} (hv : ∀ i p, badMap a W G i p ≠ v)
    {y : E} (hy : ‖y‖ < 1) : G y + (1 - ‖y‖ ^ 2) • v ∉ arr a W := by
  rintro ⟨i, hi⟩
  obtain ⟨hr, h2⟩ := toBall_preimage hy
  have hq : 1 - ‖y‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg y]
  refine hv i ⟨(√(1 - ‖y‖ ^ 2))⁻¹ • y, ⟨_, hi⟩⟩ ?_
  simp only [badMap, h2, hr]
  rw [show a i + (G y + (1 - ‖y‖ ^ 2) • v - a i) - G y = (1 - ‖y‖ ^ 2) • v by abel, smul_smul,
    inv_mul_cancel₀ hq, one_smul]

/-- **General position.** If `dim E + dim W i < dim F` for every `i`, then every map from the unit
sphere of `E` to the complement of the arrangement `⋃ i, (a i + W i)` is null-homotopic. -/
theorem nullhomotopic_of_arrangement [FiniteDimensional ℝ E]
    (h : ∀ i, finrank ℝ E + finrank ℝ (W i) < finrank ℝ F)
    (g : C(sphere (0 : E) 1, ↥(arr a W)ᶜ)) : g.Nullhomotopic := by
  have hA : IsClosed (arr a W) := isClosed_arr a W
  let g0 : C(sphere (0 : E) 1, F) := (ContinuousMap.mk Subtype.val continuous_subtype_val).comp g
  have hK : IsCompact (range g0) := isCompact_range g0.continuous
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hA.isOpen_compl
    (by rintro _ ⟨x, rfl⟩; exact (g x).2)
  obtain ⟨e, he⟩ := ContinuousMap.exists_restrict_eq isClosed_sphere g0
  obtain ⟨G, hG, hGe, -⟩ := e.continuous.exists_contDiff_approx 1 (ε := fun _ => δ / 2)
    continuous_const fun _ => half_pos hδ
  have hGd : Differentiable ℝ G := hG.differentiable one_ne_zero
  have heS : ∀ x : sphere (0 : E) 1, e x = g x := fun x => by
    have := congrArg (fun f : C(sphere (0 : E) 1, F) => f x) he
    simpa [g0] using this
  have hnear : ∀ (x : sphere (0 : E) 1) (y : F), dist y (g x) < δ → y ∈ (arr a W)ᶜ :=
    fun x y hy => hsub (mem_thickening_iff.mpr ⟨g0 x, ⟨x, rfl⟩, hy⟩)
  have hGx : ∀ x : sphere (0 : E) 1, dist (G x) (g x) < δ / 2 := fun x => by
    rw [← heS x]; exact hGe x
  obtain ⟨v, hv⟩ := exists_notMem_ranges (κ := fun i => E × W i) (badMap a W G)
    (differentiable_badMap a W hGd) (fun i => by rw [finrank_prod]; exact h i)
  -- the straight-line homotopy from `g` to `G`
  have hmem1 : ∀ p : I × sphere (0 : E) 1,
      (1 - (p.1 : ℝ)) • (g p.2 : F) + (p.1 : ℝ) • G p.2 ∈ (arr a W)ᶜ := by
    rintro ⟨t, x⟩
    refine hnear x _ ?_
    rw [dist_eq_norm, show (1 - (t : ℝ)) • (g x : F) + (t : ℝ) • G x - g x =
      (t : ℝ) • (G x - g x) by module, norm_smul, Real.norm_of_nonneg t.2.1, ← dist_eq_norm]
    calc (t : ℝ) * dist (G x) (g x) ≤ 1 * dist (G x) (g x) :=
          mul_le_mul_of_nonneg_right t.2.2 dist_nonneg
      _ < δ := by linarith [hGx x]
  let Gs : C(sphere (0 : E) 1, ↥(arr a W)ᶜ) :=
    ⟨fun x => ⟨G x, by simpa using hmem1 (1, x)⟩,
      (hG.continuous.comp continuous_subtype_val).subtype_mk fun x => by simpa using hmem1 (1, x)⟩
  have h1 : g.Homotopic Gs := ⟨{
    toFun := fun p => ⟨(1 - (p.1 : ℝ)) • (g p.2 : F) + (p.1 : ℝ) • G p.2, hmem1 p⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ hmem1
      refine ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp (g.continuous.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (hG.continuous.comp (continuous_subtype_val.comp continuous_snd)))
    map_zero_left := fun x => by ext; simp
    map_one_left := fun x => by ext; simp [Gs] }⟩
  -- the contraction of `G` along the rays, shifted by `v`
  have hmem2 : ∀ p : I × sphere (0 : E) 1,
      G ((p.1 : ℝ) • (p.2 : E)) + (1 - (p.1 : ℝ) ^ 2) • v ∈ (arr a W)ᶜ := by
    rintro ⟨t, x⟩
    have hnx : ‖((t : ℝ) • (x : E))‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg t.2.1, norm_eq_of_mem_sphere x, mul_one]
    rcases t.2.2.lt_or_eq with ht | ht
    · have := notMem_arr_of_avoid a W hv (y := (t : ℝ) • (x : E)) (by rw [hnx]; exact ht)
      rwa [hnx] at this
    · simp only [ht, one_smul, one_pow, sub_self, zero_smul, add_zero]
      exact hnear x _ (by linarith [hGx x])
  have h0 : G 0 + v ∈ (arr a W)ᶜ := by
    simpa using notMem_arr_of_avoid a W hv (y := (0 : E)) (by simp)
  let c : ↥(arr a W)ᶜ := ⟨G 0 + v, h0⟩
  have h2 : (ContinuousMap.const (sphere (0 : E) 1) c).Homotopic Gs := ⟨{
    toFun := fun p => ⟨G ((p.1 : ℝ) • (p.2 : E)) + (1 - (p.1 : ℝ) ^ 2) • v, hmem2 p⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ hmem2
      refine (hG.continuous.comp ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd))).add
        ((continuous_const.sub ((continuous_subtype_val.comp continuous_fst).pow 2)).smul
          continuous_const)
    map_zero_left := fun x => by ext; simp [c]
    map_one_left := fun x => by ext; simp [Gs] }⟩
  exact ⟨c, h1.trans h2.symm⟩

/-! ### Connectivity -/

theorem nonempty_compl_arr (h : ∀ i, finrank ℝ (W i) < finrank ℝ F) :
    Nonempty ↥(arr a W)ᶜ := by
  obtain ⟨v, hv⟩ := exists_notMem_ranges (κ := fun i => W i) (fun i w => a i + (w : F))
    (fun i => (differentiable_const _).add (W i).subtypeL.differentiable) h
  refine ⟨⟨v, ?_⟩⟩
  rintro ⟨i, hi⟩
  exact hv i ⟨_, hi⟩ (by simp)

theorem pathConnectedSpace_compl_arr (h : ∀ i, 1 + finrank ℝ (W i) < finrank ℝ F) :
    PathConnectedSpace ↥(arr a W)ᶜ := by
  have hne := nonempty_compl_arr a W fun i => by have := h i; omega
  -- the two points of `S⁰ ⊂ ℝ` go to `x` and `y`
  have hjoin : ∀ x y : ↥(arr a W)ᶜ, Joined x y := by
    intro x y
    let f : sphere (0 : ℝ) 1 → ↥(arr a W)ᶜ := fun p => if 0 < (p : ℝ) then x else y
    have hsph : ∀ p : sphere (0 : ℝ) 1, (p : ℝ) = 1 ∨ (p : ℝ) = -1 := fun p => by
      have := norm_eq_of_mem_sphere p
      rw [Real.norm_eq_abs] at this
      rcases abs_eq (zero_le_one) |>.mp this with h | h <;> simp [h]
    have hf : IsLocallyConstant f := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro p
      rcases hsph p with hp | hp
      · have : ∀ᶠ q : sphere (0 : ℝ) 1 in nhds p, 0 < (q : ℝ) :=
          (isOpen_Ioi.preimage continuous_subtype_val).mem_nhds
            (show (0 : ℝ) < p by rw [hp]; norm_num)
        filter_upwards [this] with q hq
        simp [f, hq, hp]
      · have : ∀ᶠ q : sphere (0 : ℝ) 1 in nhds p, (q : ℝ) < 0 :=
          (isOpen_Iio.preimage continuous_subtype_val).mem_nhds
            (show (p : ℝ) < 0 by rw [hp]; norm_num)
        filter_upwards [this] with q hq
        simp [f, hq.not_gt, hp]
    let g : C(sphere (0 : ℝ) 1, ↥(arr a W)ᶜ) := ⟨f, hf.continuous⟩
    obtain ⟨c, ⟨H⟩⟩ := nullhomotopic_of_arrangement a W
      (fun i => by rw [Module.finrank_self]; exact h i) g
    have hj : ∀ p, Joined (g p) c := fun p =>
      ⟨{ toFun := fun t => H (t, p)
         continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
         source' := by simp
         target' := by simp }⟩
    let p1 : sphere (0 : ℝ) 1 := ⟨1, by simp⟩
    let p2 : sphere (0 : ℝ) 1 := ⟨-1, by simp⟩
    have h1 : g p1 = x := by simp [g, f, p1]
    have h2 : g p2 = y := by simp [g, f, p2]
    rw [← h1, ← h2]
    exact (hj p1).trans (hj p2).symm
  exact ⟨hne, hjoin⟩

theorem subsingleton_homotopyGroup_compl_arr {k : ℕ} [NeZero k]
    (h : ∀ i, k + 1 + finrank ℝ (W i) < finrank ℝ F) (x : ↥(arr a W)ᶜ) :
    Subsingleton (HomotopyGroup (Fin k) ↥(arr a W)ᶜ x) := by
  have hone : ∀ q : HomotopyGroup (Fin k) ↥(arr a W)ᶜ x, q = 1 := by
    refine Quotient.ind fun p => ?_
    refine (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere p).mpr ?_
    exact nullhomotopic_of_arrangement a W
      (fun i => by rw [finrank_euclideanSpace_fin]; exact h i) _
  exact ⟨fun q r => (hone q).trans (hone r).symm⟩

/-- **Complements of arrangements of codimension at least `m + 2` are `m`-connected.** -/
theorem connGE_compl_arr (m : ℤ) (h : ∀ i, m + 2 + finrank ℝ (W i) ≤ finrank ℝ F) :
    ConnGE ↥(arr a W)ᶜ m := by
  rcases lt_or_ge m (-1) with hm | hm
  · exact connGE_of_le_neg_two (by omega)
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = (n : ℤ) - 1 := ⟨(m + 1).toNat, by omega⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact connGE_neg_one_iff.mpr (nonempty_compl_arr a W fun i => by have := h i; omega)
  refine ConnectedCover.ConnectedBelow.connGE ⟨?_, fun k hk0 hkn x => ?_⟩
  · exact pathConnectedSpace_compl_arr a W fun i => by have := h i; omega
  · have : NeZero k := ⟨by omega⟩
    exact subsingleton_homotopyGroup_compl_arr a W (fun i => by have := h i; omega) x

end Main

end TopComb.Arrangement
