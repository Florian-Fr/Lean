module

public import TopComb.Dimension.DifferentiableImages
public import TopComb.Index.Conn
public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Complements of differentiable images of small dimension

Let `F` be a finite-dimensional real normed space and `Z ⊆ F` a closed set covered by countably many
differentiable images of subsets of `ℝᵈ` (`TopComb.IsDiffImage`), for example the image of a compact
`d`-dimensional manifold under a differentiable map. If `m + 2 + d ≤ dim F`, then `F ∖ Z` is
`m`-connected (`TopComb.IsDiffImage.isConnBelow_compl`). For finite unions of affine subspaces this
is `TopComb.Arrangement.connGE_compl_arr`.

The proof is by general position. A map `g : Sᵏ → F ∖ Z` with `k ≤ m` is moved to a differentiable
map `G`, and `x ↦ G (t • x) + (1 - t²) • v` contracts it in `F ∖ Z` for every `v` outside the set of
all `(1 - ‖y‖²)⁻¹ • (z - G y)` with `‖y‖ < 1` and `z ∈ Z`, a differentiable image of dimension
`k + 1 + d`.

For a closed subset `A` of the unit sphere of `V` which is a differentiable image of dimension `k`,
the complement `S(V) ∖ A` is homotopy equivalent to the complement of the cone over `A`, a
differentiable image of dimension `k + 1`. Hence `S(V) ∖ A` is `m`-connected if
`m + 2 + k < dim V` (`TopComb.IsDiffImage.isConnBelow_sphere_compl`). The statement is given in
terms of the dimension `d` of the cone, so that `A = ∅` corresponds to `d = 0`.
-/

@[expose] public section

noncomputable section

open Set Metric Module TopologicalSpace
open scoped unitInterval

namespace TopComb

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {d : ℕ} {Z : Set F}

/-- **General position.** If `Z` is a closed differentiable image of dimension `d` and
`dim E + d < dim F`, then every map from the unit sphere of `E` to `F ∖ Z` is null-homotopic. -/
theorem IsDiffImage.nullhomotopic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hZ : IsDiffImage d Z) (hZc : IsClosed Z)
    (h : finrank ℝ E + d < finrank ℝ F) (g : C(sphere (0 : E) 1, ↥Zᶜ)) : g.Nullhomotopic := by
  let g0 : C(sphere (0 : E) 1, F) := (ContinuousMap.mk Subtype.val continuous_subtype_val).comp g
  have hK : IsCompact (range g0) := isCompact_range g0.continuous
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hZc.isOpen_compl
    (by rintro _ ⟨x, rfl⟩; exact (g x).2)
  obtain ⟨e, he⟩ := ContinuousMap.exists_restrict_eq isClosed_sphere g0
  obtain ⟨G, hG, hGe, -⟩ := e.continuous.exists_contDiff_approx 1 (ε := fun _ => δ / 2)
    continuous_const fun _ => half_pos hδ
  have hGd : Differentiable ℝ G := hG.differentiable one_ne_zero
  have heS : ∀ x : sphere (0 : E) 1, e x = g x := fun x => by
    have := congrArg (fun f : C(sphere (0 : E) 1, F) => f x) he
    simpa [g0] using this
  have hnear : ∀ (x : sphere (0 : E) 1) (y : F), dist y (g x) < δ → y ∈ Zᶜ :=
    fun x y hy => hsub (mem_thickening_iff.mpr ⟨g0 x, ⟨x, rfl⟩, hy⟩)
  have hGx : ∀ x : sphere (0 : E) 1, dist (G x) (g x) < δ / 2 := fun x => by
    rw [← heS x]; exact hGe x
  -- a vector `v` avoiding the bad set
  obtain ⟨v, hv, -⟩ : ∃ v ∉ (fun p : E × F => (1 - ‖p.1‖ ^ 2)⁻¹ • (p.2 - G p.1)) ''
      (ball (0 : E) 1 ×ˢ Z), v ≠ 0 := by
    refine (((isDiffImage_of_finrank_le le_rfl (ball (0 : E) 1)).prod hZ).image ?_).exists_notMem h
    have hn : Differentiable ℝ fun p : E × F => 1 - ‖p.1‖ ^ 2 :=
      (differentiable_const _).sub (((contDiff_norm_sq ℝ (n := 1)).differentiable
        one_ne_zero).comp differentiable_fst)
    refine DifferentiableOn.smul (fun p hp => (hn p).differentiableWithinAt.inv ?_)
      (differentiable_snd.sub (hGd.comp differentiable_fst)).differentiableOn
    have h1 : ‖p.1‖ < 1 := by simpa using hp.1
    nlinarith [norm_nonneg p.1]
  have hav : ∀ y : E, ‖y‖ < 1 → G y + (1 - ‖y‖ ^ 2) • v ∈ Zᶜ := fun y hy hyZ => by
    have hq : 1 - ‖y‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg y]
    refine hv ⟨(y, _), ⟨by simpa using hy, hyZ⟩, ?_⟩
    simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hq, one_smul]
  -- the straight-line homotopy from `g` to `G`
  have hmem1 : ∀ p : I × sphere (0 : E) 1,
      (1 - (p.1 : ℝ)) • (g p.2 : F) + (p.1 : ℝ) • G p.2 ∈ Zᶜ := by
    rintro ⟨t, x⟩
    refine hnear x _ ?_
    rw [dist_eq_norm, show (1 - (t : ℝ)) • (g x : F) + (t : ℝ) • G x - g x =
      (t : ℝ) • (G x - g x) by module, norm_smul, Real.norm_of_nonneg t.2.1, ← dist_eq_norm]
    calc (t : ℝ) * dist (G x) (g x) ≤ 1 * dist (G x) (g x) :=
          mul_le_mul_of_nonneg_right t.2.2 dist_nonneg
      _ < δ := by linarith [hGx x]
  let Gs : C(sphere (0 : E) 1, ↥Zᶜ) :=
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
      G ((p.1 : ℝ) • (p.2 : E)) + (1 - (p.1 : ℝ) ^ 2) • v ∈ Zᶜ := by
    rintro ⟨t, x⟩
    have hnx : ‖((t : ℝ) • (x : E))‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg t.2.1, norm_eq_of_mem_sphere x, mul_one]
    rcases t.2.2.lt_or_eq with ht | ht
    · have := hav ((t : ℝ) • (x : E)) (by rw [hnx]; exact ht)
      rwa [hnx] at this
    · simp only [ht, one_smul, one_pow, sub_self, zero_smul, add_zero]
      exact hnear x _ (by linarith [hGx x])
  have h0 : G 0 + v ∈ Zᶜ := by simpa using hav (0 : E) (by simp)
  let c : ↥Zᶜ := ⟨G 0 + v, h0⟩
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

/-- **Complements of differentiable images.** If `Z` is a closed differentiable image of dimension
`d` and `n + d < dim F`, then `F ∖ Z` is `(n - 1)`-connected. -/
theorem IsDiffImage.isConnBelow_compl (hZ : IsDiffImage d Z) (hZc : IsClosed Z) {n : ℕ}
    (h : n + d < finrank ℝ F) : IsConnBelow n ↥Zᶜ := by
  obtain ⟨v, hv, -⟩ := hZ.exists_notMem (by omega)
  refine ⟨⟨v, hv⟩, fun x k hk => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · -- the two points of `S⁰ ⊂ ℝ` go to `x` and `y`
    have hjoin : ∀ x y : ↥Zᶜ, Joined x y := fun x y => by
      let f : sphere (0 : ℝ) 1 → ↥Zᶜ := fun p => if 0 < (p : ℝ) then x else y
      have hsph : ∀ p : sphere (0 : ℝ) 1, (p : ℝ) = 1 ∨ (p : ℝ) = -1 := fun p => by
        have := norm_eq_of_mem_sphere p
        rw [Real.norm_eq_abs] at this
        exact (abs_eq zero_le_one).1 this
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
      let g : C(sphere (0 : ℝ) 1, ↥Zᶜ) := ⟨f, hf.continuous⟩
      obtain ⟨c, ⟨H⟩⟩ := hZ.nullhomotopic hZc (by rw [Module.finrank_self]; omega) g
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
    have : PathConnectedSpace ↥Zᶜ := ⟨⟨x⟩, hjoin⟩
    exact (HomotopyGroup.pi0EquivZerothHomotopy (x := x)).subsingleton
  · have : NeZero k := ⟨by omega⟩
    have hone : ∀ q : HomotopyGroup (Fin k) ↥Zᶜ x, q = 1 := by
      refine Quotient.ind fun p => ?_
      refine (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere p).mpr ?_
      exact hZ.nullhomotopic hZc (by rw [finrank_euclideanSpace_fin]; omega) _
    exact ⟨fun q r => (hone q).trans (hone r).symm⟩

/-! ### Complements in spheres -/

section Sphere

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {A : Set (sphere (0 : V) 1)}

/-- The cone `{0} ∪ {t a | t > 0, a ∈ A}` over a subset `A` of the unit sphere. -/
def linearCone (A : Set (sphere (0 : V) 1)) : Set V :=
  {x | x = 0 ∨ ∃ a ∈ A, x = ‖x‖ • (a : V)}

theorem coe_mem_linearCone {x : sphere (0 : V) 1} : (x : V) ∈ linearCone A ↔ x ∈ A := by
  constructor
  · rintro (h | ⟨a, ha, h⟩)
    · exact absurd h (ne_zero_of_mem_unit_sphere x)
    · rw [norm_eq_of_mem_sphere, one_smul] at h
      rwa [Subtype.ext h]
  · exact fun h => Or.inr ⟨x, h, by rw [norm_eq_of_mem_sphere, one_smul]⟩

theorem smul_mem_linearCone {x : V} {t : ℝ} (ht : 0 < t) : t • x ∈ linearCone A ↔ x ∈ linearCone A := by
  have key : ∀ {x : V} {t : ℝ}, 0 < t → x ∈ linearCone A → t • x ∈ linearCone A := by
    rintro x t ht (h | ⟨a, ha, h⟩)
    · exact Or.inl (by rw [h, smul_zero])
    · refine Or.inr ⟨a, ha, ?_⟩
      rw [norm_smul, Real.norm_of_nonneg ht.le, mul_smul, ← h]
  refine ⟨fun h => ?_, key ht⟩
  simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using key (inv_pos.2 ht) h

theorem isClosed_linearCone (hA : IsClosed A) : IsClosed (linearCone A) := by
  rw [← isOpen_compl_iff]
  have h0 : ∀ x : {x : V // x ≠ 0}, ‖x.1‖⁻¹ • x.1 ∈ sphere (0 : V) 1 := fun x => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 x.2)]
  let r : {x : V // x ≠ 0} → sphere (0 : V) 1 := fun x => ⟨‖x.1‖⁻¹ • x.1, h0 x⟩
  have hr : Continuous r := ((continuous_subtype_val.norm.inv₀ fun x =>
    norm_ne_zero_iff.2 x.2).smul continuous_subtype_val).subtype_mk _
  have he : (linearCone A)ᶜ = Subtype.val '' (r ⁻¹' Aᶜ) := by
    ext x
    constructor
    · intro hx
      have hx0 : x ≠ 0 := fun h => hx (Or.inl h)
      refine ⟨⟨x, hx0⟩, fun h => hx ?_, rfl⟩
      rw [← smul_mem_linearCone (inv_pos.2 (norm_pos_iff.2 hx0))]
      exact coe_mem_linearCone.2 h
    · rintro ⟨x, hx, rfl⟩ h
      rw [← smul_mem_linearCone (inv_pos.2 (norm_pos_iff.2 x.2))] at h
      exact hx (coe_mem_linearCone.1 h)
  rw [he]
  exact isOpen_ne.isOpenMap_subtype_val _ (hA.isOpen_compl.preimage hr)

/-- The cone over a `d`-dimensional differentiable image has dimension `d + 1`. -/
theorem IsDiffImage.linearCone (hA : IsDiffImage d ((↑) '' A : Set V)) :
    IsDiffImage (d + 1) (linearCone A) := by
  have h1 := ((isDiffImage_of_finrank_le (F := ℝ) (d := 1) (by simp) univ).prod hA).image
    (Φ := fun p => p.1 • p.2) (differentiable_fst.smul differentiable_snd).differentiableOn
  rw [add_comm] at h1
  refine (((isDiffImage_singleton (0 : V)).mono_dim (Nat.zero_le _)).union h1).mono ?_
  rintro x (rfl | ⟨a, ha, h⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨(‖x‖, a), ⟨mem_univ _, a, ha, rfl⟩, h.symm⟩

theorem isDiffImage_linearCone_empty : IsDiffImage 0 (linearCone (∅ : Set (sphere (0 : V) 1))) :=
  (isDiffImage_singleton (0 : V)).mono (by rintro x (rfl | ⟨a, ha, -⟩); exacts [rfl, ha.elim])

theorem norm_pos_of_mem_compl_linearCone (x : ↥(TopComb.linearCone A)ᶜ) : 0 < ‖(x : V)‖ :=
  norm_pos_iff.2 fun h => x.2 (Or.inl h)

/-- The inclusion of `S(V) ∖ A` into the complement of the cone over `A`. -/
def complToComplConeOver (A : Set (sphere (0 : V) 1)) : C(↥Aᶜ, ↥(TopComb.linearCone A)ᶜ) :=
  ⟨fun x => ⟨(x.1 : V), fun h => x.2 (coe_mem_linearCone.1 h)⟩, by fun_prop⟩

theorem inv_norm_smul_mem_unitSphere {x : V} (hx : 0 < ‖x‖) : ‖x‖⁻¹ • x ∈ sphere (0 : V) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx.ne']

theorem inv_norm_smul_mem_compl (x : ↥(TopComb.linearCone A)ᶜ) :
    (⟨‖(x : V)‖⁻¹ • (x : V), inv_norm_smul_mem_unitSphere (norm_pos_of_mem_compl_linearCone x)⟩ :
      sphere (0 : V) 1) ∈ Aᶜ := fun h => x.2 <| by
  rw [← smul_mem_linearCone (inv_pos.2 (norm_pos_of_mem_compl_linearCone x))]
  exact coe_mem_linearCone.2 h

/-- The radial projection of the complement of the cone over `A` to `S(V) ∖ A`. -/
def complConeOverToCompl (A : Set (sphere (0 : V) 1)) : C(↥(TopComb.linearCone A)ᶜ, ↥Aᶜ) where
  toFun x := ⟨_, inv_norm_smul_mem_compl x⟩
  continuous_toFun := (((continuous_subtype_val.norm.inv₀ fun x =>
    (norm_pos_of_mem_compl_linearCone x).ne').smul continuous_subtype_val).subtype_mk _).subtype_mk _

/-- The complement of `A` in the unit sphere is homotopy equivalent to the complement of the cone
over `A`. -/
def complConeOverHomotopyEquiv (A : Set (sphere (0 : V) 1)) :
    ContinuousMap.HomotopyEquiv ↥Aᶜ ↥(TopComb.linearCone A)ᶜ where
  toFun := complToComplConeOver A
  invFun := complConeOverToCompl A
  left_inv := by
    rw [show (complConeOverToCompl A).comp (complToComplConeOver A) = ContinuousMap.id _ from
      ContinuousMap.ext fun x => Subtype.ext (Subtype.ext ?_)]
    change ‖(x.1 : V)‖⁻¹ • (x.1 : V) = x.1
    rw [norm_eq_of_mem_sphere, inv_one, one_smul]
  right_inv := by
    have h0 : ∀ x : ↥(TopComb.linearCone A)ᶜ, 0 < ‖x.1‖ := norm_pos_of_mem_compl_linearCone
    have hs : ∀ p : I × ↥(TopComb.linearCone A)ᶜ, 0 < (1 - (p.1 : ℝ)) * ‖p.2.1‖⁻¹ + p.1 := by
      rintro ⟨t, x⟩
      have h1 := inv_pos.2 (h0 x)
      rcases t.2.1.lt_or_eq with ht | ht
      · have := mul_nonneg (sub_nonneg.2 t.2.2) h1.le
        change 0 < (1 - (t : ℝ)) * ‖x.1‖⁻¹ + t
        linarith
      · change 0 < (1 - (t : ℝ)) * ‖x.1‖⁻¹ + t
        rw [← ht]
        simpa using h1
    exact ⟨{
      toFun := fun p => ⟨((1 - (p.1 : ℝ)) * ‖p.2.1‖⁻¹ + p.1) • p.2.1, fun h =>
        p.2.2 ((smul_mem_linearCone (hs p)).1 h)⟩
      continuous_toFun := by
        have h1 : Continuous fun p : I × ↥(TopComb.linearCone A)ᶜ => ‖p.2.1‖⁻¹ :=
          (by fun_prop : Continuous fun p : I × ↥(TopComb.linearCone A)ᶜ => ‖p.2.1‖).inv₀
            fun p => (h0 p.2).ne'
        exact (Continuous.smul (by fun_prop) (by fun_prop)).subtype_mk _
      map_zero_left := fun x => Subtype.ext (by
        simp [complToComplConeOver, complConeOverToCompl])
      map_one_left := fun x => Subtype.ext (by simp) }⟩

/-- **Complements in spheres.** Let `A` be a closed subset of the unit sphere of `V` whose cone is a
differentiable image of dimension `d`. If `n + d < dim V`, then `S(V) ∖ A` is
`(n - 1)`-connected. -/
theorem IsDiffImage.isConnBelow_sphere_compl [FiniteDimensional ℝ V]
    (hA : IsDiffImage d (TopComb.linearCone A)) (hAc : IsClosed A) {n : ℕ}
    (h : n + d < finrank ℝ V) : IsConnBelow n ↥Aᶜ :=
  (IsConnBelow.homotopyEquiv_iff (complConeOverHomotopyEquiv A) n).2
    (hA.isConnBelow_compl (isClosed_linearCone hAc) h)

end Sphere

end TopComb
