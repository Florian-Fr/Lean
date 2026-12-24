module

public import TopComb.TransformationGroups.SigmaHomology.PlumbingOrbitMap
public import TopComb.TransformationGroups.KnotSpaceHalfBallTheorem
public import TopComb.TransformationGroups.PlumbingChainTheorem

/-!
# The plumbing as a locally smooth `O(n)`-space over the half ball

For Exercise V.5 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 294, with the remark on p. 286: for `k ≥ 2`, `n ≥ 2` the plumbing `P^{2n}(A_{k-1})` is a
locally smooth `O(n)`-space over `(D³₊, B², A)`, where `A` consists of `k` points of the spherical
part `B²` of the boundary, and the part over the flat part `D²` of the boundary is `Σ_k^{2n-1}`.

* `HalfBall.isLocallySmoothWithBoundary_of_slices`: a space over `(D³₊, B², A)`, with `A` finite, is
  locally smooth with boundary the part over `D²` if it has linear slices at the points over `A`.
* `Plumbing.exists_isLinearSlice`: linear slices of the plumbing at the fixed points of `O(n)`.
* `exists_spaceOver_plumbing`: the theorem.
-/

@[expose] public section

noncomputable section

open MulAction Matrix Metric Set Function Topology Module TopologicalSpace

open scoped RealInnerProductSpace

namespace TopComb

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-! ### Slices over the half ball -/

/-- **Charts from open sets of a vector space.** A continuous map `i : U → Y` of an open set `U` of
`E`, with open range and a continuous left inverse, gives charts of `Y` with prescribed points. -/
theorem exists_isOpenEmbedding_of_isOpen {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace Y] (h : finrank ℝ F = finrank ℝ E) {U : Set E} (hU : IsOpen U) {i : U → Y}
    (hi : Continuous i) {j : Y → E} (hj : Continuous j) (hij : ∀ u, j (i u) = u)
    (hr : IsOpen (range i)) (u : U) (y : F) :
    ∃ f : C(F, Y), IsOpenEmbedding f ∧ f y = i u ∧ ∀ x, f x ∈ range i := by
  obtain ⟨f, hf, hfy⟩ := exists_chart_at (E := E) (F := F) (M := (⟨U, hU⟩ : Opens E)) h u y
  have h₁ : IsEmbedding (j ∘ i) := (funext hij : j ∘ i = Subtype.val) ▸ IsEmbedding.subtypeVal
  have h₂ : IsOpenEmbedding i := ⟨.of_comp hi hj h₁, hr⟩
  exact ⟨⟨fun x => i (f x), hi.comp f.continuous⟩, h₂.comp hf, congrArg i hfy,
    fun x => ⟨_, rfl⟩⟩

namespace HalfBall

variable {n : ℕ} {A : Set HalfBall}

/-- **Linear slices over the points off `A` with `z > 0`.** -/
theorem exists_isLinearSlice_of_notMem (hn : 2 ≤ n) {S : C(HalfBall, gramCone)} (hAc : A ⊆ cap)
    (hAcl : IsClosed A) (h : IsGramFamily cap A S) (p : GramSpace hn S)
    (hp : 0 < (Pullback.fst _ p).1.2) (hpA : Pullback.fst _ p ∉ A) :
    ∃ F : Set (GramSpace hn S), IsLinearSlice (orthogonalGroup (Fin n) ℝ) p F := by
  have hb (b : cap) : collar.bottom b = (b : HalfBall) := DFunLike.congr_fun collar_bottom b
  have h₁ : range collar.bottom = cap := by rw [funext hb]; exact Subtype.range_val
  have h₂ : collar.bottom '' ((↑) ⁻¹' A : Set cap) = A := by
    rw [funext hb]
    exact (Subtype.image_preimage_coe _ _).trans (inter_eq_right.2 hAc)
  have h' : IsGramFamily (range collar.bottom) (collar.bottom '' ((↑) ⁻¹' A : Set cap)) S := by
    rwa [h₁, h₂]
  generalize hx : Pullback.fst _ p = x at hp hpA
  by_cases hc : x ∈ cap
  · have hs (w : ℂ) (hw : ‖w‖ < 1) : sqNorm (w, √(1 - ‖w‖ ^ 2)) = 1 := by
      rw [sqNorm, Real.sq_sqrt (by nlinarith [norm_nonneg w]), add_sub_cancel]
    let P (w : Metric.ball (0 : ℂ) 1) : HalfBall :=
      ⟨(w.1, √(1 - ‖w.1‖ ^ 2)), (hs _ (mem_ball_zero_iff.1 w.2)).le, Real.sqrt_nonneg _⟩
    have hP : Continuous P := by fun_prop
    have hP₀ (w) : 0 < (P w).1.2 :=
      Real.sqrt_pos.2 (by nlinarith [mem_ball_zero_iff.1 w.2, norm_nonneg w.1])
    have hPr {y : HalfBall} (hy : y ∈ cap) (hy₀ : 0 < y.1.2) : ∃ w, P w = y := by
      have hy' : ‖y.1.1‖ ^ 2 + y.1.2 ^ 2 = 1 := hy
      refine ⟨⟨y.1.1, mem_ball_zero_iff.2 ((sq_lt_one_iff₀ (norm_nonneg _)).1 (by nlinarith))⟩,
        Subtype.ext (Prod.ext rfl ?_)⟩
      change √(1 - ‖y.1.1‖ ^ 2) = y.1.2
      rw [← hy', add_sub_cancel_left, Real.sqrt_sq hy₀.le]
    let U : Set ℂ := Subtype.val '' {w | P w ∉ A}
    have hU : IsOpen U := isOpen_ball.isOpenMap_subtype_val _ (hAcl.isOpen_compl.preimage hP)
    have hU₁ (w : U) : ‖w.1‖ < 1 := by
      obtain ⟨_, v, -, rfl⟩ := w
      exact mem_ball_zero_iff.1 v.2
    let i (w : U) : cap := ⟨P ⟨w, mem_ball_zero_iff.2 (hU₁ w)⟩, hs _ (hU₁ w)⟩
    have hiA (w : U) : (i w : HalfBall) ∉ A := by
      obtain ⟨_, v, hv, rfl⟩ := w
      exact hv
    have hi : Continuous i := by fun_prop
    have hir : range i = {y : cap | 0 < y.1.1.2 ∧ (y : HalfBall) ∉ A} := by
      ext y
      refine ⟨fun ⟨w, hw⟩ => hw ▸ ⟨hP₀ _, hiA w⟩, fun ⟨hy, hyA⟩ => ?_⟩
      obtain ⟨w, hw⟩ := hPr y.2 hy
      exact ⟨⟨w, w, by change P w ∉ A; rwa [hw], rfl⟩, Subtype.ext hw⟩
    obtain ⟨w, hw⟩ : (⟨x, hc⟩ : cap) ∈ range i := hir ▸ ⟨hp, hpA⟩
    obtain ⟨f, hf, hfx, hfr⟩ := exists_isOpenEmbedding_of_isOpen
      (F := EuclideanSpace ℝ (Fin 0) × ℂ) (by simp) hU hi (j := fun y => y.1.1.1) (by fun_prop)
      (fun _ => rfl) (hir ▸ (isOpen_lt continuous_const (continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val))).inter (hAcl.isOpen_compl.preimage
          continuous_subtype_val)) w (0, 1)
    refine collar.exists_isLinearSlice_boundary hn h' hf (fun y => ?_) p ?_
    · obtain ⟨v, hv⟩ := hfr y
      exact hv ▸ hiA v
    · rw [hx, hb, hfx, hw]
  · let U : Set (ℂ × ℝ) := {y | sqNorm y < 1 ∧ 0 < y.2}
    have hU : IsOpen U := (isOpen_lt continuous_sqNorm continuous_const).inter
      (isOpen_lt continuous_const continuous_snd)
    let i (y : U) : HalfBall := ⟨y, y.2.1.le, y.2.2.le⟩
    have hir : range i = Subtype.val ⁻¹' U := by
      ext y
      exact ⟨fun ⟨u, hu⟩ => hu ▸ u.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
    obtain ⟨f, hf, hfx, hfr⟩ := exists_isOpenEmbedding_of_isOpen
      (F := EuclideanSpace ℝ (Fin 0) × ℝ × ℂ) (by simp [add_comm]) hU (i := i) (by fun_prop)
      continuous_subtype_val (fun _ => rfl) (hir ▸ hU.preimage continuous_subtype_val)
      ⟨x.1, lt_of_le_of_ne x.2.1 hc, hp⟩ (0, 1, 0)
    refine collar.exists_isLinearSlice_interior hn h' hf (fun y hy => ?_) p (hx.trans hfx.symm)
    obtain ⟨v, hv⟩ := hfr y
    rw [h₁, ← hv] at hy
    exact v.2.1.ne hy

/-- **Local smoothness over the half ball.** An `O(n)`-space over `(D³₊, B², A)`, with `A` a finite
subset of `{z > 0}`, is locally smooth with boundary the part over `D²` if it has linear slices at
the points over `A`. -/
theorem isLocallySmoothWithBoundary_of_slices (hn : 2 ≤ n) (hfin : A.Finite) (hAc : A ⊆ cap)
    (hz : ∀ a ∈ A, 0 < (a : HalfBall).1.2) {W : Type} [TopologicalSpace W] [T2Space W]
    [MulAction (orthogonalGroup (Fin n) ℝ) W] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W]
    (s : SpaceOver (knotStructure n cap A) W)
    (hs : ∀ w, s.proj w ∈ A → ∃ F : Set W, IsLinearSlice (orthogonalGroup (Fin n) ℝ) w F) :
    IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) W (s.proj ⁻¹' flat) := by
  obtain ⟨_, ⟨oS⟩, ⟨oA⟩⟩ := exists_orientations hfin
  have hA := (finite_plus hfin).isClosed
  obtain ⟨S, h, e⟩ := exists_family hn hA hz oS oA hAc hfin.isClosed s
  have : T2Space (GramSpace hn S) := inferInstanceAs (T2Space (Subtype _))
  have hu := (exists_slices_iff hA hz oS oA hn h hAc hfin.isClosed).1 fun p hp => by
    by_cases hpA : Pullback.fst _ p ∈ A
    · exact e.symm.exists_isLinearSlice (fun w hw => hs w (hw ▸ hpA)) (w := p) rfl
    · exact exists_isLinearSlice_of_notMem hn hAc hfin.isClosed h p hp hpA
  exact ((locallySmooth_iff hn hA hz oS oA hfin hAc h s e _).2 ⟨fun a => hu _ a.2, rfl⟩).1

end HalfBall

/-! ### Slices at the fixed points of the plumbing -/

namespace Plumbing

variable {n m : ℕ}

/-- **Linear slices from charts at the fixed points.** -/
theorem exists_isLinearSlice_of_chart (hn : 2 ≤ n) {i : Fin m}
    {φ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      TangentDisk n} (hφ : Continuous φ) (hφi : Injective φ)
    (hφe : ∀ (A : orthogonalGroup (Fin n) ℝ) x y,
      φ (TangentDisk.ballSmul A x, TangentDisk.ballSmul A y) = A • φ (x, y))
    {C ε η : ℝ} (hε : ε ^ 2 = 1) (hη : η ^ 2 = 1)
    (h : ∀ x y, coord (mk (i, φ (x, y))) =
      (C + ε * (‖y.1‖ ^ 2 - ‖x.1‖ ^ 2), 2 * ‖x.1‖ * ‖y.1‖, η * (2 * ⟪x.1, y.1⟫))) :
    ∃ F : Set (Plumbing n m), IsLinearSlice (orthogonalGroup (Fin n) ℝ)
      (mk (i, φ (⟨0, by simp⟩, ⟨0, by simp⟩))) F := by
  let V := EuclideanSpace ℝ (Fin n)
  have hab : |ε| = 1 :=
    (pow_eq_one_iff_of_nonneg (abs_nonneg ε) two_ne_zero).1 ((sq_abs ε).trans hε)
  let b (v : V) : closedBall (0 : V) 1 := ⟨Homeomorph.unitBall v,
    ball_subset_closedBall (Homeomorph.unitBall v).2⟩
  have hb : IsEmbedding b := (IsEmbedding.inclusion ball_subset_closedBall).comp
    Homeomorph.unitBall.isEmbedding
  have hb₁ (v : V) : ‖(b v).1‖ < 1 := mem_ball_zero_iff.1 (Homeomorph.unitBall v).2
  have hb₂ {x : closedBall (0 : V) 1} (hx : ‖x.1‖ < 1) : ∃ v, b v = x := by
    obtain ⟨v, hv⟩ := Homeomorph.unitBall.surjective (⟨x, mem_ball_zero_iff.2 hx⟩ : ball (0 : V) 1)
    exact ⟨v, Subtype.ext (congrArg (fun u : ball (0 : V) 1 => (u : V)) hv)⟩
  have hb₃ (A : orthogonalGroup (Fin n) ℝ) (v : V) : b (A • v) = TangentDisk.ballSmul A (b v) := by
    refine Subtype.ext ?_
    change OpenPartialHomeomorph.univUnitBall (A • v) =
      A • OpenPartialHomeomorph.univUnitBall v
    rw [OpenPartialHomeomorph.univUnitBall_apply, OpenPartialHomeomorph.univUnitBall_apply,
      norm_orthogonalGroup_smul, orthogonalGroup_smul_real_smul]
  have hb₀ : b 0 = ⟨0, by simp⟩ := Subtype.ext Homeomorph.coe_unitBall_apply_zero
  let ψ (v : ModelSpace (EuclideanSpace ℝ (Fin 0)) n) : Plumbing n m := mk (i, φ (b v.2.1, b v.2.2))
  have hψe (A : orthogonalGroup (Fin n) ℝ) (v) : ψ (A • v) = A • ψ v := by
    change mk (i, φ (b (A • v.2.1), b (A • v.2.2))) = mk (i, A • φ (b v.2.1, b v.2.2))
    rw [hb₃, hb₃, hφe]
  have hψ : IsOpenEmbedding ψ := by
    constructor
    · have h₁ : Topology.IsClosedEmbedding fun q => mk (i, φ q) := by
        refine (continuous_mk.comp (continuous_const.prodMk hφ)).isClosedEmbedding fun q q' hq => ?_
        rcases mk_eq_iff.1 hq with h | h | h
        · exact hφi (congrArg Prod.snd h)
        · exact absurd h.1 (Nat.succ_ne_self _)
        · exact absurd h.1 (Nat.succ_ne_self _)
      exact h₁.isEmbedding.comp ((hb.prodMap hb).comp
        (Homeomorph.uniqueProd (EuclideanSpace ℝ (Fin 0)) (FramePair n)).isEmbedding)
    · have h₁ : range ψ = {z | |(coord z).1 - C| < 1 - (coord z).2.1 ^ 2 / 4} := by
        ext z
        constructor
        · rintro ⟨v, rfl⟩
          have hx := (sq_lt_one_iff₀ (norm_nonneg _)).2 (hb₁ v.2.1)
          have hy := (sq_lt_one_iff₀ (norm_nonneg _)).2 (hb₁ v.2.2)
          have hx₀ := sq_nonneg ‖(b v.2.1).1‖
          have hy₀ := sq_nonneg ‖(b v.2.2).1‖
          change |(coord (mk (i, _))).1 - C| < 1 - (coord (mk (i, _))).2.1 ^ 2 / 4
          rw [h, add_sub_cancel_left, abs_mul, hab, one_mul]
          exact abs_lt.2 ⟨by dsimp only; nlinarith, by dsimp only; nlinarith⟩
        · intro hz
          have hz : |(coord z).1 - C| < 1 - (coord z).2.1 ^ 2 / 4 := hz
          have hd : |ε * ((coord z).1 - C)| < 1 - (coord z).2.1 ^ 2 / 4 := by
            rwa [abs_mul, hab, one_mul]
          obtain ⟨x, y, h₁, h₂, h₃, h₄⟩ := exists_ball_pair hn (u := η * (coord z).2.2)
            (coord_mem z).1 (by rw [mul_pow, hη, one_mul]; exact (coord_mem z).2.2.1) hd.le
          obtain ⟨v, hv⟩ := hb₂ (h₄ hd).1
          obtain ⟨w, hw⟩ := hb₂ (h₄ hd).2
          have h₅ : coord (ψ (0, v, w)) = coord z := by
            change coord (mk (i, φ (b v, b w))) = _
            rw [hv, hw, h, h₁, h₂, h₃]
            refine Prod.ext ?_ (Prod.ext rfl ?_)
            · linear_combination ((coord z).1 - C) * hε
            · linear_combination (coord z).2.2 * hη
          obtain ⟨A, hA⟩ := exists_smul_eq h₅
          let q : ModelSpace (EuclideanSpace ℝ (Fin 0)) n := (0, v, w)
          exact ⟨A • q, (hψe A q).trans hA⟩
      rw [h₁]
      exact isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨F, hF⟩ := ModelSpace.isLocallySmooth (0 : ModelSpace (EuclideanSpace ℝ (Fin 0)) n)
  have h₁ := hF.map hψ hψe
  have h₂ : ψ 0 = mk (i, φ (⟨0, by simp⟩, ⟨0, by simp⟩)) := by
    change mk (i, φ (b 0, b 0)) = _
    rw [hb₀]
  exact ⟨_, h₂ ▸ h₁⟩

/-- **Linear slices at the fixed points of the plumbing.** -/
theorem exists_isLinearSlice (hn : 2 ≤ n) {z : Plumbing n m}
    (hz : z ∈ fixedPoints (orthogonalGroup (Fin n) ℝ) (Plumbing n m)) :
    ∃ F : Set (Plumbing n m), IsLinearSlice (orthogonalGroup (Fin n) ℝ) z F := by
  obtain ⟨⟨i, p⟩, rfl⟩ := surjective_mk z
  obtain ⟨h₁, h₂⟩ := mk_mem_fixedPoints_iff.1 hz
  dsimp only at h₁ h₂
  have hη (j : ℕ) : ((-1 : ℝ) ^ j) ^ 2 = 1 := by simpa using neg_one_pow_mul_sq j 1
  -- a point over the pole `a = 1` is the centre of the chart
  have key {q : TangentDisk n} (hq : 0 ≤ q.height) (h₁ : q.base = 0) (h₂ : q.val.2.2 = 0) :
      q = TangentDisk.chart (⟨0, by simp⟩, ⟨0, by simp⟩) := by
    have h₃ := q.height_sq_add
    rw [h₁, norm_zero] at h₃
    obtain ⟨⟨x, y⟩, rfl⟩ := TangentDisk.mem_range_chart_iff.2 (by nlinarith : 4 / 5 ≤ q.height)
    have hx : x.1 = 0 := by
      rw [TangentDisk.base_chart] at h₁
      exact (smul_eq_zero.1 h₁).resolve_left (by norm_num)
    have hy : y.1 = 0 := by
      rw [TangentDisk.val_chart] at h₂
      simpa [hx] using h₂
    rw [show x = ⟨0, by simp⟩ from Subtype.ext hx, show y = ⟨0, by simp⟩ from Subtype.ext hy]
  rcases le_total 0 p.height with h₃ | h₃
  · rw [key h₃ h₁ h₂]
    refine exists_isLinearSlice_of_chart hn (φ := TangentDisk.chart) TangentDisk.continuous_chart
      TangentDisk.chart_injective (fun A x y => TangentDisk.chart_smul (x, y) A)
      (C := 3 * (i : ℕ) - 3 / 2) (ε := -1) (η := -(-1) ^ (i : ℕ)) (by norm_num)
      (by rw [neg_sq, hη]) fun x y => ?_
    rw [coord_mk, pieceCoord, TangentDisk.sigma_chart, TangentDisk.tau_chart,
      TangentDisk.kappa_chart]
    exact Prod.ext (by dsimp only; ring) (Prod.ext rfl (by dsimp only; ring))
  · have h₄ := key (q := p.reflect) (by rw [TangentDisk.height_reflect]; linarith) h₁ h₂
    rw [← p.reflect_reflect, h₄]
    refine exists_isLinearSlice_of_chart hn (φ := fun q => (TangentDisk.chart q).reflect)
      (TangentDisk.continuous_reflect.comp TangentDisk.continuous_chart)
      (fun q q' h => TangentDisk.chart_injective (by
        simpa only [TangentDisk.reflect_reflect] using congrArg TangentDisk.reflect h))
      (fun A x y => by rw [TangentDisk.chart_smul (x, y) A, TangentDisk.reflect_smul])
      (C := 3 * (i : ℕ) + 3 / 2) (ε := 1) (η := (-1) ^ (i : ℕ)) (by norm_num) (hη _) fun x y => ?_
    rw [coord_mk, pieceCoord, TangentDisk.sigma_reflect, TangentDisk.tau_reflect,
      TangentDisk.kappa_reflect, TangentDisk.sigma_chart, TangentDisk.tau_chart,
      TangentDisk.kappa_chart]
    exact Prod.ext (by dsimp only; ring) (Prod.ext rfl (by dsimp only; ring))

end Plumbing

/-! ### The theorem -/

open HalfBall in
/-- **The plumbing over the half ball** (Bredon, *Introduction to Compact Transformation Groups*,
Exercise V.5, p. 294, with the remark on p. 286). For `n ≥ 2` and `m ≥ 1` the plumbing
`P^{2n}(A_m)` is an `O(n)`-space over the half ball `D³₊`, with the orbit types `O(n)/O(n)` on a set
`A` of `m + 1` points of the spherical part `B²` of the boundary with `z > 0`, `O(n)/O(n - 1)` on
`B² - A` and `O(n)/O(n - 2)` elsewhere. It is locally smooth, with boundary the part over the flat
part `D²`; this part is the boundary of the plumbing, and is equivalent to `Σ_{m+1}^{2n-1}`. -/
theorem exists_spaceOver_plumbing {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ∃ (A : Set HalfBall) (s : SpaceOver (knotStructure n cap A) (Plumbing n m)),
      A ⊆ cap ∧ (∀ a ∈ A, 0 < a.1.2) ∧ A.Finite ∧ A.ncard = m + 1 ∧
      s.proj ⁻¹' flat = plumbingBoundary n m ∧
      IsLocallySmoothWithBoundary (orthogonalGroup (Fin n) ℝ) (Plumbing n m)
        (plumbingBoundary n m) ∧
      Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (s.part flat)
        (SigmaSpace n ((m + 1 : ℕ) : ℤ))) := by
  obtain ⟨hfin, hcard⟩ := Plumbing.finite_poles_and_ncard hn hm
  let s := Plumbing.spaceOver hn hm
  have hs : s.proj ⁻¹' flat = plumbingBoundary n m := ext fun _ => Plumbing.orbitMap_mem_flat
  refine ⟨Plumbing.poles n m, s, Plumbing.poles_subset_cap, fun _ => Plumbing.pos_of_mem_poles,
    hfin, hcard, hs, ?_, ?_⟩
  · rw [← hs]
    exact isLocallySmoothWithBoundary_of_slices hn hfin Plumbing.poles_subset_cap
      (fun _ => Plumbing.pos_of_mem_poles) s
      fun z hz => Plumbing.exists_isLinearSlice hn (Plumbing.orbitMap_mem_poles.1 hz)
  · let ζ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (s.part flat)
        (PlumbingBoundary n m) :=
      { Homeomorph.setCongr hs with map_smul' := fun _ _ => rfl }
    exact (nonempty_equivariantHomeomorph_plumbingBoundary_sigmaSpace n hm).map ζ.trans

end TopComb
