module

public import TopComb.TransformationGroups.HalfDiskKnots.Invariant
public import TopComb.TransformationGroups.KnotSpaceHalfBallSlice

/-!
# Boundary slices over the flat part of the half disk

Let `W(S)` be the space of a family of Gram matrices over the half disk `D₊^{m+1}`. An open
embedding `j : P × [0, ∞) → D₊^{m+1}` that carries `P × 0` to the flat part and whose strata are
products gives linear boundary slices of `W(S)` from the linear slices of the part over the flat
part (`TopComb.UpperBall.exists_isLinearBoundarySlice_of_chart`): the angle of `S` along `j` is
homotopic to the angle along `P × 0`. Such charts at the points of the flat part off a closed set
are given by `(y, t) ↦ (√(1 - h²) y, h)`, `h = ε t/(1 + t)`
(`TopComb.UpperBall.exists_isLinearBoundarySlice_of_notMem`).

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
  Section VI.7, p. 336.
-/

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace MulAction Matrix Module Metric TauCeti

namespace TopComb

open AlexanderDuality

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

namespace UpperBall

variable {m n : ℕ} (hn : 2 ≤ n) {S : C(UpperBall m, gramCone)} {W : Set (UpperBall m)}

/-! ### Product charts -/

section ProductChart

variable {P : Type} [TopologicalSpace P] {j : C(P × Ici (0 : ℝ), UpperBall m)}

/-- The point `0` of `[0, ∞)`. -/
abbrev zeroPt : Ici (0 : ℝ) := ⟨0, le_rfl⟩

/-- **The base of a product chart** is an open embedding in the disk `D^m`. -/
theorem exists_base_chart (hj : IsOpenEmbedding j) (hjf : ∀ q, j q ∈ flat m ↔ (q.2 : ℝ) = 0) :
    ∃ i : C(P, closedBall (0 : EuclideanSpace ℝ (Fin m)) 1), IsOpenEmbedding i ∧
      ∀ p, flatIncl m (i p) = j (p, zeroPt) := by
  have h (p : P) : ∃ y, flatIncl m y = j (p, zeroPt) := by
    rw [← mem_range, range_flatIncl]
    exact (hjf _).2 rfl
  choose i hi using h
  have he : IsEmbedding (flatIncl m ∘ i) := by
    rw [show flatIncl m ∘ i = fun p => j (p, zeroPt) from funext hi]
    exact hj.isEmbedding.comp (isEmbedding_prodMkLeft _)
  have hic : Continuous i := isEmbedding_flatIncl.continuous_iff.2 he.continuous
  refine ⟨⟨i, hic⟩, ⟨IsEmbedding.of_comp hic (flatIncl m).continuous he, ?_⟩, hi⟩
  convert hj.isOpen_range.preimage (flatIncl m).continuous using 1
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, (hi p).symm⟩
  · rintro ⟨⟨p, t⟩, hq⟩
    have ht : t = zeroPt := Subtype.ext ((hjf (p, t)).1 (hq ▸ flatIncl_mem_flat y))
    subst ht
    exact ⟨p, isEmbedding_flatIncl.injective ((hi p).trans hq)⟩

/-- **Boundary slices in a product chart.** Let `j : P × [0, ∞) → D₊^{m+1}` be an open embedding
with `j(p, t)` in the flat part exactly for `t = 0`, and such that the stratum of `j(p, t)` does not
depend on `t`. Linear slices of the part of `W(S)` over the flat part at the points over `j(p, 0)`
give linear boundary slices of `W(S)` at the points over `j(p, 0)`. -/
theorem exists_isLinearBoundarySlice_of_chart [MetrizableSpace P] (hW : IsClosed W)
    (hWc : W ⊆ cap m) (h : IsGramFamily (cap m) W S) (hj : IsOpenEmbedding j)
    (hjf : ∀ q, j q ∈ flat m ↔ (q.2 : ℝ) = 0)
    (hjc : ∀ q, j q ∈ cap m ↔ j (q.1, zeroPt) ∈ cap m)
    (hjW : ∀ q, j q ∈ W ↔ j (q.1, zeroPt) ∈ W) {p₀ : P}
    (hs : ∀ q : GramSpace hn (S.comp (flatIncl m)),
      flatIncl m (Pullback.fst _ q) = j (p₀, zeroPt) →
        ∃ F : Set (GramSpace hn (S.comp (flatIncl m))),
          IsLinearSlice (orthogonalGroup (Fin n) ℝ) q F)
    (p : GramSpace hn S) (hp : Pullback.fst _ p = j (p₀, zeroPt)) :
    ∃ F : Set (GramSpace hn S), IsLinearBoundarySlice (orthogonalGroup (Fin n) ℝ)
      {q | Pullback.fst _ q ∈ flat m} p F := by
  obtain ⟨i, hi, hij⟩ := exists_base_chart hj hjf
  let S₀ : C(P, gramCone) := (S.comp (flatIncl m)).comp i
  let r : C(P × Ici (0 : ℝ), P × Ici (0 : ℝ)) := ⟨fun q => (q.1, zeroPt), by fun_prop⟩
  have h₁ : IsGramFamily (j ⁻¹' cap m) (j ⁻¹' W) (S.comp j) :=
    h.comap j (fun _ => Iff.rfl) fun _ => Iff.rfl
  have hS₀ : S₀.comp ContinuousMap.fst = (S.comp j).comp r :=
    ContinuousMap.ext fun q => congrArg S (hij q.1)
  have h₀ : IsGramFamily (j ⁻¹' cap m) (j ⁻¹' W)
      (S₀.comp (ContinuousMap.fst (β := Ici (0 : ℝ)))) := by
    rw [hS₀]
    exact h₁.comap r (fun q => hjW q) fun q => hjc q
  -- shrinking the coordinate `t`
  have hh : (gramAngle h₁).Homotopic (gramAngle h₀) := by
    let ρ : C(↥(j ⁻¹' cap m \ j ⁻¹' W), ↥(j ⁻¹' cap m \ j ⁻¹' W)) :=
      ⟨fun q => ⟨r q.1, (hjc q.1).1 q.2.1, fun hq => q.2.2 ((hjW q.1).2 hq)⟩, by fun_prop⟩
    have hρ : (gramAngle h₁).comp ρ = gramAngle h₀ := ContinuousMap.ext fun q => Subtype.ext <|
      (coe_gramAngle h₁ (ρ q)).trans (Eq.trans
        (congrArg (fun x => (S x).1.2 / ((S x).1.1 : ℂ)) (hij q.1.1).symm)
          (coe_gramAngle h₀ q).symm)
    have hid : (ContinuousMap.id ↥(j ⁻¹' cap m \ j ⁻¹' W)).Homotopic ρ := ⟨{
      toFun := fun x => ⟨(x.2.1.1, ⟨(1 - (x.1 : ℝ)) * x.2.1.2,
          mul_nonneg (sub_nonneg.2 x.1.2.2) x.2.1.2.2⟩),
        (hjc (x.2.1.1, _)).2 ((hjc x.2.1).1 x.2.2.1),
        fun hq => by
          have hq' := (hjW _).1 hq
          exact x.2.2.2 ((hjW x.2.1).2 hq')⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun q => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp)))
      map_one_left := fun q => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [ρ, r]))) }⟩
    have := (ContinuousMap.Homotopic.refl (gramAngle h₁)).comp hid
    rwa [ContinuousMap.comp_id, hρ] at this
  obtain ⟨θ, hθ⟩ := gramSpaceOver_equivalent_of_homotopic hn (isClosed_cap.preimage j.continuous)
    (hW.preimage j.continuous) (preimage_mono hWc) h₀ h₁ (.inl hh)
  have : T2Space (GramSpace hn S) := inferInstanceAs (T2Space (Subtype _))
  have : T2Space (GramSpace hn S₀) := inferInstanceAs (T2Space (Subtype _))
  have : T2Space (GramSpace hn (S.comp (flatIncl m))) := inferInstanceAs (T2Space (Subtype _))
  let u := GramSpace.baseMap hn S j
  have hu : IsOpenEmbedding u := GramSpace.isOpenEmbedding_baseMap hn S hj
  let ψ := HalfBall.prodHomeomorph hn S₀
  let f : GramSpace hn S₀ × Ici (0 : ℝ) → GramSpace hn S := fun q => u (θ (ψ q))
  have hf : IsOpenEmbedding f :=
    hu.comp (θ.toHomeomorph.isOpenEmbedding.comp ψ.isOpenEmbedding)
  have hfst (q) : Pullback.fst _ (f q) = j (Pullback.fst _ q.1, q.2) := congrArg j (hθ (ψ q))
  have hfe (g : orthogonalGroup (Fin n) ℝ) (y t) : f (g • y, t) = g • f (y, t) :=
    congrArg u (θ.map_smul g (ψ (y, t)))
  have hfB (q) : f q ∈ {q | Pullback.fst _ q ∈ flat m} ↔ (q.2 : ℝ) = 0 := by
    rw [mem_ofPred_eq, hfst]
    exact hjf _
  -- the point over `p`
  let p' : GramSpace hn (S.comp j) := GramSpace.mk (p₀, zeroPt) (Pullback.snd _ p) (by
    rw [GramSpace.pairGram_snd, hp]
    rfl)
  have hp' : u p' = p := Pullback.ext hp.symm rfl
  rcases hqt : ψ.symm (θ.symm p') with ⟨q, t⟩
  have hqt' : f (q, t) = p := by
    change u (θ (ψ (q, t))) = _
    rw [← hqt, ψ.apply_symm_apply, θ.apply_symm_apply, hp']
  have hq : j (Pullback.fst _ q, t) = j (p₀, zeroPt) := by rw [← hfst (q, t), hqt', hp]
  have hq₁ := hj.injective hq
  have ht : t = zeroPt := congrArg Prod.snd hq₁
  have hq₂ : Pullback.fst _ q = p₀ := congrArg Prod.fst hq₁
  let w := GramSpace.baseMap hn (S.comp (flatIncl m)) i
  have hw : IsOpenEmbedding w := GramSpace.isOpenEmbedding_baseMap hn _ hi
  obtain ⟨F, hF⟩ := hs (w q) ((congrArg (fun x => flatIncl m (i x)) hq₂).trans (hij p₀))
  obtain ⟨F', hF'F, hF'⟩ := hF.exists_subset_nhds (hw.isOpen_range.mem_nhds (mem_range_self _))
  have h₂ := hF'.comap hw.isEmbedding (fun g y => rfl) fun z hz => (hF'F hz).2
  have h₃ := isLinearBoundarySlice_of_prod hf hfe hfB h₂
  rw [show (⟨0, le_rfl⟩ : Ici (0 : ℝ)) = t from ht.symm, hqt'] at h₃
  exact ⟨_, h₃⟩

end ProductChart

/-! ### The collar of the flat part -/

section FlatCollar

variable {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)

theorem norm_flatCollar_sq {h : ℝ} (hh : 0 ≤ 1 - h ^ 2) (y : EuclideanSpace ℝ (Fin m)) :
    ‖snocPt (√(1 - h ^ 2) • y) h‖ ^ 2 = 1 - (1 - h ^ 2) * (1 - ‖y‖ ^ 2) := by
  rw [norm_snocPt_sq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hh]
  ring

theorem continuous_height_snd {P : Type*} [TopologicalSpace P] :
    Continuous fun p : P × Ici (0 : ℝ) => HalfBall.height ε p.2 := by
  unfold HalfBall.height
  exact continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun p =>
    (by have : (0 : ℝ) ≤ p.2 := p.2.2
        positivity))

/-- **The collar of the flat part**: `(y, t) ↦ (√(1 - h²) y, h)`, `h = ε t/(1 + t)`. -/
def flatCollar : C(closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 × Ici (0 : ℝ), UpperBall m) where
  toFun p := ⟨snocPt (√(1 - HalfBall.height ε p.2 ^ 2) • p.1.1) (HalfBall.height ε p.2), by
    have h := HalfBall.one_sub_sq_pos hε hε₁ p.2.2
    refine ⟨?_, ?_⟩
    · rw [← sq_le_one_iff₀ (norm_nonneg _), norm_flatCollar_sq h.le]
      have := pow_le_one₀ (n := 2) (norm_nonneg _) (mem_closedBall_zero_iff.1 p.1.2)
      nlinarith [mul_nonneg h.le (sub_nonneg.2 this)]
    · rw [snocPt_last]
      exact (HalfBall.height_mem hε p.2.2).1⟩
  continuous_toFun := by
    have := continuous_height_snd (ε := ε) (P := closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)
    fun_prop

theorem flatCollar_mem_cap {p : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 × Ici (0 : ℝ)} :
    flatCollar hε hε₁ p ∈ cap m ↔ ‖(p.1 : EuclideanSpace ℝ (Fin m))‖ = 1 := by
  have h := HalfBall.one_sub_sq_pos hε hε₁ p.2.2
  rw [mem_cap, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  change ‖snocPt _ _‖ ^ 2 = 1 ↔ _
  rw [norm_flatCollar_sq h.le, sub_eq_self, mul_eq_zero, or_iff_right h.ne', sub_eq_zero, eq_comm,
    pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

theorem flatCollar_last (p : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 × Ici (0 : ℝ)) :
    (flatCollar hε hε₁ p).1 (Fin.last m) = HalfBall.height ε p.2 :=
  snocPt_last _ _

theorem flatCollar_mem_flat {p : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 × Ici (0 : ℝ)} :
    flatCollar hε hε₁ p ∈ flat m ↔ (p.2 : ℝ) = 0 := by
  have hp : (0 : ℝ) ≤ p.2 := p.2.2
  change (flatCollar hε hε₁ p).1 (Fin.last m) = 0 ↔ _
  rw [flatCollar_last, HalfBall.height, mul_eq_zero, or_iff_right hε.ne', div_eq_zero_iff,
    or_iff_left (by positivity)]

/-- **The collar of the flat part is an open embedding** with image `{x_{m+1} < ε}`. -/
theorem isOpenEmbedding_flatCollar : IsOpenEmbedding (flatCollar (m := m) hε hε₁) := by
  have hO : IsOpen {p : UpperBall m | p.1 (Fin.last m) < ε} :=
    isOpen_lt (by fun_prop) continuous_const
  have hs (p : {p : UpperBall m // p.1 (Fin.last m) < ε}) : 0 < 1 - p.1.1 (Fin.last m) ^ 2 := by
    have := p.1.2.2
    have := p.2
    nlinarith
  have hd (p : {p : UpperBall m // p.1 (Fin.last m) < ε}) : 0 < ε - p.1.1 (Fin.last m) :=
    sub_pos.2 p.2
  let F : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 × Ici (0 : ℝ) ≃ₜ
      {p : UpperBall m // p.1 (Fin.last m) < ε} :=
    { toFun := fun p => ⟨flatCollar hε hε₁ p, by
        rw [flatCollar_last]
        exact (HalfBall.height_mem hε p.2.2).2⟩
      invFun := fun p => (⟨(√(1 - p.1.1 (Fin.last m) ^ 2))⁻¹ • initPt p.1.1, by
          have h₁ := norm_snocPt_sq (initPt p.1.1) (p.1.1 (Fin.last m))
          rw [snocPt_initPt] at h₁
          have h₂ := pow_le_one₀ (n := 2) (norm_nonneg _) p.1.2.1
          rw [mem_closedBall_zero_iff, norm_smul, norm_inv,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_mul_le_one₀ (Real.sqrt_pos.2 (hs p))]
          exact Real.le_sqrt_of_sq_le (by linarith)⟩,
        ⟨p.1.1 (Fin.last m) / (ε - p.1.1 (Fin.last m)), div_nonneg p.1.2.2 (hd p).le⟩)
      left_inv := fun p => by
        have h₁ := (Real.sqrt_pos.2 (HalfBall.one_sub_sq_pos hε hε₁ p.2.2)).ne'
        have hp : (0 : ℝ) ≤ p.2 := p.2.2
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change (√(1 - (flatCollar hε hε₁ p).1 (Fin.last m) ^ 2))⁻¹ • initPt (snocPt _ _) = _
          rw [flatCollar_last, initPt_snocPt, inv_smul_smul₀ h₁]
        · change (flatCollar hε hε₁ p).1 (Fin.last m) / (ε - (flatCollar hε hε₁ p).1 (Fin.last m)) =
            p.2
          rw [flatCollar_last]
          have h₂ : (1 : ℝ) + p.2 ≠ 0 := by positivity
          have h₃ : ε - HalfBall.height ε p.2 = ε / (1 + p.2) := by
            unfold HalfBall.height
            field_simp
            ring
          rw [h₃]
          unfold HalfBall.height
          field_simp
      right_inv := fun p => by
        have h₂ : HalfBall.height ε (p.1.1 (Fin.last m) / (ε - p.1.1 (Fin.last m))) =
            p.1.1 (Fin.last m) := by
          have := (hd p).ne'
          have h₃ : 1 + p.1.1 (Fin.last m) / (ε - p.1.1 (Fin.last m)) =
              ε / (ε - p.1.1 (Fin.last m)) := by
            field_simp
            ring
          rw [HalfBall.height, h₃]
          field_simp
        refine Subtype.ext (Subtype.ext ?_)
        change snocPt (√(1 - HalfBall.height ε _ ^ 2) • (√(1 - p.1.1 (Fin.last m) ^ 2))⁻¹ •
          initPt p.1.1) (HalfBall.height ε _) = p.1.1
        rw [h₂, smul_inv_smul₀ (Real.sqrt_pos.2 (hs p)).ne', snocPt_initPt]
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine Continuous.prodMk (Continuous.subtype_mk
          ((Continuous.inv₀ (by fun_prop) fun p => (Real.sqrt_pos.2 (hs p)).ne').smul
            (by fun_prop)) _) (Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop)
            fun p => (hd p).ne') _) }
  exact hO.isOpenEmbedding_subtypeVal.comp F.isOpenEmbedding

/-- A closed set `W` that does not contain the point `y₀` of the flat part does not meet a small
collar of a neighbourhood of `y₀`. -/
theorem exists_flatCollar_notMem (hW : IsClosed W)
    {y₀ : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1} (hy₀ : flatIncl m y₀ ∉ W) :
    ∃ V : Set (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1), IsOpen V ∧ y₀ ∈ V ∧
      ∃ (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1), ∀ y ∈ V, ∀ t, flatCollar hε hε₁ (y, t) ∉ W := by
  let Ψ (q : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 × ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
    snocPt (√(1 - q.2 ^ 2) • q.1.1) q.2
  have hΨ : Continuous Ψ := by fun_prop
  have hΨ₀ : Ψ (y₀, 0) = flatIncl m y₀ := by
    change snocPt (√(1 - (0 : ℝ) ^ 2) • y₀.1) 0 = _
    rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_one, one_smul, coe_flatIncl]
  have hWc : IsClosed (Subtype.val '' W : Set (EuclideanSpace ℝ (Fin (m + 1)))) :=
    (hW.isCompact.image continuous_subtype_val).isClosed
  have hn : Ψ ⁻¹' (Subtype.val '' W)ᶜ ∈ 𝓝 (y₀, (0 : ℝ)) := by
    refine (hWc.isOpen_compl.preimage hΨ).mem_nhds ?_
    rintro ⟨x, hx, h⟩
    exact hy₀ ((Subtype.ext (h.trans hΨ₀)) ▸ hx)
  obtain ⟨V, hV, U, hU, hVU⟩ := mem_nhds_prod_iff.1 hn
  obtain ⟨V', hV'V, hV'o, hyV'⟩ := _root_.mem_nhds_iff.1 hV
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  have hε : 0 < min δ 1 := lt_min hδ one_pos
  refine ⟨V', hV'o, hyV', _, hε, min_le_right _ _, fun y hy t ht => ?_⟩
  have h₁ := HalfBall.height_mem hε t.2
  have h₂ : HalfBall.height (min δ 1) t ∈ U := hδU <| by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg h₁.1]
    exact h₁.2.trans_le (min_le_left _ _)
  exact hVU (mk_mem_prod (hV'V hy) h₂) (mem_image_of_mem _ ht)

theorem flatCollar_zeroPt (y : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :
    flatCollar hε hε₁ (y, zeroPt) = flatIncl m y := by
  have hz : HalfBall.height ε 0 = 0 := by simp [HalfBall.height]
  refine Subtype.ext ?_
  change snocPt (√(1 - HalfBall.height ε 0 ^ 2) • y.1) (HalfBall.height ε 0) = _
  rw [hz, zero_pow two_ne_zero, sub_zero, Real.sqrt_one, one_smul, coe_flatIncl]

/-- **Boundary slices off** `W`: linear slices of the part of `W(S)` over the flat part at the
points over `y₀ ∉ W` give linear boundary slices of `W(S)`. -/
theorem exists_isLinearBoundarySlice_of_notMem (hW : IsClosed W) (hWc : W ⊆ cap m)
    (h : IsGramFamily (cap m) W S) {y₀ : closedBall (0 : EuclideanSpace ℝ (Fin m)) 1}
    (hy₀ : flatIncl m y₀ ∉ W)
    (hs : ∀ q : GramSpace hn (S.comp (flatIncl m)), Pullback.fst _ q = y₀ →
        ∃ F : Set (GramSpace hn (S.comp (flatIncl m))),
          IsLinearSlice (orthogonalGroup (Fin n) ℝ) q F)
    (p : GramSpace hn S) (hp : Pullback.fst _ p = flatIncl m y₀) :
    ∃ F : Set (GramSpace hn S), IsLinearBoundarySlice (orthogonalGroup (Fin n) ℝ)
      {q | Pullback.fst _ q ∈ flat m} p F := by
  obtain ⟨V, hVo, hyV, ε, hε, hε₁, hV⟩ := exists_flatCollar_notMem hW hy₀
  let i : C(V × Ici (0 : ℝ), closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 × Ici (0 : ℝ)) :=
    ⟨fun q => (q.1, q.2), by fun_prop⟩
  have hi : IsOpenEmbedding i := hVo.isOpenEmbedding_subtypeVal.prodMap .id
  have hz := flatCollar_zeroPt hε hε₁ y₀
  refine exists_isLinearBoundarySlice_of_chart hn (j := (flatCollar hε hε₁).comp i) hW hWc h
    ((isOpenEmbedding_flatCollar hε hε₁).comp hi) (fun q => flatCollar_mem_flat hε hε₁)
    (fun q => (flatCollar_mem_cap hε hε₁ (p := i q)).trans
      (flatCollar_mem_cap hε hε₁ (p := i (q.1, zeroPt))).symm)
    (fun q => iff_of_false (hV _ q.1.2 _) (hV _ q.1.2 _)) (p₀ := ⟨y₀, hyV⟩)
    (fun q hq => hs q ?_) p (hp.trans hz.symm)
  exact isEmbedding_flatIncl.injective (hq.trans hz)

end FlatCollar

end UpperBall

end TopComb
