module

public import TopComb.TransformationGroups.KnotSpaceTransfer
public import TopComb.TransformationGroups.KnotSpaceHalfBall

/-!
# Boundary slices over the flat side of the half ball

Let `D³₊ = {(x, z) | |x|² + z² ≤ 1, z ≥ 0}` and let `A` be a finite set of points of the spherical
part `B` with `z > 0`. Every space `W(S)` of a family `S` of Gram matrices over `D³₊` with the
strata `A`, `B - A`, `D³₊ - B` has linear boundary slices at the points over the disk
`D² = {z = 0}` (`TopComb.HalfBall.exists_isLinearBoundarySlice`). For the proof let `V ⊆ D²` be the
union of the interior of `D²` and of an open half circle around the given point. Over `V × [0, ∞)`,
embedded in `D³₊` by `(y, t) ↦ (y √(1 - h²), h)`, `h = ε t/(1 + t)`
(`TopComb.HalfBall.flatChart`), the angle of `S` is homotopic to the angle of the family
`y ↦ (1, y)`, because the domains are half circles times `[0, ∞)`.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
  Section V.10, pp. 285–286.
-/

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace MulAction Matrix Metric ComplexConjugate

namespace TopComb

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

namespace HalfBall

/-! ### The collar of the flat side -/

/-- The height `ε t/(1 + t)`. -/
def height (ε t : ℝ) : ℝ := ε * (t / (1 + t))

variable {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)

include hε in
theorem height_mem {t : ℝ} (ht : 0 ≤ t) : 0 ≤ height ε t ∧ height ε t < ε := by
  have h : t / (1 + t) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  exact ⟨by unfold height; positivity, by unfold height; nlinarith⟩

include hε hε₁ in
theorem one_sub_sq_pos {t : ℝ} (ht : 0 ≤ t) : 0 < 1 - height ε t ^ 2 := by
  have h := height_mem hε ht
  nlinarith

theorem sqNorm_flatChart {h : ℝ} (hh : 0 ≤ 1 - h ^ 2) (y : ℂ) :
    sqNorm ((√(1 - h ^ 2) : ℂ) * y, h) = 1 - (1 - h ^ 2) * (1 - ‖y‖ ^ 2) := by
  rw [sqNorm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hh]
  ring

theorem norm_sq_le (y : closedBall (0 : ℂ) 1) : ‖(y : ℂ)‖ ^ 2 ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 y.2)

/-- **The collar of the flat side**: `(y, t) ↦ (y √(1 - h²), h)`, `h = ε t/(1 + t)`. -/
def flatChart : C(closedBall (0 : ℂ) 1 × Ici (0 : ℝ), HalfBall) where
  toFun p := ⟨((√(1 - height ε p.2 ^ 2) : ℂ) * p.1, height ε p.2), by
    have h := one_sub_sq_pos hε hε₁ p.2.2
    refine ⟨?_, (height_mem hε p.2.2).1⟩
    rw [sqNorm_flatChart h.le]
    nlinarith [norm_sq_le p.1, mul_nonneg h.le (sub_nonneg.2 (norm_sq_le p.1))]⟩
  continuous_toFun := by
    have h : Continuous fun p : closedBall (0 : ℂ) 1 × Ici (0 : ℝ) => height ε p.2 := by
      unfold height
      exact continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun p =>
        (by have : (0 : ℝ) ≤ p.2 := p.2.2
            positivity))
    fun_prop

theorem flatChart_mem_cap {p : closedBall (0 : ℂ) 1 × Ici (0 : ℝ)} :
    flatChart hε hε₁ p ∈ cap ↔ ‖(p.1 : ℂ)‖ = 1 := by
  have h := one_sub_sq_pos hε hε₁ p.2.2
  change sqNorm ((√(1 - height ε p.2 ^ 2) : ℂ) * p.1, height ε p.2) = 1 ↔ _
  rw [sqNorm_flatChart h.le, sub_eq_self, mul_eq_zero, or_iff_right h.ne', sub_eq_zero, eq_comm,
    pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

theorem flatChart_mem_flat {p : closedBall (0 : ℂ) 1 × Ici (0 : ℝ)} :
    flatChart hε hε₁ p ∈ flat ↔ (p.2 : ℝ) = 0 := by
  have hp : (0 : ℝ) ≤ p.2 := p.2.2
  change ε * (p.2 / (1 + p.2)) = 0 ↔ _
  rw [mul_eq_zero, or_iff_right hε.ne', div_eq_zero_iff, or_iff_left (by positivity)]

theorem flatChart_snd_lt (p : closedBall (0 : ℂ) 1 × Ici (0 : ℝ)) :
    (flatChart hε hε₁ p).1.2 < ε :=
  (height_mem hε p.2.2).2

/-- **The collar of the flat side is an open embedding** with image `{z < ε}`. -/
theorem isOpenEmbedding_flatChart : IsOpenEmbedding (flatChart hε hε₁) := by
  have hO : IsOpen {p : HalfBall | p.1.2 < ε} := isOpen_lt (by fun_prop) continuous_const
  have hs (p : {p : HalfBall // p.1.2 < ε}) : 0 < 1 - p.1.1.2 ^ 2 := by
    have := p.1.2.2
    have := p.2
    nlinarith
  have hd (p : {p : HalfBall // p.1.2 < ε}) : 0 < ε - p.1.1.2 := sub_pos.2 p.2
  let F : closedBall (0 : ℂ) 1 × Ici (0 : ℝ) ≃ₜ {p : HalfBall // p.1.2 < ε} :=
    { toFun := fun p => ⟨flatChart hε hε₁ p, flatChart_snd_lt hε hε₁ p⟩
      invFun := fun p => (⟨((√(1 - p.1.1.2 ^ 2) : ℂ))⁻¹ * p.1.1.1, by
          have h₁ : ‖p.1.1.1‖ ^ 2 + p.1.1.2 ^ 2 ≤ 1 := p.1.2.1
          rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_mul_le_one₀ (Real.sqrt_pos.2 (hs p))]
          exact Real.le_sqrt_of_sq_le (by linarith)⟩,
        ⟨p.1.1.2 / (ε - p.1.1.2), div_nonneg p.1.2.2 (hd p).le⟩)
      left_inv := fun p => by
        have h₁ : (√(1 - height ε p.2 ^ 2) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.2 (one_sub_sq_pos hε hε₁ p.2.2)).ne'
        have hp : (0 : ℝ) ≤ p.2 := p.2.2
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change (√(1 - height ε p.2 ^ 2) : ℂ)⁻¹ * ((√(1 - height ε p.2 ^ 2) : ℂ) * p.1) = p.1
          rw [inv_mul_cancel_left₀ h₁]
        · change height ε p.2 / (ε - height ε p.2) = p.2
          have h₂ : (1 : ℝ) + p.2 ≠ 0 := by positivity
          have h₃ : ε - height ε p.2 = ε / (1 + p.2) := by
            unfold height
            field_simp
            ring
          rw [h₃]
          unfold height
          field_simp
      right_inv := fun p => by
        have h₁ : (√(1 - p.1.1.2 ^ 2) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.2 (hs p)).ne'
        have h₂ : height ε (p.1.1.2 / (ε - p.1.1.2)) = p.1.1.2 := by
          have := (hd p).ne'
          have h₃ : 1 + p.1.1.2 / (ε - p.1.1.2) = ε / (ε - p.1.1.2) := by
            field_simp
            ring
          rw [height, h₃]
          field_simp
        refine Subtype.ext (Subtype.ext (Prod.ext ?_ h₂))
        change (√(1 - height ε (p.1.1.2 / (ε - p.1.1.2)) ^ 2) : ℂ) *
          ((√(1 - p.1.1.2 ^ 2) : ℂ)⁻¹ * p.1.1.1) = p.1.1.1
        rw [h₂, mul_inv_cancel_left₀ h₁]
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine Continuous.prodMk (Continuous.subtype_mk
          ((Continuous.inv₀ (by fun_prop) fun p => ?_).mul (by fun_prop)) _)
          (Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop)
            fun p => (hd p).ne') _)
        exact_mod_cast (Real.sqrt_pos.2 (hs p)).ne' }
  exact hO.isOpenEmbedding_subtypeVal.comp F.isOpenEmbedding

theorem norm_le_of_mem_flat {x : HalfBall} (hx : x ∈ flat) : ‖x.1.1‖ ≤ 1 := by
  have h₁ : ‖x.1.1‖ ^ 2 + x.1.2 ^ 2 ≤ 1 := x.2.1
  rw [show x.1.2 = 0 from hx] at h₁
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)

/-- The collar starts at the identity of `D²`. -/
theorem flatChart_zero {x : HalfBall} (hx : x ∈ flat) : flatChart hε hε₁
    (⟨x.1.1, mem_closedBall_zero_iff.2 (norm_le_of_mem_flat hx)⟩, ⟨0, le_rfl⟩) = x := by
  have h : height ε 0 = 0 := by simp [height]
  refine Subtype.ext (Prod.ext ?_ (h.trans hx.symm))
  change (√(1 - height ε 0 ^ 2) : ℂ) * x.1.1 = x.1.1
  rw [h]
  simp

/-! ### Boundary slices -/

variable {n : ℕ} (hn : 2 ≤ n)

/-- The space of `diskFamily` over `V × [0, ∞)` is the product with `[0, ∞)`. -/
def prodHomeomorph {X : Type} [TopologicalSpace X] (S : C(X, gramCone)) :
    GramSpace hn S × Ici (0 : ℝ) ≃ₜ
      GramSpace hn (S.comp (ContinuousMap.fst (β := Ici (0 : ℝ)))) where
  toFun p := GramSpace.mk (Pullback.fst _ p.1, p.2) (Pullback.snd _ p.1)
    (GramSpace.pairGram_snd p.1)
  invFun q := (GramSpace.mk (Pullback.fst _ q).1 (Pullback.snd _ q) (GramSpace.pairGram_snd q),
    (Pullback.fst _ q).2)
  left_inv p := rfl
  right_inv q := rfl
  continuous_toFun := GramSpace.continuous_mk (by fun_prop) (by fun_prop) _
  continuous_invFun := (GramSpace.continuous_mk (by fun_prop) (by fun_prop) _).prodMk (by fun_prop)

variable {A : Set HalfBall} {S : C(HalfBall, gramCone)}

include hε hε₁ in
/-- **Linear boundary slices over the flat side.** Let `z ≥ ε > 0` on `A`. Then `W(S)` has linear
boundary slices at the points over `D² = {z = 0}`; `W(S)` is replaced by an equivalent space `W`. -/
theorem exists_isLinearBoundarySlice (hzε : ∀ a ∈ A, ε ≤ (a : HalfBall).1.2)
    (h : IsGramFamily cap A S) {W : Type*} [TopologicalSpace W] [T1Space W]
    [MulAction (orthogonalGroup (Fin n) ℝ) W] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W]
    (e : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (GramSpace hn S) W) {P : Set W}
    (hP : ∀ p, e p ∈ P ↔ Pullback.fst _ p ∈ flat) (p : GramSpace hn S)
    (hp : Pullback.fst _ p ∈ flat) :
    ∃ F : Set W, IsLinearBoundarySlice (orthogonalGroup (Fin n) ℝ) P (e p) F := by
  let y₀ : closedBall (0 : ℂ) 1 := ⟨_, mem_closedBall_zero_iff.2 (norm_le_of_mem_flat hp)⟩
  have hy₀ : flatChart hε hε₁ (y₀, ⟨0, le_rfl⟩) = Pullback.fst _ p := flatChart_zero hε hε₁ hp
  obtain ⟨c, hc, hcy⟩ : ∃ c : ℂ, c ≠ 0 ∧ (‖(y₀ : ℂ)‖ < 1 ∨ 0 < ((y₀ : ℂ) * conj c).re) := by
    by_cases h₀ : (y₀ : ℂ) = 0
    · exact ⟨1, one_ne_zero, .inl (by rw [h₀, norm_zero]; exact one_pos)⟩
    · refine ⟨y₀, h₀, .inr ?_⟩
      rw [Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_pos.2 h₀
  let V : Set (closedBall (0 : ℂ) 1) := {y | ‖(y : ℂ)‖ < 1 ∨ 0 < ((y : ℂ) * conj c).re}
  have hV : IsOpen V := 
    (isOpen_lt (f := fun y : closedBall (0 : ℂ) 1 => ‖(y : ℂ)‖) (by fun_prop)
      continuous_const).union (isOpen_lt continuous_const
        (g := fun y : closedBall (0 : ℂ) 1 => ((y : ℂ) * conj c).re)
        (Complex.continuous_re.comp (by fun_prop)))
  let i : C(V, closedBall (0 : ℂ) 1) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : IsOpenEmbedding i := hV.isOpenEmbedding_subtypeVal
  let j : C(V × Ici (0 : ℝ), HalfBall) := (flatChart hε hε₁).comp (i.prodMap (.id _))
  have hj : IsOpenEmbedding j :=
    (isOpenEmbedding_flatChart hε hε₁).comp (hi.prodMap .id)
  let B' : Set (V × Ici (0 : ℝ)) := {q | ‖(q.1.1 : ℂ)‖ = 1}
  have hB' (q) : q ∈ B' ↔ j q ∈ cap :=
    (flatChart_mem_cap hε hε₁ (p := (i q.1, q.2))).symm
  have hA' (q) : q ∈ (∅ : Set (V × Ici (0 : ℝ))) ↔ j q ∈ A :=
    ⟨fun h => h.elim, fun h => (not_lt_of_ge (hzε _ h) (flatChart_snd_lt hε hε₁ _)).elim⟩
  have hS := h.comap j hA' hB'
  let S₀ : C(V, gramCone) := diskFamily.comp i
  have h₀ : IsGramFamily B' ∅ (S₀.comp (ContinuousMap.fst (β := Ici (0 : ℝ)))) :=
    { zero := fun _ h => h.elim
      pos := fun _ _ => one_pos
      boundary := fun q hq => hq
      interior := fun q hq => lt_of_le_of_ne (mem_closedBall_zero_iff.1 q.1.1.2) hq }
  -- maps from the half circle times `[0, ∞)` to the circle are homotopic
  have hhom (γ γ' : C(↥(B' \ ∅), Circle)) : γ.Homotopic γ' := by
    let D : Set (ℂ × ℝ) := {q | 0 < (q.1 * conj c).re ∧ 0 ≤ q.2}
    have hD : Convex ℝ D := by
      have h₁ : Convex ℝ {q : ℂ × ℝ | 0 < (q.1 * conj c).re} :=
        convex_halfSpace_gt (f := fun q : ℂ × ℝ => (q.1 * conj c).re)
          ⟨fun _ _ => by simp [add_mul], fun _ _ => by simp; ring⟩ 0
      exact h₁.inter (convex_halfSpace_ge (LinearMap.snd ℝ ℂ ℝ).isLinear 0)
    have : ContractibleSpace D := hD.contractibleSpace ⟨(c, 0), by
      rw [Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_pos.2 hc, le_rfl⟩
    have hne (q : D) : q.1.1 ≠ 0 := fun h => by
      have := q.2.1
      rw [h, zero_mul] at this
      exact lt_irrefl _ this
    have hr₁ (q : D) : ‖(‖q.1.1‖ : ℂ)⁻¹ * q.1.1‖ = 1 := by
      rw [norm_mul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne q))]
    have hr₂ (q : D) : 0 < ((‖q.1.1‖ : ℂ)⁻¹ * q.1.1 * conj c).re := by
      rw [mul_assoc, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
      exact mul_pos (inv_pos.2 (norm_pos_iff.2 (hne q))) q.2.1
    let r : C(D, ↥(B' \ ∅)) :=
      ⟨fun q => ⟨(⟨⟨_, mem_closedBall_zero_iff.2 (hr₁ q).le⟩, .inr (hr₂ q)⟩, ⟨q.1.2, q.2.2⟩),
        hr₁ q, id⟩, by
        refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk
          (Continuous.subtype_mk (Continuous.mul (Continuous.inv₀ (by fun_prop) fun q => ?_)
            (by fun_prop)) _) _) (by fun_prop)) _
        exact_mod_cast norm_ne_zero_iff.2 (hne q)⟩
    have hB₁ (q : ↥(B' \ ∅)) : ‖(q.1.1.1 : ℂ)‖ = 1 := q.2.1
    let k : C(↥(B' \ ∅), D) := ⟨fun q => ⟨(q.1.1.1, q.1.2),
      (q.1.1.2).resolve_left (hB₁ q).not_lt, q.1.2.2⟩, by fun_prop⟩
    have hrk : r.comp k = ContinuousMap.id _ := by
      refine ContinuousMap.ext fun q => Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext ?_)) rfl)
      change (‖(q.1.1.1 : ℂ)‖ : ℂ)⁻¹ * q.1.1.1 = q.1.1.1
      rw [hB₁, Complex.ofReal_one, inv_one, one_mul]
    have h₁ := (homotopic_circle_of_contractible (γ.comp r) (γ'.comp r)).comp (.refl k)
    rwa [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, hrk, ContinuousMap.comp_id,
      ContinuousMap.comp_id] at h₁
  obtain ⟨θ, hθ⟩ := gramSpaceOver_equivalent_of_homotopic hn
    (isClosed_eq (by fun_prop) (by fun_prop)) isClosed_empty (empty_subset _) h₀ hS
    (.inl (hhom _ _))
  let u := GramSpace.baseMap hn S j
  have hu : IsOpenEmbedding u := GramSpace.isOpenEmbedding_baseMap hn S hj
  let ψ := prodHomeomorph hn S₀
  let f : GramSpace hn S₀ × Ici (0 : ℝ) → W := fun q => e (u (θ (ψ q)))
  have hf : IsOpenEmbedding f := e.toHomeomorph.isOpenEmbedding.comp
    (hu.comp (θ.toHomeomorph.isOpenEmbedding.comp ψ.isOpenEmbedding))
  have hfst (q) : Pullback.fst _ (u (θ (ψ q))) = j (Pullback.fst _ q.1, q.2) :=
    congrArg j (hθ (ψ q))
  have hfe (g : orthogonalGroup (Fin n) ℝ) (y t) : f (g • y, t) = g • f (y, t) := by
    change e (u (θ (g • ψ (y, t)))) = _
    rw [θ.map_smul]
    exact e.map_smul g (u (θ (ψ (y, t))))
  have hfB (q) : f q ∈ P ↔ (q.2 : ℝ) = 0 := by
    rw [hP, hfst]
    exact flatChart_mem_flat hε hε₁
  -- the point over `p`
  let v₀ : V := ⟨y₀, hcy⟩
  let p' : GramSpace hn (S.comp j) := GramSpace.mk (v₀, ⟨0, le_rfl⟩) (Pullback.snd _ p) (by
    rw [GramSpace.pairGram_snd, ← hy₀]
    rfl)
  have hp' : u p' = p := Pullback.ext hy₀ rfl
  rcases hqt : ψ.symm (θ.symm p') with ⟨q, t⟩
  have hqt' : f (q, t) = e p := by
    change e (u (θ (ψ (q, t)))) = _
    rw [← hqt, ψ.apply_symm_apply, θ.apply_symm_apply, hp']
  have ht : t = ⟨0, le_rfl⟩ := Subtype.ext ((hfB (q, t)).1 (by rw [hqt', hP]; exact hp))
  -- a linear slice in the linear sphere
  have : T2Space (GramSpace hn S₀) := inferInstanceAs (T2Space (Subtype _))
  have : T2Space (GramSpace hn diskFamily) := inferInstanceAs (T2Space (Subtype _))
  let w := GramSpace.baseMap hn diskFamily i
  have hw : IsOpenEmbedding w := GramSpace.isOpenEmbedding_baseMap hn diskFamily hi
  obtain ⟨F, hF⟩ := isLocallySmooth_diskFamily hn (w q)
  obtain ⟨F', hF'F, hF'⟩ := hF.exists_subset_nhds (hw.isOpen_range.mem_nhds (mem_range_self _))
  have h₁ := hF'.comap hw.isEmbedding (fun g y => rfl) fun z hz => (hF'F hz).2
  have h₂ := isLinearBoundarySlice_of_prod hf hfe hfB h₁
  rw [← ht, hqt'] at h₂
  exact ⟨_, h₂⟩

end HalfBall

end TopComb
