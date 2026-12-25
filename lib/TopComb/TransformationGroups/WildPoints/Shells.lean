module

public import TopComb.TransformationGroups.KnotManifoldKnot
public import TopComb.TransformationGroups.KnotSpaceFundamental
public import TopComb.TransformationGroups.SigmaHomology.ManifoldHomology

/-!
# The parts of a knot manifold over shells around a point

Let `X` be a compact contractible `(k + 3)`-manifold with boundary `B`, let `A ⊆ B` be a closed
oriented `k`-manifold and `M` an amenable `O(n)`-space over `X` with fixed set `A`.

* `TopComb.BoundaryCollar.simplyConnectedSpace_preimage`: the part of `M` over a contractible open
  set `Y ⊆ X` that contains no wild point of `A`, but some point of `A`, and for which `Y ∩ B` is
  connected, is simply connected. This is the argument for Theorem V.11.1 (p. 287) of G. E. Bredon,
  *Introduction to Compact Transformation Groups* (Academic Press, 1972).
* `TopComb.contractibleSpace_ballShell`, `TopComb.isPreconnected_sphereShell`: for a point `w` of
  the unit sphere and an interval `J`, the points `x` of the closed ball with `|x - w| ∈ J`
  form a contractible space, and those of the sphere form a connected set.
* `TopComb.simplyConnectedSpace_knotSpace_shell`: if `A ⊂ S^{k+2}` is connected and has no wild
  point besides `w ∈ A`, then the part of `M` over `{x ∈ D^{k+3} | |x - w| ∈ J}` is simply
  connected.
-/

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace MulAction Matrix Module TauCeti Metric unitInterval

open scoped RealInnerProductSpace

namespace TopComb

open AlexanderDuality

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-! ### Parts of amenable spaces -/

namespace BoundaryCollar

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  [T2Space X] {k : ℕ} [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) B]
  (oB : HomologicalOrientation B (EuclideanSpace ℝ (Fin (k + 2))) (k + 2))
  {A : Set B} (hA : IsClosed A) [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
  (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k)
  [CompactSpace X] [SecondCountableTopology X] [ContractibleSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (k + 3))) ↥(range c.bottom)ᶜ]
  {n : ℕ} (hn : 2 ≤ n) {M : Type} [TopologicalSpace M] [T2Space M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
  (s : SpaceOver (knotStructure n (range c.bottom) (c.bottom '' A)) M)

include oB oA in
/-- An amenable space is locally Euclidean off the wild points (Bredon, *Introduction to Compact
Transformation Groups*, Theorem V.10.2 (p. 285)). -/
theorem exists_isLocallyEuclideanAt_of_isAmenable (hs : c.IsAmenable hA oB oA hn s) {m : M}
    (hm : ∀ b ∈ wildPoints k A, s.proj m ≠ c.bottom b) : ∃ d, IsLocallyEuclideanAt m d := by
  obtain ⟨F, hF⟩ := c.exists_isLinearSlice_of_isAmenable oB hA oA hn s hs (w := m) fun b hb => by
    by_contra h
    exact hm b ⟨b.2, h⟩ hb
  exact hF.exists_isLocallyEuclideanAt (isFiniteDimRealLieGroup_orthogonalGroup n)

include oB oA in
/-- **Simple connectivity of parts of amenable spaces** (after Bredon, *Introduction to Compact
Transformation Groups*, Theorem V.11.1 (p. 287)): let `M` be an amenable `O(n)`-space over the
compact contractible `(k + 3)`-manifold `X` with boundary `B`, with fixed set the `k`-manifold
`A ⊆ B`. Let `Y ⊆ X` be open and contractible, let `Y` contain a point of `A` but no wild point of
`A`, and let `Y ∩ B` be connected. Then the part of `M` over `Y` is simply connected. -/
theorem simplyConnectedSpace_preimage (hs : c.IsAmenable hA oB oA hn s) {Y : Set X}
    (hY : IsOpen Y) [ContractibleSpace Y] (hYw : ∀ b ∈ wildPoints k A, c.bottom b ∉ Y)
    (hYA : ∃ a ∈ A, c.bottom a ∈ Y) (hYB : IsPreconnected (c.bottom ⁻¹' Y)) :
    SimplyConnectedSpace (s.proj ⁻¹' Y) := by
  have hloc (m : M) (hm : s.proj m ∈ Y) : ∃ d, IsLocallyEuclideanAt m d :=
    c.exists_isLocallyEuclideanAt_of_isAmenable oB hA oA hn s hs fun b hb hmb =>
      hYw b hb (hmb ▸ hm)
  obtain ⟨S, h, ⟨θ, hθ⟩, -⟩ := hs
  let j : C(Y, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hf := GramSpace.isOpenEmbedding_baseMap hn S (j := j) hY.isOpenEmbedding_subtypeVal
  have : T2Space (GramSpace hn (S.comp j)) := inferInstanceAs (T2Space (Subtype _))
  -- the part of `M` as the space over `Y`
  have hI (p : GramSpace hn (S.comp j)) :
      s.proj (θ.symm (GramSpace.baseMap hn S j p)) = (Pullback.fst _ p).1 := by
    rw [← hθ, θ.apply_symm_apply]
    rfl
  have hI' (p : GramSpace hn (S.comp j)) :
      s.proj (θ.symm (GramSpace.baseMap hn S j p)) ∈ Y := by
    rw [hI p]
    exact (Pullback.fst _ p).2
  have he : IsOpenEmbedding fun p => θ.symm (GramSpace.baseMap hn S j p) :=
    θ.symm.toHomeomorph.isOpenEmbedding.comp hf
  have hr : range (fun p => θ.symm (GramSpace.baseMap hn S j p)) = s.proj ⁻¹' Y := by
    refine Subset.antisymm (range_subset_iff.2 hI') fun m hm => ?_
    have hG : pairGram (Pullback.snd _ (θ m)) = (S.comp j) ⟨s.proj m, hm⟩ := by
      rw [GramSpace.pairGram_snd]
      exact congrArg (fun x => (S x : ℝ × ℂ)) (hθ m)
    have hL : GramSpace.baseMap hn S j (GramSpace.mk ⟨s.proj m, hm⟩ _ hG) = θ m :=
      Pullback.ext (hθ m).symm rfl
    exact ⟨_, (congrArg θ.symm hL).trans (θ.symm_apply_apply m)⟩
  obtain ⟨a, haA, haY⟩ := hYA
  have hSC : SimplyConnectedSpace (GramSpace hn (S.comp j)) := by
    refine GramSpace.simplyConnectedSpace hn (S.comp j) (a := ⟨c.bottom a, haY⟩)
      (h.zero _ ⟨a, haA, rfl⟩) ?_ fun p => ?_
    · convert (IsInducing.subtypeVal.isPreconnected_image (s := {y : Y | y.1 ∈ range c.bottom})).1
        ?_ using 1
      · ext y
        refine ⟨fun hy => ?_, h.boundary y.1⟩
        by_contra hy'
        exact (h.interior y.1 hy').ne hy
      · convert hYB.image c.bottom c.bottom.continuous.continuousOn using 1
        ext x
        constructor
        · rintro ⟨y, ⟨b, hb⟩, rfl⟩
          exact ⟨b, by rw [mem_preimage, hb]; exact y.2, hb⟩
        · rintro ⟨b, hb, rfl⟩
          exact ⟨⟨_, hb⟩, mem_range_self b, rfl⟩
    · obtain ⟨d, hd⟩ := hloc _ (hI' p)
      exact ⟨d, .of_map he hd⟩
  exact (he.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hr)).symm.toHomotopyEquiv.simplyConnectedSpace

end BoundaryCollar

/-! ### Shells around a point of the unit sphere -/

section Shell

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {w : E} (hw : ‖w‖ = 1)
  {J : Set ℝ} (hJ : J.OrdConnected)

include hw hJ

/-- **Shells in the closed ball are contractible**: let `|w| = 1` and let `J ⊆ (0, ∞)` be an
interval with a point `≤ 2`. The set of the points `x` of the closed unit ball with
`|x - w| ∈ J` is contractible. -/
theorem contractibleSpace_ballShell (h0 : J ⊆ Ioi 0) {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ J) (h2 : ρ₀ ≤ 2) :
    ContractibleSpace {x : closedBall (0 : E) 1 | ‖x.1 - w‖ ∈ J} := by
  let Z := {x : closedBall (0 : E) 1 | ‖x.1 - w‖ ∈ J}
  let ρ : Z → ℝ := fun x => ‖x.1.1 - w‖
  let v : I × Z → E := fun p => (1 - p.1 : ℝ) • (p.2.1.1 - w) - ((p.1 : ℝ) * ρ p.2) • w
  let r : I × Z → ℝ := fun p => (1 - p.1 : ℝ) * ρ p.2 + p.1 * ρ₀
  have hρ (x : Z) : 0 < ρ x := h0 x.2
  have hx (x : Z) : ρ x ^ 2 ≤ -2 * ⟪x.1.1 - w, w⟫ := by
    have h₁ : ‖(x.1.1 - w) + w‖ ^ 2 ≤ 1 := by
      rw [sub_add_cancel]
      exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 x.1.2)
    rw [norm_add_sq_real, hw] at h₁
    linarith
  have hvw (p : I × Z) : ⟪v p, w⟫ = (1 - p.1 : ℝ) * ⟪p.2.1.1 - w, w⟫ - p.1 * ρ p.2 := by
    simp only [v, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hw]
    ring
  have ht (p : I × Z) : 0 ≤ (p.1 : ℝ) ∧ 0 ≤ 1 - (p.1 : ℝ) := ⟨p.1.2.1, sub_nonneg.2 p.1.2.2⟩
  have hv (p : I × Z) : v p ≠ 0 := fun h => by
    have h₁ := hvw p
    rw [h, inner_zero_left] at h₁
    have h₂ := hx p.2
    have h₃ := hρ p.2
    obtain ⟨h₄, h₅⟩ := ht p
    have h₆ : ⟪p.2.1.1 - w, w⟫ < 0 := by nlinarith
    rcases h₄.eq_or_lt with h₇ | h₇
    · rw [← h₇] at h₁
      linarith
    · nlinarith [mul_pos h₇ h₃, mul_nonneg h₅ (neg_nonneg.2 h₆.le)]
  have hvn (p : I × Z) : ‖v p‖ ≤ ρ p.2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, hw, Real.norm_of_nonneg (ht p).2,
      Real.norm_of_nonneg (mul_nonneg (ht p).1 (hρ _).le)]
    exact le_of_eq (by ring)
  have hr (p : I × Z) : r p ∈ J := by
    refine hJ.convex p.2.2 hρ₀ (ht p).2 (ht p).1 (by ring)
  have hrp (p : I × Z) : 0 < r p := h0 (hr p)
  let e : I × Z → E := fun p => ‖v p‖⁻¹ • v p
  have he (p : I × Z) : ‖e p‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv p))]
  have hin (p : I × Z) : ‖w + r p • e p‖ ≤ 1 := by
    have h₁ : r p * ‖v p‖ ≤ -2 * ⟪v p, w⟫ := by
      refine (mul_le_mul_of_nonneg_left (hvn p) (hrp p).le).trans ?_
      rw [hvw]
      have h₂ := mul_le_mul_of_nonneg_left (hx p.2) (ht p).2
      have h₃ := mul_le_mul_of_nonneg_left h2 (mul_nonneg (ht p).1 (hρ p.2).le)
      simp only [r]
      nlinarith
    have h₂ : r p ≤ -2 * ⟪w, e p⟫ := by
      have h₃ : ⟪w, e p⟫ = ‖v p‖⁻¹ * ⟪v p, w⟫ := by
        rw [real_inner_smul_right, real_inner_comm]
      have h₄ := norm_pos_iff.2 (hv p)
      rw [h₃, show -2 * (‖v p‖⁻¹ * ⟪v p, w⟫) = -2 * ⟪v p, w⟫ / ‖v p‖ by ring, le_div_iff₀ h₄]
      exact h₁
    have h₃ : ‖w + r p • e p‖ ^ 2 ≤ 1 := by
      rw [norm_add_sq_real, hw, real_inner_smul_right, norm_smul, he, mul_one,
        Real.norm_of_nonneg (hrp p).le]
      nlinarith [hrp p]
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 h₃
  have hJ' (p : I × Z) : ‖w + r p • e p - w‖ ∈ J := by
    rw [add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_of_nonneg (hrp p).le]
    exact hr p
  have hρc : Continuous ρ := by fun_prop
  have hvc : Continuous v := by fun_prop
  have hc : Continuous fun p => w + r p • e p :=
    continuous_const.add (Continuous.smul (by fun_prop)
      ((hvc.norm.inv₀ fun p => norm_ne_zero_iff.2 (hv p)).smul hvc))
  let H : C(I × Z, Z) :=
    ⟨fun p => ⟨⟨w + r p • e p, mem_closedBall_zero_iff.2 (hin p)⟩, hJ' p⟩,
      (hc.subtype_mk _).subtype_mk _⟩
  refine contractible_iff_id_nullhomotopic Z |>.2 ⟨⟨⟨w - ρ₀ • w, ?_⟩, ?_⟩, ⟨⟨H, fun x => ?_,
    fun x => ?_⟩⟩⟩
  · rw [mem_closedBall_zero_iff, show w - ρ₀ • w = (1 - ρ₀) • w by rw [sub_smul, one_smul],
      norm_smul, hw, mul_one, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [show 0 < ρ₀ from h0 hρ₀]
  · change ‖w - ρ₀ • w - w‖ ∈ J
    rw [sub_sub_cancel_left, norm_neg, norm_smul, hw, mul_one,
      Real.norm_of_nonneg (show 0 < ρ₀ from h0 hρ₀).le]
    exact hρ₀
  · refine Subtype.ext (Subtype.ext ?_)
    have h₁ : v (0, x) = x.1.1 - w := by simp [v]
    have h₂ : r (0, x) = ρ x := by simp [r]
    change w + r (0, x) • ‖v (0, x)‖⁻¹ • v (0, x) = x.1.1
    rw [h₁, h₂, smul_smul, mul_inv_cancel₀ (hρ x).ne', one_smul, add_sub_cancel]
  · refine Subtype.ext (Subtype.ext ?_)
    have h₁ : v (1, x) = -(ρ x • w) := by simp [v]
    have h₂ : r (1, x) = ρ₀ := by simp [r]
    change w + r (1, x) • ‖v (1, x)‖⁻¹ • v (1, x) = w - ρ₀ • w
    rw [h₁, h₂, norm_neg, norm_smul, hw, mul_one, Real.norm_of_nonneg (hρ x).le, smul_neg,
      inv_smul_smul₀ (hρ x).ne', smul_neg, sub_eq_add_neg]

/-- **Shells in the sphere are connected**: let `w` be a point of the unit sphere of a space of
dimension at least 3, and let `J` be an interval. Then the set of the points `x` of the sphere with
`|x - w| ∈ J` is connected. -/
theorem isPreconnected_sphereShell (hE : 2 < finrank ℝ E) :
    IsPreconnected {x : sphere (0 : E) 1 | ‖x.1 - w‖ ∈ J} := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  let F := (ℝ ∙ w)ᗮ
  have hF : 1 < finrank ℝ F := by
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ w)
    rw [finrank_span_singleton (by rintro rfl; simp at hw)] at h
    change 1 + finrank ℝ F = _ at h
    omega
  have hS : IsPreconnected (sphere (0 : F) 1) :=
    isPreconnected_sphere (by rw [← finrank_eq_rank]; exact_mod_cast hF) _ _
  have hSn : (sphere (0 : F) 1).Nonempty := by
    have : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    exact NormedSpace.sphere_nonempty.2 zero_le_one
  let f : ℝ × F → E := fun p => (1 - p.1 ^ 2 / 2) • w + √(1 - (1 - p.1 ^ 2 / 2) ^ 2) • p.2.1
  have hf : Continuous f := by fun_prop
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  convert ((hJ.inter ordConnected_Icc).isPreconnected (s := J ∩ Icc 0 2)).prod hS |>.image f
    hf.continuousOn using 1
  have hwF (v : F) : ⟪w, v.1⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 v.2
  ext x
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx₁ : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    have hx₂ : ‖x.1 - w‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hx₁, hw]; norm_num)
    have hh : 1 - ‖x.1 - w‖ ^ 2 / 2 = ⟪w, x.1⟫ := by
      rw [norm_sub_sq_real, hx₁, hw, real_inner_comm]
      ring
    let y : F := ⟨x.1 - ⟪w, x.1⟫ • w, Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hw]
      ring)⟩
    have hy : ‖y‖ ^ 2 = 1 - ⟪w, x.1⟫ ^ 2 := by
      change ‖x.1 - ⟪w, x.1⟫ • w‖ ^ 2 = _
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hx₁, hw, real_inner_comm,
        Real.norm_eq_abs, mul_one, sq_abs]
      ring
    have hy' : √(1 - (1 - ‖x.1 - w‖ ^ 2 / 2) ^ 2) = ‖y‖ := by
      rw [hh, ← hy, Real.sqrt_sq (norm_nonneg _)]
    obtain ⟨v, hv, hvy⟩ : ∃ v ∈ sphere (0 : F) 1, ‖y‖ • v = y := by
      by_cases h : y = 0
      · obtain ⟨v, hv⟩ := hSn
        exact ⟨v, hv, by rw [h, norm_zero, zero_smul]⟩
      · refine ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.2 ?_, ?_⟩
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
        · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]
    refine ⟨(‖x.1 - w‖, v), ⟨⟨hx, norm_nonneg _, hx₂⟩, hv⟩, ?_⟩
    change (1 - ‖x.1 - w‖ ^ 2 / 2) • w + √(1 - (1 - ‖x.1 - w‖ ^ 2 / 2) ^ 2) • v.1 = x.1
    rw [hy', hh, ← Submodule.coe_smul, hvy]
    exact add_sub_cancel _ _
  · rintro ⟨⟨ρ, v⟩, ⟨⟨hρ, h₀, h₂⟩, hv⟩, rfl⟩
    have hv₁ : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.1 hv
    have hq : 0 ≤ 1 - (1 - ρ ^ 2 / 2) ^ 2 := by
      have : ρ ^ 2 ≤ 4 := by nlinarith
      nlinarith [sq_nonneg ρ]
    have key (a : ℝ) : ‖a • w + √(1 - (1 - ρ ^ 2 / 2) ^ 2) • v.1‖ ^ 2 =
        a ^ 2 + (1 - (1 - ρ ^ 2 / 2) ^ 2) := by
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hwF, norm_smul, norm_smul,
        hw, hv₁, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        Real.sq_sqrt hq]
      ring
    refine ⟨⟨f (ρ, v), mem_sphere_zero_iff_norm.2 ?_⟩, ?_, rfl⟩
    · exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ((key _).trans (by ring))
    · change ‖f (ρ, v) - w‖ ∈ J
      have h₃ : f (ρ, v) - w = (-ρ ^ 2 / 2) • w + √(1 - (1 - ρ ^ 2 / 2) ^ 2) • v.1 := by
        simp only [f]
        module
      have h₄ : ‖f (ρ, v) - w‖ ^ 2 = ρ ^ 2 := by
        rw [h₃, key]
        ring
      rwa [(sq_eq_sq₀ (norm_nonneg _) h₀).1 h₄]

end Shell

/-! ### The closed ball -/

section Ball

variable {k : ℕ}
  (oB : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1)
    (EuclideanSpace ℝ (Fin (k + 2))) (k + 2))
  {A : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1)} (hA : IsClosed A)
  [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
  (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k) {n : ℕ} (hn : 2 ≤ n)
  {M : Type} [TopologicalSpace M] [T2Space M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
  [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
  (s : SpaceOver (knotStructure n (range (closedBallCollar (EuclideanSpace ℝ
    (Fin (k + 2 + 1)))).bottom) ((closedBallCollar _).bottom '' A)) M)
  (hs : (closedBallCollar _).IsAmenable hA oB oA hn s)
  {w : sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1} (hwA : w ∈ A)
  (hw : wildPoints k A ⊆ {w})

include oB hA oA hn hs hw

/-- The knot manifolds over the closed ball are locally Euclidean off the wild points. -/
theorem exists_isLocallyEuclideanAt_knotSpace {m : M} (hm : (s.proj m).1 ≠ w.1) :
    ∃ d, IsLocallyEuclideanAt m d := by
  have := contractibleSpace_closedBall_one (EuclideanSpace ℝ (Fin (k + 2 + 1)))
  let _ := (nonempty_chartedSpace_interior_closedBallCollar (k + 2 + 1)).some
  refine (closedBallCollar _).exists_isLocallyEuclideanAt_of_isAmenable oB hA oA hn s hs
    fun b hb h => hm ?_
  rw [h, closedBallCollar_bottom, hw hb]

include hwA in
/-- **The parts of a knot manifold over shells are simply connected**: let `A ⊂ S^{k+2}` be
connected without wild points besides `w ∈ A`, let `J ⊆ (0, ∞)` be an open interval, and let
`|a - w| ∈ J` for some value between `0` and the distance of `w` to a point of `A`. Then the part of
`M` over the points `x` of the ball with `|x - w| ∈ J` is simply connected. -/
theorem simplyConnectedSpace_knotSpace_shell [PreconnectedSpace A] {J : Set ℝ} (hJo : IsOpen J)
    (hJ : J.OrdConnected) (h0 : J ⊆ Ioi 0) {a : sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1}
    (ha : a ∈ A) {ρ : ℝ} (hρ : ρ ∈ J) (hρa : ρ ≤ ‖a.1 - w.1‖) :
    SimplyConnectedSpace {m : M | ‖(s.proj m).1 - w.1‖ ∈ J} := by
  have := contractibleSpace_closedBall_one (EuclideanSpace ℝ (Fin (k + 2 + 1)))
  let _ := (nonempty_chartedSpace_interior_closedBallCollar (k + 2 + 1)).some
  have hw₁ : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
  have ha₂ : ‖a.1 - w.1‖ ≤ 2 := (norm_sub_le _ _).trans
    (by rw [mem_sphere_zero_iff_norm.1 a.2, hw₁]; norm_num)
  have := contractibleSpace_ballShell hw₁ hJ h0 hρ (hρa.trans ha₂)
  refine (closedBallCollar _).simplyConnectedSpace_preimage oB hA oA hn s hs
    (Y := {x | ‖x.1 - w.1‖ ∈ J}) (hJo.preimage (by fun_prop)) (fun b hb hbJ => ?_) ?_ ?_
  · rw [mem_ofPred_eq, closedBallCollar_bottom, hw hb, sub_self, norm_zero] at hbJ
    exact lt_irrefl _ (h0 hbJ)
  · obtain ⟨b, hb⟩ := intermediate_value_univ (⟨w, hwA⟩ : A) ⟨a, ha⟩
      (f := fun b : A => ‖b.1.1 - w.1‖) (by fun_prop)
      ⟨by simpa using (h0 hρ).le, hρa⟩
    refine ⟨b, b.2, ?_⟩
    rw [mem_ofPred_eq, closedBallCollar_bottom, show ‖b.1.1 - w.1‖ = ρ from hb]
    exact hρ
  · convert isPreconnected_sphereShell hw₁ hJ ?_ using 1
    · ext x
      change ‖((closedBallCollar _).bottom x).1 - w.1‖ ∈ J ↔ _
      rw [closedBallCollar_bottom]
      rfl
    · rw [finrank_euclideanSpace_fin]
      omega

end Ball

end TopComb
