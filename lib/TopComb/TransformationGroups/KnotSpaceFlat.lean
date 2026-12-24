module

public import TopComb.TransformationGroups.KnotSpaceLocal
public import TopComb.TransformationGroups.SecondClassificationTheoremCircle

/-!
# Local smoothness of amenable orthogonal group spaces

Let `X` be a compact contractible `(k + 3)`-manifold with boundary `B`, `k ≥ 1`, and `A ⊆ B` a
closed oriented `k`-manifold. An `O(n)`-space over `X`, `n ≥ 2`, with orbit types `O(n)/O(n)` on
`A`, `O(n)/O(n - 1)` on `B - A` and `O(n)/O(n - 2)` on `X - B` has linear slices at all points off
`A` (`TopComb.BoundaryCollar.exists_isLinearSlice_of_notMem`). At a point of `A` where `A` is
locally flat in `B` it has a linear slice when the invariant there is `±1`
(`TopComb.BoundaryCollar.exists_isLinearSlice_of_isLocallyFlatAt`). This is one half of
Theorem V.10.2 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 285.
-/

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace MulAction Matrix Module TauCeti

namespace TopComb

open AlexanderDuality

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-- **Locally flat points**: the closed set `A ⊆ B` is a locally flat submanifold of dimension `k`
and codimension two at `a` when there is an open embedding `e : ℝᵏ × ℂ → B` with `e(0, 0) = a` and
`e⁻¹(A) = ℝᵏ × 0`. Off such points `A` is *wild*. -/
def IsLocallyFlatAt {B : Type} [TopologicalSpace B] (k : ℕ) (A : Set B) (a : B) : Prop :=
  ∃ e : C(EuclideanSpace ℝ (Fin k) × ℂ, B), IsOpenEmbedding e ∧ (∀ p, e p ∈ A ↔ p.2 = 0) ∧
    e (0, 0) = a

/-! ### The cone as a half space -/

/-- The interval `[0, 2)` of a collar. -/
abbrev HalfOpen : Type := {t : Icc (0 : ℝ) 2 // (t : ℝ) < 2}

/-- **The cone of Gram matrices is a half space**: `(r, w) ↦ (w, φ(r - |w|))`,
`φ(s) = 2s/(1 + s)`. -/
def gramConeHomeomorph : gramCone ≃ₜ ℂ × HalfOpen where
  toFun q := (q.1.2, ⟨⟨2 * (q.1.1 - ‖q.1.2‖) / (1 + (q.1.1 - ‖q.1.2‖)), by
    have h : 0 ≤ q.1.1 - ‖q.1.2‖ := sub_nonneg.2 q.2
    exact ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; linarith⟩⟩, by
    have h : 0 ≤ q.1.1 - ‖q.1.2‖ := sub_nonneg.2 q.2
    change 2 * (q.1.1 - ‖q.1.2‖) / (1 + (q.1.1 - ‖q.1.2‖)) < 2
    rw [div_lt_iff₀ (by positivity)]
    linarith⟩)
  invFun p := ⟨(‖p.1‖ + (p.2.1 : ℝ) / (2 - p.2.1), p.1), by
    change ‖p.1‖ ≤ ‖p.1‖ + (p.2.1 : ℝ) / (2 - p.2.1)
    have := div_nonneg p.2.1.2.1 (sub_nonneg.2 p.2.2.le)
    linarith⟩
  left_inv q := by
    have h : 0 ≤ q.1.1 - ‖q.1.2‖ := sub_nonneg.2 q.2
    refine Subtype.ext (Prod.ext ?_ rfl)
    change ‖q.1.2‖ + 2 * (q.1.1 - ‖q.1.2‖) / (1 + (q.1.1 - ‖q.1.2‖)) /
      (2 - 2 * (q.1.1 - ‖q.1.2‖) / (1 + (q.1.1 - ‖q.1.2‖))) = q.1.1
    have h₁ : (1 + (q.1.1 - ‖q.1.2‖)) ≠ 0 := by positivity
    have h₂ : 2 - 2 * (q.1.1 - ‖q.1.2‖) / (1 + (q.1.1 - ‖q.1.2‖)) =
        2 / (1 + (q.1.1 - ‖q.1.2‖)) := by
      field_simp
      ring
    rw [h₂, div_div_div_cancel_right₀ h₁, mul_div_cancel_left₀ _ two_ne_zero]
    ring
  right_inv p := by
    refine Prod.ext rfl (Subtype.ext (Subtype.ext ?_))
    change 2 * (‖p.1‖ + (p.2.1 : ℝ) / (2 - p.2.1) - ‖p.1‖) /
      (1 + (‖p.1‖ + (p.2.1 : ℝ) / (2 - p.2.1) - ‖p.1‖)) = p.2.1
    have h₁ : (2 - (p.2.1 : ℝ)) ≠ 0 := (sub_pos.2 p.2.2).ne'
    rw [add_sub_cancel_left]
    have h₂ : 1 + (p.2.1 : ℝ) / (2 - p.2.1) = 2 / (2 - p.2.1) := by
      field_simp
      ring
    rw [h₂, ← mul_div_assoc, div_div_div_cancel_right₀ h₁, mul_div_cancel_left₀ _ two_ne_zero]
  continuous_toFun := by
    refine Continuous.prodMk (by fun_prop) (Continuous.subtype_mk (Continuous.subtype_mk
      (Continuous.div (by fun_prop) (by fun_prop) fun q => ?_) _) _)
    have h : 0 ≤ q.1.1 - ‖q.1.2‖ := sub_nonneg.2 q.2
    positivity
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.add (by fun_prop)
      (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_)) (by fun_prop)) _
    exact (sub_pos.2 p.2.2).ne'

theorem gramConeHomeomorph_fst (q : gramCone) : (gramConeHomeomorph q).1 = q.1.2 :=
  rfl

theorem gramConeHomeomorph_snd_eq_zero (q : gramCone) :
    ((gramConeHomeomorph q).2.1 : ℝ) = 0 ↔ ‖q.1.2‖ = q.1.1 := by
  have h : 0 ≤ q.1.1 - ‖q.1.2‖ := sub_nonneg.2 q.2
  change 2 * (q.1.1 - ‖q.1.2‖) / (1 + (q.1.1 - ‖q.1.2‖)) = 0 ↔ _
  rw [div_eq_zero_iff, or_iff_left (by positivity), mul_eq_zero, or_iff_right two_ne_zero,
    sub_eq_zero, eq_comm]

namespace BoundaryCollar

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)

/-! ### Half space charts -/

/-- The open collar `B × [0, 2) → X`. -/
def openCollar : C(B × HalfOpen, X) :=
  ⟨fun p => c.toFun (p.1, p.2.1), by fun_prop⟩

theorem isOpenEmbedding_openCollar : IsOpenEmbedding c.openCollar := by
  refine ⟨c.isClosedEmbedding.isEmbedding.comp (IsEmbedding.id.prodMap .subtypeVal), ?_⟩
  convert c.isOpen_image_lt using 1
  ext x
  exact ⟨fun ⟨p, hp⟩ => ⟨(p.1, p.2.1), p.2.2, hp⟩, fun ⟨p, hp, h⟩ => ⟨(p.1, ⟨p.2, hp⟩), h⟩⟩

theorem openCollar_mem_range {p : B × HalfOpen} :
    c.openCollar p ∈ range c.bottom ↔ (p.2.1 : ℝ) = 0 := by
  refine ⟨fun ⟨b, hb⟩ => ?_, fun h => ⟨p.1, ?_⟩⟩
  · rw [bottom_eq] at hb
    exact congrArg (fun q : B × Icc (0 : ℝ) 2 => (q.2 : ℝ))
      (c.isClosedEmbedding.injective hb).symm
  · rw [bottom_eq]
    exact congrArg c.toFun (Prod.ext rfl (Subtype.ext h.symm))

theorem openCollar_eq_bottom {p : B × HalfOpen} (h : (p.2.1 : ℝ) = 0) :
    c.openCollar p = c.bottom p.1 := by
  rw [bottom_eq]
  exact congrArg c.toFun (Prod.ext rfl (Subtype.ext h))

variable {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]

/-- **The chart `E₁ × C → X`** of an open embedding `e : E₁ × ℂ → B`. -/
def coneChart (e : C(E₁ × ℂ, B)) : C(E₁ × gramCone, X) :=
  ⟨fun p => c.openCollar (e (p.1, (gramConeHomeomorph p.2).1), (gramConeHomeomorph p.2).2),
    by fun_prop⟩

omit [NormedSpace ℝ E₁] in
theorem isOpenEmbedding_coneChart {e : C(E₁ × ℂ, B)} (he : IsOpenEmbedding e) :
    IsOpenEmbedding (c.coneChart e) :=
  c.isOpenEmbedding_openCollar.comp ((he.prodMap .id).comp
    (((Homeomorph.refl E₁).prodCongr gramConeHomeomorph).trans
      (Homeomorph.prodAssoc _ _ _).symm).isOpenEmbedding)

omit [NormedSpace ℝ E₁] in
theorem coneChart_mem_range {e : C(E₁ × ℂ, B)} {p : E₁ × gramCone} :
    c.coneChart e p ∈ range c.bottom ↔ ‖p.2.1.2‖ = p.2.1.1 :=
  c.openCollar_mem_range.trans (gramConeHomeomorph_snd_eq_zero p.2)

omit [NormedSpace ℝ E₁] in
theorem coneChart_eq_bottom {e : C(E₁ × ℂ, B)} {p : E₁ × gramCone} (h : ‖p.2.1.2‖ = p.2.1.1) :
    c.coneChart e p = c.bottom (e (p.1, p.2.1.2)) :=
  c.openCollar_eq_bottom ((gramConeHomeomorph_snd_eq_zero p.2).2 h)

omit [NormedSpace ℝ E₁] in
/-- The chart carries the vertex set `E₁ × 0` to `A`, where `e⁻¹(A) = E₁ × 0`. -/
theorem coneChart_mem_image {e : C(E₁ × ℂ, B)} {A : Set B} {p : E₁ × gramCone}
    (he : e (p.1, p.2.1.2) ∈ A ↔ p.2.1.2 = 0) : c.coneChart e p ∈ c.bottom '' A ↔ p.2.1 = 0 := by
  constructor
  · rintro ⟨a, ha, h⟩
    have h₁ := c.coneChart_mem_range.1 ⟨a, h⟩
    rw [c.coneChart_eq_bottom h₁] at h
    have h₂ := he.1 (c.isClosedEmbedding_bottom.injective h ▸ ha)
    exact Prod.ext (by rw [← h₁, h₂, norm_zero]; rfl) h₂
  · intro h
    have h₁ : ‖p.2.1.2‖ = p.2.1.1 := by rw [h]; exact norm_zero
    exact ⟨_, he.2 (by rw [h]; rfl), (c.coneChart_eq_bottom h₁).symm⟩

/-! ### Points off `A` -/

/-- Maps from a contractible space to the circle are homotopic. -/
theorem _root_.TopComb.homotopic_circle_of_contractible {Y : Type*} [TopologicalSpace Y]
    [ContractibleSpace Y] (f g : C(Y, Circle)) : f.Homotopic g := by
  obtain ⟨θ, hθ⟩ := exists_exp_eq_of_contractible f
  obtain ⟨θ', hθ'⟩ := exists_exp_eq_of_contractible g
  exact homotopic_of_exp_mul_eq (θ := θ - θ') fun y => by
    rw [hθ, hθ', ContinuousMap.sub_apply, ← Circle.exp_add, sub_add_cancel]

/-- **Charts with a prescribed point.** -/
theorem _root_.TopComb.exists_chart_at {M E F : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (h : finrank ℝ F = finrank ℝ E) (x : M) (y : F) :
    ∃ f : C(F, M), IsOpenEmbedding f ∧ f y = x := by
  obtain ⟨φ, hφ, v, hv⟩ := isLocallyEuclideanAt_of_chartedSpace (E := E) x
  let L : F ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [h, finrank_euclideanSpace_fin])
  let e : F ≃ₜ EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    L.toHomeomorph.trans (Homeomorph.addRight (v - L y))
  refine ⟨⟨φ ∘ e, hφ.continuous.comp e.continuous⟩, hφ.comp e.isOpenEmbedding, ?_⟩
  change φ (L y + (v - L y)) = x
  rw [add_sub_cancel, hv]

variable [T2Space X] {A : Set B} {S : C(X, gramCone)} {n : ℕ} (hn : 2 ≤ n)
  [FiniteDimensional ℝ E₁]

/-- **Linear slices over interior points.** -/
theorem exists_isLinearSlice_interior (h : IsGramFamily (range c.bottom) (c.bottom '' A) S)
    {f : C(E₁ × ℝ × ℂ, X)} (hf : IsOpenEmbedding f) (hfB : ∀ p, f p ∉ range c.bottom)
    (p : GramSpace hn S) (hp : Pullback.fst _ p = f (0, 1, 0)) :
    ∃ F : Set (GramSpace hn S), IsLinearSlice (orthogonalGroup (Fin n) ℝ) p F := by
  let T := {t : E₁ × gramCone // ‖t.2.1.2‖ < t.2.1.1}
  let i : C(T, E₁ × gramCone) := ⟨Subtype.val, continuous_subtype_val⟩
  have hT : IsOpen {t : E₁ × gramCone | ‖t.2.1.2‖ < t.2.1.1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have hi : IsOpenEmbedding i := hT.isOpenEmbedding_subtypeVal
  let i' : T → E₁ × ℝ × ℂ := fun t => (t.1.1, t.1.2.1)
  have hi' : IsOpenEmbedding i' := by
    refine ⟨(IsEmbedding.id.prodMap .subtypeVal).comp .subtypeVal, ?_⟩
    have : range i' = {q | ‖q.2.2‖ < q.2.1} := by
      ext q
      exact ⟨fun ⟨t, ht⟩ => ht ▸ t.2, fun hq =>
        have hq' : ‖q.2.2‖ < q.2.1 := hq
        ⟨⟨(q.1, ⟨q.2, hq'.le⟩), hq⟩, rfl⟩⟩
    rw [this]
    exact isOpen_lt (by fun_prop) (by fun_prop)
  let j : C(T, X) := ⟨f ∘ i', f.continuous.comp hi'.continuous⟩
  have hB' (t : T) : t ∈ (∅ : Set T) ↔ j t ∈ range c.bottom :=
    ⟨fun h => h.elim, fun h => hfB _ h⟩
  have hA' (t : T) : t ∈ (∅ : Set T) ↔ j t ∈ c.bottom '' A :=
    ⟨fun h => h.elim, fun h => hfB _ (image_subset_range _ _ h)⟩
  have h₀ : IsGramFamily (∅ : Set T) ∅ (ContinuousMap.snd.comp i) := isGramFamily_model
    (fun t => ⟨fun h => h.elim, fun h => by
      have h₁ := t.2
      rw [show t.1.2.1 = 0 from h] at h₁
      exact absurd h₁ (by simp)⟩)
    fun t => ⟨fun h => h.elim, fun h => absurd h t.2.ne⟩
  have hE : IsEmpty ↥((∅ : Set T) \ ∅) := ⟨fun t => t.2.1⟩
  refine exists_isLinearSlice_gramSpace hn hi (hf.comp hi') isClosed_empty isClosed_empty
    (subset_refl _) (h.comap j hA' hB') h₀ (.inl ?_) p ?_
  · rw [show gramAngle (h.comap j hA' hB') = gramAngle h₀ from
      ContinuousMap.ext fun t => hE.elim t]
  · rw [hp]
    exact ⟨⟨(0, ⟨(1, 0), by simp [gramCone]⟩), by simp⟩, rfl⟩

/-- **Linear slices over points of `B - A`.** -/
theorem exists_isLinearSlice_boundary (h : IsGramFamily (range c.bottom) (c.bottom '' A) S)
    {e : C(E₁ × ℂ, B)} (he : IsOpenEmbedding e) (heA : ∀ p, e p ∉ A)
    (p : GramSpace hn S) (hp : Pullback.fst _ p = c.bottom (e (0, 1))) :
    ∃ F : Set (GramSpace hn S), IsLinearSlice (orthogonalGroup (Fin n) ℝ) p F := by
  let T := {t : E₁ × gramCone // 0 < t.2.1.2.re}
  have hT : IsOpen {t : E₁ × gramCone | 0 < t.2.1.2.re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (by fun_prop))
  let i : C(T, E₁ × gramCone) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : IsOpenEmbedding i := hT.isOpenEmbedding_subtypeVal
  have h0 (t : T) : t.1.2.1.2 ≠ 0 := fun h => by
    have := t.2
    rw [h] at this
    exact lt_irrefl _ this
  let j : C(T, X) := (c.coneChart e).comp i
  let B' : Set T := {t | ‖t.1.2.1.2‖ = t.1.2.1.1}
  have hB' (t : T) : t ∈ B' ↔ j t ∈ range c.bottom := c.coneChart_mem_range.symm
  have hA' (t : T) : t ∈ (∅ : Set T) ↔ j t ∈ c.bottom '' A := by
    refine ⟨fun h => h.elim, fun h => h0 t ?_⟩
    exact congrArg Prod.snd ((c.coneChart_mem_image (iff_of_false (heA _) (h0 t))).1 h)
  have h₀ : IsGramFamily B' ∅ (ContinuousMap.snd.comp i) := isGramFamily_model
    (fun t => ⟨fun h => h.elim, fun h => h0 t (congrArg Prod.snd h)⟩) fun t => Iff.rfl
  have hcon : ContractibleSpace ↥(B' \ ∅) := by
    let D : Set (E₁ × ℂ) := {q | 0 < q.2.re}
    have hD : Convex ℝ D := convex_halfSpace_gt
      (f := fun q : E₁ × ℂ => q.2.re) ⟨fun _ _ => by simp, fun _ _ => by simp⟩ 0
    have : ContractibleSpace D := hD.contractibleSpace ⟨(0, 1), by simp [D]⟩
    have hc : Continuous fun t : ↥(B' \ ∅) => (t.1.1.1, t.1.1.2.1.2) := by
      have h₁ : Continuous fun t : ↥(B' \ ∅) => i t.1 := i.continuous.comp continuous_subtype_val
      exact (continuous_fst.comp h₁).prodMk (continuous_snd.comp
        (continuous_subtype_val.comp (continuous_snd.comp h₁)))
    let φ : ↥(B' \ ∅) ≃ₜ D := {
      toFun := fun t => ⟨(t.1.1.1, t.1.1.2.1.2), t.1.2⟩
      invFun := fun q => ⟨⟨(q.1.1, ⟨(‖q.1.2‖, q.1.2), le_refl ‖q.1.2‖⟩), q.2⟩, rfl, id⟩
      left_inv := fun t => Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext
        (Prod.ext t.2.1 rfl))))
      right_inv := fun q => rfl
      continuous_toFun := hc.subtype_mk _
      continuous_invFun := by fun_prop }
    exact φ.toHomotopyEquiv.contractibleSpace
  refine exists_isLinearSlice_gramSpace hn hi ((c.isOpenEmbedding_coneChart he).comp hi)
    (isClosed_eq (by fun_prop) (by fun_prop)) isClosed_empty (empty_subset _)
    (h.comap j hA' hB') h₀ (.inl (homotopic_circle_of_contractible _ _)) p ?_
  rw [hp]
  exact ⟨⟨(0, ⟨(1, 1), by simp [gramCone]⟩), by simp⟩,
    c.coneChart_eq_bottom norm_one⟩

/-! ### Locally flat points of `A` -/

/-- **Linear slices over locally flat points.** Let `e : E₁ × ℂ → B` be an open embedding with
`e⁻¹(A) = E₁ × 0` such that the angle of `S` has degree `±1` on the circle `z ↦ e(0, z)`. Then
`W(S)` has a linear slice at the point over `e(0, 0)`. -/
theorem exists_isLinearSlice_flat (hA : IsClosed A)
    (h : IsGramFamily (range c.bottom) (c.bottom '' A) S)
    {e : C(E₁ × ℂ, B)} (he : IsOpenEmbedding e) (heA : ∀ p, e p ∈ A ↔ p.2 = 0)
    (hu : IsUnit ((c.knotAngle hA h).comp (linkingCircle hA e heA 0)).circleDegree)
    (p : GramSpace hn S) (hp : Pullback.fst _ p = c.bottom (e (0, 0))) :
    ∃ F : Set (GramSpace hn S), IsLinearSlice (orthogonalGroup (Fin n) ℝ) p F := by
  let i : C(E₁ × gramCone, E₁ × gramCone) := ContinuousMap.id _
  let j : C(E₁ × gramCone, X) := c.coneChart e
  let B' : Set (E₁ × gramCone) := {t | ‖t.2.1.2‖ = t.2.1.1}
  let A' : Set (E₁ × gramCone) := {t | t.2.1 = 0}
  have hB' (t) : t ∈ B' ↔ j t ∈ range c.bottom := c.coneChart_mem_range.symm
  have hA' (t) : t ∈ A' ↔ j t ∈ c.bottom '' A := (c.coneChart_mem_image (heA _)).symm
  have h₀ : IsGramFamily B' A' (ContinuousMap.snd.comp i) :=
    isGramFamily_model (fun t => Iff.rfl) fun t => Iff.rfl
  have hj := h.comap j hA' hB'
  have hAB : A' ⊆ B' := fun t ht => by
    change ‖t.2.1.2‖ = t.2.1.1
    rw [show t.2.1 = 0 from ht]
    exact norm_zero
  have hne (t : ↥(B' \ A')) : t.1.2.1.2 ≠ 0 := fun h₁ => t.2.2 (Prod.ext
    ((show ‖t.1.2.1.2‖ = t.1.2.1.1 from t.2.1).symm.trans (by rw [h₁, norm_zero]; rfl)) h₁)
  let ρ : C(↥(B' \ A'), E₁ × {w : ℂ // w ≠ 0}) := ⟨fun t => (t.1.1, ⟨t.1.2.1.2, hne t⟩), by
    fun_prop⟩
  let ε : C(E₁ × {w : ℂ // w ≠ 0}, complOpens hA) :=
    ⟨fun q => ⟨e (q.1, q.2.1), fun hq => q.2.2 ((heA _).1 hq)⟩, by fun_prop⟩
  let H := circleHomotopyEquiv (0 : E₁)
  let φ : C(Circle, Circle) := (c.knotAngle hA h).comp (linkingCircle hA e heA 0)
  let ζ : C(↥(B' \ A'), Circle) := H.invFun.comp ρ
  have h₁ : gramAngle hj = ((c.knotAngle hA h).comp ε).comp ρ := by
    refine ContinuousMap.ext fun t => Subtype.ext ?_
    change (S (c.coneChart e t)).1.2 / ((S (c.coneChart e t)).1.1 : ℂ) =
      (S (c.bottom (e (t.1.1, t.1.2.1.2)))).1.2 / ((S (c.bottom (e (t.1.1, t.1.2.1.2)))).1.1 : ℂ)
    rw [c.coneChart_eq_bottom t.2.1]
  have h₂ : gramAngle h₀ = ζ := by
    refine ContinuousMap.ext fun t => Subtype.ext ?_
    change t.1.2.1.2 / (t.1.2.1.1 : ℂ) = t.1.2.1.2 / (‖t.1.2.1.2‖ : ℂ)
    rw [show ‖t.1.2.1.2‖ = t.1.2.1.1 from t.2.1]
  have h₃ : (gramAngle hj).Homotopic (φ.comp ζ) := by
    rw [h₁]
    have := ((ContinuousMap.Homotopic.refl ((c.knotAngle hA h).comp ε)).comp
      H.right_inv.symm).comp (.refl ρ)
    exact this
  refine exists_isLinearSlice_gramSpace hn (i := i) IsOpenEmbedding.id
    (c.isOpenEmbedding_coneChart he) (isClosed_eq (by fun_prop) (by fun_prop))
    (isClosed_eq (by fun_prop) continuous_const) hAB hj h₀ ?_ p ?_
  · rw [h₂]
    rcases Int.isUnit_iff.1 hu with hd | hd
    · refine .inl (h₃.trans ?_)
      have : φ.Homotopic (ContinuousMap.id Circle) :=
        ContinuousMap.homotopic_iff_circleDegree_eq.2
          (hd.trans ContinuousMap.circleDegree_id.symm)
      exact this.comp (.refl ζ)
    · refine .inr (h₃.trans ?_)
      have : φ.Homotopic ⟨fun z => (ContinuousMap.id Circle z)⁻¹,
          (ContinuousMap.id Circle).continuous.inv⟩ :=
        ContinuousMap.homotopic_iff_circleDegree_eq.2 (hd.trans (by
          rw [ContinuousMap.circleDegree_inv, ContinuousMap.circleDegree_id]))
      exact this.comp (.refl ζ)
  · rw [hp]
    exact ⟨(0, ⟨0, by simp [gramCone]⟩), c.coneChart_eq_bottom norm_zero⟩

/-! ### The spaces over a contractible manifold -/

section Manifold

omit [T2Space X] [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] in
/-- Linear slices are carried by equivalences over `X`. -/
theorem _root_.TopComb.SpaceOver.Equivalent.exists_isLinearSlice {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {σ : X → OrbitType G}
    {W W' : Type*} [TopologicalSpace W] [T1Space W] [MulAction G W] [ContinuousSMul G W]
    [TopologicalSpace W'] [T1Space W'] [MulAction G W'] [ContinuousSMul G W']
    {s : SpaceOver σ W} {s' : SpaceOver σ W'} (h : s.Equivalent s') {x : X}
    (hx : ∀ w', s'.proj w' = x → ∃ F : Set W', IsLinearSlice G w' F) {w : W}
    (hw : s.proj w = x) : ∃ F : Set W, IsLinearSlice G w F := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨F, hF⟩ := hx (θ w) ((hθ w).trans hw)
  have h₁ := hF.map θ.symm.toHomeomorph.isOpenEmbedding fun g y => θ.symm.map_smul g y
  exact ⟨_, (θ.symm_apply_apply w) ▸ h₁⟩

variable [CompactSpace X] [SecondCountableTopology X] [ContractibleSpace X] {k : ℕ}
  [ChartedSpace (EuclideanSpace ℝ (Fin (k + 3))) ↥(range c.bottom)ᶜ]
  [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) B]
  (oB : HomologicalOrientation B (EuclideanSpace ℝ (Fin (k + 2))) (k + 2)) (hA : IsClosed A)
  [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
  (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k)
  {W : Type} [TopologicalSpace W] [T2Space W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
  [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W]
  (s : SpaceOver (knotStructure n (range c.bottom) (c.bottom '' A)) W)

include hn hA oB oA in
/-- **`O(n)`-spaces over `X` have linear slices at all points off `A`.** -/
theorem exists_isLinearSlice_of_notMem {w : W} (hw : s.proj w ∉ c.bottom '' A) :
    ∃ F : Set W, IsLinearSlice (orthogonalGroup (Fin n) ℝ) w F := by
  have := c.pathConnectedSpace_compl hA oB oA
  have : ConnectedSpace ↥Aᶜ := inferInstanceAs (ConnectedSpace (complOpens hA))
  have : MetrizableSpace X := metrizableSpace_of_t3_secondCountable X
  obtain ⟨S, h, hs⟩ := exists_gramSpaceOver_equivalent hn c hA s
  have : T2Space (GramSpace hn S) := inferInstanceAs (T2Space (Subtype _))
  refine hs.exists_isLinearSlice (fun w' hw' => ?_) rfl
  rw [gramSpaceOver_proj] at hw'
  by_cases hB : s.proj w ∈ range c.bottom
  · obtain ⟨b, hb⟩ := hB
    have hbA : b ∈ Aᶜ := fun hbA => hw ⟨b, hbA, hb⟩
    obtain ⟨f, hf, hfb⟩ := exists_chart_at (E := EuclideanSpace ℝ (Fin (k + 2)))
      (F := EuclideanSpace ℝ (Fin k) × ℂ) (M := complOpens hA) (by simp) ⟨b, hbA⟩ (0, 1)
    refine c.exists_isLinearSlice_boundary hn h
      (e := ⟨fun q => (f q : B), continuous_subtype_val.comp f.continuous⟩)
      (hA.isOpen_compl.isOpenEmbedding_subtypeVal.comp hf) (fun q => (f q).2) w' ?_
    rw [hw', ← hb]
    exact congrArg (fun q : complOpens hA => c.bottom q) hfb.symm
  · obtain ⟨f, hf, hfb⟩ := exists_chart_at (E := EuclideanSpace ℝ (Fin (k + 3)))
      (F := EuclideanSpace ℝ (Fin k) × ℝ × ℂ) (M := ↥(range c.bottom)ᶜ)
      (by simp) ⟨_, hB⟩ (0, 1, 0)
    refine c.exists_isLinearSlice_interior hn h
      (f := ⟨fun q => (f q : X), continuous_subtype_val.comp f.continuous⟩)
      (c.isClosed_range_bottom.isOpen_compl.isOpenEmbedding_subtypeVal.comp hf)
      (fun q => (f q).2) w' ?_
    rw [hw']
    exact congrArg Subtype.val hfb.symm

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [ContractibleSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (k + 3))) ↥(range c.bottom)ᶜ] in
/-- **The invariant at a locally flat point** is, up to sign, the degree of the angle on a small
circle around `A`. -/
theorem isUnit_knotDegree_iff (h : IsGramFamily (range c.bottom) (c.bottom '' A) S)
    {e : C(EuclideanSpace ℝ (Fin k) × ℂ, B)} (he : IsOpenEmbedding e)
    (heA : ∀ p, e p ∈ A ↔ p.2 = 0) {a : A} (ha : (a : B) = e (0, 0)) :
    IsUnit (c.knotDegree hA oB oA h a) ↔
      IsUnit ((c.knotAngle hA h).comp (linkingCircle hA e heA 0)).circleDegree := by
  have := isCompact_iff_compactSpace.1 hA.isCompact
  obtain ⟨g, hg, hgm⟩ := exists_meridian_eq oB finrank_euclideanSpace_fin hA oA
    finrank_euclideanSpace_fin rfl he heA 0 ha
  obtain ⟨u, hu⟩ := exists_circlePairing_generator hg
  have h₁ : c.knotDegree hA oB oA h a =
      u * ((c.knotAngle hA h).comp (linkingCircle hA e heA 0)).circleDegree :=
    (congrArg (circlePairing (c.knotAngle hA h)) hgm).trans
      ((circlePairing_map _ _ _).trans (hu _))
  rw [h₁, IsUnit.mul_iff]
  exact and_iff_right u.isUnit

omit [CompactSpace X] [SecondCountableTopology X] [ContractibleSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (k + 3))) ↥(range c.bottom)ᶜ] in
include hn hA in
/-- **`O(n)`-spaces over `X` have linear slices at the points over a locally flat point `a` of `A`
at which the invariant is `±1`**, in particular amenable spaces do. -/
theorem exists_isLinearSlice_of_isLocallyFlatAt
    (hs : c.IsAmenable hA oB oA hn s) {a : A} (ha : IsLocallyFlatAt k A (a : B)) {w : W}
    (hw : s.proj w = c.bottom a) : ∃ F : Set W, IsLinearSlice (orthogonalGroup (Fin n) ℝ) w F := by
  obtain ⟨S, h, hs, hu⟩ := hs
  obtain ⟨e, he, heA, hea⟩ := ha
  have : T2Space (GramSpace hn S) := inferInstanceAs (T2Space (Subtype _))
  refine hs.exists_isLinearSlice (fun w' hw' => ?_) hw
  exact c.exists_isLinearSlice_flat hn hA h he heA
    ((c.isUnit_knotDegree_iff oB hA oA h he heA hea.symm).1 (hu a)) w' (hw'.trans (by rw [hea]))

end Manifold

end BoundaryCollar

end TopComb
