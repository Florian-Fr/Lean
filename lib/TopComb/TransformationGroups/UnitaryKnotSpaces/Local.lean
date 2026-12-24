module

public import TopComb.TransformationGroups.UnitaryKnotSpaces.LinearModel
public import TopComb.TransformationGroups.KnotSpaceFlat

/-!
# Local smoothness of the spaces of Gram families at locally flat points

Let `K` be `ℂ` or `ℍ`, `E = ℝ ⊕ K` of dimension `d + 1`, `X` a manifold with boundary `B` and
`A ⊆ B` a closed subset, locally flat of codimension `d + 1`. Let `S` be a Gram family for `A ⊆ B`
with the angle `ω : B - A → S(E)`. If `ω` is on the linking sphere of a point of `A` homotopic to a
linear isometry, then `W(S)` has a linear slice there
(`TopComb.UnitaryKnot.exists_isLinearSlice_flat`). Off `A` there are always linear slices
(`TopComb.UnitaryKnot.exists_isLinearSlice_boundary`). Compare the proof of Theorem V.10.2 of
G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 285, for
the orthogonal groups, and Exercise V.6 there (p. 294).
-/

@[expose] public section

noncomputable section

open Set Metric Function MulAction Topology TopologicalSpace Matrix

namespace TopComb

/-- **The collar of `D × 0` in `D × [0, 2)`.** -/
def halfCollar (D : Type) [TopologicalSpace D] : BoundaryCollar D (D × HalfOpen) where
  toFun := ⟨fun p => (p.1, ⟨⟨p.2 / 2, by have := p.2.2.1; positivity,
    by linarith [p.2.2.2]⟩, by
      change (p.2 : ℝ) / 2 < 2
      linarith [p.2.2.2]⟩), by fun_prop⟩
  isClosedEmbedding := by
    refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap (by fun_prop) ?_ ?_
    · rintro ⟨d, t⟩ ⟨d', t'⟩ h
      have h1 : d = d' := congrArg Prod.fst h
      have h2 : (t : ℝ) / 2 = t' / 2 := congrArg (fun q : D × HalfOpen => (q.2.1 : ℝ)) h
      exact Prod.ext h1 (Subtype.ext (by linarith))
    · let f : Icc (0 : ℝ) 2 → HalfOpen := fun t => ⟨⟨t / 2, by have := t.2.1; positivity,
        by linarith [t.2.2]⟩, by
          change (t : ℝ) / 2 < 2
          linarith [t.2.2]⟩
      have hf : Continuous f := by fun_prop
      have : IsProperMap (Prod.map (id : D → D) f) := isProperMap_id.prodMap hf.isProperMap
      exact this.isClosedMap
  isOpen_image_lt := by
    have h : IsOpen {q : D × HalfOpen | (q.2.1 : ℝ) < 1} := isOpen_lt (by fun_prop) (by fun_prop)
    convert h using 1
    ext ⟨d, t⟩
    constructor
    · rintro ⟨p, hp, h⟩
      have h2 : (p.2 : ℝ) / 2 = t.1 := congrArg (fun q : D × HalfOpen => (q.2.1 : ℝ)) h
      have hp' : (p.2 : ℝ) < 2 := hp
      change (t.1 : ℝ) < 1
      linarith
    · intro h
      have h' : (t.1 : ℝ) < 1 := h
      exact ⟨(d, ⟨2 * t.1, by have := t.1.2.1; positivity, by linarith⟩),
        show 2 * (t.1 : ℝ) < 2 by linarith,
        Prod.ext rfl (Subtype.ext (Subtype.ext (by change 2 * (t.1 : ℝ) / 2 = _; ring)))⟩

theorem halfCollar_bottom (D : Type) [TopologicalSpace D] (d : D) :
    (halfCollar D).bottom d = (d, ⟨⟨0, le_rfl, zero_le_two⟩, zero_lt_two⟩) :=
  Prod.ext rfl (Subtype.ext (Subtype.ext (zero_div (2 : ℝ))))

theorem mem_range_halfCollar_bottom {D : Type} [TopologicalSpace D] {q : D × HalfOpen} :
    q ∈ range (halfCollar D).bottom ↔ (q.2.1 : ℝ) = 0 := by
  constructor
  · rintro ⟨d, rfl⟩
    rw [halfCollar_bottom]
  · exact fun h => ⟨q.1, (halfCollar_bottom D q.1).trans
      (Prod.ext rfl (Subtype.ext (Subtype.ext h.symm)))⟩

instance contractibleSpace_halfOpen : ContractibleSpace HalfOpen := by
  have h : Convex ℝ (Ico (0 : ℝ) 2) := convex_Ico 0 2
  have := h.contractibleSpace ⟨0, by simp⟩
  let e : HalfOpen ≃ₜ Ico (0 : ℝ) 2 := {
    toFun := fun t => ⟨t.1, t.1.2.1, t.2⟩
    invFun := fun t => ⟨⟨t, t.2.1, t.2.2.le⟩, t.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  exact e.contractibleSpace

/-- Maps from a contractible space to a path connected space are homotopic. -/
theorem homotopic_of_contractible_source {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [ContractibleSpace Y] [PathConnectedSpace Z] (f g : C(Y, Z)) : f.Homotopic g := by
  obtain ⟨y, hy⟩ := id_nullhomotopic Y
  have h : ∀ f : C(Y, Z), f.Homotopic (.const Y (f y)) := fun f =>
    (ContinuousMap.Homotopic.refl f).comp hy
  refine (h f).trans (.trans ?_ (h g).symm)
  let γ := PathConnectedSpace.somePath (f y) (g y)
  exact ⟨⟨⟨fun p => γ p.1, by fun_prop⟩, fun _ => γ.source, fun _ => γ.target⟩⟩

namespace UnitaryKnot

variable {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
  [UnitaryScalars K] {r : ℕ} {E₁ : Type}

/-! ### The cone as a half space -/

variable (K) in
/-- **The cone of Gram matrices is a half space**: `(r, w) ↦ (w, φ(r - |w|))`,
`φ(s) = 2s/(1 + s)`. -/
def gramConeHomeomorph : gramCone K ≃ₜ ESpace K × HalfOpen where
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

omit [NormedAlgebra ℝ K] [StarRing K] [UnitaryScalars K] in
theorem coe_gramConeHomeomorph_symm (w : ESpace K) (t : HalfOpen) :
    (((gramConeHomeomorph K).symm (w, t) : gramCone K) : ℝ × ESpace K) =
      (‖w‖ + (t.1 : ℝ) / (2 - t.1), w) :=
  rfl

/-! ### The comparison over a half space chart -/

section Chart

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X] [T2Space X]
  (c : BoundaryCollar B X) {A : Set B} {S : C(X, gramCone K)}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]

/-- The radial map `(v, w) ↦ w/|w|`. -/
def radial (E₁ : Type) [TopologicalSpace E₁] : C({p : E₁ × ESpace K // p.2 ≠ 0}, ESphere K) :=
  ⟨fun p => ⟨‖p.1.2‖⁻¹ • p.1.2, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 p.2)])⟩,
    Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ (by fun_prop)
      fun p => norm_ne_zero_iff.2 p.2) (by fun_prop)) _⟩

/-- **Linear slices from half space charts.** Let `e : E₁ × E → B` and `e₀ : E₁ × E → E₁ × E` be
open embeddings and `A₀ ⊆ E₁ × E` with `e⁻¹(A) = A₀ = {p | pr₂ e₀(p) = 0}`, with connected
complement. If `ω ∘ e` and `p ↦ w/|w|`, `(v, w) = e₀(p)`, are homotopic on the complement of `A₀`,
then `W(S)` has linear slices over the image of `e`. -/
theorem exists_isLinearSlice_of_chart (h : IsGramFamily c.bottom A S)
    {e : C(E₁ × ESpace K, B)} (he : IsOpenEmbedding e)
    {e₀ : C(E₁ × ESpace K, E₁ × ESpace K)} (he₀ : IsOpenEmbedding e₀)
    {A₀ : Set (E₁ × ESpace K)} [ConnectedSpace ↥A₀ᶜ] (hA₀ : IsClosed A₀)
    (hA : ∀ p, p ∈ A₀ ↔ e p ∈ A) (hA' : ∀ p, p ∈ A₀ ↔ (e₀ p).2 = 0)
    (hh : ((gramAngle h).comp ⟨fun p : ↥A₀ᶜ => ⟨e p, fun h => p.2 ((hA p).2 h)⟩, by fun_prop⟩
        ).Homotopic
      ((radial E₁).comp ⟨fun p : ↥A₀ᶜ => ⟨e₀ p, fun h => p.2 ((hA' p).2 h)⟩, by fun_prop⟩))
    (p : GramSpace r S) (q : E₁ × ESpace K) (hp : Pullback.fst _ p = c.bottom (e q)) :
    ∃ F : Set (GramSpace r S), IsLinearSlice (Un K r) p F := by
  let j : C((E₁ × ESpace K) × HalfOpen, X) := c.openCollar.comp (e.prodMap (.id _))
  have hj : IsOpenEmbedding j := c.isOpenEmbedding_openCollar.comp (he.prodMap .id)
  let m : ((E₁ × ESpace K) × HalfOpen) ≃ₜ E₁ × gramCone K :=
    (Homeomorph.prodAssoc _ _ _).trans ((Homeomorph.refl E₁).prodCongr (gramConeHomeomorph K).symm)
  let i : C((E₁ × ESpace K) × HalfOpen, E₁ × gramCone K) :=
    (m : C(_, _)).comp (e₀.prodMap (.id _))
  have hi : IsOpenEmbedding i := m.isOpenEmbedding.comp (he₀.prodMap .id)
  have hi2 : ∀ t, ((i t).2 : ℝ × ESpace K) =
      (‖(e₀ t.1).2‖ + (t.2.1 : ℝ) / (2 - t.2.1), (e₀ t.1).2) := fun t => rfl
  have hjb : ∀ d, j ((halfCollar _).bottom d) = c.bottom (e d) := fun d => by
    rw [halfCollar_bottom]
    exact c.openCollar_eq_bottom rfl
  have h₁ : IsGramFamily (halfCollar (E₁ × ESpace K)).bottom A₀ (S.comp j) :=
    h.comap j e hjb hA fun t ht => mem_range_halfCollar_bottom.2 (c.openCollar_mem_range.1 ht)
  have hib : ∀ d, ((i ((halfCollar _).bottom d)).2 : ℝ × ESpace K) =
      (‖(e₀ d).2‖, (e₀ d).2) := fun d => by
    rw [halfCollar_bottom, hi2]
    refine Prod.ext ?_ rfl
    change ‖(e₀ d).2‖ + (0 : ℝ) / (2 - 0) = _
    rw [zero_div, add_zero]
  have h₀ : IsGramFamily (halfCollar (E₁ × ESpace K)).bottom A₀ (ContinuousMap.snd.comp i) := by
    refine ⟨fun b hb => ?_, fun b hb => ?_, fun b => ?_, fun t ht => ?_⟩
    · change (i ((halfCollar _).bottom b)).2.1.1 = 0
      rw [hib, (hA' b).1 hb, norm_zero]
    · change 0 < (i ((halfCollar _).bottom b)).2.1.1
      rw [hib]
      exact norm_pos_iff.2 fun h => hb ((hA' b).2 h)
    · change ‖(i ((halfCollar _).bottom b)).2.1.2‖ = (i ((halfCollar _).bottom b)).2.1.1
      rw [hib]
    · change ‖(i t).2.1.2‖ < (i t).2.1.1
      rw [hi2]
      have h0 : (t.2.1 : ℝ) ≠ 0 := fun h => ht (mem_range_halfCollar_bottom.2 h)
      have h1 : 0 < (t.2.1 : ℝ) := lt_of_le_of_ne t.2.1.2.1 h0.symm
      have := div_pos h1 (sub_pos.2 t.2.2)
      change ‖(e₀ t.1).2‖ < ‖(e₀ t.1).2‖ + (t.2.1 : ℝ) / (2 - t.2.1)
      linarith
  have hang : gramAngle h₁ = (gramAngle h).comp
      ⟨fun p : ↥A₀ᶜ => ⟨e p, fun h => p.2 ((hA p).2 h)⟩, by fun_prop⟩ :=
    ContinuousMap.ext fun d => Subtype.ext (by
      change (S (j _)).1.1⁻¹ • (S (j _)).1.2 =
        (S (c.bottom (e d))).1.1⁻¹ • (S (c.bottom (e d))).1.2
      rw [hjb])
  have hang₀ : gramAngle h₀ = (radial E₁).comp
      ⟨fun p : ↥A₀ᶜ => ⟨e₀ p, fun h => p.2 ((hA' p).2 h)⟩, by fun_prop⟩ :=
    ContinuousMap.ext fun d => Subtype.ext (by
      change (i ((halfCollar _).bottom d)).2.1.1⁻¹ • (i ((halfCollar _).bottom d)).2.1.2 =
        ‖(e₀ d).2‖⁻¹ • (e₀ d).2
      rw [hib])
  have hc : ContractibleSpace (E₁ × ESpace K) := RealTopologicalVectorSpace.contractibleSpace
  obtain ⟨θ, -⟩ := (h₁.equivalent_iff (r := r) hA₀ h₀).2 (by rwa [hang, hang₀])
  refine exists_isLinearSlice_of_equivalent hi hj θ p ?_
  rw [hp, ← hjb]
  exact mem_range_self _

/-- **Linear slices over points of `B - A`.** -/
theorem exists_isLinearSlice_boundary (h : IsGramFamily c.bottom A S)
    {e : C(E₁ × ESpace K, B)} (he : IsOpenEmbedding e) (heA : ∀ p, e p ∉ A)
    (p : GramSpace r S) (q : E₁ × ESpace K) (hp : Pullback.fst _ p = c.bottom (e q)) :
    ∃ F : Set (GramSpace r S), IsLinearSlice (Un K r) p F := by
  obtain ⟨u, hu⟩ := (isPathConnected_sphere (one_lt_rank_eSpace K) 0 zero_le_one).nonempty
  let φ : ESpace K → ESpace K := fun w => (Homeomorph.unitBall w : ESpace K) + u
  have hφ : IsOpenEmbedding φ := (Homeomorph.addRight u).isOpenEmbedding.comp
    (isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding)
  have hφ0 : ∀ w, φ w ≠ 0 := fun w h0 => by
    have h1 := mem_ball_zero_iff.1 (Homeomorph.unitBall w).2
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg, mem_sphere_zero_iff_norm.1 hu] at h1
    exact lt_irrefl _ h1
  let e₀ : C(E₁ × ESpace K, E₁ × ESpace K) :=
    ⟨Prod.map id φ, (IsOpenEmbedding.id.prodMap hφ).continuous⟩
  have hc : ContractibleSpace (E₁ × ESpace K) := RealTopologicalVectorSpace.contractibleSpace
  have hc' : ContractibleSpace ↥(∅ : Set (E₁ × ESpace K))ᶜ :=
    ((Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ _)).contractibleSpace
  refine exists_isLinearSlice_of_chart c h he (e₀ := e₀) (IsOpenEmbedding.id.prodMap hφ)
    (A₀ := ∅) isClosed_empty (fun p => iff_of_false id (heA p))
    (fun p => iff_of_false id (hφ0 _)) ?_ p q hp
  exact homotopic_of_contractible_source _ _

/-! ### Locally flat points of `A` -/

omit [T2Space X] [FiniteDimensional ℝ E₁] [NormedSpace ℝ E₁] in
/-- **The linking sphere** `z ↦ e(0, z)` of `A` in `B` in a flat chart `e`. -/
def linkMap (e : C(E₁ × ESpace K, B)) (heA : ∀ p, e p ∈ A ↔ p.2 = 0) : C(ESphere K, ↥Aᶜ) :=
  ⟨fun z => ⟨e (0, z), fun h => ne_zero_of_mem_unit_sphere z ((heA _).1 h)⟩, by fun_prop⟩

/-- The map of the unit sphere defined by a linear isometry. -/
def isometrySphere (ρ : ESpace K ≃ₗᵢ[ℝ] ESpace K) : C(ESphere K, ESphere K) :=
  ⟨fun z => ⟨ρ z, by simp⟩, by fun_prop⟩

omit [StarRing K] [UnitaryScalars K] [FiniteDimensional ℝ E₁] in
/-- The sphere `0 × S(E)` is a deformation retract of the pairs `(v, w)` with `w ≠ 0`. -/
theorem homotopic_link_radial :
    (ContinuousMap.id {p : E₁ × ESpace K // p.2 ≠ 0}).Homotopic
      (ContinuousMap.comp ⟨fun z : ESphere K => ⟨(0, z), ne_zero_of_mem_unit_sphere z⟩,
        by fun_prop⟩ (radial E₁)) := by
  have hpos : ∀ (t : unitInterval) (p : {p : E₁ × ESpace K // p.2 ≠ 0}),
      0 < (1 - (t : ℝ)) + t * ‖p.1.2‖⁻¹ := fun t p => by
    have h1 := inv_pos.2 (norm_pos_iff.2 p.2)
    have h2 := t.2.1
    have h3 := t.2.2
    rcases h2.eq_or_lt with h | h
    · rw [← h]
      norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 h3) (mul_pos h h1)
  refine ⟨⟨⟨fun q => ⟨((1 - (q.1 : ℝ)) • q.2.1.1,
      ((1 - (q.1 : ℝ)) + q.1 * ‖q.2.1.2‖⁻¹) • q.2.1.2),
        smul_ne_zero (hpos q.1 q.2).ne' q.2.2⟩, ?_⟩, fun p => ?_, fun p => ?_⟩⟩
  · refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (Continuous.smul
      (Continuous.add (by fun_prop) (Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop)
        fun q => norm_ne_zero_iff.2 q.2.2))) (by fun_prop))) _
  · exact Subtype.ext (Prod.ext (by simp) (by simp))
  · exact Subtype.ext (Prod.ext (by simp) (by simp [radial]))

/-- **Linear slices over locally flat points.** Let `e : E₁ × E → B` be an open embedding with
`e⁻¹(A) = E₁ × 0` such that the angle of `S` is on the linking sphere `z ↦ e(0, z)` homotopic to a
linear isometry. Then `W(S)` has linear slices over the image of `e`. -/
theorem exists_isLinearSlice_flat (h : IsGramFamily c.bottom A S)
    {e : C(E₁ × ESpace K, B)} (he : IsOpenEmbedding e) (heA : ∀ p, e p ∈ A ↔ p.2 = 0)
    (ρ : ESpace K ≃ₗᵢ[ℝ] ESpace K)
    (hρ : ((gramAngle h).comp (linkMap e heA)).Homotopic (isometrySphere ρ))
    (p : GramSpace r S) (q : E₁ × ESpace K) (hp : Pullback.fst _ p = c.bottom (e q)) :
    ∃ F : Set (GramSpace r S), IsLinearSlice (Un K r) p F := by
  let R : (E₁ × ESpace K) ≃ₜ E₁ × ESpace K :=
    (Homeomorph.refl E₁).prodCongr ρ.symm.toHomeomorph
  let e' : C(E₁ × ESpace K, B) := e.comp (R : C(_, _))
  have he' : IsOpenEmbedding e' := he.comp R.isOpenEmbedding
  let A₀ : Set (E₁ × ESpace K) := {p | p.2 = 0}
  have hA : ∀ p, p ∈ A₀ ↔ e' p ∈ A := fun p =>
    ((heA _).trans (ρ.symm.map_eq_zero_iff (x := p.2))).symm
  have hconn : ConnectedSpace ↥A₀ᶜ := by
    rw [← isConnected_iff_connectedSpace]
    have h1 : A₀ᶜ = univ ×ˢ {(0 : ESpace K)}ᶜ := by
      ext p
      simp [A₀]
    rw [h1]
    exact isConnected_univ.prod
      (isConnected_compl_singleton_of_one_lt_rank (one_lt_rank_eSpace K) 0)
  refine exists_isLinearSlice_of_chart c h he' (e₀ := .id _) .id (A₀ := A₀)
    (isClosed_eq continuous_snd continuous_const) hA (fun p => Iff.rfl) ?_ p (R.symm q)
    (by rw [hp]; exact congrArg (fun x => c.bottom (e x)) (R.apply_symm_apply q).symm)
  let F : C({p : E₁ × ESpace K // p.2 ≠ 0}, ESphere K) := (gramAngle h).comp
    ⟨fun p => ⟨e' p, fun h => p.2 ((hA p).2 h)⟩, by fun_prop⟩
  have h1 : F.Homotopic ((F.comp ⟨fun z : ESphere K => ⟨(0, z), ne_zero_of_mem_unit_sphere z⟩,
        by fun_prop⟩).comp (radial E₁)) := by
    have := (ContinuousMap.Homotopic.refl F).comp (homotopic_link_radial (K := K) (E₁ := E₁))
    exact this
  have h2 : F.comp ⟨fun z : ESphere K => ⟨(0, z), ne_zero_of_mem_unit_sphere z⟩, by fun_prop⟩ =
      ((gramAngle h).comp (linkMap e heA)).comp (isometrySphere ρ.symm) := rfl
  have h3 : (isometrySphere ρ).comp (isometrySphere ρ.symm) = .id (ESphere K) :=
    ContinuousMap.ext fun z => Subtype.ext (ρ.apply_symm_apply z)
  have h4 := hρ.comp (.refl (isometrySphere ρ.symm))
  rw [h3] at h4
  rw [h2] at h1
  exact h1.trans (h4.comp (.refl (radial E₁)))

end Chart

end UnitaryKnot

end TopComb
