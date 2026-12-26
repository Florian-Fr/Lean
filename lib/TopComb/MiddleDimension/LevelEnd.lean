module

public import TopComb.MiddleDimension.HeightFunction
public import TopComb.MiddleDimension.LevelFilling

@[expose] public section

/-!
# The end of a level of a replacement

Let `X` be a framed filling, and let `Z` be the replacement of a tube in `X × ℝ` that lies over the
part `{f > δ}` of `X`, where `f` is the distance of the collar. The part of `X × ℝ` over the collar
`{f < δ}` is a part of `Z`. If a function `g` on `Z` is equal to the height outside of a compact
set, its levels are copies `X × c` of `X` near the end, with the framing of `X`
(`TopComb.MiddleDimension.IsHeight.exists_isLevelEnd`).

* `TopComb.MiddleDimension.endDist`: the extension of the distance `f` to `Z`;
* `TopComb.MiddleDimension.endMap`, `TopComb.MiddleDimension.endProj`: the inclusion of the copy
  `X × c` and the projection to `X`;
* `TopComb.MiddleDimension.ExtendsFraming`: the framing of `Z` extends the one of `X × ℝ`.
-/

noncomputable section

open Set Function Topology Manifold Module TauCeti Metric TopologicalSpace
open TopComb.FramedSurgery TopComb.FramedManifolds
open DifferentialGeometry.Topology

open scoped ContDiff Manifold

namespace TopComb.MiddleDimension

attribute [local instance] lineCharts

section Maps

variable {E X Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [TopologicalSpace Z]
  [ChartedSpace (E × ℝ) Z] {i l : ℕ}
  {φ : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1)) → X × ℝ}
  {h : IsSphereTube (E := E × ℝ) φ} {s₁ : h.compl → Z}
  {s₂ : EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l → Z}

/-- The function on `Z` that is `min(ρ(x), δ)` at `s₁(x, t)` and `δ` at the other points. -/
def endDist (s₁ : h.compl → Z) (ρ : X → ℝ) (δ : ℝ) : Z → ℝ :=
  extend s₁ (fun x ↦ min (ρ (x : X × ℝ).1) δ) fun _ ↦ δ

theorem endDist_left (r : IsReplacement h s₁ s₂) (ρ : X → ℝ) (δ : ℝ) (x : h.compl) :
    endDist s₁ ρ δ (s₁ x) = min (ρ (x : X × ℝ).1) δ :=
  r.isOpenEmbedding_left.injective.extend_apply _ _ _

theorem endDist_right (r : IsReplacement h s₁ s₂) {ρ : X → ℝ} {δ : ℝ}
    (hφ : ∀ p, δ < ρ (φ p).1) (q) : endDist s₁ ρ δ (s₂ q) = δ := by
  by_cases hz : ∃ x, s₁ x = s₂ q
  · obtain ⟨x, hx⟩ := hz
    obtain ⟨p, -, hp, -⟩ := (r.eq_iff x q).1 hx
    rw [← hx, endDist_left r, ← hp]
    exact min_eq_right (hφ p).le
  · exact extend_apply' _ _ _ hz

theorem continuous_endDist (r : IsReplacement h s₁ s₂) {ρ : X → ℝ} (hρ : Continuous ρ) {δ : ℝ}
    (hφ : ∀ p, δ < ρ (φ p).1) : Continuous (endDist s₁ ρ δ) := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  rcases r.mem_range_or z with ⟨x, rfl⟩ | ⟨q, rfl⟩
  · refine r.isOpenEmbedding_left.continuousAt_iff.1 (Continuous.continuousAt ?_)
    exact (((hρ.comp (continuous_fst.comp continuous_subtype_val)).min continuous_const).congr
      fun x ↦ (endDist_left r ρ δ x).symm)
  · refine r.isOpenEmbedding_right.continuousAt_iff.1 (Continuous.continuousAt ?_)
    exact (continuous_const (y := δ)).congr fun q ↦ (endDist_right r hφ q).symm

theorem exists_left_of_endDist (r : IsReplacement h s₁ s₂) {ρ : X → ℝ} {δ : ℝ}
    {z : Z} (hz : endDist s₁ ρ δ z < δ) : ∃ x : h.compl, s₁ x = z ∧ ρ (x : X × ℝ).1 < δ ∧
      endDist s₁ ρ δ z = ρ (x : X × ℝ).1 := by
  by_cases hx : ∃ x, s₁ x = z
  · obtain ⟨x, rfl⟩ := hx
    rw [endDist_left r] at hz ⊢
    have h1 := (min_lt_iff.1 hz).resolve_right (lt_irrefl _)
    exact ⟨x, rfl, h1, min_eq_left h1.le⟩
  · rw [endDist, extend_apply' _ _ _ hx] at hz
    exact (lt_irrefl _ hz).elim

/-- The inverse of the inclusion of the complement of the core. -/
def intoCompl (h : IsSphereTube (E := E × ℝ) φ) (z : X × ℝ) : h.compl :=
  have := h.nonempty_compl
  invFun Subtype.val z

theorem coe_intoCompl {z : X × ℝ} (hz : z ∈ h.compl) : (intoCompl h z : X × ℝ) = z :=
  have := h.nonempty_compl
  invFun_eq (f := (Subtype.val : h.compl → X × ℝ)) ⟨⟨z, hz⟩, rfl⟩

theorem intoCompl_coe (x : h.compl) : intoCompl h x = x := Subtype.ext (coe_intoCompl x.2)

/-- The map `x ↦ s₁(x, c)`. -/
def endMap (h : IsSphereTube (E := E × ℝ) φ) (s₁ : h.compl → Z) (c : ℝ) (x : X) : Z :=
  s₁ (intoCompl h (x, c))

/-- The map `s₁(x, t) ↦ x`. -/
def endProj (h : IsSphereTube (E := E × ℝ) φ) (s₁ : h.compl → Z) (z : Z) : X :=
  have := h.nonempty_compl
  ((invFun s₁ z : h.compl) : X × ℝ).1

theorem endProj_left (r : IsReplacement h s₁ s₂) (x : h.compl) :
    endProj h s₁ (s₁ x) = (x : X × ℝ).1 :=
  have := h.nonempty_compl
  congrArg (fun y : h.compl ↦ (y : X × ℝ).1)
    (leftInverse_invFun r.isOpenEmbedding_left.injective x)

theorem contMDiffAt_endProj (r : IsReplacement h s₁ s₂) (x : h.compl) :
    ContMDiffAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) ∞ (endProj h s₁) (s₁ x) := by
  refine ((r.isLocalDiffeomorph_left x).contMDiffAt_comp_iff (g := endProj h s₁) le_rfl).1 ?_
  exact ((contMDiff_line_fst (E := E) (X := X)).contMDiffAt.comp x
    contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq (.of_forall (endProj_left r))

theorem contMDiffAt_intoCompl (h : IsSphereTube (E := E × ℝ) φ) {z : X × ℝ} (hz : z ∈ h.compl) :
    ContMDiffAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) ∞ (intoCompl h) z := by
  refine (ContMDiffAt.subtypeVal_comp_iff h.compl _ _).1
    (contMDiffAt_id.congr_of_eventuallyEq ?_)
  filter_upwards [h.compl.isOpen.mem_nhds hz] with w hw
  exact coe_intoCompl hw

theorem contMDiffAt_endMap (r : IsReplacement h s₁ s₂) {c : ℝ} {x : X} (hx : (x, c) ∈ h.compl) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E × ℝ) ∞ (endMap h s₁ c) x :=
  (r.isLocalDiffeomorph_left.contMDiff _).comp x
    ((contMDiffAt_intoCompl h hx).comp x (contMDiff_line_slice c x))

theorem mfderiv_endMap (r : IsReplacement h s₁ s₂) {c : ℝ} {x : X} (hx : (x, c) ∈ h.compl)
    (ξ : E) : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E × ℝ) (endMap h s₁ c) x ξ : E × ℝ) =
      mfderiv 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) s₁ (intoCompl h (x, c)) ((ξ, 0) : E × ℝ) := by
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E × ℝ) ∞ (fun x ↦ intoCompl h (x, c)) x :=
    (contMDiffAt_intoCompl h hx).comp x (contMDiff_line_slice c x)
  have h2 := mfderiv_comp x
    ((r.isLocalDiffeomorph_left.contMDiff _).mdifferentiableAt (by simp))
    (h1.mdifferentiableAt (by simp))
  refine (DFunLike.congr_fun h2 ξ).trans (congrArg
    (mfderiv 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) s₁ (intoCompl h (x, c))) (?_ : (_ : E × ℝ) = (ξ, 0)))
  have h3 := (DifferentialGeometry.hasMFDerivAt_subtype_val (I := 𝓘(ℝ, E × ℝ)) h.compl
    (intoCompl h (x, c))).comp x (h1.mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 : (Subtype.val : h.compl → X × ℝ) ∘ (fun x ↦ intoCompl h (x, c)) =ᶠ[𝓝 x]
      fun x ↦ (x, c) := by
    filter_upwards [(h.compl.isOpen.preimage (Continuous.prodMk_left c)).mem_nhds hx] with y hy
    exact coe_intoCompl hy
  have h5 := (DFunLike.congr_fun h3.mfderiv ξ).symm.trans (DFunLike.congr_fun h4.mfderiv_eq ξ)
  exact h5.trans (mfderiv_line_slice c x ξ)

/-! ### The framing at the end -/

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The framing of `Z` is equal to the framing of `X × ℝ` outside of the tube. -/
def ExtendsFraming (h : IsSphereTube (E := E × ℝ) φ) (s₁ : h.compl → Z)
    (θ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W)
    (θ' : ∀ z : Z, TangentSpace 𝓘(ℝ, E × ℝ) z × V →ₗ[ℝ] W × ℝ) : Prop :=
  ∀ x : h.compl, (∀ p, φ p = x → 1 ≤ ‖p.2‖) → ∀ (ζ : E × ℝ) (v : V),
    θ' (s₁ x) (mfderiv 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) s₁ x ζ, v) = lineFraming θ x
      (mfderiv 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) (Subtype.val : h.compl → X × ℝ) x ζ, v)

variable {θ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W}
  {θ' : ∀ z : Z, TangentSpace 𝓘(ℝ, E × ℝ) z × V →ₗ[ℝ] W × ℝ}

theorem ExtendsFraming.apply (hθ : ExtendsFraming h s₁ θ θ') {x : h.compl}
    (hx : (x : X × ℝ) ∉ range φ) (ζ : E × ℝ) (v : V) :
    θ' (s₁ x) (mfderiv 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) s₁ x ζ, v) =
      (θ (x : X × ℝ).1 (ζ.1, v), ζ.2) := by
  refine (hθ x (fun p hp ↦ (hx ⟨p, hp⟩).elim) ζ v).trans ?_
  have h1 : (mfderiv 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) (Subtype.val : h.compl → X × ℝ) x ζ : E × ℝ) = ζ :=
    DifferentialGeometry.mfderiv_subtype_val_apply h.compl x ζ
  exact (congrArg (fun ζ : E × ℝ ↦ lineFraming θ x (ζ, v)) h1).trans (lineFraming_apply θ x ζ v)

/-- The framing of `Z` on the tangent vectors of `s₁(X × c)`. -/
theorem ExtendsFraming.apply_endMap (r : IsReplacement h s₁ s₂) (hθ : ExtendsFraming h s₁ θ θ')
    {c : ℝ} {x : X} (hx : (x, c) ∉ range φ) (ξ : E) (v : V) :
    θ' (endMap h s₁ c x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E × ℝ) (endMap h s₁ c) x ξ, v) =
      (θ x (ξ, v), 0) := by
  have hx' := h.mem_compl_of_notMem_range hx
  have h1 := coe_intoCompl hx'
  have h2 := hθ.apply (x := intoCompl h (x, c)) (by rw [h1]; exact hx) (ξ, 0) v
  rw [h1] at h2
  exact (congrArg (fun ζ : E × ℝ ↦ θ' (endMap h s₁ c x) (ζ, v)) (mfderiv_endMap r hx' ξ)).trans h2

/-- The last coordinate of the framing of `Z` is the differential of the height outside of the
tube. -/
theorem ExtendsFraming.apply_snd (r : IsReplacement h s₁ s₂) (hθ : ExtendsFraming h s₁ θ θ')
    {f : Z → ℝ} (hf : IsHeight h s₁ s₂ f) {x : h.compl} (hx : (x : X × ℝ) ∉ range φ) (ζ : E × ℝ)
    (v : V) : (θ' (s₁ x) (ζ, v)).2 = mfderiv 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℝ) f (s₁ x) ζ := by
  obtain ⟨ζ, rfl⟩ := ((r.isLocalDiffeomorph_left x).mfderivToContinuousLinearEquiv
    (by simp)).surjective ζ
  refine (congrArg Prod.snd (hθ.apply hx ζ v)).trans ?_
  exact (hf.mfderiv_left r (fun ⟨p, _, hp⟩ ↦ hx ⟨p, hp⟩) ζ).symm

end Maps

section Filling

variable {F H S : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace S] [ChartedSpace H S] {J : ModelWithCorners ℝ F H} {m : ℕ}
  {u : AbsHomology S m} {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {P : FramedFilling J u V W} {Z : Type}
  [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1)) × ℝ) Z] {i l : ℕ}
  {φ : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1)) → P.carrier × ℝ}
  {h : IsSphereTube (E := EuclideanSpace ℝ (Fin (m + 1)) × ℝ) φ} {s₁ : h.compl → Z}
  {s₂ : EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l → Z} {f g : Z → ℝ} {δ c : ℝ}

/-- **The levels of a modified height function are equal to `X` near the end.** -/
theorem IsHeight.exists_isLevelEnd (r : IsReplacement h s₁ s₂)
    (hf : IsHeight h s₁ s₂ f) (hδ₀ : 0 < δ) (hδ : δ < P.collar.size)
    (hφ : ∀ p, δ < P.collar.dist (φ p).1) (hg : Continuous g) {K : Set Z} (hK : IsCompact K)
    (hgK : EqOn g f Kᶜ) :
    ∃ ε, ε ≤ δ ∧ IsLevelEnd (E := EuclideanSpace ℝ (Fin (m + 1)) × ℝ) P g c ε
      (endDist s₁ P.collar.dist δ) (endProj h s₁) (endMap h s₁ c) ∧
      ∀ x, P.collar.dist x < ε → ∀ t, endMap h s₁ t x ∉ K ∧ g (endMap h s₁ t x) = t := by
  let D := endDist s₁ P.collar.dist δ
  have hD : Continuous D := continuous_endDist r P.collar.continuous_dist hφ
  have hD₀ (z : Z) : 0 < D z := by
    rcases r.mem_range_or z with ⟨x, rfl⟩ | ⟨q, rfl⟩
    · exact (lt_min (P.collar.dist_pos _) hδ₀).trans_eq (endDist_left r _ _ x).symm
    · exact hδ₀.trans_eq (endDist_right r hφ q).symm
  obtain ⟨ε, hε₀, hεδ, hεK⟩ : ∃ ε, 0 < ε ∧ ε ≤ δ ∧ ∀ z ∈ K, ε ≤ D z := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨δ, hδ₀, le_rfl, fun z hz ↦ hz.elim⟩
    · obtain ⟨z₀, -, hz₀⟩ := hK.exists_isMinOn hne hD.continuousOn
      exact ⟨min (D z₀) δ, lt_min (hD₀ z₀) hδ₀, min_le_right _ _, fun z hz ↦
        (min_le_left _ _).trans (hz₀ hz)⟩
  have hc (x : P.carrier) (hx : P.collar.dist x < ε) (t : ℝ) : (x, t) ∉ range φ := by
    rintro ⟨p, hp⟩
    have h1 := hφ p
    rw [hp] at h1
    exact (hx.trans_le hεδ).not_gt h1
  have hc' (x : P.carrier) (hx : P.collar.dist x < ε) (t : ℝ) : (x, t) ∈ h.compl :=
    h.mem_compl_of_notMem_range (hc x hx t)
  have hleft (z : Z) (hz : D z < ε) : ∃ x : h.compl, s₁ x = z ∧ P.collar.dist (x : _ × ℝ).1 < ε ∧
      D z = P.collar.dist (x : P.carrier × ℝ).1 := by
    obtain ⟨x, h1, -, h3⟩ := exists_left_of_endDist r (hz.trans_le hεδ)
    exact ⟨x, h1, h3 ▸ hz, h3⟩
  have hgl (x : h.compl) (hx : P.collar.dist (x : P.carrier × ℝ).1 < ε) :
      g (s₁ x) = (x : P.carrier × ℝ).2 := by
    have h1 : D (s₁ x) < ε := (endDist_left r _ _ x).trans_lt (min_lt_iff.2 (.inl hx))
    rw [hgK fun h2 ↦ (hεK _ h2).not_gt h1]
    exact hf.apply_left x fun p hp ↦ (hc _ hx _ ⟨p, hp⟩).elim
  have hmap (x : P.carrier) (hx : P.collar.dist x < ε) :
      (intoCompl h (x, c) : P.carrier × ℝ) = (x, c) := coe_intoCompl (hc' x hx c)
  refine ⟨ε, hεδ, ⟨hε₀, hεδ.trans hδ.le, hD, hD₀, fun z hz ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun z hz _ ↦ ?_, fun z hz hz' ↦ ?_, fun t ht ↦ ?_⟩,
    fun x hx t ↦ ?_⟩
  · obtain ⟨x, rfl, -⟩ := hleft z hz
    exact (contMDiffAt_endProj r x).contMDiffWithinAt
  · exact (contMDiffAt_endMap r (hc' x hx c)).contMDiffWithinAt
  · refine (endDist_left r _ _ _).trans ?_
    rw [hmap x hx]
    exact min_eq_left (hx.le.trans hεδ)
  · exact (endProj_left r _).trans (by rw [hmap x hx])
  · have h1 := hgl (intoCompl h (x, c)) (by rw [hmap x hx]; exact hx)
    rw [hmap x hx] at h1
    exact h1
  · obtain ⟨x, rfl, -, h1⟩ := hleft z hz
    rw [endProj_left r]
    exact h1.symm
  · obtain ⟨x, rfl, h1, -⟩ := hleft z hz
    rw [hgl x h1] at hz'
    refine congrArg s₁ ?_
    rw [endProj_left r, ← hz']
    exact intoCompl_coe x
  · let L : Set (P.carrier × ℝ) := ({x | t ≤ P.collar.dist x} ×ˢ {c}) \ φ '' (univ ×ˢ ball 0 1)
    have hL : IsCompact L := ((P.collar.isCompact t ht).prod isCompact_singleton).diff
      (h.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball))
    have hL' : L ⊆ range (Subtype.val : h.compl → P.carrier × ℝ) := fun x hx ↦
      ⟨⟨x, fun ⟨y, hy⟩ ↦ hx.2 ⟨(y, 0), ⟨mem_univ _, by simp⟩, hy⟩⟩, rfl⟩
    have h1 : IsCompact (K ∪ (s₂ '' (closedBall 0 1 ×ˢ univ) ∪ s₁ '' (Subtype.val ⁻¹' L))) :=
      hK.union ((((isCompact_closedBall _ _).prod isCompact_univ).image
        r.isOpenEmbedding_right.continuous).union
          ((IsInducing.subtypeVal.isCompact_preimage' hL hL').image
            r.isOpenEmbedding_left.continuous))
    refine h1.of_isClosed_subset ((isClosed_eq hg continuous_const).inter
      (isClosed_le continuous_const hD)) fun z ⟨hz, hz'⟩ ↦ ?_
    by_cases hzK : z ∈ K
    · exact .inl hzK
    rcases r.exists_or z with ⟨x, rfl, hx⟩ | ⟨q, rfl, hq⟩
    · refine .inr (.inr ⟨x, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩)
      · exact (le_min_iff.1 (hz'.trans_eq (endDist_left r _ _ x))).1
      · exact ((hf.apply_left x hx).symm.trans (hgK hzK).symm).trans hz
      · rintro ⟨p, ⟨-, hp⟩, hpx⟩
        exact (hx p hpx).not_gt (mem_ball_zero_iff.1 hp)
    · exact .inr (.inl ⟨q, ⟨mem_closedBall_zero_iff.2 hq, mem_univ _⟩, rfl⟩)
  · have h1 : (intoCompl h (x, t) : P.carrier × ℝ) = (x, t) := coe_intoCompl (hc' x hx t)
    have h2 : P.collar.dist (intoCompl h (x, t) : P.carrier × ℝ).1 < ε := by rwa [h1]
    refine ⟨fun h3 ↦ (hεK _ h3).not_gt ((endDist_left r _ _ _).trans_lt (min_lt_iff.2 (.inl h2))),
      (hgl _ h2).trans (by rw [h1])⟩

end Filling

end TopComb.MiddleDimension
