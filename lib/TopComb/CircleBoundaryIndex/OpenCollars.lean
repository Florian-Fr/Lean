module

public import TopComb.CircleBoundaryIndex.OpenGluing

@[expose] public section

/-!
# Gluing manifolds with collared ends

An open collar of a space `X` over `S` is a homeomorphism of an open subset `{f < ε}` of `X` onto
`(0, ε) × S`, where `f : X → (0, ∞)` is a map whose sets `{f ≥ δ}` are compact for `δ > 0`. The
interior of a compact manifold with boundary `S`, and the complement of a point of a closed manifold
of dimension `m + 1` with `S = Sᵐ`, have open collars.

* `TopComb.OpenCollar`: open collars;
* `TopComb.OpenCollar.neck`: the homeomorphism `(t, y) ↦ (ε - t, y)` of the collars of two spaces;
* `TopComb.OpenCollar.exists_gluing`: the closed smooth `G`-manifold which is the union of two
  smooth `G`-manifolds with equivariant smooth open collars, glued along the necks.
-/

noncomputable section

open Set Function Topology Manifold TauCeti

open scoped ContDiff Manifold

namespace TopComb

/-- **An open collar** of `X` over `S`: a homeomorphism of an open subset `{f < ε}` of `X` onto
`(0, ε) × S`, where the sets `{f ≥ δ}`, `δ > 0`, are compact. -/
structure OpenCollar (X S : Type) [TopologicalSpace X] [TopologicalSpace S] where
  /-- the distance from the end -/
  dist : X → ℝ
  /-- the projection of the collar -/
  proj : X → S
  /-- the length of the collar -/
  size : ℝ
  /-- the collar -/
  param : ℝ × S → X
  continuous_dist : Continuous dist
  dist_pos : ∀ x, 0 < dist x
  size_pos : 0 < size
  continuousOn_proj : ContinuousOn proj {x | dist x < size}
  continuousOn_param : ContinuousOn param {q | 0 < q.1 ∧ q.1 < size}
  dist_param : ∀ t y, 0 < t → t < size → dist (param (t, y)) = t
  proj_param : ∀ t y, 0 < t → t < size → proj (param (t, y)) = y
  param_dist : ∀ x, dist x < size → param (dist x, proj x) = x
  isCompact : ∀ δ, 0 < δ → IsCompact {x | δ ≤ dist x}

namespace OpenCollar

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S]

/-- A shorter collar. -/
def shrink (c : OpenCollar X S) {ε : ℝ} (hε : 0 < ε) (h : ε ≤ c.size) : OpenCollar X S where
  __ := c
  size := ε
  size_pos := hε
  continuousOn_proj := c.continuousOn_proj.mono fun _ hx ↦ lt_of_lt_of_le hx h
  continuousOn_param := c.continuousOn_param.mono fun _ hx ↦ ⟨hx.1, hx.2.trans_le h⟩
  dist_param t y ht ht' := c.dist_param t y ht (ht'.trans_le h)
  proj_param t y ht ht' := c.proj_param t y ht (ht'.trans_le h)
  param_dist x hx := c.param_dist x (hx.trans_le h)

/-- The open subset `{f < ε}`. -/
def collarSet (c : OpenCollar X S) : Set X := {x | c.dist x < c.size}

theorem isOpen_collarSet (c : OpenCollar X S) : IsOpen c.collarSet :=
  isOpen_lt c.continuous_dist continuous_const

theorem param_mem (c : OpenCollar X S) {t : ℝ} (y : S) (h : 0 < t) (h' : t < c.size) :
    c.param (t, y) ∈ c.collarSet := (c.dist_param t y h h').trans_lt h'

/-- The slice `y ↦ (ε / 2, y)`. -/
def slice (c : OpenCollar X S) : C(S, X) where
  toFun y := c.param (c.size / 2, y)
  continuous_toFun := c.continuousOn_param.comp_continuous (by fun_prop)
    fun _ ↦ ⟨half_pos c.size_pos, half_lt_self c.size_pos⟩

theorem slice_mem (c : OpenCollar X S) (y : S) : c.slice y ∈ c.collarSet :=
  c.param_mem y (half_pos c.size_pos) (half_lt_self c.size_pos)

variable {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]

/-- **The neck**: the homeomorphism `(t, y) ↦ (ε - t, y)` between two collars of the same length. -/
def neck (c₁ : OpenCollar X₁ S) (c₂ : OpenCollar X₂ S) (h : c₁.size = c₂.size) :
    OpenPartialHomeomorph X₁ X₂ where
  toFun x := c₂.param (c₁.size - c₁.dist x, c₁.proj x)
  invFun y := c₁.param (c₁.size - c₂.dist y, c₂.proj y)
  source := c₁.collarSet
  target := c₂.collarSet
  map_source' x hx := by
    refine c₂.param_mem _ (sub_pos.2 hx) (h ▸ ?_)
    linarith [c₁.dist_pos x]
  map_target' x hx := by
    have hx' : c₂.dist x < c₁.size := h ▸ hx
    exact c₁.param_mem _ (sub_pos.2 hx') (by linarith [c₂.dist_pos x])
  left_inv' x hx := by
    have h1 : 0 < c₁.size - c₁.dist x := sub_pos.2 hx
    have h2 : c₁.size - c₁.dist x < c₂.size := h ▸ (by linarith [c₁.dist_pos x])
    rw [c₂.dist_param _ _ h1 h2, c₂.proj_param _ _ h1 h2, sub_sub_cancel, c₁.param_dist x hx]
  right_inv' x hx := by
    have h1 : 0 < c₁.size - c₂.dist x := sub_pos.2 (h ▸ hx)
    have h2 : c₁.size - c₂.dist x < c₁.size := by linarith [c₂.dist_pos x]
    rw [c₁.dist_param _ _ h1 h2, c₁.proj_param _ _ h1 h2, sub_sub_cancel, c₂.param_dist x hx]
  open_source := c₁.isOpen_collarSet
  open_target := c₂.isOpen_collarSet
  continuousOn_toFun := by
    refine c₂.continuousOn_param.comp
      ((continuous_const.sub c₁.continuous_dist).continuousOn.prodMk c₁.continuousOn_proj)
      fun x hx ↦ ⟨sub_pos.2 hx, h ▸ ?_⟩
    linarith [c₁.dist_pos x]
  continuousOn_invFun := by
    refine c₁.continuousOn_param.comp
      ((continuous_const.sub c₂.continuous_dist).continuousOn.prodMk c₂.continuousOn_proj)
      fun x hx ↦ ⟨sub_pos.2 (h ▸ hx), ?_⟩
    linarith [c₂.dist_pos x]

theorem neck_symm (c₁ : OpenCollar X₁ S) (c₂ : OpenCollar X₂ S) (h : c₁.size = c₂.size) :
    ⇑(c₁.neck c₂ h).symm = c₂.neck c₁ h.symm :=
  funext fun y ↦ congrArg (fun s ↦ c₁.param (s - c₂.dist y, c₂.proj y)) h

theorem neck_param (c₁ : OpenCollar X₁ S) (c₂ : OpenCollar X₂ S) (h : c₁.size = c₂.size) {t : ℝ}
    (y : S) (h₀ : 0 < t) (h₁ : t < c₁.size) :
    c₁.neck c₂ h (c₁.param (t, y)) = c₂.param (c₁.size - t, y) := by
  change c₂.param (c₁.size - c₁.dist (c₁.param (t, y)), c₁.proj (c₁.param (t, y))) = _
  rw [c₁.dist_param t y h₀ h₁, c₁.proj_param t y h₀ h₁]

theorem neck_slice (c₁ : OpenCollar X₁ S) (c₂ : OpenCollar X₂ S) (h : c₁.size = c₂.size) (y : S) :
    c₁.neck c₂ h (c₁.slice y) = c₂.slice y := by
  refine (c₁.neck_param c₂ h y (half_pos c₁.size_pos) (half_lt_self c₁.size_pos)).trans ?_
  rw [sub_half, h]
  rfl

theorem dist_neck (c₁ : OpenCollar X₁ S) (c₂ : OpenCollar X₂ S) (h : c₁.size = c₂.size) {x : X₁}
    (hx : x ∈ c₁.collarSet) : c₂.dist (c₁.neck c₂ h x) = c₁.size - c₁.dist x :=
  c₂.dist_param _ _ (sub_pos.2 hx) (h ▸ by linarith [c₁.dist_pos x])

theorem isClosed_neck [T2Space X₂] (c₁ : OpenCollar X₁ S) (c₂ : OpenCollar X₂ S)
    (h : c₁.size = c₂.size) {K : Set X₂} (hK : IsCompact K) :
    IsClosed (c₁.collarSet ∩ c₁.neck c₂ h ⁻¹' K) := by
  obtain ⟨δ, hδ, hKδ⟩ : ∃ δ, 0 < δ ∧ ∀ y ∈ K, δ ≤ c₂.dist y := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun y hy ↦ hy.elim⟩
    · obtain ⟨y, -, hy⟩ := hK.exists_isMinOn hne c₂.continuous_dist.continuousOn
      exact ⟨_, c₂.dist_pos y, hy⟩
  have h1 : c₁.collarSet ∩ c₁.neck c₂ h ⁻¹' K =
      {x | c₁.dist x ≤ c₁.size - δ} ∩ c₁.neck c₂ h ⁻¹' K := by
    ext x
    refine ⟨fun ⟨hx, hxK⟩ ↦ ⟨?_, hxK⟩, fun ⟨hx, hxK⟩ ↦ ⟨?_, hxK⟩⟩
    · have := hKδ _ hxK
      rw [c₁.dist_neck c₂ h hx] at this
      change c₁.dist x ≤ _
      linarith
    · exact (show c₁.dist x ≤ c₁.size - δ from hx).trans_lt (by linarith)
  rw [h1]
  refine ContinuousOn.preimage_isClosed_of_isClosed ((c₁.neck c₂ h).continuousOn.mono ?_)
    (isClosed_le c₁.continuous_dist continuous_const) hK.isClosed
  exact fun x hx ↦ (show c₁.dist x ≤ c₁.size - δ from hx).trans_lt (by linarith)

/-- **Gluing two spaces with collared ends.** -/
theorem exists_gluing_top [T2Space X₁] [T2Space X₂] [LocallyCompactSpace X₁]
    [LocallyCompactSpace X₂] (c₁ : OpenCollar X₁ S) (c₂ : OpenCollar X₂ S)
    (h : c₁.size = c₂.size) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (s₁ : X₁ → Y) (s₂ : X₂ → Y), T2Space Y ∧
      CompactSpace Y ∧ IsOpenEmbedding s₁ ∧ IsOpenEmbedding s₂ ∧
      (∀ z, z ∈ range s₁ ∨ z ∈ range s₂) ∧
      ∀ x y, s₁ x = s₂ y ↔ x ∈ c₁.collarSet ∧ c₁.neck c₂ h x = y := by
  refine exists_openGluing (c₁.neck c₂ h) (fun K hK ↦ c₁.isClosed_neck c₂ h hK) (fun K hK ↦ ?_)
    (c₁.isCompact _ (half_pos c₁.size_pos)) (c₂.isCompact _ (half_pos c₂.size_pos))
    (fun x ↦ ?_) fun x ↦ ?_
  · rw [neck_symm]
    exact c₂.isClosed_neck c₁ h.symm hK
  · refine (le_or_gt (c₁.size / 2) (c₁.dist x)).imp id fun hx ↦ ?_
    have hx' : x ∈ c₁.collarSet := hx.trans (half_lt_self c₁.size_pos)
    refine ⟨hx', ?_⟩
    change _ ≤ c₂.dist _
    rw [c₁.dist_neck c₂ h hx', ← h]
    linarith
  · refine (le_or_gt (c₂.size / 2) (c₂.dist x)).imp id fun hx ↦ ?_
    have hx' : x ∈ c₂.collarSet := hx.trans (half_lt_self c₂.size_pos)
    refine ⟨hx', ?_⟩
    change _ ≤ c₁.dist _
    rw [neck_symm, c₂.dist_neck c₁ h.symm hx', h]
    linarith

section Smooth

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  [ChartedSpace E X] [ChartedSpace E X₁] [ChartedSpace E X₂] [ChartedSpace H S]

variable (J) in
/-- The collar is a diffeomorphism onto its image. -/
structure IsSmooth (c : OpenCollar X S) : Prop where
  dist : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ c.dist c.collarSet
  proj : ContMDiffOn 𝓘(ℝ, E) J ∞ c.proj c.collarSet
  param : ContMDiffOn (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) ∞ c.param {q | 0 < q.1 ∧ q.1 < c.size}

/-- The collar is equivariant. -/
structure IsEquivariant (G : Type) [SMul G X] [SMul G S] (c : OpenCollar X S) : Prop where
  dist : ∀ (g : G) x, c.dist (g • x) = c.dist x
  proj : ∀ (g : G) x, x ∈ c.collarSet → c.proj (g • x) = g • c.proj x

theorem IsEquivariant.smul_param {G : Type} [SMul G X] [SMul G S] {c : OpenCollar X S}
    (hc : c.IsEquivariant G) (g : G) {t : ℝ} (y : S) (h₀ : 0 < t) (h₁ : t < c.size) :
    g • c.param (t, y) = c.param (t, g • y) := by
  have h2 := c.dist_param t y h₀ h₁
  have h3 := c.param_dist (g • c.param (t, y)) ((hc.dist _ _).trans_lt (h2.trans_lt h₁))
  rw [hc.dist, h2, hc.proj _ _ (h2.trans_lt h₁), c.proj_param t y h₀ h₁] at h3
  exact h3.symm

theorem IsEquivariant.neck_smul {G : Type} [SMul G X₁] [SMul G X₂] [SMul G S]
    {c₁ : OpenCollar X₁ S} {c₂ : OpenCollar X₂ S} (h₁ : c₁.IsEquivariant G)
    (h₂ : c₂.IsEquivariant G) (h : c₁.size = c₂.size) (g : G) {x : X₁} (hx : x ∈ c₁.collarSet) :
    c₁.neck c₂ h (g • x) = g • c₁.neck c₂ h x := by
  change c₂.param (c₁.size - c₁.dist (g • x), c₁.proj (g • x)) = g • c₂.param _
  rw [h₂.smul_param g _ (sub_pos.2 hx) (h ▸ by linarith [c₁.dist_pos x]), h₁.dist, h₁.proj g x hx]

theorem IsSmooth.neck {c₁ : OpenCollar X₁ S} {c₂ : OpenCollar X₂ S} (h₁ : c₁.IsSmooth (E := E) J)
    (h₂ : c₂.IsSmooth (E := E) J) (h : c₁.size = c₂.size) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (c₁.neck c₂ h) c₁.collarSet := by
  have h3 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x ↦ c₁.size - c₁.dist x) c₁.collarSet :=
    (contDiff_const.sub contDiff_id :
      ContDiff ℝ ∞ fun t : ℝ ↦ c₁.size - t).contMDiff.comp_contMDiffOn h₁.dist
  refine h₂.param.comp (h3.prodMk h₁.proj)
    fun x hx ↦ ⟨sub_pos.2 hx, h ▸ ?_⟩
  change c₁.size - c₁.dist x < _
  linarith [c₁.dist_pos x]

end Smooth

end OpenCollar

section Action

variable {G X₁ X₂ Y : Type} [Group G] [MulAction G X₁] [MulAction G X₂]

/-- **The action on a union** of two spaces with compatible actions. -/
theorem exists_mulAction_union {s₁ : X₁ → Y} {s₂ : X₂ → Y} (h₁ : Injective s₁) (h₂ : Injective s₂)
    (hc : ∀ z, z ∈ range s₁ ∨ z ∈ range s₂)
    (hs : ∀ x y, s₁ x = s₂ y → ∀ g : G, s₁ (g • x) = s₂ (g • y)) :
    ∃ _ : MulAction G Y, (∀ (g : G) x, s₁ (g • x) = g • s₁ x) ∧
      ∀ (g : G) y, s₂ (g • y) = g • s₂ y := by
  classical
  let a : G → Y → Y := fun g z ↦ if h : z ∈ range s₁ then s₁ (g • h.choose) else
    if h : z ∈ range s₂ then s₂ (g • h.choose) else z
  have a₁ : ∀ g x, a g (s₁ x) = s₁ (g • x) := fun g x ↦ by
    have h : s₁ x ∈ range s₁ := mem_range_self x
    exact (dite_eq_left h).trans (congrArg (fun x ↦ s₁ (g • x)) (h₁ h.choose_spec))
  have a₂ : ∀ g y, a g (s₂ y) = s₂ (g • y) := fun g y ↦ by
    by_cases h : s₂ y ∈ range s₁
    · obtain ⟨x, hx⟩ := h
      rw [← hx, a₁, hs x y hx]
    · have h' : s₂ y ∈ range s₂ := mem_range_self y
      exact ((dite_eq_right h).trans (dite_eq_left h')).trans
        (congrArg (fun x ↦ s₂ (g • x)) (h₂ h'.choose_spec))
  refine ⟨{ smul := a, one_smul := fun z ↦ ?_, mul_smul := fun g g' z ↦ ?_ },
    fun g x ↦ (a₁ g x).symm, fun g y ↦ (a₂ g y).symm⟩
  · rcases hc z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · refine (a₁ _ x).trans ?_
      change _ = a g (a g' (s₁ x))
      rw [a₁, a₁, mul_smul]
    · refine (a₂ _ x).trans ?_
      change _ = a g (a g' (s₂ x))
      rw [a₂, a₂, mul_smul]
  · rcases hc z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact (a₁ 1 x).trans (by rw [one_smul])
    · exact (a₂ 1 x).trans (by rw [one_smul])

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace H] (I : ModelWithCorners ℝ F H) [TopologicalSpace G]
  [ChartedSpace H G] [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y]
  [ChartedSpace E X₁] [ChartedSpace E X₂] [ChartedSpace E Y]
  [ContMDiffSMul I 𝓘(ℝ, E) ∞ G X₁] [ContMDiffSMul I 𝓘(ℝ, E) ∞ G X₂]

/-- The action on a union of two open submanifolds is smooth. -/
theorem contMDiffSMul_union [MulAction G Y] {s₁ : X₁ → Y} {s₂ : X₂ → Y}
    (h₁ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s₁) (h₂ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s₂)
    (hc : ∀ z, z ∈ range s₁ ∨ z ∈ range s₂) (hs₁ : ∀ (g : G) x, s₁ (g • x) = g • s₁ x)
    (hs₂ : ∀ (g : G) y, s₂ (g • y) = g • s₂ y) : ContMDiffSMul I 𝓘(ℝ, E) ∞ G Y := by
  have key : ∀ (X : Type) [TopologicalSpace X] [ChartedSpace E X] [MulAction G X]
      [ContMDiffSMul I 𝓘(ℝ, E) ∞ G X] (s : X → Y), IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s →
      (∀ (g : G) x, s (g • x) = g • s x) → ∀ (g : G) (x : X),
        ContMDiffAt (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : G × Y ↦ p.1 • p.2) (g, s x) := by
    intro X _ _ _ _ s h hs g x
    have h3 : ContMDiffAt (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun p : G × Y ↦ s (p.1 • (h x).localInverse p.2)) (g, s x) := by
      refine h.contMDiff.contMDiffAt.comp _ (ContMDiffAt.smul contMDiffAt_fst ?_)
      exact (h x).contMDiffAt_localInverse.comp (g, s x) contMDiffAt_snd
    refine h3.congr_of_eventuallyEq ?_
    have h4 : ∀ᶠ p : G × Y in 𝓝 (g, s x), s ((h x).localInverse p.2) = p.2 :=
      (continuous_snd.tendsto (g, s x)).eventually (h x).localInverse_eventuallyEq_right
    filter_upwards [h4] with p hp
    rw [hs]
    exact congrArg (p.1 • ·) hp.symm
  refine ⟨fun p ↦ ?_⟩
  obtain ⟨g, z⟩ := p
  rcases hc z with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact key X₁ s₁ h₁ hs₁ g x
  · exact key X₂ s₂ h₂ hs₂ g x

end Action

section Gluing

variable {E F H F' H' G S X₁ X₂ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [TopologicalSpace H'] (I : ModelWithCorners ℝ F' H') [TopologicalSpace G]
  [ChartedSpace H' G] [Group G] [TopologicalSpace S] [ChartedSpace H S] [MulAction G S]
  [TopologicalSpace X₁] [TopologicalSpace X₂] [ChartedSpace E X₁] [ChartedSpace E X₂]
  [IsManifold 𝓘(ℝ, E) ∞ X₁] [IsManifold 𝓘(ℝ, E) ∞ X₂] [T2Space X₁] [T2Space X₂]
  [MulAction G X₁] [MulAction G X₂]
  [ContMDiffSMul I 𝓘(ℝ, E) ∞ G X₁] [ContMDiffSMul I 𝓘(ℝ, E) ∞ G X₂]

/-- **Gluing two manifolds with collared ends.** Let `X₁` and `X₂` be smooth `G`-manifolds with
equivariant smooth open collars over `S` of the same length `ε`. The union of `X₁` and `X₂`, in
which the points `(t, y)` and `(ε - t, y)` of the collars are identified, is a closed smooth
`G`-manifold. -/
theorem OpenCollar.exists_gluing (c₁ : OpenCollar X₁ S) (c₂ : OpenCollar X₂ S)
    (h : c₁.size = c₂.size) (h₁ : c₁.IsSmooth (E := E) J) (h₂ : c₂.IsSmooth (E := E) J)
    (e₁ : c₁.IsEquivariant G) (e₂ : c₂.IsEquivariant G) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y) (_ : MulAction G Y)
      (s₁ : X₁ → Y) (s₂ : X₂ → Y), T2Space Y ∧ CompactSpace Y ∧ IsManifold 𝓘(ℝ, E) ∞ Y ∧
      ContMDiffSMul I 𝓘(ℝ, E) ∞ G Y ∧ IsOpenEmbedding s₁ ∧ IsOpenEmbedding s₂ ∧
      IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s₁ ∧ IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s₂ ∧
      (∀ (g : G) x, s₁ (g • x) = g • s₁ x) ∧ (∀ (g : G) y, s₂ (g • y) = g • s₂ y) ∧
      (∀ z, z ∈ range s₁ ∨ z ∈ range s₂) ∧
      ∀ x y, s₁ x = s₂ y ↔ x ∈ c₁.collarSet ∧ c₁.neck c₂ h x = y := by
  have : LocallyCompactSpace X₁ := ChartedSpace.locallyCompactSpace E X₁
  have : LocallyCompactSpace X₂ := ChartedSpace.locallyCompactSpace E X₂
  obtain ⟨Y, _, s₁, s₂, hT, hC, o₁, o₂, hc, hs⟩ := c₁.exists_gluing_top c₂ h
  have h4 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (c₁.neck c₂ h).symm c₂.collarSet := by
    rw [neck_symm]
    exact h₂.neck h₁ h.symm
  obtain ⟨_, hM, d₁, d₂⟩ :=
    exists_chartedSpace_of_openCover (c₁.neck c₂ h) (h₁.neck h₂ h) h4 o₁ o₂ hc hs
  obtain ⟨_, a₁, a₂⟩ := exists_mulAction_union (G := G) o₁.injective o₂.injective hc
    fun x y hxy g ↦ by
      obtain ⟨hx, rfl⟩ := (hs x y).1 hxy
      exact (hs _ _).2 ⟨(e₁.dist g x).trans_lt hx, e₁.neck_smul e₂ h g hx⟩
  exact ⟨Y, inferInstance, inferInstance, inferInstance, s₁, s₂, hT, hC, hM,
    contMDiffSMul_union I d₁ d₂ hc a₁ a₂, o₁, o₂, d₁, d₂, a₁, a₂, hc, hs⟩

end Gluing

end TopComb
