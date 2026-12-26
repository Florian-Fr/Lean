module

public import TopComb.MiddleDimension.LevelManifold
public import TopComb.FramedSurgery.Filling

@[expose] public section

/-!
# Levels as framed fillings

Let `X` be a framed filling of a closed manifold `S`, and let `g : Z → ℝ` be a smooth function on a
framed manifold with a regular level `{g = c}` that is equal to `X` near the end.

* `TopComb.MiddleDimension.stabilize`: the stabilization `TX ⊕ V ⊕ ℝ ≅ W ⊕ ℝ` of a framed filling;
* `TopComb.MiddleDimension.IsLevelEnd`: the level is equal to `X` near the end;
* `TopComb.MiddleDimension.IsLevelEnd.exists_filling`: the level is a framed filling of `S` whose
  framing agrees with the stabilization of the framing of `X`.
-/

noncomputable section

open Set Function Topology Manifold Module TauCeti
open TopComb.FramedManifolds TopComb.FramedSurgery

open scoped ContDiff Manifold

namespace TopComb.MiddleDimension

section Stable

variable {F H S : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace S] [ChartedSpace H S] {J : ModelWithCorners ℝ F H} {d : ℕ}
  {u : AbsHomology S d} {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The stabilization of a framed filling: the framing `TX ⊕ V ⊕ ℝ ≅ W ⊕ ℝ`. -/
def stabilize (P : FramedFilling J u V W) : FramedFilling J u (V × ℝ) (W × ℝ) where
  carrier := P.carrier
  collar := P.collar
  isSmooth := P.isSmooth
  framing x := (P.framing x).prodMap .id ∘ₗ (LinearEquiv.prodAssoc ℝ _ _ _).symm.toLinearMap
  isFraming := by
    refine ⟨fun x ↦ ((P.isFraming.1 x).prodMap bijective_id).comp (LinearEquiv.bijective _), ?_⟩
    exact (P.isFraming.2.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)
  homMap_slice := P.homMap_slice

theorem stabilize_framing (P : FramedFilling J u V W) (x : P.carrier)
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) (v : V) (s : ℝ) :
    (stabilize P).framing x (ξ, v, s) = (P.framing x (ξ, v), s) := rfl

theorem index_stabilize (P : FramedFilling J u V W) {k : ℕ} (hk : k + k = d + 1) :
    (stabilize P).index hk = P.index hk := rfl

end Stable

variable {F H S : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace S] [ChartedSpace H S] {J : ModelWithCorners ℝ F H} {d : ℕ}
  {u : AbsHomology S d} {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace Z] [ChartedSpace E Z]

/-- **Levels that are equal to a filling near the end.** Let `X` be a filling of `S`. The level
`{g = c}` of a function `g : Z → ℝ` contains the part `{f < ε}` of the collar of `X`, by a smooth
map `σ` with a smooth left inverse `p`, where `δ` is the function `f` of the points of the
collar; the rest of the level is compact. -/
structure IsLevelEnd (P : FramedFilling J u V W) (g : Z → ℝ) (c ε : ℝ) (δ : Z → ℝ)
    (p : Z → P.carrier) (σ : P.carrier → Z) : Prop where
  pos : 0 < ε
  le : ε ≤ P.collar.size
  continuous : Continuous δ
  dist_pos : ∀ z, 0 < δ z
  contMDiffOn_left : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞ p {z | δ z < ε}
  contMDiffOn_right : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) 𝓘(ℝ, E) ∞ σ
    {x | P.collar.dist x < ε}
  dist_apply : ∀ x, P.collar.dist x < ε → δ (σ x) = P.collar.dist x
  left_apply : ∀ x, P.collar.dist x < ε → p (σ x) = x
  level_apply : ∀ x, P.collar.dist x < ε → g (σ x) = c
  dist_left : ∀ z, δ z < ε → g z = c → P.collar.dist (p z) = δ z
  right_apply : ∀ z, δ z < ε → g z = c → σ (p z) = z
  isCompact : ∀ t, 0 < t → IsCompact {z | g z = c ∧ t ≤ δ z}

variable {P : FramedFilling J u V W} {g : Z → ℝ} {c ε : ℝ} {δ : Z → ℝ} {p : Z → P.carrier}
  {σ : P.carrier → Z}

omit [FiniteDimensional ℝ E] in
/-- **The collar of a level** that is equal to a filling near the end. -/
theorem IsLevelEnd.exists_collar (h : IsLevelEnd (E := E) P g c ε δ p σ) {C : Type}
    [TopologicalSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) C] {ι : C → Z}
    (hι : IsSmoothlyEmbedded (EuclideanSpace ℝ (Fin (d + 1))) 𝓘(ℝ, E) ι)
    (hinj : Injective ι) (hr : range ι = g ⁻¹' {c}) [Nonempty C] :
    ∃ c' : OpenCollar C S, c'.size = ε ∧
      c'.IsSmooth (E := EuclideanSpace ℝ (Fin (d + 1))) J ∧
      ∀ t y, 0 < t → t < ε → ι (c'.param (t, y)) = σ (P.collar.param (t, y)) := by
  let c₀ := P.collar
  let pa : ℝ × S → C := fun q ↦ invFun ι (σ (c₀.param q))
  have hg (y : C) : g (ι y) = c := (hr ▸ mem_range_self y : ι y ∈ g ⁻¹' {c})
  have hd (t : ℝ) (y : S) (h0 : 0 < t) (h1 : t < ε) : c₀.dist (c₀.param (t, y)) = t :=
    c₀.dist_param t y h0 (h1.trans_le h.le)
  have hd' (t : ℝ) (y : S) (h0 : 0 < t) (h1 : t < ε) : c₀.dist (c₀.param (t, y)) < ε := by
    rwa [hd t y h0 h1]
  have hpa (t : ℝ) (y : S) (h0 : 0 < t) (h1 : t < ε) :
      ι (pa (t, y)) = σ (c₀.param (t, y)) := by
    refine invFun_eq ?_
    change _ ∈ range ι
    rw [hr]
    exact h.level_apply _ (hd' t y h0 h1)
  have hm (y : C) (hy : δ (ι y) < ε) : p (ι y) ∈ {x | c₀.dist x < ε} :=
    (h.dist_left _ hy (hg y)).trans_lt hy
  have ho : IsOpen {z | δ z < ε} := isOpen_lt h.continuous continuous_const
  have hoc : IsOpen {y | δ (ι y) < ε} := ho.preimage hι.contMDiff.continuous
  have hp : ContMDiffOn (𝓡 (d + 1)) (𝓡 (d + 1)) ∞ (fun y ↦ p (ι y)) {y | δ (ι y) < ε} :=
    h.contMDiffOn_left.comp hι.contMDiff.contMDiffOn fun _ hy ↦ hy
  have hsub : {x | c₀.dist x < ε} ⊆ c₀.collarSet := fun x hx ↦ lt_of_lt_of_le hx h.le
  have hdist : ContMDiffOn (𝓡 (d + 1)) 𝓘(ℝ, ℝ) ∞ (fun y ↦ δ (ι y)) {y | δ (ι y) < ε} :=
    ((P.isSmooth.dist.mono hsub).comp hp hm).congr fun y hy ↦ (h.dist_left _ hy (hg y)).symm
  have hproj : ContMDiffOn (𝓡 (d + 1)) J ∞ (fun y ↦ c₀.proj (p (ι y))) {y | δ (ι y) < ε} :=
    (P.isSmooth.proj.mono hsub).comp hp hm
  have hpar : ContMDiffOn (𝓘(ℝ, ℝ).prod J) (𝓡 (d + 1)) ∞ pa {q | 0 < q.1 ∧ q.1 < ε} := by
    refine (hι.contMDiffOn_iff ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const))).2 ?_
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod J) (𝓡 (d + 1)) ∞ c₀.param {q | 0 < q.1 ∧ q.1 < ε} :=
      P.isSmooth.param.mono fun q hq ↦ ⟨hq.1, hq.2.trans_le h.le⟩
    exact (h.contMDiffOn_right.comp h1 fun q hq ↦ hd' q.1 q.2 hq.1 hq.2).congr
      fun q hq ↦ hpa q.1 q.2 hq.1 hq.2
  let c' : OpenCollar C S :=
    { dist := fun y ↦ δ (ι y)
      proj := fun y ↦ c₀.proj (p (ι y))
      size := ε
      param := pa
      continuous_dist := h.continuous.comp hι.contMDiff.continuous
      dist_pos := fun y ↦ h.dist_pos _
      size_pos := h.pos
      continuousOn_proj := hproj.continuousOn
      continuousOn_param := hpar.continuousOn
      dist_param := fun t y h0 h1 ↦ by
        rw [hpa t y h0 h1, h.dist_apply _ (hd' t y h0 h1), hd t y h0 h1]
      proj_param := fun t y h0 h1 ↦ by
        rw [hpa t y h0 h1, h.left_apply _ (hd' t y h0 h1),
          c₀.proj_param t y h0 (h1.trans_le h.le)]
      param_dist := fun y hy ↦ hinj (by
        rw [hpa _ _ (h.dist_pos _) hy, ← h.dist_left _ hy (hg y), c₀.param_dist _ (hsub (hm y hy)),
          h.right_apply _ hy (hg y)])
      isCompact := fun t ht ↦ by
        have h1 : IsEmbedding ι := ⟨hι.isInducing, hinj⟩
        refine h1.isCompact_iff.2 ?_
        convert h.isCompact t ht using 1
        ext z
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨hg y, hy⟩
        · rintro ⟨h2, h3⟩
          obtain ⟨y, rfl⟩ : z ∈ range ι := hr ▸ h2
          exact ⟨y, h3, rfl⟩ }
  exact ⟨c', rfl, ⟨hdist, hproj, hpar⟩, hpa⟩

/-- **The level as a framed filling.** Let `Z` have a framing `TZ ⊕ V ≅ W ⊕ ℝ`, let `c` be a regular
value of `g : Z → ℝ`, and let the level `{g = c}` be equal to the filling `X` near the end, with the
framing of `X` and the coordinate `dg`. Let the class `u` of `S` vanish in the level. Then the level
is a framed filling of `S`, and its framing agrees with the stabilization of the framing of `X`. -/
theorem IsLevelEnd.exists_filling [IsManifold 𝓘(ℝ, E) ∞ Z] [T2Space Z] [SecondCountableTopology Z]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (h : IsLevelEnd (E := E) P g c ε δ p σ) (hE : finrank ℝ E = d + 1 + 1)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g)
    (hc : ∀ x, g x = c → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x ≠ 0)
    {θ : ∀ z : Z, TangentSpace 𝓘(ℝ, E) z × V →ₗ[ℝ] W × ℝ} (hθ : IsFraming θ)
    (h₁ : ∀ x, P.collar.dist x < ε → ∀ (ξ : EuclideanSpace ℝ (Fin (d + 1))) (v : V),
      θ (σ x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) 𝓘(ℝ, E) σ x ξ, v) =
        (P.framing x (ξ, v), 0))
    (h₂ : ∀ x, P.collar.dist x < ε → ∀ (ξ : E) (v : V),
      (θ (σ x) (ξ, v)).2 = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g (σ x) ξ) [Nonempty S]
    (hu : ∀ j : C(S, g ⁻¹' {c}), (∀ y, (j y : Z) = σ (P.collar.param (ε / 2, y))) →
      homMap j d u = 0) :
    ∃ Q : FramedFilling J u (V × ℝ) (W × ℝ), Q.Agree (stabilize P) ∧
      Nonempty (Q.carrier ≃ₜ (g ⁻¹' {c})) := by
  obtain ⟨cs, hm, hι⟩ := exists_levelManifold hE hg hc
  let y₀ : S := Classical.arbitrary S
  have h0 : 0 < ε / 2 ∧ ε / 2 < ε := ⟨half_pos h.pos, half_lt_self h.pos⟩
  have : Nonempty (g ⁻¹' {c}) := ⟨σ (P.collar.param (ε / 2, y₀)), h.level_apply _ (by
    rw [P.collar.dist_param _ _ h0.1 (h0.2.trans_le h.le)]
    exact h0.2)⟩
  obtain ⟨c', hc, hcs, hpar⟩ := h.exists_collar hι Subtype.val_injective Subtype.range_val
  let b := (finBasis ℝ W).prod (Basis.singleton Unit ℝ)
  let Q : FramedFilling J u (V × ℝ) (W × ℝ) :=
    { carrier := g ⁻¹' {c}
      collar := c'
      isSmooth := hcs
      framing := levelFraming (d := d + 1) b hθ g Subtype.val
      isFraming := isFraming_level b hθ hE hι hg (fun y ↦ y.2) ‹_›
      homMap_slice := hu _ fun y ↦ by
        have h1 := hpar (ε / 2) y h0.1 h0.2
        rw [← hc] at h1 ⊢
        exact h1 }
  have hn (x : P.carrier) (hx : P.collar.dist x < ε) : normalVector b hθ g (σ x) = (0, 1) := by
    have h3 (w : W × ℝ) : conormal hθ g (σ x) w = w.2 := by
      obtain ⟨⟨ξ, v⟩, rfl⟩ := (hθ.1 (σ x)).2 w
      exact (conormal_apply hθ (σ x) ξ v).trans (h₂ x hx ξ v).symm
    rw [normalVector, Fintype.sum_sum_type]
    simp only [h3, b, Basis.prod_apply_inl_snd, Basis.prod_apply_inr_snd]
    simp
  refine ⟨Q, ⟨ε, h.pos, hc.ge, h.le, fun t y ht ht' ↦ ?_⟩, ⟨Homeomorph.refl _⟩⟩
  have hd : P.collar.dist (P.collar.param (t, y)) < ε := by
    rwa [P.collar.dist_param _ _ ht (ht'.trans_le h.le)]
  have ho : IsOpen {q : ℝ × S | 0 < q.1 ∧ q.1 < ε} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  have hq : (t, y) ∈ c'.strip := ⟨ht, ht'.trans_eq hc.symm⟩
  have hq' : (t, y) ∈ P.collar.strip := ⟨ht, ht'.trans_le h.le⟩
  have hσ := (h.contMDiffOn_right.contMDiffAt ((isOpen_lt P.collar.continuous_dist
    continuous_const).mem_nhds hd)).mdifferentiableAt (by simp)
  have k₁ (z : ℝ × F) : (mfderiv (𝓡 (d + 1)) 𝓘(ℝ, E) Subtype.val (c'.param (t, y))
      (mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡 (d + 1)) c'.param (t, y) z) : E) =
      mfderiv (𝓡 (d + 1)) 𝓘(ℝ, E) σ (P.collar.param (t, y))
        (mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡 (d + 1)) P.collar.param (t, y) z) := by
    have h3 := mfderiv_comp (t, y) (hι.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      (hcs.mdifferentiableAt_param hq)
    have h4 := mfderiv_comp (t, y) hσ (P.isSmooth.mdifferentiableAt_param hq')
    have h5 : Subtype.val ∘ c'.param =ᶠ[𝓝 (t, y)] σ ∘ P.collar.param := by
      filter_upwards [ho.mem_nhds (x := (t, y)) ⟨ht, ht'⟩] with q hq
      exact hpar q.1 q.2 hq.1 hq.2
    exact (DFunLike.congr_fun h3 z).symm.trans ((DFunLike.congr_fun h5.mfderiv_eq z).trans
      (DFunLike.congr_fun h4 z))
  have k₂ (z z' : Z) (η η' : E) (v : V) (r : ℝ) (hz : z = z') (hη : η = η') :
      θ z (η, v) + r • normalVector b hθ g z = θ z' (η', v) + r • normalVector b hθ g z' := by
    rw [hz, hη]
  refine LinearMap.ext fun ⟨z, v, r⟩ ↦ ?_
  refine (k₂ _ _ _ _ v r (hpar t y ht ht') (k₁ z)).trans ?_
  rw [hn _ hd]
  refine (congrArg (· + r • ((0 : W), (1 : ℝ))) (h₁ _ hd _ v)).trans ?_
  refine Prod.ext (by simp; rfl) ?_
  change 0 + r * 1 = r
  rw [zero_add, mul_one]

end TopComb.MiddleDimension
