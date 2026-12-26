module

public import TopComb.SemifreeCorollaries.EuclideanCollars

@[expose] public section

/-!
# Manifolds with a cone of a circle action

Let `Ψ` be a homeomorphism of a `G`-space `S` with the unit sphere of `ℝᵐ⁺¹`. The cone of the action
of `G` on `S` is the action `(g, v) ↦ ‖v‖ Ψ(g Ψ⁻¹(v/‖v‖))` on `ℝᵐ⁺¹`.

* `TopComb.SemifreeCorollaries.coneAction`: this action;
* `TopComb.SemifreeCorollaries.exists_coneManifold`: let `X` be a smooth `G`-manifold with an
  equivariant smooth open collar over a smooth `G`-manifold `S`, and let `Ψ` be a diffeomorphism of
  `S` with the standard sphere. The union `Y` of `X` and `ℝᵐ⁺¹` along the collar is a closed smooth
  manifold, and the actions on `X` and on `ℝᵐ⁺¹` give a continuous action of `G` on `Y`.
-/

noncomputable section

open Set Function Topology Module Metric Manifold
open scoped ContDiff Manifold

namespace TopComb.SemifreeCorollaries

variable {m : ℕ} {G S : Type} [Group G] [TopologicalSpace S] [MulAction G S]

section Cone

variable (Ψ : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)

/-- The map `v ↦ ‖v‖ Ψ(g Ψ⁻¹(v/‖v‖))`. -/
def coneSMul (g : G) (v : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  ‖v‖ • (Ψ (g • Ψ.symm (spherePoint v)) : EuclideanSpace ℝ (Fin (m + 1)))

theorem norm_coneSMul (g : G) (v : EuclideanSpace ℝ (Fin (m + 1))) : ‖coneSMul Ψ g v‖ = ‖v‖ :=
  norm_smul_sphere (norm_nonneg v) _

theorem coneSMul_zero (g : G) : coneSMul Ψ g 0 = 0 := by
  rw [← norm_eq_zero, norm_coneSMul, norm_zero]

theorem coneSMul_ne_zero {g : G} {v : EuclideanSpace ℝ (Fin (m + 1))} (hv : v ≠ 0) :
    coneSMul Ψ g v ≠ 0 := by
  rwa [← norm_ne_zero_iff, norm_coneSMul, norm_ne_zero_iff]

theorem spherePoint_coneSMul (g : G) {v : EuclideanSpace ℝ (Fin (m + 1))} (hv : v ≠ 0) :
    spherePoint (coneSMul Ψ g v) = Ψ (g • Ψ.symm (spherePoint v)) :=
  spherePoint_smul (norm_pos_iff.2 hv) _

/-- **The cone of an action** on a sphere. -/
@[implicit_reducible]
def coneAction : MulAction G (EuclideanSpace ℝ (Fin (m + 1))) where
  smul := coneSMul Ψ
  one_smul v := by
    change ‖v‖ • (Ψ ((1 : G) • Ψ.symm (spherePoint v)) : EuclideanSpace ℝ (Fin (m + 1))) = v
    rw [one_smul, Ψ.apply_symm_apply, norm_smul_spherePoint]
  mul_smul g h v := by
    change coneSMul Ψ (g * h) v = coneSMul Ψ g (coneSMul Ψ h v)
    rcases eq_or_ne v 0 with rfl | hv
    · simp only [coneSMul_zero]
    · rw [coneSMul, coneSMul, norm_coneSMul, spherePoint_coneSMul Ψ h hv, Ψ.symm_apply_apply,
        mul_smul]

theorem continuous_coneSMul [TopologicalSpace G] [ContinuousSMul G S] :
    Continuous fun p : G × EuclideanSpace ℝ (Fin (m + 1)) => coneSMul Ψ p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨g, v⟩ => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · rw [ContinuousAt, coneSMul_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_coneSMul]
    exact (continuous_snd.norm.tendsto' (g, (0 : EuclideanSpace ℝ (Fin (m + 1)))) 0 (by simp))
  · have h1 : ContinuousAt (fun p : G × EuclideanSpace ℝ (Fin (m + 1)) => spherePoint p.2) (g, v) :=
      (contMDiffOn_spherePoint.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hv)).comp
        (f := Prod.snd) (x := (g, v)) continuousAt_snd
    exact continuousAt_snd.norm.smul (continuous_subtype_val.continuousAt.comp
      (Ψ.continuous.continuousAt.comp (continuousAt_fst.smul
        (Ψ.symm.continuous.continuousAt.comp h1))))

theorem isEquivariant_euclideanCollar {ε : ℝ} (hε : 0 < ε) :
    letI := coneAction (G := G) Ψ
    (euclideanCollar Ψ hε).IsEquivariant G := by
  let _ := coneAction (G := G) Ψ
  refine ⟨fun g v => ?_, fun g v hv => ?_⟩
  · change ε / (1 + ‖coneSMul Ψ g v‖ ^ 2) = ε / (1 + ‖v‖ ^ 2)
    rw [norm_coneSMul]
  · change Ψ.symm (spherePoint (coneSMul Ψ g v)) = g • Ψ.symm (spherePoint v)
    rw [spherePoint_coneSMul Ψ g ((euclideanDist_lt_iff hε v).1 hv), Ψ.symm_apply_apply]

end Cone

variable [TopologicalSpace G] {X₁ X₂ Y : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
  [TopologicalSpace Y]

/-- The action on a union of two open invariant subspaces is continuous. -/
theorem continuousSMul_union [MulAction G X₁] [MulAction G X₂] [ContinuousSMul G X₁]
    [ContinuousSMul G X₂] [MulAction G Y] {s₁ : X₁ → Y} {s₂ : X₂ → Y} (h₁ : IsOpenEmbedding s₁)
    (h₂ : IsOpenEmbedding s₂) (hc : ∀ z, z ∈ range s₁ ∨ z ∈ range s₂)
    (hs₁ : ∀ (g : G) x, s₁ (g • x) = g • s₁ x) (hs₂ : ∀ (g : G) y, s₂ (g • y) = g • s₂ y) :
    ContinuousSMul G Y := by
  have key : ∀ (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (s : X → Y),
      IsOpenEmbedding s → (∀ (g : G) x, s (g • x) = g • s x) → ∀ (g : G) (x : X),
        ContinuousAt (fun p : G × Y => p.1 • p.2) (g, s x) := by
    intro X _ _ _ s h hs g x
    have h1 := (IsOpenEmbedding.id (X := G)).prodMap h
    refine (h1.continuousAt_iff (x := (g, x))).1 ?_
    have h2 : (fun p : G × Y => p.1 • p.2) ∘ Prod.map id s = fun p : G × X => s (p.1 • p.2) :=
      funext fun p => (hs p.1 p.2).symm
    rw [h2]
    exact (h.continuous.comp continuous_smul).continuousAt
  refine ⟨continuous_iff_continuousAt.2 fun ⟨g, z⟩ => ?_⟩
  rcases hc z with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact key X₁ s₁ h₁ hs₁ g x
  · exact key X₂ s₂ h₂ hs₂ g x

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ X] [MulAction G X] [ContinuousSMul G X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) S] [ContinuousSMul G S]

/-- **Manifolds with a cone of an action.** Let `X` be a smooth manifold of dimension `m + 1` with a
continuous action of `G` and with an equivariant smooth open collar over `S`, and let `Ψ` be a
diffeomorphism of `S` with the standard sphere. Then `X` is an open invariant subspace of a closed
smooth manifold `Y` with a continuous action of `G`. The complement of `X` in `Y` is a fixed point
`s₂(0)`, and it has an invariant neighbourhood `s₂(ℝᵐ⁺¹)` in which the action is the cone of the
action on `S`. -/
theorem exists_coneManifold (c₁ : OpenCollar X S)
    (h₁ : c₁.IsSmooth (E := EuclideanSpace ℝ (Fin (m + 1))) (𝓡 m)) (e₁ : c₁.IsEquivariant G)
    (Ψ : S ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) Y)
      (_ : MulAction G Y) (s₁ : X → Y) (s₂ : EuclideanSpace ℝ (Fin (m + 1)) → Y),
      T2Space Y ∧ CompactSpace Y ∧ IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ Y ∧
      ContinuousSMul G Y ∧ IsOpenEmbedding s₁ ∧ IsOpenEmbedding s₂ ∧
      (∀ (g : G) x, s₁ (g • x) = g • s₁ x) ∧
      (∀ (g : G) v, s₂ (coneSMul Ψ.toHomeomorph g v) = g • s₂ v) ∧
      (∀ z, z ∈ range s₁ ∨ z ∈ range s₂) ∧ range s₁ = {s₂ 0}ᶜ ∧
      ∀ x, s₁ x ∈ range s₂ ↔ x ∈ c₁.collarSet := by
  let _ := coneAction (G := G) Ψ.toHomeomorph
  have : ContinuousSMul G (EuclideanSpace ℝ (Fin (m + 1))) := ⟨continuous_coneSMul Ψ.toHomeomorph⟩
  have : LocallyCompactSpace X :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (m + 1))) X
  let c₂ := euclideanCollar Ψ.toHomeomorph c₁.size_pos
  have h₂ : c₂.IsSmooth (E := EuclideanSpace ℝ (Fin (m + 1))) (𝓡 m) :=
    isSmooth_euclideanCollar Ψ c₁.size_pos
  have e₂ : c₂.IsEquivariant G := isEquivariant_euclideanCollar Ψ.toHomeomorph c₁.size_pos
  have h : c₁.size = c₂.size := rfl
  obtain ⟨Y, _, s₁, s₂, hT, hC, o₁, o₂, hc, hs⟩ := c₁.exists_gluing_top c₂ h
  have h4 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
      (c₁.neck c₂ h).symm c₂.collarSet := by
    rw [OpenCollar.neck_symm]
    exact h₂.neck h₁ h.symm
  obtain ⟨_, hM, -, -⟩ :=
    exists_chartedSpace_of_openCover (c₁.neck c₂ h) (h₁.neck h₂ h) h4 o₁ o₂ hc hs
  obtain ⟨_, a₁, a₂⟩ := exists_mulAction_union (G := G) o₁.injective o₂.injective hc
    fun x y hxy g => by
      obtain ⟨hx, rfl⟩ := (hs x y).1 hxy
      exact (hs _ _).2 ⟨(e₁.dist g x).trans_lt hx, e₁.neck_smul e₂ h g hx⟩
  have h5 (v : EuclideanSpace ℝ (Fin (m + 1))) : v ∈ c₂.collarSet ↔ v ≠ 0 :=
    mem_collarSet_euclideanCollar Ψ.toHomeomorph c₁.size_pos v
  refine ⟨Y, inferInstance, inferInstance, inferInstance, s₁, s₂, hT, hC, hM,
    continuousSMul_union o₁ o₂ hc a₁ a₂, o₁, o₂, a₁, a₂, hc, ?_, fun x => ?_⟩
  · refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨x, rfl⟩ hx
      obtain ⟨hx1, hx2⟩ := (hs x 0).1 hx
      exact (h5 0).1 (hx2 ▸ (c₁.neck c₂ h).map_source hx1) rfl
    · rcases hc z with hz' | ⟨v, rfl⟩
      · exact hz'
      · have hv := (h5 v).2 fun h0 => hz (congrArg s₂ h0)
        exact ⟨(c₁.neck c₂ h).symm v, (hs _ _).2 ⟨(c₁.neck c₂ h).map_target hv,
          (c₁.neck c₂ h).right_inv hv⟩⟩
  · constructor
    · rintro ⟨y, hy⟩
      exact ((hs x y).1 hy.symm).1
    · exact fun hx => ⟨_, ((hs x _).2 ⟨hx, rfl⟩).symm⟩

end TopComb.SemifreeCorollaries
