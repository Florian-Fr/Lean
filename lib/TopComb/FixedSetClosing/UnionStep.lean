module

public import TopComb.FixedSetClosing.HandleCohomology
public import TopComb.FixedSetClosing.HandleFraming
public import TopComb.FixedSetClosing.OrientationComparison
public import TopComb.FramedManifolds.Parallelizable

@[expose] public section

/-!
# The union of two manifolds with cylindrical ends along a one-handle

Let `N₁`, `N₂` be connected manifolds with cylindrical ends over `S₁`, `S₂`. A one-handle gives a
connected manifold `Y` with a cylindrical end over the connected sum `S₁ # S₂`, which contains
disjoint copies of `N₁` and `N₂` (`TopComb.FixedSetClosing.exists_isBandSum`). The manifold
`Y` is framed if `N₁` and `N₂` are framed, and `Hʲ(Y) → Hʲ(N₁) ⊕ Hʲ(N₂)` is injective for `j ≥ 1`.
-/

noncomputable section

open Set Function Filter Topology Manifold TauCeti Module

open TopComb.FramedManifolds TopComb.FramedSurgery

open scoped ContDiff Manifold

namespace TopComb.FixedSetClosing

open TopComb.SphereInvolution (inversion)

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Framings of disjoint unions -/

section SumFraming

variable {N₁ N₂ : Type} [TopologicalSpace N₁] [ChartedSpace E N₁] [IsManifold 𝓘(ℝ, E) ∞ N₁]
  [TopologicalSpace N₂] [ChartedSpace E N₂] [IsManifold 𝓘(ℝ, E) ∞ N₂] [Nonempty N₁] [Nonempty N₂]
  {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [FiniteDimensional ℝ E] in
/-- **Framings of a disjoint union.** -/
theorem hasFraming_sum
    (h₁ : haveI : IsManifold 𝓘(ℝ, E) 1 N₁ := .of_le (n := ∞) (by simp)
      HasFraming 𝓘(ℝ, E) N₁ V W)
    (h₂ : haveI : IsManifold 𝓘(ℝ, E) 1 N₂ := .of_le (n := ∞) (by simp)
      HasFraming 𝓘(ℝ, E) N₂ V W) :
    haveI : IsManifold 𝓘(ℝ, E) 1 (N₁ ⊕ N₂) := .of_le (n := ∞) (by simp)
    HasFraming 𝓘(ℝ, E) (N₁ ⊕ N₂) V W := by
  obtain ⟨θ₁, h₁⟩ : ∃ θ : (∀ x : N₁, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W), IsFraming θ := h₁
  obtain ⟨θ₂, h₂⟩ : ∃ θ : (∀ x : N₂, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W), IsFraming θ := h₂
  obtain ⟨Θ, hΘ, -, -⟩ := exists_framing_of_union (M := N₁ ⊕ N₂) .inl .inr isLocalDiffeomorph_sumInl
    isLocalDiffeomorph_sumInr h₁ h₂ (C₁ := univ) (C₂ := univ)
    (by rw [image_univ]; exact isClosed_range_inl) (by rw [image_univ]; exact isClosed_range_inr)
    (by rw [image_univ, image_univ, range_inl_union_range_inr])
    fun x₁ _ x₂ _ h ↦ (Sum.inl_ne_inr h).elim
  exact ⟨Θ, hΘ⟩

/-- A cohomology class of a disjoint union is determined by its restrictions. -/
theorem absH_sum_eq_zero {k : Type} [CommRing k] {X₁ X₂ : Type} [TopologicalSpace X₁]
    [TopologicalSpace X₂] {n : ℕ} {x : AbsH k (X₁ ⊕ X₂) n}
    (h₁ : absPull (⟨Sum.inl, continuous_inl⟩ : C(X₁, X₁ ⊕ X₂)) n x = 0)
    (h₂ : absPull (⟨Sum.inr, continuous_inr⟩ : C(X₂, X₁ ⊕ X₂)) n x = 0) : x = 0 := by
  let A : Bool → Set (X₁ ⊕ X₂) := fun b ↦ if b then range .inl else range .inr
  have hA : ∀ b, IsOpen (A b) := fun b ↦ by
    cases b
    · exact isOpen_range_inr
    · exact isOpen_range_inl
  let S : ∀ b, C(A b, X₁ ⊕ X₂) := fun b ↦ ⟨Subtype.val, continuous_subtype_val⟩
  refine (bijective_familyPull (k := k) S (fun b ↦ (hA b).isOpenEmbedding_subtypeVal)
    ⟨?_, ?_⟩ n).1 (funext fun b ↦ ?_)
  · rintro ⟨b, x, hx⟩ ⟨b', y, hy⟩ h
    obtain rfl : x = y := h
    cases b <;> cases b'
    · rfl
    · obtain ⟨⟨u, rfl⟩, v, hv⟩ := And.intro hx hy
      exact (Sum.inl_ne_inr hv).elim
    · obtain ⟨⟨u, rfl⟩, v, hv⟩ := And.intro hx hy
      exact (Sum.inr_ne_inl hv).elim
    · rfl
  · rintro (x | x)
    · exact ⟨⟨true, .inl x, ⟨x, rfl⟩⟩, rfl⟩
    · exact ⟨⟨false, .inr x, ⟨x, rfl⟩⟩, rfl⟩
  · refine Eq.trans ?_ (map_zero (absPull (S b) n)).symm
    cases b
    · let F : X₂ ≃ₜ range (Sum.inr : X₂ → X₁ ⊕ X₂) := IsEmbedding.inr.toHomeomorph
      have h3 := absPull_absPull (k := k) (F.symm : C(range (Sum.inr : X₂ → X₁ ⊕ X₂), X₂))
        ⟨Sum.inr, continuous_inr⟩ n x
      rw [h₂, map_zero] at h3
      refine Eq.trans ?_ h3.symm
      refine congrArg (fun f ↦ absPull f n x) (ContinuousMap.ext fun y ↦ ?_)
      exact (congrArg Subtype.val (F.apply_symm_apply y)).symm
    · let F : X₁ ≃ₜ range (Sum.inl : X₁ → X₁ ⊕ X₂) := IsEmbedding.inl.toHomeomorph
      have h3 := absPull_absPull (k := k) (F.symm : C(range (Sum.inl : X₁ → X₁ ⊕ X₂), X₁))
        ⟨Sum.inl, continuous_inl⟩ n x
      rw [h₁, map_zero] at h3
      refine Eq.trans ?_ h3.symm
      refine congrArg (fun f ↦ absPull f n x) (ContinuousMap.ext fun y ↦ ?_)
      exact (congrArg Subtype.val (F.apply_symm_apply y)).symm

end SumFraming

variable {N S S' Y : Type} [TopologicalSpace N] [ChartedSpace E N] [TopologicalSpace S]
  [ChartedSpace (Euc d) S] [TopologicalSpace S'] [ChartedSpace (Euc d) S']
  [TopologicalSpace Y] [ChartedSpace E Y] {c : ℝ × S → N} {H : N → ℝ} {ψ : Bool → Euc d → S}
  {j : S → S'} {e : E ≃L[ℝ] ℝ × Euc d} {s₁ : N → Y} {s₂ : E → Y}

omit [FiniteDimensional ℝ E] in
/-- The subset `{G ≤ 1}` of a cylinder in the end is closed. -/
theorem IsCylinderEnd.isClosed_image_gauge [T2Space N] (hc : IsCylinderEnd d E c H)
    (hψ : IsSurgery ψ j) (b : Bool) : IsClosed (cylinder c ψ b '' {q | gauge q ≤ 1}) := by
  refine hc.isClosed_image_cylinder (fun b ↦ (hψ.isLocalDiffeomorph b).contMDiff.continuous) b
    (isClosed_le continuous_gauge continuous_const) (fun q hq ↦ ?_) (R := fun h ↦ 8 * (1 + h) + 1)
    (fun a b h ↦ by dsimp only; linarith) fun q hq ↦ ?_
  · have : -q.1 ≤ 1 := (le_max_left _ _).trans hq
    linarith
  · have : ‖q.2‖ - 8 * (1 + q.1) ≤ 1 := (le_max_right _ _).trans hq
    linarith

/-! ### Orientations -/

/-- **An orientation of the union** gives the same orientation on the two cylinders. -/
theorem comap_cylinder_eq [T2Space N] [T2Space Y] {B : Bool → ℝ × Euc d → N} {n : ℕ}
    (hY : IsHandleSum e B s₁ s₂) (hd : 0 < d) (hE : finrank ℝ E = n)
    {ι : N → Y} (hι : IsOpenEmbedding ι) (hιs : ∀ b q, q.1 < -5 / 2 → ι (B b q) = s₁ (B b q))
    (hBe : ∀ b, IsOpenEmbedding fun p ↦ B b (e p)) (o : HomologicalOrientation Y E n) :
    (o.comap hι).comap (hBe true) = (o.comap hι).comap (hBe false) := by
  let R : TopologicalSpace.Opens E := ⟨{p | (e p).1 < -5 / 2},
    isOpen_lt (continuous_fst.comp e.continuous) continuous_const⟩
  have hR : Nonempty R := ⟨⟨e.symm (-3, 0), by
    change (e (e.symm (-3, 0))).1 < -5 / 2
    rw [e.apply_symm_apply]
    norm_num⟩⟩
  have hv : IsOpenEmbedding (Subtype.val : R → E) := R.isOpenEmbedding'
  obtain ⟨ρ, -, hρ, -⟩ := exists_sideInverse e true
  have hg0 : ∀ p : R, 0 < gauge (e p) := fun p ↦ lt_max_iff.2 (.inl (by
    have : (e p).1 < -5 / 2 := p.2
    linarith))
  let g : R → E := fun p ↦ ρ ⟨e p, hg0 p⟩
  have hs : ∀ b (p : R), s₂ (conj e (side b) (g p)) = ι (B b (e p)) := fun b p ↦ by
    obtain ⟨h1, h2⟩ := hρ ⟨e p, hg0 p⟩
    have h3 : (side b (e (conj e (side b) (g p)))).1 < 0 := by
      rw [apply_conj, side_side]
      exact h1
    have h4 : handleCoord b (e (conj e (side b) (g p))) = e p := by
      rw [apply_conj, handleCoord, side_side]
      exact h2
    have h5 : conj e (side b) (g p) ∈ overlap e := ⟨b, h3, by rw [h4]; exact hg0 p⟩
    rw [← hY.glue _ h5, attach_eq h3, h4, hιs b _ p.2]
  have hg : IsOpenEmbedding g := by
    refine .of_comp _ hY.isOpenEmbedding₂ ?_
    have h1 : s₂ ∘ g = (ι ∘ fun p ↦ B true (e p)) ∘ (Subtype.val : R → E) := funext fun p ↦ by
      rw [comp_apply, comp_apply, comp_apply, ← hs true p]
      exact congrArg s₂ (e.symm_apply_apply _).symm
    rw [h1]
    exact (hι.comp (hBe true)).comp hv
  have h1 : ∀ b (h : IsOpenEmbedding (conj e (side (d := d) b))),
      ((o.comap hι).comap (hBe b)).comap hv =
        ((o.comap hY.isOpenEmbedding₂).comap h).comap hg := fun b h ↦ by
    rw [HomologicalOrientation.comap_comap, HomologicalOrientation.comap_comap,
      HomologicalOrientation.comap_comap, HomologicalOrientation.comap_comap]
    exact o.comap_congr _ _ (funext fun p ↦ (hs b p).symm)
  let o₂ : HomologicalOrientation E E n := o.comap hY.isOpenEmbedding₂
  have ht : IsOpenEmbedding (conj e (side (d := d) true)) := isOpenEmbedding_conj e .id
  have h2 : o₂.comap ht = o₂ := (o₂.comap_congr ht .id
    (funext fun p ↦ e.symm_apply_apply p)).trans o₂.comap_id
  have h3 := comap_flip e hd hE o₂
  exact comap_injective hv ((h1 true ht).trans ((congrArg (fun o ↦ o.comap hg)
    (h2.trans h3.symm)).trans (h1 false _).symm))

/-- The coordinates `(t, v) ↦ c(t, φ(v))` in an end, as a map of `E`. -/
def endChart (e : E ≃L[ℝ] ℝ × Euc d) (c : ℝ × S → N) (φ : Euc d → S) (p : E) : N :=
  c ((e p).1, φ (e p).2)

omit [FiniteDimensional ℝ E] in
theorem IsCylinderEnd.isOpenEmbedding_endChart (hc : IsCylinderEnd d E c H)
    (e : E ≃L[ℝ] ℝ × Euc d) {φ : Euc d → S} (hφ : IsOpenEmbedding φ) :
    IsOpenEmbedding (endChart e c φ) :=
  hc.isOpenEmbedding.comp ((IsOpenEmbedding.id.prodMap hφ).comp e.toHomeomorph.isOpenEmbedding)

/-! ### The union of two manifolds -/

section Band

variable {N₁ N₂ S₁ S₂ S : Type} [TopologicalSpace N₁] [ChartedSpace E N₁] [TopologicalSpace N₂]
  [ChartedSpace E N₂] [TopologicalSpace S₁] [ChartedSpace (Euc d) S₁] [TopologicalSpace S₂]
  [ChartedSpace (Euc d) S₂] [TopologicalSpace S] [ChartedSpace (Euc d) S]
  [T2Space N₁] [T2Space N₂] [T2Space Y]

/-- **The union of two manifolds with cylindrical ends**: the manifold `Y` has an end over the
connected sum of `S₁` and `S₂` and contains disjoint copies `u₁(N₁)`, `u₂(N₂)`; the cohomology of
`Y` in positive degrees is detected on `u₁(N₁)` and `u₂(N₂)`; the orientations of `Y` correspond to
each other on the ends of `N₁`, `N₂` and `Y`. -/
structure IsBandSum (e : E ≃L[ℝ] ℝ × Euc d) (c₁ : ℝ × S₁ → N₁) (c₂ : ℝ × S₂ → N₂)
    (φ₁ : Euc d → S₁) (φ₂ : Euc d → S₂) (j₂ : S₂ → S) (c' : ℝ × S → Y) (u₁ : N₁ → Y) (u₂ : N₂ → Y) :
    Prop where
  connected : ConnectedSpace Y
  isLocalDiffeomorph₁ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ u₁
  isLocalDiffeomorph₂ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ u₂
  injective₁ : Injective u₁
  injective₂ : Injective u₂
  ne : ∀ x y, u₁ x ≠ u₂ y
  eq_zero : ∀ (k : Type) [Field k] (i : ℕ) (f₁ : C(N₁, Y)) (f₂ : C(N₂, Y)), ⇑f₁ = u₁ → ⇑f₂ = u₂ →
    ∀ x : AbsH k Y (i + 1), absPull f₁ (i + 1) x = 0 → absPull f₂ (i + 1) x = 0 → x = 0
  comap_eq : ∀ (o : HomologicalOrientation Y E (finrank ℝ E)) (h₁ : IsOpenEmbedding u₁)
    (h₂ : IsOpenEmbedding u₂) (h₁' : IsOpenEmbedding (endChart e c₁ φ₁))
    (h₂' : IsOpenEmbedding (endChart e c₂ φ₂)),
    (o.comap h₁).comap h₁' = (o.comap h₂).comap h₂'
  comap_eq_end : ∀ (o : HomologicalOrientation Y E (finrank ℝ E)) (h₂ : IsOpenEmbedding u₂)
    (χ : Euc d → S₂), IsOpenEmbedding χ → Disjoint (range χ) (range φ₂) →
    ∀ (h' : IsOpenEmbedding (endChart e c₂ χ)) (h : IsOpenEmbedding (endChart e c' (j₂ ∘ χ))),
      o.comap h = (o.comap h₂).comap h'

variable [T2Space S₁] [T2Space S₂] [IsManifold 𝓘(ℝ, E) ∞ N₁] [IsManifold 𝓘(ℝ, E) ∞ N₂]
  [ConnectedSpace N₁] [ConnectedSpace N₂]
  {c₁ : ℝ × S₁ → N₁} {c₂ : ℝ × S₂ → N₂} {H₁ : N₁ → ℝ} {H₂ : N₂ → ℝ} {φ₁ : Euc d → S₁}
  {φ₂ : Euc d → S₂} {j₁ : S₁ → S} {j₂ : S₂ → S}
  {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Two framed connected manifolds with cylindrical ends** have a framed union with a cylindrical
end over the connected sum. -/
theorem exists_isBandSum (h₁ : IsCylinderEnd d E c₁ H₁) (h₂ : IsCylinderEnd d E c₂ H₂)
    (hS : IsSumGluing φ₁ φ₂ j₁ j₂) (e : E ≃L[ℝ] ℝ × Euc d) (hd : 0 < d)
    (hf₁ : haveI : IsManifold 𝓘(ℝ, E) 1 N₁ := .of_le (n := ∞) (by simp)
      HasFraming 𝓘(ℝ, E) N₁ V W)
    (hf₂ : haveI : IsManifold 𝓘(ℝ, E) 1 N₂ := .of_le (n := ∞) (by simp)
      HasFraming 𝓘(ℝ, E) N₂ V W) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y) (_ : T2Space Y)
      (_ : IsManifold 𝓘(ℝ, E) ∞ Y) (c' : ℝ × S → Y) (H' : Y → ℝ) (u₁ : N₁ → Y) (u₂ : N₂ → Y),
      IsCylinderEnd d E c' H' ∧ IsBandSum e c₁ c₂ φ₁ φ₂ j₂ c' u₁ u₂ ∧
      haveI : IsManifold 𝓘(ℝ, E) 1 Y := .of_le (n := ∞) (by simp)
      HasFraming 𝓘(ℝ, E) Y V W := by
  let N := N₁ ⊕ N₂
  let c : ℝ × (S₁ ⊕ S₂) → N := sumEnd c₁ c₂
  have hc : IsCylinderEnd d E c (Sum.elim H₁ H₂) := h₁.sum h₂
  have hψ := isSurgery_of_isSumGluing hS
  let ψ := sumChart φ₁ φ₂
  have hB : IsCylinderPair E (cylinder c ψ) := hc.isCylinderPair hψ
  obtain ⟨Y, _, _, s₁, s₂, _, _, hY⟩ := hB.exists_isHandleSum e
  obtain ⟨c', H', hc', hce⟩ := IsCylinderEnd.exists_isCylinderEnd hY hc hψ
  obtain ⟨μ, f, D, hμi, hμd, hf0, hμc, hμH, hDc, hD0, hD1, hDn, hDe⟩ := hc.exists_pushing
  have hμ : IsPushing c μ D := ⟨hDc, hD0, hD1, hDn, hDe, fun q ↦ ⟨_, hf0 q.1, hμc q⟩⟩
  have hμO : ∀ x, μ x ∈ footCompl (cylinder c ψ) := hμ.mem_footCompl hc
  let κ : C(N, Bool) := ⟨Sum.elim (fun _ ↦ true) fun _ ↦ false,
    continuous_const.sumElim continuous_const⟩
  have hκ : ∀ b q, κ (cylinder c ψ b q) = b := fun b q ↦ by cases b <;> rfl
  let ι : N → Y := fun x ↦ s₁ (μ x)
  have hιd : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ι := fun x ↦
    (hμd x).comp (hg := hY.isLocalDiffeomorphAt₁ _ (hμO x))
  have hιi : Injective ι := fun x y h ↦ hμi (hY.injOn₁ (hμO x) (hμO y) h)
  have hιo : IsOpenEmbedding ι := hιd.isLocalHomeomorph.isOpenEmbedding_of_injective hιi
  have hιs : ∀ b q, q.1 < -5 / 2 → ι (cylinder c ψ b q) = s₁ (cylinder c ψ b q) := fun b q hq ↦
    congrArg s₁ (hμH _ (by
      rw [cylinder, hc.height_apply]
      exact max_le hq.le (by norm_num)))
  refine ⟨Y, _, _, inferInstance, inferInstance, c', H', ι ∘ .inl, ι ∘ .inr, hc', ?_, ?_⟩
  · refine ⟨?_, fun x ↦ (isLocalDiffeomorph_sumInl x).comp (hg := hιd _),
      fun x ↦ (isLocalDiffeomorph_sumInr x).comp (hg := hιd _), hιi.comp Sum.inl_injective,
      hιi.comp Sum.inr_injective, fun x y h ↦ Sum.inl_ne_inr (hιi h), ?_, ?_, ?_⟩
    · -- connectedness
      have hz : ∀ b, ι (cylinder c ψ b (-3, 0)) ∈ range s₂ := fun b ↦ by
        obtain ⟨p, hp, hpq, -⟩ := exists_overlapGauge_eq (e := e) (B := cylinder c ψ) (b := b)
          (q := (-3, 0)) (lt_max_iff.2 (.inl (by norm_num)))
        exact ⟨p, by rw [← hY.glue p hp, hpq, hιs b _ (by norm_num)]⟩
      have hs₂ : IsPreconnected (range s₂) :=
        isPreconnected_range hY.isLocalDiffeomorph₂.contMDiff.continuous
      have hu : ∀ x : N, ∃ t : Set Y, s₂ 0 ∈ t ∧ ι x ∈ t ∧ IsPreconnected t := by
        have h3 : ∀ (b : Bool) (t : Set Y), IsPreconnected t → ι (cylinder c ψ b (-3, 0)) ∈ t →
            IsPreconnected (range s₂ ∪ t) := fun b t ht h ↦
          hs₂.union _ (hz b) h ht
        rintro (x | x)
        · exact ⟨range s₂ ∪ range (ι ∘ .inl), mem_union_left _ ⟨0, rfl⟩,
            mem_union_right _ ⟨x, rfl⟩, h3 true (range (ι ∘ .inl))
            (isPreconnected_range (hιo.continuous.comp continuous_inl)) ⟨_, rfl⟩⟩
        · exact ⟨range s₂ ∪ range (ι ∘ .inr), mem_union_left _ ⟨0, rfl⟩,
            mem_union_right _ ⟨x, rfl⟩, h3 false (range (ι ∘ .inr))
            (isPreconnected_range (hιo.continuous.comp continuous_inr)) ⟨_, rfl⟩⟩
      have hu' : ∀ y : Y, ∃ t : Set Y, s₂ 0 ∈ t ∧ y ∈ t ∧ IsPreconnected t := fun y ↦ by
        rcases hY.cover y with ⟨x, hx, rfl⟩ | ⟨p, rfl⟩
        · obtain ⟨t, h1, h2, h3⟩ := hu x
          have h4 : IsPreconnected (range fun τ : unitInterval ↦ s₁ (D (τ, x))) :=
            isPreconnected_range (hY.continuousOn₁.comp_continuous
              (hDc.comp (continuous_id.prodMk continuous_const)) fun τ ↦ hμ.mapsTo hc τ hx)
          exact ⟨t ∪ range fun τ : unitInterval ↦ s₁ (D (τ, x)), mem_union_left _ h1,
            mem_union_right _ ⟨0, congrArg s₁ (hD0 x)⟩,
            h3.union (ι x) h2 ⟨1, congrArg s₁ (hD1 x)⟩ h4⟩
        · exact ⟨range s₂, ⟨0, rfl⟩, ⟨p, rfl⟩, hs₂⟩
      have : PreconnectedSpace Y := ⟨isPreconnected_of_forall (s₂ 0) fun y _ ↦ by
        obtain ⟨t, h1, h2, h3⟩ := hu' y
        exact ⟨t, subset_univ _, h1, h2, h3⟩⟩
      exact { toNonempty := ⟨s₂ 0⟩ }
    · intro k _ i f₁ f₂ hg₁ hg₂ x h1 h2
      refine eq_zero_of_absPull_eq_zero hY hc hμ κ hκ ⟨ι, hιo.continuous⟩ (fun _ ↦ rfl) ?_
      refine absH_sum_eq_zero ?_ ?_
      · rwa [absPull_absPull, show (⟨ι, hιo.continuous⟩ : C(N, Y)).comp ⟨Sum.inl, continuous_inl⟩ =
          f₁ from ContinuousMap.ext fun x ↦ (congrFun hg₁ x).symm]
      · rwa [absPull_absPull, show (⟨ι, hιo.continuous⟩ : C(N, Y)).comp ⟨Sum.inr, continuous_inr⟩ =
          f₂ from ContinuousMap.ext fun x ↦ (congrFun hg₂ x).symm]
    · intro o k₁ k₂ k₁' k₂'
      have hBe : ∀ b, IsOpenEmbedding fun p ↦ cylinder c ψ b (e p) := fun b ↦
        (hB.isOpenEmbedding b).comp e.toHomeomorph.isOpenEmbedding
      have h3 := comap_cylinder_eq hY hd rfl hιo hιs hBe o
      rw [HomologicalOrientation.comap_comap, HomologicalOrientation.comap_comap] at h3 ⊢
      exact h3
    · intro o k₂ χ hχ hdis k' k
      -- the coordinates in the image of `N₂`
      have hO : ∀ (t : ℝ) (v : Euc d), c (t, .inr (χ v)) ∈ footCompl (cylinder c ψ) := by
        intro t v b q hq
        have h3 : ψ b q.2 = .inr (χ v) := congrArg (fun q : ℝ × (S₁ ⊕ S₂) ↦ q.2) (hc.injective hq)
        cases b
        · exact (hdis.ne_of_mem ⟨v, rfl⟩ ⟨q.2, rfl⟩ (Sum.inr_injective h3).symm).elim
        · exact (Sum.inl_ne_inr h3).elim
      let K : E → Y := fun p ↦ s₁ (c ((e p).1, .inr (χ (e p).2)))
      have hK : IsOpenEmbedding K := by
        refine Continuous.isOpenEmbedding_of_injective (E := E) (F := E) ?_ (fun p q hpq ↦ ?_) rfl
        · refine hY.continuousOn₁.comp_continuous ?_ fun p ↦ hO _ _
          exact hc.isOpenEmbedding.continuous.comp ((continuous_fst.comp e.continuous).prodMk
            (continuous_inr.comp (hχ.continuous.comp (continuous_snd.comp e.continuous))))
        · have h3 := hc.injective (hY.injOn₁ (hO _ _) (hO _ _) hpq)
          refine e.injective (Prod.ext (congrArg (fun q : ℝ × (S₁ ⊕ S₂) ↦ q.1) h3)
            (hχ.injective ?_))
          exact Sum.inr_injective (congrArg (fun q : ℝ × (S₁ ⊕ S₂) ↦ q.2) h3)
      obtain ⟨l, hl, hl1, hl2⟩ := exists_line_homeomorph
      have hle := isOpenEmbedding_conj e (hl.prodMap (IsOpenEmbedding.id (X := Euc d)))
      have hop : ∀ U : Set ℝ, IsOpen U → IsOpen {p : E | (e p).1 ∈ U} := fun U hU ↦
        hU.preimage (continuous_fst.comp e.continuous)
      have hne : ∀ U : Set ℝ, U.Nonempty → {p : E | (e p).1 ∈ U}.Nonempty := fun U ⟨t, ht⟩ ↦
        ⟨e.symm (t, 0), by rwa [mem_ofPred_eq, e.apply_symm_apply]⟩
      have h3 : o.comap k = o.comap (hK.comp hle) := by
        refine comap_eq_of_eqOn _ _ (hop (Ioo (-1) 0) isOpen_Ioo) (hne _ ⟨-1 / 2, by norm_num⟩)
          (fun p hp ↦ ?_) o
        have h4 := hce (e p).1 (.inr (χ (e p).2)) fun b ↦ by
          cases b
          · exact fun h ↦ hdis.ne_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩ (Sum.inr_injective h)
          · exact Sum.inr_ne_inl
        refine h4.trans ((endPoint_of_mem hψ hY (Real.exp_pos _) (hO _ _)).trans ?_)
        change _ = s₁ (c ((e (conj e _ p)).1, .inr (χ (e (conj e _ p)).2)))
        rw [apply_conj]
        change _ = s₁ (c (l (e p).1, .inr (χ (e p).2)))
        rw [hl1 _ hp]
      have h4 : (o.comap hK).comap hle = o.comap hK := by
        refine (comap_eq_of_eqOn hle .id (hop (Ioi 2) isOpen_Ioi) (hne _ ⟨3, by norm_num⟩)
          (fun p hp ↦ ?_) _).trans (HomologicalOrientation.comap_id _)
        refine e.injective ((apply_conj e _ p).trans (Prod.ext (hl2 _ hp) rfl))
      have h5 : (o.comap k₂).comap k' = o.comap hK := by
        rw [HomologicalOrientation.comap_comap]
        refine comap_eq_of_eqOn _ _ (hop (Iio (-5 / 2)) isOpen_Iio) (hne _ ⟨-3, by norm_num⟩)
          (fun p hp ↦ ?_) o
        refine congrArg s₁ (hμH (c ((e p).1, .inr (χ (e p).2))) ?_)
        rw [hc.height_apply]
        exact max_le (le_of_lt hp) (by norm_num)
      exact h3.trans (((o.comap_comap hK hle).symm.trans h4).trans h5.symm)
  · exact hY.hasFraming hB (hc.isClosed_image_gauge hψ) κ hκ (hasFraming_sum hf₁ hf₂)

end Band

end TopComb.FixedSetClosing
