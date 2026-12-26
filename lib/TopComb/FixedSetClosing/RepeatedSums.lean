module

public import TopComb.FixedSetClosing.FixedManifolds
public import TopComb.FixedSetClosing.IteratedUnion
public import TopComb.TransformationGroups.InvolutionOrder.OddTheorem

@[expose] public section

/-!
# Manifolds bounded by the fixed sets of repeated connected sums

Let `T` be an involution of a homotopy sphere and `V` a framed connected manifold with a cylindrical
end over the fixed set of `T`. The fixed set of an `r`-fold connected sum of `T` is the end of a
framed connected manifold that contains `r` disjoint copies of `V`
(`TopComb.FixedSetClosing.exists_isPieceUnion_fixed`), which detect its cohomology in positive
degrees.
-/

noncomputable section

open Set Function Topology Manifold TauCeti Module

open scoped ContDiff Manifold

namespace TopComb.FixedSetClosing

open TopComb.SphereInvolution TopComb.HomotopySphereInvolution

variable {n d : ℕ} {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace V] [T2Space V] [ChartedSpace E V] [IsManifold 𝓘(ℝ, E) ∞ V] [ConnectedSpace V]
  {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']

/-- **Repeated connected sums.** For `r ≥ 1` there is an involution `C` that represents `r` times
the class of `A`, and whose fixed set is the end of a framed union of `r` copies of `V`. -/
theorem exists_isPieceUnion_fixed (h5 : 5 ≤ n) (hd0 : 0 < d) (hd : d < n)
    (A : HomotopySphereInvolution n d) [ChartedSpace (Euc d) {x | A.involution x = x}]
    [IsManifold (𝓡 d) ∞ {x | A.involution x = x}]
    (hA : IsSmoothlyEmbedded (Euc d) (𝓡 n) (Subtype.val : {x | A.involution x = x} → A.Carrier))
    {c_V : ℝ × {x | A.involution x = x} → V} {H_V : V → ℝ} (hc : IsCylinderEnd d E c_V H_V)
    (hf : haveI : IsManifold 𝓘(ℝ, E) 1 V := .of_le (n := ∞) (by simp)
      HasFraming 𝓘(ℝ, E) V W W') (e : E ≃L[ℝ] ℝ × Euc d)
    [AddCommGroup (Theta n d)]
    (hadd : ∀ A B C : HomotopySphereInvolution n d, A.IsConnectedSum B C →
      Theta.mk C = Theta.mk A + Theta.mk B) :
    ∃ χ : Euc d → {x | A.involution x = x}, IsOpenEmbedding χ ∧ ∀ r : ℕ, 1 ≤ r →
      ∃ (C : HomotopySphereInvolution n d) (_ : ChartedSpace (Euc d) {x | C.involution x = x})
        (_ : IsManifold (𝓡 d) ∞ {x | C.involution x = x}),
        IsSmoothlyEmbedded (Euc d) (𝓡 n) (Subtype.val : {x | C.involution x = x} → C.Carrier) ∧
        Theta.mk C = r • Theta.mk A ∧
        ∃ (P : Type) (_ : TopologicalSpace P) (_ : ChartedSpace E P) (_ : T2Space P)
          (_ : IsManifold 𝓘(ℝ, E) ∞ P) (c : ℝ × {x | C.involution x = x} → P) (H : P → ℝ)
          (κ : Type) (_ : Fintype κ) (ψ : Euc d → {x | C.involution x = x}) (u : κ → V → P),
          Fintype.card κ = r ∧ IsCylinderEnd d E c H ∧ IsOpenEmbedding ψ ∧
          IsPieceUnion e c_V χ c ψ u ∧
          haveI : IsManifold 𝓘(ℝ, E) 1 P := .of_le (n := ∞) (by simp)
          HasFraming 𝓘(ℝ, E) P W W' := by
  classical
  obtain ⟨x, hx⟩ := A.involution.exists_apply_eq
  obtain ⟨φ₀, hφ₀, -⟩ := SmoothInvolution.exists_isPositiveChart hd A.involution hx
  obtain ⟨ε₀, hε₀, hεφ, -, -⟩ := hφ₀.exists_fixed hd.le
  have hn : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
  obtain ⟨a, ha⟩ : ∃ a : Euc d, ‖a‖ = 1 := ⟨EuclideanSpace.single ⟨0, hd0⟩ 1, by simp⟩
  have hball : ∀ b : Euc d, A.involution.IsPositiveChart
      (φ₀ ∘ ballParam (fixedInclusion n d b) 1) := fun b ↦
    hφ₀.comp_ballParam hd.le (linInvolution_fixedInclusion b) one_pos
  let χ : Euc d → {x | A.involution x = x} := ε₀ ∘ ballParam a 1
  let φ : Euc d → {x | A.involution x = x} := ε₀ ∘ ballParam (-a) 1
  have hval : ∀ b w, ((ε₀ ∘ ballParam b 1) w : A.Carrier) =
      (φ₀ ∘ ballParam (fixedInclusion n d b) 1) (fixedInclusion n d w) := fun b w ↦ by
    rw [comp_apply, hεφ, comp_apply, ballParam_fixedInclusion hd.le]
  have hχ : IsOpenEmbedding χ := hε₀.comp (isOpenEmbedding_ballParam a)
  have hφ : IsOpenEmbedding φ := hε₀.comp (isOpenEmbedding_ballParam (-a))
  have hdis : Disjoint (range χ) (range φ) := disjoint_range_ballParam hε₀.injective ha.ge
  have hneg : fixedInclusion n d (-a) = -fixedInclusion n d a := (fixedInclusionL n d).map_neg a
  have hz : fixedInclusion n d 0 = 0 := (fixedInclusionL n d).map_zero
  have hdisN : Disjoint (range (φ₀ ∘ ballParam (fixedInclusion n d a) 1))
      (range (φ₀ ∘ ballParam (fixedInclusion n d (-a)) 1)) := by
    rw [hneg]
    exact disjoint_range_ballParam hφ₀.injective ((norm_fixedInclusion hd.le a).trans ha).ge
  refine ⟨χ, hχ, fun r hr ↦ ?_⟩
  suffices h : ∃ (C : HomotopySphereInvolution n d)
      (_ : ChartedSpace (Euc d) {x | C.involution x = x})
      (_ : IsManifold (𝓡 d) ∞ {x | C.involution x = x}),
      IsSmoothlyEmbedded (Euc d) (𝓡 n) (Subtype.val : {x | C.involution x = x} → C.Carrier) ∧
      Theta.mk C = r • Theta.mk A ∧
      ∃ (P : Type) (_ : TopologicalSpace P) (_ : ChartedSpace E P) (_ : T2Space P)
        (_ : IsManifold 𝓘(ℝ, E) ∞ P) (c : ℝ × {x | C.involution x = x} → P) (H : P → ℝ)
        (κ : Type) (_ : Fintype κ) (ψ : Euc d → {x | C.involution x = x}) (u : κ → V → P)
        (Ψ : Euc n → C.Carrier), C.involution.IsPositiveChart Ψ ∧
        (∀ w, (ψ w : C.Carrier) = Ψ (fixedInclusion n d w)) ∧
        Fintype.card κ = r ∧ IsCylinderEnd d E c H ∧ IsOpenEmbedding ψ ∧
        IsPieceUnion e c_V χ c ψ u ∧
        haveI : IsManifold 𝓘(ℝ, E) 1 P := .of_le (n := ∞) (by simp)
        HasFraming 𝓘(ℝ, E) P W W' by
    obtain ⟨C, i1, i2, h1, h2, P, i3, i4, i5, i6, c, H, κ, i7, ψ, u, Ψ, -, -, h3⟩ := h
    exact ⟨C, i1, i2, h1, h2, P, i3, i4, i5, i6, c, H, κ, i7, ψ, u, h3⟩
  induction r, hr using Nat.le_induction with
  | base =>
    exact ⟨A, _, inferInstance, hA, (one_nsmul _).symm, V, _, _, inferInstance, inferInstance, c_V,
      H_V, Unit, inferInstance, χ, fun _ ↦ id, _, hball a, hval a, rfl, hc, hχ, isPieceUnion_self,
      hf⟩
  | succ r _ ih =>
    obtain ⟨C, _, _, hC, hCA, P, _, _, _, _, c, H, κ, _, ψ, u, Ψ, hΨ, hψΨ, hκ, hcP, hψ,
      hP, hfP⟩ := ih
    obtain ⟨C', j₁, j₂, hS⟩ := HomotopySphereInvolution.exists_isSumAlong h5 hd0.ne' hd.le C A hΨ
      (hball (-a))
    obtain ⟨_, _, hC'⟩ := exists_fixedStructure_involution C'.involution
    obtain ⟨e₁, e₂, l₁, l₂, he₁, he₂, hl₂, hG⟩ :=
      exists_isSumGluing_fixed hC hA hC' hd0.ne' hd.le hS
    obtain rfl : e₁ = ψ := funext fun w ↦ Subtype.ext ((he₁ w).trans (hψΨ w).symm)
    obtain rfl : e₂ = φ := funext fun w ↦ Subtype.ext ((he₂ w).trans (hval (-a) w).symm)
    have := hP.connected
    obtain ⟨Y, _, _, _, _, c', H', u₁, u₂, hc', hY, hfY⟩ := exists_isBandSum hcP hc hG e hd0 hfP hf
    have hne : ∀ w, χ w ≠ φ 0 := fun w h ↦
      disjoint_left.1 hdis (mem_range_self w) (h ▸ mem_range_self 0)
    have hchi : IsOpenEmbedding (l₂ ∘ χ) := by
      have h1 : IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ χ :=
        isLocalDiffeomorph_of_isPositiveChart hA hd.le (hball a) (hval a)
      have h2 : IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ (l₂ ∘ χ) := fun w ↦
        (h1 w).comp (hg := hG.isLocalDiffeomorphAt₂ _ (hne w))
      exact h2.isLocalHomeomorph.isOpenEmbedding_of_injective fun v w h ↦
        hχ.injective (hG.injOn₂ (hne v) (hne w) h)
    refine ⟨C', _, inferInstance, hC', ?_, Y, _, _, inferInstance, inferInstance, c', H', Option κ,
      inferInstance, l₂ ∘ χ, _, j₂ ∘ φ₀ ∘ ballParam (fixedInclusion n d a) 1,
      (hball a).comp_embedding hS.emb₂ fun v h ↦ ?_, fun w ↦ ?_, ?_, hc', hchi,
      hP.step hY hcP hc hψ hχ hφ hdis fun o h₁ h₂ ↦ comap_endChart_ballParam hc hε₀ a (-a) o h₁ h₂,
      hfY⟩
    · rw [hadd _ _ _ hS.isConnectedSum, hCA, succ_nsmul]
    · exact disjoint_left.1 hdisN (mem_range_self v) (h ▸ mem_range_self 0)
    · exact (hl₂ _ (hne w)).trans (congrArg j₂ (hval a w))
    · rw [Fintype.card_option, hκ]

end TopComb.FixedSetClosing
