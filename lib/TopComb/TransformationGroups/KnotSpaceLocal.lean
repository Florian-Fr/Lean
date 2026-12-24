module

public import TopComb.TransformationGroups.KnotSpaceAmenable
public import TopComb.TransformationGroups.LocallySmoothDifferentiable
public import TopComb.TransformationGroups.LocallySmoothTube

/-!
# Local smoothness of spaces of Gram matrices

The linear `O(n)`-space `E₁ × (ℝⁿ × ℝⁿ)`, trivial on `E₁`, is the space of the family of Gram
matrices `(v, q) ↦ q` over `E₁ × C`, `C` the cone of positive semidefinite forms on `ℝ²`. The
`O(n)`-space `W(S)` over `X` has a linear slice at every point over the image of an open embedding
`j : T → X`, `T` open in `E₁ × C`, that preserves the strata, when the angles of `S ∘ j` and of the
linear family are homotopic, or homotopic up to inversion
(`TopComb.exists_isLinearSlice_gramSpace`). This is the local part of Theorem V.10.2 of G. E.
Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 285.
-/

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace MulAction Matrix

open scoped Manifold ContDiff

namespace TopComb

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-! ### The linear model -/

/-- **The linear model** `E₁ × (ℝⁿ × ℝⁿ)`, `O(n)` acting trivially on `E₁`. -/
def ModelSpace (E₁ : Type) (n : ℕ) : Type := E₁ × FramePair n

namespace ModelSpace

variable {E₁ : Type} {n : ℕ}

instance : MulAction (orthogonalGroup (Fin n) ℝ) (ModelSpace E₁ n) where
  smul g p := (p.1, g • p.2)
  one_smul p := Prod.ext rfl (one_smul _ p.2)
  mul_smul g h p := Prod.ext rfl (mul_smul g h p.2)

theorem smul_def (g : orthogonalGroup (Fin n) ℝ) (p : ModelSpace E₁ n) :
    g • p = (p.1, g • p.2) :=
  rfl

variable [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]

instance : NormedAddCommGroup (ModelSpace E₁ n) :=
  inferInstanceAs (NormedAddCommGroup (E₁ × FramePair n))

instance : NormedSpace ℝ (ModelSpace E₁ n) :=
  inferInstanceAs (NormedSpace ℝ (E₁ × FramePair n))

instance : ContinuousSMul (orthogonalGroup (Fin n) ℝ) (ModelSpace E₁ n) :=
  ⟨(continuous_fst.comp continuous_snd).prodMk
    (continuous_smul.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩

variable [FiniteDimensional ℝ E₁]

instance : FiniteDimensional ℝ (ModelSpace E₁ n) :=
  inferInstanceAs (FiniteDimensional ℝ (E₁ × FramePair n))

/-- **The linear model is locally smooth.** -/
theorem isLocallySmooth : IsLocallySmooth (orthogonalGroup (Fin n) ℝ) (ModelSpace E₁ n) := by
  obtain ⟨-, d, cs, hL⟩ := isFiniteDimRealLieGroup_orthogonalGroup n
  let _ := cs
  have : LieGroup (𝓡 d) ∞ (orthogonalGroup (Fin n) ℝ) := hL
  have h₁ : ContMDiff ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      fun p : orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) => p.1 • p.2 :=
    ((contMDiff_orthogonalOp (𝓡 d) (MonoidHom.id _) continuous_id).comp contMDiff_fst).clm_apply
      contMDiff_snd
  have h₂ : ContMDiff 𝓘(ℝ, E₁ × FramePair n) 𝓘(ℝ, E₁) ∞ (Prod.fst : E₁ × FramePair n → E₁) :=
    contDiff_fst.contMDiff
  have h₃ : ContMDiff 𝓘(ℝ, E₁ × FramePair n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun p => p.2.1 : E₁ × FramePair n → EuclideanSpace ℝ (Fin n)) :=
    (contDiff_fst.comp contDiff_snd).contMDiff
  have h₄ : ContMDiff 𝓘(ℝ, E₁ × FramePair n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun p => p.2.2 : E₁ × FramePair n → EuclideanSpace ℝ (Fin n)) :=
    (contDiff_snd.comp contDiff_snd).contMDiff
  have : ContMDiffSMul (𝓡 d) 𝓘(ℝ, ModelSpace E₁ n) ∞ (orthogonalGroup (Fin n) ℝ)
      (ModelSpace E₁ n) :=
    ⟨(h₂.comp contMDiff_snd).prodMk_space
      ((h₁.comp (contMDiff_fst.prodMk (h₃.comp contMDiff_snd))).prodMk_space
        (h₁.comp (contMDiff_fst.prodMk (h₄.comp contMDiff_snd))))⟩
  exact isLocallySmooth_of_contMDiffSMul (𝓡 d) 𝓘(ℝ, ModelSpace E₁ n) _ _

end ModelSpace

/-! ### Change of the base -/

namespace GramSpace

variable {n : ℕ} (hn : 2 ≤ n) {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  (S : C(X, gramCone))

/-- The map `W(S ∘ j) → W(S)` over `j : T → X`. -/
def baseMap (j : C(T, X)) (p : GramSpace hn (S.comp j)) : GramSpace hn S :=
  mk (j (Pullback.fst _ p)) (Pullback.snd _ p) (pairGram_snd p)

theorem isOpenEmbedding_baseMap {j : C(T, X)} (hj : IsOpenEmbedding j) :
    IsOpenEmbedding (baseMap hn S j) := by
  refine ⟨.of_comp (continuous_mk (j.continuous.comp (Pullback.fst _).continuous)
      (Pullback.snd _).continuous _) continuous_subtype_val ?_, ?_⟩
  · exact (hj.isEmbedding.prodMap .id).comp .subtypeVal
  · have : range (baseMap hn S j) = Pullback.fst _ ⁻¹' range j := by
      ext p
      refine ⟨fun ⟨q, hq⟩ => hq ▸ mem_range_self _, fun ⟨t, ht⟩ => ⟨mk t (Pullback.snd _ p) ?_, ?_⟩⟩
      · rw [pairGram_snd, ← ht]
        rfl
      · exact Pullback.ext ht rfl
    rw [this]
    exact hj.isOpen_range.preimage (Pullback.fst _).continuous

variable {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]

/-- The map `W(S₀) → E₁ × (ℝⁿ × ℝⁿ)` for `i : T → E₁ × C` and the family `S₀(t) = pr₂ i(t)`. -/
def modelMap (i : C(T, E₁ × gramCone)) (p : GramSpace hn (ContinuousMap.snd.comp i)) :
    ModelSpace E₁ n :=
  ((i (Pullback.fst _ p)).1, Pullback.snd _ p)

omit [NormedSpace ℝ E₁] in
theorem isOpenEmbedding_modelMap {i : C(T, E₁ × gramCone)} (hi : IsOpenEmbedding i) :
    IsOpenEmbedding (modelMap hn i) := by
  have hc : Continuous fun p : E₁ × FramePair n => (p.1, (⟨pairGram p.2, pairGram_mem _⟩ :
      gramCone)) :=
    continuous_fst.prodMk ((continuous_pairGram.comp continuous_snd).subtype_mk _)
  have hm : Continuous (modelMap hn i) :=
    (continuous_fst.comp (i.continuous.comp (Pullback.fst _).continuous)).prodMk
      (Pullback.snd _).continuous
  have hp (p : GramSpace hn (ContinuousMap.snd.comp i)) :
      ((modelMap hn i p).1, (⟨pairGram (modelMap hn i p).2, pairGram_mem _⟩ : gramCone)) =
        i (Pullback.fst _ p) :=
    Prod.ext rfl (Subtype.ext (pairGram_snd p))
  refine ⟨?_, ?_⟩
  · refine .of_comp hm (hc.prodMk continuous_snd) ?_
    have : (fun p : E₁ × FramePair n => ((p.1, (⟨pairGram p.2, pairGram_mem _⟩ : gramCone)), p.2)) ∘
        modelMap hn i = Prod.map i id ∘ Subtype.val :=
      funext fun p => Prod.ext (hp p) rfl
    exact this ▸ (hi.isEmbedding.prodMap .id).comp .subtypeVal
  · have : range (modelMap hn i) =
        (fun p : E₁ × FramePair n => (p.1, (⟨pairGram p.2, pairGram_mem _⟩ : gramCone))) ⁻¹'
          range i := by
      ext p
      refine ⟨fun ⟨q, hq⟩ => hq ▸ ⟨_, (hp q).symm⟩, fun ⟨t, ht⟩ => ⟨mk t p.2 ?_, ?_⟩⟩
      · exact congrArg (fun q : E₁ × gramCone => (q.2 : ℝ × ℂ)) ht.symm
      · exact Prod.ext (congrArg (fun q : E₁ × gramCone => q.1) ht) rfl
    rw [this]
    exact hi.isOpen_range.preimage hc

end GramSpace

/-! ### Linear slices -/

section Slice

variable {n : ℕ} (hn : 2 ≤ n) {X T : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace T]
  [MetrizableSpace T] {S : C(X, gramCone)} {B A : Set X} {B' A' : Set T}
  {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]

omit [MetrizableSpace T] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] in
/-- The strata of `T ⊆ E₁ × C`. -/
theorem isGramFamily_model {i : C(T, E₁ × gramCone)} (hA' : ∀ t, t ∈ A' ↔ (i t).2.1 = 0)
    (hB' : ∀ t, t ∈ B' ↔ ‖(i t).2.1.2‖ = (i t).2.1.1) :
    IsGramFamily B' A' (ContinuousMap.snd.comp i) where
  zero t ht := congrArg Prod.fst ((hA' t).1 ht)
  pos t ht := by
    refine lt_of_le_of_ne ((norm_nonneg _).trans (i t).2.2) fun h => ht ((hA' t).2 ?_)
    have h₁ : ‖(i t).2.1.2‖ ≤ 0 := (i t).2.2.trans h.ge
    exact Prod.ext h.symm (norm_le_zero_iff.1 h₁)
  boundary t ht := (hB' t).1 ht
  interior t ht := lt_of_le_of_ne (i t).2.2 fun h => ht ((hB' t).2 h)

omit [T2Space X] [MetrizableSpace T] in
/-- **Families pulled back along maps preserving the strata.** -/
theorem IsGramFamily.comap (h : IsGramFamily B A S) (j : C(T, X)) (hA : ∀ t, t ∈ A' ↔ j t ∈ A)
    (hB : ∀ t, t ∈ B' ↔ j t ∈ B) : IsGramFamily B' A' (S.comp j) where
  zero t ht := h.zero _ ((hA t).1 ht)
  pos t ht := h.pos _ fun h' => ht ((hA t).2 h')
  boundary t ht := h.boundary _ ((hB t).1 ht)
  interior t ht := h.interior _ fun h' => ht ((hB t).2 h')

/-- **Linear slices of `W(S)`.** Let `T` be open in `E₁ × C` by `i`, and `j : T → X` an open
embedding carrying the strata of `E₁ × C` to those of `X`. If the angle of `S ∘ j` is homotopic
to the angle of the linear family, or to its inverse, then `W(S)` has a linear slice at each point
over `j(T)`. -/
theorem exists_isLinearSlice_gramSpace {i : C(T, E₁ × gramCone)} (hi : IsOpenEmbedding i)
    {j : C(T, X)} (hj : IsOpenEmbedding j) (hBc : IsClosed B') (hAc : IsClosed A') (hAB : A' ⊆ B')
    (h : IsGramFamily B' A' (S.comp j)) (h₀ : IsGramFamily B' A' (ContinuousMap.snd.comp i))
    (hh : (gramAngle h).Homotopic (gramAngle h₀) ∨ (gramAngle h).Homotopic (gramAngle h₀)⁻¹)
    (p : GramSpace hn S) (hp : Pullback.fst _ p ∈ range j) :
    ∃ F : Set (GramSpace hn S), IsLinearSlice (orthogonalGroup (Fin n) ℝ) p F := by
  obtain ⟨θ, -⟩ := gramSpaceOver_equivalent_of_homotopic hn hBc hAc hAB h₀ h hh
  let f := GramSpace.baseMap hn S j
  let f' := GramSpace.modelMap hn i
  have hf : IsOpenEmbedding f := GramSpace.isOpenEmbedding_baseMap hn S hj
  have hf' : IsOpenEmbedding f' := GramSpace.isOpenEmbedding_modelMap hn hi
  obtain ⟨t, ht⟩ := hp
  let q : GramSpace hn (S.comp j) := GramSpace.mk t (Pullback.snd _ p) (by
    rw [GramSpace.pairGram_snd, ← ht]
    rfl)
  have hq : f q = p := Pullback.ext ht rfl
  have : T2Space (GramSpace hn S) := inferInstanceAs (T2Space (Subtype _))
  have : T2Space (GramSpace hn (S.comp j)) := inferInstanceAs (T2Space (Subtype _))
  have : T2Space (GramSpace hn (ContinuousMap.snd.comp i)) := inferInstanceAs (T2Space (Subtype _))
  obtain ⟨F, hF⟩ := ModelSpace.isLocallySmooth (f' (θ.symm q))
  obtain ⟨F', hF'F, hF'⟩ := hF.exists_subset_nhds (hf'.isOpen_range.mem_nhds (mem_range_self _))
  have h₁ := hF'.comap hf'.isEmbedding (fun g y => rfl) fun z hz => (hF'F hz).2
  have h₂ := h₁.map θ.toHomeomorph.isOpenEmbedding fun g y => θ.map_smul g y
  have h₃ := h₂.map hf fun g y => rfl
  have h₄ : f (θ (θ.symm q)) = p := by rw [θ.apply_symm_apply, hq]
  exact ⟨_, h₄ ▸ h₃⟩

end Slice

end TopComb
