module

public import TopComb.TransformationGroups.UnitaryKnotSpaces.Classification
public import TopComb.TransformationGroups.TwoOrbitExamples.LocalComparison
public import TopComb.EquivariantRetracts.StrataExtension.LinearSpheres

/-!
# Linear slices of the spaces of Gram families

Let `K` be `ℂ` or `ℍ`, `n = r + 2`, `E = ℝ ⊕ K`, and let `C ⊆ ℝ × E` be the cone of Gram matrices.
The linear space `E₁ × Kⁿ × Kⁿ` is a locally smooth `U_n(K)`-space
(`TopComb.UnitaryKnot.ModelSpace.isLocallySmooth`), with the orbit map to `E₁ × C`. If the space
`W(S)` of a family `S : X → C` is over a piece `T` of `X` equivalent to the linear space over a
piece of `E₁ × C`, then `W(S)` has linear slices over that piece
(`TopComb.UnitaryKnot.exists_isLinearSlice_of_equivalent`).

This is used for Exercise V.6 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 294, as in the proof of Theorem V.10.2 there (p. 285).
-/

@[expose] public section

noncomputable section

open Set Metric Function MulAction Topology TopologicalSpace Matrix

namespace TopComb

namespace UnitaryKnot

variable {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
  [UnitaryScalars K] {r : ℕ} {E₁ : Type}

variable (E₁ K r) in
/-- **The linear space `E₁ × (Kⁿ × Kⁿ)`**, with the trivial action of `U_n(K)` on `E₁`. -/
def ModelSpace : Type := E₁ × Pair K r

namespace ModelSpace

instance [NormedAddCommGroup E₁] : NormedAddCommGroup (ModelSpace K r E₁) :=
  inferInstanceAs (NormedAddCommGroup (E₁ × Pair K r))

instance [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] : NormedSpace ℝ (ModelSpace K r E₁) :=
  inferInstanceAs (NormedSpace ℝ (E₁ × Pair K r))

instance [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] :
    FiniteDimensional ℝ (ModelSpace K r E₁) :=
  inferInstanceAs (FiniteDimensional ℝ (E₁ × Pair K r))

instance [NormedAddCommGroup E₁] : DistribMulAction (Un K r) (ModelSpace K r E₁) where
  smul g p := (p.1, g • p.2)
  one_smul p := Prod.ext rfl (one_smul _ p.2)
  mul_smul g h p := Prod.ext rfl (mul_smul g h p.2)
  smul_zero g := Prod.ext rfl (Prod.ext (mulVec_zero g.1) (mulVec_zero g.1))
  smul_add g p q := Prod.ext rfl
    (Prod.ext (mulVec_add g.1 p.2.1 q.2.1) (mulVec_add g.1 p.2.2 q.2.2))

variable [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]

instance : ContinuousSMul (Un K r) (ModelSpace K r E₁) :=
  ⟨(continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.smul (continuous_snd.comp continuous_snd))⟩

instance : SMulCommClass (Un K r) ℝ (ModelSpace K r E₁) where
  smul_comm g t p := Prod.ext rfl (Prod.ext (mulVec_smul g.1 t p.2.1) (mulVec_smul g.1 t p.2.2))

/-- **`E₁ × (Kⁿ × Kⁿ)` is locally smooth**, as a finite-dimensional representation. -/
theorem isLocallySmooth [FiniteDimensional ℝ E₁] : IsLocallySmooth (Un K r) (ModelSpace K r E₁) :=
  isLocallySmooth_representation _ (isFiniteDimRealLieGroup_unitary K _)

end ModelSpace

/-! ### Change of the base -/

namespace GramSpace

variable (r) {X T : Type} [TopologicalSpace X] [TopologicalSpace T] (S : C(X, gramCone K))

/-- The map `W(S ∘ j) → W(S)` over `j : T → X`. -/
def baseMap (j : C(T, X)) (p : GramSpace r (S.comp j)) : GramSpace r S :=
  mk (j (Pullback.fst _ p)) (Pullback.snd _ p) (pairGram_snd p)

theorem isOpenEmbedding_baseMap {j : C(T, X)} (hj : IsOpenEmbedding j) :
    IsOpenEmbedding (baseMap r S j) := by
  refine ⟨.of_comp (continuous_mk (j.continuous.comp (Pullback.fst _).continuous)
      (Pullback.snd _).continuous _) continuous_subtype_val ?_, ?_⟩
  · exact (hj.isEmbedding.prodMap .id).comp .subtypeVal
  · have : range (baseMap r S j) = Pullback.fst _ ⁻¹' range j := by
      ext p
      refine ⟨fun ⟨q, hq⟩ => hq ▸ mem_range_self _, fun ⟨t, ht⟩ => ⟨mk t (Pullback.snd _ p) ?_, ?_⟩⟩
      · rw [pairGram_snd, ← ht]
        rfl
      · exact Pullback.ext ht rfl
    rw [this]
    exact hj.isOpen_range.preimage (Pullback.fst _).continuous

variable [NormedAddCommGroup E₁]

/-- The map `W(S₀) → E₁ × (Kⁿ × Kⁿ)` for `i : T → E₁ × C` and the family `S₀(t) = pr₂ i(t)`. -/
def modelMap (i : C(T, E₁ × gramCone K)) (p : GramSpace r (ContinuousMap.snd.comp i)) :
    ModelSpace K r E₁ :=
  ((i (Pullback.fst _ p)).1, Pullback.snd _ p)

theorem isOpenEmbedding_modelMap {i : C(T, E₁ × gramCone K)} (hi : IsOpenEmbedding i) :
    IsOpenEmbedding (modelMap r i) := by
  have hc : Continuous fun p : E₁ × Pair K r => (p.1, (⟨pairGram p.2, pairGram_mem _⟩ :
      gramCone K)) :=
    continuous_fst.prodMk ((continuous_pairGram.comp continuous_snd).subtype_mk _)
  have hm : Continuous (modelMap r i) :=
    (continuous_fst.comp (i.continuous.comp (Pullback.fst _).continuous)).prodMk
      (Pullback.snd _).continuous
  have hp (p : GramSpace r (ContinuousMap.snd.comp i)) :
      ((modelMap r i p).1, (⟨pairGram (modelMap r i p).2, pairGram_mem _⟩ : gramCone K)) =
        i (Pullback.fst _ p) :=
    Prod.ext rfl (Subtype.ext (pairGram_snd p))
  refine ⟨?_, ?_⟩
  · refine .of_comp hm (hc.prodMk continuous_snd) ?_
    have : (fun p : E₁ × Pair K r => ((p.1, (⟨pairGram p.2, pairGram_mem _⟩ : gramCone K)), p.2)) ∘
        modelMap r i = Prod.map i id ∘ Subtype.val :=
      funext fun p => Prod.ext (hp p) rfl
    exact this ▸ (hi.isEmbedding.prodMap .id).comp .subtypeVal
  · have : range (modelMap r i) =
        (fun p : E₁ × Pair K r => (p.1, (⟨pairGram p.2, pairGram_mem _⟩ : gramCone K))) ⁻¹'
          range i := by
      ext p
      refine ⟨fun ⟨q, hq⟩ => hq ▸ ⟨_, (hp q).symm⟩, fun ⟨t, ht⟩ => ⟨mk t p.2 ?_, ?_⟩⟩
      · exact congrArg (fun q : E₁ × gramCone K => (q.2 : ℝ × ESpace K)) ht.symm
      · exact Prod.ext (congrArg (fun q : E₁ × gramCone K => q.1) ht) rfl
    rw [this]
    exact hi.isOpen_range.preimage hc

end GramSpace

/-! ### Linear slices -/

section Slice

variable {X T : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace T]
  [T2Space T] {S : C(X, gramCone K)} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁]

/-- **Linear slices from an equivalence with the linear space.** Let `T` be open in `E₁ × C` by
`i` and open in `X` by `j`, and let the `U_n(K)`-spaces over `T` defined by `S ∘ j` and by `i` be
equivariantly homeomorphic. Then `W(S)` has a linear slice at each point over `j(T)`. -/
theorem exists_isLinearSlice_of_equivalent {i : C(T, E₁ × gramCone K)} (hi : IsOpenEmbedding i)
    {j : C(T, X)} (hj : IsOpenEmbedding j)
    (θ : EquivariantHomeomorph (Un K r) (GramSpace r (S.comp j))
      (GramSpace r (ContinuousMap.snd.comp i)))
    (p : GramSpace r S) (hp : Pullback.fst _ p ∈ range j) :
    ∃ F : Set (GramSpace r S), IsLinearSlice (Un K r) p F := by
  let f := GramSpace.baseMap r S j
  let f' := GramSpace.modelMap r i
  have hf : IsOpenEmbedding f := GramSpace.isOpenEmbedding_baseMap r S hj
  have hf' : IsOpenEmbedding f' := GramSpace.isOpenEmbedding_modelMap r hi
  obtain ⟨t, ht⟩ := hp
  let q : GramSpace r (S.comp j) := GramSpace.mk t (Pullback.snd _ p) (by
    rw [GramSpace.pairGram_snd, ← ht]
    rfl)
  have hq : f q = p := Pullback.ext ht rfl
  obtain ⟨F, hF⟩ := ModelSpace.isLocallySmooth (f' (θ q))
  obtain ⟨F', hF'F, hF'⟩ := hF.exists_subset_nhds (hf'.isOpen_range.mem_nhds (mem_range_self _))
  have h₁ := hF'.comap hf'.isEmbedding (fun g y => rfl) fun z hz => (hF'F hz).2
  have h₂ := h₁.map θ.symm.toHomeomorph.isOpenEmbedding fun g y => θ.symm.map_smul g y
  have h₃ := h₂.map hf fun g y => rfl
  have h₄ : f (θ.symm (θ q)) = p := by rw [θ.symm_apply_apply, hq]
  exact ⟨_, h₄ ▸ h₃⟩

omit [T2Space T] in
theorem isOpenEmbedding_codRestrict {Z : Type*} [TopologicalSpace Z] {φ : T → Z}
    (hφ : IsOpenEmbedding φ) {s : Set Z} (hs : ∀ t, φ t ∈ s) :
    IsOpenEmbedding fun t => (⟨φ t, hs t⟩ : s) := by
  refine ⟨.of_comp (hφ.continuous.subtype_mk _) continuous_subtype_val hφ.isEmbedding, ?_⟩
  have : range (fun t => (⟨φ t, hs t⟩ : s)) = Subtype.val ⁻¹' range φ := by
    ext z
    exact ⟨fun ⟨t, ht⟩ => ⟨t, congrArg Subtype.val ht⟩, fun ⟨t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩
  rw [this]
  exact hφ.isOpen_range.preimage continuous_subtype_val

/-- **Linear slices over interior points**: `W(S)` has linear slices over the points where
`|w| < r` and `X` is locally Euclidean. -/
theorem exists_isLinearSlice_interior {f : C(E₁ × (ℝ × ESpace K), X)} (hf : IsOpenEmbedding f)
    (hS : ∀ p, ‖(S (f p)).1.2‖ < (S (f p)).1.1)
    (p : GramSpace r S) (hp : Pullback.fst _ p ∈ range f) :
    ∃ F : Set (GramSpace r S), IsLinearSlice (Un K r) p F := by
  let φ : ℝ × ESpace K → ℝ × ESpace K := fun u => (Homeomorph.unitBall u : ℝ × ESpace K) + (2, 0)
  have hφ : IsOpenEmbedding φ := (Homeomorph.addRight ((2, 0) : ℝ × ESpace K)).isOpenEmbedding.comp
    (isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding)
  have hφC : ∀ u, ‖(φ u).2‖ < (φ u).1 := fun u => by
    have h1 : ‖(Homeomorph.unitBall u : ℝ × ESpace K)‖ < 1 :=
      mem_ball_zero_iff.1 (Homeomorph.unitBall u).2
    have h2 := (norm_snd_le _).trans_lt h1
    have h3 := (abs_lt.1 ((norm_fst_le _).trans_lt h1)).1
    change ‖(Homeomorph.unitBall u : ℝ × ESpace K).2 + 0‖ <
      (Homeomorph.unitBall u : ℝ × ESpace K).1 + 2
    rw [add_zero]
    linarith
  let i' : ℝ × ESpace K → gramCone K := fun u => ⟨φ u, (hφC u).le⟩
  have hi' : IsOpenEmbedding i' :=
    isOpenEmbedding_codRestrict hφ (s := gramCone K) fun u => (hφC u).le
  let i : C(E₁ × (ℝ × ESpace K), E₁ × gramCone K) :=
    ⟨Prod.map id i', (IsOpenEmbedding.id.prodMap hi').continuous⟩
  have hc : ContractibleSpace (E₁ × (ℝ × ESpace K)) := RealTopologicalVectorSpace.contractibleSpace
  let s := gramSpaceOver (r := r) (τ := fun _ => OrbitType.mk (stabTwo K r)) (S.comp f)
    fun x => (coneStructure_interior (hS x)).symm
  let s' := gramSpaceOver (r := r) (τ := fun _ => OrbitType.mk (stabTwo K r))
    (ContinuousMap.snd.comp i) fun x => (coneStructure_interior (hφC x.2)).symm
  obtain ⟨θ, -⟩ := (s.equivalent_productSpaceOver (isFiniteDimRealLieGroup_unitary K _)
    isClosed_stabTwo .of_metrizableSpace fun _ => rfl).trans
      (s'.equivalent_productSpaceOver (isFiniteDimRealLieGroup_unitary K _)
        isClosed_stabTwo .of_metrizableSpace fun _ => rfl).symm
  exact exists_isLinearSlice_of_equivalent (IsOpenEmbedding.id.prodMap hi') hf θ p hp

end Slice

end UnitaryKnot

end TopComb
