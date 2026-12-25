module

public import TopComb.Index.OrbitDegreeCompact.GenericIsotropy
public import TopComb.Index.OrbitDegreeCompact.ModelRestriction
public import TopComb.Index.OrbitDegree.CoefficientTransport
public import TopComb.Index.OrbitDegree.TypeSum
public import TopComb.TransformationGroups.LocallySmoothRestrict

/-!
# The coefficients for the action of the Weyl group

Let a compact Lie group `G` act locally smoothly on `M` and by linear isometries on `V`, and let `H`
be a closed subgroup with finite Weyl group. A normal model for a closed subgroup `K` which contains
`H`, with `M^K` connected, gives a normal model for the action of `W(H)` on `M^H` at each point `x`
near which the generic isotropy group is `K`, if the dimensions at `x` are equal. The coefficients
of the two models agree up to a sign.

* `TopComb.OrbitDegreeCompact.exists_linearTube_of_mem`: charts for `K` at the points of `M^K`;
* `TopComb.OrbitDegreeCompact.exists_translate`: translation of a chart;
* `TopComb.OrbitDegreeCompact.exists_weyl_model`: the model for the action of the Weyl group.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace Filter

namespace TopComb.OrbitDegreeCompact

open OrbitDegree

section Charts

variable {G M T : Type*} [Group G] [TopologicalSpace M] [MulAction G M] [NormedAddCommGroup T]
  [InnerProductSpace ℝ T] {K : Subgroup G} {a : M}

theorem mem_fix_iff_smul (τ : LinearTube M T K a) {t : T} :
    t ∈ τ.fix ↔ ∀ k ∈ K, k • τ.e t = τ.e t := by
  rw [LinearTube.mem_fix]
  constructor
  · intro h k hk
    rw [← τ.apply_smul ⟨k, hk⟩, h]
  · intro h k
    apply τ.isOpenEmbedding.injective
    rw [τ.apply_smul]
    exact h k k.2

/-- **Translation of a chart.** A linear chart for the isotropy group of `a` gives one for the
isotropy group of `g a`, with the same coordinate space. -/
theorem exists_translate [ContinuousConstSMul G M] (τ : LinearTube M T (stabilizer G a) a)
    (hτ : τ.IsTube) (g : G) : ∃ τ' : LinearTube M T (stabilizer G (g • a)) (g • a),
      τ'.IsTube ∧ (∀ t, τ'.e t = g • τ.e t) ∧ ∀ t, t ∈ τ'.fix ↔ t ∈ τ.fix := by
  have hmem {k : G} : k ∈ stabilizer G (g • a) ↔ g⁻¹ * k * g ∈ stabilizer G a := by
    rw [mem_stabilizer_iff, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]
  let τ' : LinearTube M T (stabilizer G (g • a)) (g • a) :=
    linearTubeOfEmbedding ⟨fun t => g • τ.e t, τ.e.continuous.const_smul g⟩
      ((Homeomorph.smul g).isOpenEmbedding.comp τ.isOpenEmbedding)
      (congrArg (g • ·) τ.apply_zero) fun k => ⟨τ.rep ⟨_, hmem.mp k.2⟩, fun t => by
        change g • τ.e (τ.rep _ t) = (k : G) • g • τ.e t
        rw [τ.apply_smul, smul_smul, smul_smul]
        congr 1
        group⟩
  have he (t) : τ'.e t = g • τ.e t := rfl
  refine ⟨τ', fun k t t' h => ?_, he, fun t => ?_⟩
  · rw [hmem]
    refine hτ _ t t' ?_
    rw [he, he] at h
    rw [mul_smul, mul_smul, h, inv_smul_smul]
  · rw [mem_fix_iff_smul, mem_fix_iff_smul]
    constructor
    · intro h k hk
      have h₁ := h (g * k * g⁻¹) (hmem.mpr (by simpa [mul_assoc] using hk))
      rw [he, smul_smul, inv_mul_cancel_right, mul_smul] at h₁
      exact smul_left_cancel g h₁
    · intro h k hk
      have h₁ := h _ (hmem.mp hk)
      rw [he]
      nth_rw 2 [← h₁]
      rw [smul_smul, smul_smul]
      congr 1
      group

/-- **Charts for a closed subgroup.** For a locally smooth action of a compact Lie group and a
closed subgroup `K` there is a linear chart for `K` at each point of `M^K`. -/
theorem exists_linearTube_of_mem [TopologicalSpace G] [CompactSpace G] [T2Space M]
    [ContinuousSMul G M] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsLocallySmooth G M) (hK : IsClosed (K : Set G)) {x : M} (hx : ∀ k ∈ K, k • x = x) :
    ∃ (T : Type) (_ : NormedAddCommGroup T) (_ : InnerProductSpace ℝ T)
      (_ : FiniteDimensional ℝ T), Nonempty (LinearTube M T K x) := by
  have := hG.isTopologicalGroup
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  obtain ⟨S, hS⟩ := hM.subgroup hG K hK x
  obtain ⟨m, ρ, e, -, he, h0⟩ := hS.exists_zero
  have hst (k : K) : k ∈ stabilizer K x := hx k k.2
  have hSo : IsOpen S := by
    convert hS.isSlice.isOpen_smul isOpen_univ using 1
    ext y
    constructor
    · exact fun hy => ⟨1, mem_univ _, y, hy, one_smul _ _⟩
    · rintro ⟨k, -, y, hy, rfl⟩
      have h := he ⟨k, hst k⟩ (e ⟨y, hy⟩)
      rw [e.symm_apply_apply] at h
      change (k : K) • y ∈ S
      have h' : ((e.symm _ : S) : M) = k • y := h
      rw [← h']
      exact Subtype.coe_prop _
  exact ⟨EuclideanSpace ℝ (Fin m), inferInstance, inferInstance, inferInstance,
    ⟨linearTubeOfEmbedding ⟨fun v => (e.symm v : M), by fun_prop⟩
      (hSo.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding) (by
        change (e.symm 0 : M) = x
        rw [← h0, e.symm_apply_apply]) fun k => ⟨orthogonalIsometryHom ρ ⟨k, hst k⟩, he _⟩⟩⟩

end Charts

section Model

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {M V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M]
  [ContinuousSMul G M] (hM : IsLocallySmooth G M)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {H : Subgroup G}

include hG hM

/-- **The model for the action of the Weyl group.** Let `χ` be a linear tube for the action of
`W(H)` on `M^H` at `x`, with the isotropy group `L`, where the dimensions are equal. Let `w` be a
point of the chart in the fixed directions such that all points near `w` which are fixed by the
preimage of `L` in `N(H)` have the isotropy group `K`. If `M^K` is connected, a normal model `D` for
`K` gives a normal model `D'` in the chart `χ`. The coefficient of `D'` in the degree data of `M^H`
is the coefficient of `D`, up to a sign. -/
theorem exists_weyl_model [ContinuousConstSMul (NormalizerQuotient H) (fixedSubMulAction H M)]
    {T S : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {x : fixedSubMulAction H M} {L : Subgroup (NormalizerQuotient H)}
    (χ : LinearTube (fixedSubMulAction H M) T L x)
    (hχ : χ.IsTube)
    (hdim : finrank ℝ χ.fix + 1 = finrank ℝ (fixedVec (weylIsometry H ρ) L))
    {K : Subgroup G} (hKc : IsClosed (K : Set G)) (hHK : H ≤ K)
    (hK : IsPreconnected (fixedSubMulAction K M : Set M)) {b : M} {τ : LinearTube M S K b}
    (D : NormalModel τ ρ) (w : χ.fix) (hw : stabilizer G (χ.e w : M) = K)
    (hwn : ∀ᶠ z in 𝓝 (χ.e w : M), z ∈ fixedSubMulAction (weylPreimage H L) M →
      stabilizer G z = K)
    (hg : ∀ h ∈ H, (1 : G)⁻¹ * h * 1 ∈ K)
    (hγ : ∀ γ ∈ (⊥ : Subgroup (NormalizerQuotient H)),
      (1 : NormalizerQuotient H)⁻¹ * γ * 1 ∈ L) :
    ∃ (D' : NormalModel χ (weylIsometry H ρ)) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      ∀ r : FixedRow ρ M H,
        (weylRow r mem_weylPreimage_bot).coeff D' hγ = ε * r.coeff D hg := by
  let z : fixedSubMulAction H M := χ.e w
  have hzK : ∀ k ∈ K, k • (z : M) = z := fun k hk => by
    rw [← hw] at hk
    exact hk
  -- the preimage of the isotropy group in `N(H)`
  have hLK (n : Subgroup.normalizer (H : Set G)) :
      ((n : NormalizerQuotient H) ∈ L) ↔ (n : G) ∈ K := by
    constructor
    · intro hn
      rw [← hw]
      exact congrArg Subtype.val ((mem_fix_iff_smul χ).mp w.2 _ hn)
    · intro hn
      exact hχ _ (w : T) w (Subtype.ext (hzK n hn))
  -- a normal model for `K` at `z`
  obtain ⟨T₁, _, _, _, ⟨τ₁⟩⟩ := exists_linearTube_of_mem hG hM hKc hzK
  obtain ⟨D₁, ε₁, hε₁, h₁⟩ := exists_normalModel_of_isConnected hK
    (fun y hy => exists_linearTube_of_mem hG hM hKc hy) D τ₁
  -- the restriction of the chart to the points fixed by `H`
  have hmem (t : T₁) : t ∈ τ₁.fixAt H 1 ↔ ∀ h ∈ H, h • τ₁.e t = τ₁.e t := by
    rw [← τ₁.smul_e_mem_iff hg t, one_smul]
  let e₂ : τ₁.fixAt H 1 → fixedSubMulAction H M := fun t => ⟨τ₁.e t, (hmem t).mp t.2⟩
  have he₂ : IsOpenEmbedding e₂ := by
    convert τ₁.isOpenEmbedding_fixAt hg using 2 with t
    exact Subtype.ext (one_smul G _).symm
  let χ₂ : LinearTube (fixedSubMulAction H M) (τ₁.fixAt H 1) L (χ.e w) :=
    linearTubeOfEmbedding ⟨e₂, he₂.continuous⟩ he₂ (Subtype.ext τ₁.apply_zero) fun γ => by
      obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective γ.1
      have hnK : (n : G) ∈ K := (hLK n).mp (hn ▸ γ.2)
      have hp (t : T₁) : t ∈ τ₁.fixAt H 1 ↔ τ₁.rep ⟨n, hnK⟩ t ∈ τ₁.fixAt H 1 := by
        rw [hmem, hmem, τ₁.apply_smul]
        change τ₁.e t ∈ fixedSubMulAction H M ↔ (n : G) • τ₁.e t ∈ fixedSubMulAction H M
        have hn' := Subgroup.mem_normalizer_iff.mp n.2
        constructor
        · intro h k hk
          have h₂ := h ((n : G)⁻¹ * k * n) ((hn' _).mpr (by simpa [mul_assoc] using hk))
          rw [mul_assoc, mul_smul, inv_smul_eq_iff, mul_smul] at h₂
          exact h₂
        · intro h k hk
          have h₂ := h (n * k * (n : G)⁻¹) ((hn' _).mp hk)
          rw [smul_smul, inv_mul_cancel_right, mul_smul] at h₂
          exact smul_left_cancel _ h₂
      refine ⟨isoSub (τ₁.rep ⟨n, hnK⟩).toLinearIsometry _ _ hp
        fun b _ => (τ₁.rep ⟨n, hnK⟩).surjective b, fun t => Subtype.ext ?_⟩
      rw [← hn]
      exact τ₁.apply_smul ⟨n, hnK⟩ t
  have hχ₂ (t) : ((χ₂.e t : fixedSubMulAction H M) : M) = τ₁.e t := rfl
  -- the two groups fix the same directions
  have hfix (t : τ₁.fixAt H 1) : t ∈ χ₂.fix ↔ (t : T₁) ∈ τ₁.fix := by
    constructor
    · intro ht
      have hc : Tendsto (fun s : ℝ => τ₁.e (s • (t : T₁))) (𝓝 0) (𝓝 (z : M)) := by
        have h : Continuous fun s : ℝ => τ₁.e (s • (t : T₁)) := by fun_prop
        have h₂ := h.tendsto 0
        rwa [zero_smul, τ₁.apply_zero] at h₂
      obtain ⟨δ, hδ₁, hδ₂⟩ := ((hc.eventually hwn).filter_mono nhdsWithin_le_nhds
        |>.and (self_mem_nhdsWithin (s := Ioi 0))).exists
      have h₂ : τ₁.e (δ • (t : T₁)) ∈ fixedSubMulAction (weylPreimage H L) M := by
        intro g hg'
        obtain ⟨hn, hgL⟩ := SubgroupSpace.mem_weylPreimage_iff.mp hg'
        exact congrArg Subtype.val
          ((mem_fix_iff_smul χ₂).mp (χ₂.fix.smul_mem δ ht) _ hgL)
      have h₃ : δ • (t : T₁) ∈ τ₁.fix := by
        rw [mem_fix_iff_smul]
        intro k hk
        rw [← hδ₁ h₂] at hk
        exact hk
      have h₄ := τ₁.fix.smul_mem δ⁻¹ h₃
      rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hδ₂), one_smul] at h₄
    · intro ht
      rw [mem_fix_iff_smul] at ht ⊢
      intro γ hγ'
      obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective γ
      exact Subtype.ext (ht n ((hLK n).mp hγ'))
  have hfixH (t : T₁) (ht : t ∈ τ₁.fix) : t ∈ τ₁.fixAt H 1 :=
    (hmem t).mpr fun h hh => (mem_fix_iff_smul τ₁).mp ht h (hHK hh)
  have hd₁ : finrank ℝ χ₂.fix = finrank ℝ τ₁.fix :=
    (isoSub (τ₁.fixAt H 1).subtypeₗᵢ χ₂.fix τ₁.fix hfix
      fun b hb => ⟨⟨b, hfixH b hb⟩, rfl⟩).toLinearEquiv.finrank_eq
  have hd₂ : finrank ℝ χ₂.fix = finrank ℝ χ.fix :=
    finrank_eq_of_isOpenEmbedding_of_eq χ₂.isOpenEmbedding_fix (χ.shift w).isOpenEmbedding_fix
      (u := 0) (v := 0) (Subtype.ext (χ₂.apply_zero.trans (χ.shift w).apply_zero.symm))
  -- the two groups fix the same vectors
  have hvec : fixedVec ρ K = fixedVec ρ (weylPreimage H L) := by
    refine Submodule.eq_of_le_of_finrank_eq (fun v hv g hg' => ?_) ?_
    · obtain ⟨hn, hgL⟩ := SubgroupSpace.mem_weylPreimage_iff.mp hg'
      exact hv g ((hLK ⟨g, hn⟩).mp hgL)
    · have h₂ := D₁.A.toLinearEquiv.finrank_eq
      rw [Module.finrank_prod, finrank_self] at h₂
      rw [← (weylVec ρ (K := weylPreimage H L) fun _ => Iff.rfl).toLinearEquiv.finrank_eq, ← hdim,
        ← h₂, ← hd₁, hd₂]
  let C : ChartRestriction τ₁ ρ χ₂ (weylIsometry H ρ) :=
    { j := Subtype.val
      i := (τ₁.fixAt H 1).subtypeₗᵢ
      l := (fixedVec ρ H).subtypeₗᵢ
      j_e := fun t => rfl
      exists_mem := fun γ hγ' => by
        obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective γ
        exact ⟨n, (hLK n).mp hγ', fun _ => rfl, fun _ => rfl⟩
      mem_fix := hfix
      exists_fix := fun t ht => ⟨⟨t, hfixH t ht⟩, rfl⟩
      mem_fixedVec := fun v => by
        change _ ↔ (v : V) ∈ fixedVec ρ K
        rw [hvec]
        constructor
        · intro hv
          exact (weylVec ρ (K := weylPreimage H L) (fun _ => Iff.rfl) ⟨v, hv⟩).2
        · intro hv
          exact ((weylVec ρ (K := weylPreimage H L) fun _ => Iff.rfl).symm ⟨v, hv⟩).2
      exists_fixedVec := fun v hv => ⟨⟨v, fun h hh => hv h (hHK hh)⟩, rfl⟩ }
  have hc (t : τ₁.fixAt H 1) : ∃ v, C.l v = D₁.c (C.i t) := by
    refine ⟨⟨D₁.c t, fun h hh => ?_⟩, rfl⟩
    rw [← D₁.c_smul ⟨h, hHK hh⟩]
    congr 1
    apply τ₁.isOpenEmbedding.injective
    rw [τ₁.apply_smul]
    exact (hmem t).mp t.2 h hh
  obtain ⟨D₂, ε₂, hε₂, h₂⟩ := exists_normalModel_of_eq_center (χ.shift w) (C.model D₁ hc)
  refine ⟨D₂.unshift, ε₂ * ε₁, by
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> simp, fun r => ?_⟩
  have h₃ : (weylRow r mem_weylPreimage_bot).coeff (C.model D₁ hc) hγ = r.coeff D₁ hg :=
    C.coeff_model D₁ hc r _ _ (fun _ => rfl) (fun _ => rfl) hg hγ (fun t => by
      refine iff_of_true (fun γ hγ' => ?_) t.2
      have : γ = 1 := by
        have h := Subgroup.mem_bot.mp hγ'
        exact Subtype.ext (by simpa using h)
      rw [this, map_one]
      rfl) fun t ht => ⟨⟨t, ht⟩, rfl⟩
  rw [← (weylRow r mem_weylPreimage_bot).coeff_shift D₂.unshift w hγ]
  change (weylRow r mem_weylPreimage_bot).coeff D₂ hγ = _
  rw [h₂, h₃, h₁, mul_assoc]

end Model

end TopComb.OrbitDegreeCompact
