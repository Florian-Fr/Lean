module

public import TopComb.TransformationGroups.LocallySmoothDifferentiable
public import TopComb.TransformationGroups.ClosedSubgroupInduction

/-!
# Restricting locally smooth actions to closed subgroups

Proposition IV.1.1 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), with the consequences that locally smooth `G`-spaces are locally Euclidean (p. 171).
The Lie group `G` is a compact group with `TopologicalGroup.IsFiniteDimRealLieGroup G`.

* `doubleCosetMulAction K H`: the action `(k, h) • g = k g h⁻¹` of `K × H` on `G`;
* `exists_isLinearSlice_doubleCoset`: for closed subgroups `K` and `H`, the identity of `G` has a
  linear slice for this action. The closed subgroups are compact Lie groups, the action is smooth,
  and smooth actions are locally smooth (`isLocallySmooth_of_contMDiffSMul`, from the vendored
  slice theorem); the book obtains this slice from an orthogonal `(G × G)`-action on some `ℝⁿ`;
* `exists_doubleCosetSlice`: the same slice in concrete form, a map `σ : ℝⁿ → G` with `σ(0) = e`
  such that `(k, w, h) ↦ k σ(w) h` is open on `K × ℝⁿ × H`, `k σ(w) h = σ(w')` forces
  `k = h⁻¹ ∈ K ∩ H` and `w' = ρ(k) w`, and `l σ(w) l⁻¹ = σ(ρ(l) w)` for `l ∈ K ∩ H`, `ρ` an
  orthogonal representation of `K ∩ H`;
* `IsLocallySmooth.subgroup`: the restriction of a locally smooth action to a closed subgroup `K`
  is locally smooth (Proposition IV.1.1). For a linear slice `S ≅ ℝᵐ` at `x`, the map
  `K ×_{K_x} (ℝⁿ × ℝᵐ) → X`, `[k, (w, v)] ↦ k σ(w) e⁻¹(v)`, is a linear tube about `K(x)`; this is
  the book's map `θ` after the reassociation `K ×_L ((W × H) ×_H U) ≅ K ×_L (W × U)`;
* `IsLocallySmooth.exists_isOpen_homeomorph`: a locally smooth `G`-space is locally Euclidean
  (p. 171): the case `K = {e}` of the previous construction.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold

open scoped ContDiff Manifold

namespace TopComb

open TwistedProduct

/-! ### The action of `K × H` on `G` -/

section DoubleCoset

variable {G : Type*} [Group G]

/-- The action `(k, h) • g = k g h⁻¹` of `K × H` on `G`, for subgroups `K` and `H`. It is a
definition, to be used through `letI`. -/
abbrev doubleCosetMulAction (K H : Subgroup G) : MulAction (K × H) G where
  smul p g := (p.1 : G) * g * (p.2 : G)⁻¹
  one_smul g := by
    change ((1 : K) : G) * g * ((1 : H) : G)⁻¹ = g
    simp
  mul_smul p q g := by
    change ((p.1 * q.1 : K) : G) * g * ((p.2 * q.2 : H) : G)⁻¹ =
      (p.1 : G) * ((q.1 : G) * g * (q.2 : G)⁻¹) * (p.2 : G)⁻¹
    simp only [Subgroup.coe_mul, mul_inv_rev]
    group

theorem doubleCosetMulAction_smul (K H : Subgroup G) (p : K × H) (g : G) :
    letI := doubleCosetMulAction K H
    p • g = (p.1 : G) * g * (p.2 : G)⁻¹ :=
  rfl

/-- `K ∩ H` as the isotropy group of `e` for the action `(k, h) • g = k g h⁻¹`, `l ↦ (l, l)`. -/
def infToStabilizerDoubleCoset (K H : Subgroup G) :
    letI := doubleCosetMulAction K H
    ↥(K ⊓ H) →* stabilizer (K × H) (1 : G) :=
  letI := doubleCosetMulAction K H
  { toFun l := ⟨(⟨l, (Subgroup.mem_inf.mp l.2).1⟩, ⟨l, (Subgroup.mem_inf.mp l.2).2⟩), by
      rw [mem_stabilizer_iff, doubleCosetMulAction_smul]
      simp⟩
    map_one' := rfl
    map_mul' _ _ := rfl }

theorem coe_infToStabilizerDoubleCoset (K H : Subgroup G) (l : ↥(K ⊓ H)) :
    letI := doubleCosetMulAction K H
    ((infToStabilizerDoubleCoset K H l : K × H).1 : G) = l ∧
      ((infToStabilizerDoubleCoset K H l : K × H).2 : G) = l :=
  ⟨rfl, rfl⟩

variable [TopologicalSpace G]

theorem continuous_infToStabilizerDoubleCoset (K H : Subgroup G) :
    letI := doubleCosetMulAction K H
    Continuous (infToStabilizerDoubleCoset K H) :=
  letI := doubleCosetMulAction K H
  ((continuous_subtype_val.subtype_mk _).prodMk (continuous_subtype_val.subtype_mk _)).subtype_mk _

variable [CompactSpace G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **The linear `(K × H)`-slice at `e`** (Bredon, *Introduction to Compact Transformation
Groups*, proof of Proposition IV.1.1, p. 171). For closed subgroups `K` and `H` of a compact Lie
group `G`, the identity `e` has a linear slice for the action `(k, h) • g = k g h⁻¹` of `K × H` on
`G`. -/
theorem exists_isLinearSlice_doubleCoset (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (K H : Subgroup G) (hK : IsClosed (K : Set G)) (hH : IsClosed (H : Set G)) :
    letI := doubleCosetMulAction K H
    ∃ S : Set G, IsLinearSlice (K × H) (1 : G) S := by
  let _ := doubleCosetMulAction K H
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  obtain ⟨-, a, csK, hLK⟩ := isFiniteDimRealLieGroup_subgroup_of_isClosed hG K hK
  obtain ⟨-, b, csH, hLH⟩ := isFiniteDimRealLieGroup_subgroup_of_isClosed hG H hH
  obtain ⟨-, d, csG, hLG⟩ := hG
  let _ := csK
  let _ := csH
  let _ := csG
  have : LieGroup (𝓡 a) ∞ K := hLK
  have : LieGroup (𝓡 b) ∞ H := hLH
  have : LieGroup (𝓡 d) ∞ G := hLG
  have : T2Space G := (𝓡 d).t2Space_of_lieGroup ∞
  have : SecondCountableTopology G :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin d)) G
  have hKs : ContMDiff (𝓡 a) (𝓡 d) ∞ K.subtype :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom K.subtype continuous_subtype_val
  have hHs : ContMDiff (𝓡 b) (𝓡 d) ∞ H.subtype :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom H.subtype continuous_subtype_val
  have : ContMDiffSMul ((𝓡 a).prod (𝓡 b)) (𝓡 d) ∞ (K × H) G :=
    ⟨((hKs.comp (contMDiff_fst.comp contMDiff_fst)).mul contMDiff_snd).mul
      (hHs.comp (contMDiff_snd.comp contMDiff_fst)).inv⟩
  exact isLocallySmooth_of_contMDiffSMul ((𝓡 a).prod (𝓡 b)) (𝓡 d) (K × H) G 1

/-- **The linear `(K × H)`-slice at `e`, in concrete form.** For closed subgroups `K` and `H`
of a compact Lie group `G` there are a continuous orthogonal representation `ρ` of `K ∩ H` on
`ℝⁿ` and a map `σ : ℝⁿ → G` with `σ(0) = e` such that:
* `(k, w, h) ↦ k σ(w) h` is an open map `K × ℝⁿ × H → G`;
* `k σ(w) h = σ(w')` forces `k ∈ K ∩ H`, `k h = e` and `w' = ρ(k) w`;
* `l σ(w) l⁻¹ = σ(ρ(l) w)` for `l ∈ K ∩ H`. -/
theorem exists_doubleCosetSlice (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (K H : Subgroup G) (hK : IsClosed (K : Set G)) (hH : IsClosed (H : Set G)) :
    ∃ (n : ℕ) (ρ : ↥(K ⊓ H) →* Matrix.orthogonalGroup (Fin n) ℝ)
      (σ : EuclideanSpace ℝ (Fin n) → G), Continuous ρ ∧ Continuous σ ∧ σ 0 = 1 ∧
      IsOpenMap (fun p : K × EuclideanSpace ℝ (Fin n) × H => (p.1 : G) * σ p.2.1 * p.2.2) ∧
      (∀ (k : K) (h : H) (w w' : EuclideanSpace ℝ (Fin n)), (k : G) * σ w * h = σ w' →
        ∃ hk : (k : G) ∈ K ⊓ H, (k : G) * h = 1 ∧ w' = orthogonalOp ρ ⟨k, hk⟩ w) ∧
      ∀ (l : ↥(K ⊓ H)) (w : EuclideanSpace ℝ (Fin n)),
        (l : G) * σ w * (l : G)⁻¹ = σ (orthogonalOp ρ l w) := by
  let _ := doubleCosetMulAction K H
  have := hG.isTopologicalGroup
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  obtain ⟨S, hS⟩ := exists_isLinearSlice_doubleCoset hG K H hK hH
  obtain ⟨n, ρ₀, e, hρ₀, he, he1⟩ := hS.exists_zero
  set ι := infToStabilizerDoubleCoset K H
  set σ : EuclideanSpace ℝ (Fin n) → G := fun w => (e.symm w : G) with hσdef
  have hσS : ∀ w, σ w ∈ S := fun w => (e.symm w).2
  have hσ1 : σ 0 = 1 := by
    change (e.symm 0 : G) = 1
    rw [← he1, e.symm_apply_apply]
  obtain ⟨-, hS', ht⟩ := hS.1
  set T := subMulActionOfSMulSubset (stabilizer (K × H) (1 : G)) S hS'.subset
  have : ContinuousSMul (K × H) G := by
    refine ⟨?_⟩
    change Continuous fun p : (K × H) × G => (p.1.1 : G) * p.2 * (p.1.2 : G)⁻¹
    exact ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
      continuous_snd).mul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).inv
  let θ : K × EuclideanSpace ℝ (Fin n) × H ≃ₜ (K × H) × T :=
    { toFun p := ((p.1, p.2.2⁻¹), e.symm p.2.1)
      invFun q := (q.1.1, e q.2, q.1.2⁻¹)
      left_inv p := by simp
      right_inv q := Prod.ext (by simp) (e.symm_apply_apply q.2)
      continuous_toFun := (continuous_fst.prodMk (continuous_snd.comp continuous_snd).inv).prodMk
        (e.symm.continuous.comp (continuous_fst.comp continuous_snd))
      continuous_invFun := continuous_fst.fst.prodMk ((e.continuous.comp continuous_snd).prodMk
        continuous_fst.snd.inv) }
  have hΨ : (fun p : K × EuclideanSpace ℝ (Fin n) × H => (p.1 : G) * σ p.2.1 * p.2.2) =
      twistedSMul T ∘ mk' ∘ θ := by
    funext p
    rw [comp_apply, comp_apply]
    change _ = twistedSMul T (mk ((p.1, p.2.2⁻¹) : K × H)
      (⟨(e.symm p.2.1 : G), (e.symm p.2.1).2⟩ : T))
    rw [twistedSMul_mk, doubleCosetMulAction_smul]
    simp [σ]
  refine ⟨n, ρ₀.comp ι, σ, hρ₀.comp (continuous_infToStabilizerDoubleCoset K H),
    continuous_subtype_val.comp e.symm.continuous, hσ1, ?_, fun k h w w' hkw => ?_,
    fun l w => ?_⟩
  · rw [hΨ]
    exact ht.isOpenEmbedding.isOpenMap.comp (isOpenQuotientMap_mk'.isOpenMap.comp θ.isOpenMap)
  · have hg : ((k, h⁻¹) : K × H) • σ w = σ w' := by
      rw [doubleCosetMulAction_smul]
      simpa using hkw
    have hst := hS.1.mem_stabilizer (hσS w) (hg ▸ hσS w')
    have hkh : (k : G) * h = 1 := by
      have := mem_stabilizer_iff.mp hst
      rw [doubleCosetMulAction_smul] at this
      simpa using this
    have hkH : (k : G) ∈ H := by
      rw [show (k : G) = (h : G)⁻¹ from eq_inv_of_mul_eq_one_left hkh]
      exact H.inv_mem h.2
    refine ⟨Subgroup.mem_inf.mpr ⟨k.2, hkH⟩, hkh, ?_⟩
    apply e.symm.injective
    apply Subtype.ext
    change σ w' = (e.symm (orthogonalOp ρ₀ (ι ⟨k, _⟩) w) : G)
    rw [he, ← hkw, doubleCosetMulAction_smul]
    change _ = (k : G) * σ w * (k : G)⁻¹
    rw [show (h : G) = (k : G)⁻¹ from eq_inv_of_mul_eq_one_right hkh]
  · change _ = (e.symm (orthogonalOp ρ₀ (ι l) w) : G)
    rw [he, doubleCosetMulAction_smul]
    rfl

end DoubleCoset

/-! ### Proposition IV.1.1 -/

section Restrict

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [T1Space X]

/-- **Proposition IV.1.1** (Bredon, *Introduction to Compact Transformation Groups*, p. 171). If
`X` is a locally smooth `G`-space, `G` a compact Lie group, and `K ⊆ G` is a closed subgroup,
then `X` is locally smooth as a `K`-space. -/
theorem IsLocallySmooth.subgroup (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) (K : Subgroup G) (hK : IsClosed (K : Set G)) :
    IsLocallySmooth K X := by
  have := hG.isTopologicalGroup
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  intro x
  obtain ⟨S, hS⟩ := hX x
  obtain ⟨m, ρ, e, hρ, he, -⟩ := hS.exists_zero
  have hH : IsClosed (stabilizer G x : Set G) :=
    TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)
  obtain ⟨n, ρW, σ, hρW, hσ, hσ1, hopen, hiff, hconj⟩ :=
    exists_doubleCosetSlice hG K (stabilizer G x) hK hH
  set L := stabilizer K x
  let ι₁ : L →* ↥(K ⊓ (stabilizer G x)) :=
    { toFun l := ⟨(l : K), Subgroup.mem_inf.mpr ⟨(l : K).2, l.2⟩⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  let ι₂ : L →* (stabilizer G x) :=
    { toFun l := ⟨(l : K), l.2⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hι₁ : Continuous ι₁ := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hι₂ : Continuous ι₂ := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  set π := prodContRep (orthogonalContRep (ρW.comp ι₁)) (orthogonalContRep (ρ.comp ι₂))
  have hπ : Continuous π := continuous_prodContRep
    (continuous_orthogonalContRep (hρW.comp hι₁)) (continuous_orthogonalContRep (hρ.comp hι₂))
  let _ : MulAction L (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    contRepMulAction π
  set F : K → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → X :=
    fun k p => (k : G) • σ p.1 • (e.symm p.2 : X) with hFdef
  have hF : ∀ (k : K) (l : L) p, F (k * l) p = F k (l • p) := by
    rintro k l ⟨w, v⟩
    change ((k * l : K) : G) • σ w • (e.symm v : X) =
      (k : G) • σ (orthogonalOp ρW (ι₁ l) w) • (e.symm (orthogonalOp ρ (ι₂ l) v) : X)
    rw [← hconj, he]
    change _ = (k : G) • (((l : K) : G) * σ w * ((l : K) : G)⁻¹) • ((l : K) : G) • (e.symm v : X)
    simp only [← mul_smul, Subgroup.coe_mul]
    congr 1
    group
  set Ψ : TwistedProduct L (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → X :=
    lift F hF
  have hΨmk : ∀ k p, Ψ (mk k p) = F k p := fun k p => lift_mk _ _ k p
  have hFc : Continuous fun q : K × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) =>
      F q.1 q.2 :=
    (continuous_subtype_val.comp continuous_fst).smul ((hσ.comp (continuous_fst.comp
      continuous_snd)).smul (continuous_subtype_val.comp (e.symm.continuous.comp
        (continuous_snd.comp continuous_snd))))
  -- the slice tube of `S`
  obtain ⟨-, hS', ht⟩ := hS.1
  set T := subMulActionOfSMulSubset (stabilizer G x) S hS'.subset
  have hτ : IsOpenMap (twistedSMul T ∘ (mk' : G × T → TwistedProduct (stabilizer G x) T)) :=
    ht.isOpenEmbedding.isOpenMap.comp isOpenQuotientMap_mk'.isOpenMap
  have hFopen : IsOpenMap fun q : K × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) =>
      F q.1 q.2 := by
    let shear : (K × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) ×
        (stabilizer G x) ≃ₜ
        (K × EuclideanSpace ℝ (Fin n) × (stabilizer G x)) × EuclideanSpace ℝ (Fin m) :=
      { toFun q := ((q.1.1, q.1.2.1, q.2), orthogonalOp ρ q.2⁻¹ q.1.2.2)
        invFun q := ((q.1.1, q.1.2.1, orthogonalOp ρ q.1.2.2 q.2), q.1.2.2)
        left_inv q := by
          simp only
          rw [← orthogonalOp_mul_apply, mul_inv_cancel, orthogonalOp_one]
          rfl
        right_inv q := by
          simp only
          rw [← orthogonalOp_mul_apply, inv_mul_cancel, orthogonalOp_one]
          rfl
        continuous_toFun := (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk
          continuous_snd)).prodMk (((continuous_orthogonalOp ρ hρ).comp
            continuous_snd.inv).clm_apply continuous_fst.snd.snd)
        continuous_invFun := (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk
          (((continuous_orthogonalOp ρ hρ).comp continuous_fst.snd.snd).clm_apply
            continuous_snd))).prodMk continuous_fst.snd.snd }
    let eT : EuclideanSpace ℝ (Fin m) → T := fun v => ⟨(e.symm v : X), (e.symm v).2⟩
    have heT : IsOpenMap eT := e.symm.isOpenMap
    let Θ := Prod.map
      (fun p : K × EuclideanSpace ℝ (Fin n) × (stabilizer G x) => (p.1 : G) * σ p.2.1 * p.2.2)
      eT ∘ shear
    have hΘ : IsOpenMap Θ := (hopen.prodMap heT).comp shear.isOpenMap
    have hΘ' : ∀ (q : K × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
        (h : stabilizer G x), (twistedSMul T ∘ mk') (Θ (q, h)) =
        ((q.1 : G) * σ q.2.1 * (h : G)) • (e.symm (orthogonalOp ρ h⁻¹ q.2.2) : X) := by
      intro q h
      exact twistedSMul_mk (S := T) _ _
    intro V hV
    have himg : (fun q : K × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) =>
        F q.1 q.2) '' V =
          (twistedSMul T ∘ mk') '' (Θ '' (V ×ˢ (univ : Set (stabilizer G x)))) := by
      rw [image_image]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨q, hq, rfl⟩
        refine ⟨(q, 1), ⟨hq, mem_univ _⟩, ?_⟩
        beta_reduce
        rw [hΘ', inv_one, orthogonalOp_one]
        simp [hFdef, mul_smul]
      · rintro _ ⟨⟨q, h⟩, ⟨hq, -⟩, rfl⟩
        refine ⟨q, hq, ?_⟩
        beta_reduce
        rw [hΘ', he]
        simp only [hFdef, ← mul_smul, Subgroup.coe_inv]
        congr 1
        group
    rw [himg]
    exact hτ _ (hΘ _ (hV.prod isOpen_univ))
  have hΨ : IsTube Ψ (orbit K x) := by
    have hequi : ∀ (k' : K) z, Ψ (k' • z) = k' • Ψ z := fun k' => ind fun k p => by
      rw [smul_mk, hΨmk, hΨmk]
      simp only [hFdef, Subgroup.coe_mul, mul_smul]
      rfl
    refine ⟨isOrbitOfType_orbit_stabilizer x, hequi, ?_, ?_⟩
    · refine .of_continuous_injective_isOpenMap (continuous_lift hFc) ?_ ?_
      · refine ind fun k p => ind fun k' p' hkk => ?_
        obtain ⟨w, v⟩ := p
        obtain ⟨w', v'⟩ := p'
        rw [hΨmk, hΨmk] at hkk
        change (k : G) • σ w • (e.symm v : X) = (k' : G) • σ w' • (e.symm v' : X) at hkk
        set c : K := k'⁻¹ * k with hcdef
        have h1 : ((σ w')⁻¹ * c * σ w) • (e.symm v : X) = (e.symm v' : X) := by
          rw [hcdef, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, mul_smul, mul_smul,
            ← mul_smul (k : G), ← smul_smul, hkk, inv_smul_smul, inv_smul_smul]
        have hg₀ : (σ w')⁻¹ * (c : G) * σ w ∈ stabilizer G x :=
          hS.1.mem_stabilizer (e.symm v).2 (by rw [h1]; exact (e.symm v').2)
        set g₀ : stabilizer G x := ⟨_, hg₀⟩
        obtain ⟨hcKH, hcg, hw'⟩ := hiff c g₀⁻¹ w w' (by
          rw [Subgroup.coe_inv]
          change (c : G) * σ w * ((σ w')⁻¹ * (c : G) * σ w)⁻¹ = σ w'
          group)
        have hcg₀ : (σ w')⁻¹ * (c : G) * σ w = c := by
          rw [Subgroup.coe_inv, mul_inv_eq_one] at hcg
          exact hcg.symm
        rw [hcg₀] at h1
        let l : L := ⟨c, (Subgroup.mem_inf.mp hcKH).2⟩
        have hv' : v' = orthogonalOp ρ (ι₂ l) v := by
          apply e.symm.injective
          apply Subtype.ext
          rw [he, ← h1]
          rfl
        change w' = orthogonalOp ρW (ι₁ l) w at hw'
        subst hw' hv'
        refine mk_eq_mk_iff.mpr ⟨l⁻¹, ?_, ?_⟩
        · rw [Subgroup.coe_inv]
          change k' = k * c⁻¹
          rw [hcdef]
          group
        · change (w, v) = (orthogonalOp ρW (ι₁ l⁻¹) (orthogonalOp ρW (ι₁ l) w),
            orthogonalOp ρ (ι₂ l⁻¹) (orthogonalOp ρ (ι₂ l) v))
          rw [← orthogonalOp_mul_apply, ← orthogonalOp_mul_apply, ← map_mul, ← map_mul,
            inv_mul_cancel, map_one, map_one, orthogonalOp_one, orthogonalOp_one]
          rfl
      · intro U hU
        have himg : Ψ '' U = (fun q : K × (EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin m)) => F q.1 q.2) '' (mk' ⁻¹' U) := by
          refine Subset.antisymm ?_ ?_
          · rintro _ ⟨z, hz, rfl⟩
            obtain ⟨k, p, rfl⟩ := mk_surjective z
            exact ⟨(k, p), hz, (hΨmk k p).symm⟩
          · rintro _ ⟨q, hq, rfl⟩
            exact ⟨mk q.1 q.2, hq, hΨmk _ _⟩
        rw [himg]
        exact hFopen _ (hU.preimage continuous_mk')
    · rintro _ ⟨k, rfl⟩
      refine ⟨mk k (0, e ⟨x, hS.1.mem⟩), ?_⟩
      rw [hΨmk]
      simp only [hFdef, hσ1, Homeomorph.symm_apply_apply, one_smul]
      rfl
  exact ⟨_, isLinearSlice_of_isTube rfl π hπ (fun _ _ => rfl) hΨ (0, e ⟨x, hS.1.mem⟩)
    (by rw [hΨmk]; simp only [hFdef, hσ1, Homeomorph.symm_apply_apply, one_smul,
      OneMemClass.coe_one])⟩

/-- **Locally smooth spaces are locally Euclidean** (Bredon, *Introduction to Compact
Transformation Groups*, p. 171). If `X` is a locally smooth `G`-space for a compact Lie group
`G`, then every point of `X` has an open neighborhood homeomorphic to some Euclidean space. -/
theorem IsLocallySmooth.exists_isOpen_homeomorph (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) (x : X) :
    ∃ (U : Set X) (n : ℕ), IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n)) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨S, hS⟩ := hX.subgroup hG ⊥ (by rw [Subgroup.coe_bot]; exact isClosed_singleton) x
  obtain ⟨n, -, e, -, -⟩ := hS.2
  refine ⟨S, n, ?_, hS.1.mem, ⟨e⟩⟩
  have hU := hS.1.isOpen_smul (U := (univ : Set (⊥ : Subgroup G))) isOpen_univ
  convert hU using 1
  ext y
  constructor
  · intro hy
    exact ⟨1, mem_univ _, y, hy, one_smul _ _⟩
  · rintro ⟨g, -, s, hs, rfl⟩
    rw [Subsingleton.elim g 1]
    change ((1 : (⊥ : Subgroup G)) : G) • s ∈ S
    rw [OneMemClass.coe_one, one_smul]
    exact hs

end Restrict

end TopComb
