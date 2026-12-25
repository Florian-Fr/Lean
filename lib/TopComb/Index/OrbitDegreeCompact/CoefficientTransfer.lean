module

public import TopComb.Index.OrbitDegreeCompact.RowTransfer

/-!
# Transfer of the coefficients between two actions

Let a homeomorphism `h` of the fixed sets of two actions and a linear isometry `l` of the fixed
vectors transfer the degree data from one action to the other. If a normal model of the first action
corresponds to a normal model of the second action on the fixed directions, the two coefficients of
the corresponding points are equal.

* `TopComb.OrbitDegreeCompact.rowTransfer_coeff`: the equality of the coefficients.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction

namespace TopComb.OrbitDegreeCompact

open OrbitDegree EquivHopf

local notation "I" => unitInterval

variable {G Γ : Type*} [Group G] [Group Γ] {M X V W : Type} [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContinuousConstSMul G M]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {σ : Γ →* (W ≃ₗᵢ[ℝ] W)} {H : Subgroup G} {L : Subgroup Γ}

/-- The degree of a constant map is zero. -/
private theorem degree_const (r : FixedRow ρ M H) (y : sphere (0 : fixedVec ρ H) 1) :
    r.o.degree r.oS r.finrank_eq (ContinuousMap.const _ y) = 0 :=
  haveI := r.connectedSpace
  degree_comp_eq_zero_of_hasCoveringDimLE (X := Unit) r.o r.finrank_eq r.oS
    (n := 0) (hasCoveringDimLE_zero_of_subsingleton _) (Nat.succ_pos _)
    (ContinuousMap.const _ y) (ContinuousMap.const _ ())

/-- **Transfer of the coefficients.** Let `D` be a normal model of the second action in a chart `τ`,
and `D'` a normal model of the first action in a chart `τ'`. If a homeomorphism `i` of the fixed
directions is compatible with the charts, with the homeomorphism `h` of the fixed sets, and with the
standard maps of the two models, the coefficient of `D'` in the transferred data is that of `D`. -/
theorem rowTransfer_coeff (r : FixedRow ρ M H)
    (h : fixedSubMulAction L X ≃ₜ fixedSubMulAction H M) (l : fixedVec σ L ≃ₗᵢ[ℝ] fixedVec ρ H)
    {T T' : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    [NormedAddCommGroup T'] [InnerProductSpace ℝ T'] [FiniteDimensional ℝ T']
    {K : Subgroup G} {K' : Subgroup Γ} {a : M} {a' : X} {τ : LinearTube M T K a}
    {τ' : LinearTube X T' K' a'} (D : NormalModel τ ρ) (D' : NormalModel τ' σ) {g : G} {γ : Γ}
    (hg : ∀ x ∈ H, g⁻¹ * x * g ∈ K) (hγ : ∀ x ∈ L, γ⁻¹ * x * γ ∈ K')
    (i : τ'.fixAt L γ ≃ₜ τ.fixAt H g)
    (hi : ∀ t : τ'.fixAt L γ, (h ⟨γ • τ'.e t, (τ'.smul_e_mem_iff hγ t).mpr t.2⟩ : M) =
      g • τ.e (i t))
    (hs : ∀ t s, l (D'.std hγ (ContinuousMap.id _) (t, s)) =
      D.std hg (ContinuousMap.id _) (i t, s)) :
    (rowTransfer r h l).coeff D' hγ = r.coeff D hg := by
  let r' := rowTransfer r h l
  have := r.connectedSpace
  have := r'.connectedSpace
  have : ConnectedSpace ioo := isConnected_iff_connectedSpace.mp (isConnected_Ioo zero_lt_one)
  let j : C(fixedSubMulAction L X × ioo, fixedSubMulAction H M × ioo) :=
    (h : C(_, _)).prodMap (ContinuousMap.id _)
  have hj : IsOpenEmbedding j := h.isOpenEmbedding.prodMap IsOpenEmbedding.id
  let Λ : fixedVec ρ H ≃ₜ fixedVec σ L := l.symm.toHomeomorph
  have hL0 : Λ 0 = 0 := l.symm.map_zero
  obtain ⟨η, hη, hη'⟩ := exists_sign_localDegree_comap
    (n' := r'.m + 1 + 1) (n := r.m + 1 + 1) rfl r'.oP r.oP r.oV r'.oV r.finrank_prod
    r'.finrank_prod r.fact.out r'.fact.out hj Λ
  have hs₁ := r.sign_eq
  have hs₂ := r'.sign_eq
  -- the degrees determine the sign
  obtain ⟨φ, hφ⟩ := exists_degree_eq_one_or r.o r.oS r.finrank_eq finrank_euclideanSpace_fin
    r.fact.out (Nat.succ_pos _)
  have hε : r'.sign * η * r.sign = 1 := by
    obtain ⟨x₀⟩ := ConnectedSpace.toNonempty (α := fixedSubMulAction H M)
    let y₀ := φ x₀
    let F : C(fixedSubMulAction H M × I, fixedVec ρ H) :=
      ⟨fun p => (1 - (p.2 : ℝ)) • (y₀ : fixedVec ρ H) + (p.2 : ℝ) • (φ p.1 : fixedVec ρ H), by
        fun_prop⟩
    let F' : C(fixedSubMulAction L X × I, fixedVec σ L) :=
      ((Λ : C(_, _)).comp F).comp ((h : C(_, _)).prodMap (ContinuousMap.id _))
    have h₁ := r.exists_sign.choose_spec.2 (ContinuousMap.const _ y₀) φ F
      (fun x => by simp [F]) (fun x => by simp [F])
    have h₂ := r'.exists_sign.choose_spec.2 (transferMap h l (ContinuousMap.const _ y₀))
      (transferMap h l φ) F' (fun x => by
        change l.symm ((1 - (0 : ℝ)) • (y₀ : fixedVec ρ H) + (0 : ℝ) • _) = _
        rw [sub_zero, one_smul, zero_smul, add_zero]
        rfl) (fun x => by
        change l.symm ((1 - (1 : ℝ)) • _ + (1 : ℝ) • _) = _
        rw [sub_self, one_smul, zero_smul, zero_add]
        rfl)
    have hc' : transferMap h l (ContinuousMap.const (fixedSubMulAction H M) y₀) =
      ContinuousMap.const _ (transferMap h l (ContinuousMap.const _ y₀) (h.symm x₀)) := rfl
    rw [degree_const, sub_zero] at h₁
    rw [hc', degree_const, sub_zero, rowTransfer_degree] at h₂
    have h₃ := hη' (k := ContinuousMap.id _) IsOpenEmbedding.id (k' := ContinuousMap.id _)
      IsOpenEmbedding.id hj rfl (F.comp ⟨cylι _, continuous_cylι _⟩) 0 fun x _ =>
        (h.surjective.prodMap Function.surjective_id) x
    have h₄ : r'.oP.comap (j := ContinuousMap.id _) IsOpenEmbedding.id = r'.oP := r'.oP.comap_id
    have h₅ : r.oP.comap (j := ContinuousMap.id _) IsOpenEmbedding.id = r.oP := r.oP.comap_id
    rw [h₄, h₅, hL0, h₁] at h₃
    have h₆ := h₂.symm.trans h₃
    change r'.sign * _ = η * (r.sign * _) at h₆
    rcases hφ with hφ | hφ <;> rw [hφ] at h₆ <;> rcases hs₁ with hs₁ | hs₁ <;>
      rcases hs₂ with hs₂ | hs₂ <;> rw [hs₁, hs₂] at h₆ ⊢ <;> linarith
  let _ := r.chart τ hg
  let _ := r'.chart τ' hγ
  let i' : τ'.fixAt L γ × ℝ ≃ₜ τ.fixAt H g × ℝ := i.prodCongr (Homeomorph.refl ℝ)
  have h₁ := hη' (τ.isOpenEmbedding_cyl hg) (τ'.isOpenEmbedding_cyl hγ) (i := (i' : C(_, _)))
    i'.isOpenEmbedding (by
      ext x : 1
      exact Prod.ext (Subtype.ext (hi x.1)) rfl)
    (D.std hg (ContinuousMap.id _)) 0 fun x _ => by
      obtain ⟨y, hy⟩ := i'.surjective x
      exact ⟨y, hy⟩
  have h₂ : ((Λ : C(fixedVec ρ H, fixedVec σ L)).comp (D.std hg (ContinuousMap.id _))).comp
      (i' : C(_, _)) = D'.std hγ (ContinuousMap.id _) := by
    ext1 x
    change l.symm (D.std hg (ContinuousMap.id _) (i x.1, x.2)) = _
    rw [← hs, l.symm_apply_apply]
  rw [h₂, hL0] at h₁
  change r'.sign * (r'.oP.comap (τ'.isOpenEmbedding_cyl hγ)).localDegree r'.oV r'.finrank_prod
    (D'.std hγ (ContinuousMap.id _)) 0 = r.sign * (r.oP.comap
      (τ.isOpenEmbedding_cyl hg)).localDegree r.oV r.finrank_prod (D.std hg (ContinuousMap.id _)) 0
  rw [h₁, ← mul_assoc]
  congr 1
  rcases hs₁ with hs₁ | hs₁ <;> rw [hs₁] at hε ⊢ <;> linarith

end TopComb.OrbitDegreeCompact
