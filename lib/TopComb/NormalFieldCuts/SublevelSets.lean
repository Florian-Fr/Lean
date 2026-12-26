module

public import TopComb.NormalFieldCuts.AdaptedFunctions
public import TopComb.NormalFieldCuts.FiniteDimension
public import TopComb.OddFunctionTubes.InvolutionCut

/-!
# Sublevel sets of odd functions with regular zeros

Let `g` be a smooth function on a closed manifold `M` with `g ∘ τ = -g` for an involution `τ`, and
let `dg` be nonzero at the zeros of `g`. For small `δ > 0` the set `{g < δ}` can be deformed in
itself into `{g < -δ}` (`TopComb.NormalFieldCuts.exists_homotopic_sublevel`), so its cohomology with
coefficients in a field is finite-dimensional
(`TopComb.NormalFieldCuts.exists_finiteDimensional_sublevel`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Manifold Module TauCeti TopComb.OddFunctionTubes TopComb.FramedManifolds
open TopComb.InvolutionSignature

open scoped ContDiff

namespace TopComb.NormalFieldCuts

/-- The empty tube. -/
theorem isTubeOf_empty {X : Type*} [TopologicalSpace X] (T : X → X) (f : X → ℝ) :
    IsTubeOf (P := Empty) T f (fun _ => 0) (fun _ => 0) (fun _ p => p) id Empty.elim 1 where
  pos := one_pos
  continuous_fst := continuous_const
  continuous_snd := continuous_const
  fst_nonneg p := p.elim
  snd_nonneg p := p.elim
  continuous_contract := continuous_snd
  contract_zero p := p.elim
  fst_contract _ p := p.elim
  snd_contract _ p := p.elim
  fst_swap p := p.elim
  snd_swap p := p.elim
  isCompact_le _ := (Set.toFinite _).isCompact
  continuousOn p := p.elim
  injOn p := p.elim
  isOpen_image O _ _ := by
    rw [show (Empty.elim : Empty → X) '' O = ∅ from
      eq_empty_of_forall_notMem fun _ ⟨p, _⟩ => p.elim]
    exact isOpen_empty
  apply_swap p := p.elim
  apply_eq p := p.elim

/-- **The empty collar** of a compact space. -/
theorem isCollarOf_empty {X : Type*} [TopologicalSpace X] [CompactSpace X] {T : X → X} {f : X → ℝ}
    (hTc : Continuous T) (hT : Function.Involutive T) (hf : Continuous f)
    (hfT : ∀ x, f (T x) = -f x) {b a : ℝ} (hb : b < a) (c : X → ℝ → X) :
    IsCollarOf T f (fun _ => b) a c where
  continuous_invol := hTc
  invol := hT
  continuous := hf
  odd := hfT
  continuous_level := continuous_const
  level_invol _ := rfl
  isCompact_le q := (isClosed_le continuous_const continuous_const).isCompact
  continuousOn := by
    rw [show {p : X × ℝ | a ≤ b ∧ a ≤ p.2} = ∅ from
      eq_empty_of_forall_notMem fun _ h => hb.not_ge h.1]
    exact continuousOn_empty _
  apply_self _ h := absurd h hb.not_ge
  level_apply _ _ h := absurd h hb.not_ge
  value_apply _ _ h := absurd h hb.not_ge

variable {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [T2Space M] [CompactSpace M] {τ : M → M} {g : M → ℝ}

/-- **The deformation of a sublevel set**: for small `δ > 0` the identity of `{g < δ}` is homotopic
to a map with values in `{g < -δ}`. -/
theorem exists_homotopic_sublevel (hτc : Continuous τ) (hτ : Function.Involutive τ)
    (hg : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ g) (hgτ : ∀ y, g (τ y) = -g y)
    (hgr : HasRegularZeros (𝓡 m) g) :
    ∃ δ₀, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ ψ : C({y | g y < δ}, {y | g y < δ}),
      (ContinuousMap.id _).Homotopic ψ ∧ ∀ y, g (ψ y) < -δ := by
  have ht := isTubeOf_empty τ g
  have hc := isCollarOf_empty hτc hτ hg.continuous hgτ zero_lt_one fun y _ => y
  obtain ⟨δ₀, hδ₀, hδ₁, h⟩ := ht.exists_homotopic_core hc (fun p => p.elim) fun y hy _ => by
    refine hasFlatChart_of_mfderiv_real hg fun h1 => hgr y hy ?_
    exact ContinuousLinearMap.ext fun v =>
      (mvfderiv_apply_eq_mfderiv_apply _ _ _).trans (DFunLike.congr_fun h1 v)
  have hl : ∀ y, ht.level y = 2 * 1 := fun y => ht.level_of_notMem fun ⟨p, _⟩ => p.elim
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' => ?_⟩
  have h1 : ∀ y, ht.threshold δ y = δ := fun y => ht.threshold_eq (by rw [hl]; linarith)
  have h2 : ht.low (fun _ => 0) 1 δ ∪ ht.part (fun _ => 0) 1 = {y | g y < δ} := by
    ext y
    constructor
    · rintro (⟨h3, -⟩ | h3 | h3)
      · rwa [h1] at h3
      · rw [hl] at h3
        norm_num at h3
      · norm_num at h3
    · intro h3
      refine .inl ⟨?_, by norm_num⟩
      rw [h1]
      exact h3
  obtain ⟨ψ, hψ, hψc⟩ := h δ hδ hδ'
  have h3 : ∀ y, g (ψ y) < -δ := fun y => by
    rcases hψc y with ⟨h4, -⟩ | ⟨h4, -⟩
    · rwa [h1] at h4
    · norm_num at h4
  clear hψc
  revert ψ
  rw [h2]
  exact fun ψ hψ h3 => ⟨ψ, hψ, h3⟩

variable [IsManifold (𝓡 m) ∞ M]

/-- **The cohomology of a sublevel set** `{g < δ}` with coefficients in a field is
finite-dimensional, for small `δ > 0`. -/
theorem exists_finiteDimensional_sublevel (hτc : Continuous τ) (hτ : Function.Involutive τ)
    (hg : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ g) (hgτ : ∀ y, g (τ y) = -g y)
    (hgr : HasRegularZeros (𝓡 m) g) :
    ∃ δ₀, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ (k : Type) [Field k] (q : ℕ),
      FiniteDimensional k (AbsH k {y | g y < δ} q) := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_homotopic_sublevel hτc hτ hg hgτ hgr
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' k _ q => ?_⟩
  obtain ⟨ψ, ⟨H⟩, hψ⟩ := h δ hδ hδ'
  let L : Set M := {y | g y < δ}
  rcases isEmpty_or_nonempty L with hL | ⟨⟨y₀⟩⟩
  · let _ : ChartedSpace (EuclideanSpace ℝ (Fin m)) L := ChartedSpace.empty _ _
    exact finiteDimensional_absH k L (EuclideanSpace ℝ (Fin m)) q
  have : Nonempty M := ⟨y₀⟩
  obtain ⟨n, j, hj, hjc, hji⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 m) (M := M)
  have hje : IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ j :=
    ⟨hj.isImmersion_of_injective_mfderiv (by simp) hji, hjc.isEmbedding⟩
  obtain ⟨O, r, hO⟩ := exists_isOrthogonalRetraction (I := 𝓡 m) (T := (id : M → M))
    (σ := .id ℝ (EuclideanSpace ℝ (Fin n))) (fun _ => rfl) contMDiff_id (fun _ => rfl)
    (fun _ => rfl) hje fun _ => rfl
  classical
  let r' : EuclideanSpace ℝ (Fin n) → L := fun v => if hv : r v ∈ L then ⟨r v, hv⟩ else y₀
  have hLo : IsOpen L := isOpen_lt hg.continuous continuous_const
  have hO' : IsOpen (O ∩ r ⁻¹' L) := hO.contMDiffOn.continuousOn.isOpen_inter_preimage hO.isOpen hLo
  have hr' : ∀ v ∈ O ∩ r ⁻¹' L, (r' v : M) = r v := fun v hv => by
    change ((if hv : r v ∈ L then (⟨r v, hv⟩ : L) else y₀ : L) : M) = r v
    rw [dite_eq_left (show r v ∈ L from hv.2)]
  have hK : IsCompact (j '' {y | g y ≤ -δ}) :=
    (isClosed_le hg.continuous continuous_const).isCompact.image hj.continuous
  have hKL : ∀ y, g y ≤ -δ → j y ∈ O ∩ r ⁻¹' L := fun y hy => ⟨hO.apply_mem y, by
    rw [mem_preimage, hO.retr_apply]
    change g y < δ
    linarith⟩
  refine finiteDimensional_absH_of_compression hO' hK (by rintro _ ⟨y, hy, rfl⟩; exact hKL y hy)
    (θ := fun y : L => j (ψ y)) (by fun_prop) (r := r') ?_ (g := ψ) (fun y => Subtype.ext ?_) ⟨H⟩
    (fun y => ⟨ψ y, (hψ y).le, rfl⟩) q
  · refine continuousOn_iff_continuous_domRestrict.2 (continuous_induced_rng.2 ?_)
    have h1 := hO.contMDiffOn.continuousOn.mono (inter_subset_left (s := O) (t := r ⁻¹' L))
    exact (continuousOn_iff_continuous_domRestrict.1 h1).congr fun v => (hr' v v.2).symm
  · exact (hr' _ (hKL _ (hψ y).le)).trans (hO.retr_apply _)

end TopComb.NormalFieldCuts
