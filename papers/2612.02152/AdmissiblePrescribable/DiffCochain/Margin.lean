module

public import AdmissiblePrescribable.DiffCochain.Cross

@[expose] public section

/-!
# Compactness margins

For general-position `f, g` and a homotopy `H : f ≃ g` with no crossings over the cells of
dimension `≤ md - 2`, there is `δ > 0` (`exists_margin`) with
* `δ ≤ ‖tgt f y‖` and `δ ≤ ‖tgt g y‖` on the closed cells of dimension `≤ md - 1`;
* `δ ≤ ‖Kt H t y‖` for `t ∈ [0, 1]` on the closed cells of dimension `≤ md - 2`.

The closed cells are compact, and there are finitely many of them.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

namespace DiffCochain

open Obstruction

variable {N m d : ℕ}

/-! ### Compactness -/

theorem isClosed_face' (σ : Finset (Fin (N + 1))) : IsClosed (face σ) := by
  have h : face σ = Simplex N ∩ ⋂ v, ⋂ (_ : v ∉ σ), {x : Fin (N + 1) → ℝ | x v = 0} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hx, hs⟩
      exact ⟨hx, fun v hv => notMem_supp.1 fun h => hv (hs h)⟩
    · rintro ⟨hx, h0⟩
      exact ⟨hx, fun v hv => Classical.byContradiction fun h => mem_supp.1 hv (h0 v h)⟩
  rw [h]
  exact (isClosed_Simplex N).inter (isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply v) continuous_const)

theorem isCompact_face' (σ : Finset (Fin (N + 1))) : IsCompact (face σ) :=
  ((isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_Simplex N) fun _ hx v _ => ⟨hx.1 v, Simplex_le_one hx v⟩).of_isClosed_subset
    (isClosed_face' σ) (face_subset_Simplex σ)

/-- The closed cell `ν₀ × ⋯ × ν_m`. -/
def cellSet {r : ℕ} (ν : Fin r → Finset (Fin (N + 1))) : Set (Fin r → Fin (N + 1) → ℝ) :=
  Set.univ.pi fun i => face (ν i)

theorem mem_cellSet {r : ℕ} {ν : Fin r → Finset (Fin (N + 1))} {y : Fin r → Fin (N + 1) → ℝ} :
    y ∈ cellSet ν ↔ ∀ i, y i ∈ face (ν i) := by
  simp [cellSet]

theorem isCompact_cellSet {r : ℕ} (ν : Fin r → Finset (Fin (N + 1))) : IsCompact (cellSet ν) :=
  isCompact_univ_pi fun _ => isCompact_face' _

/-- A continuous nonvanishing function on a compact set is bounded away from `0`. -/
theorem exists_pos_le_norm {X E : Type*} [TopologicalSpace X] [SeminormedAddCommGroup E]
    {C : Set X} (hC : IsCompact C) {F : X → E} (hF : ContinuousOn F C)
    (hne : ∀ x ∈ C, ‖F x‖ ≠ 0) : ∃ δ > 0, ∀ x ∈ C, δ ≤ ‖F x‖ := by
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · exact ⟨1, one_pos, fun _ h => h.elim⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hC.exists_isMinOn hCne (continuous_norm.comp_continuousOn hF)
  exact ⟨‖F x₀‖, lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hne x₀ hx₀)), fun x hx => hmin hx⟩

/-- A uniform positive bound for finitely many antitone conditions. -/
theorem exists_pos_forall {ι : Type*} [Fintype ι] (P : ι → ℝ → Prop)
    (hmono : ∀ i δ δ', 0 < δ' → δ' ≤ δ → P i δ → P i δ') (h : ∀ i, ∃ δ > 0, P i δ) :
    ∃ δ > 0, ∀ i, P i δ := by
  classical
  choose δf hδf hP using h
  set S := insert (1 : ℝ) (univ.image δf)
  have hS : S.Nonempty := insert_nonempty _ _
  have hpos : ∀ x ∈ S, 0 < x := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact one_pos
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      exact hδf i
  refine ⟨S.min' hS, hpos _ (min'_mem _ _), fun i => hmono i (δf i) _ (hpos _ (min'_mem _ _))
    (min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))) (hP i)⟩

/-! ### The margins -/

variable {K : Cx N} {dd : Fin (m + 1) → ℕ} {f g : (Fin (N + 1) → ℝ) → Fin d → ℝ}
  {H : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ}

theorem cellSet_subset_space {ν : Fin (m + 1) → Finset (Fin (N + 1))} (hν : IsPiCell K dd ν)
    {y : Fin (m + 1) → Fin (N + 1) → ℝ} (hy : y ∈ cellSet ν) (i : Fin (m + 1)) :
    y i ∈ K.space :=
  face_subset_space (hν.1 i) (mem_cellSet.1 hy i)

/-- A general-position map has no coincidences on the closed cells of dimension `< md`,
uniformly. -/
theorem exists_margin_gp (hf : IsGP K dd f) :
    ∃ δ > 0, ∀ ν, IsPiCell K dd ν → prodDim ν + 1 ≤ m * d → ∀ y ∈ cellSet ν, δ ≤ ‖tgt f y‖ := by
  refine exists_pos_forall (fun ν δ => IsPiCell K dd ν → prodDim ν + 1 ≤ m * d →
    ∀ y ∈ cellSet ν, δ ≤ ‖tgt f y‖) (fun ν δ δ' _ hle h h1 h2 y hy => hle.trans (h h1 h2 y hy))
    fun ν => ?_
  by_cases hν : IsPiCell K dd ν ∧ prodDim ν + 1 ≤ m * d
  · have hc : ContinuousOn (tgt f) (cellSet ν) := by
      have hi : ∀ i, ContinuousOn (fun y : Fin (m + 1) → Fin (N + 1) → ℝ => f (y i)) (cellSet ν) :=
        fun i => hf.2.1.comp (continuous_apply i).continuousOn
          fun y hy => cellSet_subset_space hν.1 hy i
      exact continuousOn_pi.2 fun p => ((continuous_apply _).comp_continuousOn (hi _)).sub
        ((continuous_apply _).comp_continuousOn (hi _))
    have hne : ∀ y ∈ cellSet ν, ‖tgt f y‖ ≠ 0 := by
      intro y hy h0
      have hmem : y ∈ interPts f ν := ⟨mem_cellSet.1 hy, (tgt_eq_zero_iff f y).1 (norm_eq_zero.1 h0)⟩
      rw [hf.2.2.1 ν hν.1 (by simp only [Nat.add_sub_cancel]; omega)] at hmem
      exact hmem
    obtain ⟨δ, hδ, hδ'⟩ := exists_pos_le_norm (isCompact_cellSet ν) hc hne
    exact ⟨δ, hδ, fun _ _ => hδ'⟩
  · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hν⟩

/-- The homotopy has no crossings over the closed cells of dimension `≤ md - 2`, uniformly. -/
theorem exists_margin_low (hH : IsHomotopyOn K H f g)
    (hlow : ∀ ν, IsPiCell K dd ν → prodDim ν + 2 ≤ m * d → homInterPts H ν = ∅) :
    ∃ δ > 0, ∀ ν, IsPiCell K dd ν → prodDim ν + 2 ≤ m * d →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ cellSet ν, δ ≤ ‖Kt H t y‖ := by
  refine exists_pos_forall (fun ν δ => IsPiCell K dd ν → prodDim ν + 2 ≤ m * d →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ cellSet ν, δ ≤ ‖Kt H t y‖)
    (fun ν δ δ' _ hle h h1 h2 t ht y hy => hle.trans (h h1 h2 t ht y hy)) fun ν => ?_
  by_cases hν : IsPiCell K dd ν ∧ prodDim ν + 2 ≤ m * d
  · have hc : ContinuousOn (fun p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) => Kt H p.1 p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ cellSet ν) := by
      have hi : ∀ i, ContinuousOn (fun p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) => H p.1 (p.2 i))
          (Set.Icc (0 : ℝ) 1 ×ˢ cellSet ν) :=
        fun i => hH.1.comp (f := fun p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) => (p.1, p.2 i))
          (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)).continuousOn
          fun p (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ cellSet ν) => ⟨hp.1, cellSet_subset_space hν.1 hp.2 i⟩
      exact continuousOn_pi.2 fun p => ((continuous_apply _).comp_continuousOn (hi _)).sub
        ((continuous_apply _).comp_continuousOn (hi _))
    have hne : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ cellSet ν, ‖Kt H p.1 p.2‖ ≠ 0 := by
      rintro ⟨t, y⟩ ⟨ht, hy⟩ h0
      have hmem : (t, y) ∈ homInterPts H ν :=
        ⟨ht, mem_cellSet.1 hy, (tgt_eq_zero_iff (H t) y).1 (norm_eq_zero.1 h0)⟩
      rw [hlow ν hν.1 hν.2] at hmem
      exact hmem
    obtain ⟨δ, hδ, hδ'⟩ := exists_pos_le_norm ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_cellSet ν)) hc hne
    exact ⟨δ, hδ, fun _ _ t ht y hy => hδ' (t, y) ⟨ht, hy⟩⟩
  · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hν⟩

/-- **The margins** for `f`, `g` and `H`. -/
theorem exists_margin (hf : IsGP K dd f) (hg : IsGP K dd g) (hH : IsHomotopyOn K H f g)
    (hlow : ∀ ν, IsPiCell K dd ν → prodDim ν + 2 ≤ m * d → homInterPts H ν = ∅) :
    ∃ δ > 0,
      (∀ ν, IsPiCell K dd ν → prodDim ν + 1 ≤ m * d → ∀ y ∈ cellSet ν, δ ≤ ‖tgt f y‖) ∧
      (∀ ν, IsPiCell K dd ν → prodDim ν + 1 ≤ m * d → ∀ y ∈ cellSet ν, δ ≤ ‖tgt g y‖) ∧
      (∀ ν, IsPiCell K dd ν → prodDim ν + 2 ≤ m * d →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ cellSet ν, δ ≤ ‖Kt H t y‖) := by
  obtain ⟨δ₁, h₁, hf'⟩ := exists_margin_gp hf
  obtain ⟨δ₂, h₂, hg'⟩ := exists_margin_gp hg
  obtain ⟨δ₃, h₃, hH'⟩ := exists_margin_low hH hlow
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min h₁ (lt_min h₂ h₃), fun ν h1 h2 y hy => ?_,
    fun ν h1 h2 y hy => ?_, fun ν h1 h2 t ht y hy => ?_⟩
  · exact (min_le_left _ _).trans (hf' ν h1 h2 y hy)
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (hg' ν h1 h2 y hy)
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (hH' ν h1 h2 t ht y hy)

end DiffCochain

end AdmissiblePrescribable

end
