module

public import TopComb.MW.LinearFrame.Bridge.Vertical
public import TopComb.MW.LinearFrame.Bridge.Assemble

@[expose] public section

/-!
# The new sliced configuration after one surgery (the surgery-step bridge)

The push lemma, in `SlicedConfig` coordinates. From the straightened data
`D = exists_surgeryData …`, a local model `Θ` (`LMLFConclusion`) and the model swap (`SwapStmt`),
`exists_newConfig` builds `S′`:

* `S′.F i = T′ b ∘ fᵢ*` (`fᵢ*` the new sheet of `NewSheet.lean`), the other sheets unchanged;
* the same level `b`, a smaller radius `δ′` (the new sheet is vertical over `ψ(W)`,
  `Vertical.lean`);
* unchanged on the boundary sphere, unchanged pairwise intersections (the model misses `others`),
  and `Ξ ⊆ M′ᵢ` (the model misses `Ξ × 0`).
-/

noncomputable section

open Set Metric Module TopComb.MW.L4

namespace TopComb.MW.LinearFrame

open Model

variable {q s c k : ℕ} {n : Fin q → ℕ}

/-- **The new sliced configuration.** -/
theorem exists_newConfig (S : SlicedConfig q s c n) (i : Fin q) (hc0 : 0 < c)
    {Ξ : Set (Fin s → ℝ)} (D : SurgeryData (s + c) (n i) s k)
    (hDfi : D.fi = fun x => T S.b (S.F i x)) (hDothers : D.others = T S.b '' othersOf S i)
    (hDΞ : D.Ξ = (Ξ ∪ MoOf S i) ×ˢ {0}) (hΞM : Ξ ⊆ S.M i)
    {Θ : D.ModelPt → (Fin s → ℝ) × (Fin (s + c - s) → ℝ)}
    {ΘQ : (Fin (k + 1) → ℝ) × (Fin D.q' → ℝ) × (Fin D.β → ℝ) → Fin s → ℝ}
    {ψ : ℝ × (Fin D.ca → ℝ) →ₗ[ℝ] Fin (s + c - s) → ℝ}
    {ρ : PLEquiv (CubeBd (k + 1)) (CubeBd (k + 1))}
    (hLM : LMLFConclusion D Θ ΘQ ψ ρ) (hswap : SwapStmt k D.q' D.ca D.β) :
    ∃ S' : SlicedConfig q s c n, S'.b = S.b ∧ S'.δ ≤ S.δ ∧ (∀ j, j ≠ i → S'.F j = S.F j) ∧
      EqOn (S'.F i) (S.F i) (sphere 0 1) ∧
      (∀ j, j ≠ i → S'.F i '' Cube (n i) ∩ S'.F j '' Cube (n j) =
        S.F i '' Cube (n i) ∩ S.F j '' Cube (n j)) ∧
      Ξ ⊆ S'.M i ∧
      S'.F i '' Cube (n i) = T' S.b '' (Θ '' (Pstar k D.q' D.ca D.β (-1 / 4) ∩
        modelBox k D.q' D.ca D.β) ∪ (D.fi '' Cube (n i) \ Θ '' modelBox k D.q' D.ca D.β)) := by
  classical
  obtain ⟨hΘpl, hΘi, hΘb, hP, -, hdisj, -, -, hΘ3, hΘ4⟩ := hLM
  obtain ⟨φ, hφpl, hφi, hφim, hφid⟩ := hswap
  obtain ⟨g, hg, hgΘ⟩ := exists_plInverse hΘpl hΘi
  have hb : ‖S.b‖ < 1 := mem_ball_zero_iff.1 (S.ball_sub (mem_closedBall_self S.δ_pos.le))
  have hwr := D.whitney_r
  have hwi := D.whitney_i
  have hpair := D.pair
  have hdim : finrank ℝ D.ModelPt = finrank ℝ ((Fin s → ℝ) × (Fin (s + c - s) → ℝ)) := by
    rw [finrank_pt, Module.finrank_prod, finrank_fin_fun, finrank_fin_fun]
    simp only [SurgeryData.q', SurgeryData.ca, SurgeryData.β]
    omega
  have hopen := isOpen_image_interior hΘpl hΘi hdim
  have hcupV : cupE k D.q' D.ca D.β (-1 / 4) ⊆ modelBox k D.q' D.ca D.β :=
    cupE_subset_interior_modelBox.trans interior_subset
  have hcpt : IsCompact (Θ '' cupE k D.q' D.ca D.β (-1 / 4)) :=
    isCompact_cupE.image_of_continuousOn (hΘpl.continuousOn.mono hcupV)
  have hφV : φ '' (P0 k D.q' D.ca D.β ∩ modelBox k D.q' D.ca D.β) ⊆ modelBox k D.q' D.ca D.β := by
    rw [hφim]; exact inter_subset_right
  set NS := newSheet D.fi Θ g φ with hNS
  have hNSpl := isPiecewiseAffineOn_newSheet D.fi_pl hΘpl hg hgΘ hP hφpl hφV hφid hopen hcpt
  have hNSi := injOn_newSheet D.fi_inj hΘi hgΘ hP hφi hφim hφid
  obtain ⟨hNSm, hNSp⟩ := newSheet_proper D.fi_maps D.fi_proper hΘb hgΘ hP hφi hφim hφid
  have hNSim := image_newSheet hΘi hgΘ hP hφim hφid
  -- the window `ψ(W)` is open
  have hψi := psi_injective hΘi hΘ3
  have hψs : Function.Surjective ψ := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hψi
    rw [Module.finrank_prod, finrank_fin_fun, finrank_fin_fun, Module.finrank_self]
    simp only [SurgeryData.ca]
    omega
  have hWo : IsOpen (Wwin D.ca) :=
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hψo : IsOpen (ψ '' Wwin D.ca) := ψ.isOpenMap_of_finiteDimensional hψs _ hWo
  have hld : Continuous (fun u => vcast (s := s) (levelDown S.b u)) :=
    (vcastL (s := s) (c := c)).continuous.comp
      (continuousOn_univ.1 (isPiecewiseAffineOn_levelDown S.b).continuousOn)
  have hO := hψo.preimage hld
  have hbO : S.b ∈ (fun u => vcast (s := s) (levelDown S.b u)) ⁻¹' (ψ '' Wwin D.ca) := by
    show vcast (levelDown S.b S.b) ∈ ψ '' Wwin D.ca
    rw [levelDown_self hb hc0, vcast_zero]
    exact ⟨0, ⟨by simp, by simp⟩, map_zero ψ⟩
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO S.b hbO
  set δ' := min (ε / 2) S.δ
  have hδ' : 0 < δ' := lt_min (by positivity) S.δ_pos
  have hδ'ε : closedBall S.b δ' ⊆ ball S.b ε := closedBall_subset_ball
    (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  -- the new sheet in the original coordinates
  set Fi : (Fin (n i) → ℝ) → (Fin s → ℝ) × (Fin c → ℝ) := fun x => T' S.b (NS x) with hFi
  have hFiim : Fi '' Cube (n i) = T' S.b '' (NS '' Cube (n i)) := (image_image _ _ _).symm
  set F' := Function.update S.F i Fi with hF'
  have hF'i : F' i = Fi := Function.update_self _ _ _
  have hF'j : ∀ j, j ≠ i → F' j = S.F j := fun j hj => Function.update_of_ne hj _ _
  -- verticality of the new sheet
  have hvertNew : ∀ x ∈ closedBall (0 : Fin s → ℝ) 1, ∀ u ∈ closedBall S.b δ',
      ((x, u) ∈ Fi '' Cube (n i) ↔ (x, S.b) ∈ Fi '' Cube (n i)) := by
    intro x hx u hu
    obtain ⟨w, hw, hwu⟩ := hεO (hδ'ε hu)
    rw [hFiim, mem_T'_image_iff hb hc0, mem_T'_image_iff hb hc0, T_level hb hc0, hNSim]
    have e1 : T S.b (x, u) = (x, ψ w) := by simp only [T]; rw [hwu]
    have e0 : ((x, 0) : (Fin s → ℝ) × (Fin (s + c - s) → ℝ)) = (x, ψ 0) := by rw [map_zero]
    have h0W : (0 : ℝ × (Fin D.ca → ℝ)) ∈ Wwin D.ca := ⟨by simp, by simp⟩
    rw [e1, e0]
    exact ⟨vert_transfer hΘi hΘ3 hΘ4 hx hw h0W, vert_transfer hΘi hΘ3 hΘ4 hx h0W hw⟩
  refine ⟨{
    F := F'
    b := S.b
    δ := δ'
    δ_pos := hδ'
    ball_sub := (closedBall_subset_closedBall (min_le_right _ _)).trans S.ball_sub
    pl := fun j => by
      by_cases hj : j = i
      · subst hj
        rw [hF'i]
        exact (isPiecewiseAffineOn_T' S.b).comp hNSpl (mapsTo_univ _ _)
      · rw [hF'j j hj]; exact S.pl j
    inj := fun j => by
      by_cases hj : j = i
      · subst hj
        rw [hF'i]
        exact (T'_injective hb hc0).comp_injOn hNSi
      · rw [hF'j j hj]; exact S.inj j
    proper := fun j => by
      by_cases hj : j = i
      · subst hj
        rw [hF'i]
        refine ⟨fun x hx => mem_closedBall_zero_iff.2
          (norm_T'_le hb (mem_closedBall_zero_iff.1 (hNSm hx))), fun x hx => ?_⟩
        rw [mem_sphere_zero_iff_norm, norm_T'_eq_one_iff hb hc0
          (mem_closedBall_zero_iff.1 (hNSm hx)), ← mem_sphere_zero_iff_norm]
        exact hNSp x hx
      · rw [hF'j j hj]; exact S.proper j
    vert := fun j => by
      by_cases hj : j = i
      · subst hj
        rw [hF'i]
        exact hvertNew
      · rw [hF'j j hj]
        exact fun x hx u hu => S.vert j x hx u
          (closedBall_subset_closedBall (min_le_right _ _) hu) }, rfl, min_le_right _ _,
    hF'j, ?_, ?_, ?_, ?_⟩
  · -- unchanged on the sphere
    intro x hx
    show F' i x = S.F i x
    rw [hF'i]
    have hfx : D.fi x ∈ sphere (0 : (Fin s → ℝ) × (Fin (s + c - s) → ℝ)) 1 :=
      (D.fi_proper x (sphere_subset_closedBall hx)).2 hx
    have hA : D.fi x ∉ Θ '' interior (modelBox k D.q' D.ca D.β) := fun h => by
      have := hΘb (image_mono interior_subset h)
      exact absurd (mem_sphere_zero_iff_norm.1 hfx) (ne_of_lt (mem_ball_zero_iff.1 this))
    show T' S.b (newSheet D.fi Θ g φ x) = S.F i x
    simp only [newSheet, hA, ite_false]
    rw [hDfi]
    exact T'_T hb _
  · -- intersections
    intro j hj
    show F' i '' Cube (n i) ∩ F' j '' Cube (n j) = _
    rw [hF'i, hF'j j hj, hFiim]
    have hσj : S.F j '' Cube (n j) = T' S.b '' (T S.b '' (S.F j '' Cube (n j))) := by
      rw [image_image]; simp [T'_T hb]
    have hσi : S.F i '' Cube (n i) = T' S.b '' (D.fi '' Cube (n i)) := by
      rw [hDfi, image_image]; simp [T'_T hb]
    rw [hσj, hσi, ← image_inter (T'_injective hb hc0), ← image_inter (T'_injective hb hc0)]
    congr 1
    have hdj : Disjoint (T S.b '' (S.F j '' Cube (n j))) (Θ '' modelBox k D.q' D.ca D.β) := by
      rw [Set.disjoint_left]
      rintro y ⟨z, hz, rfl⟩ hyΘ
      refine Set.disjoint_left.1 hdisj hyΘ (Or.inl ?_)
      rw [hDothers]
      exact ⟨z, mem_iUnion₂.2 ⟨j, hj, hz⟩, rfl⟩
    rw [hNSim]
    ext y
    simp only [mem_inter_iff, mem_union, mem_sdiff]
    constructor
    · rintro ⟨h | ⟨h1, -⟩, h2⟩
      · exact absurd (image_mono inter_subset_right h) (Set.disjoint_left.1 hdj h2)
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inr ⟨h1, Set.disjoint_left.1 hdj h2⟩, h2⟩
  · -- `Ξ ⊆ M′ᵢ`
    intro x hx
    show (x, S.b) ∈ F' i '' Cube (n i)
    rw [hF'i, hFiim, mem_T'_image_iff hb hc0, T_level hb hc0, hNSim]
    right
    refine ⟨?_, fun h => ?_⟩
    · obtain ⟨y, hy, hyx⟩ := hΞM hx
      exact ⟨y, hy, by rw [hDfi]; simp only; rw [hyx, T_level hb hc0]⟩
    · have : ((x, 0) : (Fin s → ℝ) × (Fin (s + c - s) → ℝ)) ∈ D.others ∪ D.Ξ := by
        right; rw [hDΞ]; exact ⟨Or.inl hx, rfl⟩
      exact Set.disjoint_left.1 hdisj h this
  · show F' i '' Cube (n i) = _
    rw [hF'i, hFiim, hNSim]

end TopComb.MW.LinearFrame
