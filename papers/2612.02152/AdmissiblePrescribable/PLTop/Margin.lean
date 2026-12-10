module

public import AdmissiblePrescribable.PLTop.Homotopy

@[expose] public section

/-!
# Margin and localization

Steps 1 and 5 of the finger-crossing proof of [paper, Lemma 5.1] (the steps are listed in
`PLTop/Finger.lean`).

*Margin.* A general-position map `f` has no coincidences on the cells of dimension `< (r-1)d`.
Their products of closed faces are compact, so `f` keeps them apart by a margin `m > 0`: for every
point `x` of such a product and every `z ∈ ℝ^d`, some `f xₖ` is at distance `≥ m` from `z`
(`exists_margin_of_continuousOn`, `IsGP.exists_margin`). In particular, a map uniformly closer to
`f` than `m` has no coincidences there either (`interPts_eq_empty_of_dist_lt`).

*Localization.* Let `h` be a map such that every point moved by at least `m` lands in a region
`U`, and every point that lands in `U` lies in one of the cones `K_{≥μⱼ}` of a cell `μ` of
dimension `(r-1)d - 1`. A coincidence of `h` on a cell `τ` of dimension `< (r-1)d` has a common
value `z`. By the margin, some point of it is moved by at least `m`, so `z ∈ U` and all its points
lie in the cones. The slot argument then puts `τ` in the orbit of `μ`
(`interPts_eq_empty_of_margin`).
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r N d : ℕ}

/-- A closed face is compact. -/
theorem isCompact_closedFace (σ : Finset (Fin (N + 1))) : IsCompact (face σ) := by
  have hcl : IsClosed (face σ) := by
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
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    hcl fun x hx v _ => ⟨hx.1.1 v, Simplex_le_one hx.1 v⟩

/-- `|K|` is the union of the closed faces of `K`. -/
theorem Cx.space_eq_biUnion_face (K : Cx N) : K.space = ⋃ σ ∈ K.faces, face σ := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · intro hx
    exact ⟨supp x, hx.2.2, ⟨⟨hx.1, hx.2.1⟩, subset_rfl⟩⟩
  · rintro ⟨σ, hσ, hx⟩
    exact face_subset_space hσ hx

/-- `|K|` is compact. -/
theorem Cx.isCompact_space (K : Cx N) : IsCompact K.space := by
  rw [K.space_eq_biUnion_face]
  exact (Set.toFinite K.faces).isCompact_biUnion fun σ _ => isCompact_closedFace σ

/-- **Margin** (step 1 of the finger-crossing proof). Let `f` be continuous on `|K|`, and let `S`
be a set of tuples of faces of `K` on which `f` has no coincidences. Then there is `m > 0` such
that for every `x ∈ τ₁ × ⋯ × τ_r`, `τ ∈ S`, and every `z ∈ ℝ^d`, some `f xₖ` is at distance
`≥ m` from `z`. -/
theorem exists_margin_of_continuousOn {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f K.space)
    (S : Set (Fin r → Finset (Fin (N + 1))))
    (hS : ∀ τ ∈ S, (∀ i, τ i ∈ K.faces) ∧ interPts f τ = ∅) :
    ∃ m > 0, ∀ τ ∈ S, ∀ x : Fin r → Fin (N + 1) → ℝ, (∀ i, x i ∈ face (τ i)) →
      ∀ z : Fin d → ℝ, ∃ k, m ≤ dist z (f (x k)) := by
  have hτ : ∀ τ : Fin r → Finset (Fin (N + 1)), ∃ m > 0, τ ∈ S →
      ∀ x : Fin r → Fin (N + 1) → ℝ, (∀ i, x i ∈ face (τ i)) →
        ∀ z : Fin d → ℝ, ∃ k, m ≤ dist z (f (x k)) := by
    intro τ
    by_cases hτS : τ ∈ S
    swap
    · exact ⟨1, one_pos, fun h => absurd h hτS⟩
    obtain ⟨hfaces, hempty⟩ := hS τ hτS
    let C : Set (Fin r → Fin (N + 1) → ℝ) := Set.univ.pi fun i => face (τ i)
    have hC : IsCompact C := isCompact_univ_pi fun i => isCompact_closedFace (τ i)
    have hCK : ∀ x ∈ C, ∀ i, x i ∈ K.space := fun x hx i =>
      face_subset_space (hfaces i) (hx i (Set.mem_univ i))
    let s : (Fin r → Fin (N + 1) → ℝ) → ℝ := fun x => ∑ i, ∑ j, ‖f (x i) - f (x j)‖
    have hfi : ∀ i, ContinuousOn (fun x : Fin r → Fin (N + 1) → ℝ => f (x i)) C := fun i =>
      hf.comp (continuous_apply i).continuousOn fun x hx => hCK x hx i
    have hs : ContinuousOn s C := continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => ((hfi i).sub (hfi j)).norm
    have hCne : C.Nonempty := by
      refine Set.univ_pi_nonempty_iff.2 fun i => ?_
      obtain ⟨v, hv⟩ := K.nonempty_of_mem _ (hfaces i)
      exact ⟨Pi.single v 1, ⟨fun w => by
        by_cases h : w = v
        · subst h; simp
        · simp [h], by simp⟩, fun w hw => by
          by_contra h
          exact mem_supp.1 hw (by simp [show w ≠ v from fun e => h (e ▸ hv)])⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hC.exists_isMinOn hCne hs
    have hpos : 0 < s x₀ := by
      rcases (show 0 ≤ s x₀ from sum_nonneg fun i _ => sum_nonneg fun j _ =>
        norm_nonneg _).lt_or_eq with h | h
      · exact h
      exfalso
      have hx : x₀ ∈ interPts f τ := by
        refine ⟨fun i => hx₀ i (Set.mem_univ i), fun i j => ?_⟩
        have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ =>
          norm_nonneg _).1 h.symm i (mem_univ i)
        have h2 := (sum_eq_zero_iff_of_nonneg fun j _ => norm_nonneg _).1 h1 j (mem_univ j)
        exact sub_eq_zero.1 (norm_eq_zero.1 h2)
      rw [hempty] at hx
      exact hx
    have hr : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h
        exact absurd (show s x₀ = 0 by simp [s]) hpos.ne'
      · exact h
    have hrr : (0 : ℝ) < 2 * r * r := by
      have : (0 : ℝ) < r := Nat.cast_pos.2 hr
      positivity
    refine ⟨s x₀ / (2 * r * r), div_pos hpos hrr, fun _ x hx z => ?_⟩
    by_contra hcon
    push Not at hcon
    have hxC : x ∈ C := fun i _ => hx i
    have hterm : ∀ i j, ‖f (x i) - f (x j)‖ < 2 * (s x₀ / (2 * r * r)) := fun i j => by
      have h1 := hcon i
      have h2 := hcon j
      rw [dist_eq_norm] at h1 h2
      calc ‖f (x i) - f (x j)‖ ≤ ‖f (x i) - z‖ + ‖z - f (x j)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖z - f (x i)‖ + ‖z - f (x j)‖ := by rw [norm_sub_rev (f (x i))]
        _ < s x₀ / (2 * r * r) + s x₀ / (2 * r * r) := add_lt_add h1 h2
        _ = 2 * (s x₀ / (2 * r * r)) := by ring
    have hlt : s x < s x₀ := by
      have hne : (univ : Finset (Fin r)).Nonempty := univ_nonempty_iff.2 ⟨⟨0, hr⟩⟩
      calc s x < ∑ _i : Fin r, ∑ _j : Fin r, 2 * (s x₀ / (2 * r * r)) :=
            sum_lt_sum_of_nonempty hne fun i _ => sum_lt_sum_of_nonempty hne fun j _ => hterm i j
        _ = s x₀ := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
    exact absurd (hmin hxC) (not_le.2 hlt)
  choose m hm hmS using hτ
  have hne : (univ : Finset (Fin r → Finset (Fin (N + 1)))).Nonempty := univ_nonempty
  refine ⟨univ.inf' hne m, (lt_inf'_iff hne).2 fun τ _ => hm τ, fun τ hτS x hx z => ?_⟩
  obtain ⟨k, hk⟩ := hmS τ hτS x hx z
  exact ⟨k, (inf'_le m (mem_univ τ)).trans hk⟩

/-- The margin of a general-position map on the cells of dimension `< (r-1)d`. -/
theorem IsGP.exists_margin {K : Cx N} {dd : Fin r → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsGP K dd f) :
    ∃ m > 0, ∀ τ, IsPiCell K dd τ → prodDim τ < (r - 1) * d →
      ∀ x : Fin r → Fin (N + 1) → ℝ, (∀ i, x i ∈ face (τ i)) →
        ∀ z : Fin d → ℝ, ∃ k, m ≤ dist z (f (x k)) := by
  obtain ⟨m, hm, h⟩ :=
    exists_margin_of_continuousOn hf.2.1 {τ | IsPiCell K dd τ ∧ prodDim τ < (r - 1) * d}
      fun τ hτ => ⟨hτ.1.1, hf.2.2.1 τ hτ.1 hτ.2⟩
  exact ⟨m, hm, fun τ hτ hdim => h τ ⟨hτ, hdim⟩⟩

/-- A map uniformly closer to `f` than the margin has no coincidences. -/
theorem interPts_eq_empty_of_dist_lt {K : Cx N} {f g : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {τ : Fin r → Finset (Fin (N + 1))} (hτ : ∀ i, τ i ∈ K.faces) {m : ℝ}
    (hm : ∀ x : Fin r → Fin (N + 1) → ℝ, (∀ i, x i ∈ face (τ i)) →
      ∀ z : Fin d → ℝ, ∃ k, m ≤ dist z (f (x k)))
    (hg : ∀ p ∈ K.space, dist (g p) (f p) < m) : interPts g τ = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨k₀, -⟩ := hm x hx.1 0
  obtain ⟨k, hk⟩ := hm x hx.1 (g (x k₀))
  rw [hx.2 k₀ k] at hk
  exact absurd (hg (x k) (face_subset_space (hτ k) (hx.1 k))) (not_lt.2 hk)

/-- **Localization, margin form** (step 5 of the finger-crossing proof). Let `μ` be a cell of
dimension `(r-1)d - 1` and `m` a margin of `f` on the cell `τ` of dimension `< (r-1)d`. Suppose
every point of `|K|` moved by `h` by at least `m` lands in `U`, and every point of `|K|` that `h`
maps into `U` lies in a cone `K_{≥μⱼ}`. If `τ` is not in the orbit of `μ`, then `h` has no
coincidence on `τ`. -/
theorem interPts_eq_empty_of_margin {K : Cx N} {dd : Fin r → ℕ}
    {f h : (Fin (N + 1) → ℝ) → Fin d → ℝ} {μ τ : Fin r → Finset (Fin (N + 1))}
    (hμ : IsCell K dd ((r - 1) * d - 1) μ) (hτ : IsPiCell K dd τ)
    (hdim : prodDim τ + 1 ≤ (r - 1) * d) (horb : ∀ π : Equiv.Perm (Fin r), tupAct π μ ≠ τ)
    {m : ℝ} (hm : ∀ x : Fin r → Fin (N + 1) → ℝ, (∀ i, x i ∈ face (τ i)) →
      ∀ z : Fin d → ℝ, ∃ k, m ≤ dist z (f (x k)))
    {U : Set (Fin d → ℝ)} (hfar : ∀ p ∈ K.space, m ≤ dist (h p) (f p) → h p ∈ U)
    (hU : ∀ p ∈ K.space, h p ∈ U → ∃ j, p ∈ upCone (μ j)) : interPts h τ = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hxK : ∀ k, x k ∈ K.space := fun k => face_subset_space (hτ.1 k) (hx.1 k)
  obtain ⟨k₀, -⟩ := hm x hx.1 0
  obtain ⟨k, hk⟩ := hm x hx.1 (h (x k₀))
  rw [hx.2 k₀ k] at hk
  have hkU := hfar (x k) (hxK k) hk
  obtain ⟨π, hπ⟩ := exists_tupAct_eq_of_forall_mem_upCone hμ hτ hdim hx fun j =>
    hU (x j) (hxK j) (by rw [hx.2 j k]; exact hkU)
  exact horb π hπ

end AdmissiblePrescribable

end
