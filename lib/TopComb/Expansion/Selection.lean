module

public import TopComb.Expansion.Overlap

/-!
# The topological overlap theorem for the simplex and a topological first selection lemma

For every `d` there is `c > 0` such that for all `N ≥ d` and every continuous map `f` from the
`d`-skeleton of the simplex with `N + 1` vertices to `ℝ^d` there is a point that lies in the images
of at least `c · C(N + 1, d + 1)` of the `d`-faces (`topological_first_selection`). For affine maps
this is the first selection lemma (Boros–Füredi for `d = 2`, I. Bárány 1982 in general); the
continuous form is due to M. Gromov, *Singularities, expanders and topology of maps, Part 2* (2010).

`exists_point_fraction_gt` has an explicit constant: each `μ` with
`3^(d²) (μ + d³ (d + 1) / (N + 1)) < 1` is a lower bound for the fraction of the `d`-faces, so that
the lower bound tends to `3^(-d²)` for `N → ∞`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Expansion

variable {N d : ℕ}

theorem faceSet_skel_full (N d : ℕ) :
    faceSet ((Cx.full N).skel d) = skeleton (Fin (N + 1)) (d + 1) := by
  ext s
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [faceSet, mem_skeleton]
  · rw [mem_faceSet_of_nonempty hs, mem_skeleton]
    exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩

theorem facesFin_skeleton {α : Type*} [Fintype α] {n m : ℕ} (hn : n ≤ m) :
    SetChain.facesFin (skeleton α m) n = univ.powersetCard n := by
  ext s
  rw [SetChain.mem_facesFin, Finset.mem_powersetCard]
  exact ⟨fun h => ⟨Finset.subset_univ _, h.2⟩, fun h => ⟨h.2.trans_le hn, h.2⟩⟩

/-- The skeleta of the simplex with `N + 1` vertices are locally sparse: at most the fraction
`m² / (N + 1)` of the faces with `n ≤ m` vertices meets a given face with at most `m` vertices. -/
theorem isLocallySparse_skeleton (N : ℕ) {m k : ℕ} (hkm : k ≤ m) (hm : m ≤ N + 1) :
    IsLocallySparse (normalizedNorm (skeleton (Fin (N + 1)) m)) (skeleton (Fin (N + 1)) m) k
      (m * k / (N + 1)) := by
  classical
  intro τ hτ _ n hn hnk
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hcount : #((SetChain.facesFin (skeleton (Fin (N + 1)) m) (n + 1)).filter
      fun σ => ¬ Disjoint σ τ) ≤ m * N.choose n := by
    have h1 : (SetChain.facesFin (skeleton (Fin (N + 1)) m) (n + 1)).filter
        (fun σ => ¬ Disjoint σ τ) ⊆
          τ.biUnion fun v => ((univ.erase v).powersetCard n).image (insert v) := by
      intro σ hσ
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hσ
      obtain ⟨v, hvσ, hvτ⟩ := Finset.not_disjoint_iff.1 h3
      refine Finset.mem_biUnion.2 ⟨v, hvτ, Finset.mem_image.2 ⟨σ.erase v,
        Finset.mem_powersetCard.2 ⟨Finset.erase_subset_erase v (Finset.subset_univ _), ?_⟩,
        Finset.insert_erase hvσ⟩⟩
      rw [Finset.card_erase_of_mem hvσ, (SetChain.mem_facesFin.1 h2).2, Nat.add_sub_cancel]
    refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ (N.choose n) fun v _ => ?_).trans ?_
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel]
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ hτ
  have h4 : normalizedNorm (skeleton (Fin (N + 1)) m)
      ((SetChain.facesFin (skeleton (Fin (N + 1)) m) (n + 1)).filter fun σ => ¬ Disjoint σ τ) =
      #((SetChain.facesFin (skeleton (Fin (N + 1)) m) (n + 1)).filter fun σ => ¬ Disjoint σ τ) *
        ((N + 1).choose (n + 1) : ℝ)⁻¹ := by
    rw [normalizedNorm, FaceNorm.ofWeight_apply, ← nsmul_eq_mul]
    refine Finset.sum_eq_card_nsmul fun s hs => ?_
    rw [(SetChain.mem_facesFin.1 (Finset.mem_filter.1 hs).1).2, facesFin_skeleton (by omega),
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have h5 : (0 : ℝ) < (N + 1).choose (n + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have h6 : ((N : ℝ) + 1) * N.choose n = (N + 1).choose (n + 1) * (n + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq N n
  have h7 : ((n : ℝ) + 1) ≤ k := by exact_mod_cast hnk
  have h8 : (#((SetChain.facesFin (skeleton (Fin (N + 1)) m) (n + 1)).filter
      fun σ => ¬ Disjoint σ τ) : ℝ) ≤ m * N.choose n := by exact_mod_cast hcount
  convert h4.trans_le ?_
  rw [← div_eq_mul_inv, div_le_div_iff₀ h5 (by positivity)]
  calc _ ≤ (m * N.choose n : ℝ) * (N + 1) := by gcongr
    _ = m * ((N + 1).choose (n + 1) * (n + 1)) := by rw [← h6]; ring
    _ ≤ m * ((N + 1).choose (n + 1) * k) := by gcongr
    _ = _ := by ring

open scoped Classical in
/-- **The topological overlap theorem for the simplex** with an explicit constant. Let `f` be a
continuous map from the `d`-skeleton of the simplex with `N + 1` vertices to `ℝ^d`, where
`1 ≤ d ≤ N`. If `3^(d²) (μ + d³ (d + 1) / (N + 1)) < 1`, then some point lies in the images of more
than `μ · C(N + 1, d + 1)` of the `d`-faces. -/
theorem exists_point_fraction_gt (hd : 0 < d) (hN : d ≤ N) {μ : ℝ} (hμ : 0 ≤ μ)
    (hconst : (3 : ℝ) ^ (d * d) * (μ + d ^ 3 * (d + 1) / (N + 1)) < 1)
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : ContinuousOn f ((Cx.full N).skel d).space) :
    ∃ p : Fin d → ℝ, μ * (N + 1).choose (d + 1) <
      #((univ.powersetCard (d + 1)).filter fun σ => p ∈ f '' face σ) := by
  set S := skeleton (Fin (N + 1)) (d + 1) with hS
  have hSK : faceSet ((Cx.full N).skel d) = S := faceSet_skel_full N d
  have hcompl : ∀ n ≤ d, ∀ s : Finset (Fin (N + 1)), #s = n ∨ #s = n + 1 → s ∈ S :=
    fun n hn s hs => by rw [hS, mem_skeleton]; omega
  obtain ⟨p, hp⟩ := exists_point_norm_gt (ν := normalizedNorm S) (L := 1) (η := 1)
    (ε := (d + 1 : ℕ) * d / (N + 1)) (μ := μ) hd ((Cx.full N).skel d) zero_le_one (by positivity) hμ
    (by
      rw [hSK]
      have h0 : ({0} : Finset (Fin (N + 1))) ∈ S :=
        hcompl 0 (Nat.zero_le _) _ (Or.inr (Finset.card_singleton 0))
      exact normalizedNorm_norm_one S _
        ⟨{0}, SetChain.mem_facesFin.2 ⟨h0, Finset.card_singleton 0⟩⟩)
    (fun n _ hn => by
      rw [hSK]
      exact isCofilling_complete_normalized (hcompl n hn) (by rw [Fintype.card_fin]; omega))
    (fun n _ hn => by
      rw [hSK]
      exact (cohomologyVanishes_complete fun s hs => hcompl n hn s (Or.inr hs)).isCosystolic 1)
    (by rw [hSK]; exact isLocallySparse_skeleton N (Nat.le_succ d) (by omega))
    (by
      have h1 : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
      rw [mul_one, max_eq_right h1, min_self, ← pow_mul]
      convert hconst using 3
      push_cast
      ring)
    hf
  refine ⟨p, ?_⟩
  rw [hSK, facesFin_skeleton le_rfl] at hp
  have h2 : normalizedNorm S ((univ.powersetCard (d + 1)).filter fun σ => p ∈ f '' face σ) =
      #((univ.powersetCard (d + 1)).filter fun σ => p ∈ f '' face σ) *
        ((N + 1).choose (d + 1) : ℝ)⁻¹ := by
    rw [normalizedNorm, FaceNorm.ofWeight_apply, ← nsmul_eq_mul]
    refine Finset.sum_eq_card_nsmul fun s hs => ?_
    rw [(Finset.mem_powersetCard.1 (Finset.mem_filter.1 hs).1).2, facesFin_skeleton le_rfl,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have h5 : (0 : ℝ) < (N + 1).choose (d + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  rwa [h2, ← div_eq_mul_inv, lt_div_iff₀ h5] at hp

open scoped Classical in
/-- **The topological first selection lemma** (M. Gromov 2010; for affine maps Boros–Füredi and
Bárány). For every `d` there is `c > 0` such that for all `N ≥ d` and every continuous map `f` from
the `d`-skeleton of the simplex with `N + 1` vertices to `ℝ^d` there is a point `p` with `p ∈ f(σ)`
for at least `c · C(N + 1, d + 1)` of the `d`-faces `σ`. -/
theorem topological_first_selection (d : ℕ) : ∃ c > (0 : ℝ), ∀ N ≥ d,
    ∀ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f ((Cx.full N).skel d).space →
      ∃ p : Fin d → ℝ, c * (N + 1).choose (d + 1) ≤
        #((univ.powersetCard (d + 1)).filter fun σ => p ∈ f '' face σ) := by
  -- a bound for small `N`: every point of the image of a face
  have hsmall : ∀ M : ℕ, ∀ N ≥ d, N ≤ M → ∀ f : (Fin (N + 1) → ℝ) → Fin d → ℝ,
      ∃ p : Fin d → ℝ, ((2 : ℝ) ^ (M + 1))⁻¹ * (N + 1).choose (d + 1) ≤
        #((univ.powersetCard (d + 1)).filter fun σ => p ∈ f '' face σ) := by
    intro M N hN hNM f
    obtain ⟨σ, -, hσ⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin (N + 1))))
      (n := d + 1) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    obtain ⟨x, hx⟩ := face_nonempty (Finset.card_pos.1 (hσ.symm ▸ Nat.succ_pos d : 0 < #σ))
    refine ⟨f x, ?_⟩
    have h1 : 1 ≤ #((univ.powersetCard (d + 1)).filter fun σ => f x ∈ f '' face σ) :=
      Finset.card_pos.2 ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2
        ⟨Finset.subset_univ _, hσ⟩, ⟨x, hx, rfl⟩⟩⟩
    have h2 : (N + 1).choose (d + 1) ≤ 2 ^ (M + 1) :=
      (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos (by omega))
    refine le_trans ?_ (by exact_mod_cast h1 : (1 : ℝ) ≤ _)
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact_mod_cast h2
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- a map to a point
    refine ⟨1, one_pos, fun N _ f _ => ⟨0, ?_⟩⟩
    rw [Finset.filter_true_of_mem fun σ hσ => ?_, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, one_mul]
    obtain ⟨x, hx⟩ := face_nonempty (Finset.card_pos.1 (by
      rw [(Finset.mem_powersetCard.1 hσ).2]; exact Nat.succ_pos 0))
    exact ⟨x, hx, Subsingleton.elim _ _⟩
  · set B : ℝ := 3 ^ (d * d) with hB
    have hB0 : 0 < B := by positivity
    obtain ⟨M, hM⟩ := exists_nat_gt (4 * B * (d ^ 3 * (d + 1)))
    refine ⟨min (1 / (4 * B)) ((2 : ℝ) ^ (M + 1))⁻¹, by positivity, fun N hN f hf => ?_⟩
    rcases le_total N M with hNM | hNM
    · obtain ⟨p, hp⟩ := hsmall M N hN hNM f
      exact ⟨p, le_trans (by gcongr; exact min_le_right _ _) hp⟩
    · obtain ⟨p, hp⟩ := exists_point_fraction_gt (μ := 1 / (4 * B)) hd hN (by positivity) (by
        have h1 : (M : ℝ) ≤ N := by exact_mod_cast hNM
        have h2 : (d : ℝ) ^ 3 * (d + 1) / (N + 1) ≤ 1 / (4 * B) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        have h3 : B * (1 / (4 * B) + 1 / (4 * B)) = 1 / 2 := by field_simp; norm_num
        rw [← hB]
        have h4 := mul_le_mul_of_nonneg_left (add_le_add_right h2 (1 / (4 * B))) hB0.le
        linarith) hf
      exact ⟨p, le_trans (by gcongr; exact min_le_left _ _) hp.le⟩

end TopComb.Expansion
