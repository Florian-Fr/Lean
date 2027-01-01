module

public import TopComb.TverbergCounts.Counts

/-!
# Ordered and unordered Tverberg partitions

Lemma 4.3 (1) and (2) of arXiv:2610.32086, for a map `f : Δ_n → ℝ^d` and a set `Λ` of `r` labels.

* `TopComb.TverbergCounts.ncard_isTverbergPartition`: every unordered Tverberg partition gives `r!`
  ordered ones;
* `TopComb.TverbergCounts.ncard_isTverbergFace`: the number of Tverberg faces of the deleted join is
  `r! Tv(f)`;
* `TopComb.TverbergCounts.IsTverbergPartition.eq_one_of_comp_eq`: a permutation of the labels that
  fixes a Tverberg partition is the identity.
-/

@[expose] public section

noncomputable section

open Finset Function

namespace TopComb.TverbergCounts

variable {Λ : Type} {n d r : ℕ} {f : (Fin (n + 1) → ℝ) → Fin d → ℝ}

theorem IsTverbergPartition.injective {F : Λ → Finset (Fin (n + 1))}
    (h : IsTverbergPartition f F) : Injective F := by
  intro c c' hc
  by_contra hne
  have h1 := h.1 hne
  rw [onFun, ← hc, disjoint_self] at h1
  exact (h.nonempty c).ne_empty h1

/-- **Relabelling is free** (Lemma 4.3 (2) of arXiv:2610.32086): a permutation of the labels that
fixes a Tverberg partition fixes every label. -/
theorem IsTverbergPartition.eq_one_of_comp_eq {F : Λ → Finset (Fin (n + 1))}
    (h : IsTverbergPartition f F) {e : Equiv.Perm Λ} (he : F ∘ e = F) : e = 1 :=
  Equiv.ext fun c => h.injective (congrFun he c)

/-- **Lemma 4.3 (1) of arXiv:2610.32086** for ordered partitions: there are `r! Tv(f)` ordered
Tverberg partitions `(F_c)_{c ∈ Λ}`, where `|Λ| = r`. -/
theorem ncard_isTverbergPartition [Fintype Λ] (hΛ : Fintype.card Λ = r)
    (f : (Fin (n + 1) → ℝ) → Fin d → ℝ) :
    {F : Λ → Finset (Fin (n + 1)) | IsTverbergPartition f F}.ncard =
      r.factorial * tverbergCount r f := by
  classical
  let A := {F : Λ → Finset (Fin (n + 1)) | IsTverbergPartition f F}
  let B := ManyTverberg.tverbergSets r n f
  let φ : (Σ T : B, Λ ≃ T.1) → A := fun x => ⟨fun c => x.2 c, by
    obtain ⟨⟨T, hT⟩, e⟩ := x
    refine ⟨fun c c' hc => hT.2.2.1 (e c).2 (e c').2 fun h => hc (e.injective (Subtype.ext h)), ?_⟩
    obtain ⟨y, hy⟩ := hT.2.2.2
    exact ⟨y, Set.mem_iInter.2 fun c => Set.mem_iInter₂.1 hy _ (e c).2⟩⟩
  have hφ : Bijective φ := by
    constructor
    · rintro ⟨⟨T, hT⟩, e⟩ ⟨⟨T', hT'⟩, e'⟩ h
      have h1 (c : Λ) : (e c : Finset (Fin (n + 1))) = e' c := congrFun (congrArg Subtype.val h) c
      obtain rfl : T = T' := by
        ext F
        constructor
        · intro hF
          have := h1 (e.symm ⟨F, hF⟩)
          rw [Equiv.apply_symm_apply] at this
          exact (show F = _ from this) ▸ (e' _).2
        · intro hF
          have := h1 (e'.symm ⟨F, hF⟩)
          rw [Equiv.apply_symm_apply] at this
          exact (show _ = F from this) ▸ (e _).2
      obtain rfl : e = e' := Equiv.ext fun c => Subtype.ext (h1 c)
      rfl
    · rintro ⟨F, hF⟩
      have hT : univ.image F ∈ B := by
        refine ⟨by rw [card_image_of_injective _ hF.injective, card_univ, hΛ], ?_, ?_, ?_⟩
        · intro S hS
          obtain ⟨c, -, rfl⟩ := mem_image.1 hS
          exact hF.nonempty c
        · intro S hS S' hS' hne
          obtain ⟨c, -, rfl⟩ := mem_image.1 (mem_coe.1 hS)
          obtain ⟨c', -, rfl⟩ := mem_image.1 (mem_coe.1 hS')
          exact hF.1 fun h => hne (h ▸ rfl)
        · obtain ⟨y, hy⟩ := hF.2
          refine ⟨y, Set.mem_iInter₂.2 fun S hS => ?_⟩
          obtain ⟨c, -, rfl⟩ := mem_image.1 hS
          exact Set.mem_iInter.1 hy c
      refine ⟨⟨⟨_, hT⟩, Equiv.ofBijective (fun c => ⟨F c, mem_image_of_mem F (mem_univ c)⟩)
        ⟨fun c c' h => hF.injective (congrArg Subtype.val h), ?_⟩⟩, rfl⟩
      rintro ⟨S, hS⟩
      obtain ⟨c, -, rfl⟩ := mem_image.1 hS
      exact ⟨c, rfl⟩
  have h1 (T : B) : Fintype.card (Λ ≃ T.1) = r.factorial := by
    have h2 : Fintype.card Λ = Fintype.card T.1 := by rw [hΛ, Fintype.card_coe, T.2.1]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq h2), hΛ]
  change A.ncard = r.factorial * B.ncard
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective φ hφ),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma,
    sum_congr rfl fun T _ => h1 T, sum_const, card_univ, smul_eq_mul, mul_comm]

/-- **Lemma 4.3 (1) of arXiv:2610.32086**: every unordered Tverberg partition of `f` gives exactly
`r!` Tverberg faces of the deleted join, so the number of Tverberg faces is `r! Tv(f)`. -/
theorem ncard_isTverbergFace [Fintype Λ] [DecidableEq Λ] (hr : 1 ≤ r)
    (hΛ : Fintype.card Λ = r) (f : (Fin (n + 1) → ℝ) → Fin d → ℝ) :
    {σ : Finset (Vertex n Λ) | σ ∈ TauCeti.indexedJoin (fun _ : Fin (n + 1) => Λ) ∧
      IsTverbergFace f σ}.ncard = r.factorial * tverbergCount r f := by
  rw [← ncard_isTverbergPartition hΛ f]
  refine Set.ncard_congr (fun σ _ => labelFace σ) (fun σ h => h.2.isTverbergPartition h.1)
    (fun σ τ _ _ h => ?_) fun F hF => ⟨joinFace F, ⟨?_, ?_⟩, ?_⟩
  · rw [← joinFace_labelFace σ, h, joinFace_labelFace]
  · refine TauCeti.mem_indexedJoin_iff.2 ⟨?_, ?_⟩
    · obtain ⟨c⟩ : Nonempty Λ := Fintype.card_pos_iff.1 (by omega)
      obtain ⟨j, hj⟩ := IsTverbergPartition.nonempty hF c
      exact ⟨⟨j, c⟩, mem_joinFace.2 hj⟩
    · rintro ⟨j, c⟩ hv ⟨j', c'⟩ hw (rfl : j = j')
      by_contra hne
      have hc : c ≠ c' := fun h => hne (h ▸ rfl)
      exact disjoint_left.1 (hF.1 hc) (mem_joinFace.1 (mem_coe.1 hv))
        (mem_joinFace.1 (mem_coe.1 hw))
  · have h1 : labelFace (joinFace F) = F := funext fun c => by
      ext j
      simp
    rw [IsTverbergFace, h1]
    exact hF.2
  · ext c j
    simp

end TopComb.TverbergCounts
