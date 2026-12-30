module

public import TopComb.Probability.RandomGraph.TorsionPatternCriterion
public import TopComb.Probability.RandomGraph.TorsionPatternProbability

/-!
# Joint probabilities of isolated ridge patterns

For a placement `φ` of a ridge pattern with `N` facets and `R` interior ridges in a vertex set with
`n` elements, the facets of the pattern are prescribed as present and all other sets with `d + 1`
elements that contain an interior ridge are prescribed as absent. This file computes the probability
of this event for the random complex of Linial and Meshulam and compares pairs of placements.

* `card_present`, `card_forbidden_eq`: the numbers of present and of absent sets do not depend on
  the placement; `isolationProb_eq`: the probability is `p^N (1 - p)^f`;
* `jointProb_eq_mul`: placements without common vertices are independent, for `d ≥ 2`;
* `jointProb_le`: the joint probability of two placements with `k` common facets and `t` common
  interior ridges is at most `p^{-k} (1 - p)^{-(t n + R²)}` times the product.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace TopComb.LinialMeshulam

open TopComb.RandomGraph

namespace RidgePattern

variable {Λ V : Type} [LinearOrder V] [Fintype V] {d : ℕ}

/-- The coordinates of the facets of the pattern under the placement `φ`. -/
def present (P : RidgePattern Λ d) (φ : Λ ↪ V) : Finset (SizeFaces V (d + 1)) :=
  univ.filter fun θ => ∃ T ∈ P.facets, T.map φ = θ.val

/-- The coordinates of the other sets that contain an interior ridge of the pattern. -/
def forbidden (P : RidgePattern Λ d) (φ : Λ ↪ V) : Finset (SizeFaces V (d + 1)) :=
  univ.filter fun θ => (∃ r ∈ P.ridges, r.map φ ⊆ θ.val) ∧ ¬ ∃ T ∈ P.facets, T.map φ = θ.val

variable (P : RidgePattern Λ d) (φ ψ : Λ ↪ V)

theorem mem_present {θ : SizeFaces V (d + 1)} :
    θ ∈ P.present φ ↔ ∃ T ∈ P.facets, T.map φ = θ.val := by simp [present]

theorem mem_forbidden {θ : SizeFaces V (d + 1)} :
    θ ∈ P.forbidden φ ↔
      (∃ r ∈ P.ridges, r.map φ ⊆ θ.val) ∧ ¬ ∃ T ∈ P.facets, T.map φ = θ.val := by simp [forbidden]

theorem disjoint_present_forbidden : Disjoint (P.present φ) (P.forbidden φ) :=
  Finset.disjoint_left.2 fun _ h1 h2 => ((P.mem_forbidden φ).1 h2).2 ((P.mem_present φ).1 h1)

/-- Every coordinate that is prescribed contains an interior ridge. -/
theorem exists_ridge_of_mem {θ : SizeFaces V (d + 1)} (h : θ ∈ P.present φ ∪ P.forbidden φ) :
    ∃ r ∈ P.ridges, r.map φ ⊆ θ.val := by
  rcases Finset.mem_union.1 h with h | h
  · obtain ⟨T, hT, hθ⟩ := (P.mem_present φ).1 h
    obtain ⟨r, hr, hrT⟩ := P.exists_ridge T hT
    exact ⟨r, hr, hθ ▸ Finset.map_subset_map.2 hrT⟩
  · exact ((P.mem_forbidden φ).1 h).1

theorem mem_samples_iff (X : Finset (SizeFaces V (d + 1))) :
    X ∈ prescribedPatternSamples (P.present φ) (P.forbidden φ) ↔ P.IsolatedIn φ (facetSet X) := by
  rw [prescribedPatternSamples, mem_filter, IsolatedIn]
  simp only [mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun T hT => ?_, ?_⟩
    · exact (mem_facetSet ⟨T.map φ, by rw [Finset.card_map, P.card_facets T hT]⟩).2
        (h1 ((P.mem_present φ).2 ⟨T, hT, rfl⟩))
    · rintro _ ⟨θ, hθ, rfl⟩ hr
      by_contra hT
      exact Finset.disjoint_left.1 h2 hθ ((P.mem_forbidden φ).2 ⟨hr, hT⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨fun θ hθ => ?_, Finset.disjoint_left.2 fun θ hθ hθ' => ?_⟩
    · obtain ⟨T, hT, h⟩ := (P.mem_present φ).1 hθ
      exact (mem_facetSet θ).1 (h ▸ h1 T hT)
    · have h := (P.mem_forbidden φ).1 hθ'
      exact h.2 (h2 θ.val ((mem_facetSet θ).2 hθ) h.1)

theorem card_present : #(P.present φ) = #P.facets := by
  symm
  refine Finset.card_bij (fun T hT => ⟨T.map φ, by rw [Finset.card_map, P.card_facets T hT]⟩)
    (fun T hT => (P.mem_present φ).2 ⟨T, hT, rfl⟩) (fun T _ T' _ h => ?_) fun θ hθ => ?_
  · exact Finset.map_injective φ (congrArg Subtype.val h)
  · obtain ⟨T, hT, h⟩ := (P.mem_present φ).1 hθ
    exact ⟨T, hT, Subtype.ext h⟩

omit [LinearOrder V] in
private theorem exists_perm [Finite Λ] : ∃ e : Equiv.Perm V, ∀ i, e (φ i) = ψ i := by
  let e0 : Set.range φ ≃ Set.range ψ :=
    (Equiv.ofInjective φ φ.injective).symm.trans (Equiv.ofInjective ψ ψ.injective)
  refine ⟨e0.extendSubtype, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨i, rfl⟩]
  simp only [e0, Equiv.trans_apply]
  rw [show (⟨φ i, ⟨i, rfl⟩⟩ : Set.range φ) = Equiv.ofInjective φ φ.injective i from rfl,
    Equiv.symm_apply_apply]
  rfl

/-- The number of sets that must be absent does not depend on the placement. -/
theorem card_forbidden_eq [Finite Λ] : #(P.forbidden φ) = #(P.forbidden ψ) := by
  obtain ⟨e, he⟩ := exists_perm φ ψ
  have hmap (s : Finset Λ) : (s.map φ).map e.toEmbedding = s.map ψ := by
    rw [Finset.map_map]
    congr 1
    ext i
    exact he i
  let E : SizeFaces V (d + 1) ≃ SizeFaces V (d + 1) :=
    (Equiv.finsetCongr e).subtypeEquiv fun s => by simp
  refine Finset.card_equiv E fun θ => ?_
  have hE : (E θ).val = θ.val.map e.toEmbedding := rfl
  rw [mem_forbidden, mem_forbidden, hE]
  have h1 (r : Finset Λ) : r.map φ ⊆ θ.val ↔ r.map ψ ⊆ θ.val.map e.toEmbedding := by
    rw [← hmap, Finset.map_subset_map]
  have h2 (T : Finset Λ) : T.map φ = θ.val ↔ T.map ψ = θ.val.map e.toEmbedding := by
    rw [← hmap, Finset.map_inj]
  simp only [h1, h2]

/-- The probability that the placement `φ` is isolated. -/
def isolationProb (p : ℝ) : ℝ := prescribedPatternProb p (P.present φ) (P.forbidden φ)

theorem isolationProb_eq (p : ℝ) :
    P.isolationProb φ p = p ^ #P.facets * (1 - p) ^ #(P.forbidden φ) := by
  rw [isolationProb, prescribedPatternProb_eq p _ _ (P.disjoint_present_forbidden φ),
    card_present]

/-- The probability that both placements are isolated. -/
def jointProb (p : ℝ) : ℝ :=
  ∑ X ∈ prescribedPatternSamples (P.present φ) (P.forbidden φ) ∩
    prescribedPatternSamples (P.present ψ) (P.forbidden ψ), bernoulliSubsetWeight p X

private theorem samples_inter {ι : Type*} [Fintype ι] [DecidableEq ι] (A B A' B' : Finset ι) :
    prescribedPatternSamples A B ∩ prescribedPatternSamples A' B' =
      prescribedPatternSamples (A ∪ A') (B ∪ B') := by
  ext X
  simp only [prescribedPatternSamples, mem_inter, mem_filter, mem_univ, true_and,
    Finset.union_subset_iff, Finset.disjoint_union_right]
  tauto

theorem jointProb_le_isolationProb {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    P.jointProb φ ψ p ≤ P.isolationProb φ p :=
  Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
    fun X _ _ => bernoulliSubsetWeight_nonneg hp hp' X

/-- Placements without common vertices are isolated independently. -/
theorem jointProb_eq_mul (hd : 2 ≤ d) (p : ℝ) (h : ∀ i j, φ i ≠ ψ j) :
    P.jointProb φ ψ p = P.isolationProb φ p * P.isolationProb ψ p := by
  rw [jointProb, samples_inter, ← prescribedPatternProb,
    prescribedPatternProb_union_eq_mul p _ _ _ _ (P.disjoint_present_forbidden φ)
      (P.disjoint_present_forbidden ψ)]
  · rfl
  · refine Finset.disjoint_left.2 fun θ h1 h2 => ?_
    obtain ⟨r, hr, hrθ⟩ := P.exists_ridge_of_mem φ h1
    obtain ⟨s, hs, hsθ⟩ := P.exists_ridge_of_mem ψ h2
    have hdis : Disjoint (r.map φ) (s.map ψ) := by
      refine Finset.disjoint_left.2 fun v h3 h4 => ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 h3
      obtain ⟨j, _, hj⟩ := Finset.mem_map.1 h4
      exact h i j hj.symm
    have hc := Finset.card_le_card (Finset.union_subset hrθ hsθ)
    rw [Finset.card_union_of_disjoint hdis, Finset.card_map, Finset.card_map, P.card_ridges r hr,
      P.card_ridges s hs, θ.property] at hc
    omega

/-- The common interior ridges of two placements. -/
def commonRidges : Finset (Finset Λ) := P.ridges.filter fun r => ∃ s ∈ P.ridges, s.map ψ = r.map φ

/-- The common facets of two placements. -/
def commonFacets : Finset (Finset Λ) := P.facets.filter fun T => ∃ U ∈ P.facets, U.map ψ = T.map φ

theorem card_cofaces_le (r : Finset V) (hr : #r = d) :
    #(univ.filter fun θ : SizeFaces V (d + 1) => r ⊆ θ.val) ≤ Fintype.card V := by
  have h : ∀ θ ∈ univ.filter (fun θ : SizeFaces V (d + 1) => r ⊆ θ.val),
      ∃ v, θ.val = insert v r := by
    intro θ hθ
    have hsub := (mem_filter.1 hθ).2
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1
      (show #(θ.val \ r) = 1 by rw [Finset.card_sdiff_of_subset hsub, θ.property, hr]; omega)
    exact ⟨v, by rw [← Finset.sdiff_union_of_subset hsub, hv, Finset.singleton_union]⟩
  rcases (univ.filter fun θ : SizeFaces V (d + 1) => r ⊆ θ.val).eq_empty_or_nonempty with h0 | h0
  · rw [h0, Finset.card_empty]
    exact Nat.zero_le _
  have : Nonempty V := ⟨(h _ h0.choose_spec).choose⟩
  choose! f hf using h
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn f (fun _ _ => mem_univ _) fun θ hθ θ' hθ' he => ?_
  exact Subtype.ext ((hf θ hθ).trans (by rw [he, ← hf θ' hθ']))

/-- Few sets are forbidden by both placements: at most `t n + R²`, where `t` is the number of common
interior ridges and `R` the number of interior ridges. -/
theorem card_forbidden_inter_le :
    #(P.forbidden φ ∩ P.forbidden ψ) ≤
      #(P.commonRidges φ ψ) * Fintype.card V + #P.ridges ^ 2 := by
  let A := (P.commonRidges φ ψ).biUnion fun r =>
    univ.filter fun θ : SizeFaces V (d + 1) => r.map φ ⊆ θ.val
  let B := univ.filter fun θ : SizeFaces V (d + 1) =>
    ∃ x ∈ P.ridges ×ˢ P.ridges, x.1.map φ ∪ x.2.map ψ = θ.val
  have hsub : P.forbidden φ ∩ P.forbidden ψ ⊆ A ∪ B := by
    intro θ hθ
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hθ
    obtain ⟨r, hr, hrθ⟩ := ((P.mem_forbidden φ).1 h1).1
    obtain ⟨s, hs, hsθ⟩ := ((P.mem_forbidden ψ).1 h2).1
    by_cases he : s.map ψ = r.map φ
    · exact Finset.mem_union_left _ (mem_biUnion.2 ⟨r, mem_filter.2 ⟨hr, s, hs, he⟩,
        mem_filter.2 ⟨mem_univ _, hrθ⟩⟩)
    · refine Finset.mem_union_right _
        (mem_filter.2 ⟨mem_univ _, (r, s), mem_product.2 ⟨hr, hs⟩, ?_⟩)
      refine Finset.eq_of_subset_of_card_le (Finset.union_subset hrθ hsθ) ?_
      rw [θ.property]
      by_contra hlt
      dsimp only at hlt
      have h3 : #(r.map φ) = d := by rw [Finset.card_map, P.card_ridges r hr]
      have h4 : #(s.map ψ) = d := by rw [Finset.card_map, P.card_ridges s hs]
      have h5 : r.map φ = r.map φ ∪ s.map ψ :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
      have h6 : s.map ψ = r.map φ ∪ s.map ψ :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
      exact he (h6.trans h5.symm)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · refine Finset.card_biUnion_le_card_mul _ _ _ fun r hr => card_cofaces_le _ ?_
    rw [Finset.card_map, P.card_ridges r (mem_filter.1 hr).1]
  · rw [sq, ← Finset.card_product]
    have h : ∀ θ ∈ B, ∃ x, x ∈ P.ridges ×ˢ P.ridges ∧ x.1.map φ ∪ x.2.map ψ = θ.val :=
      fun θ hθ => (mem_filter.1 hθ).2
    choose! f hf using h
    exact Finset.card_le_card_of_injOn f (fun θ hθ => (hf θ hθ).1) fun θ hθ θ' hθ' he =>
      Subtype.ext ((hf θ hθ).2.symm.trans (by rw [he, (hf θ' hθ').2]))

theorem card_present_inter : #(P.present φ ∩ P.present ψ) = #(P.commonFacets φ ψ) := by
  symm
  refine Finset.card_bij (fun T hT => ⟨T.map φ, by
      rw [Finset.card_map, P.card_facets T (mem_filter.1 hT).1]⟩) (fun T hT => ?_)
    (fun T _ T' _ h => Finset.map_injective φ (congrArg Subtype.val h)) fun θ hθ => ?_
  · obtain ⟨h1, U, hU, h2⟩ := mem_filter.1 hT
    exact Finset.mem_inter.2 ⟨(P.mem_present φ).2 ⟨T, h1, rfl⟩, (P.mem_present ψ).2 ⟨U, hU, h2⟩⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hθ
    obtain ⟨T, hT, h3⟩ := (P.mem_present φ).1 h1
    obtain ⟨U, hU, h4⟩ := (P.mem_present ψ).1 h2
    exact ⟨T, mem_filter.2 ⟨hT, U, hU, h4.trans h3.symm⟩, Subtype.ext h3⟩

/-- **Comparison of a pair of placements with independence.** If two placements have `k` common
facets and `t` common interior ridges, then the probability that both are isolated is at most
`p^{-k} (1 - p)^{-(t n + R²)}` times the product of the probabilities. -/
theorem jointProb_le {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    P.jointProb φ ψ p ≤ P.isolationProb φ p * P.isolationProb ψ p *
      ((p⁻¹) ^ #(P.commonFacets φ ψ) *
        ((1 - p)⁻¹) ^ (#(P.commonRidges φ ψ) * Fintype.card V + #P.ridges ^ 2)) := by
  have hq : 0 < 1 - p := by linarith
  have hrhs : 0 ≤ P.isolationProb φ p * P.isolationProb ψ p *
      ((p⁻¹) ^ #(P.commonFacets φ ψ) *
        ((1 - p)⁻¹) ^ (#(P.commonRidges φ ψ) * Fintype.card V + #P.ridges ^ 2)) := by
    rw [isolationProb_eq, isolationProb_eq]
    positivity
  rw [jointProb, samples_inter]
  by_cases h : Disjoint (P.present φ ∪ P.present ψ) (P.forbidden φ ∪ P.forbidden ψ)
  · rw [← prescribedPatternProb, prescribedPatternProb_eq p _ _ h, isolationProb_eq,
      isolationProb_eq]
    have h1 := Finset.card_union_add_card_inter (P.present φ) (P.present ψ)
    have h2 := Finset.card_union_add_card_inter (P.forbidden φ) (P.forbidden ψ)
    rw [card_present_inter, card_present, card_present] at h1
    have h3 := P.card_forbidden_inter_le φ ψ
    have e1 : p ^ #(P.present φ ∪ P.present ψ) =
        p ^ #P.facets * p ^ #P.facets * (p⁻¹) ^ #(P.commonFacets φ ψ) := by
      rw [← pow_add, ← h1, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hp.ne', one_pow, mul_one]
    have e2 : (1 - p) ^ #(P.forbidden φ ∪ P.forbidden ψ) =
        (1 - p) ^ #(P.forbidden φ) * (1 - p) ^ #(P.forbidden ψ) *
          ((1 - p)⁻¹) ^ #(P.forbidden φ ∩ P.forbidden ψ) := by
      rw [← pow_add, ← h2, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hq.ne', one_pow, mul_one]
    have e3 : ((1 - p)⁻¹) ^ #(P.forbidden φ ∩ P.forbidden ψ) ≤
        ((1 - p)⁻¹) ^ (#(P.commonRidges φ ψ) * Fintype.card V + #P.ridges ^ 2) :=
      pow_le_pow_right₀ ((one_le_inv₀ hq).2 (by linarith)) h3
    rw [e1, e2]
    calc _ = p ^ #P.facets * (1 - p) ^ #(P.forbidden φ) *
          (p ^ #P.facets * (1 - p) ^ #(P.forbidden ψ)) * (p⁻¹ ^ #(P.commonFacets φ ψ) *
            ((1 - p)⁻¹) ^ #(P.forbidden φ ∩ P.forbidden ψ)) := by ring
      _ ≤ _ := by gcongr
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun X hX => ?_)) hrhs
    have h1 := (mem_filter.1 hX).2
    exact (h (h1.2.mono_left h1.1)).elim

end RidgePattern

end TopComb.LinialMeshulam
