module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section

/-!
# Rado's theorem for subspaces (relative Core Lemma)

Let `(Q i)_{i ∈ s}` be finitely many subspaces of a finite-dimensional vector space and `U` a
subspace. Write `Q(T) = ⨆_{i ∈ T} Q i`.

`exists_indep_mod` (Rado): if `#T ≤ dim (U ⊔ Q(T)) - dim U` for all `T ⊆ s`, there are
`q i ∈ Q i` linearly independent modulo `U`, i.e. `dim (U ⊔ span q(s)) = dim U + #s`.

`exists_indep_mod_def` (with deficiency `k`): if `#T ≤ dim (U ⊔ Q(T)) - dim U + k` for all
`T ⊆ s`, some `q i ∈ Q i` have `dim (U ⊔ span q(s)) + k ≥ dim U + #s`.

Proof: induction on `#s`, for all `U` at once. If some nonempty proper `T₀ ⊂ s` is critical
(equality in Hall's condition), solve `T₀` modulo `U`, then `s ∖ T₀` modulo `U + Q(T₀)`.
Otherwise pick any `q ∈ Q i₀ ∖ U` and solve `s ∖ {i₀}` modulo `U + K q`. The deficiency version
applies this in `V × K^k` to `Q i × K^k`.
-/

noncomputable section

open Finset Module Submodule

namespace AdmissiblePrescribable

namespace RelCore

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {S : Type*}

/-- `Q(T) = ⨆_{i ∈ T} Q i`. -/
def qsum (Q : S → Submodule K V) (T : Finset S) : Submodule K V := ⨆ i ∈ T, Q i

theorem qsum_empty (Q : S → Submodule K V) : qsum Q ∅ = ⊥ := by simp [qsum]

theorem qsum_union [DecidableEq S] (Q : S → Submodule K V) (T T' : Finset S) :
    qsum Q (T ∪ T') = qsum Q T ⊔ qsum Q T' := by
  unfold qsum
  exact Finset.iSup_union

theorem qsum_singleton (Q : S → Submodule K V) (i : S) : qsum Q {i} = Q i := by
  simp [qsum]

theorem le_qsum (Q : S → Submodule K V) {T : Finset S} {i : S} (hi : i ∈ T) :
    Q i ≤ qsum Q T :=
  le_biSup (f := Q) hi

theorem span_image_le_qsum (Q : S → Submodule K V) (q : S → V) {T : Finset S}
    (hq : ∀ i ∈ T, q i ∈ Q i) : span K (q '' (T : Set S)) ≤ qsum Q T := by
  rw [span_le]
  rintro _ ⟨i, hi, rfl⟩
  exact le_qsum Q hi (hq i hi)

theorem finrank_span_image_le [DecidableEq V] (q : S → V) (T : Finset S) :
    finrank K (span K (q '' (T : Set S))) ≤ #T := by
  have h := finrank_span_finset_le_card (R := K) (T.image q)
  rw [Set.finrank, coe_image] at h
  exact h.trans card_image_le

theorem finrank_sup_span_le [FiniteDimensional K V] [DecidableEq V] (U : Submodule K V) (q : S → V) (T : Finset S) :
    finrank K ↥(U ⊔ span K (q '' (T : Set S))) ≤ finrank K U + #T :=
  (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
    (Nat.add_le_add_left (finrank_span_image_le q T) _)

/-- **Rado's theorem**, modulo a subspace `U`. -/
theorem exists_indep_mod [FiniteDimensional K V] [DecidableEq S] (Q : S → Submodule K V) (s : Finset S)
    (U : Submodule K V)
    (hall : ∀ T ⊆ s, #T + finrank K U ≤ finrank K ↥(U ⊔ qsum Q T)) :
    ∃ q : S → V, (∀ i ∈ s, q i ∈ Q i) ∧
      finrank K ↥(U ⊔ span K (q '' (s : Set S))) = finrank K U + #s := by
  classical
  induction s using Finset.strongInduction generalizing U with
  | H s ih =>
  by_cases hcrit : ∃ T₀ ⊂ s, T₀.Nonempty ∧ #T₀ + finrank K U = finrank K ↥(U ⊔ qsum Q T₀)
  · -- a critical set
    obtain ⟨T₀, hT₀s, hT₀ne, hT₀⟩ := hcrit
    obtain ⟨q₁, hq₁, hr₁⟩ := ih T₀ hT₀s U fun T hT => hall T (hT.trans hT₀s.subset)
    have hle : U ⊔ span K (q₁ '' (T₀ : Set S)) ≤ U ⊔ qsum Q T₀ :=
      sup_le_sup_left (span_image_le_qsum Q q₁ hq₁) _
    have heq : U ⊔ span K (q₁ '' (T₀ : Set S)) = U ⊔ qsum Q T₀ :=
      Submodule.eq_of_le_of_finrank_eq hle (by omega)
    set U' := U ⊔ qsum Q T₀ with hU'
    have hsub : s \ T₀ ⊂ s := by
      refine sdiff_ssubset hT₀s.subset hT₀ne
    obtain ⟨q₂, hq₂, hr₂⟩ := ih (s \ T₀) hsub U' fun T hT => by
      have h1 := hall (T ∪ T₀) (union_subset (hT.trans sdiff_subset) hT₀s.subset)
      have hdisj : Disjoint T T₀ := disjoint_of_subset_left hT disjoint_sdiff_self_left
      rw [card_union_of_disjoint hdisj, qsum_union] at h1
      have : U ⊔ (qsum Q T ⊔ qsum Q T₀) = U' ⊔ qsum Q T := by
        rw [hU']; ac_rfl
      rw [this] at h1
      omega
    refine ⟨fun i => if i ∈ T₀ then q₁ i else q₂ i, fun i hi => ?_, ?_⟩
    · by_cases h : i ∈ T₀
      · simpa [h] using hq₁ i h
      · simpa [h] using hq₂ i (mem_sdiff.2 ⟨hi, h⟩)
    · have hs : (s : Set S) = (T₀ : Set S) ∪ ((s \ T₀ : Finset S) : Set S) := by
        rw [coe_sdiff, Set.union_sdiff_cancel (coe_subset.2 hT₀s.subset)]
      have himg : (fun i => if i ∈ T₀ then q₁ i else q₂ i) '' (s : Set S) =
          q₁ '' (T₀ : Set S) ∪ q₂ '' ((s \ T₀ : Finset S) : Set S) := by
        rw [hs, Set.image_union]
        congr 1
        · exact Set.image_congr fun i hi => by simp [mem_coe.1 hi]
        · exact Set.image_congr fun i hi => by simp [(mem_sdiff.1 (mem_coe.1 hi)).2]
      rw [himg, span_union, ← sup_assoc, heq, hr₂, card_sdiff_of_subset hT₀s.subset]
      have := card_le_card hT₀s.subset
      omega
  · push Not at hcrit
    rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · refine ⟨0, by simp, ?_⟩
      rw [coe_empty, Set.image_empty, span_empty, sup_bot_eq, card_empty, add_zero]
    -- no critical set: choose `q i₀ ∉ U`
    have h1 := hall {i₀} (singleton_subset_iff.2 hi₀)
    rw [card_singleton, qsum_singleton] at h1
    obtain ⟨v, hvQ, hvU⟩ : ∃ v ∈ Q i₀, v ∉ U := by
      by_contra hc
      push Not at hc
      have : U ⊔ Q i₀ = U := sup_eq_left.2 hc
      rw [this] at h1
      omega
    set U' := U ⊔ span K {v} with hU'
    have hU'r : finrank K U' = finrank K U + 1 := by
      have hdisj : U ⊓ span K {v} = ⊥ := by
        rw [eq_bot_iff]
        intro w hw
        obtain ⟨a, rfl⟩ := mem_span_singleton.1 hw.2
        by_cases ha : a = 0
        · simp [ha]
        · exact absurd ((U.smul_mem_iff ha).1 hw.1) hvU
      have := Submodule.finrank_sup_add_finrank_inf_eq U (span K {v})
      rw [hdisj, finrank_bot, finrank_span_singleton (fun h => hvU (by rw [h]; exact U.zero_mem))] at this
      omega
    have hsub : s.erase i₀ ⊂ s := erase_ssubset hi₀
    obtain ⟨q₂, hq₂, hr₂⟩ := ih (s.erase i₀) hsub U' fun T hT => by
      rcases T.eq_empty_or_nonempty with rfl | hTne
      · rw [qsum_empty, sup_bot_eq, card_empty, zero_add]
      have hTs : T ⊂ s := by
        refine ⟨hT.trans (erase_subset _ _), fun h => ?_⟩
        exact (notMem_erase i₀ s) (hT (h hi₀))
      have h2 := hall T hTs.subset
      have h3 := hcrit T hTs hTne
      have h4 : finrank K ↥(U ⊔ qsum Q T) ≤ finrank K ↥(U' ⊔ qsum Q T) :=
        Submodule.finrank_mono (sup_le_sup_right le_sup_left _)
      omega
    refine ⟨Function.update q₂ i₀ v, fun i hi => ?_, ?_⟩
    · by_cases h : i = i₀
      · subst h; simpa using hvQ
      · simpa [h] using hq₂ i (mem_erase.2 ⟨h, hi⟩)
    · have himg : Function.update q₂ i₀ v '' (s : Set S) =
          insert v (q₂ '' ((s.erase i₀ : Finset S) : Set S)) := by
        rw [← insert_erase hi₀, coe_insert, Set.image_insert_eq, Function.update_self,
          erase_insert (notMem_erase i₀ s)]
        congr 1
        refine Set.image_congr fun i hi => ?_
        have hne : i ≠ i₀ := fun h => by subst h; exact notMem_erase i s (mem_coe.1 hi)
        exact Function.update_of_ne hne _ _
      rw [himg, span_insert, ← sup_assoc, ← hU', hr₂, hU'r, card_erase_of_mem hi₀]
      have := card_pos.2 ⟨i₀, hi₀⟩
      omega

/-! ### Deficiency -/

section Deficiency

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- `A.prod B ≃ A × B`. -/
def prodSubEquiv (A : Submodule K V) (B : Submodule K W) : ↥(A.prod B) ≃ₗ[K] ↥A × ↥B where
  toFun x := (⟨x.1.1, (Submodule.mem_prod.1 x.2).1⟩, ⟨x.1.2, (Submodule.mem_prod.1 x.2).2⟩)
  invFun y := ⟨(y.1.1, y.2.1), Submodule.mem_prod.2 ⟨y.1.2, y.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem finrank_prod_sub [FiniteDimensional K V] [FiniteDimensional K W] (A : Submodule K V)
    (B : Submodule K W) : finrank K ↥(A.prod B) = finrank K A + finrank K B := by
  rw [(prodSubEquiv A B).finrank_eq, Module.finrank_prod]

theorem qsum_prod_top (Q : S → Submodule K V) {T : Finset S} (hT : T.Nonempty) :
    qsum (fun i => (Q i).prod (⊤ : Submodule K W)) T = (qsum Q T).prod ⊤ := by
  classical
  induction T using Finset.induction_on with
  | empty => exact absurd hT (by simp)
  | insert i T hiT ih =>
    rw [insert_eq, qsum_union, qsum_union, qsum_singleton, qsum_singleton]
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp [qsum_empty]
    · rw [ih hne, Submodule.prod_sup_prod, sup_idem]

end Deficiency

/-- **Rado's theorem with deficiency `k`**, modulo `U`. -/
theorem exists_indep_mod_def [FiniteDimensional K V] [DecidableEq S] (Q : S → Submodule K V)
    (s : Finset S) (U : Submodule K V) (k : ℕ)
    (hall : ∀ T ⊆ s, #T + finrank K U ≤ finrank K ↥(U ⊔ qsum Q T) + k) :
    ∃ q : S → V, (∀ i ∈ s, q i ∈ Q i) ∧
      finrank K U + #s ≤ finrank K ↥(U ⊔ span K (q '' (s : Set S))) + k := by
  classical
  let Q' : S → Submodule K (V × (Fin k → K)) := fun i => (Q i).prod ⊤
  let U' : Submodule K (V × (Fin k → K)) := U.prod ⊥
  have hU' : finrank K U' = finrank K U := by
    rw [finrank_prod_sub, finrank_bot, add_zero]
  obtain ⟨q', hq', hr'⟩ := exists_indep_mod Q' s U' fun T hT => by
    rcases T.eq_empty_or_nonempty with rfl | hne
    · rw [qsum_empty, sup_bot_eq, card_empty, zero_add]
    rw [hU', qsum_prod_top Q hne, Submodule.prod_sup_prod, bot_sup_eq, finrank_prod_sub,
      finrank_top, Module.finrank_fin_fun]
    exact hall T hT
  refine ⟨fun i => (q' i).1, fun i hi => (Submodule.mem_prod.1 (hq' i hi)).1, ?_⟩
  -- project to the first factor
  set X := U' ⊔ span K (q' '' (s : Set S))
  have hmap : X.map (LinearMap.fst K V (Fin k → K)) ≤
      U ⊔ span K ((fun i => (q' i).1) '' (s : Set S)) := by
    rw [Submodule.map_sup, Submodule.map_span, ← Set.image_comp]
    refine sup_le_sup ?_ le_rfl
    rintro _ ⟨x, hx, rfl⟩
    exact (Submodule.mem_prod.1 hx).1
  have h1 := Submodule.finrank_mono hmap
  have h2 := LinearMap.finrank_range_add_finrank_ker ((LinearMap.fst K V (Fin k → K)).domRestrict X)
  have h3 : finrank K ↥(LinearMap.ker ((LinearMap.fst K V (Fin k → K)).domRestrict X)) ≤ k := by
    rw [LinearMap.ker_domRestrict]
    have := Submodule.finrank_map_subtype_eq X
      ((LinearMap.ker (LinearMap.fst K V (Fin k → K))).comap X.subtype)
    rw [← this]
    refine (Submodule.finrank_mono (Submodule.map_comap_le _ _)).trans ?_
    rw [LinearMap.ker_fst]
    exact (LinearMap.finrank_range_le _).trans (Module.finrank_fin_fun K).le
  have h4 : LinearMap.range ((LinearMap.fst K V (Fin k → K)).domRestrict X) =
      X.map (LinearMap.fst K V (Fin k → K)) := by
    rw [LinearMap.range_domRestrict]
  rw [h4] at h2
  omega

end RelCore

end AdmissiblePrescribable
