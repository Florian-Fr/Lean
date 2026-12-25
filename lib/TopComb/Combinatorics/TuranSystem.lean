module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic

/-!
# Turán systems

An `(n, r, s)`-Turán system is a family of `s`-subsets of an `n`-set `X` such that every `r`-subset
of `X` contains a member of the family. The Turán number `T(n, r, s)` is the least size of such a
family; for `s = 2` it is the least number of edges of a graph on `n` vertices without an
independent set of size `r`.

* `IsTuranSystem X r s S`: `S` is a Turán system on the finite set `X`.
* `turanSystemNumber n r s`: the number `T(n, r, s)`.
* `IsTuranSystem.turanSystemNumber_le`, `exists_isTuranSystem_card_eq`: it is the minimum over the
  Turán systems on any set with `n` elements.
* `turanSystemNumber_le_add_choose`: `T(n, r + 1, 2) ≤ T(d, r, 2) + C(n - d, 2)`.
* `exists_card_free_ge`: supersaturation, after P. Erdős and M. Simonovits, *Supersaturated graphs
  and hypergraphs* (1983). A family of at most `(1 - ε) T(n, r, s)` sets of size `s` leaves at least
  `δ C(n, r)` of the `r`-subsets without a member of the family, where `δ > 0` depends on `r`, `s`
  and `ε`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

variable {α β : Type*}

/-- `S` is a Turán system on `X`: a family of `s`-subsets of `X` such that every `r`-subset of `X`
contains a member of `S`. -/
def IsTuranSystem (X : Finset α) (r s : ℕ) (S : Finset (Finset α)) : Prop :=
  S ⊆ powersetCard s X ∧ ∀ H ∈ powersetCard r X, ∃ A ∈ S, A ⊆ H

/-- The Turán number `T(n, r, s)`: the least number of `s`-subsets of an `n`-set `X` such that every
`r`-subset of `X` contains one of them. -/
def turanSystemNumber (n r s : ℕ) : ℕ :=
  sInf {m | ∃ S : Finset (Finset (Fin n)), IsTuranSystem univ r s S ∧ S.card = m}

/-- All `s`-subsets form a Turán system. -/
theorem isTuranSystem_powersetCard (X : Finset α) {r s : ℕ} (hsr : s ≤ r) :
    IsTuranSystem X r s (powersetCard s X) := by
  refine ⟨subset_rfl, fun H hH => ?_⟩
  rw [mem_powersetCard] at hH
  obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq (show s ≤ H.card by omega)
  exact ⟨A, mem_powersetCard.mpr ⟨hA.trans hH.1, hAc⟩, hA⟩

/-- A Turán system is transported by an injection. -/
theorem IsTuranSystem.map {X : Finset α} {r s : ℕ} {S : Finset (Finset α)}
    (h : IsTuranSystem X r s S) (e : α ↪ β) :
    IsTuranSystem (X.map e) r s (S.map (mapEmbedding e).toEmbedding) := by
  refine ⟨?_, fun H hH => ?_⟩
  · rw [powersetCard_map]
    exact map_subset_map.mpr h.1
  · rw [powersetCard_map, mem_map] at hH
    obtain ⟨H', hH', rfl⟩ := hH
    obtain ⟨A, hA, hAH⟩ := h.2 H' hH'
    exact ⟨A.map e, mem_map.mpr ⟨A, hA, rfl⟩, map_subset_map.mpr hAH⟩

/-- A Turán system on `X` has at least `T(|X|, r, s)` members. -/
theorem IsTuranSystem.turanSystemNumber_le {X : Finset α} {r s : ℕ} {S : Finset (Finset α)}
    (h : IsTuranSystem X r s S) : turanSystemNumber X.card r s ≤ S.card := by
  classical
  -- number the elements of `X`
  let f : X ↪ Fin X.card := X.equivFin.toEmbedding
  let S' : Finset (Finset (Fin X.card)) := S.image fun A => (A.subtype (· ∈ X)).map f
  have hS' : IsTuranSystem univ r s S' := by
    refine ⟨?_, fun H hH => ?_⟩
    · intro B hB
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
      obtain ⟨hAX, hAc⟩ := mem_powersetCard.mp (h.1 hA)
      refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
      rw [card_map, card_subtype, filter_true_of_mem (fun a ha => hAX ha), hAc]
    · let e : Fin X.card ↪ α := X.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
      have hsub : H.map e ⊆ X := by
        intro a ha
        obtain ⟨i, _, rfl⟩ := mem_map.mp ha
        exact (X.equivFin.symm i).2
      obtain ⟨A, hA, hAH⟩ := h.2 (H.map e) (mem_powersetCard.mpr
        ⟨hsub, by rw [card_map]; exact (mem_powersetCard.mp hH).2⟩)
      refine ⟨_, mem_image_of_mem _ hA, fun i hi => ?_⟩
      obtain ⟨⟨a, haX⟩, ha, rfl⟩ := mem_map.mp hi
      obtain ⟨j, hj, hja⟩ := mem_map.mp (hAH (mem_subtype.mp ha))
      have : f ⟨a, haX⟩ = j := by
        have h1 : X.equivFin.symm j = ⟨a, haX⟩ := Subtype.ext hja
        change X.equivFin ⟨a, haX⟩ = j
        rw [← h1, Equiv.apply_symm_apply]
      rwa [this]
  have h1 : turanSystemNumber X.card r s ≤ S'.card := Nat.sInf_le ⟨S', hS', rfl⟩
  exact h1.trans card_image_le

/-- On every finite set there is a Turán system with `T(|X|, r, s)` members, if `s ≤ r`. -/
theorem exists_isTuranSystem_card_eq (X : Finset α) {r s : ℕ} (hsr : s ≤ r) :
    ∃ S, IsTuranSystem X r s S ∧ S.card = turanSystemNumber X.card r s := by
  have hne : {m | ∃ S : Finset (Finset (Fin X.card)),
      IsTuranSystem univ r s S ∧ S.card = m}.Nonempty :=
    ⟨_, _, isTuranSystem_powersetCard univ hsr, rfl⟩
  obtain ⟨S, hS, hSc⟩ := Nat.sInf_mem hne
  let e : Fin X.card ↪ α := X.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hX : (univ : Finset (Fin X.card)).map e = X := by
    ext a
    simp only [mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (X.equivFin.symm i).2
    · intro ha
      exact ⟨X.equivFin ⟨a, ha⟩, by simp [e]⟩
  refine ⟨_, hX ▸ hS.map e, ?_⟩
  rw [card_map]
  exact hSc

theorem turanSystemNumber_le_choose (n : ℕ) {r s : ℕ} (hsr : s ≤ r) :
    turanSystemNumber n r s ≤ n.choose s := by
  have h := (isTuranSystem_powersetCard (univ : Finset (Fin n)) hsr).turanSystemNumber_le
  simpa using h

/-- `T(n, r', s) ≤ T(n, r, s)` for `r ≤ r'`. -/
theorem turanSystemNumber_antitone (n : ℕ) {r r' s : ℕ} (hsr : s ≤ r) (hrr : r ≤ r') :
    turanSystemNumber n r' s ≤ turanSystemNumber n r s := by
  obtain ⟨S, hS, hc⟩ := exists_isTuranSystem_card_eq (univ : Finset (Fin n)) hsr
  have hS' : IsTuranSystem univ r' s S := by
    refine ⟨hS.1, fun H hH => ?_⟩
    obtain ⟨H', hH', hc'⟩ := exists_subset_card_eq
      (show r ≤ H.card by rw [(mem_powersetCard.mp hH).2]; exact hrr)
    obtain ⟨A, hA, hAH⟩ := hS.2 H' (mem_powersetCard.mpr ⟨subset_univ _, hc'⟩)
    exact ⟨A, hA, hAH.trans hH'⟩
  have h := hS'.turanSystemNumber_le
  rw [hc] at h
  simpa using h

/-- If `r ≤ n`, a Turán system is not empty. -/
theorem turanSystemNumber_pos {n r s : ℕ} (hsr : s ≤ r) (hrn : r ≤ n) :
    0 < turanSystemNumber n r s := by
  obtain ⟨S, hS, hc⟩ := exists_isTuranSystem_card_eq (univ : Finset (Fin n)) hsr
  obtain ⟨H, hH⟩ := powersetCard_nonempty.mpr (show r ≤ (univ : Finset (Fin n)).card by simpa)
  obtain ⟨A, hA, -⟩ := hS.2 H hH
  have : 0 < S.card := card_pos.mpr ⟨A, hA⟩
  simpa [hc] using this

/-- `T(n, 2, 2) = C(n, 2)`; more generally `T(n, s, s) = C(n, s)`. -/
theorem turanSystemNumber_self (n s : ℕ) : turanSystemNumber n s s = n.choose s := by
  refine le_antisymm (turanSystemNumber_le_choose n le_rfl) ?_
  obtain ⟨S, hS, hc⟩ := exists_isTuranSystem_card_eq (univ : Finset (Fin n)) (le_refl s)
  have : powersetCard s (univ : Finset (Fin n)) ⊆ S := by
    intro H hH
    obtain ⟨A, hA, hAH⟩ := hS.2 H hH
    have h1 := (mem_powersetCard.mp (hS.1 hA)).2
    rwa [eq_of_subset_of_card_le hAH (by rw [h1, (mem_powersetCard.mp hH).2])] at hA
  have h := card_le_card this
  rw [hc] at h
  simpa using h

/-- A graph without independent `r`-sets on `d` vertices and a complete graph on `n - d` vertices
together have no independent `(r + 1)`-set: `T(n, r + 1, 2) ≤ T(d, r, 2) + C(n - d, 2)`. -/
theorem turanSystemNumber_le_add_choose {n d r : ℕ} (hr : 2 ≤ r) (hd : d ≤ n) :
    turanSystemNumber n (r + 1) 2 ≤ turanSystemNumber d r 2 + (n - d).choose 2 := by
  obtain ⟨X, -, hX⟩ := exists_subset_card_eq (show d ≤ (univ : Finset (Fin n)).card by simpa)
  obtain ⟨S, hS, hc⟩ := exists_isTuranSystem_card_eq X hr
  have h : IsTuranSystem univ (r + 1) 2 (S ∪ powersetCard 2 Xᶜ) := by
    refine ⟨union_subset (hS.1.trans (powersetCard_mono (subset_univ _)))
      (powersetCard_mono (subset_univ _)), fun H hH => ?_⟩
    have hHc := (mem_powersetCard.mp hH).2
    by_cases hr' : r ≤ (H ∩ X).card
    · obtain ⟨H', hH', hc'⟩ := exists_subset_card_eq hr'
      obtain ⟨A, hA, hAH⟩ := hS.2 H' (mem_powersetCard.mpr ⟨hH'.trans inter_subset_right, hc'⟩)
      exact ⟨A, mem_union_left _ hA, hAH.trans (hH'.trans inter_subset_left)⟩
    · have h2 : 2 ≤ (H \ X).card := by
        have := card_inter_add_card_sdiff H X
        omega
      obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq h2
      refine ⟨A, mem_union_right _ (mem_powersetCard.mpr ⟨fun a ha => ?_, hAc⟩),
        hA.trans sdiff_subset⟩
      exact mem_compl.mpr (mem_sdiff.mp (hA ha)).2
  have h1 := h.turanSystemNumber_le
  have h2 := card_union_le S (powersetCard 2 Xᶜ)
  rw [hc, hX, card_powersetCard, card_compl, Fintype.card_fin, hX] at h2
  rw [card_univ, Fintype.card_fin] at h1
  exact h1.trans h2

variable [DecidableEq α]

/-- The `r`-subsets of `X` that contain no member of `A`. -/
def freeSets (X : Finset α) (r : ℕ) (A : Finset (Finset α)) : Finset (Finset α) :=
  (powersetCard r X).filter fun H => ∀ a ∈ A, ¬ a ⊆ H

theorem mem_freeSets {X : Finset α} {r : ℕ} {A : Finset (Finset α)} {H : Finset α} :
    H ∈ freeSets X r A ↔ (H ⊆ X ∧ H.card = r) ∧ ∀ a ∈ A, ¬ a ⊆ H := by
  rw [freeSets, mem_filter, mem_powersetCard]

/-- Fewer than `T(|X|, r, s)` sets of size `s` leave an `r`-subset of `X` without a member. -/
theorem freeSets_nonempty {X : Finset α} {r s : ℕ} {A : Finset (Finset α)}
    (hA : ∀ a ∈ A, a.card = s)
    (h : (A.filter (· ⊆ X)).card < turanSystemNumber X.card r s) : (freeSets X r A).Nonempty := by
  by_contra hne
  refine absurd (IsTuranSystem.turanSystemNumber_le (S := A.filter (· ⊆ X)) (X := X) (r := r)
    (s := s) ⟨fun a ha => ?_, fun H hH => ?_⟩) (not_le.mpr h)
  · rw [mem_filter] at ha
    exact mem_powersetCard.mpr ⟨ha.2, hA a ha.1⟩
  · by_contra hcon
    push Not at hcon
    refine hne ⟨H, mem_freeSets.mpr ⟨mem_powersetCard.mp hH, fun a ha haH => ?_⟩⟩
    exact hcon a (mem_filter.mpr ⟨ha, haH.trans (mem_powersetCard.mp hH).1⟩) haH

/-- The number of `m`-subsets of `X` that contain a fixed `s`-subset `a` of `X`. -/
theorem card_filter_subset_powersetCard {X a : Finset α} (ha : a ⊆ X) {m : ℕ} (hm : a.card ≤ m) :
    ((powersetCard m X).filter (a ⊆ ·)).card = (X.card - a.card).choose (m - a.card) := by
  rw [← card_sdiff_of_subset ha, ← card_powersetCard]
  refine card_nbij' (· \ a) (· ∪ a) ?_ ?_ ?_ ?_
  · intro M hM
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard] at hM
    simp only [mem_coe, mem_powersetCard]
    exact ⟨sdiff_subset_sdiff hM.1.1 subset_rfl, by rw [card_sdiff_of_subset hM.2, hM.1.2]⟩
  · intro M hM
    simp only [mem_coe, mem_powersetCard] at hM
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard]
    refine ⟨⟨union_subset (hM.1.trans sdiff_subset) ha, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint (disjoint_of_subset_left hM.1 sdiff_disjoint), hM.2]
    omega
  · intro M hM
    simp only [coe_filter, Set.mem_ofPred_eq] at hM
    exact sdiff_union_of_subset hM.2
  · intro M hM
    simp only [mem_coe, mem_powersetCard] at hM
    change (M ∪ a) \ a = M
    rw [union_sdiff_right]
    exact sdiff_eq_self_of_disjoint (disjoint_of_subset_left hM.1 sdiff_disjoint)

/-- **Supersaturation** (P. Erdős and M. Simonovits, *Supersaturated graphs and hypergraphs*
(1983)) in the form used for Theorem 1.3 of N. Alon, P. Frankl and L. Lovász, *The chromatic number
of Kneser hypergraphs* (1986): for `s ≤ r` and `ε > 0` there is `δ > 0` such that, for all large
`n`, every family of at most `(1 - ε) T(n, r, s)` sets of size `s` in an `n`-set leaves at least
`δ C(n, r)` of the `r`-subsets without a member of the family. The proof averages over the
`m`-subsets for a fixed `m` at which `T(m, r, s) / C(m, s)` is close to its supremum. -/
theorem exists_card_free_ge {r s : ℕ} (hsr : s ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ A : Finset (Finset (Fin n)), (∀ a ∈ A, a.card = s) →
      (A.card : ℝ) ≤ (1 - ε) * turanSystemNumber n r s →
      δ * n.choose r ≤ (freeSets univ r A).card := by
  -- the ratio `T(n, r, s) / C(n, s)` and its supremum
  let q : ℕ → ℝ := fun n => turanSystemNumber n r s / n.choose s
  have hq1 : ∀ n, q n ≤ 1 := fun n =>
    div_le_one_of_le₀ (by exact_mod_cast turanSystemNumber_le_choose n hsr) (by positivity)
  have hbdd : BddAbove (Set.range q) := ⟨1, by rintro _ ⟨n, rfl⟩; exact hq1 n⟩
  set S := ⨆ n, q n with hS
  have hqr : 0 < q r := div_pos (by exact_mod_cast turanSystemNumber_pos hsr le_rfl)
    (by exact_mod_cast Nat.choose_pos hsr)
  have hSpos : 0 < S := lt_of_lt_of_le hqr (le_ciSup hbdd r)
  obtain ⟨m, hm⟩ : ∃ m, S * (1 - min ε 1 / 2) < q m := by
    refine exists_lt_of_lt_ciSup ?_
    have : 0 < min ε 1 := lt_min hε one_pos
    nlinarith
  set η := min ε 1 with hη
  have hη0 : 0 < η := lt_min hε one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηε : η ≤ ε := min_le_left _ _
  have hqm : 0 < q m := lt_of_le_of_lt (mul_nonneg hSpos.le (by linarith)) hm
  have hTm : 0 < turanSystemNumber m r s := by
    rcases Nat.eq_zero_or_pos (turanSystemNumber m r s) with h | h
    · simp [q, h] at hqm
    · exact h
  have hsm : s ≤ m := by
    by_contra h
    have := turanSystemNumber_le_choose m hsr
    rw [Nat.choose_eq_zero_of_lt (by omega)] at this
    omega
  have hrm : r ≤ m := by
    by_contra h
    have hE : IsTuranSystem (univ : Finset (Fin m)) r s ∅ := by
      refine ⟨empty_subset _, fun H hH => ?_⟩
      have h1 := (mem_powersetCard.mp hH).2
      have h2 := card_le_univ H
      rw [Fintype.card_fin] at h2
      omega
    have := hE.turanSystemNumber_le
    rw [card_univ, Fintype.card_fin, card_empty] at this
    omega
  have hms : 0 < (m.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hsm
  have hmr : 0 < (m.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrm
  refine ⟨η / 2 / m.choose r, by positivity, m, fun n hn A hA hAc => ?_⟩
  set F := freeSets (univ : Finset (Fin n)) r A with hF
  let P := powersetCard m (univ : Finset (Fin n))
  -- the `m`-sets with few members of `A`
  let G := P.filter fun M => (A.filter (· ⊆ M)).card < turanSystemNumber m r s
  have hns : 0 < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos (hsm.trans hn)
  have hPc : (P.card : ℝ) = n.choose m := by simp [P]
  -- double counting of the pairs `a ⊆ M`
  have hcount : (∑ M ∈ P, ((A.filter (· ⊆ M)).card : ℝ)) = A.card * (n - s).choose (m - s) := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := P) (t := A) (fun M a => a ⊆ M)
    have h2 : ∀ a ∈ A, (P.bipartiteBelow (fun M a => a ⊆ M) a).card = (n - s).choose (m - s) := by
      intro a ha
      have := card_filter_subset_powersetCard (subset_univ a) (m := m) (by rw [hA a ha]; exact hsm)
      rw [hA a ha, card_univ, Fintype.card_fin] at this
      exact this
    rw [sum_congr rfl h2, sum_const, smul_eq_mul] at h
    exact_mod_cast h
  have hbad : ((P.card : ℝ) - G.card) * turanSystemNumber m r s ≤
      A.card * (n - s).choose (m - s) := by
    rw [← hcount]
    have h1 : (P.card : ℝ) - G.card = ((P \ G).card : ℝ) := by
      rw [card_sdiff_of_subset (filter_subset _ _), Nat.cast_sub (card_le_card (filter_subset _ _))]
    rw [h1, ← nsmul_eq_mul]
    calc (P \ G).card • (turanSystemNumber m r s : ℝ)
        ≤ ∑ M ∈ P \ G, ((A.filter (· ⊆ M)).card : ℝ) := by
          refine card_nsmul_le_sum _ _ _ fun M hM => ?_
          rw [mem_sdiff, mem_filter, not_and, not_lt] at hM
          exact_mod_cast hM.2 hM.1
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => by positivity
  -- `C(n, m) C(m, s) = C(n, s) C(n - s, m - s)`
  have hch : (n.choose m : ℝ) * m.choose s = n.choose s * (n - s).choose (m - s) := by
    exact_mod_cast Nat.choose_mul hsm
  have hAle : (A.card : ℝ) * (n - s).choose (m - s) ≤ (1 - η) * S * (n.choose m * m.choose s) := by
    have h1 : (turanSystemNumber n r s : ℝ) ≤ S * n.choose s := by
      have := le_ciSup hbdd n
      exact (div_le_iff₀ hns).mp this
    have h2 : (A.card : ℝ) ≤ (1 - η) * (S * n.choose s) := by
      calc (A.card : ℝ) ≤ (1 - ε) * turanSystemNumber n r s := hAc
        _ ≤ (1 - η) * turanSystemNumber n r s := by
            apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith)
    calc (A.card : ℝ) * (n - s).choose (m - s)
        ≤ (1 - η) * (S * n.choose s) * (n - s).choose (m - s) := by gcongr
      _ = (1 - η) * S * (n.choose s * (n - s).choose (m - s)) := by ring
      _ = _ := by rw [hch]
  have hTq : S * (1 - η / 2) * m.choose s ≤ turanSystemNumber m r s := by
    have : S * (1 - η / 2) < turanSystemNumber m r s / m.choose s := hm
    exact ((lt_div_iff₀ hms).mp this).le
  have hG : η / 2 * n.choose m ≤ G.card := by
    have hGle : (0 : ℝ) ≤ P.card - G.card := by
      have : G.card ≤ P.card := card_le_card (filter_subset _ _)
      have : (G.card : ℝ) ≤ P.card := by exact_mod_cast this
      linarith
    have h1 : ((P.card : ℝ) - G.card) * (S * (1 - η / 2) * m.choose s) ≤
        (1 - η) * S * (n.choose m * m.choose s) :=
      (mul_le_mul_of_nonneg_left hTq hGle).trans (hbad.trans hAle)
    have h2 : ((P.card : ℝ) - G.card) * (1 - η / 2) ≤ (1 - η) * n.choose m := by
      have h3 : 0 < S * m.choose s := by positivity
      refine le_of_mul_le_mul_right ?_ h3
      calc _ = ((P.card : ℝ) - G.card) * (S * (1 - η / 2) * m.choose s) := by ring
        _ ≤ _ := h1
        _ = _ := by ring
    rw [hPc] at h2
    nlinarith [mul_nonneg hη0.le (Nat.cast_nonneg (α := ℝ) G.card)]
  -- each `m`-set of `G` contains a free `r`-set
  have hGF : (G.card : ℝ) ≤ F.card * (n - r).choose (m - r) := by
    have h := card_mul_le_card_mul (s := G) (t := F) (fun M H => H ⊆ M) (m := 1)
      (n := (n - r).choose (m - r)) ?_ ?_
    · rw [mul_one] at h
      exact_mod_cast h
    · intro M hM
      rw [mem_filter, mem_powersetCard] at hM
      obtain ⟨H, hH⟩ := freeSets_nonempty (X := M) (r := r) hA (by rw [hM.1.2]; exact hM.2)
      rw [mem_freeSets] at hH
      exact card_pos.mpr ⟨H, mem_filter.mpr ⟨mem_freeSets.mpr
        ⟨⟨subset_univ _, hH.1.2⟩, hH.2⟩, hH.1.1⟩⟩
    · intro H hH
      rw [mem_freeSets] at hH
      have := card_filter_subset_powersetCard (subset_univ H) (m := m) (by rw [hH.1.2]; exact hrm)
      rw [hH.1.2, card_univ, Fintype.card_fin] at this
      rw [← this]
      exact card_le_card (filter_subset_filter _ (filter_subset _ _))
  have hch' : (n.choose m : ℝ) * m.choose r = n.choose r * (n - r).choose (m - r) := by
    exact_mod_cast Nat.choose_mul hrm
  have hpos : 0 < ((n - r).choose (m - r) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hn r)
  refine le_of_mul_le_mul_right ?_ hpos
  calc η / 2 / m.choose r * n.choose r * (n - r).choose (m - r)
      = η / 2 / m.choose r * (n.choose r * (n - r).choose (m - r)) := by ring
    _ = η / 2 * n.choose m := by rw [← hch']; field_simp
    _ ≤ _ := hG.trans hGF

end TopComb
