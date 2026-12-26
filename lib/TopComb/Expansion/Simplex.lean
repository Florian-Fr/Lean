module

public import TopComb.Expansion.Averaging

/-!
# Coboundary expansion of the simplex and its skeleta

Let `S` be a complex on `N` vertices that contains all sets with `n + 1` vertices. Coning from a
vertex `u` is a contraction of `S`, and averaging over all `u` gives
`N · ‖[φ]‖ ≤ (n + 1) · ‖δφ‖` for the Hamming norm (`isExpanding_complete`): this is Proposition 2.1
of R. Meshulam and N. Wallach, *Homological connectivity of random k-dimensional complexes*
(arXiv:math/0609773), found independently by M. Gromov (2010).

* `isExpanding_complete_normalized`: in the normalized Hamming norm the constant is `N / (N - n)`,
  which is at least `1`; `isCofilling_complete_normalized`: the cofilling inequality with
  constant `1`;
* `skeleton α m`: the complex of all sets with at most `m` elements, the skeleton of dimension
  `m - 1` of the simplex;
* `cohomologyVanishes_complete`: the cohomology of a complete complex vanishes.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Expansion

variable {α : Type*} [DecidableEq α] {S : Set (Finset α)} {n : ℕ}

/-- The cone from the vertex `u`: the face `τ` goes to `{u} ∪ τ`, and to nothing if `u ∈ τ`. -/
def coneFaces (u : α) (τ : Finset α) : Finset (Finset α) := if u ∈ τ then ∅ else {insert u τ}

theorem sum_coneFaces (u : α) (τ : Finset α) (φ : Finset α → ZMod 2) :
    ∑ η ∈ coneFaces u τ, φ η = if u ∈ τ then 0 else φ (insert u τ) := by
  unfold coneFaces
  split_ifs <;> simp

/-- The cone from a vertex is a contraction. -/
theorem isContraction_coneFaces (u : α) : IsContraction S n (coneFaces u) := by
  intro τ _ _ φ
  simp only [sum_coneFaces]
  by_cases hu : u ∈ τ
  · rw [ite_eq_left hu, Finset.sum_eq_single u, ite_eq_right (Finset.notMem_erase u τ),
      Finset.insert_erase hu]
    · exact CharTwo.add_self_eq_zero _
    · intro v _ hv
      rw [ite_eq_left (Finset.mem_erase.2 ⟨hv.symm, hu⟩)]
    · exact fun h => absurd hu h
  · rw [ite_eq_right hu, cobdTwo_apply, Finset.sum_insert hu, Finset.erase_insert hu]
    congr 1
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [ite_eq_right fun h => hu (Finset.mem_of_mem_erase h),
      Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hv hu).symm]

variable [Fintype α]

/-- **Coboundary expansion of the simplex** (Proposition 2.1 of R. Meshulam and N. Wallach,
arXiv:math/0609773; M. Gromov 2010): if `S` contains all sets with `n + 1` vertices, then
`‖δφ‖ ≥ N / (n + 1) · ‖[φ]‖` for the Hamming norm, where `N` is the number of vertices. -/
theorem isExpanding_complete (hS : ∀ s : Finset α, #s = n + 1 → s ∈ S) :
    IsExpanding (hammingNorm α) S n (Fintype.card α / (n + 1)) := by
  classical
  refine isExpanding_of_contractions (fun _ => 1) (fun _ => zero_le_one) coneFaces
    (fun u => isContraction_coneFaces u) (fun u τ _ hτ η hη => ?_) (by positivity) fun η _ hη => ?_
  · unfold coneFaces at hη
    split_ifs at hη with hu
    · simp at hη
    · rw [Finset.mem_singleton] at hη
      have : #η = n + 1 := by rw [hη, Finset.card_insert_of_notMem hu, hτ]
      exact ⟨hS η this, this⟩
  · have hle : ∀ u, ∑ τ ∈ (SetChain.facesFin S n).filter (η ∈ coneFaces u ·), (1 : ℝ) ≤
        if u ∈ η then 1 else 0 := by
      intro u
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsub : (SetChain.facesFin S n).filter (η ∈ coneFaces u ·) ⊆
          if u ∈ η then {η.erase u} else ∅ := by
        intro τ hτ
        have h1 := (Finset.mem_filter.1 hτ).2
        unfold coneFaces at h1
        split_ifs at h1 with hu
        · simp at h1
        · rw [Finset.mem_singleton] at h1
          subst h1
          simp [hu]
      have := Finset.card_le_card hsub
      split_ifs with hu <;> simp only [hu, ite_true, ite_false] at this
      · exact_mod_cast this
      · exact_mod_cast this
    refine (Finset.sum_le_sum fun u _ => hle u).trans ?_
    rw [Finset.sum_boole]
    simp [hη]

omit [DecidableEq α] in
theorem facesFin_eq_powersetCard (hS : ∀ s : Finset α, #s = n → s ∈ S) :
    SetChain.facesFin S n = univ.powersetCard n := by
  ext s
  rw [SetChain.mem_facesFin, Finset.mem_powersetCard]
  exact ⟨fun h => ⟨Finset.subset_univ _, h.2⟩, fun h => ⟨hS s h.2, h.2⟩⟩

omit [DecidableEq α] in
theorem card_facesFin_complete (hS : ∀ s : Finset α, #s = n → s ∈ S) :
    #(SetChain.facesFin S n) = (Fintype.card α).choose n := by
  rw [facesFin_eq_powersetCard hS, Finset.card_powersetCard, Finset.card_univ]

/-- For the normalized Hamming norm the distance to the coboundaries is the Hamming distance divided
by the number of faces. -/
theorem classNorm_normalizedNorm (φ : Finset α → ZMod 2) :
    classNorm (normalizedNorm S) S n φ =
      classNorm (hammingNorm α) S n φ / #(SetChain.facesFin S n) := by
  have h : ∀ ψ : Finset α → ZMod 2, (normalizedNorm S).norm S n ψ =
      (hammingNorm α).norm S n ψ / #(SetChain.facesFin S n) := fun ψ => by
    rw [normalizedNorm_norm, hammingNorm_norm]
  refine le_antisymm ?_ ?_
  · obtain ⟨ψ, hψ⟩ := exists_classNorm_eq (N := hammingNorm α) (S := S) (n := n) φ
    rw [hψ, ← h]
    exact classNorm_le φ ψ
  · obtain ⟨ψ, hψ⟩ := exists_classNorm_eq (N := normalizedNorm S) (S := S) (n := n) φ
    rw [hψ, h]
    exact div_le_div_of_nonneg_right (classNorm_le φ ψ) (Nat.cast_nonneg _)

/-- **Coboundary expansion of the simplex, normalized**: if `S` contains all sets with at most
`n + 1` vertices, `n < N`, then `‖δφ‖ ≥ N / (N - n) · ‖[φ]‖` for the normalized Hamming norm. This
is (1) of A. Lubotzky, R. Meshulam and S. Mozes (arXiv:1407.6303). -/
theorem isExpanding_complete_normalized (hS : ∀ s : Finset α, #s = n ∨ #s = n + 1 → s ∈ S)
    (hn : n < Fintype.card α) :
    IsExpanding (normalizedNorm S) S n (Fintype.card α / (Fintype.card α - n)) := by
  intro φ
  have h := isExpanding_complete (fun s hs => hS s (Or.inr hs)) φ
  rw [normalizedNorm_norm, ← hammingNorm_norm, classNorm_normalizedNorm,
    card_facesFin_complete fun s hs => hS s (Or.inl hs),
    card_facesFin_complete fun s hs => hS s (Or.inr hs)]
  have h1 : (0 : ℝ) < (Fintype.card α).choose n := by exact_mod_cast Nat.choose_pos hn.le
  have h2 : (0 : ℝ) < (Fintype.card α).choose (n + 1) := by exact_mod_cast Nat.choose_pos hn
  have h3 : (0 : ℝ) < Fintype.card α - n := by
    rw [sub_pos]; exact_mod_cast hn
  have h4 : ((Fintype.card α).choose (n + 1) : ℝ) * (n + 1) =
      (Fintype.card α).choose n * (Fintype.card α - n) := by
    have := Nat.choose_succ_right_eq (Fintype.card α) n
    rw [← Nat.cast_sub hn.le]
    exact_mod_cast this
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) h2]
  calc (Fintype.card α : ℝ) * classNorm (hammingNorm α) S n φ * (Fintype.card α).choose (n + 1)
      ≤ (hammingNorm α).norm S (n + 1) (cobdTwo φ) * (n + 1) * (Fintype.card α).choose (n + 1) :=
        mul_le_mul_of_nonneg_right h h2.le
    _ = _ := by linear_combination (hammingNorm α).norm S (n + 1) (cobdTwo φ) * h4

/-- The normalized expansion constant of the simplex is at least `1`. -/
theorem isExpanding_complete_one (hS : ∀ s : Finset α, #s = n ∨ #s = n + 1 → s ∈ S)
    (hn : n < Fintype.card α) : IsExpanding (normalizedNorm S) S n 1 := by
  refine (isExpanding_complete_normalized hS hn).mono ?_
  have h3 : (0 : ℝ) < Fintype.card α - n := by
    rw [sub_pos]; exact_mod_cast hn
  rw [le_div_iff₀ h3, one_mul]
  simp

/-- **The cofilling inequality of the simplex**: every coboundary has a cofilling of at most the
same normalized norm. -/
theorem isCofilling_complete_normalized (hS : ∀ s : Finset α, #s = n ∨ #s = n + 1 → s ∈ S)
    (hn : n < Fintype.card α) : IsCofilling (normalizedNorm S) S n 1 := by
  simpa using (isExpanding_complete_one hS hn).isCofilling one_pos

omit [Fintype α] in
/-- The cohomology of a nonempty complete complex vanishes. -/
theorem cohomologyVanishes_complete [Nonempty α] (hS : ∀ s : Finset α, #s = n + 1 → s ∈ S) :
    CohomologyVanishes S n := by
  obtain ⟨u⟩ := ‹Nonempty α›
  refine (isContraction_coneFaces u).cohomologyVanishes fun τ _ hτ η hη => ?_
  unfold coneFaces at hη
  split_ifs at hη with hu
  · simp at hη
  · rw [Finset.mem_singleton] at hη
    have : #η = n + 1 := by rw [hη, Finset.card_insert_of_notMem hu, hτ]
    exact ⟨hS η this, this⟩

/-- The complex of all sets with at most `m` elements: the skeleton of dimension `m - 1` of the
simplex with vertex set `α`. -/
def skeleton (α : Type*) (m : ℕ) : Set (Finset α) := {s | #s ≤ m}

omit [DecidableEq α] [Fintype α] in
theorem mem_skeleton {m : ℕ} {s : Finset α} : s ∈ skeleton α m ↔ #s ≤ m := Iff.rfl

omit [DecidableEq α] [Fintype α] in
theorem skeleton_down {m : ℕ} : ∀ s ∈ skeleton α m, ∀ t ⊆ s, t ∈ skeleton α m :=
  fun _ hs _ hts => (Finset.card_le_card hts).trans hs

/-- **The skeleta of the simplex are coboundary expanders** with constant at least `1` in the
normalized Hamming norm, in all degrees below the dimension. -/
theorem isExpanding_skeleton {m : ℕ} (hn : n < m) (hm : m ≤ Fintype.card α) :
    IsExpanding (normalizedNorm (skeleton α m)) (skeleton α m) n 1 :=
  isExpanding_complete_one (fun s hs => by
    rw [mem_skeleton]; rcases hs with hs | hs <;> omega) (hn.trans_le hm)

end TopComb.Expansion
