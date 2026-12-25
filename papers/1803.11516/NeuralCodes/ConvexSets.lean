module

public import NeuralCodes.Realization
public import Mathlib.Analysis.Convex.Radon

/-!
# Every code is realized by convex sets

M. Franke and S. Muthiah, *Every binary code can be realized by convex sets* (2018,
arXiv:1711.03185): if the receptive fields need not be open or closed, then every code with `k`
nonempty codewords has a realization by convex sets in `ℝ^{k-1}`, and for the code of all
subsets of `[n]` with `n - 1` elements no smaller dimension suffices.

The construction places the nonempty codewords `w_0, …, w_m` on the pieces
`S_i = {x | x_j ≥ 0, x_{i-1} > 0, x_j = 0 for j ≥ i}` of the orthant of `ℝ^m`. A proper convex
combination of points of `S_i` and `S_j` with `i ≤ j` lies in `S_j`, so every union of pieces is
convex. In the paper the pieces are intersected with a simplex.

## Main results

* `NeuralCodes.Code.IsConvexRealizable`: realizations by convex sets in `ℝ^d`.
* `NeuralCodes.isConvexRealizable_card_sub_one`: Theorem 1 of arXiv:1711.03185.
* `NeuralCodes.isLeast_codimOneCode`: Theorem 2 of arXiv:1711.03185.
-/

@[expose] public section

open Set Finset

namespace NeuralCodes

/-- `C` has a realization in `ℝ^d` by convex sets, which need not be open or closed. The stimulus
space is an arbitrary subset of `ℝ^d` that contains them. -/
def Code.IsConvexRealizable {n : ℕ} (C : Code n) (d : ℕ) : Prop :=
  ∃ R : Realization C d, ∀ i, Convex ℝ (R.U i)

/-! ### Pieces of the orthant -/

/-- The points of the orthant of `ℝ^m` whose last nonzero coordinate has index `i - 1`; for `i = 0`
the origin. -/
def orthantPiece {m : ℕ} (i : Fin (m + 1)) : Set (E m) :=
  {x | (∀ j, 0 ≤ x j) ∧ (∀ j : Fin m, i ≤ j.castSucc → x j = 0) ∧
    ∀ j : Fin m, j.succ = i → 0 < x j}

section Pieces

variable {m : ℕ}

theorem orthantPiece_nonempty (i : Fin (m + 1)) : (orthantPiece i).Nonempty := by
  refine ⟨WithLp.toLp 2 fun j => if j.castSucc < i then 1 else 0, fun j => ?_, fun j hj => ?_,
    fun j hj => ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · simp [not_lt.mpr hj]
  · simp [← hj]

theorem eq_of_mem_orthantPiece {i i' : Fin (m + 1)} {x : E m} (h : x ∈ orthantPiece i)
    (h' : x ∈ orthantPiece i') : i = i' := by
  have key : ∀ {i i' : Fin (m + 1)}, x ∈ orthantPiece i → x ∈ orthantPiece i' → ¬ i < i' := by
    intro i i' h h' hlt
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt hlt)
    exact (h'.2.2 j rfl).ne' (h.2.1 j (Fin.le_castSucc_iff.mpr hlt))
  exact le_antisymm (not_lt.mp (key h' h)) (not_lt.mp (key h h'))

theorem exists_mem_orthantPiece {x : E m} (hx : ∀ j, 0 ≤ x j) : ∃ i, x ∈ orthantPiece i := by
  classical
  let P : Finset (Fin (m + 1)) := univ.filter fun i => ∀ j : Fin m, i ≤ j.castSucc → x j = 0
  have hP : P.Nonempty :=
    ⟨Fin.last m, by simp [P, Fin.last_le_iff, Fin.castSucc_ne_last]⟩
  have hmem := (Finset.mem_filter.mp (P.min'_mem hP)).2
  refine ⟨P.min' hP, hx, hmem, fun j hj => (hx j).lt_of_ne' fun h0 => ?_⟩
  have hjP : j.castSucc ∈ P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j' hj' => ?_⟩
    rcases eq_or_lt_of_le hj' with h | h
    · rwa [← Fin.castSucc_injective _ h]
    · exact hmem j' (hj ▸ Fin.succ_le_castSucc_iff.mpr (Fin.castSucc_lt_castSucc_iff.mp h))
  have := P.min'_le _ hjP
  rw [← hj] at this
  exact absurd this (not_le.mpr j.castSucc_lt_succ)

/-- Every union of pieces of the orthant is convex. -/
theorem convex_biUnion_orthantPiece (I : Set (Fin (m + 1))) :
    Convex ℝ (⋃ i ∈ I, orthantPiece i) := by
  have key : ∀ {i i' : Fin (m + 1)} {x y : E m} {a b : ℝ}, i ≤ i' → x ∈ orthantPiece i →
      y ∈ orthantPiece i' → 0 ≤ a → 0 < b → a • x + b • y ∈ orthantPiece i' := by
    intro i i' x y a b hii' hx hy ha hb
    refine ⟨fun j => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · have := mul_nonneg ha (hx.1 j)
      have := mul_nonneg hb.le (hy.1 j)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    · simp [hx.2.1 j (hii'.trans hj), hy.2.1 j hj]
    · have := mul_nonneg ha (hx.1 j)
      have := mul_pos hb (hy.2.2 j hj)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
  intro x hx y hy a b ha hb hab
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
  obtain ⟨i', hi', hyi⟩ := mem_iUnion₂.mp hy
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simpa using hy
  rcases hb.eq_or_lt with rfl | hb'
  · obtain rfl : a = 1 := by linarith
    simpa using hx
  rcases le_total i i' with h | h
  · exact mem_iUnion₂.mpr ⟨i', hi', key h hxi hyi ha hb'⟩
  · exact mem_iUnion₂.mpr ⟨i, hi, add_comm (a • x) (b • y) ▸ key h hyi hxi hb ha'⟩

end Pieces

/-! ### The realization -/

section Construction

variable {n m : ℕ} {C : Code n} (w : Fin (m + 1) ≃ {c // c ∈ C.erase ∅})

/-- The union of the pieces of the codewords that contain `j`. -/
def pieceField (j : Fin n) : Set (E m) :=
  ⋃ i ∈ {i | j ∈ (w i : Finset (Fin n))}, orthantPiece i

theorem mem_pieceField_iff {j : Fin n} {i : Fin (m + 1)} {x : E m} (hx : x ∈ orthantPiece i) :
    x ∈ pieceField w j ↔ j ∈ (w i : Finset (Fin n)) := by
  constructor
  · intro h
    obtain ⟨i', hi', hxi⟩ := mem_iUnion₂.mp h
    rwa [eq_of_mem_orthantPiece hx hxi]
  · exact fun h => mem_iUnion₂.mpr ⟨i, h, hx⟩

theorem pieceField_subset (j : Fin n) : pieceField w j ⊆ {x | ∀ j, 0 ≤ x j} :=
  iUnion₂_subset fun _ _ _ hx => hx.1

open Classical in
/-- The realization of `C` on the pieces of the orthant. The stimulus space is `ℝ^m` if the empty
word belongs to `C`, and the orthant otherwise. -/
noncomputable def orthantRealization (h : ∅ ∈ C → 0 < m) : Realization C m where
  X := if ∅ ∈ C then univ else {x | ∀ j, 0 ≤ x j}
  U := pieceField w
  subset j := by
    split_ifs
    · exact subset_univ _
    · exact pieceField_subset w j
  code σ := by
    have hpos : ∀ x : E m, (∀ j, 0 ≤ x j) → ∃ i, {j | x ∈ pieceField w j} =
        ((w i : Finset (Fin n)) : Set (Fin n)) := fun x hx => by
      obtain ⟨i, hi⟩ := exists_mem_orthantPiece hx
      exact ⟨i, by ext j; exact mem_pieceField_iff w hi⟩
    constructor
    · intro hσ
      rcases Finset.eq_empty_or_nonempty σ with rfl | hne
      · refine ⟨WithLp.toLp 2 fun _ => -1, by simp [hσ], ?_⟩
        ext j
        simp only [mem_ofPred_eq, Finset.coe_empty, mem_empty_iff_false, iff_false]
        intro hj
        have := pieceField_subset w j hj ⟨0, h hσ⟩
        norm_num at this
      · obtain ⟨i, hi⟩ := w.surjective ⟨σ, Finset.mem_erase.mpr ⟨hne.ne_empty, hσ⟩⟩
        obtain ⟨x, hx⟩ := orthantPiece_nonempty i
        refine ⟨x, ?_, ?_⟩
        · split_ifs
          · trivial
          · exact hx.1
        · ext j
          rw [mem_ofPred_eq, mem_pieceField_iff w hx, hi, Finset.mem_coe]
    · rintro ⟨x, hxX, hxσ⟩
      by_cases hx : ∀ j, 0 ≤ x j
      · obtain ⟨i, hi⟩ := hpos x hx
        rw [hi] at hxσ
        rw [← Finset.coe_injective hxσ]
        exact Finset.mem_of_mem_erase (w i).2
      · have hC : ∅ ∈ C := by
          by_contra hC
          rw [ite_eq_right hC] at hxX
          exact hx hxX
        have : (σ : Set (Fin n)) = ∅ := by
          rw [← hxσ]
          exact eq_empty_of_forall_notMem fun j hj => hx (pieceField_subset w j hj)
        rwa [Finset.coe_eq_empty.mp this]

end Construction

/-- **Theorem 1 of M. Franke and S. Muthiah**, *Every binary code can be realized by convex sets*
(2018, arXiv:1711.03185). A code with `k` nonempty codewords has a realization by convex sets in
`ℝ^{k-1}`. A code that consists of the empty word and one further word needs two points, hence
`k ≠ 1` if the empty word belongs to the code. -/
theorem isConvexRealizable_card_sub_one {n : ℕ} (C : Code n)
    (h : ∅ ∈ C → (C.erase ∅).card ≠ 1) : C.IsConvexRealizable ((C.erase ∅).card - 1) := by
  rcases Nat.eq_zero_or_pos (C.erase ∅).card with h0 | hpos
  · have hC : ∀ σ ∈ C, σ = ∅ := fun σ hσ => by
      by_contra hne
      exact Finset.notMem_empty σ
        (Finset.card_eq_zero.mp h0 ▸ Finset.mem_erase.mpr ⟨hne, hσ⟩)
    refine ⟨⟨{_x | ∅ ∈ C}, fun _ => ∅, fun _ => empty_subset _, fun σ => ⟨fun hσ => ?_, ?_⟩⟩,
      fun _ => convex_empty⟩
    · obtain rfl := hC σ hσ
      exact ⟨0, hσ, by simp⟩
    · rintro ⟨x, hx, hxσ⟩
      have : (σ : Set (Fin n)) = ∅ := by rw [← hxσ]; simp
      rw [Finset.coe_eq_empty.mp this]
      exact hx
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hm, Nat.succ_sub_one]
    have w : Fin (m + 1) ≃ {c // c ∈ C.erase ∅} := (Finset.equivFinOfCardEq hm).symm
    exact ⟨orthantRealization w fun h0 => Nat.pos_of_ne_zero fun hm0 => h h0 (by rw [hm, hm0]),
      fun j => convex_biUnion_orthantPiece _⟩

/-- **Theorem 1 of arXiv:1711.03185**, without the bound on the dimension: every code has a
realization by convex sets. -/
theorem exists_isConvexRealizable {n : ℕ} (C : Code n) : ∃ d, C.IsConvexRealizable d := by
  by_cases h : ∅ ∈ C ∧ (C.erase ∅).card = 1
  · obtain ⟨h0, h1⟩ := h
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
    have hcC : c ∈ C.erase ∅ := hc ▸ Finset.mem_singleton_self c
    obtain ⟨hcne, hcC'⟩ := Finset.mem_erase.mp hcC
    refine ⟨1, ⟨univ, fun i => {x | i ∈ c ∧ 0 ≤ x 0}, fun _ => subset_univ _, fun σ => ?_⟩,
      fun i => ?_⟩
    · constructor
      · intro hσ
        by_cases hσ0 : σ = ∅
        · exact ⟨WithLp.toLp 2 fun _ => -1, trivial, by ext; simp [hσ0]⟩
        · have : σ = c := Finset.mem_singleton.mp (hc ▸ Finset.mem_erase.mpr ⟨hσ0, hσ⟩)
          exact ⟨0, trivial, by ext; simp [this]⟩
      · rintro ⟨x, -, hx⟩
        by_cases hx0 : 0 ≤ x 0
        · have : c = σ := Finset.coe_injective (by rw [← hx]; ext; simp [hx0])
          exact this ▸ hcC'
        · have : (∅ : Finset (Fin n)) = σ := Finset.coe_injective (by rw [← hx]; ext; simp [hx0])
          exact this ▸ h0
    · intro x hx y hy a b ha hb _
      refine ⟨hx.1, ?_⟩
      have := mul_nonneg ha hx.2
      have := mul_nonneg hb hy.2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
  · exact ⟨_, isConvexRealizable_card_sub_one C fun h0 h1 => h ⟨h0, h1⟩⟩

/-- In dimension zero only codes with at most one word are realized. In particular the code that
consists of the empty word and one further word is not realized in `ℝ^0`. -/
theorem Code.IsConvexRealizable.card_le_one {n : ℕ} {C : Code n} (h : C.IsConvexRealizable 0) :
    C.card ≤ 1 := by
  obtain ⟨R, -⟩ := h
  refine Finset.card_le_one.mpr fun σ hσ τ hτ => ?_
  obtain ⟨x, -, rfl⟩ := R.exists_codeAt_eq hσ
  obtain ⟨y, -, rfl⟩ := R.exists_codeAt_eq hτ
  rw [Subsingleton.elim x y]

/-! ### The dimension cannot be lowered in general -/

/-- The code of all subsets of `[n]` with `n - 1` elements. -/
def codimOneCode (n : ℕ) : Code n :=
  univ.filter fun σ => σ.card + 1 = n

theorem mem_codimOneCode {n : ℕ} {σ : Finset (Fin n)} :
    σ ∈ codimOneCode n ↔ σ.card + 1 = n := by
  simp [codimOneCode]

theorem card_codimOneCode (n : ℕ) : (codimOneCode (n + 1)).card = n + 1 := by
  have : codimOneCode (n + 1) = Finset.powersetCard n univ := by
    ext σ
    simp [mem_codimOneCode, Finset.mem_powersetCard]
  rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    Nat.choose_succ_self_right]

/-- By Helly's theorem `codimOneCode n` has no realization by convex sets in `ℝ^d` for
`d + 1 < n`. -/
theorem le_of_isConvexRealizable_codimOneCode {n d : ℕ}
    (h : (codimOneCode n).IsConvexRealizable d) : n ≤ d + 1 := by
  by_contra! hlt
  obtain ⟨R, hR⟩ := h
  have hne : (⋂ i ∈ (Finset.univ : Finset (Fin n)), R.U i).Nonempty := by
    refine Convex.helly_theorem (𝕜 := ℝ) (by simpa using hlt.le) (fun i _ => hR i)
      fun I _ hI => ?_
    rw [finrank_euclideanSpace_fin] at hI
    obtain ⟨J, hIJ, -, hJ⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ I)
      (n := n - 1) (by omega) (by simp)
    obtain ⟨x, -, hx⟩ := R.exists_codeAt_eq (mem_codimOneCode.mpr (by omega : J.card + 1 = n))
    exact ⟨x, mem_iInter₂.mpr fun i hi => R.mem_codeAt.mp (hx ▸ hIJ hi)⟩
  obtain ⟨x, hx⟩ := hne
  have hxU : ∀ i, x ∈ R.U i := fun i => mem_iInter₂.mp hx i (Finset.mem_univ i)
  have hxC := mem_codimOneCode.mp (R.codeAt_mem (R.subset ⟨0, by omega⟩ (hxU _)))
  have hcode : R.codeAt x = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun i => R.mem_codeAt.mpr (hxU i)
  rw [hcode, Finset.card_univ, Fintype.card_fin] at hxC
  omega

/-- **Theorem 2 of M. Franke and S. Muthiah**, *Every binary code can be realized by convex sets*
(2018, arXiv:1711.03185). The least dimension of a realization of `codimOneCode n` by convex sets is
`n - 1`. -/
theorem isLeast_codimOneCode (n : ℕ) :
    IsLeast {d | (codimOneCode n).IsConvexRealizable d} (n - 1) := by
  refine ⟨?_, fun d hd => by have := le_of_isConvexRealizable_codimOneCode hd; omega⟩
  rcases n with _ | _ | n
  · simpa [codimOneCode] using isConvexRealizable_card_sub_one (codimOneCode 0)
      (by simp [mem_codimOneCode])
  · refine ⟨⟨univ, fun _ => ∅, fun _ => empty_subset _, fun σ => ?_⟩, fun _ => convex_empty⟩
    rw [mem_codimOneCode]
    constructor
    · intro h
      exact ⟨0, trivial, by simp [Finset.card_eq_zero.mp (Nat.succ_injective h)]⟩
    · rintro ⟨x, -, hx⟩
      have : (σ : Set (Fin 1)) = ∅ := by rw [← hx]; simp
      simp [Finset.coe_eq_empty.mp this]
  · have h0 : ∅ ∉ codimOneCode (n + 2) := by simp [mem_codimOneCode]
    have := isConvexRealizable_card_sub_one (codimOneCode (n + 2)) fun h => absurd h h0
    rwa [Finset.erase_eq_of_notMem h0, card_codimOneCode] at this

/-- **Corollary 1 of arXiv:1711.03185.** No dimension suffices for the realization of all codes by
convex sets. -/
theorem exists_not_isConvexRealizable (d : ℕ) : ∃ (n : ℕ) (C : Code n), ∀ d' ≤ d,
    ¬ C.IsConvexRealizable d' :=
  ⟨d + 2, codimOneCode (d + 2), fun d' hd' h => by
    have := le_of_isConvexRealizable_codimOneCode h
    omega⟩

end NeuralCodes
