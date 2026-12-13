module

public import FairDivisionKKM.Necklace.Defs
public import Mathlib.Data.List.Chain
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Splittings of an interval as lists of pieces

An auxiliary encoding for the proof of Theorem 2.7 of arXiv:1701.04955, where splittings of
subnecklaces are glued. A splitting of the interval `[α, ω]` is a list of pieces
`[lo, hi]` with owners, consecutive and covering `[α, ω]` (`Tiles α ω L`); `share G L j` is the
increment of `G` on the pieces of `j`; `AdjOK σ` is the binary condition for two consecutive
pieces under an assignment `σ` of binary strings. This file collects the operations on such lists
(concatenation, translation, relabeling, splitting at a point) and the passage to cut sequences
indexed by `Fin`.
-/

@[expose] public section

noncomputable section

open Finset

namespace FairDivisionKKM.Pieces

/-- A piece `[lo, hi]` of a splitting of an interval, given to the thief `owner`. -/
structure Piece (ι : Type*) where
  /-- left end -/
  lo : ℝ
  /-- right end -/
  hi : ℝ
  /-- the thief receiving the piece -/
  owner : ι

variable {ι ι' : Type*}

/-- Translate a piece by `δ` and relabel its owner by `f`. -/
def Piece.map (f : ι → ι') (δ : ℝ) (p : Piece ι) : Piece ι' := ⟨p.lo + δ, p.hi + δ, f p.owner⟩

/-- The list `L` of pieces covers `[α, ω]`: the pieces are consecutive intervals from `α` to
`ω`. -/
def Tiles : ℝ → ℝ → List (Piece ι) → Prop
  | α, ω, [] => α = ω
  | α, ω, p :: L => p.lo = α ∧ p.lo ≤ p.hi ∧ Tiles p.hi ω L

/-- The increment of `G` on the pieces of `j`. -/
def share [DecidableEq ι] (G : ℝ → ℝ) (L : List (Piece ι)) (j : ι) : ℝ :=
  (L.map fun p ↦ if p.owner = j then G p.hi - G p.lo else 0).sum

/-- The binary condition for two consecutive pieces: if both are nonempty and belong to distinct
thieves, their strings differ in one bit. -/
def AdjOK {t : ℕ} (σ : ι → Fin t → Bool) (p p' : Piece ι) : Prop :=
  p.lo < p.hi → p'.lo < p'.hi → p.owner ≠ p'.owner → hammingDist (σ p.owner) (σ p'.owner) = 1

/-! ### Tiles -/

theorem Tiles.append {α β ω : ℝ} {L₁ L₂ : List (Piece ι)} (h₁ : Tiles α β L₁)
    (h₂ : Tiles β ω L₂) : Tiles α ω (L₁ ++ L₂) := by
  induction L₁ generalizing α with
  | nil => simp only [Tiles] at h₁; subst h₁; simpa using h₂
  | cons p L ih => exact ⟨h₁.1, h₁.2.1, ih h₁.2.2⟩

theorem Tiles.map (f : ι → ι') (δ : ℝ) {α ω : ℝ} {L : List (Piece ι)} (h : Tiles α ω L) :
    Tiles (α + δ) (ω + δ) (L.map (Piece.map f δ)) := by
  induction L generalizing α with
  | nil => simp only [Tiles] at h; simp [h, Tiles]
  | cons p L ih =>
    refine ⟨by simp [Piece.map, h.1], by simp [Piece.map]; exact h.2.1, ih h.2.2⟩

theorem Tiles.le {α ω : ℝ} {L : List (Piece ι)} (h : Tiles α ω L) : α ≤ ω := by
  induction L generalizing α with
  | nil => exact le_of_eq h
  | cons p L ih => exact h.1 ▸ h.2.1.trans (ih h.2.2)

theorem Tiles.bounds {α ω : ℝ} {L : List (Piece ι)} (h : Tiles α ω L) :
    ∀ p ∈ L, α ≤ p.lo ∧ p.lo ≤ p.hi ∧ p.hi ≤ ω := by
  induction L generalizing α with
  | nil => simp
  | cons p L ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨h.1.ge, h.2.1, h.2.2.le⟩
    · obtain ⟨h1, h2, h3⟩ := ih h.2.2 q hq
      exact ⟨h.1 ▸ h.2.1.trans h1, h2, h3⟩

/-- A point of `[α, ω]` lies in a piece of a nonempty splitting. -/
theorem Tiles.split {α ω x : ℝ} {L : List (Piece ι)} (h : Tiles α ω L) (hL : L ≠ [])
    (hx : α ≤ x) (hxω : x ≤ ω) : ∃ L₁ P L₂, L = L₁ ++ P :: L₂ ∧ Tiles α P.lo L₁ ∧ P.lo ≤ x ∧
      x ≤ P.hi ∧ Tiles P.hi ω L₂ := by
  induction L generalizing α with
  | nil => exact absurd rfl hL
  | cons p L ih =>
    by_cases hxp : x ≤ p.hi
    · exact ⟨[], p, L, rfl, h.1.symm, h.1 ▸ hx, hxp, h.2.2⟩
    · push Not at hxp
      have hL' : L ≠ [] := by
        rintro rfl
        have : p.hi = ω := h.2.2
        linarith
      obtain ⟨L₁, P, L₂, rfl, h1, h2, h3, h4⟩ := ih h.2.2 hL' hxp.le
      exact ⟨p :: L₁, P, L₂, rfl, ⟨h.1, h.2.1, h1⟩, h2, h3, h4⟩

/-! ### Shares -/

section Share

variable [DecidableEq ι] [DecidableEq ι']

theorem share_nil (G : ℝ → ℝ) (j : ι) : share G [] j = 0 := rfl

theorem share_append (G : ℝ → ℝ) (L₁ L₂ : List (Piece ι)) (j : ι) :
    share G (L₁ ++ L₂) j = share G L₁ j + share G L₂ j := by
  simp [share]

theorem share_cons (G : ℝ → ℝ) (p : Piece ι) (L : List (Piece ι)) (j : ι) :
    share G (p :: L) j = (if p.owner = j then G p.hi - G p.lo else 0) + share G L j := by
  simp [share]

theorem share_map (G : ℝ → ℝ) (L : List (Piece ι)) {f : ι → ι'} (hf : Function.Injective f)
    (δ : ℝ) (j : ι) : share G (L.map (Piece.map f δ)) (f j) = share (fun y ↦ G (y + δ)) L j := by
  unfold share
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  simp [Piece.map, hf.eq_iff]

omit [DecidableEq ι] in
theorem share_map_of_notMem (G : ℝ → ℝ) (L : List (Piece ι)) (f : ι → ι') (δ : ℝ) {j : ι'}
    (hj : ∀ i, f i ≠ j) : share G (L.map (Piece.map f δ)) j = 0 := by
  unfold share
  rw [List.map_map]
  apply List.sum_eq_zero
  intro x hx
  simp only [List.mem_map, Function.comp_apply, Piece.map] at hx
  obtain ⟨p, _, rfl⟩ := hx
  simp [hj]

theorem share_congr {G G' : ℝ → ℝ} {L : List (Piece ι)}
    (h : ∀ p ∈ L, G p.hi - G p.lo = G' p.hi - G' p.lo) (j : ι) : share G L j = share G' L j := by
  unfold share
  congr 1
  apply List.map_congr_left
  intro p hp
  split_ifs
  · exact h p hp
  · rfl

end Share

/-! ### The binary condition -/

theorem isChain_map {t t' : ℕ} {σ : ι → Fin t → Bool} {σ' : ι' → Fin t' → Bool} {f : ι → ι'}
    (hσ : ∀ i i', hammingDist (σ' (f i)) (σ' (f i')) = hammingDist (σ i) (σ i')) (δ : ℝ)
    {L : List (Piece ι)} (h : L.IsChain (AdjOK σ)) :
    (L.map (Piece.map f δ)).IsChain (AdjOK σ') := by
  refine List.isChain_map_of_isChain _ (fun p p' hpp' ↦ ?_) h
  intro h1 h2 h3
  simp only [Piece.map, add_lt_add_iff_right] at h1 h2 h3 ⊢
  rw [hσ]
  exact hpp' h1 h2 (fun e ↦ h3 (congrArg f e))

/-! ### From lists of pieces to cut sequences -/

/-- The left ends of the pieces, followed by `ω`. -/
def cutPos (ω : ℝ) (L : List (Piece ι)) (i : ℕ) : ℝ :=
  if h : i < L.length then (L[i]'h).lo else ω

theorem Tiles.getElem_lo_zero {α ω : ℝ} {L : List (Piece ι)} (h : Tiles α ω L) (hL : 0 < L.length) :
    (L[0]'hL).lo = α := by
  cases L with
  | nil => simp at hL
  | cons p L => exact h.1

theorem Tiles.getElem_hi {α ω : ℝ} {L : List (Piece ι)} (h : Tiles α ω L) (i : ℕ)
    (hi : i < L.length) : (L[i]'hi).hi = cutPos ω L (i + 1) := by
  induction L generalizing α i with
  | nil => simp at hi
  | cons p L ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, cutPos, List.length_cons, zero_add,
        List.getElem_cons_succ]
      split_ifs with h'
      · exact (h.2.2.getElem_lo_zero (by simpa using h')).symm
      · simp only [Nat.lt_add_left_iff_pos, not_lt, Nat.le_zero,
          List.length_eq_zero_iff] at h'
        subst h'
        exact h.2.2
    | succ i =>
      simp only [List.getElem_cons_succ]
      rw [ih h.2.2 i (by simpa using hi)]
      simp [cutPos]

theorem Tiles.cutPos_mono {α ω : ℝ} {L : List (Piece ι)} (h : Tiles α ω L) :
    Monotone (cutPos ω L) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : i < L.length
  · rw [← h.getElem_hi i hi]
    simp only [cutPos, hi, dite_true]
    exact (h.bounds _ (List.getElem_mem hi)).2.1
  · have : ¬ i + 1 < L.length := by omega
    simp [cutPos, hi, this]

theorem Tiles.cutPos_zero {α ω : ℝ} {L : List (Piece ι)} (h : Tiles α ω L) :
    cutPos ω L 0 = α := by
  unfold cutPos
  split_ifs with h0
  · exact h.getElem_lo_zero h0
  · simp only [not_lt, Nat.le_zero, List.length_eq_zero_iff] at h0
    subst h0
    exact h.symm

theorem cutPos_length (ω : ℝ) (L : List (Piece ι)) : cutPos ω L L.length = ω := by
  simp [cutPos]

/-- The sum over a list as a sum over the `Fin`-indexed positions. -/
theorem list_sum_map_eq {α : Type*} (L : List α) (f : α → ℝ) {n : ℕ} (hn : L.length = n + 1) :
    (L.map f).sum = ∑ p : Fin (n + 1), f (L[(p : ℕ)]'(by have := p.isLt; omega)) := by
  rw [← Fin.sum_univ_fun_getElem]
  exact Fintype.sum_equiv (finCongr hn) _ _ (fun _ ↦ rfl)

end FairDivisionKKM.Pieces
