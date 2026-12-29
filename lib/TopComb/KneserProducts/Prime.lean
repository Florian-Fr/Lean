module

public import TopComb.KneserProducts.Labels

@[expose] public section

/-!
# Prime ranks in a Kneser product

The partial labellings form the face poset of an iterated join of cyclic
groups. On the lower levels use the total score and a single direction.
At the top use the color-label pairs of all supported tuples except those
in the last color. Dold's theorem gives the required dimension inequality.
-/

noncomputable section

namespace TopComb.KneserProducts

open Finset AbstractSimplicialComplex TauCeti.SetLike
open KneserHypergraph TransversalKneser
attribute [local instance] faceMulActionPre

variable {ι : Type} {X : ι → Type} {p N t : ℕ}

/-- Faces of the join with `N + 1` copies of the cyclic group. -/
abbrev Labelling (p N : ℕ) :=
  Face (GIndex.E (C p) N).toPreAbstractSimplicialComplex

variable [∀ i, Fintype (X i)] (e : Sigma X ≃ Fin (N + 1))

/-- Separate the partial labelling into blocks and parts. -/
def blocks (σ : Labelling p N) : Blocks p X := by
  classical
  exact fun i g => univ.filter fun x => (⟨e ⟨i, x⟩, g⟩ : Σ _ : Fin (N + 1), C p) ∈ σ.1

lemma mem_blocks {σ : Labelling p N} {i : ι} {x : X i} {g : C p} :
    x ∈ blocks e σ i g ↔ (⟨e ⟨i, x⟩, g⟩ : Σ _ : Fin (N + 1), C p) ∈ σ.1 := by
  classical
  simp [blocks]

lemma blocks_separate (σ : Labelling p N) (i : ι) : Separate (blocks e σ i) := by
  intro g h ne
  refine disjoint_left.mpr fun x hx hy => ne ?_
  exact eq_of_heq (Sigma.mk.inj_iff.mp ((TauCeti.mem_indexedJoin_iff.mp σ.2).2
    ((mem_blocks e).mp hx) ((mem_blocks e).mp hy) rfl)).2

lemma blocks_mono {σ τ : Labelling p N} (h : σ ≤ τ) : blocks e σ ≤ blocks e τ := by
  intro i g x hx
  exact (mem_blocks e).mpr ((show σ.1 ⊆ τ.1 from h) ((mem_blocks e).mp hx))

lemma blocks_move [Fact p.Prime] (g : C p) (σ : Labelling p N) (i : ι) (h : C p) :
    blocks e (g • σ) i (g * h) = blocks e σ i h := by
  have eq : (g • σ).1 = σ.1.map ⟨(g • ·), MulAction.injective g⟩ := rfl
  ext x
  rw [mem_blocks, mem_blocks, eq, mem_map_smul]
  simp

variable [Fact p.Prime] [Fintype ι] [∀ i, LinearOrder (X i)] {F : Families X} {f : Tuple X → ℕ}

lemma total_pos (F : Families X) (σ : Labelling p N) : 0 < ∑ i, scores F (blocks e σ) i := by
  obtain ⟨⟨v, g⟩, m⟩ := (TauCeti.mem_indexedJoin_iff.mp σ.2).1
  obtain ⟨⟨i, x⟩, rfl⟩ := e.surjective v
  have pos : 0 < size (blocks e σ i) := by
    have h : (blocks e σ i g).Nonempty := ⟨x, (mem_blocks e).mpr m⟩
    exact h.card_pos.trans_le (single_le_sum (f := fun a => (blocks e σ i a).card)
      (fun _ _ => Nat.zero_le _) (mem_univ g))
  exact (score_pos (F i) pos).trans_le (single_le_sum (f := scores F (blocks e σ))
    (fun _ _ => Nat.zero_le _) (mem_univ i))

/-- The dimension inequality in the prime case, with the last color omitted. -/
lemma prime_contradiction (hn : Fintype.card (Sigma X) = N + 1) (ht : 0 < t)
    (gap : ∀ i, (p - 1) * (t + 1) < Fintype.card (X i) - orderAlternation p 0 (F i))
    (col : Proper p (t + 1) F f) : False := by
  classical
  let e := Fintype.equivFinOfCardEq hn
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have : Nontrivial (C p) := by
    have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
    exact inferInstanceAs (Nontrivial (ZMod p))
  have ord : ∀ g : C p, g ≠ 1 → p ≤ orderOf g := fun g hg =>
    le_orderOf_zmod (Nat.Prime.minFac_eq Fact.out).ge g hg
  let m := N - t * (p - 1)
  let L := LevelPoset (C p) t p m hp
  let Y := fun σ : Labelling p N => blocks e σ
  let s := fun σ => ∑ i, scores F (Y σ) i
  have pos (σ) : 0 < s σ := total_pos e F σ
  have small (σ) (h : ¬High F (Y σ)) : s σ ≤ m := by
    have hh := score_sum_lt gap (blocks_separate e σ) h
    rw [hn] at hh
    exact Nat.le_sub_of_add_le (Nat.le_of_lt_succ hh)
  let D := fun σ => KneserProducts.direction F (Y σ) (pos σ)
  let k : Fin t := ⟨0, ht⟩
  let φ : Labelling p N → L := fun σ =>
    if h : High F (Y σ) then
      ⟨toLex (m, pairs F t f (Y σ)), le_rfl, fun e => absurd e (lt_irrefl _),
        h.faces hp (blocks_separate e σ) col⟩
    else
      ⟨toLex (s σ - 1, {⟨k, D σ⟩}), (Nat.sub_le _ _).trans (small σ h),
        fun _ => card_singleton _, (KneserHypergraph.targetCx _ t p hp).singleton_mem _⟩
  have top {σ} (h : High F (Y σ)) :
      (φ σ).level = m ∧ (φ σ).labels = pairs F t f (Y σ) := by
    have eq : φ σ = _ := dite_eq_left h
    rw [eq]
    exact ⟨rfl, rfl⟩
  have low {σ} (h : ¬High F (Y σ)) :
      (φ σ).level = s σ - 1 ∧ (φ σ).labels = {⟨k, D σ⟩} := by
    have eq : φ σ = _ := dite_eq_right h
    rw [eq]
    exact ⟨rfl, rfl⟩
  have mono : Monotone φ := by
    intro σ τ le
    have sub : Y σ ≤ Y τ := blocks_mono e le
    have hs : s σ ≤ s τ := scores_mono F sub
    rw [LevelPoset.le_iff]
    by_cases hσ : High F (Y σ)
    · have hτ := hσ.mono sub
      rw [(top hσ).1, (top hσ).2, (top hτ).1, (top hτ).2]
      exact Or.inr ⟨rfl, pairs_mono sub⟩
    rw [(low hσ).1, (low hσ).2]
    have := pos σ
    by_cases hτ : High F (Y τ)
    · rw [(top hτ).1]
      have := small σ hσ
      exact Or.inl (by omega)
    rw [(low hτ).1, (low hτ).2]
    rcases hs.lt_or_eq with lt | eq
    · exact Or.inl (by omega)
    have ed : D σ = D τ := direction_eq sub (blocks_separate e τ) eq (pos σ) (pos τ)
    exact Or.inr ⟨by omega, by rw [ed]⟩
  have equiv : ∀ (g : C p) σ, φ (g • σ) = g • φ σ := by
    intro g σ
    have mov : ∀ i h, Y (g • σ) i (g * h) = Y σ i h := blocks_move e g σ
    by_cases h : High F (Y σ)
    · have h' := (high_move F mov).mpr h
      apply LevelPoset.ext'
      · rw [LevelPoset.level_smul, (top h').1, (top h).1]
      · rw [LevelPoset.labels_smul, (top h').2, (top h).2, pairs_move mov]
    have h' := mt (high_move F mov).mp h
    have ss : s (g • σ) = s σ := sum_congr rfl fun i _ => score_move (F i) (mov i)
    have ds : D (g • σ) = g * D σ :=
      direction_move mov (blocks_separate e _) (pos σ) (pos _)
    apply LevelPoset.ext'
    · rw [LevelPoset.level_smul, (low h').1, (low h).1, ss]
    · rw [LevelPoset.labels_smul, (low h').2, (low h).2, map_singleton, ds]
      rfl
  have lt := lt_of_equivariant_monotone_of_free (Q := L) (LevelPoset.eq_one_of_smul_le ord)
    LevelPoset.rank LevelPoset.rank_strictMono LevelPoset.rank_lt ⟨φ, mono⟩ equiv
  obtain ⟨⟨i, _⟩⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (Sigma X))
  have a := gap i
  have b : Fintype.card (X i) ≤ N + 1 := by
    rw [← hn, Fintype.card_sigma]
    exact single_le_sum (f := fun j => Fintype.card (X j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm] at a
  unfold m at lt
  omega

end TopComb.KneserProducts
