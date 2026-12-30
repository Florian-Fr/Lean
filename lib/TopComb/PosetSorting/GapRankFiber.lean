module

public import TopComb.PosetSorting.GapRankWord
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod

/-!
# The total jump above a tied rank

Each orientation of a pair of tied classes contributes the potential jump
if it respects the edges of the network. When both are possible their
contributions cancel. The total is precisely the maximum of zero and all
potential differences along the tied edges.
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical

namespace TopComb.PosetSorting.GapModel

variable {V E Q : Type*} {P : GapModel V E} {π : V → Q} {F : Finset E} {n : ℕ}
    {J : V → Fin n} {a b : V} {g : V → ℝ}

theorem Forces.le (h : P.Forces π a b) (hp : Projection P F π)
    (hn : ∀ e ∉ P.B, 0 ≤ P.G.grad g e) (hg : P.G.Free (F \ P.B) g) :
    g a ≤ g b := by
  obtain ⟨e,he,h₁,h₂⟩ := h
  have h₃ := hn e he
  rw [Network.grad,hp.desc g hg _ _ h₁,hp.desc g hg _ _ h₂] at h₃
  exact sub_nonneg.mp h₃

variable [Fintype E]

theorem Forces.le_weight (h : P.Forces π a b) (hp : Projection P F π)
    (hg : P.G.Free (F \ P.B) g) (hJ : RankTie π J a b) :
    g b - g a ≤ P.weight g J := by
  obtain ⟨e,he,h₁,h₂⟩ := h
  have ht : J (P.G.src e) = J (P.G.dst e) := by
    rw [hJ.desc _ _ h₁,hJ.desc _ _ h₂,hJ.eq]
  unfold weight
  apply le_sup' (b := g b - g a) id
  refine mem_insert_of_mem (mem_image.2 ⟨e,(mem_filter_univ _).2 ⟨he,ht⟩,?_⟩)
  rw [Network.grad,hp.desc g hg _ _ h₁,hp.desc g hg _ _ h₂]

theorem RankTie.weight_eq (h : RankTie π J a b) (hp : Projection P F π)
    (hn : ∀ e ∉ P.B, 0 ≤ P.G.grad g e) (hg : P.G.Free (F \ P.B) g) :
    P.weight g J = (if P.Forces π b a then 0 else g b - g a) +
      (if P.Forces π a b then 0 else g a - g b) := by
  have h₀ : 0 ≤ P.weight g J := by
    unfold weight
    exact le_sup' id (mem_insert_self _ _)
  let c := (if P.Forces π b a then 0 else g b - g a) +
    (if P.Forces π a b then 0 else g a - g b)
  have h₁ : 0 ≤ c ∧ (P.Forces π a b → g b - g a ≤ c) ∧
      (P.Forces π b a → g a - g b ≤ c) ∧ c ≤ P.weight g J := by
    unfold c
    by_cases hba : P.Forces π b a
    · rw [ite_eq_left hba, zero_add]
      have ha := hba.le hp hn hg
      by_cases hab : P.Forces π a b
      · rw [ite_eq_left hab]
        exact ⟨le_rfl,fun _ => sub_nonpos.mpr ha,
          fun _ => sub_nonpos.mpr (hab.le hp hn hg), h₀⟩
      · rw [ite_eq_right hab]
        exact ⟨sub_nonneg.mpr ha,fun e => (hab e).elim,fun _ => le_rfl,
          hba.le_weight hp hg h.symm⟩
    · rw [ite_eq_right hba]
      by_cases hab : P.Forces π a b
      · rw [ite_eq_left hab,add_zero]
        exact ⟨sub_nonneg.mpr (hab.le hp hn hg),fun _ => le_rfl,fun e => (hba e).elim,
          hab.le_weight hp hg h⟩
      · rw [ite_eq_right hab, sub_add_sub_cancel, sub_self]
        exact ⟨le_rfl,fun e => (hab e).elim,fun e => (hba e).elim,h₀⟩
  refine le_antisymm ?_ h₁.2.2.2
  change P.weight g J ≤ c
  unfold weight
  refine sup'_le _ _ fun w hw => ?_
  rcases mem_insert.1 hw with rfl|hw
  · exact h₁.1
  obtain ⟨e,he,rfl⟩ := mem_image.1 hw
  obtain ⟨he,ht⟩ := (mem_filter_univ _).1 he
  change g (P.G.dst e) - g (P.G.src e) ≤ c
  by_cases heq : π (P.G.src e) = π (P.G.dst e)
  · rw [hp.desc g hg _ _ heq, sub_self]
    exact h₁.1
  rcases h.only _ _ ht heq with hab|hba
  · rw [hp.desc g hg _ _ hab.1,hp.desc g hg _ _ hab.2]
    exact h₁.2.1 ⟨e,he,hab⟩
  · rw [hp.desc g hg _ _ hba.1,hp.desc g hg _ _ hba.2]
    exact h₁.2.2.1 ⟨e,he,hba⟩

variable [Fintype V]

/-- Full words with a chosen pair of consecutive ranks. -/
def steps (P : GapModel V E) (F : Finset E) (n : ℕ) :
    Finset ((V → Fin (n+1)) × Fin n) :=
  ((univ : Finset (V → Fin (n+1))).filter (P.Base F)) ×ˢ (univ : Finset (Fin n))

/-- All merged pairs that give a prescribed word. -/
def lifts (P : GapModel V E) (F : Finset E) (J : V → Fin n) :=
  (P.steps F n).filter fun w => mergeRank w.2 ∘ w.1 = J

omit [Fintype E] in
theorem mem_lifts {w : (V → Fin (n+1)) × Fin n} :
    w ∈ P.lifts F J ↔ P.Base F w.1 ∧ mergeRank w.2 ∘ w.1 = J := by
  simp only [lifts, steps, mem_filter, mem_product, mem_univ, true_and, and_true]

variable [Fintype Q]

omit [Fintype E] in
private theorem RankTie.orientation (h : RankTie π J a b) (hp : Projection P F π)
    (hc : Fintype.card Q = n+1) (hb : Bounds P) (hj : P.Base F J)
    (hg : P.G.Free (F \ P.B) g) :
    (∑ w ∈ P.lifts F J, if w.1 a < w.1 b then P.jump g w.1 w.2 else 0) =
      if P.Forces π b a then 0 else g b - g a := by
  let p := (splitRank π J a, J a)
  have he : ∀ w ∈ P.lifts F J, w.1 a < w.1 b → w = p := by
    intro w hw hlt
    obtain ⟨hw,hm⟩ := mem_lifts.1 hw
    exact h.split_unique (hw.desc hp) hm hlt
  have low : splitRank π J a a = (J a).castSucc := by simp [splitRank]
  split
  · rename_i hf
    refine sum_eq_zero fun w hw => ite_eq_right ?_
    intro hlt
    exact (h.split_base hj hb hp).1 (mem_lifts.1 (he w hw hlt ▸ hw : p ∈ P.lifts F J)).1 hf
  · rename_i hf
    have hbase := (h.split_base hj hb hp).2 hf
    have hmem : p ∈ P.lifts F J := mem_lifts.2 ⟨hbase,h.merge⟩
    rw [sum_eq_single_of_mem p hmem (fun w hw hne => ite_eq_right (mt (he w hw) hne))]
    change (if splitRank π J a a < splitRank π J a b then P.jump g (splitRank π J a) (J a)
      else 0) = _
    have hlt : splitRank π J a a < splitRank π J a b := by
      rw [low,h.high,Fin.lt_def,Fin.val_succ,Fin.val_castSucc]
      omega
    rw [ite_eq_left hlt, jump, ← h.high, ← low, hbase.rankValue_eq hp hc hg,
      hbase.rankValue_eq hp hc hg]

/-- The local recurrence at a tied word. -/
theorem sum_lifts (hp : Projection P F π) (hc : Fintype.card Q = n+1)
    (hb : Bounds P) (hj : P.Base F J) (hn : ∀ e ∉ P.B, 0 ≤ P.G.grad g e)
    (hg : P.G.Free (F \ P.B) g) :
    (∑ w ∈ P.lifts F J, P.jump g w.1 w.2) = P.weight g J := by
  obtain ⟨a,b,h⟩ := exists_rankTie hp.surj hc hj.surj (hj.desc hp)
  rw [h.weight_eq hp hn hg, ← h.orientation hp hc hb hj hg, ← h.symm.orientation hp hc hb hj hg,
    ← sum_add_distrib]
  refine sum_congr rfl fun w hw => ?_
  have hw' := (mem_lifts.1 hw).1
  have hne : w.1 a ≠ w.1 b := fun he => h.ne (hw'.sep hp hc a b he)
  rcases lt_or_gt_of_ne hne with e|e
  · rw [ite_eq_left e, ite_eq_right (not_lt_of_ge e.le), add_zero]
  · rw [ite_eq_right (not_lt_of_ge e.le), ite_eq_left e, zero_add]

end TopComb.PosetSorting.GapModel
