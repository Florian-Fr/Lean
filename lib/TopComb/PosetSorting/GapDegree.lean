module

public import TopComb.PosetSorting.GapAdmissible
public import TopComb.PosetSorting.GapWordLink
public import TopComb.Convex.NetworkDegree
import Mathlib.Tactic.Linarith

/-!
# Prescribed gaps as mixed degrees

Each support direction contributes one to its own gap and zero to the
others. The two recursions, by facets of a face and by merging successive
ranks of a word, therefore agree.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace TopComb.PosetSorting.GapModel

variable {V E : Type*} {P : GapModel V E} {h : E → ℝ} {F : Finset E}
    {L : List (E → ℝ)} {k l u : ℕ}

/-- A list with prescribed multiplicities in the three support directions. -/
inductive Directions (P : GapModel V E) : List (E → ℝ) → ℕ → ℕ → ℕ → Prop
  | nil : Directions P [] 0 0 0
  | fst {L : List (E → ℝ)} {k l u : ℕ} : Directions P L k l u → Directions P (P.first :: L) (k+1) l u
  | snd {L : List (E → ℝ)} {k l u : ℕ} : Directions P L k l u → Directions P (P.second :: L) k (l+1) u
  | out {L : List (E → ℝ)} {k l u : ℕ} : Directions P L k l u → Directions P (P.outer :: L) k l (u+1)

theorem directions_exist (P : GapModel V E) (k l u : ℕ) :
    ∃ L, P.Directions L k l u := by
  induction k with
  | succ k ih => obtain ⟨L,hL⟩ := ih; exact ⟨_,.fst hL⟩
  | zero =>
    induction l with
    | succ l ih => obtain ⟨L,hL⟩ := ih; exact ⟨_,.snd hL⟩
    | zero =>
      induction u with
      | succ u ih => obtain ⟨L,hL⟩ := ih; exact ⟨_,.out hL⟩
      | zero => exact ⟨[],.nil⟩

theorem Directions.length (d : P.Directions L k l u) :
    L.length = k+l+u := by
  induction d <;> simp only [List.length_cons,List.length_nil] <;> omega

variable [Fintype V] [Fintype E]

structure Resolution (P : GapModel V E) (h : E → ℝ) : Prop where
  bounds : P.Bounds
  bounded : P.G.Bounded
  simple : P.G.Simple h
  valid : P.G.Valid h P.B
  refines : P.G.Refines h P.base
  lift : P.LiftsLocal h

theorem Directions.support (d : P.Directions L k l u) (R : P.Resolution h) :
    ∀ a ∈ L, ∀ D, P.B ⊆ D → P.G.Valid h D → P.G.Valid a D := by
  induction d with
  | nil => simp
  | fst d ih | snd d ih | out d ih =>
    intro a ha D hB hd
    have hv := valid_supports R.bounds hB (R.refines _ hd)
    rcases List.mem_cons.mp ha with rfl|hm
    · first | exact hv.1 | exact hv.2.1 | exact hv.2.2
    · exact ih _ hm _ hB hd

variable (R : P.Resolution h)

include R in
private theorem degree_step (hf : P.G.Valid h F) (hB : P.B ⊆ F)
    (hc : Fintype.card V = F.card + k+l+u+2) (hd : P.Directions L k l u)
    (ih : ∀ i ∈ P.G.link h F, P.G.degree h (insert i F) L =
      (#(P.words (insert i F) k l u) : ℝ))
    (s : E → ℝ) (hv : P.G.Valid s F) (hz : ∀ e ∉ P.B, s e = 0) :
    P.G.degree h F (s::L) =
      s P.a * (#(P.words F (k+1) l u) : ℝ) +
      s P.b * (#(P.words F k (l+1) u) : ℝ) +
      (s P.c - (s P.a + s P.b)) * (#(P.words F k l (u+1)) : ℝ) := by
  obtain ⟨g,hg,he⟩ := hv
  have hn (i : E) (hi : i ∉ P.B) : 0 ≤ P.G.grad g i := by simpa [hz i hi] using hg i
  have hg' : P.G.Free (F \ P.B) g := by
    intro i hi
    obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
    simpa [hz i hni] using he i hi
  have ha := he P.a (hB (by simp [B]))
  have hb := he P.b (hB (by simp [B]))
  have ht := he P.c (hB (by simp [B]))
  simp only [Network.grad,P.sa,P.da,P.sb,P.db,P.sc,P.dc] at ha hb ht
  rw [Network.degree_at R.bounded R.simple hf (by rw [hd.length]; omega) he,
    show s P.a = g P.y - g P.x by linarith, show s P.b = g P.z - g P.y by linarith,
    show s P.c = g P.t - g P.o by linarith,
    show g P.y - g P.x + (g P.z - g P.y) = g P.z - g P.x by linarith,
    ← P.word_link_recurrence k l u R.simple hf hB hc R.bounds R.lift hn hg']
  refine sum_congr rfl fun i hi => ?_
  rw [hz i (fun h => (P.G.mem_link.mp hi).1 (hB h)),zero_add,ih i hi]

include R in
theorem degree_words (d : P.Directions L k l u) (hf : P.G.Valid h F) (hB : P.B ⊆ F)
    (hc : Fintype.card V = F.card + k+l+u+1) :
    P.G.degree h F L = (#(P.words F k l u) : ℝ) := by
  induction d generalizing F with
  | nil =>
    rw [Network.degree,card_words_zero R.bounds hB (R.refines _ hf) R.bounded R.simple hf (by omega)]
  | @fst L k l u d ih | @snd L k l u d ih | @out L k l u d ih =>
    have hi (i : E) (hi : i ∈ P.G.link h F) : P.G.degree h (insert i F) L =
        (#(P.words (insert i F) k l u) : ℝ) := by
      obtain ⟨hni,hv⟩ := P.G.mem_link.mp hi
      exact ih hv (hB.trans (subset_insert ..)) (by rw [card_insert_of_notMem hni]; omega)
    have hv := valid_supports R.bounds hB (R.refines _ hf)
    first | rw [degree_step R hf hB (by omega) d hi P.first hv.1] | rw [degree_step R hf hB (by omega) d hi P.second hv.2.1] | rw [degree_step R hf hB (by omega) d hi P.outer hv.2.2]
    · simp [first,second,outer,P.ab,P.ac,P.bc,Ne.symm P.ac,Ne.symm P.ab,Ne.symm P.bc]
    · intro e he
      simp only [B,mem_insert,mem_singleton,not_or] at he
      simp [first,second,outer,he.1,he.2.1,he.2.2]

end TopComb.PosetSorting.GapModel
