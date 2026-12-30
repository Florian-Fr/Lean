module

public import TopComb.PosetSorting.GapRankSplit

/-!
# Ranked words with equality constraints

A word sends all vertices to consecutive ranks, respects the non-distinguished
edges of the network and ties the ends of each imposed equality. The classes
of these equalities also carry the free potentials on the network.
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical

namespace TopComb.PosetSorting.GapModel

variable {V E Q : Type*} {P : GapModel V E} {π : V → Q} {F : Finset E} {n : ℕ}
    {J : V → Fin n} {R : V → Fin (n+1)} {a b : V} {g : V → ℝ}

/-- A quotient identifying exactly the equalities required by `F`. -/
structure Projection (P : GapModel V E) (F : Finset E) (π : V → Q) : Prop where
  surj : Surjective π
  edges : ∀ e ∈ F \ P.B, π (P.G.src e) = π (P.G.dst e)
  desc : ∀ g, P.G.Free (F \ P.B) g → ∀ a b, π a = π b → g a = g b

/-- The endpoint constraints on all vertices. -/
structure Bounds (P : GapModel V E) : Prop where
  bot : ∀ v, v ≠ P.o → ∃ e ∉ P.B, P.G.src e = P.o ∧ P.G.dst e = v
  top : ∀ v, v ≠ P.t → ∃ e ∉ P.B, P.G.src e = v ∧ P.G.dst e = P.t

/-- A word without the two gap conditions. -/
structure Base (P : GapModel V E) (F : Finset E) (R : V → Fin n) : Prop where
  surj : Surjective R
  first : (R P.o).val = 0
  last : (R P.t).val + 1 = n
  mono : ∀ e ∉ P.B, R (P.G.src e) ≤ R (P.G.dst e)
  tight : ∀ e ∈ F \ P.B, R (P.G.src e) = R (P.G.dst e)

theorem Bounds.base (hb : Bounds P) (hs : Surjective J)
    (hm : ∀ e ∉ P.B, J (P.G.src e) ≤ J (P.G.dst e))
    (ht : ∀ e ∈ F \ P.B, J (P.G.src e) = J (P.G.dst e)) :
    Base P F J := by
  have hn := (J P.o).isLt
  refine ⟨hs,?_,?_,hm,ht⟩
  · obtain ⟨v,hv⟩ := hs ⟨0,by omega⟩
    have hv' : (J v).val = 0 := congrArg Fin.val hv
    by_cases h : v = P.o
    · exact h ▸ hv'
    obtain ⟨e,he,h₁,h₂⟩ := hb.bot v h
    have hle := hm e he
    rw [h₁,h₂] at hle
    omega
  · obtain ⟨v,hv⟩ := hs ⟨n-1,by omega⟩
    have hv' : (J v).val = n-1 := congrArg Fin.val hv
    by_cases h : v = P.t
    · subst v
      omega
    obtain ⟨e,he,h₁,h₂⟩ := hb.top v h
    have hle := hm e he
    rw [h₁,h₂] at hle
    omega

theorem Base.merge (h : Base P F R) (i : Fin n) : Base P F (mergeRank i ∘ R) := by
  refine ⟨(mergeRank_surjective i).comp h.surj, ?_, ?_,
    fun e he => mergeRank_mono i (h.mono e he), fun e he => congrArg (mergeRank i) (h.tight e he)⟩
  · simp [mergeRank_val,h.first]
  · rw [comp_apply,mergeRank_val]
    have := h.last
    split <;> omega

theorem Base.desc (h : Base P F J) (hp : Projection P F π) :
    ∀ a b, π a = π b → J a = J b := by
  have hfree : P.G.Free (F \ P.B) (fun v => ((J v).val : ℝ)) := by
    intro e he
    simp only [Network.grad,h.tight e he,sub_self]
  intro a b he
  exact Fin.ext (Nat.cast_injective (hp.desc _ hfree a b he))

theorem Base.sep [Fintype Q] (h : Base P F R) (hp : Projection P F π)
    (hc : Fintype.card Q = n+1) : ∀ a b, R a = R b → π a = π b :=
  rank_sep hp.surj hc h.surj (h.desc hp)

/-- The value of a potential at a representative of a rank. -/
def rankValue (P : GapModel V E) (g : V → ℝ) (J : V → Fin n) (i : Fin n) : ℝ :=
  if h : Surjective J then g (surjInv h i) else g P.o

/-- The potential jump of two adjacent ranks. -/
def jump (P : GapModel V E) (g : V → ℝ) (R : V → Fin (n+1)) (i : Fin n) : ℝ :=
  P.rankValue g R i.succ - P.rankValue g R i.castSucc

theorem Base.rankValue_eq [Fintype Q] (h : Base P F R) (hp : Projection P F π)
    (hc : Fintype.card Q = n+1) (hg : P.G.Free (F \ P.B) g) (v : V) :
    P.rankValue g R (R v) = g v := by
  rw [rankValue,dite_eq_left h.surj]
  exact hp.desc g hg _ _ (h.sep hp hc _ _ (surjInv_eq h.surj _))

/-- A precedence constraint between the two classes to be separated. -/
def Forces (P : GapModel V E) (π : V → Q) (a b : V) : Prop :=
  ∃ e ∉ P.B, π (P.G.src e) = π a ∧ π (P.G.dst e) = π b

theorem RankTie.split_base (h : RankTie π J a b)
    (hJ : Base P F J) (hb : Bounds P) (hp : Projection P F π) :
    Base P F (splitRank π J a) ↔ ¬ P.Forces π b a := by
  constructor
  · rintro hs ⟨e,he,h₁,h₂⟩
    have hle := hs.mono e he
    rw [h.split_desc h₁,h.split_desc h₂,h.high] at hle
    have hlow : splitRank π J a a = (J a).castSucc := by simp [splitRank]
    rw [hlow,Fin.le_def,Fin.val_succ,Fin.val_castSucc] at hle
    omega
  · intro hf
    refine hb.base h.split_surj (fun e he => h.split_mono (hJ.mono e he) ?_)
      (fun e he => h.split_desc (hp.edges e he))
    exact fun he' => hf ⟨e,he,he'⟩

end TopComb.PosetSorting.GapModel
