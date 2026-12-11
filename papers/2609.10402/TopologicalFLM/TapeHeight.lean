module

public import TopologicalFLM.TapeExpansion
public import TopologicalFLM.SheetComparison

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine
open TopComb

open Sheets
variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V} (t : Involution K)
abbrev Action := List (Label × Label)
def Describes (e : V → Label) (s : Action) := ∀ p,p ∈ s ↔ ∃ v,p = (e v,e (t.s v))
def restrictAction (d : ℕ) : Involution (K.skeleton d) where
  s := t.s
  ss := t.ss
  simplicial a h := by
    rw [AbstractSimplicialComplex.mem_skeleton] at h ⊢
    exact ⟨t.simplicial a h.1,Finset.card_image_le.trans h.2⟩
  noPair a h := t.noPair a ((AbstractSimplicialComplex.mem_skeleton ..).mp h).1

theorem down (n d : ℕ) : Exact t.s K n → Exact t.s (K.skeleton d) n := by
  rintro ⟨f,h⟩;exact ⟨f,fun a ha => h a ((AbstractSimplicialComplex.mem_skeleton ..).mp ha).1⟩
theorem up (n d : ℕ) (hn : n ≤ d) : Exact t.s (K.skeleton d) n → Exact t.s K n := by
  rintro ⟨f,h⟩
  exact ⟨f,fun a ha he => h a ((AbstractSimplicialComplex.mem_skeleton ..).mpr ⟨ha,by omega⟩) he⟩

/-- With the index bounded by d, *every* power has the same
vanishing behavior on the complex and its d-skeleton. -/
theorem height_reduction (d b : ℕ) (h : b ≤ d) (hi : IndexLE t.map b)
    (w : Height.H (QuotientSpace t) 1) (w' : Height.H (QuotientSpace (restrictAction t d)) 1)
    (c : ComparisonInput t w) (c' : ComparisonInput (restrictAction t d) w') (i : IndexInput t w) :
    PowerNonzero (restrictAction t d) w' = PowerNonzero t w := by
  have h₁ := comparison t w c
  have h₂ := comparison (restrictAction t d) w' c'
  funext n;apply propext;cases n with
  | zero => rfl
  | succ n =>
    change Height.power w' n ≠ 0 ↔ Height.power w n ≠ 0
    rw [ne_eq,ne_eq,h₁ n,h₂ n]
    apply not_congr
    refine ⟨fun e => ?_,down t _ _⟩
    by_cases hn : n+1 ≤ d
    · exact up t _ _ hn e
    exact (h₁ _).mp (i b hi n (by omega))

/-- Literature interface for the ordinary algorithm on a list of *all*
faces. Polynomial time here quantifies over a single program on bit strings
uniformly in the label set, the input order and the size of the complex. -/
structure ClassicalHeight where
  w {V : Type} [Fintype V] [LinearOrder V] {J : AbstractSimplicialComplex V} (s : Involution J) :
    Height.H (QuotientSpace s) 1
  compare {V : Type} [Fintype V] [LinearOrder V] {J : AbstractSimplicialComplex V} (s : Involution J) :
    ComparisonInput s (w s)
  index {V : Type} [Fintype V] [LinearOrder V] {J : AbstractSimplicialComplex V} (s : Involution J) :
    IndexInput s (w s)
  ordinary : Input Action → ℕ
  poly : Poly ordinary
  correct {V : Type} [Fintype V] [LinearOrder V] {J : AbstractSimplicialComplex V} (s : Involution J)
    (e : V → Label) (inj : Function.Injective e) (a : Action) (ha : Describes s e a)
    (ls : Raw) (hl : Lists J e ls) : Maximum (PowerNonzero s (w s)) (ordinary (a,ls))

def facetHeight (h : ClassicalHeight) (x : Input Action) :=
  let y := expansion 8 x
  h.ordinary (y.1,y.2.2)

theorem facet_height (h : ClassicalHeight) : Quasi 8 (facetHeight h) ∧
    ∀ {V : Type} [Fintype V] [LinearOrder V] {K : AbstractSimplicialComplex V} (t : Involution K),
    2 ≤ Fintype.card V → ∀ (e : V → Label),Function.Injective e → ∀ a,Describes t e a →
    ∀ fs,Presents K fs → Maximum (PowerNonzero t (h.w t)) (facetHeight h (a,labeled e fs)) := by
  refine ⟨expansion_quasi 8 _ (h.poly.comp (left.pair right.snd)),?_⟩
  intro V _ _ K t hn e he a ha fs hs
  let L := size (a,labeled e fs)
  let D := depth 8 L
  obtain ⟨hl,hf⟩ := input_bounds K e fs hs a
  obtain ⟨b,hb,hi⟩ := t.bound fs hs hn L hl hf
  let u := restrictAction t (D+1)
  have huv := height_reduction t (D+1) b (hb.trans (Nat.le_add_right _ _)) hi (h.w t) (h.w u)
    (h.compare t) (h.compare u) (h.index t)
  rw [←huv]
  exact h.correct u e he a ha _ (lists_words K e fs hs D)
end TopologicalFLM.Algorithms.TapeMachine
