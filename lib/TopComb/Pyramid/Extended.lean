module

public import TopComb.Pyramid.Sample
public import TopComb.Pyramid.Change

/-!
# Extended persistence of a finite sweep

The sample of the extended homology functor splits into the intervals
specified by the start, stop and degree formulas. Each occurrence from
the sweep contributes precisely one interval in the prescribed degree.
-/

@[expose] public section

noncomputable section

open Module
open scoped Classical

universe u

namespace TopComb.Pyramid

open CategoryTheory TopComb.PersistenceModules TopComb.ZigzagDistance TopComb.BandPairs

variable {X : Type u} [TopologicalSpace X] {k : Type u} [Field k]
    {I : Type} {β : I → Bar} {s : ℕ → ℝ} {hs : Monotone s} {n p : ℕ}
    (f : Height X (s n)) (lo : ∀ x, s 0 ≤ f.val x) (hi : ∀ x, f.val x < s n)
    (G : Grid k β f.val hs n) (ok : ∀ z, (β z).Interior n)

/-- Restrict extended homology to the sampled stages. -/
abbrev sampled (k : Type u) [Field k] (p : ℕ) (hs : Monotone s) :=
  (Sample.times (n := n) hs).toFunctor ⋙ f.extended k p

/-- The extended support in the traversal order. -/
def support (x : Bar) (n : ℕ) : Set (Sample n) :=
  {t | x.start n ≤ t.pos ∧ t.pos < x.stop n}

theorem interval (x : Bar) : (support x n).OrdConnected := by
  constructor
  intro a ha b hb t ht
  exact ⟨ha.1.trans ((Sample.le_iff _ _).mp ht.1),
    lt_of_le_of_lt ((Sample.le_iff _ _).mp ht.2) hb.2⟩

theorem nonempty (x : Bar) (h : x.Interior n) : (support x n).Nonempty := by
  obtain ⟨_,_,_,_,hlt,hb⟩ := x.ordered h
  obtain ⟨t,ht⟩ := Sample.exists_pos (hlt.le.trans hb)
  exact ⟨t,ht.ge,ht.trans_lt hlt⟩

/-- The absolute and relative bases transported to the filtration. -/
def extendedFrame (p : ℕ) : ∀ t : Sample n,
    Frame k ((sampled f k p hs).obj t) (fun z => (β z).present n p t.pos)
  | .lower i h => change (G.atLevel 0 i (Nat.zero_le _) h p)
      (ordinaryIso f k p lo hi (hs h)) (fun z => (β z).ordinary (ok z) h)
  | .pair i h => change (G.chain.stage i h p)
      (relativeIso f k p lo (hs (Nat.zero_le i)) (hs h)) (fun z => (β z).pairs (ok z) h)

include lo hi ok in
theorem extended_arrows (p : ℕ) {x y : Sample n} (h : x ≤ y) :
    Carries (extendedFrame f lo hi G ok p x) (extendedFrame f lo hi G ok p y)
      (structureMap (sampled f k p hs) h) := by
  rcases x with ⟨i,ha⟩|⟨i,ha⟩ <;> rcases y with ⟨j,hb⟩|⟨j,hb⟩ <;>
    simp only [Sample.le_iff,Sample.pos] at h
  · exact square (G.maps (Nat.zero_le i) le_rfl h hb p)
      (ordinary_map f lo k p hi (hs h) (hs hb))
  · exact square (G.chain.mixed ha hb p)
      (mixed_map f lo k p hi (hs ha) (hs (Nat.zero_le j)) (hs hb))
  · omega
  have he : j ≤ i := by omega
  exact square (G.chain.relative_fits he ha p)
    (relative_map f lo k p (hs (Nat.zero_le j)) (hs he) (hs ha))

/-- The finite extended barcode as a decomposition on the actual homology groups. -/
def extendedDecomposition (p : ℕ) :
    IntervalDecomposition (sampled f k p hs)
      (fun z : {z // p = (β z).shifted} => support (β z.val) n) :=
  decompose _ (fun z => p = (β z).shifted) (fun z => support (β z) n)
    (extendedFrame f lo hi G ok p) (fun _ _ => extended_arrows f lo hi G ok p)

end TopComb.Pyramid
