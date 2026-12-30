module

public import TopComb.Pyramid.Quotient
public import TopComb.BandPairs.Naturality

/-!
# Support in the homology of a pair

The pair consists of the full band relative to one of the upper bands.
Its labels come from the cokernel in the current degree and the kernel
in the preceding degree.
-/

@[expose] public section

noncomputable section

open Module
open scoped Classical

universe u

namespace TopComb.Pyramid

open TopComb.BandDiamonds

variable {X : Type u} [TopologicalSpace X] {k : Type u} [Field k]
    {I : Type} {β : I → Bar} {f : X → ℝ} {s : ℕ → ℝ} {i j a b l r n : ℕ}
open TopComb.BandPairs

variable {hs : Monotone s} (G : Grid k β f hs n) {p : ℕ}

namespace Bar

/-- Full-space label outside the image of the upper band. -/
def quotient (x : Bar) (p n i : ℕ) := x.atBand p 0 n ∧ ¬ x.atBand p i n

/-- Upper-band label with zero image in the full space. -/
def lost (x : Bar) (p n i : ℕ) := x.atBand p i n ∧ ¬ x.atBand p 0 n

/-- Support in the relative sequence at the cut i. -/
def relative (x : Bar) (n i : ℕ) : ℕ → Prop
  | 0 => x.quotient 0 n i
  | p+1 => x.quotient (p+1) n i ∨ x.lost p n i

theorem separate (x : Bar) (h : x.atBand (p+1) 0 n) : ¬ x.atBand p i n := by
  unfold atBand at *
  grind

theorem full_iff (x : Bar) (h : x.atBand p 0 n) :
    x.relative n i p ↔ ¬ x.atBand p i n := by
  cases p with
  | zero => simp [relative,quotient,h]
  | succ p => simp [relative,quotient,lost,h,x.separate (i := i) h]

theorem rel_convex (x : Bar) (ha : a ≤ i) (hi : i ≤ j)
    (hu : x.relative n j p) (hv : x.relative n a p) : x.relative n i p := by
  by_cases hx : x.atBand p 0 n
  · exact (x.full_iff hx).mpr fun h =>
      (x.full_iff hx).mp hv (x.convex ha le_rfl (Nat.zero_le a) le_rfl h hx)
  cases p with
  | zero => exact (hx hu.1).elim
  | succ p =>
    have h := hu.resolve_left (fun h => hx h.1)
    have g := hv.resolve_left (fun g => hx g.1)
    exact Or.inr ⟨x.convex hi le_rfl ha le_rfl h.1 g.1,h.2⟩

end Bar

/-- A labelled basis in all degrees at one relative stage. -/
abbrev Relative (k : Type u) [Field k] (β : I → Bar) (f : X → ℝ) {s : ℕ → ℝ}
    (hs : Monotone s) (n i : ℕ) :=
  ∀ p, Frame k (Rel k p f (hs (Nat.zero_le i)) (s n)) (fun z => (β z).relative n i p)

namespace Grid

/-- Bases on the ambient band. -/
abbrev full := G.atLevel 0 n (Nat.zero_le _) le_rfl

/-- Bases on an upper band. -/
abbrev upper (hi : i ≤ n) := G.atLevel i n hi le_rfl

theorem upper_full (hi : i ≤ n) (p : ℕ) :
    Carries (G.upper hi p) (G.full p) (inc k p f (hs (Nat.zero_le i)) (le_refl (s n))) :=
  G.maps hi (Nat.zero_le i) le_rfl le_rfl p

/-- Conditions on a relative basis for both adjacent maps in the exact sequence. -/
structure Adapted (hi : i ≤ n) (F : Relative k β f hs n i) : Prop where
  proj (p : ℕ) : Carries (G.full p) (F p) (fromFull k p f (hs (Nat.zero_le i)) (s n))
  lift (p : ℕ) (z : I) : connect k p f (hs (Nat.zero_le i)) (s n) ((F (p+1)).vec z) =
    if (β z).lost p n i then (G.upper hi p).vec z else 0

/-- A full-space vector either represents the relative class or maps to zero. -/
theorem proj {F : Relative k β f hs n i} (p : ℕ)
    (hF : ∀ z, (β z).quotient p n i →
      (F p).vec z = fromFull k p f (hs (Nat.zero_le i)) (s n) ((G.full p).vec z))
    (hi : i ≤ n) :
    Carries (G.full p) (F p) (fromFull k p f (hs (Nat.zero_le i)) (s n)) := by
  intro z hz
  by_cases h : (β z).atBand p i n
  · rw [(F p).off (fun h' => ((β z).full_iff hz).mp h' h),
      ← G.upper_full hi p z h]
    exact (exact_full k p f (hs (Nat.zero_le i)) (s n)).apply_apply_eq_zero _
  exact (hF z ⟨hz,h⟩).symm

end Grid

end TopComb.Pyramid
