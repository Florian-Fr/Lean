module

public import Mathlib.Order.Cover
public import TopComb.Morse.Matching

/-!
# Matchings from involutions

A matching on a poset `P` is the same as an involution `f` of `P` such that, for every `x`, one of
the elements `x` and `f x` covers the other one or `f x = x`. The pairs are the pairs `(x, f x)`
with `x ⋖ f x`, and the critical elements are the fixed points.

* `PosetMatching.ofInvolution`: the matching of an involution.
* `PosetMatching.mem_lower_ofInvolution`, `PosetMatching.up_ofInvolution`,
  `PosetMatching.mem_critical_ofInvolution`: its lower elements, its partner map and its critical
  elements.
-/

@[expose] public section

namespace TopComb.PosetMatching

universe u

variable {P : Type u} [PartialOrder P]

open scoped Classical in
/-- The matching of an involution `f` for which `x` and `f x` are equal or one of them covers the
other one. -/
noncomputable def ofInvolution (f : P → P) (hf : Function.Involutive f) : PosetMatching P where
  lower := {x | x ⋖ f x}
  up x := if x ⋖ f x then f x else x
  covBy_up a (ha : a ⋖ f a) := by rwa [ite_eq_left ha]
  up_notMem a (ha : a ⋖ f a) := by
    rw [ite_eq_left ha]
    change ¬ f a ⋖ f (f a)
    rw [hf a]
    exact fun h => (h.lt.trans ha.lt).false
  injOn_up a (ha : a ⋖ f a) b (hb : b ⋖ f b) h := by
    dsimp only at h
    rw [ite_eq_left ha, ite_eq_left hb] at h
    exact hf.injective h
  up_of_notMem _ h := ite_eq_right h

variable {f : P → P} {hf : Function.Involutive f} {x : P}

theorem mem_lower_ofInvolution : x ∈ (ofInvolution f hf).lower ↔ x ⋖ f x := Iff.rfl

theorem up_ofInvolution (hx : x ⋖ f x) : (ofInvolution f hf).up x = f x := ite_eq_left hx

theorem mem_upper_ofInvolution : x ∈ (ofInvolution f hf).upper ↔ f x ⋖ x := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [up_ofInvolution ha, hf a]
    exact ha
  · intro h
    have h' : f x ⋖ f (f x) := (hf x).symm ▸ h
    exact ⟨f x, h', (up_ofInvolution h').trans (hf x)⟩

/-- The critical elements are the fixed points of the involution, if `x` and `f x` are always equal
or one of them covers the other one. -/
theorem mem_critical_ofInvolution (h : f x = x ∨ x ⋖ f x ∨ f x ⋖ x) :
    x ∈ (ofInvolution f hf).critical ↔ f x = x := by
  rw [mem_critical, mem_lower_ofInvolution, mem_upper_ofInvolution]
  constructor
  · exact fun hx => h.resolve_right (not_or.mpr hx)
  · exact fun e => ⟨fun hc => hc.lt.ne e.symm, fun hc => hc.lt.ne e⟩

end TopComb.PosetMatching
