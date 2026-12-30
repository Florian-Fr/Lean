module

public import Mathlib.Data.Finset.Sort
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith

/-!
# Numbering a rooted tree in breadth-first order

An address in base d, with the root at zero, puts the children in
order first by their parents and then by their local ports.
-/

@[expose] public section

namespace TopComb.ShellableCount

private theorem address_lt {d a b : ℕ} {i j : Fin d} :
    d*a + i.val + 1 < d*b + j.val + 1 ↔ a < b ∨ a = b ∧ i < j := by
  have aux (m n : ℕ) (x : Fin d) (h : m < n) : d*m + x.val < d*n := by
    have ht := Nat.mul_le_mul_left d h
    rw [Nat.mul_succ] at ht
    omega
  rcases lt_trichotomy a b with h|h|h
  · have := aux a b i h
    omega
  · subst b
    omega
  · have := aux b a j h
    omega

/-- A finite rooted tree with ordered child ports has a breadth-first enumeration. -/
theorem tree_order {V : Type} [Finite V] {d : ℕ} (r : V → ℕ) (root : V)
    (par : V → V) (port : V → Fin d) (_hroot : par root = root)
    (hl : ∀ v, v ≠ root → r (par v) < r v)
    (hi : ∀ u v, u ≠ root → v ≠ root → par u = par v → port u = port v → u = v) :
    ∃ e : V ≃ Fin (Nat.card V), (e root).val = 0 ∧
      ∀ u v, u ≠ root → v ≠ root → (e u < e v ↔ e (par u) < e (par v) ∨
        (e (par u) = e (par v) ∧ port u < port v)) := by
  classical
  let W := (measure r).wf
  let f (v : V) (step : ∀ u, (measure r).rel u v → ℕ) : ℕ :=
    if h : v = root then 0 else d * step (par v) (hl v h) + (port v).val + 1
  let a : V → ℕ := W.fix f
  have eq (v : V) : a v = f v (fun u _ => a u) := W.fix_eq f v
  have hz : a root = 0 := by rw [eq]; simp [f]
  have hstep (v : V) (h : v ≠ root) :
      a v = d * a (par v) + (port v).val + 1 := by rw [eq v]; simp [f,h]
  have hpos (v : V) (h : v ≠ root) : 0 < a v := by rw [hstep v h]; omega
  have ha : Function.Injective a := by
    intro u
    induction u using W.induction with
    | h u ih =>
      intro v he
      by_cases hu : u = root
      · subst u
        exact (Classical.byContradiction fun h => (hpos v (Ne.symm h)).ne' (he.symm.trans hz))
      by_cases hv : v = root
      · subst v
        exact ((hpos u hu).ne' (he.trans hz)).elim
      rw [hstep u hu, hstep v hv] at he
      have h₁ := mt address_lt.mpr (not_lt_of_ge he.ge)
      have h₂ := mt address_lt.mpr (not_lt_of_ge he.le)
      push Not at h₁ h₂
      have hpar : a (par u) = a (par v) := by omega
      exact hi u v hu hv (ih (par u) (hl u hu) hpar) (by omega)
  let := Fintype.ofFinite V
  let : LinearOrder V := LinearOrder.lift' a ha
  let e := (Fintype.orderIsoFinOfCardEq V (Nat.card_eq_fintype_card.symm)).symm
  have lt (x y : V) : e x < e y ↔ a x < a y := e.lt_iff_lt
  refine ⟨e.toEquiv, ?_, fun u v hu hv => ?_⟩
  · have hb : 0 < Nat.card V := (e root).val.zero_le.trans_lt (e root).isLt
    obtain ⟨v,hv⟩ := e.surjective ⟨0,hb⟩
    have hn := mt (lt v root).mp (show ¬ a v < a root by rw [hz]; omega)
    rw [hv] at hn
    exact Nat.eq_zero_of_not_pos hn
  · change e u < e v ↔ e (par u) < e (par v) ∨ (e (par u) = e (par v) ∧ port u < port v)
    rw [lt, lt, e.injective.eq_iff, ← ha.eq_iff, hstep u hu, hstep v hv, address_lt]

end TopComb.ShellableCount
