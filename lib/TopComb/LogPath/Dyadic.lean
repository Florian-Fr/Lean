module

public import TopComb.PathResolution.Resolution

/-!
# Dyadic shortcuts in a staircase

The edges and triangles of diagram (8) of arXiv:2512.08652v2,
with the zero-based indices of Appendix B.1. Each endpoint has
the form `j * 2^q`. At the endpoint with odd multiplier, every
incident edge of at least this length has the same length.
-/

@[expose] public section

noncomputable section

open TopComb.PathResolution TopComb.BigradedReduction
open scoped Classical

namespace TopComb.LogPath

variable {I : Type} (A : Staircase I)

/-- A relation from `j * 2^q` to `(j+1) * 2^q`. -/
@[ext] structure Edge where
  /-- Underlying cell of the shortcut. -/
  cell : I
  /-- Level of the shortcut. -/
  q : ℕ
  /-- Horizontal index within the level. -/
  j : ℕ
  fits : (j+1) * 2^q ≤ A.last cell

/-- A triangle formed by the two halves of an edge of length `2^(q+1)`. -/
@[ext] structure Tri where
  /-- Underlying cell of the triangle. -/
  cell : I
  /-- Level of the two sibling edges. -/
  q : ℕ
  /-- Horizontal index at the parent level. -/
  j : ℕ
  fits : (j+1) * 2^(q+1) ≤ A.last cell

variable {A}

theorem half_end (j q : ℕ) : (2*j+1+1) * 2^q = (j+1) * 2^(q+1) := by
  rw [pow_succ]
  ring

theorem double_start (j q : ℕ) : 2*j * 2^q = j * 2^(q+1) := by
  rw [pow_succ]
  ring

theorem odd_power {q r j k : ℕ} (h : q ≤ r)
    (he : (2*j+1)*2^q = k*2^r) : r = q ∧ k = 2*j+1 := by
  obtain rfl | hlt := h.eq_or_lt
  · exact ⟨rfl,Nat.mul_right_cancel (by positivity) he.symm⟩
  obtain ⟨m,hm⟩ := pow_dvd_pow (2 : ℕ) (show q+1 ≤ r from hlt)
  have h' : (2*j+1)*2^q = 2*(k*m)*2^q := by rw [he,hm,pow_succ]; ring
  have := Nat.mul_right_cancel (by positivity) h'
  omega

namespace Edge

variable (e : Edge A)

/-- Position of the left endpoint. -/
def lo : Fin (A.last e.cell + 1) :=
  ⟨e.j * 2^e.q, Nat.lt_succ_of_le
    ((Nat.mul_le_mul_right _ (Nat.le_succ e.j)).trans e.fits)⟩

/-- Position of the right endpoint. -/
def hi : Fin (A.last e.cell + 1) := ⟨(e.j+1) * 2^e.q, Nat.lt_succ_of_le e.fits⟩

/-- Generator at the left endpoint. -/
def left : A.Gen := ⟨e.cell,e.lo⟩
/-- Generator at the right endpoint. -/
def right : A.Gen := ⟨e.cell,e.hi⟩
/-- Underlying cellular degree of the edge. -/
def degree : ℤ := A.degree e.cell
/-- Join of the two endpoint grades. -/
def birth : Grade := A.birth e.left ⊔ A.birth e.right

theorem lo_lt_hi : e.lo < e.hi :=
  Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)

theorem ne : e.left ≠ e.right := by
  intro h
  exact e.lo_lt_hi.ne (by simpa [left,right] using h)

/-- Index of the odd endpoint at the current scale. -/
def odd : A.Gen := if e.j % 2 = 0 then e.right else e.left

theorem odd_val : e.odd.2.val = (2*(e.j/2)+1) * 2^e.q := by
  unfold odd
  by_cases h : e.j % 2 = 0
  · rw [ite_eq_left h]
    change (e.j+1)*2^e.q = _
    rw [show 2*(e.j/2)+1 = e.j+1 by omega]
  · rw [ite_eq_right h]
    change e.j*2^e.q = _
    rw [show 2*(e.j/2)+1 = e.j by omega]

theorem odd_cell : e.odd.1 = e.cell := by unfold odd; split <;> rfl

/-- A row address consists of the odd endpoint and the side of that endpoint. -/
def address : A.Gen × Bool := (e.odd, decide (e.j % 2 = 0))

theorem address_injective : Function.Injective (address (A := A)) := by
  intro a b h
  obtain ⟨he,hp⟩ := Prod.mk.inj h
  have hcell := congrArg Sigma.fst he
  rw [odd_cell,odd_cell] at hcell
  have ho := congrArg (fun g : A.Gen => g.2.val) he
  change a.odd.2.val = b.odd.2.val at ho
  rw [odd_val,odd_val] at ho
  have hh : a.q = b.q ∧ a.j/2 = b.j/2 := by
    rcases le_total a.q b.q with hq | hq
    · obtain ⟨h₁,h₂⟩ := odd_power hq ho
      omega
    · obtain ⟨h₁,h₂⟩ := odd_power hq ho.symm
      omega
  simp only [decide_eq_decide] at hp
  exact Edge.ext hcell hh.1 (by omega)

end Edge

namespace Tri

variable (t : Tri A)

/-- Shortcut spanning the two children. -/
def parent : Edge A := ⟨t.cell,t.q+1,t.j,t.fits⟩
/-- Right child of the dyadic triangle. -/
def second : Edge A := ⟨t.cell,t.q,2*t.j+1,by rw [half_end]; exact t.fits⟩
/-- Left child of the dyadic triangle. -/
def first : Edge A :=
  ⟨t.cell,t.q,2*t.j,(Nat.mul_le_mul_right _ (Nat.le_succ _)).trans t.second.fits⟩

/-- Underlying cellular degree of the parent. -/
def degree : ℤ := t.parent.degree
/-- Grade of the parent edge. -/
def birth : Grade := t.parent.birth

theorem first_left : t.first.left = t.parent.left := by
  apply congrArg (Sigma.mk t.cell)
  exact Fin.ext (double_start _ _)

theorem second_right : t.second.right = t.parent.right := by
  apply congrArg (Sigma.mk t.cell)
  exact Fin.ext (half_end _ _)

theorem common : t.first.right = t.second.left := rfl

theorem different : t.first ≠ t.second := by
  intro he
  exact Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg Edge.j he)

theorem parent_injective : Function.Injective (parent (A := A)) := by
  intro a b h
  exact Tri.ext (congrArg Edge.cell h) (Nat.succ.inj (congrArg Edge.q h)) (congrArg Edge.j h)

theorem first_injective : Function.Injective (first (A := A)) := by
  intro a b h
  exact Tri.ext (congrArg Edge.cell h) (congrArg Edge.q h)
    (Nat.mul_left_cancel (by decide : 0 < 2) (congrArg Edge.j h))

theorem first_ne_second (u : Tri A) : t.first ≠ u.second := by
  intro h
  have he : 2*t.j = 2*u.j+1 := congrArg Edge.j h
  omega

theorem grade_le : t.first.birth ≤ t.birth ∧ t.second.birth ≤ t.birth := by
  have hm : A.birth t.first.right ≤ t.parent.birth := by
    have h₁ := A.increasing t.cell |>.monotone t.second.lo_lt_hi.le
    have h₂ := A.decreasing t.cell |>.antitone t.first.lo_lt_hi.le
    have h₃ : A.birth t.second.right ≤ t.parent.birth := by
      rw [second_right]
      exact le_sup_right
    have h₄ : A.birth t.first.left ≤ t.parent.birth := by
      rw [first_left]
      exact le_sup_left
    exact ⟨h₁.trans h₃.1,h₂.trans h₄.2⟩
  unfold Edge.birth
  rw [first_left,second_right,← common]
  exact ⟨sup_le le_sup_left hm, sup_le hm le_sup_right⟩

end Tri

instance [Finite I] : Finite (Edge A) :=
  Finite.of_injective Edge.address Edge.address_injective

instance [Finite I] : Finite (Tri A) :=
  Finite.of_injective Tri.first Tri.first_injective

theorem edge_count [Finite I] (A : Staircase I) :
    Nat.card (Edge A) ≤ Nat.card A.Gen * 2 := by
  have h := Nat.card_le_card_of_injective _ (Edge.address_injective (A := A))
  simpa [Nat.card_prod] using h

theorem triangle_count [Finite I] (A : Staircase I) :
    Nat.card (Tri A) ≤ Nat.card (Edge A) :=
  Nat.card_le_card_of_injective _ Tri.parent_injective

end TopComb.LogPath
