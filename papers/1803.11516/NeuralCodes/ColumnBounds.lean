module

public import NeuralCodes.Column

/-!
# The range of the column numbering

Each position digit lies in the interval from zero to one less than the number
of positions. The terminal ring digits need only nine different labels.
-/

@[expose] public section

namespace NeuralCodes.Cook

open SAT SAT.Vertex

variable {s : ℕ}

private theorem digits_eq {a b i j : ℕ} (hi : i < s) (hj : j < s) :
    a * s + i = b * s + j ↔ a = b ∧ i = j := by
  constructor
  · intro h
    have hmod := congrArg (· % s) h
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
    subst j
    exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt hi) (Nat.add_right_cancel h), rfl⟩
  rintro ⟨rfl, rfl⟩
  rfl

/-- A column determines its label and both position digits. -/
theorem loc_eq {a b : Ink} {i j k l : ℕ} (hi : i < s) (hj : j < s) (hk : k < s)
    (hl : l < s) : loc s a i j = loc s b k l ↔ a = b ∧ i = k ∧ j = l := by
  rw [loc, loc, digits_eq hj hl, digits_eq hi hk]
  simp only [Fin.val_inj, Equiv.apply_eq_iff_eq, and_assoc]

/-- Ring vertices use at most one index per step of a uniform walk. -/
def Bounded (v : Vertex s s) : Prop :=
  ∀ g k, v = .inside g k → k ≤ 8 * s + 9

variable [NeZero s]

private theorem num_lt (g : Gate s s) : number g < s := by
  cases g with
  | lit i _ | orGate i _ => exact i.isLt
  | finish => exact Nat.pos_of_neZero _

private theorem gate_kind (g : Gate s s) :
    gate (kind g) ⟨number g, num_lt g⟩ = g := by cases g <;> rfl

private def unpack (a : Ink) (i j : Fin s) : Vertex s s :=
  match a with
  | .pole b => .pole b
  | .foot b => .foot i b
  | .tip b => .tip i b
  | .aux b => .aux i b
  | .node b => .node i b
  | .last => .last
  | .center g => .inside (gate g i) 0
  | .body g r => .inside (gate g i) (8 * j.val + r.val + 1)
  | .tail g r => .inside (gate g i) (8 * s + r.val + 1)

private theorem decompose {v : Vertex s s} (hv : Bounded v) :
    ∃ (a : Ink) (i j : Fin s), column v = loc s a i.val j.val ∧ v = unpack a i j := by
  cases v with
  | pole b => exact ⟨.pole b, 0, 0, rfl, rfl⟩
  | foot i b => exact ⟨.foot b, i, 0, rfl, rfl⟩
  | tip i b => exact ⟨.tip b, i, 0, rfl, rfl⟩
  | aux i b => exact ⟨.aux b, i, 0, rfl, rfl⟩
  | node i b => exact ⟨.node b, i, 0, rfl, rfl⟩
  | last => exact ⟨.last, 0, 0, rfl, rfl⟩
  | inside g k =>
    have h := hv g k rfl
    cases k with
    | zero =>
      refine ⟨.center (kind g), ⟨number g, num_lt g⟩, 0, rfl, ?_⟩
      simp only [unpack, gate_kind]
    | succ k =>
      by_cases hk : k < 8 * s
      · refine ⟨.body (kind g) ⟨k % 8, by omega⟩, ⟨number g, num_lt g⟩,
          ⟨k / 8, by omega⟩, by simp [column, hk], ?_⟩
        simp only [unpack, gate_kind, Vertex.inside.injEq, true_and]
        omega
      · refine ⟨.tail (kind g) ⟨(k - 8 * s) % 9, by omega⟩, ⟨number g, num_lt g⟩, 0,
          by simp [column, hk], ?_⟩
        simp only [unpack, gate_kind, Vertex.inside.injEq, true_and]
        omega

/-- Different vertices of the uniform construction have different columns. -/
theorem column_inj {u v : Vertex s s} (hu : Bounded u) (hv : Bounded v)
    (he : column u = column v) : u = v := by
  obtain ⟨a, i, j, hx, rfl⟩ := decompose hu
  obtain ⟨b, k, l, hy, rfl⟩ := decompose hv
  rw [hx, hy, loc_eq i.isLt j.isLt k.isLt l.isLt, Fin.val_inj, Fin.val_inj] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  rfl

omit [NeZero s] in
private theorem digit_lt {a b : ℕ} (ha : a < b) (i : Fin s) : a * s + i.val < b * s := by
  have ht := Nat.mul_le_mul_right s ha
  rw [Nat.succ_mul] at ht
  exact (Nat.add_lt_add_left i.isLt _).trans_le ht

/-- The column count is at most a fixed multiple of the square of the number of positions. -/
theorem column_lt {u : Vertex s s} (hu : Bounded u) : column u < width * s ^ 2 := by
  obtain ⟨a, i, j, hx, -⟩ := decompose hu
  rw [hx, loc, pow_two, ← Nat.mul_assoc]
  exact digit_lt (digit_lt (Fintype.equivFin Ink a).isLt i) j

end NeuralCodes.Cook
