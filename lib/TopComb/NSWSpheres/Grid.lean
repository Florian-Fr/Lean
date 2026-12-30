module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability

/-!
# Paths and diagonal slabs

Coordinates for the join of paths of §2.2 in arXiv:2305.03186. A path has
vertices from zero to `n + 1` and edges indexed from zero to `n`. The sum
of the original one-based indices is `total`. At a diagonal the predicate
`c` chooses between the two triangulations.
-/

@[expose] public section

open Finset

namespace TopComb.NSWSpheres

/-- Lower endpoints of edges in the paths. -/
abbrev Cell (d : ℕ) := Fin d → ℤ

variable {d : ℕ} {x y : Cell d} {i j : Fin d} {n k l : ℤ} {c : Cell d → Prop}

/-- Bounds on the edge indices. -/
def Box (n : ℤ) (x : Cell d) := ∀ i, 0 ≤ x i ∧ x i ≤ n

/-- Index sum in one-based notation. -/
def total (x : Cell d) := (d : ℤ) + ∑ i, x i

/-- The lower diagonal at `k`. -/
def start (d : ℕ) (k : ℤ) := k * (d + 2 : ℤ)

/-- The upper diagonal at `k`. -/
def stop (d : ℕ) (k : ℤ) := start d k + d + 1

/-- The indices in §2.2, shifted to start at zero. -/
def Band (d : ℕ) (n k : ℤ) := 0 ≤ k ∧ start d k < d * (n + 1 : ℤ)

/-- Membership in the block before choosing the triangulations. -/
structure Block (n : ℤ) (k : ℤ) (x : Cell d) : Prop where
  box : Box n x
  band : Band d n k
  lo : start d k ≤ total x
  hi : total x ≤ stop d k

/-- Cubes where the cone triangulation is used, including the block interior. -/
structure Active (n : ℤ) (c : Cell d → Prop) (k : ℤ) (x : Cell d) : Prop
    extends Block n k x where
  onBand : c x ∨ start d k < total x ∧ total x < stop d k

/-- Cubes kept as horizontal simplices. -/
def Flat (n : ℤ) (c : Cell d → Prop) (x : Cell d) :=
  ∃ k, Block n k x ∧ ¬ Active n c k x

theorem Block.active_or_flat (c : Cell d → Prop) (h : Block n k x) :
    Active n c k x ∨ Flat n c x :=
  (em (Active n c k x)).imp_right fun hn => ⟨k, h, hn⟩

theorem stop_lt_start (d : ℕ) (h : k < l) : stop d k < start d l := by
  have hh := mul_le_mul_of_nonneg_right (show k + 1 ≤ l by omega)
    (show (0 : ℤ) ≤ d + 2 by omega)
  unfold stop start
  linarith

theorem Block.unique (h : Block n k x) (g : Block n l x) : k = l := by
  rcases lt_trichotomy k l with hh | hh | hh
  · exact ((stop_lt_start d hh).not_ge (g.lo.trans h.hi)).elim
  · exact hh
  · exact ((stop_lt_start d hh).not_ge (h.lo.trans g.hi)).elim

theorem Active.not_flat (h : Active n c k x) : ¬ Flat n c x := by
  rintro ⟨l, g, hg⟩
  obtain rfl := h.toBlock.unique g
  exact hg h

theorem active_inside (hb : Band d n k) (hx : Box n x)
    (hl : start d k < total x) (hu : total x < stop d k) : Active n c k x :=
  ⟨⟨hx, hb, hl.le, hu.le⟩, .inr ⟨hl, hu⟩⟩

theorem Flat.box (h : Flat n c x) : Box n x := by
  obtain ⟨_, h, _⟩ := h
  exact h.box

theorem Box.le (h : Box n x) : total x ≤ d * (n + 1 : ℤ) := by
  have hh := sum_le_sum (s := univ) (f := x) (g := fun _ => n) (fun i _ => (h i).2)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  unfold total
  linarith

theorem Box.block (h : Box n x) (hh : total x < d * (n + 1 : ℤ)) : ∃ k, Block n k x := by
  have hp : 0 ≤ total x := add_nonneg (by omega) (sum_nonneg fun i _ => (h i).1)
  let p := (d : ℤ) + 2
  have hpp : 0 < p := by unfold p; omega
  have he := Int.emod_add_ediv_mul (total x) p
  have h₁ := Int.emod_nonneg (total x) hpp.ne'
  have h₂ := Int.emod_lt_of_pos (total x) hpp
  refine ⟨total x / p, h, ⟨Int.ediv_nonneg hp hpp.le, ?_⟩, ?_, ?_⟩
  all_goals
    unfold p at *
    simp only [stop, start]; linarith

/-- Adjacent cube across the ridge omitting the high (`true`) or low endpoint. -/
def shift (x : Cell d) (i : Fin d) (b : Bool) : Cell d :=
  Function.update x i (if b then x i - 1 else x i + 1)

@[simp] theorem shift_self (x : Cell d) (i : Fin d) (b : Bool) :
    shift x i b i = (if b then x i - 1 else x i + 1) := by simp [shift]

theorem shift_ne (x : Cell d) (b : Bool) (h : j ≠ i) : shift x i b j = x j :=
  Function.update_of_ne h _ _

@[simp] theorem shift_back (x : Cell d) (i : Fin d) (b : Bool) :
    shift (shift x i b) i (!b) = x := by
  funext j
  by_cases h : j = i
  · subst j; cases b <;> simp
  rw [shift_ne _ _ h, shift_ne _ _ h]

theorem commute (x : Cell d) (a b : Bool) (h : i ≠ j) :
    shift (shift x i a) j b = shift (shift x j b) i a := by
  funext u
  by_cases e : u = i
  · subst u; rw [shift_ne _ _ h, shift_self, shift_self, shift_ne _ _ h]
  by_cases f : u = j
  · subst u; rw [shift_ne _ _ h.symm, shift_self, shift_self, shift_ne _ _ h.symm]
  rw [shift_ne _ _ f, shift_ne _ _ e, shift_ne _ _ e, shift_ne _ _ f]

theorem total_shift (x : Cell d) (i : Fin d) (b : Bool) :
    total (shift x i b) = total x + (if b then -1 else 1) := by
  have he : (∑ j ∈ univ.erase i, shift x i b j) = ∑ j ∈ univ.erase i, x j :=
    sum_congr rfl fun j hj => shift_ne _ _ (mem_erase.mp hj).1
  unfold total
  rw [← sum_erase_add _ (shift x i b) (mem_univ i), he, ← sum_erase_add _ x (mem_univ i),
    shift_self]
  split <;> omega

theorem Box.up (h : Box n x) (hl : x i < n) : Box n (shift x i false) := by
  intro j
  by_cases hj : j = i
  · subst j; simp only [shift_self, Bool.false_eq_true, ↓reduceIte]; have := h i; omega
  rw [shift_ne _ _ hj]
  exact h j

theorem Box.down (h : Box n x) (hl : 0 < x i) : Box n (shift x i true) := by
  intro j
  by_cases hj : j = i
  · subst j; simp only [shift_self, ↓reduceIte]; have := h i; omega
  rw [shift_ne _ _ hj]
  exact h j

theorem Block.down (h : Block n k x) (hl : 0 < x i) : ∃ l, Block n l (shift x i true) := by
  apply (h.box.down hl).block
  rw [total_shift, ite_eq_left rfl]
  have := h.box.le
  omega

end TopComb.NSWSpheres
