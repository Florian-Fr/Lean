module

public import TopComb.NSWSpheres.Ball

/-!
# The boundary at the end of the grid

The upper corner is excluded when its index sum starts a fresh slab.
Its inward ridges replace the outward ridges in that case. The cone
over this boundary is shelled by index sum and descending axis number.
-/

@[expose] public section

open Finset

namespace TopComb.NSWSpheres.Tile

variable {d : ℕ} {x y : Cell d} {i j : Fin d} {n k l : ℤ} {a b : Bool}
    {c : Cell d → Prop} {F G : Tile d}

/-- Cells present in at least one of the prescribed slabs. -/
def Inside (n : ℤ) (x : Cell d) := ∃ k, Block n k x

theorem Inside.box (h : Inside n x) : Box n x := h.choose_spec.box

theorem Inside.down (h : Inside n x) (hi : 0 < x i) : Inside n (shift x i true) :=
  h.choose_spec.down hi

theorem excluded_max (h : Box n x) (hne : ¬ Inside n x) (i : Fin d) : x i = n := by
  by_contra hv
  have hy := (h i).2.lt_of_ne hv
  have he := total_lt_of_le (x := fun _ => n) (y := x)
    (fun j => (h j).2) (fun ee => hv (congrFun ee i))
  have ht : total (fun _ : Fin d => n) = d * (n + 1 : ℤ) := by simp [total]; ring
  exact hne (h.block (he.trans_eq ht))

/-- A ridge on the outside of the original join. -/
def End (n : ℤ) (x : Cell d) (i : Fin d) (b : Bool) :=
  if b then x i = 0 else x i = n

/-- Boundary ridges of §4, including the truncated corner. -/
def Rim (n : ℤ) (x : Cell d) (i : Fin d) (b : Bool) :=
  (Inside n x ∧ End n x i b) ∨ (Box n x ∧ ¬ Inside n x ∧ b = true)

/-- The cone over the outer boundary. -/
def Cap (n : ℤ) (F : Tile d) := ∃ x i b, F = side x i b (-1) ∧ Rim n x i b

theorem Rim.cap (h : Rim n x i b) : Cap n (side x i b (-1)) := ⟨x, i, b, rfl, h⟩

theorem Rim.box (h : Rim n x i b) : Box n x := h.elim (fun h => h.1.box) (fun h => h.1)

theorem Cap.finite (n : ℤ) (d : ℕ) : {F : Tile d | Cap n F}.Finite := by
  apply (sides_finite d n {-1} (Set.finite_singleton _)).subset
  rintro t ⟨x, i, b, rfl, h⟩
  exact ⟨x, i, b, -1, rfl, h.box, rfl⟩

theorem End.outside (h : End n x i b) : ¬ Box n (shift x i b) := by
  intro hb
  have := hb i
  cases b <;> simp [End] at h this <;> omega

theorem End.shift (h : End n x i b) (a : Bool) (he : i ≠ j) : End n (shift x j a) i b := by
  simp only [End, shift_ne _ _ he]
  exact h

theorem end_misses_low (hn : 0 < n) (h : End n y j a) :
    pt j n ∉ (side y j a k).face := by
  intro hv
  have hh := mem_ridge.mp ((mem_insert.mp hv).resolve_left (by simp [pt, ap]))
  cases a <;> simp [End] at hh h <;> omega

/-- Boundary priority. -/
def capKey (F : Tile d) : Lex (ℤ × ℤ) :=
  toLex (total F.x, match F.tag with
    | none => 0
    | some (t, _, _) => -(t.val : ℤ))

theorem capKey_lt (h : total x < total y) :
    capKey (side x i b k) < capKey (side y j a l) := Prod.Lex.lt_iff.mpr (.inl h)

theorem capKey_axis (h : j < i) :
    capKey (side x i b k) < capKey (side x j a l) :=
  Prod.Lex.lt_iff.mpr (.inr ⟨rfl, show -(i.val : ℤ) < -(j.val : ℤ) by omega⟩)

theorem capKey_le (h : capKey (side y j a l) ≤ capKey (side x i b k)) :
    total y < total x ∨ total y = total x ∧ i ≤ j := by
  rcases h.lt_or_eq with h|h
  · rcases Prod.Lex.lt_iff.mp h with h|⟨e, h⟩
    · exact .inl h
    change -(j.val : ℤ) < -(i.val : ℤ) at h
    exact .inr ⟨e, by omega⟩
  have he : total y = total x := congrArg (fun p => (ofLex p).1) h
  have hi : -(j.val : ℤ) = -(i.val : ℤ) := congrArg (fun p => (ofLex p).2) h
  exact .inr ⟨he, by omega⟩

theorem same_cell_step (hn : 0 < n) (hg : Rim n x j a) (hf : Rim n x i b)
    (hne : side x j a (-1) ≠ side x i b (-1))
    (hl : capKey (side x j a (-1)) ≤ capKey (side x i b (-1))) :
    Step (Cap n) capKey (side x j a (-1)) (side x i b (-1)) := by
  have hij := ((capKey_le hl).resolve_left (lt_irrefl _)).2
  rcases hij.eq_or_lt with he|he
  · subst j
    have heq : a = b := by
      rcases hg with ⟨hx, h₁⟩ | ⟨_, hx, ha⟩ <;>
        rcases hf with ⟨hy, h₂⟩ | ⟨_, hy, hb⟩
      · cases a <;> cases b <;> simp [End] at h₁ h₂ ⊢ <;> omega
      · exact (hy hx).elim
      · exact (hx hy).elim
      exact ha.trans hb.symm
    exact (hne (by rw [heq])).elim
  exact ⟨_, hg.cap, capKey_axis he, _, endpoint_mem_side he.ne',
    no_endpoint, erase_endpt_sub⟩

theorem reset_step (hn : 0 < n) (hx : Box n x) (hi : 0 < x i) (h : endpt x i (!b) ∉ G.face) :
    Step (Cap n) capKey G (side x i b (-1)) := by
  let y := Function.update x i 0
  have hb : Box n y := by
    intro j
    by_cases h : j = i
    · subst j; simp [y, hn.le]
    simpa [y, h] using hx j
  have ht : total y < total x := by
    apply total_lt_of_le
    · intro j
      by_cases he : j = i
      · subst j; simp [y, hi.le]
      simp [y, he]
    intro he
    have := congrFun he i
    simp [y] at this
    omega
  have hy : Rim n y i true := .inl ⟨hb.block (ht.trans_le hx.le), by simp [End, y]⟩
  refine ⟨_, hy.cap, capKey_lt ht, _, by simp [ridge, endpt_inj], h, ?_⟩
  rw [erase_endpt, side_face]
  apply insert_subset_insert
  intro v hv
  obtain ⟨ha, hv⟩ := mem_erase.mp hv
  obtain ⟨hb, hv⟩ := mem_erase.mp hv
  rcases v with v | ⟨j, z⟩
  · exact (not_ap_cube hv).elim
  have hv' := mem_cube.mp hv
  have hij : j ≠ i := by
    rintro rfl
    cases b <;> simp [endpt, pt] at ha hb <;> omega
  exact mem_ridge.mpr ⟨by simpa [y, hij] using hv', by simp [hij]⟩

end TopComb.NSWSpheres.Tile
