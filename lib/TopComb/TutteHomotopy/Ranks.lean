module

public import TopComb.CohenMacaulay.SemimodularLattice

/-!
# Ranks in finite geometric lattices

Let `L` be a finite geometric lattice, that is, a finite atomistic semimodular lattice. The rank
`rk x` is the height of `x` as a natural number.

* `TopComb.TutteHomotopy.rk_sup_add_rk_inf_le`: the rank is submodular.
* `TopComb.TutteHomotopy.exists_modular_complement`: for `T ≤ S` there is `U ≥ T` with `U ⊔ S = ⊤`,
  `U ⊓ S = T` and `rk U + rk S = rk ⊤ + rk T`.
* `TopComb.TutteHomotopy.exists_coatom_not_le`: if an atom `p` is not below `x`, there is a coatom
  above `x` that is not above `p`.
* `TopComb.TutteHomotopy.Covering X Y`: every atom lies below `X` or below `Y`.

## References

* J. G. Oxley, *Matroid Theory*, second edition, Oxford University Press, 2011.
-/

@[expose] public section

open CategoryTheory TopComb.AcyclicCat ArrowChain

namespace TopComb.TutteHomotopy

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- The **rank** of an element of a finite lattice, the largest length of a chain that ends in this
element. -/
noncomputable def rk (x : L) : ℕ := (Order.height x).toNat

/-- Two elements **cover** the lattice if every atom lies below one of them. -/
def Covering (X Y : L) : Prop := ∀ p, IsAtom p → p ≤ X ∨ p ≤ Y

theorem Covering.symm {X Y : L} (h : Covering X Y) : Covering Y X := fun p hp => (h p hp).symm

theorem Covering.mono {X Y X' Y' : L} (h : Covering X Y) (hX : X ≤ X') (hY : Y ≤ Y') :
    Covering X' Y' := fun p hp => (h p hp).imp hX.trans' hY.trans'

theorem not_covering_iff {X Y : L} : ¬ Covering X Y ↔ ∃ p, IsAtom p ∧ ¬ p ≤ X ∧ ¬ p ≤ Y := by
  simp [Covering, not_or]

/-! ### The rank function -/

section Semimodular

variable [Finite L] [IsUpperModularLattice L] {x y z S T : L}

theorem coe_rk (x : L) : (rk x : ℕ∞) = Order.height x := by
  obtain ⟨c, hc, -⟩ := exists_isSaturated (CategoryTheory.homOfLE (bot_le : ⊥ ≤ x))
  rw [rk, height_eq_length hc, ENat.toNat_natCast]

theorem rk_of_covBy (h : x ⋖ y) : rk y = rk x + 1 := by
  have := height_covBy h
  rw [← coe_rk, ← coe_rk] at this
  exact_mod_cast this

theorem rk_lt (h : x < y) : rk x < rk y := by
  have := Order.height_strictMono h (by rw [← coe_rk]; exact ENat.natCast_lt_top _)
  rw [← coe_rk, ← coe_rk] at this
  exact_mod_cast this

theorem rk_le (h : x ≤ y) : rk x ≤ rk y := by
  rcases h.eq_or_lt with rfl | h
  exacts [le_rfl, (rk_lt h).le]

theorem eq_of_rk_le (h : x ≤ y) (hr : rk y ≤ rk x) : x = y :=
  h.eq_or_lt.resolve_right fun h => (rk_lt h).not_ge hr

theorem eq_top_of_rk_le (hr : rk (⊤ : L) ≤ rk x) : x = ⊤ := eq_of_rk_le le_top hr

theorem covBy_of_rk_le (h : x < y) (hr : rk y ≤ rk x + 1) : x ⋖ y :=
  ⟨h, fun z hxz hzy => by have := rk_lt hxz; have := rk_lt hzy; omega⟩

theorem covBy_iff_rk : x ⋖ y ↔ x ≤ y ∧ rk y = rk x + 1 :=
  ⟨fun h => ⟨h.le, rk_of_covBy h⟩, fun h => covBy_of_rk_le
    (h.1.lt_of_ne fun h' => by have := h.2; rw [h'] at this; omega) h.2.le⟩

theorem isCoatom_iff_rk : IsCoatom x ↔ rk x + 1 = rk (⊤ : L) := by
  rw [← covBy_top_iff, covBy_iff_rk]
  exact ⟨fun h => h.2.symm, fun h => ⟨le_top, h.symm⟩⟩

theorem rk_lt_top (h : x ≠ ⊤) : rk x < rk (⊤ : L) := rk_lt h.lt_top

variable [IsAtomistic L] {p q : L}

omit [Finite L] [IsAtomistic L] in
theorem covBy_sup_atom (hp : IsAtom p) (h : ¬ p ≤ x) : x ⋖ x ⊔ p := covBy_sup_of_isAtom hp h

omit [IsAtomistic L] in
theorem rk_sup_atom (hp : IsAtom p) (h : ¬ p ≤ x) : rk (x ⊔ p) = rk x + 1 :=
  rk_of_covBy (covBy_sup_atom hp h)

omit [IsAtomistic L] in
theorem rk_sup_atom_le (hp : IsAtom p) : rk (x ⊔ p) ≤ rk x + 1 := by
  by_cases h : p ≤ x
  · rw [sup_eq_left.2 h]
    omega
  · exact (rk_sup_atom hp h).le

omit [Finite L] [IsUpperModularLattice L] in
/-- An element `y > x` of a finite geometric lattice is reached from `x` by adding atoms. -/
theorem exists_atom_of_lt (h : x < y) : ∃ p, IsAtom p ∧ p ≤ y ∧ ¬ p ≤ x :=
  exists_isAtom_le_not_le h.not_ge

omit [Finite L] [IsUpperModularLattice L] in
theorem exists_eq_sup_atom (h : x ⋖ y) : ∃ p, IsAtom p ∧ ¬ p ≤ x ∧ y = x ⊔ p := by
  obtain ⟨p, hp, hpy, hpx⟩ := exists_atom_of_lt h.lt
  exact ⟨p, hp, hpx, (h.eq_or_eq le_sup_left (sup_le h.le hpy)).resolve_left
    (fun h' => hpx (h' ▸ le_sup_right)) |>.symm⟩

theorem rk_sup_add_rk_le (hz : z ≤ y) : rk (x ⊔ y) + rk z ≤ rk (x ⊔ z) + rk y := by
  induction z using (wellFounded_gt (α := L)).induction with
  | _ z ih =>
    rcases hz.eq_or_lt with rfl | hz
    · rfl
    obtain ⟨p, hp, hpy, hpz⟩ := exists_atom_of_lt hz
    have h₁ := ih (z ⊔ p) (covBy_sup_atom hp hpz).lt (sup_le hz.le hpy)
    have h₂ := rk_sup_atom hp hpz
    have h₃ := rk_sup_atom_le (x := x ⊔ z) hp
    rw [← sup_assoc] at h₁
    omega

/-- **The rank function of a geometric lattice is submodular.** -/
theorem rk_sup_add_rk_inf_le (x y : L) : rk (x ⊔ y) + rk (x ⊓ y) ≤ rk x + rk y := by
  have := rk_sup_add_rk_le (x := x) (inf_le_right : x ⊓ y ≤ y)
  rwa [sup_eq_left.2 (inf_le_left : x ⊓ y ≤ x)] at this

theorem rk_sup_le (hx : z ≤ x) (hy : z ≤ y) : rk (x ⊔ y) + rk z ≤ rk x + rk y := by
  have := rk_sup_add_rk_inf_le x y
  have := rk_le (le_inf hx hy)
  omega

/-- The join of two different elements that cover `z`. -/
theorem rk_sup_of_covBy (hx : z ⋖ x) (hy : z ⋖ y) (h : x ≠ y) : rk (x ⊔ y) = rk z + 2 := by
  have h₁ := rk_sup_le hx.le hy.le
  have h₂ := rk_of_covBy hx
  have h₃ := rk_of_covBy hy
  have h₄ : x < x ⊔ y := le_sup_left.lt_of_ne fun h' =>
    h (eq_of_rk_le (h' ▸ le_sup_right) (by omega)).symm
  have := rk_lt h₄
  omega

/-- The join of `y` with an element `x` that covers `z ≤ y` and is not below `y`. -/
theorem rk_sup_of_covBy_left (hx : z ⋖ x) (hy : z ≤ y) (h : ¬ x ≤ y) :
    rk (x ⊔ y) = rk y + 1 := by
  have h₁ := rk_sup_le hx.le hy
  have h₂ := rk_of_covBy hx
  have h₄ : y < x ⊔ y := le_sup_right.lt_of_ne fun h' => h (h' ▸ le_sup_left)
  have := rk_lt h₄
  omega

omit [IsAtomistic L] in
/-- If `x` covers `z ≤ y` and is not below `y`, then `x ⊓ y = z`. -/
theorem inf_eq_of_not_le (hx : z ≤ x) (hr : rk x ≤ rk z + 1) (hy : z ≤ y) (h : ¬ x ≤ y) :
    x ⊓ y = z := by
  refine (eq_of_rk_le (le_inf hx hy) ?_).symm
  have := rk_lt (inf_lt_left.2 h)
  omega

/-! ### Complements and coatoms -/

theorem exists_between (h : x ≤ y) {k : ℕ} (hx : rk x ≤ k) (hy : k ≤ rk y) :
    ∃ z, x ≤ z ∧ z ≤ y ∧ rk z = k := by
  induction k, hx using Nat.le_induction with
  | base => exact ⟨x, le_rfl, h, rfl⟩
  | succ k hk ih =>
    obtain ⟨z, hxz, hzy, hz⟩ := ih (by omega)
    obtain ⟨p, hp, hpy, hpz⟩ := exists_atom_of_lt
      (hzy.lt_of_ne fun h => by rw [h] at hz; omega)
    exact ⟨z ⊔ p, hxz.trans le_sup_left, sup_le hzy hpy, by rw [rk_sup_atom hp hpz, hz]⟩

/-- **Modular complements**: for `T ≤ S` there is an element `U ≥ T` with `U ⊔ S = ⊤`, `U ⊓ S = T`
and `rk U + rk S = rk ⊤ + rk T`. -/
theorem exists_modular_complement (h : T ≤ S) :
    ∃ U, T ≤ U ∧ U ⊔ S = ⊤ ∧ U ⊓ S = T ∧ rk U + rk S = rk (⊤ : L) + rk T := by
  suffices H : ∃ U, T ≤ U ∧ U ⊔ S = ⊤ ∧ rk U + rk S = rk (⊤ : L) + rk T by
    obtain ⟨U, hT, hS, hr⟩ := H
    refine ⟨U, hT, hS, (eq_of_rk_le (le_inf hT h) ?_).symm, hr⟩
    have := rk_sup_add_rk_inf_le U S
    rw [hS] at this
    omega
  induction S using (wellFounded_gt (α := L)).induction generalizing T with
  | _ S ih =>
    by_cases hS : S = ⊤
    · subst hS
      exact ⟨T, le_rfl, by simp, by omega⟩
    obtain ⟨p, hp, -, hpS⟩ := exists_atom_of_lt (Ne.lt_top hS)
    obtain ⟨U, hTU, hU, hr⟩ := ih (S ⊔ p) (covBy_sup_atom hp hpS).lt (sup_le_sup_right h p)
    have h₁ := rk_sup_atom hp hpS
    have h₂ := rk_sup_atom hp fun h' => hpS (h'.trans h)
    refine ⟨U, le_sup_left.trans hTU, ?_, by omega⟩
    rw [← hU, sup_left_comm, sup_eq_left.2 (le_sup_right.trans hTU), sup_comm]

/-- A coatom above `x` that is not above the atom `p`. -/
theorem exists_coatom_not_le (hp : IsAtom p) (h : ¬ p ≤ x) :
    ∃ H, IsCoatom H ∧ x ≤ H ∧ ¬ p ≤ H := by
  obtain ⟨U, hxU, hU, -, hr⟩ := exists_modular_complement (le_sup_left : x ≤ x ⊔ p)
  have h₁ := rk_sup_atom hp h
  refine ⟨U, isCoatom_iff_rk.2 (by omega), hxU, fun hpU => ?_⟩
  rw [sup_eq_left.2 (sup_le hxU hpU)] at hU
  subst hU
  omega

theorem exists_coatom_not_le_of_not_le (h : ¬ y ≤ x) : ∃ H, IsCoatom H ∧ x ≤ H ∧ ¬ y ≤ H := by
  obtain ⟨p, hp, hpy, hpx⟩ := exists_isAtom_le_not_le h
  obtain ⟨H, hH, hx, hpH⟩ := exists_coatom_not_le hp hpx
  exact ⟨H, hH, hx, fun h' => hpH (hpy.trans h')⟩

theorem exists_coatom_ge (h : x ≠ ⊤) : ∃ H, IsCoatom H ∧ x ≤ H := by
  obtain ⟨H, hH, hx, -⟩ := exists_coatom_not_le_of_not_le (y := ⊤) (x := x) (by simpa using h)
  exact ⟨H, hH, hx⟩

omit [Finite L] [IsUpperModularLattice L] in
theorem Covering.sup_eq_top {X Y : L} (h : Covering X Y) : X ⊔ Y = ⊤ := by
  by_contra hne
  obtain ⟨p, hp, -, h'⟩ := exists_atom_of_lt (Ne.lt_top hne)
  exact (h p hp).elim (fun h => h' (h.trans le_sup_left)) fun h => h' (h.trans le_sup_right)

omit [Finite L] [IsUpperModularLattice L] in
/-- An element below the union of `X` and `Y` is the join of its intersections with them. -/
theorem Covering.eq_sup_inf {X Y : L} (h : Covering X Y) (z : L) : z = (z ⊓ X) ⊔ (z ⊓ Y) := by
  refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  by_contra hne
  obtain ⟨p, hp, hpz, h'⟩ := exists_isAtom_le_not_le hne
  exact (h p hp).elim (fun h => h' ((le_inf hpz h).trans le_sup_left))
    fun h => h' ((le_inf hpz h).trans le_sup_right)

end Semimodular

end TopComb.TutteHomotopy
