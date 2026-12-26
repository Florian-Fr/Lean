module

public import TopComb.TutteHomotopy.HomotopyTheorem

/-!
# The flats of a geometric lattice without one point

Let `a` be a point of a finite geometric lattice `L`. The joins of points different from `a` form a
geometric lattice, the lattice of flats of the matroid with the point `a` deleted. The flats above
`a` form a modular cut of this lattice.

* `TopComb.TutteHomotopy.PointDeletion a`: the lattice, with instances for `Lattice`,
  `BoundedOrder`, `IsUpperModularLattice` and `IsAtomistic`.
* `TopComb.TutteHomotopy.rk_pointDeletion`: the ranks in the two lattices agree.
* `TopComb.TutteHomotopy.pointCut a`: the modular cut.

## References

* M. Baker, T. Jin, O. Lorscheid, *A modern perspective on Tutte's homotopy theorem*,
  arXiv:2601.02582, Section 2.
-/

@[expose] public section

namespace TopComb.TutteHomotopy

variable {L : Type*} [Lattice L] [BoundedOrder L] {a x y p : L}

/-- The flat `x` is the join of the points below `x` that are different from `a`. -/
def IsOff (a x : L) : Prop := ∀ y, (∀ p, IsAtom p → p ≠ a → p ≤ x → p ≤ y) → x ≤ y

theorem isOff_bot : IsOff a (⊥ : L) := fun _ _ => bot_le

theorem IsOff.sup (hx : IsOff a x) (hy : IsOff a y) : IsOff a (x ⊔ y) := fun z hz =>
  sup_le (hx z fun p hp ha h => hz p hp ha (h.trans le_sup_left))
    (hy z fun p hp ha h => hz p hp ha (h.trans le_sup_right))

theorem isOff_of_isAtom (hp : IsAtom p) (ha : p ≠ a) : IsOff a p := fun _ h => h p hp ha le_rfl

theorem isOff_of_not_le [IsAtomistic L] (h : ¬ a ≤ x) : IsOff a x := fun _ hy =>
  le_iff_atom_le_imp.2 fun p hp hpx => hy p hp (fun e => h (e ▸ hpx)) hpx

theorem not_isOff_self (ha : IsAtom a) : ¬ IsOff a a := fun h =>
  ha.1 (le_bot_iff.1 (h ⊥ fun _ hp hpa hle => (hpa ((ha.le_iff_eq hp.1).1 hle)).elim))

variable [Finite L]

theorem exists_offPart (a x : L) : ∃ y, IsOff a y ∧ y ≤ x ∧ ∀ z, IsOff a z → z ≤ x → z ≤ y := by
  obtain ⟨y, ⟨hy, hyx⟩, hmax⟩ := Set.Finite.exists_maximal (Set.toFinite {y | IsOff a y ∧ y ≤ x})
    ⟨⊥, isOff_bot, bot_le⟩
  exact ⟨y, hy, hyx, fun z hz hzx => le_sup_right.trans
    (hmax ⟨hy.sup hz, sup_le hyx hzx⟩ le_sup_left)⟩

/-- The join of the points below `x` that are different from `a`. -/
noncomputable def offPart (a x : L) : L := (exists_offPart a x).choose

theorem isOff_offPart : IsOff a (offPart a x) := (exists_offPart a x).choose_spec.1

theorem offPart_le : offPart a x ≤ x := (exists_offPart a x).choose_spec.2.1

theorem IsOff.le_offPart (hy : IsOff a y) (h : y ≤ x) : y ≤ offPart a x :=
  (exists_offPart a x).choose_spec.2.2 y hy h

theorem IsOff.offPart_eq (hx : IsOff a x) : offPart a x = x :=
  offPart_le.antisymm (hx.le_offPart le_rfl)

/-- The flats of `L` that are joins of points different from `a`. -/
def PointDeletion (a : L) : Type _ := {x : L // IsOff a x}

namespace PointDeletion

variable {X Y : PointDeletion a}

noncomputable instance : Lattice (PointDeletion a) where
  le X Y := X.1 ≤ Y.1
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := Subtype.ext (h₁.antisymm h₂)
  sup X Y := ⟨X.1 ⊔ Y.1, X.2.sup Y.2⟩
  le_sup_left _ _ := le_sup_left (α := L)
  le_sup_right _ _ := le_sup_right (α := L)
  sup_le _ _ _ h₁ h₂ := sup_le (α := L) h₁ h₂
  inf X Y := ⟨offPart a (X.1 ⊓ Y.1), isOff_offPart⟩
  inf_le_left _ _ := offPart_le.trans inf_le_left
  inf_le_right _ _ := offPart_le.trans inf_le_right
  le_inf X _ _ h₁ h₂ := X.2.le_offPart (le_inf h₁ h₂)

noncomputable instance : BoundedOrder (PointDeletion a) where
  top := ⟨offPart a ⊤, isOff_offPart⟩
  le_top X := X.2.le_offPart le_top
  bot := ⟨⊥, isOff_bot⟩
  bot_le _ := bot_le (α := L)

instance : Finite (PointDeletion a) := inferInstanceAs (Finite {x : L // IsOff a x})

theorem le_iff : X ≤ Y ↔ X.1 ≤ Y.1 := Iff.rfl

theorem lt_iff : X < Y ↔ X.1 < Y.1 := by simp only [lt_iff_le_not_ge, le_iff]

theorem coe_sup : (X ⊔ Y).1 = X.1 ⊔ Y.1 := rfl

theorem coe_inf : (X ⊓ Y).1 = offPart a (X.1 ⊓ Y.1) := rfl

theorem coe_bot : (⊥ : PointDeletion a).1 = ⊥ := rfl

theorem coe_top : (⊤ : PointDeletion a).1 = offPart a ⊤ := rfl

theorem coe_inf_of_not_le [IsAtomistic L] (h : ¬ a ≤ X.1) : (X ⊓ Y).1 = X.1 ⊓ Y.1 :=
  (isOff_of_not_le fun h' => h (h'.trans inf_le_left)).offPart_eq

theorem exists_atom_of_lt (h : X < Y) : ∃ p, IsAtom p ∧ p ≠ a ∧ p ≤ Y.1 ∧ ¬ p ≤ X.1 := by
  by_contra! h'
  exact (lt_iff.1 h).not_ge (Y.2 X.1 fun p hp ha hY => h' p hp ha hY)

section

variable [IsUpperModularLattice L]

theorem covBy_iff : X ⋖ Y ↔ X.1 ⋖ Y.1 := by
  constructor
  · intro h
    obtain ⟨p, hp, ha, hY, hX⟩ := exists_atom_of_lt h.lt
    have h₁ := covBy_sup_atom hp hX
    let Z : PointDeletion a := ⟨X.1 ⊔ p, X.2.sup (isOff_of_isAtom hp ha)⟩
    have h₂ : Z = Y := (h.eq_or_eq (c := Z) (le_sup_left : X.1 ≤ X.1 ⊔ p)
      (sup_le (le_iff.1 h.le) hY)).resolve_left fun e => h₁.lt.ne (congrArg Subtype.val e).symm
    exact h₂ ▸ h₁
  · exact fun h => ⟨lt_iff.2 h.lt, fun Z h₁ h₂ => h.2 (lt_iff.1 h₁) (lt_iff.1 h₂)⟩

instance : IsUpperModularLattice (PointDeletion a) where
  covBy_sup_of_inf_covBy {X Y} h := by
    obtain ⟨p, hp, ha, hX, hXY⟩ := exists_atom_of_lt h.lt
    have hY : ¬ p ≤ Y.1 := fun h' => hXY ((isOff_of_isAtom hp ha).le_offPart (le_inf hX h'))
    have h₁ := covBy_iff.1 h
    have h₂ : (X ⊓ Y).1 ⊔ p = X.1 := (h₁.eq_or_eq le_sup_left (sup_le h₁.le hX)).resolve_left
      fun e => hXY (le_sup_right.trans e.le)
    rw [covBy_iff, coe_sup]
    have h₃ : X.1 ⊔ Y.1 = Y.1 ⊔ p := by
      refine le_antisymm (sup_le ?_ le_sup_left) (sup_le le_sup_right (hX.trans le_sup_left))
      rw [← h₂]
      exact sup_le_sup_right (le_iff.1 inf_le_right) p
    exact h₃ ▸ covBy_sup_atom hp hY

end

theorem isAtom_iff : IsAtom X ↔ IsAtom X.1 ∧ X.1 ≠ a := by
  constructor
  · intro h
    obtain ⟨p, hp, hpa, hX, -⟩ := exists_atom_of_lt h.bot_lt
    let Z : PointDeletion a := ⟨p, isOff_of_isAtom hp hpa⟩
    have : Z = X := (h.le_iff.1 (show Z ≤ X from hX)).resolve_left
      fun e => hp.1 (congrArg Subtype.val e)
    exact this ▸ ⟨hp, hpa⟩
  · rintro ⟨h, -⟩
    refine ⟨fun e => h.1 (congrArg Subtype.val e), fun Z hZ => Subtype.ext (h.2 _ (lt_iff.1 hZ))⟩

/-- A point of `L` different from `a`, as a flat of the smaller lattice. -/
def point (p : L) (hp : IsAtom p) (ha : p ≠ a) : PointDeletion a := ⟨p, isOff_of_isAtom hp ha⟩

theorem isAtom_point (hp : IsAtom p) (ha : p ≠ a) : IsAtom (point p hp ha) :=
  ⟨fun e => hp.1 (congrArg Subtype.val e), fun _ hZ => Subtype.ext (hp.2 _ (lt_iff.1 hZ))⟩

instance : IsAtomistic (PointDeletion a) where
  isLUB_atoms X := ⟨{P | IsAtom P ∧ P ≤ X}, ⟨fun _ h => h.2, fun Y hY => X.2 Y.1
    fun p hp ha hX => hY (a := point p hp ha) ⟨isAtom_point hp ha, hX⟩⟩, fun _ h => h.1⟩

variable [IsUpperModularLattice L]

/-- **The ranks in the two lattices agree.** -/
theorem rk_eq (X : PointDeletion a) : rk X = rk X.1 := by
  induction X using (wellFounded_lt (α := PointDeletion a)).induction with
  | _ X ih =>
    by_cases hX : X = ⊥
    · subst hX
      simp [rk, coe_bot]
    · obtain ⟨Y, hY⟩ := exists_covBy_of_wellFoundedGT (α := PointDeletion a)
        (not_isMin_iff_ne_bot.2 hX)
      rw [rk_of_covBy hY, rk_of_covBy (covBy_iff.1 hY), ih Y hY.lt]

omit [IsUpperModularLattice L] in
theorem covering_iff :
    Covering X Y ↔ ∀ p, IsAtom p → p ≠ a → p ≤ X.1 ∨ p ≤ Y.1 :=
  ⟨fun h _ hp hpa => h _ (isAtom_point hp hpa),
    fun h P hP => h P.1 (isAtom_iff.1 hP).1 (isAtom_iff.1 hP).2⟩

end PointDeletion

open PointDeletion

/-- The flats above the point `a`. -/
def pointCut (a : L) : Set (PointDeletion a) := {X | a ≤ X.1}

omit [Finite L] in
theorem mem_pointCut {X : PointDeletion a} : X ∈ pointCut a ↔ a ≤ X.1 := Iff.rfl

/-- **The flats above `a` form a modular cut.** -/
theorem isModularCut_pointCut [IsUpperModularLattice L] [IsAtomistic L] (a : L) :
    IsModularCut (pointCut a) where
  isUpperSet _ _ h hX := hX.trans h
  inf_mem {X Y} hX hY h := by
    have h₁ : a ≤ X.1 ⊓ Y.1 := le_inf hX hY
    have h₂ := rk_sup_add_rk_inf_le X.1 Y.1
    simp only [PointDeletion.rk_eq, coe_sup, coe_inf] at h
    have h₃ : offPart a (X.1 ⊓ Y.1) = X.1 ⊓ Y.1 := eq_of_rk_le offPart_le (by omega)
    rwa [mem_pointCut, coe_inf, h₃]

variable [IsUpperModularLattice L]

theorem rk_pointDeletion (X : PointDeletion a) : rk X = rk X.1 := X.rk_eq

theorem rk_top_pointDeletion (h : IsOff a (⊤ : L)) : rk (⊤ : PointDeletion a) = rk (⊤ : L) := by
  rw [rk_pointDeletion, coe_top, h.offPart_eq]

theorem isCoatom_pointDeletion (h : IsOff a (⊤ : L)) {X : PointDeletion a} :
    IsCoatom X ↔ IsCoatom X.1 := by
  rw [isCoatom_iff_rk, isCoatom_iff_rk, rk_top_pointDeletion h, rk_pointDeletion]

omit [IsUpperModularLattice L] in
/-- If `⊤` is not a join of points different from `a`, all copoints off `a` agree. -/
theorem eq_of_not_isOff_top [IsAtomistic L] (h : ¬ IsOff a (⊤ : L)) {x y : L} (hx : IsCoatom x)
    (hy : IsCoatom y) (hax : ¬ a ≤ x) (hay : ¬ a ≤ y) : x = y := by
  have key : ∀ {x : L}, IsCoatom x → ¬ a ≤ x → x = offPart a ⊤ := fun hx hax =>
    (hx.le_iff.1 ((isOff_of_not_le hax).le_offPart le_top)).elim
      (fun e => absurd (e ▸ isOff_offPart) h) Eq.symm
  rw [key hx hax, key hy hay]

end TopComb.TutteHomotopy
