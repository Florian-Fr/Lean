module

public import NeuralCodes.Rabin

/-!
# Simultaneous permutation action of the gluing words

Each gluing word acts as the corresponding free generator on a common copy of
the free group. Conjugation by the shift sends that copy to a separate integer
slot for each word. An extra slot outside the integers handles the conjugate
of the shift itself. The original group acts faithfully on a separate coordinate.
-/

@[expose] public section

noncomputable section

namespace NeuralCodes.Rabin

open Equiv

private abbrev Space (A G : Type) := Option ℤ × G × FreeGroup (L A)

variable {A G : Type} [Group G]

private def base (G : Type) [Group G] (x : FreeGroup (L A)) : Space A G :=
  (some 0, 1, x)

private def regular (A : Type) : G →* Perm (Space A G) where
  toFun t := prodCongr (Equiv.refl _) (prodCongr (Equiv.mulLeft t) (Equiv.refl _))
  map_one' := by
    ext ⟨k, y, x⟩
    all_goals simp
  map_mul' s t := by
    ext ⟨k, y, x⟩
    all_goals simp [mul_assoc]

private theorem regular_apply (t y : G) (k : Option ℤ) (x : FreeGroup (L A)) :
    regular A t (k, y, x) = (k, t * y, x) := rfl

private theorem regular_inj (A : Type) : Function.Injective (regular (G := G) A) := by
  intro u v he
  have h := congrArg (fun e : Perm (Space A G) => (e (none, 1, 1)).2.1) he
  simpa only [regular_apply, mul_one] using h

private def shift : Perm (Space A G) :=
  prodShear (optionCongr (Equiv.addRight (1 : ℤ))) fun k =>
    match k with
    | none => prodCongr (Equiv.refl _) (Equiv.mulLeft (FreeGroup.of (false, none)))
    | some _ => Equiv.refl _

private theorem shift_pow (n : ℕ) (x : FreeGroup (L A)) :
    (shift ^ n) (base G x) = (some (n : ℤ), 1, x) := by
  induction n with
  | zero => simp [base]
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih, Int.natCast_succ]
    rfl

variable (d : L A → ℕ) (g : A → G) (w : G)

private def slot (l : L A) : ℤ := d l

private theorem slot_inj (hd : Function.Injective d) : Function.Injective (slot d) := by
  intro l l' h
  apply hd
  exact_mod_cast (show (d l : ℤ) = d l' from h)

/-- At a commutator slot the free letter acts only over the coordinate `w`.
The remaining slots compensate for the original generator when necessary. -/
private def localAct (l : L A) : Perm (G × FreeGroup (L A)) := by
  classical
  exact match l with
  | (true, _) => prodShear (Equiv.refl _) fun y =>
    if y = w then Equiv.mulLeft (FreeGroup.of l) else Equiv.refl _
  | (false, none) => Equiv.refl _
  | (false, some none) => prodCongr (Equiv.refl _) (Equiv.mulLeft (FreeGroup.of l))
  | (false, some (some i)) => prodCongr (Equiv.mulLeft (g i)⁻¹) (Equiv.mulLeft (FreeGroup.of l))

private def switch : Perm (Space A G) :=
  prodShear (swap none (some (slot d (false, none)))) fun k =>
    match k with
    | none => Equiv.refl _
    | some z => Function.extend (slot d) (localAct g w) (fun _ => Equiv.refl _) z

private theorem switch_at (hd : Function.Injective d) (l : L A) (h : l ≠ (false, none))
    (y : G) (x : FreeGroup (L A)) :
    switch d g w (some (slot d l), y, x) = (some (slot d l), localAct g w l (y, x)) := by
  have hs : some (slot d l) ≠ some (slot d (false, none)) :=
    fun e => h (slot_inj d hd (Option.some.inj e))
  simp only [switch, prodShear_apply, swap_apply_of_ne_of_ne (by simp : some (slot d l) ≠ none) hs,
    (slot_inj d hd).extend_apply]

private theorem switch_special (hd : Function.Injective d) (y : G) (x : FreeGroup (L A)) :
    switch d g w (some (slot d (false, none)), y, x) = (none, y, x) := by
  simp only [switch, prodShear_apply, swap_apply_right, (slot_inj d hd).extend_apply]
  rfl

private def generators : B A → Perm (Space A G)
  | none => shift
  | some none => switch d g w
  | some (some i) => regular A (g i)

private theorem body_at (hd : Function.Injective d) (hw : w ≠ 1) (l : L A)
    (x : FreeGroup (L A)) :
    body (generators d g w) (regular A w) l (some (slot d l), 1, x) =
      (some (slot d l), 1, FreeGroup.of l * x) := by
  classical
  rcases l with ⟨_ | _, k⟩
  · rcases k with _ | (_ | i)
    · simp only [body, generators, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_eq,
        switch_special d g w hd]
      rfl
    · simp only [body, generators]
      rw [switch_at d g w hd _ (by simp)]
      rfl
    · simp only [body, generators, Perm.mul_apply]
      rw [switch_at d g w hd _ (by simp)]
      simp [localAct, regular_apply]
  · let a := some (slot d (true, k))
    have hb (y : G) : switch d g w (a, y, x) =
        (a, y, if y = w then FreeGroup.of (true, k) * x else x) := by
      rw [show a = some (slot d (true, k)) from rfl, switch_at d g w hd _ (by simp)]
      by_cases hy : y = w <;> simp [localAct, hy]
    have hi : (switch d g w)⁻¹ (a, 1, x) = (a, 1, x) := by
      rw [Perm.inv_def, Equiv.symm_apply_eq, hb, ite_eq_right hw.symm]
    simp only [body, generators, Perm.mul_apply]
    rw [hi, regular_apply, mul_one, hb, ite_eq_left rfl, Perm.inv_def, Equiv.symm_apply_eq,
      regular_apply, mul_one]

/-- The original group embeds in a permutation group where the gluing words
generate a copy of the free group on their labels. -/
theorem action (d : L A → ℕ) (hd : Function.Injective d) (g : A → G) (w : G) (hw : w ≠ 1) :
    ∃ (Y : Type) (v : B A → Perm Y) (ρ : G →* Perm Y) (j : FreeGroup (L A) → Y),
      Function.Injective ρ ∧ Function.Injective j ∧ (∀ i, original v i = ρ (g i)) ∧
        ∀ l x, glue d v (ρ w) l (j x) = j (FreeGroup.of l * x) := by
  refine ⟨Space A G, generators d g w, regular A, base G, regular_inj A, ?_,
    fun _ => rfl, ?_⟩
  · intro x y h
    exact congrArg (fun b => b.2.2) h
  intro l x
  rw [glue, Perm.mul_apply, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_eq]
  change body (generators d g w) (regular A w) l ((shift ^ d l) (base G x)) =
    (shift ^ d l) (base G (FreeGroup.of l * x))
  rw [shift_pow, shift_pow]
  exact body_at d g w hd hw l x

end NeuralCodes.Rabin
