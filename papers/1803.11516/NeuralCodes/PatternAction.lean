module

public import NeuralCodes.PatternMove
public import NeuralCodes.RulePresentation
public import NeuralCodes.RulePropagation

/-!
# A separating permutation representation

Each point carries two bits. A state letter flips the first bit where its pattern
is false. The marker interchanges the two bits just at the distinguished point.
A rule permutes the points, fixing the distinguished point and preserving the
shifted state patterns. Thus failure of any invariant gives a permutation model
in which the corresponding state conjugate does not commute with the marker.
-/

@[expose] public section

namespace NeuralCodes.Counter

open Equiv

namespace Action

variable {Q : Type}

abbrev Space (Q : Type) := Point Q × Bool × Bool

private def lift (e : Perm (Point Q)) : Perm (Space Q) := e.prodCongr (Equiv.refl _)

private theorem lift_apply (e : Perm (Point Q)) (x : Point Q) (b : Bool × Bool) :
    lift e (x, b) = (e x, b) := rfl

private def shift (d : ℤ) : Perm (Space Q) where
  toFun x := (translate d x.1, x.2)
  invFun x := (translate (-d) x.1, x.2)
  left_inv := by rintro ⟨⟨w, x⟩, b⟩; simp [translate]
  right_inv := by rintro ⟨⟨w, x⟩, b⟩; simp [translate]

private theorem shift_pow (n : ℕ) : (shift 1 : Perm (Space Q)) ^ n = shift n := by
  induction n with
  | zero => ext x <;> simp [shift, translate]
  | succ n ih =>
    rw [pow_succ, ih]
    apply Equiv.ext
    rintro ⟨⟨w, x⟩, b⟩
    simp [shift, translate]
    omega

private theorem shift_zpow (d : ℤ) : (shift 1 : Perm (Space Q)) ^ d = shift d := by
  cases d with
  | ofNat n => exact (zpow_natCast _ n).trans (shift_pow n)
  | negSucc n =>
    rw [zpow_negSucc, shift_pow]
    rfl

private def flip (a : Bool) (b : Bool × Bool) : Bool × Bool :=
  (if a then b.1 else !b.1, b.2)

private def state (i : Q) : Perm (Space Q) :=
  have h : Function.Involutive (fun x : Space Q => (x.1, flip (x.1.1.2 i x.1.2) x.2)) := by
    rintro ⟨⟨w, x⟩, a, b⟩
    cases he : w.2 i x <;> simp [flip, he]
  h.toPerm

private theorem lamp_apply (i : Q) (r : ℤ) (x : Point Q) (b : Bool × Bool) :
    lamp (shift 1) (state i) r (x, b) = (x, flip (x.1.2 i (x.2 + r)) b) := by
  rcases x with ⟨w, x⟩
  rw [lamp, shift_zpow]
  change ((w, x + r + -r), flip (w.2 i (x + r)) b) = _
  simp

open scoped Classical in
private noncomputable def mark (p : Point Q) : Perm (Space Q) :=
  have h : Function.Involutive
      (fun x : Space Q => (x.1, if x.1 = p then x.2.swap else x.2)) := by
    rintro ⟨x, b⟩
    by_cases he : x = p <;> simp [he]
  h.toPerm

open scoped Classical in
private theorem mark_apply (p x : Point Q) (b : Bool × Bool) :
    mark p (x, b) = (x, if x = p then b.swap else b) := rfl

private theorem fix_mark (p : Point Q) (e : Perm (Point Q)) (he : e p = p) :
    lift e * mark p = mark p * lift e := by
  apply Equiv.ext
  rintro ⟨x, b⟩
  have h : e x = p ↔ x = p := by rw [← he, e.injective.eq_iff, he]
  simp only [Perm.mul_apply, lift_apply, mark_apply]
  split <;> split <;> simp_all

private theorem commute (i : Q) (r : ℤ) (w : World Q) :
    lamp (shift 1) (state i) r * mark (w, 0) = mark (w, 0) * lamp (shift 1) (state i) r ↔
      w.2 i r = true := by
  constructor
  · intro h
    have he := DFunLike.congr_fun h ((w, 0), false, false)
    cases ha : w.2 i r <;> simp [lamp_apply, mark_apply, flip, ha] at he ⊢
  intro ha
  apply Equiv.ext
  rintro ⟨x, b⟩
  by_cases hx : x = (w, 0)
  · subst x
    simp [mark_apply, lamp_apply, flip, ha, Prod.swap]
  simp [mark_apply, lamp_apply, hx]

variable {E : Type} {R : E → Rule Q} {H : Set Q}

/-- Each invariant is the precise set of marked conjugates in a permutation model. -/
theorem exists_model {P : Q → ℤ → Prop} (hp : Invariant R H P) :
    ∃ M : Model R H (Perm (Space Q)), ∀ i x, Marked M i x ↔ P i x := by
  classical
  let w : World Q := (fun _ => false, fun i x => decide (P i x))
  have h (e : E) (x : ℤ) :
      w.2 (R e).src ((R e).m * x + (R e).r) = w.2 (R e).dst ((R e).n * x + (R e).s) :=
    Bool.eq_iff_iff.mpr (by simpa [w] using hp.2 e x)
  choose u hu hs ht using fun e => move (R e) w (h e)
  refine ⟨⟨shift 1, mark (w, 0), state, fun e => lift (u e), ?_, ?_,
    fun e => fix_mark _ _ (hu e), ?_⟩, ?_⟩
  · intro e
    rw [shift_pow, shift_pow]
    apply Equiv.ext
    rintro ⟨x, b⟩
    exact congrArg (fun y => (y, b)) (hs e x)
  · intro e
    apply Equiv.ext
    rintro ⟨x, b⟩
    simp only [Perm.mul_apply, lift_apply, lamp_apply, ht e x]
  · intro i hi
    have hi' : w.2 i 0 = true := decide_eq_true (hp.1 i hi)
    simpa [lamp] using (commute i 0 w).mpr hi'
  intro i x
  exact (commute i x w).trans decide_eq_true_iff

end Action

/-- Commutation in the presented group is equivalent to membership in every
invariant of the rules. -/
theorem marked_iff {Q E : Type} {R : E → Rule Q} {H : Set Q} {i : Q} {x : ℤ} :
    Marked (standard R H) i x ↔ ∀ P, Invariant R H P → P i x := by
  refine ⟨fun h P hp => ?_, fun h => h _ (standard R H).invariant⟩
  obtain ⟨M, hm⟩ := Action.exists_model hp
  obtain ⟨f, ha, hz, hq⟩ := represent M
  apply (hm i x).mp
  simpa only [Marked, lamp, map_mul, map_inv, map_zpow, ha, hz, hq] using congrArg f h

end NeuralCodes.Counter
