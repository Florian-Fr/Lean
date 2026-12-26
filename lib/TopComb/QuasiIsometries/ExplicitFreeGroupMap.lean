module

public import TopComb.QuasiIsometries.FreeGroups

/-!
# An explicit quasi-isometry from the free group of rank 2 onto the free group of rank 3

Let `a`, `b` be the generators of the free group `F₂` and `x`, `y`, `z` those of `F₃`. The
homomorphism `F₃ → F₂` with `x ↦ a`, `y ↦ b * b`, `z ↦ b * a * b⁻¹` is injective, and its image is
the subgroup of index `2` of the elements in which `b` has an even total exponent.

A map `F₂ → F₃` in the other direction is given by a machine with two states. It reads a word in `a`
and `b` and writes a word in `x`, `y`, `z`:

* in the first state, `a` writes `x`, and `b` writes nothing and changes the state;
* in the second state, `a` writes `z`, and `b` writes `y` and changes the state.

For an element of `F₂` the reading starts in the first state, and the state at the end is forgotten.
The map is onto, it is a left inverse of the homomorphism, and it is a quasi-isometry (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 8.3.16). The machine describes
the covering of a bouquet of two circles by a chain of three circles in Example 8.3.15.

## Main results

* `freeGroupThreeToTwo`, `freeGroupTwoToThree`
* `freeGroupTwoToThree_freeGroupThreeToTwo`, `freeGroupThreeToTwo_injective`
* `exists_isQuasiIsometry_freeGroupTwoToThree`
-/

@[expose] public section

open Set Metric Group

namespace TopComb.QuasiIsometries

/-- The homomorphism from the free group of rank `3` to the free group of rank `2` that maps the
generators to `a`, `b * b` and `b * a * b⁻¹`. -/
def freeGroupThreeToTwo : FreeGroup (Fin 3) →* FreeGroup (Fin 2) :=
  FreeGroup.lift ![.of 0, .of 1 * .of 1, .of 1 * .of 0 * (.of 1)⁻¹]

/-- The effect of reading the generator `a`: the output is multiplied by `x` in the first state and
by `z` in the second state. The second component is the state. -/
def readFirst : Equiv.Perm (FreeGroup (Fin 3) × Bool) where
  toFun p := (p.1 * bif p.2 then .of 2 else .of 0, p.2)
  invFun p := (p.1 * (bif p.2 then .of 2 else .of 0)⁻¹, p.2)
  left_inv := by rintro ⟨w, _ | _⟩ <;> simp
  right_inv := by rintro ⟨w, _ | _⟩ <;> simp

/-- The effect of reading the generator `b`: the state changes, and in the second state the output
is multiplied by `y`. -/
def readSecond : Equiv.Perm (FreeGroup (Fin 3) × Bool) where
  toFun p := (p.1 * bif p.2 then .of 1 else 1, !p.2)
  invFun p := (p.1 * (bif p.2 then 1 else .of 1)⁻¹, !p.2)
  left_inv := by rintro ⟨w, _ | _⟩ <;> simp
  right_inv := by rintro ⟨w, _ | _⟩ <;> simp

/-- The action of the free group of rank `2` on pairs of an output and a state, for which `g⁻¹` acts
by reading `g`. -/
def readHom : FreeGroup (Fin 2) →* Equiv.Perm (FreeGroup (Fin 3) × Bool) :=
  FreeGroup.lift ![readFirst⁻¹, readSecond⁻¹]

/-- The map from the free group of rank `2` onto the free group of rank `3` given by the output of
the machine with two states. -/
def freeGroupTwoToThree (g : FreeGroup (Fin 2)) : FreeGroup (Fin 3) := (readHom g⁻¹ (1, false)).1

private theorem readHom_inv_mul (g h : FreeGroup (Fin 2)) (p : FreeGroup (Fin 3) × Bool) :
    readHom (g * h)⁻¹ p = readHom h⁻¹ (readHom g⁻¹ p) := by
  rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply]

private theorem readHom_inv_of_zero : readHom (.of 0)⁻¹ = readFirst := by simp [readHom]

private theorem readHom_inv_of_one : readHom (.of 1)⁻¹ = readSecond := by simp [readHom]

/-- Reading the image of `w` in the first state writes `w`. -/
private theorem readHom_freeGroupThreeToTwo (w v : FreeGroup (Fin 3)) :
    readHom (freeGroupThreeToTwo w)⁻¹ (v, false) = (v * w, false) := by
  induction w using FreeGroup.induction_on generalizing v with
  | one => simp
  | of i =>
    fin_cases i
    · simp [freeGroupThreeToTwo, readHom_inv_of_zero, readFirst]
    · have h : freeGroupThreeToTwo (.of 1) = .of 1 * .of 1 := by simp [freeGroupThreeToTwo]
      change readHom (freeGroupThreeToTwo (.of 1))⁻¹ (v, false) = (v * .of 1, false)
      rw [h, readHom_inv_mul, readHom_inv_of_one]
      simp [readSecond]
    · have h : freeGroupThreeToTwo (.of 2) = .of 1 * .of 0 * (.of 1)⁻¹ := by
        simp [freeGroupThreeToTwo]
      change readHom (freeGroupThreeToTwo (.of 2))⁻¹ (v, false) = (v * .of 2, false)
      rw [h, readHom_inv_mul, readHom_inv_mul, readHom_inv_of_zero, map_inv _ (FreeGroup.of 1)⁻¹,
        readHom_inv_of_one, Equiv.Perm.inv_eq_iff_eq]
      simp [readFirst, readSecond]
  | inv_of i ih =>
    rw [map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, ih, inv_mul_cancel_right]
  | mul x y hx hy => rw [map_mul, readHom_inv_mul, hx, hy, mul_assoc]

/-- The element of the free group of rank `2` with a given output and final state. -/
private def ofRead (p : FreeGroup (Fin 3) × Bool) : FreeGroup (Fin 2) :=
  freeGroupThreeToTwo p.1 * bif p.2 then .of 1 else 1

private theorem ofRead_readFirst (p : FreeGroup (Fin 3) × Bool) :
    ofRead (readFirst p) = ofRead p * .of 0 := by
  obtain ⟨w, _ | _⟩ := p <;> simp [ofRead, readFirst, freeGroupThreeToTwo, mul_assoc]

private theorem ofRead_readSecond (p : FreeGroup (Fin 3) × Bool) :
    ofRead (readSecond p) = ofRead p * .of 1 := by
  obtain ⟨w, _ | _⟩ := p <;> simp [ofRead, readSecond, freeGroupThreeToTwo, mul_assoc]

private theorem ofRead_readHom (g : FreeGroup (Fin 2)) (p : FreeGroup (Fin 3) × Bool) :
    ofRead (readHom g⁻¹ p) = ofRead p * g := by
  have h1 (i : Fin 2) (p : FreeGroup (Fin 3) × Bool) :
      ofRead (readHom (.of i)⁻¹ p) = ofRead p * .of i := by
    fin_cases i
    · exact readHom_inv_of_zero ▸ ofRead_readFirst p
    · exact readHom_inv_of_one ▸ ofRead_readSecond p
  induction g using FreeGroup.induction_on generalizing p with
  | one => simp
  | of i => exact h1 i p
  | inv_of i ih =>
    have h2 := h1 i (readHom (.of i) p)
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply] at h2
    rw [inv_inv, h2, mul_inv_cancel_right]
  | mul x y hx hy => rw [readHom_inv_mul, hy, hx, mul_assoc]

@[simp]
theorem freeGroupTwoToThree_freeGroupThreeToTwo (w : FreeGroup (Fin 3)) :
    freeGroupTwoToThree (freeGroupThreeToTwo w) = w := by
  rw [freeGroupTwoToThree, readHom_freeGroupThreeToTwo, one_mul]

theorem freeGroupThreeToTwo_injective : Function.Injective freeGroupThreeToTwo :=
  Function.LeftInverse.injective freeGroupTwoToThree_freeGroupThreeToTwo

theorem freeGroupTwoToThree_surjective : Function.Surjective freeGroupTwoToThree :=
  Function.RightInverse.surjective freeGroupTwoToThree_freeGroupThreeToTwo

/-- An element of the free group of rank `2` is the image of its output, or this image times `b`. -/
theorem freeGroupThreeToTwo_freeGroupTwoToThree (g : FreeGroup (Fin 2)) :
    freeGroupThreeToTwo (freeGroupTwoToThree g) = g ∨
      freeGroupThreeToTwo (freeGroupTwoToThree g) * .of 1 = g := by
  have h := ofRead_readHom g (1, false)
  rw [show ofRead (1, false) = 1 by simp [ofRead], one_mul] at h
  rw [freeGroupTwoToThree]
  generalize readHom g⁻¹ (1, false) = p at h
  obtain ⟨w, _ | _⟩ := p
  · exact Or.inl (by simpa [ofRead] using h)
  · exact Or.inr (by simpa [ofRead] using h)

private instance : freeGroupThreeToTwo.range.FiniteIndex := by
  have h : Function.Surjective fun i : Bool ↦
      ((bif i then (.of 1)⁻¹ else 1 : FreeGroup (Fin 2)) :
        FreeGroup (Fin 2) ⧸ freeGroupThreeToTwo.range) := by
    intro q
    induction q using QuotientGroup.induction_on with | H g => ?_
    rcases freeGroupThreeToTwo_freeGroupTwoToThree g⁻¹ with h | h
    · exact ⟨false, QuotientGroup.eq.2 (by
        simpa using freeGroupThreeToTwo.range.inv_mem ⟨_, h⟩)⟩
    · refine ⟨true, QuotientGroup.eq.2 ?_⟩
      have h1 := freeGroupThreeToTwo.range.inv_mem ⟨_, eq_mul_inv_of_mul_eq h⟩
      simpa using h1
  have := Finite.of_surjective _ h
  exact Subgroup.finiteIndex_of_finite_quotient

/-- **The explicit map from the free group of rank `2` onto the free group of rank `3` is a
quasi-isometry** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Exercise 8.3.16). -/
theorem exists_isQuasiIsometry_freeGroupTwoToThree {S : Set (FreeGroup (Fin 2))}
    {T : Set (FreeGroup (Fin 3))} (hS : S.Finite) (hT : T.Finite) [Fact (Subgroup.closure S = ⊤)]
    [Fact (Subgroup.closure T = ⊤)] :
    ∃ L C : ℝ, IsQuasiIsometry L C
      (fun g : WithWordDist S ↦ WithWordDist.ofGroup (A := T) (freeGroupTwoToThree g.toGroup)) := by
  have : Finite freeGroupThreeToTwo.ker := by
    rw [(MonoidHom.ker_eq_bot_iff _).2 freeGroupThreeToTwo_injective]; infer_instance
  obtain ⟨L, C, h⟩ := exists_isQuasiIsometry_monoidHom freeGroupThreeToTwo hT hS
  let f (g : WithWordDist S) : WithWordDist T := .ofGroup (freeGroupTwoToThree g.toGroup)
  let φ (w : WithWordDist T) : WithWordDist S := .ofGroup (freeGroupThreeToTwo w.toGroup)
  let D : ℝ := wordLength S (.of 1)
  have hL := h.1.pos
  have h1 (g : WithWordDist S) : dist (φ (f g)) g ≤ D := by
    rw [dist_withWordDist, wordDist_def]
    change (wordLength S ((freeGroupThreeToTwo (freeGroupTwoToThree g.toGroup))⁻¹ * g.toGroup) : ℝ)
      ≤ wordLength S (.of 1)
    rcases freeGroupThreeToTwo_freeGroupTwoToThree g.toGroup with h | h
    · rw [h, inv_mul_cancel, wordLength_one]
      simp
    · rw [inv_mul_eq_iff_eq_mul.2 h.symm]
  have h2 (w : WithWordDist T) : f (φ w) = w :=
    WithWordDist.ext (freeGroupTwoToThree_freeGroupThreeToTwo w.toGroup)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hC := h.1.nonneg
  have hφ (w w' : WithWordDist T) : dist (φ w) (φ w') ≤ L * dist w w' + C := h.1.dist_le w w'
  have hφ' (w w' : WithWordDist T) : L⁻¹ * dist w w' - C ≤ dist (φ w) (φ w') := h.1.le_dist w w'
  refine ⟨_, _, isQuasiIsometry_of_coarse_inverse (f := f) (g := φ) (a := L)
    (b := L * (2 * D + C) + C)
    (c := D) (fun g g' ↦ ?_) (fun w w' ↦ (hφ w w').trans ?_) h1
    fun w ↦ (dist_le_zero.2 (h2 w)).trans hD⟩
  · have h3 := dist_triangle4 (φ (f g)) g g' (φ (f g'))
    rw [dist_comm g'] at h3
    have h4 : L⁻¹ * dist (f g) (f g') ≤ dist g g' + (2 * D + C) := by
      linarith [hφ' (f g) (f g'), h1 g, h1 g']
    rw [inv_mul_le_iff₀ hL, mul_add] at h4
    linarith
  · have : 0 ≤ L * (2 * D + C) := by positivity
    linarith

end TopComb.QuasiIsometries
