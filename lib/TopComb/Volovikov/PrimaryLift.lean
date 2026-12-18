module

public import Mathlib.CategoryTheory.Abelian.Projective.Resolution

import TauCeti.Algebra.Homology.Single.Cokernel

public section

/-!
# Correcting a comparison map at one homology degree

A projective complex lifts into an augmented complex through the first degree
where exactness may fail. A correction by a cycle in that degree makes the
next square commute without changing the earlier squares.
-/

noncomputable section

open CategoryTheory Limits

namespace TopComb.Volovikov

variable {A : Type*} [Category A] [Abelian A]
variable {P C : ChainComplex A ℕ}

private theorem exactAt_nextSquare (C : ChainComplex A ℕ) (i : ℕ)
    (h : C.ExactAt (i + 1)) :
    (ShortComplex.mk _ _ (C.d_comp_d (i + 2) (i + 1) i)).Exact :=
  (C.exactAt_iff' (i + 2) (i + 1) i
    ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (i + 2) (i + 1) from rfl))
    ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (i + 1) i from rfl))).mp h

-- Keeping the adjacent components in the same record makes their overlap
-- definitional during the recursion.
private structure LiftSquare (P C : ChainComplex A ℕ)
    (V : ∀ i, (P.X i ⟶ C.X i) → Prop) (J : ℕ → Prop) (i : ℕ) where
  first : P.X i ⟶ C.X i
  second : P.X (i + 1) ⟶ C.X (i + 1)
  first_valid : V i first
  second_valid : V (i + 1) second
  comm : J i → second ≫ C.d (i + 1) i = P.d (i + 1) i ≫ first

private def LiftSquare.next {V : ∀ i, (P.X i ⟶ C.X i) → Prop} {J : ℕ → Prop} {i : ℕ}
    (s : LiftSquare P C V J i)
    (t : { f : P.X (i + 2) ⟶ C.X (i + 2) // V (i + 2) f ∧
      (J (i + 1) → f ≫ C.d (i + 2) (i + 1) = P.d (i + 2) (i + 1) ≫ s.second) }) :
    LiftSquare P C V J (i + 1) :=
  ⟨s.second, t.val, s.second_valid, t.property.1, t.property.2⟩

/-- For an intermediate augmentation inducing an isomorphism on zeroth homology,
a projective augmented complex lifts through degree `n` whenever the intermediate
complex is exact in positive degrees below `n`. -/
theorem exists_partial_chainLift_at {U : A} (n : ℕ)
    [∀ i, Projective (P.X i)]
    (πP : P ⟶ (ChainComplex.single₀ A).obj U)
    (πC : C ⟶ (ChainComplex.single₀ A).obj U)
    [QuasiIsoAt πC 0]
    (hC : ∀ i, 0 < i → i < n → C.ExactAt i) :
    ∃ s : ∀ i, P.X i ⟶ C.X i, s 0 ≫ πC.f 0 = πP.f 0 ∧
      ∀ i, i < n → s (i + 1) ≫ C.d (i + 1) i = P.d (i + 1) i ≫ s i := by
  let S := ShortComplex.mk (C.d 1 0) (πC.f 0) ((ChainComplex.toSingle₀Equiv C U) πC).property
  have h := (ShortComplex.exact_and_epi_g_iff_g_is_cokernel S).mpr
    ⟨C.isColimitCokernelCoforkOfQuasiIsoAt πC⟩
  let : Epi (πC.f 0) := h.2
  let f₀ := Projective.factorThru (πP.f 0) (πC.f 0)
  have hf₀ : f₀ ≫ πC.f 0 = πP.f 0 := Projective.factorThru_comp _ _
  have hz : (P.d 1 0 ≫ f₀) ≫ πC.f 0 = 0 := by
    rw [Category.assoc, hf₀]
    exact ((ChainComplex.toSingle₀Equiv P U) πP).property
  let f₁ := h.1.liftFromProjective (P.d 1 0 ≫ f₀) (show _ ≫ S.g = 0 from hz)
  have hf₁ : f₁ ≫ C.d 1 0 = P.d 1 0 ≫ f₀ := h.1.liftFromProjective_comp _ _
  let J (i : ℕ) := i < n
  let initial : LiftSquare P C (fun _ _ => True) J 0 :=
    ⟨f₀, f₁, trivial, trivial, fun _ => hf₁⟩
  let step (i : ℕ) (s : LiftSquare P C (fun _ _ => True) J i) :
      LiftSquare P C (fun _ _ => True) J (i + 1) := by
    refine s.next ?_
    by_cases hi : i + 1 < n
    · let hS := exactAt_nextSquare C i (hC (i + 1) (by omega) hi)
      let a := P.d (i + 2) (i + 1) ≫ s.second
      have ha : a ≫ C.d (i + 1) i = 0 := by
        dsimp only [a]
        rw [Category.assoc, s.comm (show i < n by omega), ← Category.assoc, P.d_comp_d, zero_comp]
      exact ⟨hS.liftFromProjective a ha, trivial, fun _ => hS.liftFromProjective_comp a ha⟩
    · exact ⟨0, trivial, fun h => (hi h).elim⟩
  let squares (i : ℕ) : LiftSquare P C (fun _ _ => True) J i :=
    Nat.rec initial step i
  exact ⟨fun i => (squares i).first, hf₀, fun i hi => (squares i).comm hi⟩

/-- A cycle correction that removes the primary obstruction extends an
augmentation-preserving partial lift to a chain map. -/
theorem exists_chainLift_of_primary_correction {U : A} (n : ℕ) (hn : 0 < n)
    [∀ i, Projective (P.X i)]
    (πP : P ⟶ (ChainComplex.single₀ A).obj U)
    (πC : C ⟶ (ChainComplex.single₀ A).obj U)
    (s : ∀ i, P.X i ⟶ C.X i) (hs₀ : s 0 ≫ πC.f 0 = πP.f 0)
    (hs : ∀ i, i < n → s (i + 1) ≫ C.d (i + 1) i = P.d (i + 1) i ≫ s i)
    (hC : ∀ i, n < i → C.ExactAt i)
    (b : P.X n ⟶ C.cycles n) (t : P.X (n + 1) ⟶ C.X (n + 1))
    (hb : P.d (n + 1) n ≫ s n =
      (P.d (n + 1) n ≫ b ≫ C.iCycles n) + (t ≫ C.d (n + 1) n)) :
    ∃ f : P ⟶ C, f ≫ πC = πP := by
  let r (i : ℕ) : P.X i ⟶ C.X i :=
    if h : i = n then h.symm ▸ (s n - b ≫ C.iCycles n)
    else if h' : i = n + 1 then h'.symm ▸ t
    else s i
  have hr_n : r n = s n - b ≫ C.iCycles n := by simp [r]
  have hr_succ : r (n + 1) = t := by simp [r]
  have hr_agree (i : ℕ) (hi : i < n) : r i = s i := by
    simp [r, ne_of_lt hi, show i ≠ n + 1 by omega]
  have hr (i : ℕ) (hi : i ≤ n) : r (i + 1) ≫ C.d (i + 1) i = P.d (i + 1) i ≫ r i := by
    by_cases hin : i = n
    · subst i
      rw [hr_succ, hr_n, Preadditive.comp_sub, hb]
      abel
    · have hil := Nat.lt_of_le_of_ne hi hin
      rw [hr_agree i hil]
      by_cases hsucc : i + 1 = n
      · have hcomm := hs i hil
        rw [hsucc, hr_n, Preadditive.sub_comp, Category.assoc, C.iCycles_d, comp_zero, sub_zero]
        rw [hsucc] at hcomm
        exact hcomm
      · rw [hr_agree (i + 1) (by omega)]
        exact hs i hil
  let V (i : ℕ) (u : P.X i ⟶ C.X i) := i ≤ n + 1 → u = r i
  let initial : LiftSquare P C V (fun _ => True) 0 :=
    ⟨r 0, r 1, fun _ => rfl, fun _ => rfl, fun _ => hr 0 (Nat.zero_le n)⟩
  let step (i : ℕ) (p : LiftSquare P C V (fun _ => True) i) :
      LiftSquare P C V (fun _ => True) (i + 1) := by
    refine p.next ?_
    by_cases hi : i + 1 ≤ n
    · refine ⟨r (i + 2), fun _ => rfl, fun _ => ?_⟩
      rw [p.second_valid (show i + 1 ≤ n + 1 by omega)]
      exact hr (i + 1) hi
    · let hS := exactAt_nextSquare C i (hC (i + 1) (by omega))
      let a := P.d (i + 2) (i + 1) ≫ p.second
      have ha : a ≫ C.d (i + 1) i = 0 := by
        dsimp only [a]
        rw [Category.assoc, p.comm trivial, ← Category.assoc, P.d_comp_d, zero_comp]
      refine ⟨hS.liftFromProjective a ha, fun h => ?_, fun _ => hS.liftFromProjective_comp a ha⟩
      exact (hi (by omega)).elim
  let squares (i : ℕ) : LiftSquare P C V (fun _ => True) i :=
    Nat.rec initial step i
  let f : P ⟶ C :=
    { f := fun i => (squares i).first
      comm' := by
        rintro _ i (rfl : i + 1 = _)
        exact (squares i).comm trivial }
  refine ⟨f, (ChainComplex.toSingle₀Equiv P U).injective (Subtype.ext ?_)⟩
  simp only [ChainComplex.toSingle₀Equiv_apply_coe, HomologicalComplex.comp_f]
  change r 0 ≫ πC.f 0 = πP.f 0
  rw [hr_agree 0 hn, hs₀]

end TopComb.Volovikov
