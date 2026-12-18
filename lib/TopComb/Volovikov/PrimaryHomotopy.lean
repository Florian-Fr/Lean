module

public import Mathlib.Algebra.Homology.QuasiIso

import TauCeti.Algebra.Homology.Single.Cokernel

public section

/-!
# Factoring the first obstruction to an augmented comparison

A partial comparison in one direction and a comparison in the other give an
endomorphism of the intermediate complex through the comparison degree. Exactness
below that degree makes the endomorphism homotopic to the identity there. The
remaining difference factors through cycles and gives a boundary factorization
after passing to homology.
-/

noncomputable section

open CategoryTheory Limits

namespace TopComb.Volovikov

variable {A : Type*} [Category A] [Abelian A]
variable {P C : ChainComplex A ℕ}

/-- Pulling the first obstruction to a partial comparison back along an
augmentation-preserving chain map gives a map factoring through the differential
of the intermediate complex. -/
theorem exists_primaryHomotopy_factorization {U : A} [∀ i, Projective (C.X i)]
    (πP : P ⟶ (ChainComplex.single₀ A).obj U) (πC : C ⟶ (ChainComplex.single₀ A).obj U)
    [QuasiIsoAt πC 0] (n : ℕ) (hn : 0 < n)
    (hC : ∀ i, 0 < i → i < n → C.ExactAt i)
    (s : ∀ i, P.X i ⟶ C.X i) (hs₀ : s 0 ≫ πC.f 0 = πP.f 0)
    (hs : ∀ i, i < n → s (i + 1) ≫ C.d (i + 1) i = P.d (i + 1) i ≫ s i)
    (r : C ⟶ P) (hr : r ≫ πP = πC)
    (z : P.X (n + 1) ⟶ C.cycles n)
    (hz : z ≫ C.iCycles n = P.d (n + 1) n ≫ s n) :
    ∃ b : C.X n ⟶ C.homology n,
      r.f (n + 1) ≫ z ≫ C.homologyπ n = C.d (n + 1) n ≫ b := by
  let a (i : ℕ) : C.X i ⟶ C.X i := r.f i ≫ s i - 𝟙 _
  have ha (i : ℕ) (hi : i < n) :
      a (i + 1) ≫ C.d (i + 1) i = C.d (i + 1) i ≫ a i := by
    simp only [a, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
      Category.comp_id, Category.assoc, hs i hi]
    rw [← Category.assoc (r.f (i + 1)), r.comm, Category.assoc]
  have hr₀ : r.f 0 ≫ πP.f 0 = πC.f 0 := congrArg (fun f => f.f 0) hr
  have ha₀ : a 0 ≫ πC.f 0 = 0 := by
    simp only [a, Preadditive.sub_comp, Category.id_comp, Category.assoc, hs₀, hr₀, sub_self]
  let S := ShortComplex.mk (C.d 1 0) (πC.f 0)
    ((ChainComplex.toSingle₀Equiv C U) πC).property
  have hS : S.Exact := S.exact_of_g_is_cokernel (C.isColimitCokernelCoforkOfQuasiIsoAt πC)
  let h₀ := hS.liftFromProjective (a 0) ha₀
  have hh₀ : h₀ ≫ C.d 1 0 = a 0 := hS.liftFromProjective_comp _ _
  let remainder (h : ∀ i, C.X i ⟶ C.X (i + 1)) (i : ℕ) : C.X (i + 1) ⟶ C.X (i + 1) :=
    a (i + 1) - C.d (i + 1) i ≫ h i
  have remainder_cycles (h : ∀ i, C.X i ⟶ C.X (i + 1)) (j : ℕ) (hj : j < n)
      (hzero : h 0 ≫ C.d 1 0 = a 0)
      (hsucc : ∀ i, i + 1 ≤ j → h (i + 1) ≫ C.d (i + 2) (i + 1) = remainder h i) :
      remainder h j ≫ C.d (j + 1) j = 0 := by
    simp only [remainder, Preadditive.sub_comp, ha j hj, Category.assoc]
    cases j with
    | zero => rw [hzero, sub_self]
    | succ j =>
        rw [hsucc j le_rfl]
        simp only [remainder, Preadditive.comp_sub]
        rw [← Category.assoc (C.d (j + 2) (j + 1)) (C.d (j + 1) j),
          C.d_comp_d, zero_comp, sub_zero, sub_self]
  have stage (j : ℕ) (hj : j < n) :
      ∃ h : ∀ i, C.X i ⟶ C.X (i + 1),
        h 0 ≫ C.d 1 0 = a 0 ∧
        ∀ i, i + 1 ≤ j → h (i + 1) ≫ C.d (i + 2) (i + 1) = remainder h i := by
    induction j with
    | zero =>
        let h (i : ℕ) : C.X i ⟶ C.X (i + 1) :=
          if hi : i = 0 then hi.symm ▸ h₀ else 0
        refine ⟨h, ?_, fun i hi => (show False by omega).elim⟩
        simpa [h] using hh₀
    | succ j ih =>
        obtain ⟨h, hzero, hsucc⟩ := ih (Nat.lt_of_succ_lt hj)
        have he : (ShortComplex.mk _ _ (C.d_comp_d (j + 2) (j + 1) j)).Exact :=
          (C.exactAt_iff' (j + 2) (j + 1) j
            ((ComplexShape.down ℕ).prev_eq'
              (show (ComplexShape.down ℕ).Rel (j + 2) (j + 1) from rfl))
            ((ComplexShape.down ℕ).next_eq'
              (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl))).mp
            (hC (j + 1) (Nat.succ_pos _) hj)
        have hy := remainder_cycles h j (Nat.lt_of_succ_lt hj) hzero hsucc
        let u := he.liftFromProjective (remainder h j) hy
        have hu : u ≫ C.d (j + 2) (j + 1) = remainder h j := he.liftFromProjective_comp _ _
        let h' (i : ℕ) : C.X i ⟶ C.X (i + 1) :=
          if hi : i = j + 1 then hi.symm ▸ u else h i
        refine ⟨h', ?_, fun i hi => ?_⟩
        · simpa [h'] using hzero
        · by_cases hij : i = j
          · subst i
            simpa [h', remainder, Nat.ne_of_lt (Nat.lt_succ_self j)] using hu
          · have hi' : i + 1 ≤ j := by omega
            have hprev : i ≠ j + 1 := by omega
            have hcur : i + 1 ≠ j + 1 := by omega
            simpa only [h', remainder, dite_eq_right hprev, dite_eq_right hcur] using hsucc i hi'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨h, hzero, hsucc⟩ := stage m (Nat.lt_succ_self _)
  have hv := remainder_cycles h m (Nat.lt_succ_self _) hzero hsucc
  let v := C.liftCycles (remainder h m) m
    ((ComplexShape.down ℕ).next_eq'
      (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl)) hv
  have hi : v ≫ C.iCycles (m + 1) = remainder h m := C.liftCycles_i _ _ _ _
  have hcycles : r.f (m + 2) ≫ z =
      C.toCycles (m + 2) (m + 1) + C.d (m + 2) (m + 1) ≫ v := by
    apply (cancel_mono (C.iCycles (m + 1))).mp
    rw [Category.assoc, hz, ← Category.assoc (r.f (m + 2)), r.comm,
      Category.assoc, Preadditive.add_comp, C.toCycles_i, Category.assoc, hi]
    simp only [remainder, a, Preadditive.comp_sub, Category.comp_id]
    rw [← Category.assoc (C.d (m + 2) (m + 1)) (C.d (m + 1) m),
      C.d_comp_d, zero_comp, sub_zero]
    abel
  refine ⟨v ≫ C.homologyπ (m + 1), ?_⟩
  rw [← Category.assoc, hcycles, Preadditive.add_comp, C.toCycles_comp_homologyπ,
    zero_add, Category.assoc]

end TopComb.Volovikov
