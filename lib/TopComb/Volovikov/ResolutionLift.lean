module

public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import TauCeti.Algebra.Homology.Single.Cokernel

public section

/-!
# Lifting through a partially exact augmented complex

A degreewise projective complex can lift through an augmented complex up to the
first degree where exactness may fail. If that complex maps to an augmented
complex exact beyond the cutoff, the partial comparison extends there.
-/

noncomputable section

open CategoryTheory Limits

namespace TopComb.Volovikov

variable {A : Type*} [Category A] [Abelian A]
variable {P C D : ChainComplex A ℕ}

private structure LiftComponent (P : ChainComplex A ℕ) (g : C ⟶ D) (n i : ℕ) where
  map : P.X i ⟶ D.X i
  lift : i ≤ n + 1 → (P.X i ⟶ C.X i)
  fac : ∀ hi, lift hi ≫ g.f i = map

private def LiftComponent.ofLift {g : C ⟶ D} {n i : ℕ} (f : P.X i ⟶ C.X i) :
    LiftComponent P g n i :=
  ⟨f ≫ g.f i, fun _ => f, fun _ => rfl⟩

private def LiftComponent.ofMap {g : C ⟶ D} {n i : ℕ} (f : P.X i ⟶ D.X i)
    (hi : n + 1 < i) : LiftComponent P g n i :=
  ⟨f, fun h => (not_le_of_gt hi h).elim, fun h => (not_le_of_gt hi h).elim⟩

private structure LiftSquare (P : ChainComplex A ℕ) (g : C ⟶ D) (n i : ℕ) where
  first : LiftComponent P g n i
  second : LiftComponent P g n (i + 1)
  comm : second.map ≫ D.d (i + 1) i = P.d (i + 1) i ≫ first.map
  comm_lift : ∀ hi : i + 1 ≤ n + 1,
    second.lift hi ≫ C.d (i + 1) i = P.d (i + 1) i ≫ first.lift ((Nat.le_succ i).trans hi)

private theorem exactAt_shortComplex (Q : ChainComplex A ℕ) (i : ℕ)
    (h : Q.ExactAt (i + 1)) :
    (ShortComplex.mk _ _ (Q.d_comp_d (i + 2) (i + 1) i)).Exact :=
  (Q.exactAt_iff' (i + 2) (i + 1) i
    ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (i + 2) (i + 1) from rfl))
    ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (i + 1) i from rfl))).mp h

private def LiftSquare.extend {g : C ⟶ D} {n i : ℕ} [∀ j, Projective (P.X j)]
    (s : LiftSquare P g n i) (hC : ∀ j, 0 < j → j ≤ n → C.ExactAt j)
    (hD : ∀ j, n < j → D.ExactAt j) : LiftSquare P g n (i + 1) := by
  let t : { t : LiftComponent P g n (i + 2) //
      t.map ≫ D.d (i + 2) (i + 1) = P.d (i + 2) (i + 1) ≫ s.second.map ∧
      ∀ hi : i + 2 ≤ n + 1, t.lift hi ≫ C.d (i + 2) (i + 1) =
        P.d (i + 2) (i + 1) ≫ s.second.lift ((Nat.le_succ (i + 1)).trans hi) } := by
    by_cases hi : i + 2 ≤ n + 1
    · have hi' : i + 1 ≤ n + 1 := (Nat.le_succ (i + 1)).trans hi
      let hS := exactAt_shortComplex C i (hC (i + 1) (by omega) (by omega))
      let a := P.d (i + 2) (i + 1) ≫ s.second.lift hi'
      have ha : a ≫ C.d (i + 1) i = 0 := by
        dsimp only [a]
        rw [Category.assoc, s.comm_lift hi', ← Category.assoc, P.d_comp_d, zero_comp]
      let f := hS.liftFromProjective a ha
      have hf : f ≫ C.d (i + 2) (i + 1) = a := hS.liftFromProjective_comp a ha
      refine ⟨LiftComponent.ofLift f, ?_, fun _ => hf⟩
      change (f ≫ g.f (i + 2)) ≫ D.d (i + 2) (i + 1) =
        P.d (i + 2) (i + 1) ≫ s.second.map
      rw [Category.assoc, g.comm, ← Category.assoc, hf]
      dsimp only [a]
      rw [Category.assoc, s.second.fac hi']
    · let hS := exactAt_shortComplex D i (hD (i + 1) (by omega))
      let a := P.d (i + 2) (i + 1) ≫ s.second.map
      have ha : a ≫ D.d (i + 1) i = 0 := by
        dsimp only [a]
        rw [Category.assoc, s.comm, ← Category.assoc, P.d_comp_d, zero_comp]
      let f := hS.liftFromProjective a ha
      exact ⟨LiftComponent.ofMap f (by omega), hS.liftFromProjective_comp a ha,
        fun h => (hi h).elim⟩
  exact ⟨s.second, t.val, t.property.1, t.property.2⟩

/-- An augmentation-preserving map from a partially exact complex to a complex
exact beyond the cutoff gives a comparison from every augmented degreewise
projective complex. -/
theorem exists_chainMap_comp_eq_of_projective_of_truncated_exact {U : A} (n : ℕ)
    [∀ i, Projective (P.X i)]
    (πP : P ⟶ (ChainComplex.single₀ A).obj U)
    (πC : C ⟶ (ChainComplex.single₀ A).obj U)
    (πD : D ⟶ (ChainComplex.single₀ A).obj U)
    [Epi (πC.f 0)] (g : C ⟶ D) (hg : g ≫ πD = πC)
    (h₀ : (ShortComplex.mk (C.d 1 0) (πC.f 0) ((ChainComplex.toSingle₀Equiv C U) πC).property).Exact)
    (hC : ∀ i, 0 < i → i ≤ n → C.ExactAt i) (hD : ∀ i, n < i → D.ExactAt i) :
    ∃ f : P ⟶ D, f ≫ πD = πP := by
  let f₀ := Projective.factorThru (πP.f 0) (πC.f 0)
  have hf₀ : f₀ ≫ πC.f 0 = πP.f 0 := Projective.factorThru_comp _ _
  have hz : (P.d 1 0 ≫ f₀) ≫ πC.f 0 = 0 := by
    rw [Category.assoc, hf₀]
    exact ((ChainComplex.toSingle₀Equiv P U) πP).property
  let f₁ := h₀.liftFromProjective (P.d 1 0 ≫ f₀) hz
  have hf₁ : f₁ ≫ C.d 1 0 = P.d 1 0 ≫ f₀ := h₀.liftFromProjective_comp _ _
  let initial : LiftSquare P g n 0 :=
    { first := LiftComponent.ofLift f₀
      second := LiftComponent.ofLift f₁
      comm := by
        change (f₁ ≫ g.f 1) ≫ D.d 1 0 = P.d 1 0 ≫ f₀ ≫ g.f 0
        rw [Category.assoc, g.comm, ← Category.assoc, hf₁, Category.assoc]
      comm_lift := fun _ => hf₁ }
  let squares (i : ℕ) : LiftSquare P g n i :=
    Nat.rec initial (fun _ s => s.extend hC hD) i
  let f : P ⟶ D :=
    { f := fun i => (squares i).first.map
      comm' := by
        rintro _ i (rfl : i + 1 = _)
        exact (squares i).comm }
  refine ⟨f, (ChainComplex.toSingle₀Equiv P U).injective (Subtype.ext ?_)⟩
  simp only [ChainComplex.toSingle₀Equiv_apply_coe, HomologicalComplex.comp_f]
  change (f₀ ≫ g.f 0) ≫ πD.f 0 = πP.f 0
  have hg₀ : g.f 0 ≫ πD.f 0 = πC.f 0 :=
    congrArg (fun h : C ⟶ (ChainComplex.single₀ A).obj U => h.f 0) hg
  rw [Category.assoc, hg₀, hf₀]


/-- The truncated comparison applies when the intermediate augmentation
induces an isomorphism on zeroth homology. -/
theorem exists_chainMap_comp_eq_of_projective_of_truncated_quasiIso {U : A} (n : ℕ)
    [∀ i, Projective (P.X i)]
    (πP : P ⟶ (ChainComplex.single₀ A).obj U)
    (πC : C ⟶ (ChainComplex.single₀ A).obj U)
    (πD : D ⟶ (ChainComplex.single₀ A).obj U)
    [QuasiIsoAt πC 0] (g : C ⟶ D) (hg : g ≫ πD = πC)
    (hC : ∀ i, 0 < i → i ≤ n → C.ExactAt i) (hD : ∀ i, n < i → D.ExactAt i) :
    ∃ f : P ⟶ D, f ≫ πD = πP := by
  let S := ShortComplex.mk (C.d 1 0) (πC.f 0) ((ChainComplex.toSingle₀Equiv C U) πC).property
  have h := (ShortComplex.exact_and_epi_g_iff_g_is_cokernel S).mpr
    ⟨C.isColimitCokernelCoforkOfQuasiIsoAt πC⟩
  let : Epi (πC.f 0) := h.2
  exact exists_chainMap_comp_eq_of_projective_of_truncated_exact n πP πC πD g hg h.1 hC hD

end TopComb.Volovikov
