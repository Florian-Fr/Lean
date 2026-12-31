import RandomThresholds.LMRelativeBudgets
import RandomThresholds.LocalGlobalSharpBinConnectors
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace RandomThresholds

abbrev LMSmallAlphabet (L q j H : ℕ) := RelativeOrdinaryAtlas q (lmSmallCodeBudget q j H) L 0
abbrev LMNearAlphabet (L R : ℕ) (δ logn : ℝ) (q H : ℕ) :=
  RelativeOrdinaryAtlas q (lmNearCodeBudget q (nearSurfaceBudget 2 δ logn q+H) R) L 0

def lmSmallTopTests {n : ℕ} {κ : Type} (L : ℕ)
    (C : κ→TestedCandidate (Fin n) (Finset (Fin n))) (q j H : ℕ)
    (a : LMSmallAlphabet L q j H) (x : Fin q→κ×Fin n) :
    Finset (Finset (Fin n)) := relativeOrdinaryAtlasTriangles a C x

def lmNearTopTests {n : ℕ} {κ : Type} (L R : ℕ) (δ logn : ℝ)
    (C : κ→TestedCandidate (Fin n) (Finset (Fin n))) (q H : ℕ)
    (a : LMNearAlphabet L R δ logn q H) (x : Fin q→κ×Fin n) :
    Finset (Finset (Fin n)) := relativeOrdinaryAtlasTriangles a C x

def lmSmallRelativeFamily {n : ℕ} {κ : Type} (L : ℕ) (ρ : ℝ)
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Finset (Fin n))) (q j H : ℕ) :
    Finset (RelativeGridIndex (LMSmallAlphabet L) (κ×Fin n)) :=
  letI (q j H : ℕ) : Fintype (LMSmallAlphabet L q j H) := Fintype.ofFinite _
  relativeGridFamily (LMSmallAlphabet L) (fun q j H=>2*q+H-(j+2))
    (fun q j H=>smallBoundaryCut ρ (Real.log (n:ℝ)) q j ∧ j+2 ≤ 2*q+H)
    id {t | t.card=3} (firstRoleCandidates F C) (fun _ _ _=>univ)
    (firstRoleCandidate C) (lmSmallTopTests L C) q j H

def lmSmallRelativeTests {n : ℕ} {κ : Type} (L : ℕ)
    (C : κ→TestedCandidate (Fin n) (Finset (Fin n)))
    (x : RelativeGridIndex (LMSmallAlphabet L) (κ×Fin n)) : Finset (Finset (Fin n)) :=
  relativeGridTests (firstRoleCandidate C) (lmSmallTopTests L C) x

def lmNearRelativeFamily {n : ℕ} {κ : Type} (L R : ℕ) (δ B : ℝ)
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Finset (Fin n))) (q H : ℕ) :
    Finset (RelativeGridIndex (fun q _ H=>LMNearAlphabet L R δ (Real.log (n:ℝ)) q H) (κ×Fin n)) :=
  letI (q H : ℕ) : Fintype (LMNearAlphabet L R δ (Real.log (n:ℝ)) q H) := Fintype.ofFinite _
  relativeGridFamily (fun q _ H=>LMNearAlphabet L R δ (Real.log (n:ℝ)) q H)
    (fun q _ H=>nearSurfaceBudget 2 δ (Real.log (n:ℝ)) q+H)
    (fun q _ _=>B*Real.log (n:ℝ) ≤ (q:ℝ))
    id {t | t.card=3} (firstRoleCandidates F C) (fun _ _ _=>univ)
    (firstRoleCandidate C) (fun q _ H=>lmNearTopTests L R δ (Real.log (n:ℝ)) C q H) q 0 H

def lmNearRelativeTests {n : ℕ} {κ : Type} (L R : ℕ) (δ : ℝ)
    (C : κ→TestedCandidate (Fin n) (Finset (Fin n)))
    (x : RelativeGridIndex (fun q _ H=>LMNearAlphabet L R δ (Real.log (n:ℝ)) q H) (κ×Fin n)) :
    Finset (Finset (Fin n)) :=
  relativeGridTests (firstRoleCandidate C) (fun q _ H=>lmNearTopTests L R δ (Real.log (n:ℝ)) C q H) x

theorem lmSmallRelativeTests_valid {n : ℕ} {κ : Type} (L : ℕ) (ρ : ℝ)
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Finset (Fin n))) (q j H : ℕ)
    {x : RelativeGridIndex (LMSmallAlphabet L) (κ×Fin n)}
    (hx : x∈lmSmallRelativeFamily L ρ F C q j H) :
    (↑(lmSmallRelativeTests L C x):Set (Finset (Fin n)))⊆{t | t.card=3} :=
  relativeGridFamily_tests_subset _ _ _ _ _ _ _ _ hx

theorem lmNearRelativeTests_valid {n : ℕ} {κ : Type} (L R : ℕ) (δ B : ℝ)
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Finset (Fin n))) (q H : ℕ)
    {x : RelativeGridIndex (fun q _ H=>LMNearAlphabet L R δ (Real.log (n:ℝ)) q H) (κ×Fin n)}
    (hx : x∈lmNearRelativeFamily L R δ B F C q H) :
    (↑(lmNearRelativeTests L R δ C x):Set (Finset (Fin n)))⊆{t | t.card=3} :=
  relativeGridFamily_tests_subset _ _ _ _ _ _ _ _ hx

end RandomThresholds
