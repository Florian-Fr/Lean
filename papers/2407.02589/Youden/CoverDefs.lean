module

public import Youden.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.AffineSpace.Independent

@[expose] public section

/-! # Labelings by strict linear and affine separation -/

noncomputable section

namespace Youden.Cover

open Module

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Every subfamily up to ambient dimension is linearly independent. -/
def GeneralPosition (f : Fin n → Module.Dual ℝ E) : Prop :=
  ∀ {m : ℕ} (e : Fin m ↪ Fin n), m ≤ finrank ℝ E → LinearIndependent ℝ (fun j => f (e j))

/-- Delete the last hyperplane. -/
def initial (f : Fin (n+1) → Module.Dual ℝ E) (i : Fin n) : Module.Dual ℝ E := f i.castSucc

/-- The last hyperplane. -/
def hyperplane (f : Fin (n+1) → Module.Dual ℝ E) : Submodule ℝ E := (f (Fin.last n)).ker

/-- Restrict the deleted arrangement to the last hyperplane. -/
def restrict (f : Fin (n+1) → Module.Dual ℝ E) (i : Fin n) : Module.Dual ℝ (hyperplane f) :=
  (initial f i).comp (hyperplane f).subtype

/-- An ordered labeling by a homogeneous strict separating functional. -/
def StrictSeparation (f : Fin n → Module.Dual ℝ E) (A : Finset (Fin n)) : Prop :=
  ∃ v : E, (∀ i ∈ A, 0 < f i v) ∧ ∀ i ∉ A, f i v < 0

def strictSeparations (f : Fin n → Module.Dual ℝ E) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter (StrictSeparation f)

@[simp] theorem mem_strictSeparations {f : Fin n → Module.Dual ℝ E} {A} :
    A ∈ strictSeparations f ↔ StrictSeparation f A := by classical simp [strictSeparations]

/-- Every subfamily up to ambient dimension plus one is affinely independent. -/
def AffineGeneralPosition (x : Fin n → E) : Prop :=
  ∀ {m : ℕ} (e : Fin m ↪ Fin n), m ≤ finrank ℝ E+1 → AffineIndependent ℝ (fun j => x (e j))

/-- An ordered labeling by an affine hyperplane, with all inequalities strict. -/
def StrictAffineSeparation (x : Fin n → E) (A : Finset (Fin n)) : Prop :=
  ∃ (u : Module.Dual ℝ E) (b : ℝ), (∀ i ∈ A, 0 < u (x i)+b) ∧ ∀ i ∉ A, u (x i)+b < 0

def affineSeparations (x : Fin n → E) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter (StrictAffineSeparation x)

@[simp] theorem mem_affineSeparations {x : Fin n → E} {A} :
    A ∈ affineSeparations x ↔ StrictAffineSeparation x A := by classical simp [affineSeparations]

end Youden.Cover
