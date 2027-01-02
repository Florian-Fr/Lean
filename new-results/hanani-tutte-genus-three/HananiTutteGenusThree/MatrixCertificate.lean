import HananiTutteGenusThree.Certificate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
Actual Mathlib matrix identities underlying the finite certificate.  This
proves the cycle basis and exact ranks over ZMod 2, not just bitmask tests.
No graph drawing/embedding theorem is claimed in this file.
-/
namespace HananiTutteGenusThree.Certificate

open Matrix

abbrev F := ZMod 2
def zBit (b : Bool) : F := if b then 1 else 0

def incidenceMatrix : Matrix (Fin 5) (Fin 12) F :=
  fun v e => zBit (incident v.val e.val)
def cycleBasisMatrix : Matrix (Fin 12) (Fin 8) F :=
  fun e j => zBit (inBits (get cycleMasks j.val) e.val)
def cotreeProjection : Matrix (Fin 8) (Fin 12) F :=
  fun j e => zBit (get cotree j.val == e.val)
def treeRecovery : Matrix (Fin 12) (Fin 5) F :=
  fun e v => zBit (inBits (get [17,0,16,0,2,0,0,0,4,0,0,0] e.val) v.val)

theorem incidence_mul_basis : incidenceMatrix * cycleBasisMatrix = 0 := by decide
theorem projection_mul_basis : cotreeProjection * cycleBasisMatrix = 1 := by decide
theorem basis_recovery_identity :
    cycleBasisMatrix * cotreeProjection + treeRecovery * incidenceMatrix = 1 := by decide

theorem basis_vectors_are_cycles (c : Fin 8 → F) :
    incidenceMatrix.mulVec (cycleBasisMatrix.mulVec c) = 0 := by
  rw [Matrix.mulVec_mulVec, incidence_mul_basis]
  simp

theorem cycle_basis_recovers (x : Fin 12 → F) (hx : incidenceMatrix.mulVec x = 0) :
    cycleBasisMatrix.mulVec (cotreeProjection.mulVec x) = x := by
  have h := congrArg (fun M : Matrix (Fin 12) (Fin 12) F => M.mulVec x) basis_recovery_identity
  rw [Matrix.add_mulVec, Matrix.one_mulVec] at h
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx] at h
  simpa using h

theorem cycle_basis_unique (c : Fin 8 → F) :
    cotreeProjection.mulVec (cycleBasisMatrix.mulVec c) = c := by
  rw [Matrix.mulVec_mulVec, projection_mul_basis, Matrix.one_mulVec]

def ribbonMatrix : Matrix (Fin 8) (Fin 8) F := fun i j => zBit (entry iRows i.val j.val)
def crossingMatrix : Matrix (Fin 8) (Fin 8) F := fun i j => zBit (entry cRows i.val j.val)
def drawingMatrix : Matrix (Fin 8) (Fin 8) F := fun i j => zBit (entry bRows i.val j.val)
theorem drawing_eq_ribbon_add_crossing : drawingMatrix = ribbonMatrix + crossingMatrix := by decide

def facBLeft : Matrix (Fin 8) (Fin 4) F :=
  fun i j => zBit (inBits (get [254,73,184,116] j.val) i.val)
def facBRight : Matrix (Fin 4) (Fin 8) F :=
  fun i j => zBit (inBits (get [73,254,116,184] i.val) j.val)
theorem drawing_factor : drawingMatrix = facBLeft * facBRight := by decide

def facILeft : Matrix (Fin 8) (Fin 6) F :=
  fun i j => zBit (inBits (get [36,249,144,170,96,136] j.val) i.val)
def facIRight : Matrix (Fin 6) (Fin 8) F :=
  fun i j => zBit (inBits (get [249,36,170,144,136,96] i.val) j.val)
theorem ribbon_factor : ribbonMatrix = facILeft * facIRight := by decide

def selectB (i : Fin 4) : Fin 8 := ⟨i.val, by omega⟩
def selectI (i : Fin 6) : Fin 8 := ⟨i.val+2, by omega⟩

def minorBInv : Matrix (Fin 4) (Fin 4) F :=
  fun i j => zBit (inBits (get [4,12,11,6] i.val) j.val)
def minorIInv : Matrix (Fin 6) (Fin 6) F :=
  fun i j => zBit (inBits (get [50,37,10,20,41,19] i.val) j.val)

theorem drawing_minor_inverse :
    drawingMatrix.submatrix selectB selectB * minorBInv = 1 := by decide
theorem ribbon_minor_inverse :
    ribbonMatrix.submatrix selectI selectI * minorIInv = 1 := by decide

theorem drawing_rank : drawingMatrix.rank = 4 := by
  apply le_antisymm
  · rw [drawing_factor]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  · have h := Matrix.rank_mul_le_left (drawingMatrix.submatrix selectB selectB) minorBInv
    rw [drawing_minor_inverse, Matrix.rank_one, Fintype.card_fin] at h
    exact h.trans (Matrix.rank_submatrix_le _ _ _)

theorem ribbon_rank : ribbonMatrix.rank = 6 := by
  apply le_antisymm
  · rw [ribbon_factor]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  · have h := Matrix.rank_mul_le_left (ribbonMatrix.submatrix selectI selectI) minorIInv
    rw [ribbon_minor_inverse, Matrix.rank_one, Fintype.card_fin] at h
    exact h.trans (Matrix.rank_submatrix_le _ _ _)

#print axioms cycle_basis_recovers
#print axioms cycle_basis_unique
#print axioms drawing_rank
#print axioms ribbon_rank

end HananiTutteGenusThree.Certificate
