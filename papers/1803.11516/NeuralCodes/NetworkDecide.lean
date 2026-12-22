module

public import NeuralCodes.CircuitSize
public import Mathlib.Data.Finset.Powerset

/-!
# Enumeration of all faces of the formula complex

A face is a nonempty subset of one of the four tetrahedra per variable or one of the
three triangles per step of a gate walk. Taking powersets only of these simplices suffices.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace NeuralCodes.SAT

variable {m n : ℕ}

/-- Nonempty faces of the join of the two subdivided paths. -/
def ballFaces : Finset (Finset (Fin 6)) :=
  (({0, 4, 1, 5} : Finset (Fin 6)).powerset ∪
    ({0, 4, 3, 5} : Finset (Fin 6)).powerset ∪
    ({2, 4, 1, 5} : Finset (Fin 6)).powerset ∪
    ({2, 4, 3, 5} : Finset (Fin 6)).powerset).erase ∅

private theorem mem_ballFaces {σ : Finset (Fin 6)} : σ ∈ ballFaces ↔ σ ∈ ball := by
  simp only [ballFaces, mem_erase, mem_union, mem_powerset, ball, mem_sup', mem_simplex,
    nonempty_iff_ne_empty, and_or_left]

private theorem gateFaces_iff {φ : Formula m n} {g : Gate m n} {σ : Finset (Vertex m n)} :
    σ ∈ (gateBox φ g).erase ∅ ↔ σ ∈ gDisk φ g := by
  simp only [gateBox, mem_erase, mem_biUnion, mem_univ, true_and, mem_union, mem_powerset,
    gDisk, mem_disk, mem_simplex, nonempty_iff_ne_empty, ← and_or_left, exists_and_left]

/-- Enumerate nonempty faces by their incident tetrahedra and triangles. -/
def networkFaces (φ : Formula m n) : Finset (Finset (Vertex m n)) :=
  (univ.biUnion fun i : Fin m => ballFaces.image (fun τ => τ.image (emb n i))) ∪
    univ.biUnion fun g => (gateBox φ g).erase ∅

/-- The enumeration contains exactly the faces of the network. -/
theorem mem_networkFaces (φ : Formula m n) {σ : Finset (Vertex m n)} :
    σ ∈ networkFaces φ ↔ σ ∈ network φ := by
  simp only [networkFaces, mem_union, mem_biUnion, mem_univ, true_and, mem_image, mem_ballFaces,
    gateFaces_iff, mem_network, bBall, mem_map_iff]

/-- A size bound for the face enumeration in terms of the formula parameters. -/
theorem networkFaces_bound (φ : Formula m n) : (networkFaces φ).card ≤ faceBound m n := by
  have he : (networkFaces φ : Set (Finset (Vertex m n))) = (network φ).faces :=
    Set.ext fun _ => mem_networkFaces φ
  rw [← Set.ncard_coe_finset, he]
  exact network_faces_bound φ

/-- Decide membership in the complex by the bounded face enumeration. -/
instance networkDecide (φ : Formula m n) : DecidablePred (· ∈ network φ) :=
  fun σ => decidable_of_iff (σ ∈ networkFaces φ) (mem_networkFaces φ)

end NeuralCodes.SAT
