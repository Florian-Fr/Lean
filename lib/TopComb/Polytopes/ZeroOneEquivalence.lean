module

public import TopComb.Polytopes.VertexPerturbation
public import Mathlib.InformationTheory.Hamming

/-!
# Equivalence of 0/1-polytopes under the symmetries of the cube

The symmetries of the cube `[0, 1]ᵈ` are the maps that permute the coordinates and replace some
coordinates `x i` by `1 - x i`. Two subsets of `ℝᵈ` are `ZeroOneEquivalent` if such a map carries
one to the other. The number of pairs of vertices with a given Hamming distance is an invariant.

* `TopComb.Polytopes.coordinateSymmetry σ ε`: the symmetries.
* `TopComb.Polytopes.ZeroOneEquivalent P Q`, with `ZeroOneEquivalent.refl`,
  `ZeroOneEquivalent.symm` and `ZeroOneEquivalent.trans`.
* `TopComb.Polytopes.ZeroOneEquivalent.hammingPairs_eq`: **the invariant**.

## References

* G. M. Ziegler, *Lectures on 0/1-polytopes*, in: Polytopes — Combinatorics and Computation, DMV
  Seminar 29, Birkhäuser, 2000, 1–41.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

variable {d : ℕ}

/-- **The symmetry of the cube** `[0, 1]ᵈ` that permutes the coordinates by `σ` and then replaces
the coordinates `x i` with `ε i = true` by `1 - x i`. -/
def coordinateSymmetry (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) :
    (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) where
  toFun x i := if ε i then 1 - x (σ i) else x (σ i)
  linear :=
    { toFun x i := if ε i then -x (σ i) else x (σ i)
      map_add' x y := by
        ext i
        by_cases h : ε i <;> simp [h, add_comm]
      map_smul' a x := by
        ext i
        by_cases h : ε i <;> simp [h] }
  map_vadd' x v := by
    ext i
    by_cases h : ε i
    · simp [h]
      ring
    · simp [h]

theorem coordinateSymmetry_apply (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (x : Fin d → ℝ)
    (i : Fin d) : coordinateSymmetry σ ε x i = if ε i then 1 - x (σ i) else x (σ i) := rfl

/-- The inverse of a symmetry. -/
theorem coordinateSymmetry_symm_apply (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool)
    (x : Fin d → ℝ) :
    coordinateSymmetry σ.symm (ε ∘ σ.symm) (coordinateSymmetry σ ε x) = x := by
  ext i
  by_cases h : ε (σ.symm i) <;> simp [coordinateSymmetry_apply, h]

/-- The composition of two symmetries. -/
theorem coordinateSymmetry_comp_apply (σ τ : Equiv.Perm (Fin d)) (ε δ : Fin d → Bool)
    (x : Fin d → ℝ) : coordinateSymmetry τ δ (coordinateSymmetry σ ε x) =
      coordinateSymmetry (τ.trans σ) (fun i => xor (δ i) (ε (τ i))) x := by
  ext i
  by_cases h : ε (τ i) <;> by_cases h' : δ i <;> simp [coordinateSymmetry_apply, h, h']

theorem coordinateSymmetry_injective (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) :
    Function.Injective (coordinateSymmetry σ ε) :=
  Function.LeftInverse.injective (coordinateSymmetry_symm_apply σ ε)

/-- The symmetries of the cube preserve the Hamming distance. -/
theorem hammingDist_coordinateSymmetry (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool)
    (x y : Fin d → ℝ) :
    hammingDist (coordinateSymmetry σ ε x) (coordinateSymmetry σ ε y) = hammingDist x y := by
  rw [hammingDist, hammingDist]
  refine Finset.card_bij (fun i _ => σ i) (fun i hi => ?_) (fun i _ j _ h => σ.injective h)
    fun j hj => ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
  · rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, fun h => hi.2 ?_⟩
    rw [coordinateSymmetry_apply, coordinateSymmetry_apply, h]
  · rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, fun h => hj.2 ?_⟩
    rw [coordinateSymmetry_apply, coordinateSymmetry_apply, σ.apply_symm_apply] at h
    by_cases h' : ε (σ.symm j) <;> simpa [h'] using h

/-- **Equivalence of 0/1-polytopes**: a symmetry of the cube `[0, 1]ᵈ` carries `P` to `Q`. -/
def ZeroOneEquivalent (P Q : Set (Fin d → ℝ)) : Prop :=
  ∃ (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool), coordinateSymmetry σ ε '' P = Q

namespace ZeroOneEquivalent

variable {P Q R : Set (Fin d → ℝ)}

theorem refl (P : Set (Fin d → ℝ)) : ZeroOneEquivalent P P := by
  refine ⟨Equiv.refl _, fun _ => false, ?_⟩
  have h : ∀ x, coordinateSymmetry (Equiv.refl (Fin d)) (fun _ => false) x = x := fun x => by
    ext i
    simp [coordinateSymmetry_apply]
  simp [h]

theorem symm (h : ZeroOneEquivalent P Q) : ZeroOneEquivalent Q P := by
  obtain ⟨σ, ε, rfl⟩ := h
  refine ⟨σ.symm, ε ∘ σ.symm, ?_⟩
  rw [image_image]
  simp only [coordinateSymmetry_symm_apply, image_id']

theorem trans (h : ZeroOneEquivalent P Q) (h' : ZeroOneEquivalent Q R) :
    ZeroOneEquivalent P R := by
  obtain ⟨σ, ε, rfl⟩ := h
  obtain ⟨τ, δ, rfl⟩ := h'
  refine ⟨τ.trans σ, fun i => xor (δ i) (ε (τ i)), ?_⟩
  rw [image_image]
  simp only [coordinateSymmetry_comp_apply]

end ZeroOneEquivalent

/-- The number of ordered pairs of vertices of `P` with Hamming distance `k`. -/
noncomputable def hammingPairs (P : Set (Fin d → ℝ)) (k : ℕ) : ℕ :=
  {q : (Fin d → ℝ) × (Fin d → ℝ) | q.1 ∈ P.extremePoints ℝ ∧ q.2 ∈ P.extremePoints ℝ ∧
    hammingDist q.1 q.2 = k}.ncard

/-- **The numbers of pairs of vertices with a given Hamming distance are invariant** under the
symmetries of the cube. -/
theorem ZeroOneEquivalent.hammingPairs_eq {P Q : Set (Fin d → ℝ)} (h : ZeroOneEquivalent P Q)
    (hP : IsPolytope P) (k : ℕ) : hammingPairs P k = hammingPairs Q k := by
  obtain ⟨σ, ε, rfl⟩ := h
  have hf := coordinateSymmetry_injective σ ε
  rw [hammingPairs, hammingPairs, extremePoints_image_of_injective hP hf,
    ← ncard_image_of_injective _ (hf.prodMap hf)]
  congr 1
  ext ⟨a, b⟩
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, h⟩
    rw [Prod.map_apply, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, by rw [← hxy]; exact hammingDist_coordinateSymmetry σ ε x y⟩
  · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hxy⟩
    exact ⟨(x, y), ⟨hx, hy, by rw [← hxy]; exact (hammingDist_coordinateSymmetry σ ε x y).symm⟩,
      rfl⟩

end TopComb.Polytopes
