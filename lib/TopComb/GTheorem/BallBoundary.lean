module

public import TopComb.FaceNumbers.SimplicialSphere
public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.StellarComm
public import PaperLib.AlgebraicTopology.SimplicialComplex.TriangulatedManifold.CombinatorialBoundary

/-!
# The h-numbers of the boundary of a ball

Let `B` be a combinatorial ball of dimension `d ≥ 1` and `∂B` its boundary sphere. Then

`h_{i+1}(∂B) - h_i(∂B) = h_{i+1}(B) - h_{d-i}(B)` for `i + 1 ≤ d`

(`TopComb.GTheorem.hNumber_boundary_sub`). So the `g`-numbers of the boundary are determined by the
`h`-numbers of the ball. This formula is due to P. McMullen, D. W. Walkup, *A generalized
lower-bound conjecture for simplicial polytopes*, Mathematika 18 (1971), 264–273. Here it follows
from the Dehn–Sommerville equations for `∂B` and for the sphere that arises from `B` by adding a
cone over `∂B`.
-/

public section

open Finset PreAbstractSimplicialComplex PaperLib.PreAbstractSimplicialComplex Polynomial

namespace TopComb.GTheorem

variable {ι : Type*} [DecidableEq ι] {B : PreAbstractSimplicialComplex ι} {d : ℕ}

omit [DecidableEq ι] in
/-- The number `f_{j-1}` counts the faces with `j` elements, including the empty face. -/
theorem augFaceCount_eq_ncard (K : PreAbstractSimplicialComplex ι) (j : ℕ) :
    K.augFaceCount j = {σ : Finset ι | (σ = ∅ ∨ σ ∈ K) ∧ σ.card = j}.ncard := by
  cases j with
  | zero =>
    rw [augFaceCount_zero, eq_comm, Set.ncard_eq_one]
    exact ⟨∅, Set.ext fun σ => ⟨fun h => card_eq_zero.mp h.2, fun h => ⟨.inl h, by rw [h]; rfl⟩⟩⟩
  | succ j =>
    rw [augFaceCount_succ, faceCount_def]
    congr 1
    ext σ
    refine and_congr_left fun h => ⟨.inr, fun h1 => h1.resolve_left ?_⟩
    rintro rfl
    exact Nat.succ_ne_zero j h.symm

/-- The faces of `B` with a cone over the boundary. -/
theorem faceCount_boundaryCone (hB : B.faces.Finite) (j : ℕ) :
    (boundaryCone B d).faceCount j =
      B.faceCount j + (B.pseudomanifoldBoundary d).augFaceCount j := by
  set A := B.pseudomanifoldBoundary d with hA
  have hAB : A ≤ B := pseudomanifoldBoundary_le B d
  have hfin1 : {σ : Finset ι | σ ∈ B ∧ σ.card = j + 1}.Finite := hB.subset fun σ h => h.1
  have hfin2 : {σ : Finset ι | (σ = ∅ ∨ σ ∈ A) ∧ σ.card = j}.Finite :=
    (hB.insert ∅).subset fun σ h => h.1.imp id fun h => hAB h
  let f₁ : Finset ι → Finset (Unit ⊕ ι) := fun σ => (∅ : Finset Unit).disjSum σ
  let f₂ : Finset ι → Finset (Unit ⊕ ι) := fun σ => ({()} : Finset Unit).disjSum σ
  have hf₁ : Function.Injective f₁ := fun a b h => by
    simpa only [f₁, toRight_disjSum] using congrArg toRight h
  have hf₂ : Function.Injective f₂ := fun a b h => by
    simpa only [f₂, toRight_disjSum] using congrArg toRight h
  have himg : ∀ σ : Finset ι, σ.image (Sum.inr : ι → Unit ⊕ ι) = f₁ σ := fun σ => by
    exact (map_eq_image Function.Embedding.inr σ).symm.trans (empty_disjSum σ).symm
  have hset : {ω : Finset (Unit ⊕ ι) | ω ∈ boundaryCone B d ∧ ω.card = j + 1} =
      f₁ '' {σ | σ ∈ B ∧ σ.card = j + 1} ∪ f₂ '' {σ | (σ = ∅ ∨ σ ∈ A) ∧ σ.card = j} := by
    ext ω
    constructor
    · rintro ⟨h, hc⟩
      rcases mem_boundaryCone_iff.mp h with h | h
      · obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.mp h
        refine .inl ⟨σ, ⟨hσ, ?_⟩, (himg σ).symm⟩
        rwa [card_image_of_injective _ Sum.inr_injective] at hc
      · obtain ⟨hne, h1, h2⟩ := mem_join_iff.mp h
        by_cases h3 : ω.toLeft = ∅
        · have h4 : f₁ ω.toRight = ω := by
            have := ω.toLeft_disjSum_toRight
            rwa [h3] at this
          have h5 : ω.toRight.card = j + 1 := by
            rw [← hc, ← h4, card_disjSum, card_empty, zero_add, toRight_disjSum]
          refine .inl ⟨_, ⟨hAB (h2.resolve_left fun h => ?_), h5⟩, h4⟩
          rw [h, card_empty] at h5
          omega
        · have h6 : ω.toLeft = {()} := by
            obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr h3
            ext u
            exact ⟨fun _ => mem_singleton_self u, fun _ => Subsingleton.elim x u ▸ hx⟩
          have h4 : f₂ ω.toRight = ω := by
            have := ω.toLeft_disjSum_toRight
            rwa [h6] at this
          refine .inr ⟨_, ⟨h2, ?_⟩, h4⟩
          rw [← h4, card_disjSum, card_singleton] at hc
          omega
    · rintro (⟨σ, ⟨h1, h2⟩, rfl⟩ | ⟨σ, ⟨h1, h2⟩, rfl⟩)
      · refine ⟨mem_boundaryCone_iff.mpr (.inl (mem_map_iff.mpr ⟨σ, h1, himg σ⟩)), ?_⟩
        rw [card_disjSum, card_empty, h2, zero_add]
      · refine ⟨mem_boundaryCone_iff.mpr (.inr (disjSum_mem_join_iff.mpr
          ⟨.inl (singleton_nonempty _), .inr (mem_point.mpr rfl), h1⟩)), ?_⟩
        rw [card_disjSum, card_singleton, h2, add_comm]
  rw [faceCount_def, hset, Set.ncard_union_eq _ (hfin1.image _) (hfin2.image _),
    Set.ncard_image_of_injective _ hf₁, Set.ncard_image_of_injective _ hf₂, ← faceCount_def,
    ← augFaceCount_eq_ncard]
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨σ, -, rfl⟩ ⟨τ, -, h⟩
  have := congrArg toLeft h
  simp only [f₁, f₂, toLeft_disjSum] at this
  exact singleton_ne_empty _ this

/-- The `h`-polynomial of `B` with a cone over the boundary. -/
theorem hPolynomial_boundaryCone (hB : B.faces.Finite) :
    (boundaryCone B d).hPolynomial (d + 1) =
      B.hPolynomial (d + 1) + X * (B.pseudomanifoldBoundary d).hPolynomial d := by
  rw [hPolynomial_def, hPolynomial_def, hPolynomial_def, sum_range_succ' _ (d + 1),
    sum_range_succ' _ (d + 1), mul_sum, add_right_comm, ← sum_add_distrib]
  refine congrArg₂ _ (sum_congr rfl fun i _ => ?_) (by rw [augFaceCount_zero, augFaceCount_zero])
  rw [augFaceCount_succ, augFaceCount_succ, faceCount_boundaryCone hB, Nat.add_sub_add_right,
    Nat.cast_add, C_add]
  ring

/-- **The h-numbers of the boundary of a ball** (P. McMullen, D. W. Walkup, 1971). -/
theorem hNumber_boundary_sub (hB : IsCombinatorialBall B d) (hd : 1 ≤ d) {i : ℕ} (hi : i + 1 ≤ d) :
    (B.pseudomanifoldBoundary d).hNumber d (i + 1) - (B.pseudomanifoldBoundary d).hNumber d i =
      B.hNumber (d + 1) (i + 1) - B.hNumber (d + 1) (d - i) := by
  have hfin : B.faces.Finite := hB.finite_faces
  have h1 := (FaceNumbers.isEulerianSphere_of_isCombinatorialSphere
    (hB.isCombinatorialSphere_boundaryCone hd)).hNumber_sub_eq (k := i + 1) (by omega)
  have h2 := FaceNumbers.isEulerianSphere_of_isCombinatorialSphere
    (IsCombinatorialBall.isCombinatorialSphere_pseudomanifoldBoundary hB hd)
  rw [Nat.sub_add_cancel hd] at h2
  have h3 := h2.hNumber_sub_eq (k := i + 1) hi
  have h4 : ∀ j, (boundaryCone B d).hNumber (d + 1) (j + 1) =
      B.hNumber (d + 1) (j + 1) + (B.pseudomanifoldBoundary d).hNumber d j := fun j => by
    rw [hNumber_def, hPolynomial_boundaryCone hfin, coeff_add, coeff_X_mul, ← hNumber_def,
      ← hNumber_def]
  obtain ⟨e, rfl⟩ : ∃ e, d = i + 1 + e := ⟨d - (i + 1), by omega⟩
  rw [show i + 1 + e + 1 - (i + 1) = e + 1 by omega, h4, h4] at h1
  rw [show i + 1 + e - (i + 1) = e by omega] at h3
  rw [show i + 1 + e - i = e + 1 by omega]
  linarith

end TopComb.GTheorem
