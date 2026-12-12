module

public import TopComb.Combinatorics.Chessboard.Facets

/-!
# Symmetric multiple chessboard placements and faces

The symmetric multiple chessboard complex permits any permutation of the prescribed column
capacities. Its full placements are the disjoint column sets whose cardinality vector is such
a permutation. The permutation is a propositional witness, so a rook configuration determines
one full placement even when capacities repeat.

Every legal face extends to a full placement when the total capacity does not exceed the size
of the ground set. These are the facets of the complex in Jojić--Vrećica--Živaljević,
arXiv:1502.05290, Theorem 4.2, and Frick, arXiv:1702.05466, Theorem 3.2. No balanced-capacity
hypothesis is needed for the definitions and face-extension results in this file.
-/

@[expose] public section

open Finset

namespace TopComb.Chessboard

variable {α : Type*} {n : ℕ}

/-- A full placement with a permutation of the prescribed column capacities. -/
def IsSymmetricPlacement (U : Finset α) (k : Fin n → ℕ) (A : Fin n → Finset α) : Prop :=
  ∃ π : Equiv.Perm (Fin n), IsPlacement U (fun i => k (π i)) A

/-- Full placements in a symmetric multiple chessboard complex. -/
def SymmetricPlacement (U : Finset α) (k : Fin n → ℕ) :=
  {A : Fin n → Finset α // IsSymmetricPlacement U k A}

instance {U : Finset α} {k : Fin n → ℕ} :
    CoeFun (SymmetricPlacement U k) (fun _ => Fin n → Finset α) := ⟨Subtype.val⟩

namespace SymmetricPlacement

variable {U : Finset α} {k : Fin n → ℕ}

@[ext]
theorem ext {A B : SymmetricPlacement U k} (h : ∀ i, A i = B i) : A = B :=
  Subtype.ext (funext h)

/-- The cardinality of each column in a full symmetric placement. -/
def capacity (A : SymmetricPlacement U k) : Fin n → ℕ := fun i => (A i).card

@[simp]
theorem capacity_apply (A : SymmetricPlacement U k) (i : Fin n) :
    A.capacity i = (A i).card := rfl

/-- A symmetric placement as a fixed-capacity placement using its column sizes. -/
def toPlacement (A : SymmetricPlacement U k) : Placement U A.capacity :=
  ⟨A, by
    obtain ⟨π, hπ⟩ := A.property
    exact ⟨hπ.1, fun _ => rfl, hπ.2.2⟩⟩

@[simp]
theorem toPlacement_apply (A : SymmetricPlacement U k) (i : Fin n) :
    A.toPlacement i = A i := rfl

theorem subset_ground (A : SymmetricPlacement U k) (i : Fin n) : A i ⊆ U :=
  A.toPlacement.subset_ground i

theorem disjoint (A : SymmetricPlacement U k) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (A i) (A j) := A.toPlacement.disjoint hij

/-- The capacity vector of a symmetric placement is a permutation of the prescribed vector. -/
theorem capacity_perm (A : SymmetricPlacement U k) :
    ∃ π : Equiv.Perm (Fin n), A.capacity = fun i => k (π i) := by
  obtain ⟨π, hπ⟩ := A.property
  exact ⟨π, funext hπ.2.1⟩

@[simp]
theorem sum_capacity (A : SymmetricPlacement U k) : (∑ i, A.capacity i) = ∑ i, k i := by
  obtain ⟨π, hπ⟩ := A.capacity_perm
  rw [hπ]
  exact Equiv.sum_comp π k

/-- Balanced prescribed capacities bound any two columns, even in different placements. -/
theorem capacity_le_capacity_add_one (A B : SymmetricPlacement U k)
    (hk : ∀ i j, k i ≤ k j + 1) (i j : Fin n) : A.capacity i ≤ B.capacity j + 1 := by
  obtain ⟨π, hπ⟩ := A.capacity_perm
  obtain ⟨ρ, hρ⟩ := B.capacity_perm
  rw [hπ, hρ]
  exact hk (π i) (ρ j)

/-- A fixed-capacity placement whose capacities permute those of a symmetric placement. -/
def ofPermutedCapacity (A : SymmetricPlacement U k) (π : Equiv.Perm (Fin n))
    (B : Placement U (fun i => A.capacity (π i))) : SymmetricPlacement U k :=
  ⟨B, by
    obtain ⟨ρ, hρ⟩ := A.capacity_perm
    refine ⟨π.trans ρ, B.property.1, ?_, B.property.2.2⟩
    intro i
    rw [B.card, hρ]
    rfl⟩

@[simp]
theorem ofPermutedCapacity_apply (A : SymmetricPlacement U k) (π : Equiv.Perm (Fin n))
    (B : Placement U (fun i => A.capacity (π i))) (i : Fin n) :
    A.ofPermutedCapacity π B i = B i := rfl

@[simp]
theorem capacity_ofPermutedCapacity (A : SymmetricPlacement U k) (π : Equiv.Perm (Fin n))
    (B : Placement U (fun i => A.capacity (π i))) :
    (A.ofPermutedCapacity π B).capacity = fun i => A.capacity (π i) :=
  funext B.card

/-- Another fixed-capacity placement with the same column sizes is a symmetric placement. -/
def ofPlacement (A : SymmetricPlacement U k) (B : Placement U A.capacity) :
    SymmetricPlacement U k :=
  A.ofPermutedCapacity (Equiv.refl _) B

@[simp]
theorem ofPlacement_apply (A : SymmetricPlacement U k) (B : Placement U A.capacity)
    (i : Fin n) : A.ofPlacement B i = B i := rfl

@[simp]
theorem capacity_ofPlacement (A : SymmetricPlacement U k) (B : Placement U A.capacity) :
    (A.ofPlacement B).capacity = A.capacity := funext B.card

variable [DecidableEq α]

@[simp]
theorem card_vertices (A : SymmetricPlacement U k) : (vertices A).card = ∑ i, k i := by
  change (vertices A.toPlacement).card = _
  rw [A.toPlacement.card_vertices, A.sum_capacity]

theorem vertices_subset_board (A : SymmetricPlacement U k) :
    vertices A ⊆ U.product (univ : Finset (Fin n)) := A.toPlacement.vertices_subset_board

/-- Distinct symmetric placements have distinct occupied-square sets. -/
theorem vertices_injective :
    Function.Injective (fun A : SymmetricPlacement U k => vertices A) := by
  intro A B h
  exact Subtype.ext (Chessboard.vertices_injective h)

/-- A finite board has finitely many full symmetric placements. -/
instance finite : Finite (SymmetricPlacement U k) := by
  let f : SymmetricPlacement U k →
      {s : Finset (α × Fin n) // s ∈ (U.product univ).powerset} :=
    fun A => ⟨vertices A, mem_powerset.mpr A.vertices_subset_board⟩
  exact Finite.of_injective f fun _ _ h => vertices_injective (congrArg Subtype.val h)

/-- The occupied squares obey one permutation of the prescribed capacity bounds. -/
theorem exists_isLegal_vertices (A : SymmetricPlacement U k) :
    ∃ π : Equiv.Perm (Fin n), IsLegal U (fun i => k (π i)) (vertices A) := by
  obtain ⟨π, hπ⟩ := A.property
  exact ⟨π, Placement.isLegal_vertices (⟨A, hπ⟩ : Placement U (fun i => k (π i)))⟩

end SymmetricPlacement

/-- A fixed-capacity placement is also a symmetric placement with the same capacities. -/
def Placement.toSymmetric {U : Finset α} {k : Fin n → ℕ} (A : Placement U k) :
    SymmetricPlacement U k :=
  ⟨A, ⟨Equiv.refl _, A.property⟩⟩

@[simp]
theorem Placement.toSymmetric_apply {U : Finset α} {k : Fin n → ℕ} (A : Placement U k)
    (i : Fin n) : A.toSymmetric i = A i := rfl

@[simp]
theorem Placement.capacity_toSymmetric {U : Finset α} {k : Fin n → ℕ}
    (A : Placement U k) : A.toSymmetric.capacity = k := funext A.card

/-- A placement with a specified permuted capacity vector gives a symmetric placement. -/
def Placement.toSymmetricOfPerm {U : Finset α} {a k : Fin n → ℕ} (A : Placement U a)
    (π : Equiv.Perm (Fin n)) (ha : a = fun i => k (π i)) : SymmetricPlacement U k :=
  ⟨A, ⟨π, ha ▸ A.property⟩⟩

@[simp]
theorem Placement.toSymmetricOfPerm_apply {U : Finset α} {a k : Fin n → ℕ}
    (A : Placement U a) (π : Equiv.Perm (Fin n)) (ha : a = fun i => k (π i))
    (i : Fin n) : A.toSymmetricOfPerm π ha i = A i := rfl

variable [DecidableEq α]

/-- The symmetric multiple chessboard complex with nonempty faces. -/
def symmetricPre (U : Finset α) (k : Fin n → ℕ) :
    PreAbstractSimplicialComplex (α × Fin n) where
  faces := {σ | σ.Nonempty ∧ ∃ π : Equiv.Perm (Fin n), IsLegal U (fun i => k (π i)) σ}
  isRelLowerSet_faces := by
    rintro σ ⟨hne, π, hσ⟩
    exact ⟨hne, fun τ hτσ hτ => ⟨hτ, π, hσ.mono hτσ⟩⟩

theorem mem_symmetricPre {U : Finset α} {k : Fin n → ℕ} {σ : Finset (α × Fin n)} :
    σ ∈ symmetricPre U k ↔
      σ.Nonempty ∧ ∃ π : Equiv.Perm (Fin n), IsLegal U (fun i => k (π i)) σ := Iff.rfl

/-- Every symmetric face has size at most the total capacity. -/
theorem card_le_of_mem_symmetricPre {U : Finset α} {k : Fin n → ℕ}
    {σ : Finset (α × Fin n)} (hσ : σ ∈ symmetricPre U k) : σ.card ≤ ∑ i, k i := by
  obtain ⟨_, π, hπ⟩ := hσ
  have h := hπ.card_le
  rwa [Equiv.sum_comp] at h

/-- Symmetric multiple chessboard complexes are generated by their full placements. -/
theorem mem_symmetricPre_iff_exists_placement {U : Finset α} {k : Fin n → ℕ}
    (hU : ∑ i, k i ≤ U.card) (σ : Finset (α × Fin n)) :
    σ ∈ symmetricPre U k ↔ σ.Nonempty ∧ ∃ A : SymmetricPlacement U k, σ ⊆ vertices A := by
  constructor
  · rintro ⟨hne, π, hπ⟩
    have hπU : (∑ i, k (π i)) ≤ U.card := by rwa [Equiv.sum_comp]
    obtain ⟨A, hsub⟩ := hπ.exists_placement hπU
    exact ⟨hne, ⟨A, ⟨π, A.property⟩⟩, hsub⟩
  · rintro ⟨hne, A, hsub⟩
    obtain ⟨π, hπ⟩ := A.exists_isLegal_vertices
    exact ⟨hne, π, hπ.mono hsub⟩

/-- Full symmetric placements are faces when the total capacity is positive. -/
theorem SymmetricPlacement.vertices_mem_symmetricPre {U : Finset α} {k : Fin n → ℕ}
    (A : SymmetricPlacement U k) (hk : 0 < ∑ i, k i) : vertices A ∈ symmetricPre U k :=
  ⟨card_pos.mp (by simpa using hk), A.exists_isLegal_vertices⟩

/-- On a sufficiently large board, the symmetric complex has the expected pure dimension. -/
theorem isPure_symmetricPre {U : Finset α} {k : Fin n → ℕ} (hk : 0 < ∑ i, k i)
    (hU : ∑ i, k i ≤ U.card) : (symmetricPre U k).IsPure (∑ i, k i - 1) := by
  rw [PreAbstractSimplicialComplex.isPure_iff]
  intro σ hσ
  obtain ⟨_, A, hsub⟩ := (mem_symmetricPre_iff_exists_placement hU σ).mp hσ
  refine ⟨vertices A, A.vertices_mem_symmetricPre hk, hsub, ?_⟩
  rw [A.card_vertices]
  omega

/-- With total capacity zero, the symmetric multiple chessboard complex is void. -/
theorem symmetricPre_eq_bot_of_sum_eq_zero {U : Finset α} {k : Fin n → ℕ}
    (hk : ∑ i, k i = 0) : symmetricPre U k = ⊥ := by
  apply eq_bot_iff.mpr
  intro σ hσ
  have hle := card_le_of_mem_symmetricPre hσ
  have hpos := card_pos.mpr hσ.1
  rw [hk] at hle
  omega

end TopComb.Chessboard
