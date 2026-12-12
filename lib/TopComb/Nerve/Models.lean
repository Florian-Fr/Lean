module

public import TopComb.Nerve.TwoCones
public import TopComb.Index.Antipodal
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Relabel
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Realization
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Combinatorial

/-!
# Sphere models

`TopComb.Nerve.crossBoundary j` is the boundary of the `j`-dimensional cross-polytope, on the
vertex set `Fin j × Bool`: a nonempty set of vertices is a face when it contains no pair
`(i, false)`, `(i, true)`. It is the `j`-fold join of `S⁰` (`TopComb.Nerve.crossBoundary_succ`),
a combinatorial `(j - 1)`-sphere, so its polyhedron is homeomorphic to the round sphere
(`TopComb.Nerve.nonempty_homeomorph_crossBoundary`).
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex ContinuousMap

namespace TopComb.Nerve

/-- A set of vertices of the cross-polytope that contains no antipodal pair. -/
def NoAntipodal {j : ℕ} (s : Finset (Fin j × Bool)) : Prop :=
  ∀ i, ¬((i, false) ∈ s ∧ (i, true) ∈ s)

/-- The boundary of the `j`-dimensional cross-polytope on `Fin j × Bool`. -/
def crossBoundary (j : ℕ) : PreAbstractSimplicialComplex (Fin j × Bool) where
  faces := {s | s.Nonempty ∧ NoAntipodal s}
  isRelLowerSet_faces := by
    rintro s ⟨hne, hs⟩
    exact ⟨hne, fun t hts ht => ⟨ht, fun i hi => hs i ⟨hts hi.1, hts hi.2⟩⟩⟩

theorem mem_crossBoundary {j : ℕ} {s : Finset (Fin j × Bool)} :
    s ∈ crossBoundary j ↔ s.Nonempty ∧ NoAntipodal s :=
  Iff.rfl

theorem eq_empty_or_mem_crossBoundary {j : ℕ} {s : Finset (Fin j × Bool)} :
    (s = ∅ ∨ s ∈ crossBoundary j) ↔ NoAntipodal s := by
  rw [mem_crossBoundary]
  constructor
  · rintro (rfl | ⟨-, h⟩)
    · exact fun i hi => by simp at hi
    · exact h
  · intro h
    rcases s.eq_empty_or_nonempty with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', h⟩

theorem eq_empty_or_mem_sphereZero_iff' {r : Finset Bool} :
    (r = ∅ ∨ r ∈ sphereZero) ↔ ¬(false ∈ r ∧ true ∈ r) := by
  rw [mem_sphereZero]
  revert r
  decide

theorem finite_crossBoundary (j : ℕ) : (crossBoundary j).faces.Finite := Set.toFinite _

theorem crossBoundary_zero : crossBoundary 0 = ⊥ := by
  refine SetLike.ext fun s => ⟨fun h => ?_, fun h => False.elim h⟩
  obtain ⟨⟨i, _⟩, _⟩ := h.1
  exact i.elim0

/-- The vertices of the `(j+1)`-cross-polytope as those of the `j`-cross-polytope and two more. -/
def crossEquiv (j : ℕ) : Fin (j + 1) × Bool ≃ (Fin j × Bool) ⊕ Bool where
  toFun p := Fin.lastCases (Sum.inr p.2) (fun i => Sum.inl (i, p.2)) p.1
  invFun q := Sum.elim (fun p => (p.1.castSucc, p.2)) (fun b => (Fin.last j, b)) q
  left_inv := by
    rintro ⟨i, b⟩
    induction i using Fin.lastCases <;> simp
  right_inv := by
    rintro (⟨i, b⟩ | b) <;> simp

theorem mem_image_equiv {α β : Type*} [DecidableEq β] (e : α ≃ β) {s : Finset α} {b : β} :
    b ∈ s.image e ↔ e.symm b ∈ s := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨_, h, by simp⟩

/-- The `(j+1)`-cross-polytope boundary is the join of the `j`-cross-polytope boundary with
`S⁰`. -/
theorem crossBoundary_succ (j : ℕ) :
    ((crossBoundary j).join sphereZero).map (crossEquiv j).symm = crossBoundary (j + 1) := by
  refine SetLike.ext fun τ => ?_
  rw [mem_map_equiv, Equiv.symm_symm, PreAbstractSimplicialComplex.mem_join_iff,
    eq_empty_or_mem_crossBoundary, eq_empty_or_mem_sphereZero_iff', mem_crossBoundary,
    Finset.image_nonempty]
  have hl : ∀ i b, (i, b) ∈ (τ.image (crossEquiv j)).toLeft ↔ (i.castSucc, b) ∈ τ := by
    intro i b
    rw [Finset.mem_toLeft, mem_image_equiv]
    rfl
  have hr : ∀ b, b ∈ (τ.image (crossEquiv j)).toRight ↔ (Fin.last j, b) ∈ τ := by
    intro b
    rw [Finset.mem_toRight, mem_image_equiv]
    rfl
  simp only [NoAntipodal, hl, hr, Fin.forall_fin_succ' (P := fun i => ¬((i, false) ∈ τ ∧
    (i, true) ∈ τ))]

/-- The boundary of the `(j+1)`-dimensional cross-polytope is a combinatorial `j`-sphere. -/
theorem isCombinatorialSphere_crossBoundary (j : ℕ) :
    IsCombinatorialSphere (crossBoundary (j + 1)) j := by
  induction j with
  | zero =>
    rw [← crossBoundary_succ, crossBoundary_zero, bot_join, map_map,
      isCombinatorialSphere_map_iff ((crossEquiv 0).symm.injective.comp Sum.inr_injective)]
    exact isCombinatorialSphere_simplexBoundary (V := (Finset.univ : Finset Bool)) rfl
  | succ j ih =>
    rw [← crossBoundary_succ, isCombinatorialSphere_map_iff (crossEquiv (j + 1)).symm.injective]
    exact ih.join (isCombinatorialSphere_simplexBoundary (V := (Finset.univ : Finset Bool)) rfl)

/-- The polyhedron of the boundary of the `(j+1)`-dimensional cross-polytope is homeomorphic to
the round `j`-sphere. -/
theorem nonempty_homeomorph_crossBoundary (j : ℕ) :
    Nonempty (Poly (crossBoundary (j + 1)) ≃ₜ Examples.Sphere j) :=
  (isCombinatorialSphere_crossBoundary j).nonempty_homeomorph_sphere (le_top _)

/-- The cross-polytope boundaries are iterated suspensions. -/
theorem stablyEquiv_crossBoundary_succ (j : ℕ) :
    StablyEquiv (suspension (crossBoundary j)) (crossBoundary (j + 1)) :=
  StablyEquiv.of_map_eq (crossEquiv j).symm.toEmbedding (crossBoundary_succ j)

/-- `S⁰` is the boundary of the `1`-dimensional cross-polytope. -/
theorem stablyEquiv_sphereZero_crossBoundary_one :
    StablyEquiv sphereZero (crossBoundary 1) := by
  refine StablyEquiv.trans ?_ (stablyEquiv_crossBoundary_succ 0)
  rw [crossBoundary_zero, suspension, bot_join]
  exact StablyEquiv.of_map_eq Function.Embedding.inr rfl

/-- Relabeling commutes with unions. -/
theorem map_sup {α β : Type*} [DecidableEq β] (A B : PreAbstractSimplicialComplex α) (f : α → β) :
    (A ⊔ B).map f = A.map f ⊔ B.map f := by
  refine SetLike.ext fun s => ?_
  change s ∈ (A ⊔ B).map f ↔ s ∈ A.map f ∨ s ∈ B.map f
  simp only [mem_map_iff]
  constructor
  · rintro ⟨t, ht | ht, rfl⟩
    · exact Or.inl ⟨t, ht, rfl⟩
    · exact Or.inr ⟨t, ht, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨t, Or.inl ht, rfl⟩
    · exact ⟨t, Or.inr ht, rfl⟩

/-- Two distinct points form a zero-sphere. -/
theorem stablyEquiv_two_points {ι : Type} [DecidableEq ι] {u v : ι} (huv : u ≠ v) :
    StablyEquiv (simplex {u} ⊔ simplex {v}) (crossBoundary 1) := by
  refine StablyEquiv.trans ?_ stablyEquiv_sphereZero_crossBoundary_one
  let g : Bool ↪ ι := ⟨fun b => cond b v u, by
    intro a b h; cases a <;> cases b <;> simp_all [eq_comm]⟩
  refine (StablyEquiv.of_map_eq g ?_).symm
  rw [sphereZero_eq, map_sup, map_simplex, map_simplex, Finset.image_singleton,
    Finset.image_singleton]
  rfl

end TopComb.Nerve
