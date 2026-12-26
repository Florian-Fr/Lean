module

public import TopComb.StellarMoves.Alexander

/-!
# Piecewise linear balls and spheres, and abstract complexes

Whether the space of a finite geometric simplicial complex is a piecewise linear ball or sphere
depends only on the abstract simplicial complex: it is the property of being a combinatorial ball or
sphere. See 11.3 of A. Björner, *Topological methods*, Handbook of Combinatorics (1995).

* `TopComb.ComplexClasses.isPLSphere_space_iff`, `TopComb.ComplexClasses.isPLBall_space_iff`: the
  comparison with combinatorial spheres and balls;
* `TopComb.ComplexClasses.isPLSphere_space_congr`, `TopComb.ComplexClasses.isPLBall_space_congr`:
  geometric complexes with isomorphic abstract complexes.
-/

@[expose] public section

open Geometry PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex

namespace TopComb.ComplexClasses

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {S : SimplicialComplex ℝ E} {T : SimplicialComplex ℝ F} {n : ℕ}

/-- The space of a finite geometric complex is a piecewise linear sphere if and only if the abstract
complex on its vertices is a combinatorial sphere. -/
theorem isPLSphere_space_iff [DecidableEq S.vertices] (hS : S.faces.Finite) :
    IsPLSphere n S.space ↔ IsCombinatorialSphere (vertexComplex S) n := by
  classical
  obtain ⟨_, ⟨e⟩⟩ := Triangulates.nonempty_plEquiv (K := S) (X := S.space) ⟨hS, rfl⟩
  rw [StellarMoves.isCombinatorialSphere_iff_isPLSphere]
  exact ⟨fun ⟨e'⟩ => ⟨e'.trans e.symm⟩, fun ⟨e'⟩ => ⟨e'.trans e⟩⟩

/-- The space of a finite geometric complex is a piecewise linear ball if and only if the abstract
complex on its vertices is a combinatorial ball. -/
theorem isPLBall_space_iff [DecidableEq S.vertices] (hS : S.faces.Finite) :
    IsPLBallE n S.space ↔ IsCombinatorialBall (vertexComplex S) n := by
  classical
  obtain ⟨_, ⟨e⟩⟩ := Triangulates.nonempty_plEquiv (K := S) (X := S.space) ⟨hS, rfl⟩
  rw [StellarMoves.isCombinatorialBall_iff_isPLBall]
  exact ⟨fun ⟨e'⟩ => ⟨e'.trans e.symm⟩, fun ⟨e'⟩ => ⟨e'.trans e⟩⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem map_vertexComplex_eq [DecidableEq T.vertices] (e : S.vertices ≃ T.vertices)
    (h : ∀ σ, σ ∈ vertexComplex S ↔ σ.map e.toEmbedding ∈ vertexComplex T) :
    (vertexComplex S).map e = vertexComplex T := by
  have himg : ∀ σ : Finset S.vertices, σ.image e = σ.map e.toEmbedding := fun σ =>
    (Finset.map_eq_image e.toEmbedding σ).symm
  refine SetLike.ext fun τ => ?_
  rw [mem_map_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rw [himg]
    exact (h σ).1 hσ
  · intro hτ
    have hτ' : (τ.map e.symm.toEmbedding).map e.toEmbedding = τ := by
      rw [Finset.map_map]
      convert Finset.map_refl using 2
      ext x
      simp
    refine ⟨τ.map e.symm.toEmbedding, (h _).2 ?_, (himg _).trans hτ'⟩
    rwa [hτ']

/-- **Piecewise linear spheres and abstract complexes.** If the abstract complexes of two finite
geometric complexes are isomorphic, then the space of one is a piecewise linear sphere if and only
if the space of the other is. -/
theorem isPLSphere_space_congr (hS : S.faces.Finite) (hT : T.faces.Finite)
    (e : S.vertices ≃ T.vertices)
    (h : ∀ σ, σ ∈ vertexComplex S ↔ σ.map e.toEmbedding ∈ vertexComplex T) :
    IsPLSphere n S.space ↔ IsPLSphere n T.space := by
  classical
  rw [isPLSphere_space_iff hS, isPLSphere_space_iff hT, ← map_vertexComplex_eq e h,
    isCombinatorialSphere_map_iff e.injective]

/-- **Piecewise linear balls and abstract complexes.** If the abstract complexes of two finite
geometric complexes are isomorphic, then the space of one is a piecewise linear ball if and only if
the space of the other is. -/
theorem isPLBall_space_congr (hS : S.faces.Finite) (hT : T.faces.Finite)
    (e : S.vertices ≃ T.vertices)
    (h : ∀ σ, σ ∈ vertexComplex S ↔ σ.map e.toEmbedding ∈ vertexComplex T) :
    IsPLBallE n S.space ↔ IsPLBallE n T.space := by
  classical
  rw [isPLBall_space_iff hS, isPLBall_space_iff hT, ← map_vertexComplex_eq e h,
    isCombinatorialBall_map_iff e.injective]

end TopComb.ComplexClasses
