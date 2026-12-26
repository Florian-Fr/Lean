module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TopComb.Equivariant
public import TopComb.PolyhedralProducts.DiskSphere

/-!
# Moment-angle complexes

For a simplicial complex `K` on a finite set `ι`, the moment-angle complex is `Z_K = (D², S¹)^K`, a
subspace of `ℂ^ι`, and the real moment-angle complex is `(D¹, S⁰)^K`, a subspace of `ℝ^ι`.

## Main definitions and statements

* `TopComb.PolyhedralProducts.momentAngleComplex K`, `realMomentAngleComplex K`.
* The torus `(S¹)^ι` acts on `Z_K` and the group `{1, -1}^ι` acts on the real moment-angle complex,
  coordinate by coordinate, continuously. More generally a product of groups `G i` that act on the
  normed spaces `E i` by norm-preserving maps acts on `(D, S)^K` (`diskSphereSub`) and on the
  complement of the coordinate subspaces (`complementSub`).
* `equivariantComplementEquiv`: the inclusion of `(D, S)^K` into the complement of the coordinate
  subspaces is an equivariant homotopy equivalence. For `Z_K` this is
  `momentAngleComplementEquiv`, and for the real moment-angle complex
  `realMomentAngleComplementEquiv`.
* `momentAngleBoundaryHomeomorph`: if `K` is the boundary of the simplex with `n` vertices, then
  `Z_K ≅ S^{2n-1}`; the real moment-angle complex is `S^{n-1}`
  (`realMomentAngleBoundaryHomeomorph`).
* `squareHomeomorph`: **example.** For the square, `Z_K ≅ S³ × S³`; the real moment-angle complex is
  the torus `S¹ × S¹` (`realSquareHomeomorph`).

## References

* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Chapter 4.
* M. W. Davis, T. Januszkiewicz, *Convex polytopes, Coxeter orbifolds and torus actions*, Duke
  Math. J. 62 (1991), 417–451.
-/

@[expose] public section

open Set Topology Metric PreAbstractSimplicialComplex

namespace TopComb.PolyhedralProducts

/-! ### Actions -/

section Action

variable {ι : Type*} (K : PreAbstractSimplicialComplex ι) {G E : ι → Type*} [∀ i, Group (G i)]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, MulAction (G i) (E i)]

/-- A product of groups `G i` that act on the spaces `E i` by norm-preserving maps acts on
`(D, S)^K`. -/
def diskSphereSub (h : ∀ i (g : G i) (x : E i), ‖g • x‖ = ‖x‖) :
    SubMulAction (∀ i, G i) (∀ i, E i) where
  carrier := diskSphereProduct K E
  smul_mem' g _ hz := map_mem_diskSphereProduct (φ := fun i x => g i • x) (fun i => h i (g i)) hz

/-- A product of groups `G i` that act on the spaces `E i` by norm-preserving maps acts on the
complement of the coordinate subspaces of the nonfaces of `K`. -/
def complementSub (h : ∀ i (g : G i) (x : E i), ‖g • x‖ = ‖x‖) :
    SubMulAction (∀ i, G i) (∀ i, E i) where
  carrier := coordinateComplement K E
  smul_mem' g _ hz :=
    map_mem_coordinateComplement (φ := fun i x => g i • x) (fun i => h i (g i)) hz

theorem continuousSMul_diskSphereSub [∀ i, TopologicalSpace (G i)]
    [∀ i, ContinuousSMul (G i) (E i)] (h : ∀ i (g : G i) (x : E i), ‖g • x‖ = ‖x‖) :
    ContinuousSMul (∀ i, G i) (diskSphereSub K h) :=
  ⟨(continuous_pi fun i => ((continuous_apply i).comp continuous_fst).smul
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

variable [Fintype ι] [∀ i, NormedSpace ℝ (E i)] [∀ i, SMulCommClass ℝ (G i) (E i)]

variable {K} in
/-- The deformation of the complement of the coordinate subspaces is equivariant. -/
theorem complementDeformation_smul (h : ∀ i (g : G i) (x : E i), ‖g • x‖ = ‖x‖)
    (g : ∀ i, G i) (t : unitInterval) (z : complementSub K h) :
    (complementDeformation K E (t, (g • z : complementSub K h))).1 =
      g • (complementDeformation K E (t, z)).1 := by
  funext i
  have h₁ := retractionFactor_map (K := K) (φ := fun i (x : E i) => g i • x)
    (fun i => h i (g i)) z.1 i
  change (1 - (t : ℝ) + t * retractionFactor K (fun i => g i • z.1 i) i) • g i • z.1 i =
    g i • ((1 - (t : ℝ) + t * retractionFactor K z.1 i) • z.1 i)
  rw [h₁, smul_comm]

variable {K} in
/-- The retraction of the complement of the coordinate subspaces is equivariant. -/
theorem complementRetraction_smul (h : ∀ i (g : G i) (x : E i), ‖g • x‖ = ‖x‖)
    (g : ∀ i, G i) (z : complementSub K h) :
    (complementRetraction K E (g • z : complementSub K h)).1 =
      g • (complementRetraction K E z).1 := by
  funext i
  have h₁ := retractionFactor_map (K := K) (φ := fun i (x : E i) => g i • x)
    (fun i => h i (g i)) z.1 i
  change retractionFactor K (fun i => g i • z.1 i) i • g i • z.1 i =
    g i • (retractionFactor K z.1 i • z.1 i)
  rw [h₁, smul_comm]

/-- **The inclusion of `(D, S)^K` into the complement of the coordinate subspaces is an equivariant
homotopy equivalence** for products of groups that act by norm-preserving maps. -/
noncomputable def equivariantComplementEquiv (h : ∀ i (g : G i) (x : E i), ‖g • x‖ = ‖x‖) :
    EquivariantHomotopyEquiv (∀ i, G i) (diskSphereSub K h) (complementSub K h) where
  toFun := ⟨ContinuousMap.inclusion diskSphereProduct_subset, fun _ _ => rfl⟩
  invFun := ⟨complementRetraction K E, fun g z => Subtype.ext (complementRetraction_smul h g z)⟩
  left_inv := by
    refine ⟨⟨ContinuousMap.Homotopy.refl _ |>.cast ?_ rfl, fun _ _ _ => rfl⟩⟩
    exact ContinuousMap.ext fun z => Subtype.ext (complementRetraction_eq_self
      (z := ⟨z.1, diskSphereProduct_subset z.2⟩) z.2).symm
  right_inv := EquivariantHomotopic.symm ⟨⟨complementDeformation K E, fun t g z =>
    Subtype.ext (complementDeformation_smul h g t z)⟩⟩

end Action

/-! ### The moment-angle complex and the real moment-angle complex -/

section MomentAngle

variable {ι : Type*} (K : PreAbstractSimplicialComplex ι)

/-- **The moment-angle complex** `Z_K = (D², S¹)^K`, as a subspace of `ℂ^ι`. -/
noncomputable abbrev momentAngleComplex : Set (ι → ℂ) := diskSphereProduct K fun _ => ℂ

/-- **The real moment-angle complex** `(D¹, S⁰)^K`, as a subspace of `ℝ^ι`. -/
abbrev realMomentAngleComplex : Set (ι → ℝ) := diskSphereProduct K fun _ => ℝ

theorem norm_units_smul (g : ℤˣ) (x : ℝ) : ‖g • x‖ = ‖x‖ := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> simp [Units.smul_def]

/-- The torus `(S¹)^ι` acts on the moment-angle complex coordinate by coordinate. -/
noncomputable instance : MulAction (ι → Circle) (momentAngleComplex K) :=
  (diskSphereSub (G := fun _ => Circle) (E := fun _ => ℂ) K fun _ => Circle.norm_smul).mulAction'

/-- The torus `(S¹)^ι` acts on the complement of the coordinate subspaces of `ℂ^ι`. -/
noncomputable instance : MulAction (ι → Circle) (coordinateComplement K fun _ => ℂ) :=
  (complementSub (G := fun _ => Circle) (E := fun _ => ℂ) K fun _ => Circle.norm_smul).mulAction'

/-- The group `{1, -1}^ι` acts on the real moment-angle complex coordinate by coordinate. -/
noncomputable instance : MulAction (ι → ℤˣ) (realMomentAngleComplex K) :=
  (diskSphereSub (G := fun _ => ℤˣ) (E := fun _ => ℝ) K fun _ => norm_units_smul).mulAction'

/-- The group `{1, -1}^ι` acts on the complement of the coordinate subspaces of `ℝ^ι`. -/
noncomputable instance : MulAction (ι → ℤˣ) (coordinateComplement K fun _ => ℝ) :=
  (complementSub (G := fun _ => ℤˣ) (E := fun _ => ℝ) K fun _ => norm_units_smul).mulAction'

variable {K} in
@[simp]
theorem smul_momentAngleComplex_apply (g : ι → Circle) (z : momentAngleComplex K) (i : ι) :
    (g • z).1 i = g i * z.1 i := rfl

variable {K} in
@[simp]
theorem smul_realMomentAngleComplex_apply (g : ι → ℤˣ) (z : realMomentAngleComplex K) (i : ι) :
    (g • z).1 i = g i • z.1 i := rfl

instance : ContinuousSMul (ι → Circle) (momentAngleComplex K) :=
  continuousSMul_diskSphereSub (G := fun _ => Circle) (E := fun _ => ℂ) K fun _ => Circle.norm_smul

instance : ContinuousConstSMul (ι → ℤˣ) (realMomentAngleComplex K) :=
  ⟨fun g => (continuous_pi fun i => (show Continuous fun x : ℝ => g i • x from
    (continuous_const_smul ((g i : ℤˣ) : ℤ))).comp
      ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _⟩

/-- **The moment-angle complex is `(S¹)^ι`-equivariantly homotopy equivalent to the complement of
the coordinate subspaces** `{z | z i = 0 for i ∈ σ}` of `ℂ^ι`, where `σ` runs through the nonfaces.
-/
noncomputable def momentAngleComplementEquiv [Fintype ι] :
    EquivariantHomotopyEquiv (ι → Circle) (momentAngleComplex K)
      (coordinateComplement K fun _ => ℂ) :=
  equivariantComplementEquiv (G := fun _ => Circle) (E := fun _ => ℂ) K fun _ => Circle.norm_smul

/-- **The real moment-angle complex is `{1, -1}^ι`-equivariantly homotopy equivalent to the
complement of the coordinate subspaces** `{z | z i = 0 for i ∈ σ}` of `ℝ^ι`, where `σ` runs through
the nonfaces. -/
noncomputable def realMomentAngleComplementEquiv [Fintype ι] :
    EquivariantHomotopyEquiv (ι → ℤˣ) (realMomentAngleComplex K)
      (coordinateComplement K fun _ => ℝ) :=
  equivariantComplementEquiv (G := fun _ => ℤˣ) (E := fun _ => ℝ) K fun _ => norm_units_smul

/-- **The moment-angle complex of the boundary of the simplex with `n` vertices is the sphere of
dimension `2n - 1`**, the unit sphere of `ℝ^{2n}`. -/
noncomputable def momentAngleBoundaryHomeomorph (n : ℕ) [NeZero n] :
    momentAngleComplex (simplexBoundary (Finset.univ : Finset (Fin n))) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (2 * n))) 1 :=
  diskSphereBoundaryHomeomorph (by simp [mul_comm])

/-- The real moment-angle complex of the boundary of the simplex with `n` vertices is the sphere of
dimension `n - 1`, the unit sphere of `ℝ^n`. -/
noncomputable def realMomentAngleBoundaryHomeomorph (n : ℕ) [NeZero n] :
    realMomentAngleComplex (simplexBoundary (Finset.univ : Finset (Fin n))) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  diskSphereBoundaryHomeomorph (by simp)

/-! ### The square -/

/-- The square: the join of two copies of the boundary of an edge. Its vertices are `inl 0`,
`inl 1`, `inr 0`, `inr 1`, and its edges join the vertices `inl i` and `inr j`. -/
def square : PreAbstractSimplicialComplex (Fin 2 ⊕ Fin 2) :=
  PreAbstractSimplicialComplex.join (simplexBoundary Finset.univ) (simplexBoundary Finset.univ)

/-- A nonempty set of vertices is a face of the square if and only if it contains neither
`{inl 0, inl 1}` nor `{inr 0, inr 1}`. -/
theorem mem_square {σ : Finset (Fin 2 ⊕ Fin 2)} :
    σ ∈ square ↔ σ.Nonempty ∧ ¬ {.inl 0, .inl 1} ⊆ σ ∧ ¬ {.inr 0, .inr 1} ⊆ σ := by
  have key : ∀ σ : Finset (Fin 2 ⊕ Fin 2), (σ.Nonempty ∧
      (σ.toLeft = ∅ ∨ σ.toLeft.Nonempty ∧ σ.toLeft ⊂ Finset.univ) ∧
      (σ.toRight = ∅ ∨ σ.toRight.Nonempty ∧ σ.toRight ⊂ Finset.univ)) ↔
      σ.Nonempty ∧ ¬ {.inl 0, .inl 1} ⊆ σ ∧ ¬ {.inr 0, .inr 1} ⊆ σ := by decide
  rw [square, mem_join_iff, mem_simplexBoundary, mem_simplexBoundary]
  exact key σ

/-- **Example.** The moment-angle complex of the square is `S³ × S³`. -/
noncomputable def squareHomeomorph : momentAngleComplex square ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  (diskSphereJoinHomeomorph _ _ fun _ => ℂ).trans
    ((momentAngleBoundaryHomeomorph 2).prodCongr (momentAngleBoundaryHomeomorph 2))

/-- **Example.** The real moment-angle complex of the square is the torus `S¹ × S¹`. -/
noncomputable def realSquareHomeomorph : realMomentAngleComplex square ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (diskSphereJoinHomeomorph _ _ fun _ => ℝ).trans
    ((realMomentAngleBoundaryHomeomorph 2).prodCongr (realMomentAngleBoundaryHomeomorph 2))

end MomentAngle

end TopComb.PolyhedralProducts
