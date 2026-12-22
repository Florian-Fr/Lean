module

public import TopComb.CompactLie.Orthogonal
import TauCeti.Analysis.Matrix.Normal

/-!
# The weights of a compact abelian group on a real vector space

For tom Dieck, *Transformation Groups*, II(5.16), p. 137. Put an invariant Euclidean
structure on the representation and simultaneously diagonalize its complex matrices.
Each diagonal entry is a continuous circle character. The sum of these characters
is the real trace viewed in the complex numbers.
-/

@[expose] public section

noncomputable section

namespace TopComb.TorusWeights

open Matrix

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

private theorem orthogonal_weights {n : Type*} [Fintype n] [DecidableEq n]
    (ψ : G →* Matrix.orthogonalGroup n ℝ) (hψ : Continuous ψ) :
    ∃ χ : n → G →ₜ* Circle, ∀ g, ((ψ g : Matrix n n ℝ).trace : ℂ) = ∑ i, (χ i g : ℂ) := by
  let A (g : G) := (ψ g : Matrix n n ℝ).map Complex.ofRealHom
  have hA (g : G) : A g ∈ unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    unfold A
    rw [← Matrix.conjTranspose_map _ (fun z => by simp), ← Matrix.map_mul,
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp (ψ g).2,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have ha (g h : G) : A (g * h) = A g * A h := by
    unfold A
    rw [map_mul, Submonoid.coe_mul, Matrix.map_mul]
  have h1 : A 1 = 1 := by
    unfold A
    rw [map_one, Submonoid.coe_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have hnormal (g : G) : IsStarNormal (A g) :=
    ⟨(Matrix.mem_unitaryGroup_iff'.mp (hA g)).trans (Matrix.mem_unitaryGroup_iff.mp (hA g)).symm⟩
  obtain ⟨U, hU, d, hd⟩ := TauCeti.exists_mem_unitaryGroup_forall_star_mul_mul_eq_diagonal A
    hnormal (fun g h _ => (ha g h).symm.trans ((congrArg A (mul_comm g h)).trans (ha h g)))
  have unit (g : G) (i : n) : d g i ∈ unitary ℂ := by
    apply Pi.mem_unitary_iff.mp
    apply Matrix.diagonal_mem_unitary.mp
    rw [← hd]
    exact (unitary _).mul_mem ((unitary _).mul_mem (Unitary.star_mem hU) (hA g)) hU
  have hd1 : d 1 = fun _ => 1 := by
    apply Matrix.diagonal_injective
    rw [← hd, h1, mul_one, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.diagonal_one]
  have hdm (g h : G) : d (g * h) = fun i => d g i * d h i := by
    apply Matrix.diagonal_injective
    rw [← Matrix.diagonal_mul_diagonal, ← hd, ← hd, ← hd, ha,
      mul_assoc (star U * A g) U, ← mul_assoc U, ← mul_assoc U,
      Matrix.mem_unitaryGroup_iff.mp hU, one_mul, mul_assoc, mul_assoc, mul_assoc]
  have hc : Continuous A := by
    refine continuous_matrix fun i j => ?_
    exact Complex.continuous_ofReal.comp <|
      (continuous_subtype_val.comp hψ).matrix_elem i j
  have hdc (i : n) : Continuous fun g => d g i := by
    have he : (fun g => d g i) = fun g => (star U * A g * U) i i := by
      funext g
      rw [hd, diagonal_apply_eq]
    rw [he]
    exact ((continuous_const.mul hc).mul continuous_const).matrix_elem i i
  let χ (i : n) : G →ₜ* Circle :=
    { toFun := fun g => ⟨d g i, mem_sphere_zero_iff_norm.mpr
        (CStarRing.norm_of_mem_unitary (unit g i))⟩
      map_one' := Subtype.ext (congrFun hd1 i)
      map_mul' := fun g h => Subtype.ext (congrFun (hdm g h) i)
      continuous_toFun := (hdc i).subtype_mk _ }
  refine ⟨χ, fun g => ?_⟩
  change Complex.ofRealHom _ = ∑ i, d g i
  rw [AddMonoidHom.map_trace, ← Matrix.trace_diagonal, ← hd, Matrix.trace_mul_cycle,
    Matrix.mem_unitaryGroup_iff.mp hU, one_mul]

variable [IsTopologicalGroup G] [CompactSpace G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The trace of a finite-dimensional real representation of a compact abelian group
is the sum of its complex weights, counted with multiplicity. -/
theorem exists_weights (π : ContRepresentation ℝ G V) (hπ : Continuous π) :
    ∃ χ : Fin (Module.finrank ℝ V) → G →ₜ* Circle, ∀ g,
      (π.toRepresentation.character g : ℂ) = ∑ i, (χ i g : ℂ) := by
  obtain ⟨e, ψ, hψ, he⟩ := exists_orthogonalHom_of_contRepresentation π hπ
  obtain ⟨χ, hχ⟩ := orthogonal_weights ψ hψ
  refine ⟨χ, fun g => ?_⟩
  have hh : e.toLinearEquiv.conj ((π.toRepresentation) g) =
      Matrix.toEuclideanLin (ψ g : Matrix (Fin _) (Fin _) ℝ) := by
    apply LinearMap.ext
    intro v
    obtain ⟨v, rfl⟩ := e.surjective v
    rw [he]
    simp [LinearEquiv.conj_apply]
    rfl
  rw [← hχ, Representation.character, ← LinearMap.trace_conj' _ e.toLinearEquiv,
    hh, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]

end TopComb.TorusWeights
