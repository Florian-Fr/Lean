module

public import TopComb.KTheory.IsolatedFixedPoints.TubeClasses
public import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Continuous gradings of the Clifford module

* A continuous frame of real subspaces of even dimension gives a continuous family of gradings
  (`TopComb.Clifford.exists_continuous_isGrading`).
* A grading of the Clifford module of `ℂ × ℂⁿ` for a subspace `ℂ × T` is the double of a
  grading for `T` (`TopComb.Clifford.IsGrading.lowMat`), and a grading for a subspace `0 × T` has
  the form `ω ⊗ σ₃` for a grading `ω` for `T`
  (`TopComb.Clifford.IsGrading.exists_eq_kronecker_sigma`).
* A continuous family of gradings for an invariant family of subspaces over a connected space with
  an action of the group of order 3 is equivariant (`TopComb.tubeRep_mul_grading`).
-/

@[expose] public section

noncomputable section

open Topology Matrix Complex
open scoped Kronecker InnerProductSpace

namespace TopComb

open Clifford

namespace Clifford

/-! ### Frames -/

/-- **Gradings of a framed family of subspaces.** For a continuous family of linearly independent
vectors, of even number, there is a continuous family of gradings for the spans. -/
theorem exists_continuous_isGrading {X : Type*} [TopologicalSpace X] {n k : ℕ} (hk : Even k)
    {f : Fin k → X → EuclideanSpace ℂ (Fin n)} (hf : ∀ i, Continuous (f i))
    (hli : ∀ x, LinearIndependent ℝ fun i ↦ f i x) :
    ∃ Ω : X → Matrix (Index n) (Index n) ℂ, Continuous Ω ∧
      ∀ x, IsGrading (Submodule.span ℝ (Set.range fun i ↦ f i x)) (Ω x) := by
  obtain ⟨μ, hμ⟩ := exists_mul_self_mul_neg_one_pow (squareSign k)
  let e (x : X) (i : Fin k) := InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ f i x) i
  have he (i) : Continuous fun x ↦ e x i :=
    Continuous.gramSchmidtNormed i (fun j _ ↦ hf j) fun x ↦ (hli x).linearIndepOn _
  have ho (x) : Orthonormal ℝ (e x) := InnerProductSpace.gramSchmidtNormed_orthonormal (hli x)
  have hc : Continuous fun x ↦ cprod (List.ofFn (e x)) := by
    have h (x) : cprod (List.ofFn (e x)) = (List.ofFn fun i ↦ cl (e x i)).prod := by
      rw [cprod, List.map_ofFn]
      rfl
    refine Continuous.congr ?_ fun x ↦ (h x).symm
    simp only [List.ofFn_eq_map]
    exact continuous_list_prod _ fun i _ ↦ continuous_cl.comp (he i)
  refine ⟨fun x ↦ μ • (gam n * cprod (List.ofFn (e x))),
    (continuous_const.matrix_mul hc).const_smul μ, fun x ↦ ?_⟩
  have h1 : (List.ofFn (e x)).Pairwise fun v w ↦ ⟪v, w⟫_ℝ = 0 :=
    List.pairwise_ofFn.2 fun i j hij ↦ (ho x).2 hij.ne
  have h2 : ∀ v ∈ List.ofFn (e x), ‖v‖ = 1 := by
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
    exact (ho x).1 i
  have h3 : {v | v ∈ List.ofFn (e x)} = Set.range (e x) := Set.ext fun v ↦ List.mem_ofFn
  have h4 := isGrading_smul_gam_mul_cprod h1 (by rwa [List.length_ofFn])
    (by rw [cprod_mul_self h1 h2, List.length_ofFn]) hμ
  rwa [h3, InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt] at h4

/-! ### Doubles -/

variable {A : ℕ}

theorem cl_consVec (z : ℂ) (v : EuclideanSpace ℂ (Fin A)) :
    cl (consVec z v) = (dbl (cl v) z : Matrix (Index A × Fin 2) (Index A × Fin 2) ℂ) := pre_succ _

theorem cl_consVec_zero_left (v : EuclideanSpace ℂ (Fin A)) :
    cl (consVec 0 v) = (cl v ⊗ₖ sigma : Matrix (Index A × Fin 2) (Index A × Fin 2) ℂ) := by
  have h : off 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [off]
  rw [cl_consVec, dbl, h, kronecker_zero, add_zero]

theorem kronecker_one_cancel {ι : Type*} {A B : Matrix ι ι ℂ}
    (h : A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) = B ⊗ₖ 1) : A = B := by
  ext i j
  simpa using congrFun (congrFun h (i, 0)) (j, 0)

/-- A matrix of the Clifford module of `ℂ × ℂᴬ` as a matrix of the double. -/
def asDouble (Ω : Matrix (Index (A + 1)) (Index (A + 1)) ℂ) :
    Matrix (Index A × Fin 2) (Index A × Fin 2) ℂ := Ω

theorem asDouble_comm {Ω : Matrix (Index (A + 1)) (Index (A + 1)) ℂ}
    {w : EuclideanSpace ℂ (Fin (A + 1))} {M : Matrix (Index A × Fin 2) (Index A × Fin 2) ℂ}
    (hM : cl w = M) (h : Ω * cl w = cl w * Ω) : asDouble Ω * M = M * asDouble Ω := by
  subst hM
  exact h

theorem asDouble_anticomm {Ω : Matrix (Index (A + 1)) (Index (A + 1)) ℂ}
    {w : EuclideanSpace ℂ (Fin (A + 1))} {M : Matrix (Index A × Fin 2) (Index A × Fin 2) ℂ}
    (hM : cl w = M) (h : Ω * cl w = -(cl w * Ω)) : asDouble Ω * M = -(M * asDouble Ω) := by
  subst hM
  exact h

theorem neg_kronecker' {ι : Type*} (X : Matrix ι ι ℂ) (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (-X) ⊗ₖ Y = -(X ⊗ₖ Y) := by
  ext i j
  simp

/-- The first block of a matrix of the double. -/
def lowMat (Ω : Matrix (Index (A + 1)) (Index (A + 1)) ℂ) : Matrix (Index A) (Index A) ℂ :=
  (asDouble Ω).submatrix (fun i ↦ (i, 0)) fun i ↦ (i, 0)

theorem continuous_lowMat : Continuous (lowMat (A := A)) :=
  continuous_matrix fun i j ↦
    (continuous_id (X := Matrix (Index A × Fin 2) (Index A × Fin 2) ℂ)).matrix_elem (i, 0) (j, 0)

/-- A grading for `ℂ × T` is the double of a grading for `T`. -/
theorem IsGrading.lowMat {T : Submodule ℝ (EuclideanSpace ℂ (Fin A))}
    {T' : Submodule ℝ (EuclideanSpace ℂ (Fin (A + 1)))}
    {Ω : Matrix (Index (A + 1)) (Index (A + 1)) ℂ} (h : IsGrading T' Ω)
    (h1 : ∀ z, consVec z 0 ∈ T') (h2 : ∀ v ∈ T, consVec 0 v ∈ T')
    (h3 : ∀ v ∈ Tᗮ, consVec 0 v ∈ T'ᗮ) : IsGrading T (lowMat Ω) := by
  have h4 : asDouble Ω = Clifford.lowMat Ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    refine exists_eq_kronecker_one fun z ↦ ?_
    exact asDouble_comm (cl_consVec_zero z) (h.mul_cl _ (h1 z))
  refine ⟨kronecker_one_cancel ?_, fun v hv ↦ kronecker_left_cancel ?_,
    fun v hv ↦ kronecker_left_cancel ?_⟩
  · have h5 : asDouble Ω * asDouble Ω = 1 := h.mul_self
    rw [h4, ← mul_kronecker_mul, Matrix.one_mul] at h5
    rw [h5, one_kronecker_one]
  · have h5 := asDouble_comm (cl_consVec_zero_left v) (h.mul_cl _ (h2 v hv))
    rw [h4, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] at h5
    exact h5
  · have h5 := asDouble_anticomm (cl_consVec_zero_left v) (h.mul_cl_orthogonal _ (h3 v hv))
    rw [h4, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      ← neg_kronecker'] at h5
    exact h5

/-- A grading for `0 × T` has the form `ω ⊗ σ₃` for a grading `ω` for `T`. -/
theorem IsGrading.exists_eq_kronecker_sigma {T : Submodule ℝ (EuclideanSpace ℂ (Fin A))}
    {T' : Submodule ℝ (EuclideanSpace ℂ (Fin (A + 1)))}
    {Ω : Matrix (Index (A + 1)) (Index (A + 1)) ℂ} (h : IsGrading T' Ω)
    (h1 : ∀ z, consVec z 0 ∈ T'ᗮ) (h2 : ∀ v ∈ T, consVec 0 v ∈ T')
    (h3 : ∀ v ∈ Tᗮ, consVec 0 v ∈ T'ᗮ) : ∃ ω : Matrix (Index A) (Index A) ℂ,
      Ω = (ω ⊗ₖ sigma : Matrix (Index A × Fin 2) (Index A × Fin 2) ℂ) ∧ IsGrading T ω := by
  let S : Matrix (Index A × Fin 2) (Index A × Fin 2) ℂ := 1 ⊗ₖ sigma
  have hS : S * S = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, sigma_mul_self, one_kronecker_one]
  obtain ⟨ω, hω⟩ : ∃ ω : Matrix (Index A) (Index A) ℂ, asDouble Ω * S = ω ⊗ₖ 1 := by
    refine ⟨_, exists_eq_kronecker_one fun z ↦ ?_⟩
    have h5 := asDouble_anticomm (cl_consVec_zero z) (h.mul_cl_orthogonal _ (h1 z))
    have h6 : S * ((1 : Matrix (Index A) (Index A) ℂ) ⊗ₖ off z) =
        -(((1 : Matrix (Index A) (Index A) ℂ) ⊗ₖ off z) * S) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, sigma_mul_off, Matrix.one_mul]
      ext i j
      simp
    rw [Matrix.mul_assoc, h6, Matrix.mul_neg, ← Matrix.mul_assoc, h5, Matrix.neg_mul, neg_neg,
      Matrix.mul_assoc]
  have h4 : asDouble Ω = ω ⊗ₖ sigma := by
    rw [← Matrix.mul_one (asDouble Ω), ← hS, ← Matrix.mul_assoc, hω, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul]
  refine ⟨ω, h4, kronecker_one_cancel ?_, fun v hv ↦ kronecker_one_cancel ?_,
    fun v hv ↦ kronecker_one_cancel ?_⟩
  · have h5 : asDouble Ω * asDouble Ω = 1 := h.mul_self
    rw [h4, ← mul_kronecker_mul, sigma_mul_self] at h5
    rw [h5, one_kronecker_one]
  · have h5 := asDouble_comm (cl_consVec_zero_left v) (h.mul_cl _ (h2 v hv))
    rwa [h4, ← mul_kronecker_mul, ← mul_kronecker_mul, sigma_mul_self] at h5
  · have h5 := asDouble_anticomm (cl_consVec_zero_left v) (h.mul_cl_orthogonal _ (h3 v hv))
    rwa [h4, ← mul_kronecker_mul, ← mul_kronecker_mul, sigma_mul_self, ← neg_kronecker'] at h5

end Clifford

/-! ### Equivariance -/

variable {G : Type*} [Group G] {χ : G →* ℂ} {A : ℕ}

/-- The action on `ℂ × ℂᴬ` by linear isometries. -/
def wtIsometry (hχ : ∀ g, ‖χ g‖ = 1) (g : G) :
    EuclideanSpace ℂ (Fin (A + 1)) →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (A + 1)) where
  toFun := wtVec χ g
  map_add' _ _ := PiLp.ext fun _ ↦ mul_add _ _ _
  map_smul' r u := PiLp.ext fun i ↦ by
    change _ * ((r : ℂ) * u i) = (r : ℂ) * (_ * u i)
    ring
  norm_map' := norm_wtVec hχ g

theorem inner_wtVec (hχ : ∀ g, ‖χ g‖ = 1) (g : G) (u v : EuclideanSpace ℂ (Fin (A + 1))) :
    ⟪wtVec χ g u, wtVec χ g v⟫_ℝ = ⟪u, v⟫_ℝ := by
  have h := (wtIsometry (A := A) hχ g).inner_map_map u v
  exact h

theorem wtVec_inv (g : G) (u : EuclideanSpace ℂ (Fin (A + 1))) :
    wtVec χ g (wtVec χ g⁻¹ u) = u := by
  rw [TubeDatum.wtVec_wtVec, mul_inv_cancel, TubeDatum.wtVec_one]

theorem wtVec_mem_orthogonal (hχ : ∀ g, ‖χ g‖ = 1) {g : G}
    {T T' : Submodule ℝ (EuclideanSpace ℂ (Fin (A + 1)))} (h : ∀ u ∈ T, wtVec χ g u ∈ T')
    {w : EuclideanSpace ℂ (Fin (A + 1))} (hw : w ∈ T'ᗮ) : wtVec χ g⁻¹ w ∈ Tᗮ := by
  intro u hu
  rw [← inner_wtVec hχ g, wtVec_inv]
  exact hw _ (h u hu)

/-- The conjugate of a grading by the action of `g`. -/
theorem isGrading_conj (hχ : ∀ g, ‖χ g‖ = 1) {g : G}
    {T T' : Submodule ℝ (EuclideanSpace ℂ (Fin (A + 1)))} (h : ∀ u ∈ T, wtVec χ g u ∈ T')
    (h' : ∀ u ∈ T', wtVec χ g⁻¹ u ∈ T) {Ω : Matrix (Index (A + 1)) (Index (A + 1)) ℂ}
    (hΩ : IsGrading T Ω) : IsGrading T' (tubeRep χ A g * Ω * tubeRep χ A g⁻¹) := by
  have h1 : tubeRep χ A g⁻¹ * tubeRep χ A g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h2 : tubeRep χ A g * tubeRep χ A g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h3 (w : EuclideanSpace ℂ (Fin (A + 1))) :
      tubeRep χ A g * cl (wtVec χ g⁻¹ w) = cl w * tubeRep χ A g := by
    rw [tubeRep_mul_cl hχ, wtVec_inv]
  refine ⟨?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (tubeRep χ A g⁻¹),
      ← Matrix.mul_assoc (tubeRep χ A g⁻¹), h1, Matrix.one_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ Ω Ω, hΩ.mul_self, Matrix.mul_one, h2]
  · rw [Matrix.mul_assoc, tubeRep_mul_cl hχ, ← Matrix.mul_assoc, Matrix.mul_assoc _ Ω,
      hΩ.mul_cl _ (h' w hw), ← Matrix.mul_assoc, h3, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, tubeRep_mul_cl hχ, ← Matrix.mul_assoc, Matrix.mul_assoc _ Ω,
      hΩ.mul_cl_orthogonal _ (wtVec_mem_orthogonal hχ h hw), Matrix.mul_neg, Matrix.neg_mul,
      ← Matrix.mul_assoc, h3, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-- **Continuous gradings are equivariant.** Let `G` be a group of order 3 which acts on the
connected space `X`, and let `T` be an invariant family of subspaces of `ℂ × ℂᴬ`. Every continuous
family of gradings for `T` is equivariant. -/
theorem tubeRep_mul_grading {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (h3 : Nat.card G = 3) (hχ : ∀ g, ‖χ g‖ = 1)
    {T : X → Submodule ℝ (EuclideanSpace ℂ (Fin (A + 1)))}
    (hT : ∀ (g : G) x, ∀ u ∈ T x, wtVec χ g u ∈ T (g • x))
    {Ω : X → Matrix (Index (A + 1)) (Index (A + 1)) ℂ} (hc : Continuous Ω)
    (hΩ : ∀ x, IsGrading (T x) (Ω x)) (g : G) (x : X) :
    tubeRep χ A g * Ω x = Ω (g • x) * tubeRep χ A g := by
  let R := tubeRep χ A
  have h1 : R g⁻¹ * R g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h2 (y : X) : R g * Ω y * R g⁻¹ = Ω (g • y) ∨ R g * Ω y * R g⁻¹ = -Ω (g • y) :=
    (isGrading_conj hχ (hT g y) (fun u hu ↦ by simpa using hT g⁻¹ (g • y) u hu)
      (hΩ y)).eq_or_eq_neg (hΩ (g • y))
  have h4 {ε : ℂ} {y : X} (h : R g * Ω y * R g⁻¹ = ε • Ω (g • y)) :
      R g * Ω y = ε • (Ω (g • y) * R g) := by
    rw [← Matrix.smul_mul, ← h, Matrix.mul_assoc, h1, Matrix.mul_one]
  have hne (y : X) : Ω y ≠ -Ω y := by
    intro h
    have h5 : Ω y = 0 := by
      ext i j
      exact self_eq_neg.1 (congrFun (congrFun h i) j)
    have h6 := (hΩ y).mul_self
    rw [h5, Matrix.mul_zero] at h6
    exact zero_ne_one h6
  have hc1 : Continuous fun y ↦ R g * Ω y * R g⁻¹ :=
    (continuous_const.matrix_mul hc).matrix_mul continuous_const
  have hc2 : Continuous fun y ↦ Ω (g • y) := hc.comp (continuous_const_smul g)
  have h5 : IsClopen {y | R g * Ω y * R g⁻¹ = Ω (g • y)} := by
    refine ⟨isClosed_eq hc1 hc2, ?_⟩
    have h6 : {y | R g * Ω y * R g⁻¹ = Ω (g • y)} = {y | R g * Ω y * R g⁻¹ = -Ω (g • y)}ᶜ := by
      ext y
      refine ⟨fun h h' ↦ hne (g • y) (h.symm.trans h'), fun h ↦ (h2 y).resolve_right h⟩
    rw [h6]
    exact (isClosed_eq hc1 hc2.neg).isOpen_compl
  rcases isClopen_iff.1 h5 with h6 | h6
  · exfalso
    have h7 (y : X) : R g * Ω y = (-1 : ℂ) • (Ω (g • y) * R g) := by
      refine h4 (((h2 y).resolve_left fun h ↦ ?_).trans (neg_one_smul _ _).symm)
      exact (Set.ext_iff.1 h6 y).1 h
    have h8 : g ^ 3 = 1 := h3 ▸ pow_card_eq_one'
    have h9 (y : X) : R g * Ω y = -(Ω (g • y) * R g) := (h7 y).trans (neg_one_smul _ _)
    have h10 : R (g ^ 3) * Ω x = -(Ω (g ^ 3 • x) * R (g ^ 3)) := by
      rw [pow_three, map_mul, map_mul, Matrix.mul_assoc, Matrix.mul_assoc, h9, Matrix.mul_neg,
        ← Matrix.mul_assoc (R g), h9, Matrix.neg_mul, neg_neg, ← Matrix.mul_assoc (R g),
        ← Matrix.mul_assoc (R g), h9, mul_smul, mul_smul]
      simp only [Matrix.neg_mul, Matrix.mul_assoc]
    rw [h8, map_one, one_smul, Matrix.one_mul, Matrix.mul_one] at h10
    exact hne x h10
  · have h7 : R g * Ω x * R g⁻¹ = (1 : ℂ) • Ω (g • x) :=
      ((Set.ext_iff.1 h6 x).2 trivial).trans (one_smul _ _).symm
    exact (h4 h7).trans (one_smul _ _)

end TopComb
