module

public import TopComb.CompactLie.ClassicalGroups

/-!
# Chapter 0, Section 2: the classical groups

Statements of Lemma 0.2.1, Proposition 0.2.2, Theorem 0.2.3 and Corollary 0.2.4 of G. E. Bredon,
*Introduction to Compact Transformation Groups*. `K` is `ℝ` or `ℂ` (p. 5), written as an `RCLike`
field `𝕂`; `M_n(K)` is `Matrix (Fin n) (Fin n) 𝕂` with its product topology, and `e^A` is
Mathlib's `NormedSpace.exp`.

The groups of p. 5 are subsets of `M_n(ℂ)`: `Gl(n, ℂ)` is the set of units, `Sl(n, ℂ)` the
matrices of determinant `1`, `U(n)` and `SU(n)` are Mathlib's `Matrix.unitaryGroup` and
`Matrix.specialUnitaryGroup`, and `O(n, ℂ)`, `SO(n, ℂ)` are the library's
`TopComb.complexOrthogonalGroup` and `TopComb.complexSpecialOrthogonalGroup`, defined by
`Aᵀ A = 1` (equivalent to the book's `A Aᵀ = I` by `TopComb.mem_complexOrthogonalGroup_iff'`;
Mathlib's `Matrix.orthogonalGroup (Fin n) ℂ` uses the conjugation of `ℂ`). The real groups
`Gl(n, ℝ)`, `Sl(n, ℝ)`, `O(n) = O(n, ℝ)` (Mathlib's `Matrix.orthogonalGroup (Fin n) ℝ`) and
`SO(n)` lie in `M_n(ℂ)` through the entrywise inclusion `B ↦ B.map (algebraMap ℝ ℂ)`, and carry
the subspace topology of `M_n(ℂ)`. A matrix `A ∈ M_n(ℂ)` is real if all entries have imaginary
part `0`, and `e^A ∈ Sl(n, ℂ)` is `det e^A = 1`.

In Theorem 0.2.3, "for `A` in a suitable neighborhood of `0`" is one neighbourhood `W` of `0` on
which the four implications are equivalences. In Corollary 0.2.4 the neighbourhoods of `0` in
`T_G` and of `I` in `G` carry the subspace topologies of `M_n(ℂ)`, and the homeomorphism is the
restriction of `exp`.
-/

@[expose] public section

open NormedSpace Matrix Module Topology

namespace CompactTransformationGroups

/-- **Lemma 0.2.1** (p. 7). If `A` and `B` commute, then `e^{A+B} = e^A e^B`. -/
theorem lemma_0_2_1 {𝕂 : Type*} [RCLike 𝕂] {n : ℕ} (A B : Matrix (Fin n) (Fin n) 𝕂)
    (h : Commute A B) : exp (A + B) = exp A * exp B :=
  Matrix.exp_add_of_commute A B h

/-- **Proposition 0.2.2** (p. 8). For `v ∈ Kⁿ` and `A ∈ M_n(K)`, the tangent vector to the curve
`t ↦ e^{tA} v` (`t` real) at `t = 0` is `0` iff `e^{tA} v = v` for all `t`. -/
theorem proposition_0_2_2 {𝕂 : Type*} [RCLike 𝕂] {n : ℕ} (v : Fin n → 𝕂)
    (A : Matrix (Fin n) (Fin n) 𝕂) :
    deriv (fun t : ℝ => exp (t • A) *ᵥ v) 0 = 0 ↔ ∀ t : ℝ, exp (t • A) *ᵥ v = v :=
  TopComb.deriv_exp_smul_mulVec_eq_zero_iff A v

/-- **Theorem 0.2.3** (p. 8). For `A ∈ M_n(ℂ)`: (1) if `A` is real, then `e^A` is real; (2) if `A`
is skew symmetric (`Aᵀ = -A`), then `e^A ∈ O(n, ℂ)`; (3) if `A` is skew Hermitian (`Aᴴ = -A`),
then `e^A ∈ U(n)`; (4) if `A` has trace `0`, then `e^A ∈ Sl(n, ℂ)`. Moreover, for `A` in a
suitable neighbourhood of `0`, the reverse implications all hold. -/
theorem theorem_0_2_3 (n : ℕ) :
    (∀ A : Matrix (Fin n) (Fin n) ℂ, (∀ i j, (A i j).im = 0) → ∀ i j, (exp A i j).im = 0) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℂ, Aᵀ = -A → exp A ∈ TopComb.complexOrthogonalGroup (Fin n)) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℂ, Aᴴ = -A → exp A ∈ unitaryGroup (Fin n) ℂ) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℂ, A.trace = 0 → (exp A).det = 1) ∧
    ∃ W ∈ 𝓝 (0 : Matrix (Fin n) (Fin n) ℂ), ∀ A ∈ W,
      ((∀ i j, (A i j).im = 0) ↔ ∀ i j, (exp A i j).im = 0) ∧
      (Aᵀ = -A ↔ exp A ∈ TopComb.complexOrthogonalGroup (Fin n)) ∧
      (Aᴴ = -A ↔ exp A ∈ unitaryGroup (Fin n) ℂ) ∧
      (A.trace = 0 ↔ (exp A).det = 1) := by
  refine ⟨fun A hA => ?_, fun A => TopComb.exp_mem_complexOrthogonalGroup,
    fun A => TopComb.exp_mem_unitaryGroup, fun A => TopComb.det_exp_eq_one, ?_⟩
  · rw [← TopComb.map_conj_eq_self_iff] at hA ⊢
    exact TopComb.exp_map_conj_eq_self hA
  · obtain ⟨W, hW, hW0, -, hiff⟩ := TopComb.exists_isOpen_exp_iff (m := Fin n)
    refine ⟨W, hW.mem_nhds hW0, fun A hA => ?_⟩
    rw [← TopComb.map_conj_eq_self_iff, ← TopComb.map_conj_eq_self_iff]
    exact hiff A hA

/-- **Corollary 0.2.4** (p. 9) for `G = Gl(n, ℂ)`. There is a real vector subspace `T_G` of
`M_n(ℂ)`, of dimension `2n²`, such that `exp` maps a neighbourhood of `0` in `T_G` homeomorphically
onto a neighbourhood of `I` in `G`. -/
theorem corollary_0_2_4_generalLinear_complex (n : ℕ) :
    let G : Set (Matrix (Fin n) (Fin n) ℂ) :=
      {A : Matrix (Fin n) (Fin n) ℂ | IsUnit A}
    ∃ T : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ), finrank ℝ T = 2 * n ^ 2 ∧
      ∃ U V : Set (Matrix (Fin n) (Fin n) ℂ), U ⊆ T ∧ V ⊆ G ∧ 0 ∈ U ∧ 1 ∈ V ∧
        IsOpen (((↑) : T → Matrix (Fin n) (Fin n) ℂ) ⁻¹' U) ∧
        IsOpen (((↑) : G → Matrix (Fin n) (Fin n) ℂ) ⁻¹' V) ∧
        ∃ e : U ≃ₜ V, ∀ A : U,
          (e A : Matrix (Fin n) (Fin n) ℂ) = exp (A : Matrix (Fin n) (Fin n) ℂ) :=
  TopComb.exists_isExpChart_generalLinear_complex n

/-- **Corollary 0.2.4** (p. 9) for `G = Gl(n, ℝ)`, in `M_n(ℂ)` through the entrywise inclusion:
`T_G` has dimension `n²`. -/
theorem corollary_0_2_4_generalLinear_real (n : ℕ) :
    let G : Set (Matrix (Fin n) (Fin n) ℂ) :=
      (fun B : Matrix (Fin n) (Fin n) ℝ => B.map (algebraMap ℝ ℂ)) ''
        {B : Matrix (Fin n) (Fin n) ℝ | IsUnit B}
    ∃ T : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ), finrank ℝ T = n ^ 2 ∧
      ∃ U V : Set (Matrix (Fin n) (Fin n) ℂ), U ⊆ T ∧ V ⊆ G ∧ 0 ∈ U ∧ 1 ∈ V ∧
        IsOpen (((↑) : T → Matrix (Fin n) (Fin n) ℂ) ⁻¹' U) ∧
        IsOpen (((↑) : G → Matrix (Fin n) (Fin n) ℂ) ⁻¹' V) ∧
        ∃ e : U ≃ₜ V, ∀ A : U,
          (e A : Matrix (Fin n) (Fin n) ℂ) = exp (A : Matrix (Fin n) (Fin n) ℂ) :=
  TopComb.exists_isExpChart_generalLinear_real n

/-- **Corollary 0.2.4** (p. 9) for `G = Sl(n, ℂ)`: `T_G` has dimension `2n² - 2`. -/
theorem corollary_0_2_4_specialLinear_complex (n : ℕ) :
    let G : Set (Matrix (Fin n) (Fin n) ℂ) :=
      {A : Matrix (Fin n) (Fin n) ℂ | A.det = 1}
    ∃ T : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ), finrank ℝ T = 2 * n ^ 2 - 2 ∧
      ∃ U V : Set (Matrix (Fin n) (Fin n) ℂ), U ⊆ T ∧ V ⊆ G ∧ 0 ∈ U ∧ 1 ∈ V ∧
        IsOpen (((↑) : T → Matrix (Fin n) (Fin n) ℂ) ⁻¹' U) ∧
        IsOpen (((↑) : G → Matrix (Fin n) (Fin n) ℂ) ⁻¹' V) ∧
        ∃ e : U ≃ₜ V, ∀ A : U,
          (e A : Matrix (Fin n) (Fin n) ℂ) = exp (A : Matrix (Fin n) (Fin n) ℂ) :=
  TopComb.exists_isExpChart_specialLinear_complex n

/-- **Corollary 0.2.4** (p. 9) for `G = Sl(n, ℝ)`, in `M_n(ℂ)` through the entrywise inclusion:
`T_G` has dimension `n² - 1`. -/
theorem corollary_0_2_4_specialLinear_real (n : ℕ) :
    let G : Set (Matrix (Fin n) (Fin n) ℂ) :=
      (fun B : Matrix (Fin n) (Fin n) ℝ => B.map (algebraMap ℝ ℂ)) ''
        {B : Matrix (Fin n) (Fin n) ℝ | B.det = 1}
    ∃ T : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ), finrank ℝ T = n ^ 2 - 1 ∧
      ∃ U V : Set (Matrix (Fin n) (Fin n) ℂ), U ⊆ T ∧ V ⊆ G ∧ 0 ∈ U ∧ 1 ∈ V ∧
        IsOpen (((↑) : T → Matrix (Fin n) (Fin n) ℂ) ⁻¹' U) ∧
        IsOpen (((↑) : G → Matrix (Fin n) (Fin n) ℂ) ⁻¹' V) ∧
        ∃ e : U ≃ₜ V, ∀ A : U,
          (e A : Matrix (Fin n) (Fin n) ℂ) = exp (A : Matrix (Fin n) (Fin n) ℂ) :=
  TopComb.exists_isExpChart_specialLinear_real n

/-- **Corollary 0.2.4** (p. 9) for `G = U(n)`: `T_G` has dimension `n²`. -/
theorem corollary_0_2_4_unitary (n : ℕ) :
    let G : Set (Matrix (Fin n) (Fin n) ℂ) :=
      (unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ))
    ∃ T : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ), finrank ℝ T = n ^ 2 ∧
      ∃ U V : Set (Matrix (Fin n) (Fin n) ℂ), U ⊆ T ∧ V ⊆ G ∧ 0 ∈ U ∧ 1 ∈ V ∧
        IsOpen (((↑) : T → Matrix (Fin n) (Fin n) ℂ) ⁻¹' U) ∧
        IsOpen (((↑) : G → Matrix (Fin n) (Fin n) ℂ) ⁻¹' V) ∧
        ∃ e : U ≃ₜ V, ∀ A : U,
          (e A : Matrix (Fin n) (Fin n) ℂ) = exp (A : Matrix (Fin n) (Fin n) ℂ) :=
  TopComb.exists_isExpChart_unitary n

/-- **Corollary 0.2.4** (p. 9) for `G = SU(n)`: `T_G` has dimension `n² - 1`. -/
theorem corollary_0_2_4_specialUnitary (n : ℕ) :
    let G : Set (Matrix (Fin n) (Fin n) ℂ) :=
      (specialUnitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ))
    ∃ T : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ), finrank ℝ T = n ^ 2 - 1 ∧
      ∃ U V : Set (Matrix (Fin n) (Fin n) ℂ), U ⊆ T ∧ V ⊆ G ∧ 0 ∈ U ∧ 1 ∈ V ∧
        IsOpen (((↑) : T → Matrix (Fin n) (Fin n) ℂ) ⁻¹' U) ∧
        IsOpen (((↑) : G → Matrix (Fin n) (Fin n) ℂ) ⁻¹' V) ∧
        ∃ e : U ≃ₜ V, ∀ A : U,
          (e A : Matrix (Fin n) (Fin n) ℂ) = exp (A : Matrix (Fin n) (Fin n) ℂ) :=
  TopComb.exists_isExpChart_specialUnitary n

/-- **Corollary 0.2.4** (p. 9) for `G = O(n, ℂ)`: `T_G` has dimension `n(n - 1)`. -/
theorem corollary_0_2_4_orthogonal_complex (n : ℕ) :
    let G : Set (Matrix (Fin n) (Fin n) ℂ) :=
      (TopComb.complexOrthogonalGroup (Fin n) :
        Set (Matrix (Fin n) (Fin n) ℂ))
    ∃ T : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ), finrank ℝ T = n * (n - 1) ∧
      ∃ U V : Set (Matrix (Fin n) (Fin n) ℂ), U ⊆ T ∧ V ⊆ G ∧ 0 ∈ U ∧ 1 ∈ V ∧
        IsOpen (((↑) : T → Matrix (Fin n) (Fin n) ℂ) ⁻¹' U) ∧
        IsOpen (((↑) : G → Matrix (Fin n) (Fin n) ℂ) ⁻¹' V) ∧
        ∃ e : U ≃ₜ V, ∀ A : U,
          (e A : Matrix (Fin n) (Fin n) ℂ) = exp (A : Matrix (Fin n) (Fin n) ℂ) :=
  TopComb.exists_isExpChart_orthogonal_complex n

/-- **Corollary 0.2.4** (p. 9) for `G = SO(n, ℂ)`: `T_G` has dimension `n(n - 1)`. -/
theorem corollary_0_2_4_specialOrthogonal_complex (n : ℕ) :
    let G : Set (Matrix (Fin n) (Fin n) ℂ) :=
      (TopComb.complexSpecialOrthogonalGroup (Fin n) :
        Set (Matrix (Fin n) (Fin n) ℂ))
    ∃ T : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ), finrank ℝ T = n * (n - 1) ∧
      ∃ U V : Set (Matrix (Fin n) (Fin n) ℂ), U ⊆ T ∧ V ⊆ G ∧ 0 ∈ U ∧ 1 ∈ V ∧
        IsOpen (((↑) : T → Matrix (Fin n) (Fin n) ℂ) ⁻¹' U) ∧
        IsOpen (((↑) : G → Matrix (Fin n) (Fin n) ℂ) ⁻¹' V) ∧
        ∃ e : U ≃ₜ V, ∀ A : U,
          (e A : Matrix (Fin n) (Fin n) ℂ) = exp (A : Matrix (Fin n) (Fin n) ℂ) :=
  TopComb.exists_isExpChart_specialOrthogonal_complex n

/-- **Corollary 0.2.4** (p. 9) for `G = O(n, ℝ)`, in `M_n(ℂ)` through the entrywise inclusion: `T_G`
has dimension `n(n - 1)/2`. -/
theorem corollary_0_2_4_orthogonal_real (n : ℕ) :
    let G : Set (Matrix (Fin n) (Fin n) ℂ) :=
      (fun B : Matrix (Fin n) (Fin n) ℝ => B.map (algebraMap ℝ ℂ)) ''
        (orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))
    ∃ T : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ), finrank ℝ T = n * (n - 1) / 2 ∧
      ∃ U V : Set (Matrix (Fin n) (Fin n) ℂ), U ⊆ T ∧ V ⊆ G ∧ 0 ∈ U ∧ 1 ∈ V ∧
        IsOpen (((↑) : T → Matrix (Fin n) (Fin n) ℂ) ⁻¹' U) ∧
        IsOpen (((↑) : G → Matrix (Fin n) (Fin n) ℂ) ⁻¹' V) ∧
        ∃ e : U ≃ₜ V, ∀ A : U,
          (e A : Matrix (Fin n) (Fin n) ℂ) = exp (A : Matrix (Fin n) (Fin n) ℂ) :=
  TopComb.exists_isExpChart_orthogonal_real n

/-- **Corollary 0.2.4** (p. 9) for `G = SO(n, ℝ)`, in `M_n(ℂ)` through the entrywise inclusion:
`T_G` has dimension `n(n - 1)/2`. -/
theorem corollary_0_2_4_specialOrthogonal_real (n : ℕ) :
    let G : Set (Matrix (Fin n) (Fin n) ℂ) :=
      (fun B : Matrix (Fin n) (Fin n) ℝ => B.map (algebraMap ℝ ℂ)) ''
        (specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))
    ∃ T : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ), finrank ℝ T = n * (n - 1) / 2 ∧
      ∃ U V : Set (Matrix (Fin n) (Fin n) ℂ), U ⊆ T ∧ V ⊆ G ∧ 0 ∈ U ∧ 1 ∈ V ∧
        IsOpen (((↑) : T → Matrix (Fin n) (Fin n) ℂ) ⁻¹' U) ∧
        IsOpen (((↑) : G → Matrix (Fin n) (Fin n) ℂ) ⁻¹' V) ∧
        ∃ e : U ≃ₜ V, ∀ A : U,
          (e A : Matrix (Fin n) (Fin n) ℂ) = exp (A : Matrix (Fin n) (Fin n) ℂ) :=
  TopComb.exists_isExpChart_specialOrthogonal_real n

end CompactTransformationGroups
