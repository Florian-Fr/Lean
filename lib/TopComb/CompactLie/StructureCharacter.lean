module

public import TopComb.CompactLie.StructureSubgroup
public import TopComb.CompactLie.Stabilizer
public import TopComb.CompactLie.SemisimpleCenter
public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Lie.Exponential.OneParameter
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.Topology.Instances.Matrix

/-!
# Characters separating the central directions of a compact Lie group

Let `G` be a compact Lie group with Lie algebra `𝔤` and centre `𝔷 ⊆ 𝔤`. For each nonzero
`X ∈ 𝔷` there is a continuous homomorphism `χ : G → ℂ` (into the multiplicative monoid) with
`χ (exp (t X)) ≠ 1` for some `t` (`TopComb.CompactLieStructure.exists_character_ne_one`).
Consequently the Lie algebra of the closure of the commutator subgroup of `G` meets `𝔷` in `0`
(`TopComb.CompactLieStructure.eq_zero_of_mem_center_of_mem_closure_commutator`). This is the step
of the structure theorem (Bredon, *Introduction to Compact Transformation Groups*,
Theorem 0.6.9, p. 30) that separates the centre from the semisimple part.

The character is a determinant: take a faithful representation `ρ : G → O(m)` (Theorem 0.5.2 for
the trivial subgroup). The one-parameter group `ρ (exp (t X))` is `exp (t A)` for a real
skew-symmetric matrix `A ≠ 0` commuting with `ρ (G)`. An eigenspace `V ⊆ ℂᵐ` of the Hermitian
matrix `i A` for an eigenvalue `μ ≠ 0` is `ρ (G)`-invariant, and `χ g = det (ρ g |_V)` satisfies
`χ (exp (t X)) = exp (-i μ t dim V)`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter TauCeti TauCeti.Lie Matrix
open scoped ContDiff Manifold

namespace TopComb.CompactLieStructure

/-- **The matrix exponential on an eigenvector**: if `A w = c w`, then `exp A w = exp c w`. -/
theorem exp_mulVec_of_mulVec_eq {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ)
    (c : ℂ) (w : m → ℂ) (hw : A *ᵥ w = c • w) :
    NormedSpace.exp A *ᵥ w = NormedSpace.exp c • w := by
  let _ : NormedRing (Matrix m m ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix m m ℂ) := Matrix.linftyOpNormedAlgebra
  have hpow : ∀ n : ℕ, (A ^ n) *ᵥ w = c ^ n • w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hw, smul_smul, pow_succ]
  let L : Matrix m m ℂ →ₗ[ℝ] (m → ℂ) :=
    { toFun := fun B ↦ B *ᵥ w
      map_add' := fun B C ↦ add_mulVec B C w
      map_smul' := fun r B ↦ smul_mulVec r B w }
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).mapL L.toContinuousLinearMap
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) c).smul_const w
  have h3 : (fun n : ℕ ↦ L.toContinuousLinearMap (((n.factorial : ℝ)⁻¹) • A ^ n)) =
      fun n : ℕ ↦ (((n.factorial : ℝ)⁻¹) • c ^ n) • w := by
    funext n
    change ((((n.factorial : ℝ)⁻¹) • A ^ n) *ᵥ w) = _
    rw [smul_mulVec, hpow, smul_assoc]
  rw [h3] at h1
  exact h1.unique h2

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] finiteDimensional_lieAlgebra
attribute [local instance] TauCeti.normedAlgebraRatOfReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Hm : Type*} [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ E Hm} {G : Type*} [TopologicalSpace G] [ChartedSpace Hm G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]

include I in
/-- **A faithful orthogonal representation.** A compact Lie group has an injective continuous
homomorphism `ρ : G → Mₘ(ℝ)` with `ρ (g⁻¹) = (ρ g)ᵀ` (Theorem 0.5.2 for the trivial subgroup). -/
theorem exists_faithful_orthogonal [CompactSpace G] :
    ∃ (m : ℕ) (ρ : G →* Matrix (Fin m) (Fin m) ℝ), Continuous ρ ∧ Function.Injective ρ ∧
      ∀ g, ρ g⁻¹ = (ρ g)ᵀ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨m, ρ, v, hρc, hρv⟩ := TopComb.exists_orthogonalHom_stabilizer_eq_of_lieGroup I
    (⊥ : Subgroup G) (by rw [Subgroup.coe_bot]; exact isClosed_singleton)
  refine ⟨m, (Matrix.orthogonalGroup (Fin m) ℝ).subtype.comp ρ, continuous_subtype_val.comp hρc,
    ?_, fun g ↦ ?_⟩
  · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro g hg
    have h1 : (ρ g : Matrix (Fin m) (Fin m) ℝ) = 1 := MonoidHom.mem_ker.1 hg
    have h2 : g ∈ {g : G | Matrix.toEuclideanLin (ρ g : Matrix (Fin m) (Fin m) ℝ) v = v} := by
      simp [h1]
    rw [hρv] at h2
    exact h2
  · change ((ρ g⁻¹ : Matrix.orthogonalGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) = _
    rw [map_inv, Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    rfl

/-- The algebra of operators on `ℝᵐ`. -/
local notation "𝕃[" m "]" => EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)

/-- **The generator of a central one-parameter group.** Let `ρ : G → Mₘ(ℝ)` be a continuous
orthogonal representation (`ρ (g⁻¹) = (ρ g)ᵀ`) and let `exp (t X)` be central for all `t`. Then
`ρ (exp (t X)) = exp (t A)` for a skew-symmetric matrix `A` commuting with `ρ (G)`. -/
theorem exists_skew_generator {m : ℕ} (ρ : G →* Matrix (Fin m) (Fin m) ℝ) (hρ : Continuous ρ)
    (hρinv : ∀ g, ρ g⁻¹ = (ρ g)ᵀ) (X : LeftInvariantDerivation I G)
    (hX : ∀ t : ℝ, lieExp (I := I) (t • X) ∈ Subgroup.center G) :
    ∃ A : Matrix (Fin m) (Fin m) ℝ, (∀ t : ℝ, ρ (lieExp (I := I) (t • X)) =
      NormedSpace.exp (t • A)) ∧ Aᵀ = -A ∧ ∀ g, A * ρ g = ρ g * A := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let e : Matrix (Fin m) (Fin m) ℝ ≃⋆ₐ[ℝ] 𝕃[m] := Matrix.toEuclideanCLM
  let eL : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] 𝕃[m] :=
    { toFun := e, map_add' := map_add e, map_smul' := map_smul e }
  let eL' : 𝕃[m] →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    { toFun := e.symm, map_add' := map_add e.symm, map_smul' := map_smul e.symm }
  have he : Continuous e := eL.continuous_of_finiteDimensional
  have he' : Continuous e.symm := eL'.continuous_of_finiteDimensional
  have hmul : ∀ g, ρ g⁻¹ * ρ g = 1 := fun g ↦ by rw [← map_mul, inv_mul_cancel, map_one]
  let Mu : G →* 𝕃[m]ˣ :=
    { toFun := fun g ↦ ⟨e (ρ g), e (ρ g⁻¹), by rw [← map_mul, ← map_mul, mul_inv_cancel,
        map_one, map_one], by rw [← map_mul, hmul, map_one]⟩
      map_one' := Units.ext (by simp)
      map_mul' := fun a b ↦ Units.ext (by simp) }
  have hMuv : ∀ g, ((Mu g : 𝕃[m]ˣ) : 𝕃[m]) = e (ρ g) := fun g ↦ rfl
  have hMu : Continuous Mu :=
    Units.continuous_iff.2 ⟨he.comp hρ, he.comp (hρ.comp continuous_inv)⟩
  have hsmooth : ContMDiff I 𝓘(ℝ, 𝕃[m]) ∞ Mu :=
    contMDiff_of_continuous_monoidHom (I := I) (I' := 𝓘(ℝ, 𝕃[m])) Mu hMu
  let φ : ContinuousMonoidHom (Multiplicative ℝ) 𝕃[m]ˣ :=
    (⟨Mu, hMu⟩ : G →ₜ* 𝕃[m]ˣ).comp (oneParameterSubgroup X)
  have hφ : ∀ t : ℝ, ((φ (Multiplicative.ofAdd t) : 𝕃[m]ˣ) : 𝕃[m]) =
      e (ρ (lieExp (I := I) (t • X))) := fun t ↦ by
    change ((Mu (oneParameterSubgroup X (Multiplicative.ofAdd t)) : 𝕃[m]ˣ) :
      𝕃[m]) = _
    rw [oneParameterSubgroup_apply, hMuv]
  have hcurve : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝕃[m]) ∞
      (fun t : ℝ ↦ ((φ (Multiplicative.ofAdd t) : 𝕃[m]ˣ) : 𝕃[m])) :=
    Units.contMDiff_val.comp (hsmooth.comp (contMDiff_oneParameterSubgroup X))
  have hdiff : DifferentiableAt ℝ
      (fun t : ℝ ↦ ((φ (Multiplicative.ofAdd t) : 𝕃[m]ˣ) : 𝕃[m])) 0 :=
    (contMDiff_iff_contDiff.1 hcurve).differentiable (by simp) 0
  obtain ⟨B, hB, -⟩ := existsUnique_eq_expUnitHom φ hdiff
  have hexpB : ∀ t : ℝ, e (ρ (lieExp (I := I) (t • X))) = NormedSpace.exp (t • B) := by
    intro t
    rw [← hφ, hB, expUnitHom_apply, expUnit_coe]
  have hexp : ∀ t : ℝ, ρ (lieExp (I := I) (t • X)) = NormedSpace.exp (t • e.symm B) := by
    intro t
    let _ : NormedRing (Matrix (Fin m) (Fin m) ℝ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℝ (Matrix (Fin m) (Fin m) ℝ) := Matrix.linftyOpNormedAlgebra
    have : CompleteSpace (Matrix (Fin m) (Fin m) ℝ) := FiniteDimensional.completeSpace ℝ _
    have h := NormedSpace.map_exp e.symm.toRingEquiv eL'.continuous_of_finiteDimensional (t • B)
    calc ρ (lieExp (I := I) (t • X)) = e.symm (e (ρ (lieExp (I := I) (t • X)))) :=
          (e.symm_apply_apply _).symm
      _ = e.symm (NormedSpace.exp (t • B)) := by rw [hexpB]
      _ = NormedSpace.exp (t • e.symm B) := by
        rw [← map_smul]
        exact h
  refine ⟨e.symm B, hexp, ?_, fun g ↦ ?_⟩
  · -- `exp (t Bᴴ) = exp (t B)ᴴ = ρ (exp (-t X)) = exp (-t B)`
    have hstar : star B = -B := by
      apply eq_of_forall_exp_smul_eq
      intro t
      have hs : t • star B = star (t • B) := by rw [star_smul, star_trivial t]
      calc NormedSpace.exp (t • star B) = star (NormedSpace.exp (t • B)) := by
            rw [hs, NormedSpace.star_exp]
        _ = star (e (ρ (lieExp (I := I) (t • X)))) := by rw [hexpB]
        _ = e (star (ρ (lieExp (I := I) (t • X)))) := (map_star e _).symm
        _ = e (ρ (lieExp (I := I) (t • X))⁻¹) := by
            rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
              hρinv]
        _ = e (ρ (lieExp (I := I) ((-t) • X))) := by rw [← lieExp_neg, neg_smul]
        _ = NormedSpace.exp ((-t) • B) := hexpB _
        _ = NormedSpace.exp (t • -B) := by
            congr 1
            exact (neg_smul t B).trans (smul_neg t B).symm
    have := congrArg e.symm hstar
    rw [map_star, map_neg, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact this
  · -- `B` commutes with `e (ρ g)`, since `exp (t B)` does.
    have hc : ∀ t : ℝ, NormedSpace.exp (t • ((Mu g : 𝕃[m]) * B * ((Mu g)⁻¹ : 𝕃[m]ˣ)))
        = NormedSpace.exp (t • B) := by
      intro t
      have hcen : g * lieExp (I := I) (t • X) * g⁻¹ = lieExp (I := I) (t • X) := by
        rw [Subgroup.mem_center_iff.1 (hX t) g, mul_inv_cancel_right]
      rw [← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm, NormedSpace.exp_units_conj,
        ← hexpB, hMuv,
        show (((Mu g)⁻¹ : 𝕃[m]ˣ) : 𝕃[m]) = e (ρ g⁻¹) from rfl, ← map_mul e,
        ← map_mul e, ← map_mul ρ, ← map_mul ρ, hcen]
    have h1 : ((Mu g : 𝕃[m]) * B *
        ((Mu g)⁻¹ : 𝕃[m]ˣ)) = B := by
      apply eq_of_forall_exp_smul_eq
      exact hc
    have h2 : (Mu g : 𝕃[m]) * B = B * (Mu g : 𝕃[m]) := by
      calc (Mu g : 𝕃[m]) * B
          = (Mu g : 𝕃[m]) * B * ((Mu g)⁻¹ : 𝕃[m]ˣ) * (Mu g : 𝕃[m]) := by
            rw [mul_assoc _ (((Mu g)⁻¹ : 𝕃[m]ˣ) : 𝕃[m]), Units.inv_mul, mul_one]
        _ = B * (Mu g : 𝕃[m]) := by rw [h1]
    have := congrArg e.symm h2
    rw [map_mul, map_mul, hMuv, StarAlgEquiv.symm_apply_apply] at this
    exact this.symm

/-- **A determinant character.** Let `ρ : G → Mₘ(ℝ)` be a continuous homomorphism and `A ≠ 0` a
skew-symmetric matrix commuting with `ρ (G)` such that `ρ (γ t) = exp (t A)` for a family
`γ : ℝ → G`. Then some continuous homomorphism `χ : G → ℂ` has `χ (γ t) ≠ 1` for some `t`. -/
theorem exists_det_character {G : Type*} [Group G] [TopologicalSpace G] {m : ℕ}
    (ρ : G →* Matrix (Fin m) (Fin m) ℝ) (hρ : Continuous ρ) (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : Aᵀ = -A) (hA0 : A ≠ 0) (hcomm : ∀ g, A * ρ g = ρ g * A) (γ : ℝ → G)
    (hγ : ∀ t : ℝ, ρ (γ t) = NormedSpace.exp (t • A)) :
    ∃ χ : G →* ℂ, Continuous χ ∧ ∃ t : ℝ, χ (γ t) ≠ 1 := by
  classical
  let F : Matrix (Fin m) (Fin m) ℝ →+* Matrix (Fin m) (Fin m) ℂ := Complex.ofRealHom.mapMatrix
  have hF : Continuous F := continuous_id.matrix_map Complex.continuous_ofReal
  let Ac := F A
  let H : Matrix (Fin m) (Fin m) ℂ := Complex.I • Ac
  have hA' : ∀ i j, A j i = -A i j := fun i j ↦ by
    simpa using congrFun (congrFun hA i) j
  have hH : H.IsHermitian := by
    ext i j
    simp [H, Ac, F, hA' i j]
  have hH0 : H ≠ 0 := by
    intro h
    apply hA0
    have hAc : Ac = 0 := (smul_eq_zero.1 h).resolve_left Complex.I_ne_zero
    have h' : A.map Complex.ofReal = (0 : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal := by
      rw [Matrix.map_zero _ Complex.ofReal_zero]
      exact hAc
    exact Matrix.map_injective Complex.ofReal_injective h'
  obtain ⟨v, μ, hμ, hv, hHv⟩ := hH.exists_eigenvector_of_ne_zero hH0
  let Ec : Submodule ℂ (Fin m → ℂ) := LinearMap.ker (Matrix.toLin' (H - (μ : ℂ) • 1))
  have hmemE : ∀ w, w ∈ Ec ↔ H *ᵥ w = (μ : ℂ) • w := fun w ↦ by
    simp [Ec, sub_eq_zero, smul_mulVec, one_mulVec]
  let Mc : G →* Matrix (Fin m) (Fin m) ℂ := F.toMonoidHom.comp ρ
  have hMcH : ∀ g, Mc g * H = H * Mc g := fun g ↦ by
    change F (ρ g) * (Complex.I • F A) = (Complex.I • F A) * F (ρ g)
    rw [mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul, hcomm]
  have hinv : ∀ g, ∀ w ∈ Ec, Mc g *ᵥ w ∈ Ec := fun g w hw ↦ by
    rw [hmemE] at hw ⊢
    rw [mulVec_mulVec, ← hMcH, ← mulVec_mulVec, hw, mulVec_smul]
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl Ec
  let P := Ec.projectionOnto q hq
  let ψ : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Module.End ℂ Ec :=
    { toFun := fun B ↦ P ∘ₗ Matrix.toLin' B ∘ₗ Ec.subtype
      map_add' := fun B C ↦ by ext; simp
      map_smul' := fun c B ↦ by ext; simp }
  have hψ : ∀ (B : Matrix (Fin m) (Fin m) ℂ) (hB : ∀ w ∈ Ec, B *ᵥ w ∈ Ec) (w : Ec),
      ψ B w = ⟨B *ᵥ w, hB w w.2⟩ := by
    intro B hB w
    change P (B *ᵥ (w : Fin m → ℂ)) = _
    exact Submodule.projectionOnto_apply_left hq ⟨_, hB w w.2⟩
  have hψmul : ∀ g h, ψ (Mc (g * h)) = ψ (Mc g) * ψ (Mc h) := fun g h ↦ by
    ext w : 1
    rw [mul_apply_eq_comp, hψ _ (hinv _), hψ _ (hinv _), hψ _ (hinv _)]
    simp [mulVec_mulVec]
  have hψone : ψ (Mc 1) = 1 := by
    ext w : 1
    rw [hψ _ (hinv _)]
    simp
  let b := Module.finBasis ℂ Ec
  let d := Module.finrank ℂ Ec
  let χ : G →* ℂ :=
    { toFun := fun g ↦ (LinearMap.toMatrix b b (ψ (Mc g))).det
      map_one' := by simp only [hψone, LinearMap.toMatrix_one, det_one]
      map_mul' := fun g h ↦ by simp only [hψmul, LinearMap.toMatrix_mul, det_mul] }
  have hlin : Continuous fun B ↦ LinearMap.toMatrix b b (ψ B) :=
    ((LinearMap.toMatrix b b).toLinearMap ∘ₗ ψ).continuous_of_finiteDimensional
  refine ⟨χ, (hlin.comp (hF.comp hρ)).matrix_det, ?_⟩
  -- the value of `χ` on `γ t`
  have hAcw : ∀ w ∈ Ec, Ac *ᵥ w = (-Complex.I * μ) • w := fun w hw ↦ by
    have h := (hmemE w).1 hw
    have : Complex.I • (Ac *ᵥ w) = (μ : ℂ) • w := by rw [← smul_mulVec]; exact h
    calc Ac *ᵥ w = (-Complex.I) • Complex.I • (Ac *ᵥ w) := by
          rw [smul_smul]; simp
      _ = (-Complex.I * μ) • w := by rw [this, smul_smul]
  have hMcγ : ∀ t : ℝ, Mc (γ t) = NormedSpace.exp ((t : ℂ) • Ac) := fun t ↦ by
    let _ : NormedRing (Matrix (Fin m) (Fin m) ℝ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℝ (Matrix (Fin m) (Fin m) ℝ) := Matrix.linftyOpNormedAlgebra
    let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℝ (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedAlgebra
    have h := NormedSpace.map_exp F hF (t • A)
    change F (ρ (γ t)) = _
    rw [hγ]
    refine h.trans ?_
    congr 1
    ext i j
    simp [Ac, F]
  have hψγ : ∀ t : ℝ, ψ (Mc (γ t)) =
      NormedSpace.exp ((t : ℂ) * (-Complex.I * μ)) • (1 : Module.End ℂ Ec) := fun t ↦ by
    ext w : 1
    rw [hψ _ (hinv _)]
    apply Subtype.ext
    simp only [LinearMap.smul_apply, one_apply_eq_self, Submodule.coe_smul]
    rw [hMcγ]
    apply exp_mulVec_of_mulVec_eq
    rw [smul_mulVec, hAcw w w.2, smul_smul]
  have hd : d ≠ 0 := by
    intro h0
    have hbot : Ec = ⊥ := Submodule.finrank_eq_zero.1 h0
    apply hv
    have : v ∈ Ec := (hmemE v).2 (by rw [hHv]; exact (Complex.coe_smul μ v).symm)
    rw [hbot] at this
    exact (Submodule.mem_bot ℂ).1 this
  refine ⟨-Real.pi / (μ * d), ?_⟩
  change (LinearMap.toMatrix b b (ψ (Mc (γ _)))).det ≠ 1
  rw [hψγ, map_smul, LinearMap.toMatrix_one, det_smul, det_one, mul_one,
    Fintype.card_fin, ← Complex.exp_eq_exp_ℂ, ← Complex.exp_nat_mul]
  have : (d : ℂ) * (((-Real.pi / (μ * d) : ℝ) : ℂ) * (-Complex.I * μ)) = Real.pi * Complex.I := by
    have hμ' : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ
    have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd
    push_cast
    field_simp
  rw [this, Complex.exp_pi_mul_I]
  norm_num

/-- **Characters separate the centre of the Lie algebra.** For a nonzero element `X` of the centre
`𝔷` of the Lie algebra of a compact connected Lie group `G` there is a continuous homomorphism
`χ : G → ℂ` with `χ (exp (t X)) ≠ 1` for some `t`. -/
theorem exists_character_ne_one [CompactSpace G] [ConnectedSpace G]
    {X : LeftInvariantDerivation I G} (hX : X ∈ LieAlgebra.center ℝ (LeftInvariantDerivation I G))
    (hX0 : X ≠ 0) : ∃ χ : G →* ℂ, Continuous χ ∧ ∃ t : ℝ, χ (lieExp (I := I) (t • X)) ≠ 1 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hcen : ∀ t : ℝ, lieExp (I := I) (t • X) ∈ Subgroup.center G := by
    rw [← mem_lieSubalgebraOfSubgroup TopComb.SemisimpleCover.isClosed_center,
      lieSubalgebraOfSubgroup_center]
    exact hX
  obtain ⟨m, ρ, hρ, hinj, hT⟩ := exists_faithful_orthogonal (I := I) (G := G)
  obtain ⟨A, hA, hskew, hcomm⟩ := exists_skew_generator ρ hρ hT X hcen
  refine exists_det_character ρ hρ A hskew ?_ hcomm _ hA
  rintro rfl
  apply hX0
  have hbot : lieSubalgebraOfSubgroup (I := I) (⊥ : Subgroup G) = ⊥ :=
    lieSubalgebraOfSubgroup_eq_bot_of_isTotallyDisconnected
      (by rw [Subgroup.coe_bot]; exact isTotallyDisconnected_singleton)
  have hmem : X ∈ lieSubalgebraOfSubgroup (I := I) (⊥ : Subgroup G) := by
    apply mem_lieSubalgebraOfSubgroup_of_forall
    intro t
    rw [Subgroup.mem_bot]
    apply hinj
    rw [hA, smul_zero, NormedSpace.exp_zero, map_one]
  rw [hbot] at hmem
  exact (LieSubalgebra.mem_bot X).1 hmem

/-- **The closure of the commutator subgroup avoids the central directions.** In a compact
connected Lie group the Lie algebra of the closure of the commutator subgroup meets the centre `𝔷`
of the Lie algebra in `0`. -/
theorem eq_zero_of_mem_center_of_mem_closure_commutator [IsTopologicalGroup G] [CompactSpace G]
    [ConnectedSpace G] {X : LeftInvariantDerivation I G}
    (hX : X ∈ LieAlgebra.center ℝ (LeftInvariantDerivation I G))
    (hXN : X ∈ lieSubalgebraOfSubgroup (I := I) (commutator G).topologicalClosure) : X = 0 := by
  by_contra hX0
  obtain ⟨χ, hχ, t, ht⟩ := exists_character_ne_one hX hX0
  have hker : IsClosed (χ.ker : Set G) := by
    have : (χ.ker : Set G) = χ ⁻¹' {1} := by ext; simp
    rw [this]
    exact isClosed_singleton.preimage hχ
  have hle : (commutator G).topologicalClosure ≤ χ.ker := by
    refine Subgroup.topologicalClosure_minimal _ ?_ hker
    rw [commutator_def, Subgroup.commutator_le]
    intro g _ h _
    rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul]
    calc χ g * χ h * χ g⁻¹ * χ h⁻¹ = (χ g * χ g⁻¹) * (χ h * χ h⁻¹) := by ring
      _ = 1 := by rw [← map_mul, ← map_mul, mul_inv_cancel, mul_inv_cancel, map_one, one_mul]
  have hmem := (mem_lieSubalgebraOfSubgroup (Subgroup.isClosed_topologicalClosure _)).1 hXN t
  exact ht (hle hmem)

end TopComb.CompactLieStructure
