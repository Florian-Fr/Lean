module

public import TopComb.MW.LML.AssemblyAffineGerm
public import TopComb.MW.LinearFrame.GLPath

@[expose] public section

/-!
# Realization of positive linear germs by supported PL automorphisms

Near the identity, clip the displacement inside the cube. Realizable germs are closed
under products. Along a path of positive determinant matrices, nearby matrices differ
by such a realizable germ in either order, so all of the path is realizable.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Matrix Filter Topology
open scoped unitInterval

local notation "V" => fun n : ℕ => Fin n → ℝ
local notation "Mat" => fun n : ℕ => Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

private def operator (M : Mat n) : V n →L[ℝ] V n := (Matrix.toLin' M).toContinuousLinearMap

private theorem continuous_operator : Continuous (operator (n := n)) := by
  let e : Mat n ≃ₗ[ℝ] (V n →L[ℝ] V n) :=
    Matrix.toLin'.trans LinearMap.toContinuousLinearMap
  exact e.toLinearMap.continuous_of_finiteDimensional

private theorem operator_one : operator (1 : Mat n) = ContinuousLinearMap.id ℝ _ := by
  ext x i
  change ((1 : Mat n) *ᵥ x) i = x i
  rw [Matrix.one_mulVec]

/-- A matrix realized at the origin by a PL bijection supported in the open cube. -/
def RealizesMatrix (M : Mat n) : Prop :=
  ∃ F : V n → V n, TauCeti.IsPLOn F univ ∧ Function.Bijective F ∧
    (∀ x, 1 ≤ ‖x‖ → F x = x) ∧ F =ᶠ[𝓝 0] fun x => M *ᵥ x

private theorem realizes_one : RealizesMatrix (1 : Mat n) :=
  ⟨id, isPLOn_id _, Function.bijective_id, fun _ _ => rfl, by
    filter_upwards with x; simp⟩

private theorem realizes_mul {A B : Mat n} (hA : RealizesMatrix A) (hB : RealizesMatrix B) :
    RealizesMatrix (A * B) := by
  obtain ⟨F, hF, hFi, hFo, hFe⟩ := hA
  obtain ⟨G, hG, hGi, hGo, hGe⟩ := hB
  have hg0 : G 0 = 0 := by simpa using hGe.eq_of_nhds
  have ht : Tendsto G (𝓝 0) (𝓝 0) := by
    have ht' : Tendsto G (𝓝 0) (𝓝 (G 0)) := (continuousOn_univ.1 hG.continuousOn).continuousAt
    rwa [hg0] at ht'
  refine ⟨F ∘ G, hF.comp hG (mapsTo_univ _ _), hFi.comp hGi, fun x hx => ?_, ?_⟩
  · simp only [Function.comp_apply, hGo x hx, hFo x hx]
  · filter_upwards [hFe.comp_tendsto ht, hGe] with x h₁ h₂
    exact h₁.trans ((congrArg (A.mulVec) h₂).trans (Matrix.mulVec_mulVec x A B))

private theorem realizes_near {A : Mat n} (h : ‖operator A - ContinuousLinearMap.id ℝ _‖ < 1) :
    RealizesMatrix A := by
  obtain ⟨F,hf,hi,ho,hg⟩ := exists_supported_affineGerm (0 : V n)
    (operator A - ContinuousLinearMap.id ℝ _) (by simp) h
  refine ⟨F,hf,hi,ho,hg.trans ?_⟩
  filter_upwards with x
  change x + (0 + (A *ᵥ x - x)) = A *ᵥ x
  abel

/-- Every orientation-preserving linear germ at the center of the cube is realized by
a PL self-bijection of the whole coordinate space fixing the boundary and exterior. -/
theorem realizesMatrix_of_det_pos (A : Mat n) (ha : 0 < A.det) : RealizesMatrix A := by
  obtain ⟨γ,hγ,h₀,h₁,hpos⟩ := exists_glPos_path (A := A) ha
  let P (t : I) := γ t
  let J (t : I) := (P t).det⁻¹ • (P t).adjugate
  have hp : Continuous P := hγ.comp continuous_subtype_val
  have hdet (t : I) : (P t).det ≠ 0 := (show 0 < (P t).det from hpos t t.2).ne'
  have hj : Continuous J := ((continuous_id.matrix_det.comp hp).inv₀ hdet).smul
    (continuous_id.matrix_adjugate.comp hp)
  have hpj (t : I) : P t * J t = 1 := by
    change P t * ((P t).det⁻¹ • (P t).adjugate) = 1
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ (hdet t), one_smul]
  have hjp (t : I) : J t * P t = 1 := by
    change ((P t).det⁻¹ • (P t).adjugate) * P t = 1
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ (hdet t), one_smul]
  have local_germ (t : I) :
      ∀ᶠ s in 𝓝 t, RealizesMatrix (P s) ↔ RealizesMatrix (P t) := by
    let D (m : Mat n) := ‖operator m - ContinuousLinearMap.id ℝ _‖
    have hd : Continuous D := (continuous_operator.sub continuous_const).norm
    have hzero : D 1 < 1 := by simp [D, operator_one]
    have hlt : D (P t * J t) < 1 := by rw [hpj]; exact hzero
    have ha : ∀ᶠ s in 𝓝 t, D (P s * J t) < 1 :=
      (isOpen_lt (hd.comp (hp.mul continuous_const)) continuous_const).mem_nhds hlt
    have hb : ∀ᶠ s in 𝓝 t, D (P t * J s) < 1 :=
      (isOpen_lt (hd.comp (continuous_const.mul hj)) continuous_const).mem_nhds hlt
    filter_upwards [ha,hb] with s hs ht
    constructor
    · intro h
      simpa only [Matrix.mul_assoc, hjp, Matrix.mul_one] using realizes_mul (realizes_near ht) h
    · intro h
      simpa only [Matrix.mul_assoc, hjp, Matrix.mul_one] using realizes_mul (realizes_near hs) h
  let S : Set I := {t | RealizesMatrix (P t)}
  have hs : IsClopen S := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro t ht
      filter_upwards [local_germ t] with s hv
      exact fun hs => ht (hv.1 hs)
    · rw [isOpen_iff_mem_nhds]
      intro t ht
      filter_upwards [local_germ t] with s hv
      exact hv.2 ht
  have h1 : (1 : I) ∈ S := by
    change RealizesMatrix (γ 1)
    rw [h₁]
    exact realizes_one
  have hu : S = univ := (isClopen_iff.1 hs).resolve_left (Set.nonempty_iff_ne_empty.1 ⟨_,h1⟩)
  have h0 : (0 : I) ∈ S := hu ▸ mem_univ 0
  change RealizesMatrix (γ 0) at h0
  rwa [h₀] at h0

end TopComb.MW.LinearFrame.LML
