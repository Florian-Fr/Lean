module

public import TopologicalFLM.LOneQuotient

/-! The converse quotient description in Section 5.5: a polytopal unit ball with at most
2N vertices is a quotient of ℓ₁^N, and the count of the equilateral set in Theorem 36. -/

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Ball
open Module Metric
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {N : ℕ}

/-- The linear map `a ↦ ∑ aᵢ wᵢ` from ℓ₁^N. -/
def combination (w : Fin N → X) : L1 N →ₗ[ℝ] X where
  toFun a := ∑ i, a i • w i
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum, smul_smul]

theorem combination_apply (w : Fin N → X) (a : L1 N) : combination w a = ∑ i, a i • w i := rfl

theorem generators_combination (w : Fin N → X) : generators (combination w) = w := by
  ext i
  simp [generators, combination_apply]

/-- If every `wᵢ` has norm at most one and the unit ball lies in the convex hull of
`±wᵢ`, then `a ↦ ∑ aᵢ wᵢ` induces the norm of `X` as a quotient norm. -/
theorem quotNorm_combination (w : Fin N → X) (h1 : ∀ i, ‖w i‖ ≤ 1)
    (h2 : closedBall (0 : X) 1 ⊆ convexHull ℝ (range (signed w))) : QuotNorm (combination w) := by
  constructor
  · intro a
    rw [combination_apply]
    refine (norm_sum_le _ _).trans ?_
    rw [PiLp.norm_eq_of_L1]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (h1 i))
  intro x ε hε
  let T := combination w '' closedBall (0 : L1 N) 1
  have hT : convexHull ℝ (range (signed w)) ⊆ T := by
    apply convexHull_min _ ((convex_closedBall _ _).linear_image _)
    rintro _ ⟨(i|i),rfl⟩
    · refine ⟨PiLp.single 1 i 1, by simp, ?_⟩
      exact congrFun (generators_combination w) i
    · refine ⟨-PiLp.single 1 i 1, by simp, ?_⟩
      have := congrFun (generators_combination w) i
      simp only [generators] at this
      simp [signed, this]
  rcases eq_or_ne x 0 with rfl|hx
  · exact ⟨0, map_zero _, by simpa using hε⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu : ‖x‖⁻¹ • x ∈ closedBall (0 : X) 1 := by
    simp [norm_smul, inv_mul_cancel₀ hn.ne']
  obtain ⟨a, ha, he⟩ := hT (h2 hu)
  refine ⟨‖x‖ • a, ?_, ?_⟩
  · rw [map_smul, he, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  · have : ‖a‖ ≤ 1 := by simpa using ha
    rw [norm_smul, Real.norm_of_nonneg hn.le]
    nlinarith

/-- The vectors `v` padded by zeros to length `N`. -/
def pad {n : ℕ} (v : Fin n → X) (N : ℕ) (j : Fin N) : X := if h : j.val < n then v ⟨j, h⟩ else 0

/-- Section 5.5: if the unit ball is `conv{±v₁,…,±vₙ}` and `n ≤ N`, then
`a ↦ ∑_{j<n} aⱼ vⱼ` from ℓ₁^N (sending the extra coordinate vectors to zero) induces the
norm of `X` as its quotient norm. -/
theorem polyBall_quotNorm {n : ℕ} (v : Fin n → X) (h : PolyBall v) (hn : n ≤ N) :
    QuotNorm (combination (pad v N)) ∧ ∀ j : Fin n, generators (combination (pad v N)) (Fin.castLE hn j) = v j := by
  refine ⟨quotNorm_combination _ (fun j => ?_) ?_, fun j => ?_⟩
  · unfold pad
    split_ifs with hj
    · have : v ⟨j, hj⟩ ∈ closedBall (0 : X) 1 := h ▸ subset_convexHull ℝ _ ⟨.inl _, rfl⟩
      simpa using this
    · simp
  · rw [← h]
    apply convexHull_mono
    rintro _ ⟨(i|i),rfl⟩
    · exact ⟨.inl (Fin.castLE hn i), by simp [signed, pad]⟩
    · exact ⟨.inr (Fin.castLE hn i), by simp [signed, pad]⟩
  · rw [generators_combination]
    simp [pad]

theorem quotNorm_surjective (Q : L1 N →ₗ[ℝ] X) (h : QuotNorm Q) : Function.Surjective Q :=
  fun x => (norm_attained Q h x).imp fun _ hw => hw.1

instance (S : Submodule ℝ (L1 N)) : IsClosed (S : Set (L1 N)) := S.isClosed_of_finiteDimensional

theorem norm_mk_ker (Q : L1 N →ₗ[ℝ] X) (h : QuotNorm Q) (a : L1 N) :
    ‖(Submodule.Quotient.mk a : L1 N ⧸ LinearMap.ker Q)‖ = ‖Q a‖ := by
  apply le_antisymm
  · obtain ⟨b, hb, hb'⟩ := norm_attained Q h (Q a)
    have : (Submodule.Quotient.mk b : L1 N ⧸ LinearMap.ker Q) = Submodule.Quotient.mk a := by
      rw [Submodule.Quotient.eq, LinearMap.mem_ker, map_sub, hb, sub_self]
    rw [← this, ← hb']
    exact Submodule.Quotient.norm_mk_le _ b
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨b, hb, hb'⟩ := Submodule.Quotient.norm_mk_lt (S := LinearMap.ker Q)
      (Submodule.Quotient.mk a) hε
    rw [Submodule.Quotient.eq, LinearMap.mem_ker, map_sub, sub_eq_zero] at hb
    rw [← hb]
    exact (h.1 b).trans_lt hb'

/-- A quotient map in the sense of `QuotNorm` identifies `X` isometrically with the normed
quotient of ℓ₁^N by its kernel. -/
def kerIsometry (Q : L1 N →ₗ[ℝ] X) (h : QuotNorm Q) : (L1 N ⧸ LinearMap.ker Q) ≃ₗᵢ[ℝ] X where
  toLinearEquiv := Q.quotKerEquivOfSurjective (quotNorm_surjective Q h)
  norm_map' x := by
    induction x using Submodule.Quotient.induction_on with
    | H a => exact (norm_mk_ker Q h a).symm

theorem pairOne_iff_of_isometry {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : Y ≃ₗᵢ[ℝ] X) (x y : Y) : PairOne (e x) (e y) ↔ PairOne x y := by
  unfold PairOne
  simp_rw [← map_smul, ← map_add, LinearIsometryEquiv.norm_map]

/-- Theorem 36: the pairwise ℓ₁ vertices give a centrally symmetric set of vertices with
common distance 2 and at least d/(2 log²(2N)) elements (the paper's (d−1)/(2 log²(2N)) in
dimension d). -/
theorem Conclusion.equilateral_set {d : ℕ} (h : Conclusion X d N) :
    ∃ E : Finset X, (↑E : Set X) ⊆ ballVertices X ∧ (∀ x ∈ E, -x ∈ E) ∧
      (∀ x ∈ E, ∀ y ∈ E, x ≠ y → dist x y = 2) ∧
      (d : ℝ)/(2*Real.log (2*(N : ℝ))^2) ≤ E.card := by
  classical
  obtain ⟨k, -, u, -, hk, hv, -, hd, -⟩ := h
  have hinj : Function.Injective (signed u) := by
    intro a b hab
    by_contra hne
    have := hd a b hne
    rw [hab, dist_self] at this
    norm_num at this
  refine ⟨Finset.univ.image (signed u), ?_, ?_, ?_, ?_⟩
  · rintro _ hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    exact hv a
  · intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨Signed.flip _ a, Finset.mem_univ _, signed_flip u a⟩
  · intro x hx y hy hxy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hy
    exact hd a b (fun e => hxy (e ▸ rfl))
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    generalize Real.log (2*(N : ℝ)) = L at *
    rcases eq_or_ne L 0 with rfl|h0
    · simp
    have h2 : (d : ℝ)/(2*L^2) = 2*((d : ℝ)/(4*L^2)) := by field_simp; ring
    rw [h2]
    push_cast
    linarith

/-- Theorem 36, equilateral part, for a polytopal unit ball with at most 2N vertices. -/
theorem equilateral_set [FiniteDimensional ℝ X] {d : ℕ} (hd : finrank ℝ X = d+1)
    (hf : (ballVertices X).Finite) (hN : (ballVertices X).ncard ≤ 2*N) :
    ∃ E : Finset X, (↑E : Set X) ⊆ ballVertices X ∧ (∀ x ∈ E, -x ∈ E) ∧
      (∀ x ∈ E, ∀ y ∈ E, x ≠ y → dist x y = 2) ∧
      (d : ℝ)/(2*Real.log (2*(N : ℝ))^2) ≤ E.card :=
  Conclusion.equilateral_set (equilateral_and_lone hd hf hN)

end Ball

end TopologicalFLM
