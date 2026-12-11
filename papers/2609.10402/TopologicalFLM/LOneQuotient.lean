module

public import TopologicalFLM.Equilateral
public import Mathlib.Analysis.Normed.Group.Quotient

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Ball
open Module Metric
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {N : ℕ}
abbrev L1 (N : ℕ) := PiLp 1 (fun _ : Fin N => ℝ)
def generators (Q : L1 N →ₗ[ℝ] X) (i : Fin N) := Q (PiLp.single 1 i 1)
def QuotNorm (Q : L1 N →ₗ[ℝ] X) :=
  (∀ w, ‖Q w‖ ≤ ‖w‖) ∧ (∀ x ε, 0 < ε → ∃ w, Q w = x ∧ ‖w‖ < ‖x‖ + ε)

theorem norm_attained (Q : L1 N →ₗ[ℝ] X) (h : QuotNorm Q) (x : X) :
    ∃ w, Q w = x ∧ ‖w‖ = ‖x‖ := by
  let A := closedBall (0 : L1 N) (‖x‖+1) ∩ {y | Q y = x}
  have hc : IsCompact A := (isCompact_closedBall _ _).inter_right (isClosed_eq Q.continuous_of_finiteDimensional continuous_const)
  obtain ⟨v,hv,hv'⟩ := h.2 x 1 zero_lt_one
  obtain ⟨w,⟨hw,he⟩,hm⟩ := hc.exists_isMinOn ⟨v,by simpa using hv'.le,hv⟩ continuous_norm.continuousOn
  change Q w = x at he
  refine ⟨w,he,le_antisymm ?_ (he ▸ h.1 w)⟩
  by_contra! hn
  obtain ⟨z,hz,hz'⟩ := h.2 x (‖w‖-‖x‖) (by linarith)
  have hw' : ‖w‖ ≤ ‖x‖ + 1 := by simpa using hw
  have : z ∈ A := ⟨by simpa using (show ‖z‖ ≤ ‖x‖ + 1 by linarith),hz⟩
  have hle : ‖w‖ ≤ ‖z‖ := hm this
  linarith

theorem l1_convex (Q : L1 N →ₗ[ℝ] X) (w : L1 N) (hw : ‖w‖ = 1) :
    Q w ∈ convexHull ℝ (range (signed (generators Q))) := by
  let v i := if 0 ≤ w i then generators Q i else -generators Q i
  have ev (i) : |w i| • v i = w i • generators Q i := by
    dsimp only [v]; split_ifs with h
    · rw [abs_of_nonneg h]
    simp [abs_of_neg (lt_of_not_ge h)]
  have eq : (∑ i, w i • (PiLp.single 1 i 1 : L1 N)) = w := by
    ext j
    simp [Pi.single_apply,mul_ite]
  have eq' : (∑ i, |w i| • v i) = Q w := by simp_rw [ev,generators,← map_smul]; rw [← map_sum,eq]
  rw [← eq']
  apply (convex_convexHull _ _).sum_mem (fun _ _ => abs_nonneg _) (by simpa [PiLp.norm_eq_of_L1,Real.norm_eq_abs] using hw)
  intro i _
  apply subset_convexHull
  unfold v
  split_ifs
  · exact ⟨.inl i,rfl⟩
  exact ⟨.inr i,rfl⟩

theorem quotient_vertices [Nontrivial X] (Q : L1 N →ₗ[ℝ] X) (h : QuotNorm Q) :
    ballVertices X ⊆ range (signed (generators Q)) := by
  have sub : convexHull ℝ (range (signed (generators Q))) ⊆ closedBall (0 : X) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨(i|i),rfl⟩ <;> simpa [signed,generators] using h.1 (PiLp.single 1 i 1)
  intro x hx
  have hu : ‖x‖ = 1 := by simpa using extremePoints_closedBall_subset_sphere hx
  obtain ⟨w,he,hw⟩ := norm_attained Q h x
  have hv := l1_convex Q w (hw.trans hu)
  rw [he] at hv
  exact extremePoints_convexHull_subset (inter_extremePoints_subset_extremePoints_of_subset sub ⟨hv,hx⟩)

def Conclusion (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (d N : ℕ) : Prop :=
    ∃ k l : ℕ, ∃ u : Fin k → X, ∃ w : Fin l → X,
      (d : ℝ)/(4*Real.log (2*(N : ℝ))^2) ≤ k ∧
      (∀ i, signed u i ∈ ballVertices X) ∧ (∀ i j, i ≠ j → PairOne (u i) (u j)) ∧
      (∀ a b, a ≠ b → dist (signed u a) (signed u b) = 2) ∧
      (∀ j, w j ∈ ballVertices X) ∧ LOne w ∧
      (d : ℝ)/(1040*Real.log (2*(N : ℝ))^2) ≤ l ∧
      (1/2080 : ℝ)*max (Real.sqrt d/Real.log (2*(N : ℝ))) (d/Real.log (2*(N : ℝ))^3) ≤ l

theorem quotient_map [FiniteDimensional ℝ X] {d : ℕ} (hd : finrank ℝ X = d+1)
    (Q : L1 N →ₗ[ℝ] X) (h : QuotNorm Q) : Conclusion X d N := by
  have := Module.nontrivial_of_finrank_pos (R := ℝ) (M := X) (by rw [hd]; omega)
  have sub := quotient_vertices Q h
  have hf := Set.finite_range (signed (generators Q))
  apply equilateral_and_lone hd (hf.subset sub)
  refine (Set.ncard_le_ncard sub hf).trans ?_
  rw [← Set.image_univ]
  exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp [Nat.card_eq_fintype_card,two_mul])

/-- Theorem 36 for the standard normed quotient by a linear subspace. -/
theorem quotient_space (S : Submodule ℝ (L1 N)) [IsClosed (S : Set (L1 N))]
    {d : ℕ} (hd : finrank ℝ (L1 N ⧸ S) = d+1) : Conclusion (L1 N ⧸ S) d N :=
  quotient_map hd S.mkQ ⟨fun x => Submodule.Quotient.norm_mk_le S x,fun x _ h => Submodule.Quotient.norm_mk_lt x h⟩
theorem finrank_L1 : finrank ℝ (L1 N) = N := by
  convert (WithLp.linearEquiv 1 ℝ (Fin N → ℝ)).finrank_eq
  simp

theorem one_le_of_quotient (S : Submodule ℝ (L1 N)) {d : ℕ} (hd : finrank ℝ (L1 N ⧸ S) = d+1) :
    1 ≤ N := by
  have := Submodule.finrank_quotient_le S
  rw [finrank_L1, hd] at this
  omega

/-- The upper half of the Θ(log² N) statement in the introduction: a quotient of
ℓ₁^N of dimension d+1 containing no isometric ℓ₁² has d ≤ 4 log²(2N). -/
theorem quotient_no_pair (S : Submodule ℝ (L1 N)) [IsClosed (S : Set (L1 N))] {d : ℕ}
    (hd : finrank ℝ (L1 N ⧸ S) = d+1) (h : ∀ x y : L1 N ⧸ S, ¬ PairOne x y) :
    (d : ℝ) ≤ 4*Real.log (2*(N : ℝ))^2 := by
  obtain ⟨k,l,u,w,hk,-,hp,-⟩ := quotient_space S hd
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast one_le_of_quotient S hd
  have hL : 0 < Real.log (2*(N : ℝ)) := Real.log_pos (by linarith)
  have hk1 : k ≤ 1 := by
    by_contra! h2
    exact h _ _ (hp ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp [Fin.ext_iff]))
  have : (d : ℝ)/(4*Real.log (2*(N : ℝ))^2) ≤ 1 := hk.trans (by exact_mod_cast hk1)
  rwa [div_le_one (by positivity)] at this

/-- Theorem 36 for quotients of ℓ₁^N with N ≤ (d+1)^A: an isometric ℓ₁^l spanned by
vertices of the unit ball, with l of order d/log² d for fixed A. The paper states
d/log³ d. -/
theorem quotient_polynomial (S : Submodule ℝ (L1 N)) [IsClosed (S : Set (L1 N))] {d : ℕ}
    (hd : finrank ℝ (L1 N ⧸ S) = d+1) (h1 : 1 ≤ d) {A : ℝ}
    (hN : (N : ℝ) ≤ ((d : ℝ)+1)^A) :
    ∃ l : ℕ, ∃ w : Fin l → L1 N ⧸ S, (∀ j, w j ∈ ballVertices (L1 N ⧸ S)) ∧ LOne w ∧
      (d : ℝ)/(1040*((A+1)*Real.log ((d : ℝ)+1))^2) ≤ l := by
  obtain ⟨k,l,u,w,-,-,-,-,hw,hl,hb,-⟩ := quotient_space S hd
  refine ⟨l,w,hw,hl,le_trans ?_ hb⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast one_le_of_quotient S hd
  have hD : (2 : ℝ) ≤ (d : ℝ)+1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast h1
    linarith
  have hL : 0 < Real.log (2*(N : ℝ)) := Real.log_pos (by linarith)
  have hlog : Real.log (2*(N : ℝ)) ≤ (A+1)*Real.log ((d : ℝ)+1) := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have h2 : Real.log 2 ≤ Real.log ((d : ℝ)+1) := Real.log_le_log (by norm_num) hD
    have h3 : Real.log N ≤ A*Real.log ((d : ℝ)+1) :=
      (Real.log_le_log (by linarith) hN).trans_eq (Real.log_rpow (by linarith) A)
    linarith
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)

end Ball

end TopologicalFLM
