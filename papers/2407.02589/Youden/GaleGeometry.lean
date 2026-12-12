module

public import Youden.Rows
public import Youden.Radon

@[expose] public section

/-! # The two centered Gaussian laws and bases of affine dependences -/

noncomputable section

namespace Youden

open MeasureTheory ProbabilityTheory Set Submodule Module WithLp
open scoped RealInnerProductSpace

/-- Subtract the sample barycenter from every point. -/
def centerPoints {n d : ℕ} (x : Fin n → Pt d) (i : Fin n) : Pt d := x i - (n : ℝ)⁻¹ • ∑ j, x j

/-- Definition 8. The law of independent points translated to their sample barycenter. -/
def rho (n d : ℕ) : Measure (Fin n → Pt d) := (gaussPts n d).map centerPoints

/-- Project each column onto the hyperplane perpendicular to the all-ones vector. -/
def centerColumns {n d : ℕ} (w : Fin n → Pt d) (i : Fin n) : Pt d := (sumZero d).starProjection (w i)

/-- Definition 10. Independent Gaussian columns projected onto the zero-sum hyperplane. -/
def nu (n d : ℕ) : Measure (Fin n → Pt d) := (gaussPts n d).map centerColumns

@[fun_prop] theorem continuous_centerPoints (n d : ℕ) : Continuous (@centerPoints n d) := by
  unfold centerPoints
  fun_prop

@[fun_prop] theorem continuous_centerColumns (n d : ℕ) : Continuous (@centerColumns n d) := by
  unfold centerColumns
  fun_prop

@[simp] theorem coordinateRows_coordinateRows {n d : ℕ} (x : Fin n → Pt d) : coordinateRows (coordinateRows x) = x := by
  funext i
  ext j
  rfl

theorem centerColumns_apply {n d : ℕ} (w : Fin n → Pt d) (i : Fin n) (j : Fin d) :
    centerColumns w i j = w i j - (∑ l, w i l) / (d : ℝ) := by
  have h : ‖ones d‖ ^ 2 = (d : ℝ) := by rw [← real_inner_self_eq_norm_sq, inner_ones]; simp
  simp [centerColumns, sumZero, starProjection_orthogonal_val, starProjection_singleton, inner_ones, h]

theorem transpose_centerPoints {n d : ℕ} (x : Fin n → Pt d) : coordinateRows (centerPoints x) = centerColumns (coordinateRows x) := by
  funext j
  ext i
  rw [centerColumns_apply]
  change x i j - (n : ℝ)⁻¹ * (EuclideanSpace.proj j (∑ l, x l)) = x i j - (∑ l, x l j) / (n : ℝ)
  rw [map_sum, div_eq_inv_mul]
  rfl

/-- Transposition takes the barycentrically centered point law to the projected column law. -/
theorem map_coordinateRows_rho (n d : ℕ) : (rho n d).map coordinateRows = nu d n := by
  unfold rho nu
  rw [Measure.map_map (continuous_coordinateRows n d).measurable (continuous_centerPoints n d).measurable,
    ← map_coordinateRows n d, Measure.map_map (continuous_centerColumns d n).measurable (continuous_coordinateRows n d).measurable]
  exact congrArg (Measure.map · (gaussPts n d)) (funext transpose_centerPoints)

theorem map_coordinateRows_nu (n d : ℕ) : (nu n d).map coordinateRows = rho d n := by
  rw [← map_coordinateRows_rho d n, Measure.map_map (continuous_coordinateRows n d).measurable
    (continuous_coordinateRows d n).measurable, show (@coordinateRows n d) ∘ (@coordinateRows d n) = id from funext coordinateRows_coordinateRows,
    Measure.map_id]

/-- Observation 11. Every orthogonal transformation fixing the all-ones vector preserves `ν`. -/
theorem nu_invariant (n d : ℕ) (U : Pt d ≃ₗᵢ[ℝ] Pt d) (hU : U (ones d) = ones d) :
    (nu n d).map (fun z i => U (z i)) = nu n d := by
  let rot (w : Fin n → Pt d) := fun i => U (w i)
  have cont : Continuous rot := continuous_pi fun i => U.continuous.comp (continuous_apply i)
  have comm : rot ∘ centerColumns = centerColumns ∘ rot := by
    funext w i
    change U ((sumZero d).starProjection (w i)) = (sumZero d).starProjection (U (w i))
    have ip : inner ℝ (ones d) (U (w i)) = inner ℝ (ones d) (w i) := by
      simpa only [hU] using U.inner_map_map (ones d) (w i)
    simp only [sumZero, starProjection_orthogonal_val, starProjection_singleton, map_sub, map_smul, hU, ip]
  have law : MeasurePreserving rot (gaussPts n d) (gaussPts n d) := measurePreserving_pi _ _
    (fun _ => (show MeasurePreserving U (stdGaussian (Pt d)) (stdGaussian (Pt d)) from ⟨U.continuous.measurable, stdGaussian_map U⟩))
  change ((gaussPts n d).map centerColumns).map rot = (gaussPts n d).map centerColumns
  rw [Measure.map_map cont.measurable (continuous_centerColumns n d).measurable, comm,
    ← Measure.map_map (continuous_centerColumns n d).measurable cont.measurable, law.map_eq]

/-- A labeled point configuration is a Gale dual when its coordinate rows are a basis
of the full space of affine dependences of the other configuration. -/
def IsGaleDual {n p q : ℕ} (x : Fin n → Pt p) (y : Fin n → Pt q) : Prop :=
  LinearIndependent ℝ (coordinateRows y) ∧ ∀ l : Pt n,
    l ∈ span ℝ (range (coordinateRows y)) ↔ IsAffRel x l.ofLp

/-- Euclidean coordinates for the zero-sum hyperplane in `m+1` dimensions, including `m=0`. -/
def galeIsometry (m : ℕ) : sumZero (m+1) ≃ₗᵢ[ℝ] Pt m := by
  let _ : Fact (finrank ℝ (Pt (m+1)) = m+1) := ⟨by simp⟩
  have ne : ones (m+1) ≠ 0 := by
    intro he
    have h := congrArg (fun v : Pt (m+1) => v 0) he
    simp at h
  exact (OrthonormalBasis.fromOrthogonalSpanSingleton m ne).repr

/-- The isometric embedding of `ℝ^m` as the zero-sum hyperplane in `ℝ^(m+1)`. -/
def galeLift (m : ℕ) : Pt m →ₗᵢ[ℝ] Pt (m+1) := (sumZero (m+1)).subtypeₗᵢ.comp (galeIsometry m).symm.toLinearIsometry

theorem sum_galeLift (m : ℕ) (v : Pt m) : ∑ i, galeLift m v i = 0 := (mem_sumZero _).mp ((galeIsometry m).symm v).2

private theorem mem_orthogonal_rows {n p : ℕ} (X : Fin p → Pt n) (v : Pt n) :
    v ∈ (span ℝ (range X))ᗮ ↔ ∀ i, inner ℝ v (X i) = 0 := by
  constructor
  · exact fun h i => (mem_orthogonal' _ _).mp h _ (subset_span (mem_range_self i))
  · intro h
    have inc : span ℝ (range X) ≤ (innerSL ℝ v).ker := span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)
    exact (mem_orthogonal' _ _).mpr fun _ hw => inc hw

private theorem affRel_iff_orthogonal {n p : ℕ} (X : Fin p → Pt n) (l : Pt n) :
    IsAffRel (coordinateRows X) l.ofLp ↔ (∑ i, l i) = 0 ∧ ∀ j, inner ℝ l (X j) = 0 := by
  have coord (j : Fin p) : (∑ i, l i • coordinateRows X i) j = inner ℝ l (X j) := by
    change EuclideanSpace.proj j (∑ i, l i • coordinateRows X i) = _
    rw [map_sum]
    simp [PiLp.inner_apply, mul_comm]
  refine and_congr_right fun _ => ⟨fun h j => (coord j).symm.trans (congrArg (fun w : Pt p => w j) h), ?_⟩
  intro h
  ext j
  exact (coord j).trans (h j)

/-- Lifting two complementary row families into the sample hyperplane and transposing gives
a full Gale basis, with the dependence equation written in the original labels. -/
theorem gale_from_complement {p q m : ℕ} (X : Fin p → Pt m) (Y : Fin q → Pt m)
    (ind : LinearIndependent ℝ Y) (compl : span ℝ (range Y) = (span ℝ (range X))ᗮ) :
    IsGaleDual (coordinateRows (galeLift m ∘ X)) (coordinateRows (galeLift m ∘ Y)) := by
  let L := galeLift m
  have span_map : (span ℝ (range Y)).map L.toLinearMap = span ℝ (range (L ∘ Y)) := by rw [Submodule.map_span, range_comp]; rfl
  refine ⟨?_, fun l => ?_⟩
  · rw [coordinateRows_coordinateRows]
    exact ind.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr L.injective)
  · rw [coordinateRows_coordinateRows, affRel_iff_orthogonal, ← span_map, compl]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨sum_galeLift _ _, fun j => (L.inner_map_map v (X j)).trans ((mem_orthogonal_rows X v).mp hv j)⟩
    · rintro ⟨hs, ho⟩
      let u : sumZero (m+1) := ⟨l, (mem_sumZero l).mpr hs⟩
      let v := galeIsometry m u
      have eq : L v = l := congrArg Subtype.val ((galeIsometry m).symm_apply_apply u)
      refine ⟨v, (mem_orthogonal_rows X v).mpr fun j => ?_, eq⟩
      exact (L.inner_map_map v (X j)).symm.trans (eq ▸ ho j)

theorem complementary_row_spans {p q : ℕ} {X : Fin p → Pt (p+q)} {Y : Fin q → Pt (p+q)}
    (orth : ∀ i j, inner ℝ (X i) (Y j) = 0) (indX : LinearIndependent ℝ X) (indY : LinearIndependent ℝ Y) :
    span ℝ (range Y) = (span ℝ (range X))ᗮ := by
  apply Submodule.eq_of_le_of_finrank_le (span_le.mpr ?_)
  · have dim := (span ℝ (range X)).finrank_add_finrank_orthogonal
    rw [finrank_span_eq_card indX, Fintype.card_fin, finrank_euclideanSpace_fin] at dim
    rw [finrank_span_eq_card indY, Fintype.card_fin]
    omega
  · rintro _ ⟨j, rfl⟩
    exact (mem_orthogonal_rows X (Y j)).mpr fun i => (real_inner_comm _ _).trans (orth i j)

end Youden
