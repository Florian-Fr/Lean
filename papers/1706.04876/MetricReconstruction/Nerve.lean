module

public import MetricReconstruction.LocallyFinite
public import PaperLib.AlgebraicTopology.SimplicialComplex.HomotopyNerve

@[expose] public section

/-!
# Stars and the nerve theorem: Remark 6.5, Proposition 6.6, Remark 6.7 of arXiv:1706.04876

For a simplicial complex `K` on a metric space `X` and a finite set `σ ⊆ X`, the star `st(σ)` is
the set of laws of `K^m` whose support contains `σ` (`vertexStar`). The stars of the vertices
cover `K^m`, `⋂_{x ∈ σ} st(x) = st(σ)` (`iInter_vertexStar`), and `st(σ)` is nonempty exactly when
`σ` is a face (`vertexStar_nonempty_iff`), so the nerve of the cover is `K` (`nerve_vertexStar`).
A nonempty star deformation retracts to the barycenter of `σ` along straight lines
(`contractibleSpace_vertexStar`). When the stars of the vertices are open, Hatcher's nerve theorem
(vendored from PaperLib, `AbstractSimplicialComplex.nerveHomotopyEquiv_of_pseudoMetric`) gives
`|K| ≃ K^m` (`remark_6_5`). For a discrete space `X` the stars are open, since the mass at an
isolated point depends continuously on the law (`proposition_6_6`, and Main Theorem (3)). For
`X = ℝ` the star of `0` in `VR^m_≤(ℝ; r)` is not open (`remark_6_7`).
-/

noncomputable section

open Topology Filter TopComb AbstractSimplicialComplex
open scoped ContinuousMap

namespace MetricReconstruction

variable {X : Type*}

/-- The uniform law `Σ_{x ∈ σ} |σ|⁻¹ δ_x` on a nonempty finite set, the barycenter of `σ`. -/
def faceBarycenter (σ : Finset X) (hσ : σ.Nonempty) : FiniteProbability X :=
  ⟨⟨Finsupp.indicator σ fun _ _ => (σ.card : ℝ)⁻¹,
    fun x => by
      classical
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      rw [Finsupp.indicator_apply]
      split_ifs <;> positivity,
    by
      classical
      rw [Finsupp.sum_of_support_subset _ (Finsupp.support_indicator_subset _ _) _ (by simp)]
      rw [Finset.sum_congr rfl fun x hx => Finsupp.indicator_of_mem hx _, Finset.sum_const,
        nsmul_eq_mul]
      exact mul_inv_cancel₀ (by exact_mod_cast hσ.card_pos.ne')⟩⟩

theorem weights_faceBarycenter_pos {σ : Finset X} (hσ : σ.Nonempty) {x : X} (hx : x ∈ σ) :
    0 < (faceBarycenter σ hσ).weights x := by
  change 0 < (Finsupp.indicator σ fun _ _ => (σ.card : ℝ)⁻¹) x
  rw [Finsupp.indicator_of_mem hx]
  exact inv_pos.mpr (by exact_mod_cast hσ.card_pos)

theorem support_faceBarycenter {σ : Finset X} (hσ : σ.Nonempty) :
    (faceBarycenter σ hσ).weights.support = σ := by
  refine le_antisymm (Finsupp.support_indicator_subset _ _) fun x hx => ?_
  exact Finsupp.mem_support_iff.mpr (weights_faceBarycenter_pos hσ hx).ne'

/-- The star `st(σ)` of a finite set `σ ⊆ X` in `K^m`: the laws whose support contains `σ` (Remark
6.5 of arXiv:1706.04876). -/
def vertexStar {S : Type*} [SetLike S (Finset X)] (K : S) (σ : Finset X) :
    Set (ComplexThickening K) :=
  {μ | σ ⊆ μ.1.weights.support}

section Stars

variable {S : Type*} [SetLike S (Finset X)] (K : S)

/-- `⋂_{x ∈ σ} st(x) = st(σ)` (Remark 6.5 of arXiv:1706.04876). -/
theorem iInter_vertexStar (σ : Finset X) : ⋂ x ∈ σ, vertexStar K {x} = vertexStar K σ := by
  ext μ
  simp [vertexStar, Finset.subset_iff]

/-- The stars of the vertices cover `K^m`. -/
theorem iUnion_vertexStar : ⋃ x : X, vertexStar K {x} = Set.univ := by
  refine Set.eq_univ_of_forall fun μ => ?_
  obtain ⟨x, hx⟩ := μ.1.support_nonempty
  exact Set.mem_iUnion.mpr ⟨x, by simpa [vertexStar] using hx⟩

end Stars

section Complex

variable (K : AbstractSimplicialComplex X)

/-- A nonempty finite set has a nonempty star exactly when it is a face (Remark 6.5 of
arXiv:1706.04876). -/
theorem vertexStar_nonempty_iff {σ : Finset X} (hσ : σ.Nonempty) :
    (vertexStar K σ).Nonempty ↔ σ ∈ K := by
  constructor
  · rintro ⟨μ, hμ⟩
    exact (K.isRelLowerSet_faces μ.2).2 hμ hσ
  · intro hK
    refine ⟨⟨faceBarycenter σ hσ, ?_⟩, ?_⟩
    · rw [support_faceBarycenter]; exact hK
    · change σ ⊆ (faceBarycenter σ hσ).weights.support
      rw [support_faceBarycenter]

theorem vertexStar_singleton_nonempty (x : X) : (vertexStar K {x}).Nonempty :=
  (vertexStar_nonempty_iff K (Finset.singleton_nonempty x)).mpr (K.singleton_mem x)

/-- The nerve of the cover of `K^m` by the stars of the vertices is `K` (Remark 6.5 of
arXiv:1706.04876). -/
theorem nerve_vertexStar :
    nerve (fun x => vertexStar K {x}) (vertexStar_singleton_nonempty K) = K := by
  ext σ
  change σ.Nonempty ∧ (⋂ x ∈ σ, vertexStar K {x}).Nonempty ↔ σ ∈ K
  rw [iInter_vertexStar]
  exact ⟨fun h => (vertexStar_nonempty_iff K h.1).mp h.2,
    fun h => ⟨(K.isRelLowerSet_faces h).1,
      (vertexStar_nonempty_iff K ((K.isRelLowerSet_faces h).1)).mpr h⟩⟩

/-- A convex combination of two masses that are positive is positive. -/
theorem convex_comb_pos {a b : ℝ} (t : unitInterval) (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - (t : ℝ)) * a + t * b := by
  have h1 : (1 - (t : ℝ)) * min a b ≤ (1 - (t : ℝ)) * a :=
    mul_le_mul_of_nonneg_left (min_le_left a b) (sub_nonneg.mpr t.2.2)
  have h2 : (t : ℝ) * min a b ≤ t * b := mul_le_mul_of_nonneg_left (min_le_right a b) t.2.1
  have h3 : 0 < min a b := lt_min ha hb
  nlinarith

variable [MetricSpace X]

/-- The barycenter `b_σ` of a face `σ`, as a point of its star. -/
def starCenter {σ : Finset X} (hσ : σ ∈ K) : vertexStar K σ :=
  ⟨⟨faceBarycenter σ (K.isRelLowerSet_faces hσ).1, by rw [support_faceBarycenter]; exact hσ⟩, by
    show σ ⊆ (faceBarycenter σ (K.isRelLowerSet_faces hσ).1).weights.support
    rw [support_faceBarycenter]⟩

/-- The straight-line homotopy `(μ, t) ↦ (1 − t)μ + t b_σ` from the identity of `st(σ)` to the
barycenter `b_σ` of `σ`. -/
def vertexStarContraction {σ : Finset X} (hσ : σ ∈ K) :
    ContinuousMap.Homotopy (ContinuousMap.id (vertexStar K σ))
      (ContinuousMap.const _ (starCenter K hσ)) := by
  have hne := (K.isRelLowerSet_faces hσ).1
  let b := faceBarycenter σ hne
  have hface (p : unitInterval × vertexStar K σ) :
      (FiniteProbability.mix p.1 p.2.1.1 b).weights.support ∈ K := by
    refine (K.isRelLowerSet_faces p.2.1.2).2 (fun x hx => ?_)
      (FiniteProbability.mix p.1 p.2.1.1 b).support_nonempty
    have h := FiniteProbability.support_mix_subset p.1 p.2.1.1 b hx
    simp only [Set.mem_union, Finset.mem_coe, b, support_faceBarycenter] at h
    exact h.elim id fun h => p.2.2 h
  have hstar (p : unitInterval × vertexStar K σ) :
      σ ⊆ (FiniteProbability.mix p.1 p.2.1.1 b).weights.support := by
    intro x hx
    rw [Finsupp.mem_support_iff, FiniteProbability.weights_mix]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have hμ : 0 < p.2.1.1.weights x := lt_of_le_of_ne (p.2.1.1.nonneg x)
      (Finsupp.mem_support_iff.mp (p.2.2 hx)).symm
    exact (convex_comb_pos p.1 hμ (weights_faceBarycenter_pos hne hx)).ne'
  refine
    { toFun := fun p => ⟨⟨FiniteProbability.mix p.1 p.2.1.1 b, hface p⟩, hstar p⟩
      continuous_toFun := ?_
      map_zero_left := fun μ => ?_
      map_one_left := fun μ => ?_ }
  · refine Continuous.subtype_mk ?_ _
    exact ComplexThickening.continuous_mix_of_continuous
      (g := fun p : unitInterval × vertexStar K σ => p.2.1)
      (h := fun _ => ⟨b, by rw [support_faceBarycenter]; exact hσ⟩) continuous_fst
      (continuous_subtype_val.comp continuous_snd) continuous_const hface
  · exact Subtype.ext (Subtype.ext (FiniteProbability.mix_zero _ _))
  · exact Subtype.ext (Subtype.ext (FiniteProbability.mix_one _ _))

/-- A nonempty star is contractible (Remark 6.5 of arXiv:1706.04876). -/
theorem contractibleSpace_vertexStar {σ : Finset X} (hσ : σ ∈ K) :
    ContractibleSpace (vertexStar K σ) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨_, ⟨vertexStarContraction K hσ⟩⟩

/-- **Remark 6.5** of arXiv:1706.04876: if the stars `st(x)` of the vertices are open in `K^m`,
then `K^m` is homotopy equivalent to `|K|`, by the nerve theorem for the cover by stars. -/
theorem remark_6_5 (hopen : ∀ x : X, IsOpen (vertexStar K {x})) :
    Nonempty (Realization K ≃ₕ ComplexThickening K) := by
  have hgood : ∀ σ : Finset X, σ.Nonempty → (⋂ x ∈ σ, vertexStar K {x}).Nonempty →
      ContractibleSpace ↥(⋂ x ∈ σ, vertexStar K {x}) := fun σ hσ hne => by
    rw [iInter_vertexStar] at hne ⊢
    exact contractibleSpace_vertexStar K ((vertexStar_nonempty_iff K hσ).mp hne)
  obtain ⟨e⟩ := nerveHomotopyEquiv_of_pseudoMetric (fun x => vertexStar K {x}) hopen
    (vertexStar_singleton_nonempty K) (iUnion_vertexStar K) hgood
  rw [nerve_vertexStar] at e
  exact ⟨e.symm⟩

/-- The star of an isolated point is open. -/
theorem isOpen_vertexStar_singleton {x : X} (hx : IsOpen ({x} : Set X)) :
    IsOpen (vertexStar K {x}) := by
  have h : vertexStar K {x} = (fun μ : ComplexThickening K => μ.1.weights x) ⁻¹' Set.Ioi 0 := by
    ext μ
    simp only [vertexStar, Finset.singleton_subset_iff, Finsupp.mem_support_iff,
      Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
    exact ⟨fun h => lt_of_le_of_ne (μ.1.nonneg x) (Ne.symm h), ne_of_gt⟩
  rw [h]
  exact isOpen_Ioi.preimage
    ((ComplexThickeningAux.continuous_weights_apply hx).comp continuous_subtype_val)

/-- **Proposition 6.6** of arXiv:1706.04876: for a simplicial complex `K` on a discrete metric
space `X`, the metric thickening `K^m` is homotopy equivalent to `|K|`. -/
theorem proposition_6_6 [DiscreteTopology X] :
    Nonempty (Realization K ≃ₕ ComplexThickening K) :=
  remark_6_5 K fun _ => isOpen_vertexStar_singleton K (isOpen_discrete _)

end Complex

variable [MetricSpace X]

/-- **Main Theorem (3)** of arXiv:1706.04876, convention `<`: for a discrete metric space `X` and
`r > 0`, `VR^m_<(X; r)` is homotopy equivalent to `VR_<(X; r)`. -/
theorem main_theorem_3_lt [DiscreteTopology X] {r : ℝ} (hr : 0 < r) :
    Nonempty (Realization (vietorisRipsLtComplex X hr) ≃ₕ
      ComplexThickening (vietorisRipsLt X r)) :=
  proposition_6_6 (vietorisRipsLtComplex X hr)

/-- **Main Theorem (3)** of arXiv:1706.04876, convention `≤`: for a discrete metric space `X` and
`r > 0`, `VR^m_≤(X; r)` is homotopy equivalent to `VR_≤(X; r)`. -/
theorem main_theorem_3_le [DiscreteTopology X] {r : ℝ} (hr : 0 < r) :
    Nonempty (Realization (vietorisRipsLeComplex X hr.le) ≃ₕ
      ComplexThickening (vietorisRipsLe X r)) :=
  proposition_6_6 (vietorisRipsLeComplex X hr.le)

section Remark67

/-- The weight `1/2`. -/
def halfWeight : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The law `½ δ_a + ½ δ_b` on `ℝ`. -/
def halfPair (a b : ℝ) : FiniteProbability ℝ :=
  FiniteProbability.mix halfWeight (FiniteProbability.dirac a) (FiniteProbability.dirac b)

theorem support_halfPair_subset (a b : ℝ) : (halfPair a b).weights.support ⊆ {a, b} := by
  intro z hz
  have h := FiniteProbability.support_mix_subset halfWeight _ _ hz
  simp only [Set.mem_union, Finset.mem_coe, FiniteProbability.support_dirac,
    Finset.mem_singleton] at h
  rcases h with rfl | rfl <;> simp

theorem halfPair_mem {r : ℝ} (hr : 0 < r) {a b : ℝ} (hab : dist a b ≤ r) :
    (halfPair a b).weights.support ∈ vietorisRipsLeComplex ℝ hr.le := by
  refine ⟨(halfPair a b).support_nonempty, fun x hx y hy => ?_⟩
  have hx' := support_halfPair_subset a b hx
  have hy' := support_halfPair_subset a b hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
    first | simpa using hr.le | exact hab | (rw [dist_comm]; exact hab)

/-- The laws `½ δ_{1/(i+1)} + ½ δ_{r+1/(i+1)}` of `VR^m_≤(ℝ; r)` in Remark 6.7. -/
def remarkSeq {r : ℝ} (hr : 0 < r) (i : ℕ) : ComplexThickening (vietorisRipsLe ℝ r) :=
  ⟨halfPair (1 / ((i : ℝ) + 1)) (r + 1 / ((i : ℝ) + 1)), halfPair_mem hr (by
    rw [Real.dist_eq, show 1 / ((i : ℝ) + 1) - (r + 1 / ((i : ℝ) + 1)) = -r by ring, abs_neg,
      abs_of_pos hr])⟩

/-- The limit `½ δ_0 + ½ δ_r` in Remark 6.7. -/
def remarkLimit {r : ℝ} (hr : 0 < r) : ComplexThickening (vietorisRipsLe ℝ r) :=
  ⟨halfPair 0 r, halfPair_mem hr (by rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hr])⟩

/-- **Remark 6.7** of arXiv:1706.04876: for `X = ℝ` and `r > 0`, the laws
`½ δ_{1/i} + ½ δ_{r+1/i}` converge to `½ δ_0 + ½ δ_r` in `VR^m_≤(ℝ; r)`; the limit lies in the
star of `0` and no term of the sequence does, so the star of `0` is not open. -/
theorem remark_6_7 {r : ℝ} (hr : 0 < r) :
    Tendsto (remarkSeq hr) atTop (𝓝 (remarkLimit hr)) ∧
      remarkLimit hr ∈ vertexStar (vietorisRipsLe ℝ r) {0} ∧
      (∀ i, remarkSeq hr i ∉ vertexStar (vietorisRipsLe ℝ r) {0}) ∧
      ¬ IsOpen (vertexStar (vietorisRipsLe ℝ r) {0}) := by
  have hlim : Tendsto (remarkSeq hr) atTop (𝓝 (remarkLimit hr)) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (g := fun i : ℕ => 1 / ((i : ℝ) + 1)) (fun i => ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
    change dist (halfPair _ _) (halfPair 0 r) ≤ _
    refine (FiniteProbability.dist_mix_mix_le _ _ _ _ _).trans_eq ?_
    simp only [FiniteProbability.dist_dirac, Real.dist_eq, halfWeight, add_sub_cancel_left,
      sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((i : ℝ) + 1))]
    ring
  have hmem : remarkLimit hr ∈ vertexStar (vietorisRipsLe ℝ r) {0} := by
    change {0} ⊆ (halfPair 0 r).weights.support
    rw [Finset.singleton_subset_iff, Finsupp.mem_support_iff]
    simp [halfPair, halfWeight, hr.ne]
    norm_num
  have hnot (i : ℕ) : remarkSeq hr i ∉ vertexStar (vietorisRipsLe ℝ r) {0} := by
    intro h
    have h0 := support_halfPair_subset _ _ (Finset.singleton_subset_iff.mp h)
    have hpos : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0
    rcases h0 with h0 | h0 <;> linarith
  refine ⟨hlim, hmem, hnot, fun hopen => ?_⟩
  obtain ⟨i, hi⟩ := (hlim.eventually (hopen.mem_nhds hmem)).exists
  exact hnot i hi

end Remark67

end MetricReconstruction
