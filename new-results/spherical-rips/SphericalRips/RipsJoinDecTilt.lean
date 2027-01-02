import SphericalRips.RipsLawTilt
import SphericalRips.RipsJoinDecGlue
import TopComb.Nerve.LevelN

/-!
# The exponential tilt on the weak realization (proof of Theorem `thm:join`)

Let `K` be a simplicial complex on a vertex type `ι` with a map `E : ι → ℝ^m`. A point `μ` of the
weak realization `|K|` is a finitely supported probability vector; its mean is
`meanR E μ = ∑ μ(i) E(i)`. The *exponential tilt* of `μ` by `w ∈ ℝ^m` is the point `tiltPt E w μ`
with weights proportional to `μ(i) e^{⟨w, E i⟩}` (manuscript, proof of Theorem `thm:join`).

* `tiltSet E` (the set `U` of the manuscript): the points that some tilt balances. Under the
  general-position hypothesis `GenFaces E K` (no balanced vector on at most `m` vertices of a face),
  these are exactly the points whose support contains a positive basis
  (`mem_tiltSet_iff_isTiltable`), and the balancing parameter `balP E μ` is unique and continuous on
  every closed simplex (`continuousOn_balP_face`).
* `nuPt E μ = T_{w_μ} μ`: the balanced point of `μ`; `zeroSet E` is the zero slice (points of mean
  zero).
* `rhoU E`: a continuous function, positive exactly on `U` and equal to `1` exactly on the zero
  slice; with `1 - rhoU` it is the partition of unity of the open cover `{U, V}`.
* `tiltHomotopy`: the points of `U` deform into the zero slice along their tilts, so `U ≃ Z`
  (`uEquivZ`).
-/

noncomputable section

open Set Topology Filter Real AbstractSimplicialComplex TopComb TopComb.Nerve TauCeti.SetLike
open scoped RealInnerProductSpace unitInterval ContinuousMap

namespace SphericalRips.JoinDec

open Law

variable {m : ℕ} {ι : Type*} {K : AbstractSimplicialComplex ι} (E : ι → Eu m)

/-! ## Mean, partition function and tilt -/

/-- The Euclidean mean of a point of the realization. -/
def meanR (μ : Realization K) : Eu m := μ.1.sum fun i t => t • E i

/-- The partition function `Z_μ(w) = ∑ μ(i) e^{⟨w, E i⟩}`. -/
def tZ (w : Eu m) (μ : Realization K) : ℝ := μ.1.sum fun i t => t * exp ⟪w, E i⟫

/-- The unnormalized mean of the tilt, `∑ μ(i) e^{⟨w, E i⟩} E i`. -/
def tM (w : Eu m) (μ : Realization K) : Eu m := μ.1.sum fun i t => (t * exp ⟪w, E i⟫) • E i

variable {E}

theorem tZ_pos (w : Eu m) (μ : Realization K) : 0 < tZ E w μ := by
  classical
  obtain ⟨i, hi⟩ := (K.isRelLowerSet_faces (support_mem K μ)).1
  unfold tZ
  rw [Finsupp.sum]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (Realization.nonneg K μ j) (exp_pos _).le)
    ⟨i, hi, mul_pos (Realization.pos_of_mem_support K μ hi) (exp_pos _)⟩

theorem tZ_zero (μ : Realization K) : tZ E 0 μ = 1 := by
  simp only [tZ, inner_zero_left, exp_zero, mul_one]
  exact Realization.sum_eq_one K μ

theorem tM_zero (μ : Realization K) : tM E 0 μ = meanR E μ := by
  simp [tM, meanR]

variable (E) in
/-- The coordinates of the tilt. -/
def tiltFs (w : Eu m) (μ : Realization K) : ι →₀ ℝ :=
  Finsupp.onFinset μ.1.support (fun i => μ.1 i * exp ⟪w, E i⟫ / tZ E w μ) fun i hi => by
    rw [Finsupp.mem_support_iff]
    intro h
    simp [h] at hi

theorem tiltFs_apply (w : Eu m) (μ : Realization K) (i : ι) :
    tiltFs E w μ i = μ.1 i * exp ⟪w, E i⟫ / tZ E w μ := by
  simp [tiltFs]

theorem tiltFs_nonneg (w : Eu m) (μ : Realization K) (i : ι) : 0 ≤ tiltFs E w μ i := by
  rw [tiltFs_apply]
  exact div_nonneg (mul_nonneg (Realization.nonneg K μ i) (exp_pos _).le) (tZ_pos w μ).le

theorem tiltFs_eq_zero_iff (w : Eu m) (μ : Realization K) (i : ι) :
    tiltFs E w μ i = 0 ↔ μ.1 i = 0 := by
  rw [tiltFs_apply, div_eq_zero_iff, mul_eq_zero]
  simp [(exp_pos _).ne', (tZ_pos w μ).ne']

theorem support_tiltFs (w : Eu m) (μ : Realization K) :
    (tiltFs E w μ).support = μ.1.support := by
  ext i
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, Ne, Ne, tiltFs_eq_zero_iff]

theorem sum_tiltFs {M : Type*} [AddCommMonoid M] (w : Eu m) (μ : Realization K)
    (g : ι → ℝ → M) (hg : ∀ i, g i 0 = 0) :
    (tiltFs E w μ).sum g = ∑ i ∈ μ.1.support, g i (tiltFs E w μ i) :=
  Finsupp.sum_of_support_subset _ (support_tiltFs w μ).le g fun i _ => hg i

variable (E) in
/-- **The exponential tilt** `T_w μ` as a point of the realization. -/
def tiltPt (w : Eu m) (μ : Realization K) : Realization K :=
  realizationMk (tiltFs E w μ) μ.1.support (support_mem K μ) (tiltFs_nonneg w μ)
    (by
      rw [sum_tiltFs w μ _ fun _ => rfl]
      simp only [tiltFs_apply, ← Finset.sum_div]
      exact div_self (tZ_pos w μ).ne')
    (support_tiltFs w μ).le

theorem tiltPt_apply (w : Eu m) (μ : Realization K) (i : ι) :
    (tiltPt E w μ).1 i = μ.1 i * exp ⟪w, E i⟫ / tZ E w μ :=
  tiltFs_apply w μ i

theorem support_tiltPt (w : Eu m) (μ : Realization K) :
    (tiltPt E w μ).1.support = μ.1.support :=
  support_tiltFs w μ

theorem sum_tiltPt {M : Type*} [AddCommMonoid M] (w : Eu m) (μ : Realization K)
    (g : ι → ℝ → M) (hg : ∀ i, g i 0 = 0) :
    (tiltPt E w μ).1.sum g = ∑ i ∈ μ.1.support, g i ((tiltPt E w μ).1 i) :=
  sum_tiltFs w μ g hg

theorem tiltPt_zero (μ : Realization K) : tiltPt E 0 μ = μ :=
  Subtype.ext (Finsupp.ext fun i => by simp [tiltPt_apply, tZ_zero])

theorem tZ_tiltPt (v w : Eu m) (μ : Realization K) :
    tZ E v (tiltPt E w μ) = tZ E (w + v) μ / tZ E w μ := by
  unfold tZ
  rw [sum_tiltPt w μ (fun i t => t * exp ⟪v, E i⟫) fun _ => zero_mul _, Finsupp.sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tiltPt_apply, inner_add_left, exp_add]
  simp only [tZ]
  ring

theorem tM_tiltPt (v w : Eu m) (μ : Realization K) :
    tM E v (tiltPt E w μ) = (tZ E w μ)⁻¹ • tM E (w + v) μ := by
  unfold tM
  rw [sum_tiltPt w μ (fun i t => (t * exp ⟪v, E i⟫) • E i) fun _ => by simp, Finsupp.sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tiltPt_apply, inner_add_left, exp_add, smul_smul]
  congr 1
  simp only [tZ]
  ring

theorem tiltPt_tiltPt (v w : Eu m) (μ : Realization K) :
    tiltPt E v (tiltPt E w μ) = tiltPt E (w + v) μ := by
  refine Subtype.ext (Finsupp.ext fun i => ?_)
  rw [tiltPt_apply, tiltPt_apply, tiltPt_apply, tZ_tiltPt, inner_add_left, exp_add]
  have h1 := (tZ_pos (E := E) w μ).ne'
  have h2 := (tZ_pos (E := E) (w + v) μ).ne'
  field_simp

theorem meanR_tiltPt (w : Eu m) (μ : Realization K) :
    meanR E (tiltPt E w μ) = (tZ E w μ)⁻¹ • tM E w μ := by
  have h := tM_tiltPt (E := E) 0 w μ
  rw [tM_zero, add_zero] at h
  exact h

/-! ## The set `U` and the balancing parameter -/

variable (E) in
/-- The set `U`: points of the realization balanced by some tilt. -/
def tiltSet : Set (Realization K) := {μ | ∃ w, tM E w μ = 0}

variable (E) in
/-- The zero slice: points of mean zero. -/
def zeroSet : Set (Realization K) := {μ | meanR E μ = 0}

variable (E) in
open Classical in
/-- The balancing parameter `w_μ` (`0` outside `U`). -/
def balP (μ : Realization K) : Eu m := if h : ∃ w, tM E w μ = 0 then h.choose else 0

theorem tM_balP {μ : Realization K} (h : μ ∈ tiltSet E) : tM E (balP E μ) μ = 0 := by
  have h' : ∃ w, tM E w μ = 0 := h
  simp only [balP, h', ↓reduceDIte]
  exact h'.choose_spec

theorem zeroSet_subset_tiltSet : zeroSet E ⊆ tiltSet (K := K) E :=
  fun μ hμ => ⟨0, by rw [tM_zero]; exact hμ⟩

theorem meanR_tiltPt_balP {μ : Realization K} (h : μ ∈ tiltSet E) :
    meanR E (tiltPt E (balP E μ) μ) = 0 := by
  rw [meanR_tiltPt, tM_balP h, smul_zero]

/-! ## Faces -/

variable (E) in
/-- The vertices of a face, as vectors. -/
def fx (τ : Finset ι) : τ → Eu m := fun i => E i

/-- The coordinates of a point on the vertices of a face. -/
def fq (τ : Finset ι) (μ : ι →₀ ℝ) : τ → ℝ := fun i => μ i

theorem sum_eq_face {M : Type*} [AddCommMonoid M] {τ : Finset ι} (μ : ι →₀ ℝ)
    (hμ : μ.support ⊆ τ) (g : ι → ℝ → M) (hg : ∀ i, g i 0 = 0) :
    μ.sum g = ∑ i : τ, g i (μ i) := by
  rw [Finsupp.sum_of_support_subset μ hμ g fun i _ => hg i]
  exact (Finset.sum_coe_sort τ fun i => g i (μ i)).symm

theorem tZ_eq_face {τ : Finset ι} (w : Eu m) (μ : Realization K) (hμ : μ.1.support ⊆ τ) :
    tZ E w μ = tiltZ (fx E τ) (fq τ μ.1) w := by
  rw [tZ, sum_eq_face μ.1 hμ (fun i t => t * exp ⟪w, E i⟫) fun _ => zero_mul _]
  rfl

theorem tM_eq_face {τ : Finset ι} (w : Eu m) (μ : Realization K) (hμ : μ.1.support ⊆ τ) :
    tM E w μ = ∑ i : τ, (fq τ μ.1 i * exp ⟪w, fx E τ i⟫) • fx E τ i := by
  rw [tM, sum_eq_face μ.1 hμ (fun i t => (t * exp ⟪w, E i⟫) • E i) fun _ => by simp]
  rfl

theorem meanR_eq_face {τ : Finset ι} (μ : Realization K) (hμ : μ.1.support ⊆ τ) :
    meanR E μ = ∑ i : τ, fq τ μ.1 i • fx E τ i := by
  rw [meanR, sum_eq_face μ.1 hμ (fun i t => t • E i) fun _ => by simp]
  rfl

theorem fq_nonneg {τ : Finset ι} (μ : Realization K) (i : τ) : 0 ≤ fq τ μ.1 i :=
  Realization.nonneg K μ i

theorem sum_fq {τ : Finset ι} (μ : Realization K) (hμ : μ.1.support ⊆ τ) :
    ∑ i : τ, fq τ μ.1 i = 1 := by
  rw [← Realization.sum_eq_one K μ, sum_eq_face μ.1 hμ _ fun _ => rfl]
  rfl

variable (E) in
/-- **General position on the faces**: no balanced probability vector on a face of `K` uses at
most `m` of its vertices. -/
def GenFaces (K : AbstractSimplicialComplex ι) : Prop :=
  ∀ τ ∈ K, NoSmall (fx E τ) Finset.univ

theorem tiltVec_fq_pos_iff {τ : Finset ι} (w : Eu m) (μ : Realization K) (hμ : μ.1.support ⊆ τ)
    (i : τ) : 0 < tiltVec (fx E τ) (fq τ μ.1) w i ↔ 0 < fq τ μ.1 i := by
  rw [tiltVec, ← tZ_eq_face w μ hμ, div_pos_iff_of_pos_right (tZ_pos w μ)]
  exact ⟨fun h => pos_of_mul_pos_left h (exp_pos _).le, fun h => mul_pos h (exp_pos _)⟩

/-- On a face in general position, `U` is the set of tiltable points. -/
theorem mem_tiltSet_iff_isTiltable (hK : GenFaces E K) {τ : Finset ι} (hτ : τ ∈ K)
    (μ : Realization K) (hμ : μ.1.support ⊆ τ) :
    μ ∈ tiltSet E ↔ IsTiltable (fx E τ) (fq τ μ.1) := by
  classical
  constructor
  · rintro ⟨w, hw⟩
    have hZ := tZ_pos (E := E) w μ
    rw [tZ_eq_face w μ hμ] at hZ
    have hbal : IsBal (fx E τ) Finset.univ (tiltVec (fx E τ) (fq τ μ.1) w) := by
      refine ⟨fun i => div_nonneg (mul_nonneg (fq_nonneg μ i) (exp_pos _).le) hZ.le,
        fun i hi => absurd (Finset.mem_univ i) hi, ?_, ?_⟩
      · simp only [tiltVec, ← Finset.sum_div]
        exact div_self hZ.ne'
      · have : ∑ i : τ, tiltVec (fx E τ) (fq τ μ.1) w i • fx E τ i =
            (tiltZ (fx E τ) (fq τ μ.1) w)⁻¹ • tM E w μ := by
          rw [tM_eq_face w μ hμ, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [tiltVec, smul_smul, div_eq_inv_mul]
        rw [this, hw, smul_zero]
    obtain ⟨-, B, hB, hpos⟩ := isTiltable_of_isBal (hK τ hτ) hbal
    exact ⟨fq_nonneg μ, B, hB, fun i hi =>
      (tiltVec_fq_pos_iff w μ hμ i).1 (hpos i hi)⟩
  · intro h
    obtain ⟨w, hw, -⟩ := exists_balancing h
    refine ⟨w, ?_⟩
    rw [sum_tiltVec_smul_eq_zero_iff h] at hw
    rw [tM_eq_face w μ hμ]
    exact hw

/-- On a face in general position, the balancing parameter is `balW`. -/
theorem balP_eq_balW (hK : GenFaces E K) {τ : Finset ι} (hτ : τ ∈ K) {μ : Realization K}
    (hμ : μ.1.support ⊆ τ) (hU : μ ∈ tiltSet E) :
    balP E μ = balW (fx E τ) (fq τ μ.1) := by
  have ht := (mem_tiltSet_iff_isTiltable hK hτ μ hμ).1 hU
  refine eq_balW ht ?_
  rw [sum_tiltVec_smul_eq_zero_iff ht, ← tM_eq_face _ μ hμ]
  exact tM_balP hU

/-- **Uniqueness of the balancing parameter.** -/
theorem eq_balP (hK : GenFaces E K) {μ : Realization K} {w : Eu m} (hw : tM E w μ = 0) :
    w = balP E μ := by
  have hU : μ ∈ tiltSet E := ⟨w, hw⟩
  have hτ := support_mem K μ
  have ht := (mem_tiltSet_iff_isTiltable hK hτ μ subset_rfl).1 hU
  rw [balP_eq_balW hK hτ subset_rfl hU]
  refine eq_balW ht ?_
  rw [sum_tiltVec_smul_eq_zero_iff ht, ← tM_eq_face _ μ subset_rfl]
  exact hw

theorem balP_eq_zero_iff (hK : GenFaces E K) {μ : Realization K} (hU : μ ∈ tiltSet E) :
    balP E μ = 0 ↔ μ ∈ zeroSet E := by
  constructor
  · intro h
    have := tM_balP hU
    rw [h, tM_zero] at this
    exact this
  · intro h
    exact (eq_balP hK (show tM E 0 μ = 0 by rw [tM_zero]; exact h)).symm

theorem tiltPt_mem_tiltSet {μ : Realization K} (hU : μ ∈ tiltSet E) (v : Eu m) :
    tiltPt E v μ ∈ tiltSet E :=
  ⟨balP E μ - v, by rw [tM_tiltPt, add_sub_cancel, tM_balP hU, smul_zero]⟩

theorem balP_tiltPt (hK : GenFaces E K) {μ : Realization K} (hU : μ ∈ tiltSet E) (v : Eu m) :
    balP E (tiltPt E v μ) = balP E μ - v :=
  (eq_balP hK (by rw [tM_tiltPt, add_sub_cancel, tM_balP hU, smul_zero])).symm

/-! ## Continuity on the closed simplices -/

theorem continuous_ssCoord {τ : Finset ι} (i : ι) :
    Continuous fun x : StandardSimplex τ => x.1 i :=
  (continuous_apply i).comp continuous_induced_dom

theorem support_faceInclusion (τ : Face K) (x : StandardSimplex τ.1) :
    (faceInclusion K τ x).1.support ⊆ τ.1 := by
  rw [faceInclusion_val]; exact StandardSimplex.support_subset x

variable {P : Type*} [TopologicalSpace P]

theorem continuous_tZ_face (τ : Face K) {f : P → StandardSimplex τ.1} (hf : Continuous f)
    {w : P → Eu m} (hw : Continuous w) :
    Continuous fun p => tZ E (w p) (faceInclusion K τ (f p)) := by
  have : (fun p => tZ E (w p) (faceInclusion K τ (f p))) =
      fun p => ∑ i : τ.1, (f p).1 i * exp ⟪w p, E i⟫ := by
    funext p
    rw [tZ, sum_eq_face _ (support_faceInclusion τ (f p)) (fun i t => t * exp ⟪w p, E i⟫)
      fun _ => zero_mul _]
    rfl
  rw [this]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_ssCoord (i : ι)).comp hf).mul (hw.inner continuous_const).rexp

theorem continuous_tM_face (τ : Face K) {f : P → StandardSimplex τ.1} (hf : Continuous f)
    {w : P → Eu m} (hw : Continuous w) :
    Continuous fun p => tM E (w p) (faceInclusion K τ (f p)) := by
  have : (fun p => tM E (w p) (faceInclusion K τ (f p))) =
      fun p => ∑ i : τ.1, ((f p).1 i * exp ⟪w p, E i⟫) • E i := by
    funext p
    rw [tM, sum_eq_face _ (support_faceInclusion τ (f p)) (fun i t => (t * exp ⟪w p, E i⟫) • E i)
      fun _ => by simp]
    rfl
  rw [this]
  exact continuous_finsetSum _ fun i _ =>
    (((continuous_ssCoord (i : ι)).comp hf).mul (hw.inner continuous_const).rexp).smul
      continuous_const

theorem continuous_meanR_face (τ : Face K) {f : P → StandardSimplex τ.1} (hf : Continuous f) :
    Continuous fun p => meanR E (faceInclusion K τ (f p)) := by
  have h := continuous_tM_face (E := E) τ hf (w := fun _ => 0) continuous_const
  simpa only [tM_zero] using h

theorem continuous_meanR : Continuous (meanR (K := K) E) :=
  continuous_iff_faceInclusion.2 fun τ => continuous_meanR_face τ continuous_id

theorem continuous_tiltPt_face (τ : Face K) {f : P → StandardSimplex τ.1} (hf : Continuous f)
    {w : P → Eu m} (hw : Continuous w) :
    Continuous fun p => tiltPt E (w p) (faceInclusion K τ (f p)) := by
  refine continuous_realization_of_support_subset τ.1
    (fun p => (support_tiltPt _ _).trans_subset (support_faceInclusion τ (f p))) fun i => ?_
  simp only [tiltPt_apply, faceInclusion_val]
  exact (((continuous_ssCoord i).comp hf).mul (hw.inner continuous_const).rexp).div
    (by simpa only [faceInclusion_val] using continuous_tZ_face (E := E) τ hf hw)
    fun p => (tZ_pos _ _).ne'

/-- The set `U` meets each closed simplex in an open set. -/
theorem isOpen_tiltSet_face (hK : GenFaces E K) (τ : Face K) :
    IsOpen (faceInclusion K τ ⁻¹' tiltSet E) := by
  classical
  have h : faceInclusion K τ ⁻¹' tiltSet E = ⋃ B ∈ (Finset.univ : Finset (Finset τ.1)),
      {x : StandardSimplex τ.1 | IsPosBasis (fx E τ.1) B ∧ ∀ i ∈ B, 0 < x.1 (i : ι)} := by
    ext x
    rw [mem_preimage, mem_tiltSet_iff_isTiltable hK τ.2 _ (support_faceInclusion τ x)]
    simp only [IsTiltable, mem_iUnion, mem_ofPred_eq, Finset.mem_univ, exists_true_left]
    constructor
    · rintro ⟨-, B, hB, hpos⟩
      exact ⟨B, hB, fun i hi => by simpa [fq] using hpos i hi⟩
    · rintro ⟨B, hB, hpos⟩
      exact ⟨fq_nonneg _, B, hB, fun i hi => by simpa [fq] using hpos i hi⟩
  rw [h]
  refine isOpen_biUnion fun B _ => ?_
  by_cases hB : IsPosBasis (fx E τ.1) B
  · simp only [hB, true_and]
    rw [show {x : StandardSimplex τ.1 | ∀ i ∈ B, 0 < x.1 (i : ι)} =
      ⋂ i ∈ B, {x : StandardSimplex τ.1 | 0 < x.1 (i : ι)} by ext; simp]
    exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (continuous_ssCoord _)
  · simp [hB]

/-- The balancing parameter is continuous on the trace of `U` in each closed simplex. -/
theorem continuousOn_balP_face (hK : GenFaces E K) (τ : Face K) :
    ContinuousOn (fun x => balP E (faceInclusion K τ x)) (faceInclusion K τ ⁻¹' tiltSet E) := by
  have hΦ : Continuous fun x : StandardSimplex τ.1 => (fx E τ.1, fq τ.1 (x : ι →₀ ℝ)) :=
    continuous_const.prodMk (continuous_pi fun i => continuous_ssCoord (i : ι))
  have hmaps : MapsTo (fun x : StandardSimplex τ.1 => (fx E τ.1, fq τ.1 (x : ι →₀ ℝ)))
      (faceInclusion K τ ⁻¹' tiltSet E) (tiltableSet m τ.1) := fun x hx => by
    have := (mem_tiltSet_iff_isTiltable hK τ.2 _ (support_faceInclusion τ x)).1 hx
    simp only [faceInclusion_val] at this
    exact this
  refine (continuousOn_balW.comp hΦ.continuousOn hmaps).congr fun x hx => ?_
  have := balP_eq_balW hK τ.2 (support_faceInclusion τ x) hx
  simpa only [faceInclusion_val, Function.comp_apply] using this

/-- For each radius, the points of a closed simplex balanced by a tilt of norm at most `R` form a
closed set. -/
theorem isClosed_balancedBy_face (τ : Face K) (R : ℝ) :
    IsClosed {x : StandardSimplex τ.1 |
      ∃ w ∈ Metric.closedBall (0 : Eu m) R, tM E w (faceInclusion K τ x) = 0} := by
  have hc : IsCompact (Metric.closedBall (0 : Eu m) R) := isCompact_closedBall _ _
  have : CompactSpace (Metric.closedBall (0 : Eu m) R) := isCompact_iff_compactSpace.1 hc
  have hcl : IsClosed {p : StandardSimplex τ.1 × Metric.closedBall (0 : Eu m) R |
      tM E p.2.1 (faceInclusion K τ p.1) = 0} :=
    isClosed_eq (continuous_tM_face τ continuous_fst (continuous_subtype_val.comp continuous_snd))
      continuous_const
  convert isClosedMap_fst_of_compactSpace _ hcl using 1
  ext x
  simp only [mem_ofPred_eq, mem_image, Prod.exists, Subtype.exists, exists_and_right,
    exists_eq_right]
  exact ⟨fun ⟨w, hw, h⟩ => ⟨w, hw, h⟩, fun ⟨w, hw, h⟩ => ⟨w, hw, h⟩⟩

/-! ## The partition function -/

variable (E) in
open Classical in
/-- The weight `1 / (1 + ‖w_μ‖)` on `U` and `0` outside `U`: a continuous function which is
positive exactly on `U` and equal to `1` exactly on the zero slice. -/
def rhoU (μ : Realization K) : ℝ :=
  if μ ∈ tiltSet E then 1 / (1 + ‖balP E μ‖) else 0

theorem rhoU_nonneg (μ : Realization K) : 0 ≤ rhoU E μ := by
  unfold rhoU; split_ifs
  · positivity
  · exact le_rfl

theorem rhoU_le_one (μ : Realization K) : rhoU E μ ≤ 1 := by
  unfold rhoU; split_ifs
  · rw [div_le_one (by positivity)]; linarith [norm_nonneg (balP E μ)]
  · exact zero_le_one

theorem rhoU_pos_iff (μ : Realization K) : 0 < rhoU E μ ↔ μ ∈ tiltSet E := by
  unfold rhoU; split_ifs with h
  · exact ⟨fun _ => h, fun _ => by positivity⟩
  · exact ⟨fun h' => absurd h' (lt_irrefl _), fun h' => absurd h' h⟩

theorem rhoU_eq_one_iff (hK : GenFaces E K) (μ : Realization K) :
    rhoU E μ = 1 ↔ μ ∈ zeroSet E := by
  unfold rhoU; split_ifs with h
  · rw [div_eq_one_iff_eq (by positivity), ← balP_eq_zero_iff hK h]
    constructor
    · intro h'; exact norm_eq_zero.1 (by linarith)
    · intro h'; rw [h', norm_zero, add_zero]
  · exact ⟨fun h' => absurd h' zero_ne_one, fun h' => absurd (zeroSet_subset_tiltSet h') h⟩

theorem continuous_rhoU (hK : GenFaces E K) : Continuous (rhoU (K := K) E) := by
  refine continuous_iff_faceInclusion.2 fun τ => continuous_iff_continuousAt.2 fun x₀ => ?_
  by_cases h₀ : faceInclusion K τ x₀ ∈ tiltSet E
  · have hO := (isOpen_tiltSet_face hK τ).mem_nhds h₀
    have hc : ContinuousAt (fun x => 1 / (1 + ‖balP E (faceInclusion K τ x)‖)) x₀ :=
      (continuous_const.continuousAt).div
        (continuousAt_const.add ((continuousOn_balP_face hK τ).continuousAt hO).norm)
        (by positivity : (0 : ℝ) < 1 + ‖balP E (faceInclusion K τ x₀)‖).ne'
    refine hc.congr (mem_of_superset hO fun x hx => ?_)
    have hx' : faceInclusion K τ x ∈ tiltSet E := hx
    change _ = rhoU E (faceInclusion K τ x)
    simp only [rhoU, hx', ↓reduceIte]
  · have h0 : (rhoU E ∘ faceInclusion K τ) x₀ = 0 := by simp [rhoU, h₀]
    rw [ContinuousAt, h0, Metric.tendsto_nhds]
    intro ε hε
    have hS := (isClosed_balancedBy_face (E := E) τ (1 / ε)).isOpen_compl.mem_nhds
      (show x₀ ∈ _ from fun ⟨w, _, hw⟩ => h₀ ⟨w, hw⟩)
    filter_upwards [hS] with x hx
    simp only [Function.comp_apply, rhoU, dist_zero_right]
    split_ifs with hU
    · have hR : 1 / ε < ‖balP E (faceInclusion K τ x)‖ := by
        by_contra hle
        push Not at hle
        exact hx ⟨_, by simpa using hle, tM_balP hU⟩
      rw [Real.norm_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hR
      nlinarith [norm_nonneg (balP E (faceInclusion K τ x))]
    · simpa using hε

theorem isOpen_tiltSet (hK : GenFaces E K) : IsOpen (tiltSet (K := K) E) := by
  have : tiltSet (K := K) E = rhoU E ⁻¹' Ioi 0 := by
    ext μ; exact (rhoU_pos_iff μ).symm
  rw [this]
  exact isOpen_Ioi.preimage (continuous_rhoU hK)

theorem isClosed_zeroSet : IsClosed (zeroSet (K := K) E) :=
  isClosed_eq continuous_meanR continuous_const

/-! ## The balanced point and the deformation of `U` onto the zero slice -/

variable (E) in
/-- The balanced point `T_{w_μ} μ` of `μ`. -/
def nuPt (μ : Realization K) : Realization K := tiltPt E (balP E μ) μ

theorem nuPt_mem_zeroSet {μ : Realization K} (h : μ ∈ tiltSet E) : nuPt E μ ∈ zeroSet E :=
  meanR_tiltPt_balP h

theorem nuPt_of_mem_zeroSet (hK : GenFaces E K) {μ : Realization K} (h : μ ∈ zeroSet E) :
    nuPt E μ = μ := by
  rw [nuPt, (balP_eq_zero_iff hK (zeroSet_subset_tiltSet h)).2 h, tiltPt_zero]

theorem support_nuPt (μ : Realization K) : (nuPt E μ).1.support = μ.1.support :=
  support_tiltPt _ _

/-- A map into `U` from a space, continuous on each closed simplex cylinder. -/
theorem continuous_tiltSet_prod (hK : GenFaces E K) [LocallyCompactSpace P]
    {g : P × tiltSet (K := K) E → Realization K}
    (hg : ∀ τ : Face K, Continuous fun q : P × (faceInclusion K τ ⁻¹' tiltSet E) =>
      g (q.1, ⟨faceInclusion K τ q.2, q.2.2⟩)) : Continuous g :=
  (continuous_prod_subtype_iff_faceInclusion_of_isOpen (isOpen_tiltSet hK)).2 hg

theorem continuous_balP_face (hK : GenFaces E K) (τ : Face K) :
    Continuous fun x : (faceInclusion K τ ⁻¹' tiltSet E) => balP E (faceInclusion K τ x) :=
  (continuousOn_iff_continuous_domRestrict.1 (continuousOn_balP_face hK τ))

theorem continuous_tiltSet_of_face (hK : GenFaces E K) {W : Type*} [TopologicalSpace W]
    {g : tiltSet (K := K) E → W}
    (hg : ∀ τ : Face K, Continuous fun x : (faceInclusion K τ ⁻¹' tiltSet E) =>
      g ⟨faceInclusion K τ x, x.2⟩) : Continuous g := by
  have h : Continuous fun q : Unit × tiltSet (K := K) E => g q.2 :=
    (continuous_prod_subtype_iff_faceInclusion_of_isOpen (isOpen_tiltSet hK)).2 fun τ =>
      (hg τ).comp continuous_snd
  exact h.comp (continuous_const.prodMk continuous_id : Continuous fun μ => ((), μ))

theorem continuous_nuPt_tiltSet (hK : GenFaces E K) :
    Continuous fun μ : tiltSet (K := K) E => nuPt E μ.1 :=
  continuous_tiltSet_of_face hK fun τ =>
    continuous_tiltPt_face τ continuous_subtype_val (continuous_balP_face hK τ)

variable (E) in
/-- The zero slice as a space. -/
abbrev ZSl (K : AbstractSimplicialComplex ι) := ↥(zeroSet (K := K) E)

/-- The retraction `U → Z`, `μ ↦ T_{w_μ} μ`. -/
def nuMap (hK : GenFaces E K) : C(tiltSet (K := K) E, ZSl E K) :=
  ⟨fun μ => ⟨nuPt E μ.1, nuPt_mem_zeroSet μ.2⟩, (continuous_nuPt_tiltSet hK).subtype_mk _⟩

/-- The inclusion `Z → U`. -/
def zIncl : C(ZSl E K, tiltSet (K := K) E) :=
  ⟨fun z => ⟨z.1, zeroSet_subset_tiltSet z.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- The deformation of `U` onto the zero slice, `(s, μ) ↦ T_{s w_μ} μ`. -/
def tiltHomotopy (hK : GenFaces E K) :
    (ContinuousMap.id (tiltSet (K := K) E)).Homotopy ((zIncl (E := E)).comp (nuMap hK)) where
  toFun q := ⟨tiltPt E ((q.1 : ℝ) • balP E q.2.1) q.2.1, tiltPt_mem_tiltSet q.2.2 _⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_tiltSet_prod hK
      (g := fun q : I × tiltSet (K := K) E => tiltPt E ((q.1 : ℝ) • balP E q.2.1) q.2.1)
      fun τ => ?_) _
    exact continuous_tiltPt_face τ (continuous_subtype_val.comp continuous_snd)
      ((continuous_subtype_val.comp continuous_fst).smul
        ((continuous_balP_face hK τ).comp continuous_snd))
  map_zero_left μ := Subtype.ext (by simp [tiltPt_zero])
  map_one_left μ := Subtype.ext (by simp [nuMap, zIncl, nuPt])

/-- **`U ≃ Z`** through `μ ↦ T_{w_μ} μ`. -/
def uEquivZ (hK : GenFaces E K) : tiltSet (K := K) E ≃ₕ ZSl E K where
  toFun := nuMap hK
  invFun := zIncl
  left_inv := ContinuousMap.Homotopic.symm ⟨tiltHomotopy hK⟩
  right_inv := by
    have h : (nuMap hK).comp (zIncl (E := E)) = ContinuousMap.id (ZSl E K) :=
      ContinuousMap.ext fun z => Subtype.ext (nuPt_of_mem_zeroSet hK z.2)
    rw [h]

end SphericalRips.JoinDec
