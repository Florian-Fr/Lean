import SphericalRips.RipsGapSimple
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Lemma `lem:band` in full

Manuscript, §`subsec:dependences`. Let `x : ι → ℝ^m` be a labeled tuple (repeated labels
allowed). The balancing polytope of a label set `S` is `P(S) = {p | IsBal x S p}` (module
`RipsGapBand`). A *positive basis* (`IsPosBasis x B`) is a set of `m + 1` labels whose augmented
vectors `(xᵢ, 1)` are linearly independent (`depSub x B = ⊥`) and which carries a positive
dependence with all coordinates positive. The tuple has *full positive span*
(`FullPosSpan x`) if `0` lies in the interior of the convex hull of its points.

In the no-small-circuit band (`NoSmall x S`, which holds for pair bound `-α` with
`0 ≤ α`, `α (m - 1) < 1`, i.e. closed diameter `t < ζ_{n-1}`, by `noSmall_of_pairBound`):

**Lemma `lem:band`(1).**
* `fullPosSpan_iff_exists_isBal`: a positive dependence forces full positive span;
* `exists_isBal_pos`: there is a positive dependence with all coordinates positive;
* `finrank_depSub`: `dim P(S) = |S| - m - 1`;
* `isPosBasis_spt_of_isVert`, `IsPosBasis.exists_isVert`: the vertices of `P(S)` are exactly the
  balancing vectors of the positive bases contained in `S` (with `isVert_iff_mem_extremePoints`,
  these are the extreme points);
* `isVert_card_zeros`: every vertex has exactly `dim P(S)` vanishing coordinates (simplicity);
* `vertSupps_eq_pair`: the two vertices of an edge have supports differing by one exchange;
* `exists_facet`, `finrank_depSub_erase`: a coordinate vanishing somewhere on `P(S)` vanishes on
  a facet (a face of codimension one, with a point where only this coordinate vanishes), and
  distinct such coordinates give distinct facets (`facet_ne`).

**Lemma `lem:band`(2).**
* `IsPosBasis.eventually`, `isClosed_setOf_exists_isBal`: a positive basis persists under small
  perturbations (no band hypothesis), and the existence of a dependence on a fixed label set is
  closed;
* `eventually_isPosBasis_iff`, `eventually_posBases_eq`, `eventually_fullPosSpan_iff`: at every
  tuple in the band the list of positive bases among the labels and full positive span are
  locally constant (both inclusions; repeated labels allowed);
* `isClopen_fullPosSpan`, `isLocallyConstant_posBases`: hence full positive span is open and
  closed in the space `bandTup m ι α` of unit tuples with pair bound `-α`, and the list of positive
  bases is locally constant there.

The perturbation statements rest on Cramer's rule for the augmented `(m+1) × (m+1)` system of a
positive basis (`augSol`, `continuousAt_augSol`), which also gives a uniform ball around `0`
inside the convex hulls of nearby perturbations (`IsPosBasis.eventually_ball`), the input for the
uniform coercivity of the balancing tilt (module `RipsLawTilt`).
-/

noncomputable section

open Finset Module Filter Topology Matrix
open scoped RealInnerProductSpace

namespace SphericalRips.Law

/-! ## Extension by zero -/

section ExtZero

variable {ι κ : Type*}

/-- Extension by zero of a vector on `κ` along `e : κ → ι`. -/
def ext0 (e : κ → ι) (v : κ → ℝ) : ι → ℝ := Function.extend e v 0

theorem ext0_apply {e : κ → ι} (he : Function.Injective e) (v : κ → ℝ) (k : κ) :
    ext0 e v (e k) = v k := he.extend_apply v 0 k

theorem ext0_of_notMem {e : κ → ι} (v : κ → ℝ) {i : ι} (hi : ∀ k, e k ≠ i) : ext0 e v i = 0 := by
  unfold ext0
  rw [Function.extend_apply' v (0 : ι → ℝ) i (fun ⟨k, hk⟩ => hi k hk)]
  rfl

theorem ext0_nonneg {e : κ → ι} (he : Function.Injective e) {v : κ → ℝ} (hv : ∀ k, 0 ≤ v k)
    (i : ι) : 0 ≤ ext0 e v i := by
  by_cases h : ∃ k, e k = i
  · obtain ⟨k, rfl⟩ := h; rw [ext0_apply he]; exact hv k
  · push Not at h; rw [ext0_of_notMem v h]

variable [Fintype κ] [DecidableEq ι]

theorem sum_image_ext0 {M : Type*} [AddCommMonoid M] [Module ℝ M] {e : κ → ι}
    (he : Function.Injective e) (v : κ → ℝ) (f : ι → M) :
    ∑ i ∈ univ.image e, ext0 e v i • f i = ∑ k, v k • f (e k) := by
  rw [sum_image (fun a _ b _ h => he h)]
  exact sum_congr rfl fun k _ => by rw [ext0_apply he]

theorem sum_image_ext0' {e : κ → ι} (he : Function.Injective e) (v : κ → ℝ) :
    ∑ i ∈ univ.image e, ext0 e v i = ∑ k, v k := by
  simpa using sum_image_ext0 he v (fun _ => (1 : ℝ))

theorem mem_image_univ_iff {e : κ → ι} {i : ι} : i ∈ univ.image e ↔ ∃ k, e k = i := by
  simp

end ExtZero

/-! ## The augmented system and Cramer's rule -/

section Aug

variable {m : ℕ} {ι : Type*}

/-- The augmented matrix of `m + 1` labels `e`: its columns are the vectors `(x (e l), 1)`. -/
def augMat (x : ι → Eu m) (e : Fin (m + 1) → ι) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun k l => app (x (e l)) 1 k

/-- The right-hand side `(y, 1)`. -/
def augVec (y : Eu m) : Fin (m + 1) → ℝ := fun k => app y 1 k

theorem augMat_mulVec (x : ι → Eu m) (e : Fin (m + 1) → ι) (v : Fin (m + 1) → ℝ) :
    augMat x e *ᵥ v = fun k => app (∑ l, v l • x (e l)) (∑ l, v l) k := by
  have h : app (∑ l, v l • x (e l)) (∑ l, v l) = ∑ l, v l • app (x (e l)) 1 := by
    simp [smul_app, sum_app]
  funext k
  rw [h]
  simp [augMat, Matrix.mulVec, dotProduct, mul_comm]

theorem augMat_mulVec_eq_iff (x : ι → Eu m) (e : Fin (m + 1) → ι) (v : Fin (m + 1) → ℝ)
    (y : Eu m) : augMat x e *ᵥ v = augVec y ↔ ∑ l, v l • x (e l) = y ∧ ∑ l, v l = 1 := by
  rw [augMat_mulVec]
  constructor
  · intro h
    exact app_inj (by ext k; exact congrFun h k)
  · rintro ⟨h1, h2⟩
    rw [h1, h2]; rfl

theorem augMat_mulVec_eq_zero_iff (x : ι → Eu m) (e : Fin (m + 1) → ι) (v : Fin (m + 1) → ℝ) :
    augMat x e *ᵥ v = 0 ↔ ∑ l, v l • x (e l) = 0 ∧ ∑ l, v l = 0 := by
  rw [augMat_mulVec]
  constructor
  · intro h
    refine app_inj (m := m) ?_
    rw [app_zero]; ext k; exact congrFun h k
  · rintro ⟨h1, h2⟩
    rw [h1, h2, app_zero]; rfl

/-- The Cramer solution of `∑ₗ vₗ x (e l) = y`, `∑ₗ vₗ = 1`. -/
def augSol (x : ι → Eu m) (e : Fin (m + 1) → ι) (y : Eu m) : Fin (m + 1) → ℝ :=
  (augMat x e)⁻¹ *ᵥ augVec y

variable {x : ι → Eu m} {e : Fin (m + 1) → ι}

theorem augSol_spec (h : (augMat x e).det ≠ 0) (y : Eu m) :
    ∑ l, augSol x e y l • x (e l) = y ∧ ∑ l, augSol x e y l = 1 := by
  rw [← augMat_mulVec_eq_iff, augSol, mulVec_mulVec,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), one_mulVec]

theorem eq_augSol (h : (augMat x e).det ≠ 0) {v : Fin (m + 1) → ℝ} {y : Eu m}
    (h1 : ∑ l, v l • x (e l) = y) (h2 : ∑ l, v l = 1) : v = augSol x e y := by
  have hv := (augMat_mulVec_eq_iff x e v y).mpr ⟨h1, h2⟩
  rw [augSol, ← hv, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), one_mulVec]

theorem continuous_app_one_apply (k : Fin (m + 1)) : Continuous fun y : Eu m => app y 1 k := by
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simpa [app] using continuous_const
  · simpa [app] using (EuclideanSpace.proj (𝕜 := ℝ) j).continuous

theorem continuous_augMat (e : Fin (m + 1) → ι) :
    Continuous fun x : ι → Eu m => augMat x e :=
  continuous_matrix fun k l => (continuous_app_one_apply k).comp (continuous_apply (e l))

theorem continuous_augVec : Continuous fun y : Eu m => augVec y :=
  continuous_pi fun k => continuous_app_one_apply k

theorem continuousAt_augMat_inv {x₀ : ι → Eu m} (h : (augMat x₀ e).det ≠ 0) :
    ContinuousAt (fun x : ι → Eu m => (augMat x e)⁻¹) x₀ := by
  have hinv : ContinuousAt Ring.inverse (augMat x₀ e).det := by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ h
  exact (continuousAt_matrix_inv _ hinv).comp (f := fun x : ι → Eu m => augMat x e)
    (continuous_augMat e).continuousAt

/-- Continuity of the Cramer solution in the tuple and the right-hand side. -/
theorem continuousAt_augSol {x₀ : ι → Eu m} (h : (augMat x₀ e).det ≠ 0) (y₀ : Eu m) :
    ContinuousAt (fun z : (ι → Eu m) × Eu m => augSol z.1 e z.2) (x₀, y₀) := by
  have hmv : Continuous fun q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ × (Fin (m + 1) → ℝ) =>
      q.1 *ᵥ q.2 := continuous_fst.matrix_mulVec continuous_snd
  refine hmv.continuousAt.comp (f := fun z : (ι → Eu m) × Eu m => ((augMat z.1 e)⁻¹, augVec z.2))
    (ContinuousAt.prodMk ?_ ?_)
  · exact ContinuousAt.comp (x := (x₀, y₀)) (f := Prod.fst) (continuousAt_augMat_inv h)
      continuous_fst.continuousAt
  · exact (continuous_augVec.comp continuous_snd).continuousAt

theorem eventually_det_ne_zero {x₀ : ι → Eu m} (h : (augMat x₀ e).det ≠ 0) :
    ∀ᶠ x in 𝓝 x₀, (augMat x e).det ≠ 0 :=
  ((continuous_augMat e).matrix_det.continuousAt).eventually_ne h

variable [DecidableEq ι]

/-- The augmented matrix of an injective enumeration of `B` is invertible exactly when the
augmented vectors of `B` are linearly independent. -/
theorem det_ne_zero_iff (he : Function.Injective e) :
    (augMat x e).det ≠ 0 ↔ depSub x (univ.image e) = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro δ hδ
    obtain ⟨hout, hs1, hs2⟩ := hδ
    have hv : augMat x e *ᵥ (fun l => δ (e l)) = 0 := by
      rw [augMat_mulVec_eq_zero_iff]
      rw [sum_image (fun a _ b _ hab => he hab)] at hs1 hs2
      exact ⟨hs2, hs1⟩
    have hv0 : (fun l => δ (e l)) = 0 := by
      by_contra hne
      exact h ((exists_mulVec_eq_zero_iff).mp ⟨_, hne, hv⟩)
    rw [Submodule.mem_bot]
    funext i
    by_cases hi : i ∈ univ.image e
    · obtain ⟨k, -, rfl⟩ := mem_image.mp hi
      exact congrFun hv0 k
    · exact hout i hi
  · intro h hdet
    obtain ⟨v, hv0, hv⟩ := (exists_mulVec_eq_zero_iff).mpr hdet
    rw [augMat_mulVec_eq_zero_iff] at hv
    have hmem : ext0 e v ∈ depSub x (univ.image e) := by
      refine ⟨fun i hi => ext0_of_notMem v fun k hk => hi (mem_image.mpr ⟨k, mem_univ _, hk⟩),
        ?_, ?_⟩
      · rw [sum_image_ext0' he]; exact hv.2
      · rw [sum_image_ext0 he]; exact hv.1
    rw [h, Submodule.mem_bot] at hmem
    apply hv0
    funext k
    have := congrFun hmem (e k)
    rwa [ext0_apply he] at this

end Aug

/-! ## Positive bases -/

section PosBasis

variable {m : ℕ} {ι : Type*} [DecidableEq ι]

/-- A *positive basis* among the labels (manuscript, §`subsec:dependences`): `m + 1 = d + 1`
labels whose augmented vectors `(xᵢ, 1)` are linearly independent and which carry a positive
dependence with all coordinates positive. -/
def IsPosBasis (x : ι → Eu m) (B : Finset ι) : Prop :=
  B.card = m + 1 ∧ depSub x B = ⊥ ∧ ∃ p, IsBal x B p ∧ ∀ i ∈ B, 0 < p i

/-- An injective enumeration of a set of `m + 1` labels. -/
theorem exists_enum {B : Finset ι} (hB : B.card = m + 1) :
    ∃ e : Fin (m + 1) → ι, Function.Injective e ∧ univ.image e = B := by
  let f : B ≃ Fin (m + 1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB])
  refine ⟨fun k => (f.symm k : ι), Subtype.val_injective.comp f.symm.injective, ?_⟩
  ext i
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩; exact (f.symm k).2
  · intro hi; exact ⟨f ⟨i, hi⟩, by simp⟩

variable {x : ι → Eu m} {e : Fin (m + 1) → ι}

/-- A positive basis, read through an enumeration: the augmented matrix is invertible and its
Cramer solution for `y = 0` is positive. -/
theorem isPosBasis_iff_of_enum (he : Function.Injective e) {B : Finset ι}
    (hB : univ.image e = B) :
    IsPosBasis x B ↔ (augMat x e).det ≠ 0 ∧ ∀ l, 0 < augSol x e 0 l := by
  subst hB
  constructor
  · rintro ⟨-, hdep, p, hp, hpos⟩
    have hdet : (augMat x e).det ≠ 0 := (det_ne_zero_iff he).mpr hdep
    refine ⟨hdet, fun l => ?_⟩
    have h1 : ∑ l, p (e l) • x (e l) = 0 := by
      rw [← sum_image (f := fun i => p i • x i) (fun a _ b _ hab => he hab)]; exact hp.2.2.2
    have h2 : ∑ l, p (e l) = 1 := by
      rw [← sum_image (f := p) (fun a _ b _ hab => he hab)]; exact hp.2.2.1
    rw [← eq_augSol hdet h1 h2]
    exact hpos _ (mem_image.mpr ⟨l, mem_univ _, rfl⟩)
  · rintro ⟨hdet, hpos⟩
    obtain ⟨h1, h2⟩ := augSol_spec hdet 0
    refine ⟨by rw [card_image_of_injective _ he, card_univ, Fintype.card_fin],
      (det_ne_zero_iff he).mp hdet, ext0 e (augSol x e 0), ⟨ext0_nonneg he fun l => (hpos l).le,
      fun i hi => ext0_of_notMem _ fun k hk => hi (mem_image.mpr ⟨k, mem_univ _, hk⟩), ?_, ?_⟩,
      ?_⟩
    · rw [sum_image_ext0' he]; exact h2
    · rw [sum_image_ext0 he]; exact h1
    · intro i hi
      obtain ⟨k, -, rfl⟩ := mem_image.mp hi
      rw [ext0_apply he]; exact hpos k

omit [DecidableEq ι] in
theorem IsPosBasis.card {B : Finset ι} (h : IsPosBasis x B) : B.card = m + 1 := h.1

omit [DecidableEq ι] in
/-- The balancing vector of a positive basis is unique. -/
theorem IsPosBasis.isBal_eq {B : Finset ι} (h : IsPosBasis x B) {p q : ι → ℝ}
    (hp : IsBal x B p) (hq : IsBal x B q) : p = q := by
  have hd := hp.sub_mem hq
  rw [h.2.1, Submodule.mem_bot] at hd
  exact (sub_eq_zero.mp hd).symm

/-- The convex hull of finitely many labeled points consists of their convex combinations. -/
theorem convexHull_image_subset (S : Finset ι) :
    convexHull ℝ (x '' (S : Set ι)) ⊆
      {y | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, i ∉ S → w i = 0) ∧ ∑ i ∈ S, w i = 1 ∧
        ∑ i ∈ S, w i • x i = y} := by
  refine convexHull_min ?_ ?_
  · rintro _ ⟨i, hi, rfl⟩
    refine ⟨Pi.single i 1, fun j => ?_, fun j hj => ?_, ?_, ?_⟩
    · by_cases h : j = i <;> simp [h]
    · have : j ≠ i := fun h => hj (h ▸ hi)
      simp [this]
    · rw [sum_eq_single i (fun j _ hj => by simp [hj])
        (fun h => absurd hi h)]; simp
    · rw [sum_eq_single i (fun j _ hj => by simp [hj])
        (fun h => absurd hi h)]; simp
  · rintro _ ⟨w, hw0, hwo, hw1, rfl⟩ _ ⟨w', hw0', hwo', hw1', rfl⟩ a b ha hb hab
    refine ⟨a • w + b • w', fun i => ?_, fun i hi => ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hw0 i)) (mul_nonneg hb (hw0' i))
    · simp [hwo i hi, hwo' i hi]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hw1,
        hw1']
      linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, sum_add_distrib, smul_sum,
        smul_smul]

/-- **Uniform persistence of a positive basis** (Lemma `lem:band`(2), first inclusion, no band
hypothesis): near a tuple at which `B` is a positive basis, `B` stays a positive basis and the
convex hulls of its points contain a common ball around `0`. -/
theorem IsPosBasis.eventually_ball {x₀ : ι → Eu m} {B : Finset ι} (h : IsPosBasis x₀ B) :
    ∃ ε > 0, ∀ᶠ x in 𝓝 x₀, IsPosBasis x B ∧
      Metric.ball (0 : Eu m) ε ⊆ convexHull ℝ (x '' (B : Set ι)) := by
  obtain ⟨e, he, heB⟩ := exists_enum h.card
  obtain ⟨hdet, hpos⟩ := (isPosBasis_iff_of_enum he heB).mp h
  have hev : ∀ᶠ z in 𝓝 (x₀, (0 : Eu m)), (augMat z.1 e).det ≠ 0 ∧
      ∀ l, 0 < augSol z.1 e z.2 l := by
    refine ((eventually_det_ne_zero hdet).prod_inl_nhds (0 : Eu m)).and ?_
    refine eventually_all.mpr fun l => ?_
    exact ((continuous_apply l).continuousAt.comp (continuousAt_augSol hdet 0)).eventually
      (lt_mem_nhds (hpos l))
  rw [nhds_prod_eq] at hev
  obtain ⟨pa, hpa, ε, hε, hP⟩ := Metric.eventually_prod_nhds_iff.mp hev
  refine ⟨ε, hε, hpa.mono fun x hx => ⟨?_, fun y hy => ?_⟩⟩
  · have := hP hx (show dist (0 : Eu m) 0 < ε by simpa using hε)
    exact (isPosBasis_iff_of_enum he heB).mpr this
  · obtain ⟨hdx, hposx⟩ := hP hx (by simpa [dist_eq_norm] using hy)
    obtain ⟨h1, h2⟩ := augSol_spec hdx y
    rw [← h1]
    refine (convex_convexHull ℝ _).sum_mem (fun l _ => (hposx l).le) h2 fun l _ => ?_
    refine subset_convexHull ℝ _ ⟨e l, ?_, rfl⟩
    rw [← heB]; simp

/-- A positive basis persists under small perturbations. -/
theorem IsPosBasis.eventually {x₀ : ι → Eu m} {B : Finset ι} (h : IsPosBasis x₀ B) :
    ∀ᶠ x in 𝓝 x₀, IsPosBasis x B := by
  obtain ⟨ε, -, hev⟩ := h.eventually_ball
  exact hev.mono fun _ hx => hx.1

/-- The convex hull of a positive basis contains a ball around the origin. -/
theorem IsPosBasis.exists_ball {B : Finset ι} (h : IsPosBasis x B) :
    ∃ ε > 0, Metric.ball (0 : Eu m) ε ⊆ convexHull ℝ (x '' (B : Set ι)) := by
  obtain ⟨ε, hε, hev⟩ := h.eventually_ball
  exact ⟨ε, hε, hev.self_of_nhds.2⟩

/-- For a positive basis `B ⊆ S`, every label of `S` is positive on some point of `P(S)`. -/
theorem IsPosBasis.exists_isBal_pos_at {B S : Finset ι} (h : IsPosBasis x B) (hBS : B ⊆ S)
    {j : ι} (hj : j ∈ S) : ∃ p, IsBal x S p ∧ 0 < p j := by
  obtain ⟨ε, hε, hball⟩ := h.exists_ball
  set c : ℝ := ε / (2 * (‖x j‖ + 1)) with hc
  have hc0 : 0 < c := by positivity
  have hy : -(c • x j) ∈ Metric.ball (0 : Eu m) ε := by
    rw [mem_ball_zero_iff, norm_neg, norm_smul, Real.norm_of_nonneg hc0.le, hc]
    have h1 : 0 < ‖x j‖ + 1 := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg (x j)]
  obtain ⟨w, hw0, hwo, hw1, hwx⟩ := convexHull_image_subset B (hball hy)
  refine ⟨(1 + c)⁻¹ • (w + c • Pi.single j 1), ⟨fun i => ?_, fun i hi => ?_, ?_, ?_⟩, ?_⟩
  · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    refine mul_nonneg (by positivity) (add_nonneg (hw0 i) (mul_nonneg hc0.le ?_))
    by_cases hij : i = j <;> simp [hij]
  · have hiB : i ∉ B := fun h' => hi (hBS h')
    have hij : i ≠ j := fun h' => hi (h' ▸ hj)
    simp [hwo i hiB, hij]
  · have hw1S : ∑ i ∈ S, w i = 1 := by
      rw [← sum_subset hBS fun i _ hi => hwo i hi]; exact hw1
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← mul_sum, sum_add_distrib, hw1S]
    rw [sum_eq_single j (fun i _ hij => by simp [hij])
      (fun h' => absurd hj h')]
    simp only [Pi.single_eq_same, mul_one]
    field_simp
  · have hwS : ∑ i ∈ S, w i • x i = -(c • x j) := by
      rw [← sum_subset hBS fun i _ hi => by rw [hwo i hi, zero_smul]]; exact hwx
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_smul, sum_add_distrib,
      ← smul_smul, ← smul_sum, hwS]
    rw [sum_eq_single j (fun i _ hij => by simp [hij])
      (fun h' => absurd hj h')]
    simp
  · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    exact mul_pos (by positivity) (by linarith [hw0 j])

omit [DecidableEq ι] in
/-- Convex combinations of balanced vectors are balanced. -/
theorem isBal_sum {S : Finset ι} {κ : Type*} (T : Finset κ) (c : κ → ℝ) (p : κ → ι → ℝ)
    (hc : ∀ k ∈ T, 0 ≤ c k) (hc1 : ∑ k ∈ T, c k = 1) (hp : ∀ k ∈ T, IsBal x S (p k)) :
    IsBal x S (∑ k ∈ T, c k • p k) := by
  refine ⟨fun i => ?_, fun i hi => ?_, ?_, ?_⟩
  · rw [Finset.sum_apply]
    exact sum_nonneg fun k hk => mul_nonneg (hc k hk) ((hp k hk).1 i)
  · rw [Finset.sum_apply]
    exact sum_eq_zero fun k hk => by simp [(hp k hk).2.1 i hi]
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_comm]
    simp only [← mul_sum]
    rw [sum_congr rfl fun k hk => by rw [(hp k hk).2.2.1, mul_one]]
    exact hc1
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_smul]
    rw [sum_comm]
    simp only [mul_smul]
    rw [sum_congr rfl fun k hk => by rw [← smul_sum, (hp k hk).2.2.2, smul_zero]]
    simp

/-- With a positive basis inside `S`, the polytope `P(S)` has a point with all coordinates of
`S` positive (its relative interior is `{p > 0}`). -/
theorem IsPosBasis.exists_isBal_pos {B S : Finset ι} (h : IsPosBasis x B) (hBS : B ⊆ S) :
    ∃ p, IsBal x S p ∧ ∀ j ∈ S, 0 < p j := by
  choose! q hq hqj using fun j (hj : j ∈ S) => h.exists_isBal_pos_at hBS hj
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ : B.Nonempty := card_pos.mp (by rw [h.card]; omega)
    exact ⟨i, hBS hi⟩
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
  refine ⟨∑ k ∈ S, (S.card : ℝ)⁻¹ • q k, isBal_sum S _ q (fun _ _ => by positivity)
    (by simp [sum_const, nsmul_eq_mul, hcard.ne']) hq, fun j hj => ?_⟩
  rw [Finset.sum_apply]
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun k => ((S.card : ℝ)⁻¹ • q k) j)
    (fun k hk => by simpa using mul_nonneg (by positivity) ((hq k hk).1 j)) hj)
  simpa using mul_pos (by positivity) (hqj j hj)

end PosBasis

/-! ## Vertices, positive bases and full positive span in the band -/

section Vertices

variable {m : ℕ} {ι : Type*} [DecidableEq ι] {x : ι → Eu m}

omit [DecidableEq ι] in
theorem isBal_mono {S T : Finset ι} {p : ι → ℝ} (hp : IsBal x T p) (hTS : T ⊆ S) :
    IsBal x S p := by
  refine ⟨hp.1, fun i hi => hp.2.1 i fun h => hi (hTS h), ?_, ?_⟩
  · rw [← sum_subset hTS fun i _ hi => hp.2.1 i hi]; exact hp.2.2.1
  · rw [← sum_subset hTS fun i _ hi => by rw [hp.2.1 i hi, zero_smul]]; exact hp.2.2.2

theorem isBal_restrict {S T : Finset ι} {p : ι → ℝ} (hp : IsBal x S p) (hTS : T ⊆ S)
    (hpT : ∀ i ∈ S, i ∉ T → p i = 0) : IsBal x T p := by
  refine ⟨hp.1, fun i hi => ?_, ?_, ?_⟩
  · by_cases hiS : i ∈ S
    · exact hpT i hiS hi
    · exact hp.2.1 i hiS
  · rw [sum_subset hTS fun i hi hiT => hpT i hi hiT]; exact hp.2.2.1
  · rw [sum_subset hTS fun i hi hiT => by rw [hpT i hi hiT, zero_smul]]; exact hp.2.2.2

omit [DecidableEq ι] in
theorem spt_eq_of_subset {S T : Finset ι} {p : ι → ℝ} (hTS : T ⊆ S)
    (hpT : ∀ i ∈ S, i ∉ T → p i = 0) : spt T p = spt S p := by
  ext i
  simp only [mem_spt]
  constructor
  · rintro ⟨hi, h⟩; exact ⟨hTS hi, h⟩
  · rintro ⟨hi, h⟩; exact ⟨by_contra fun hiT => h (hpT i hi hiT), h⟩

omit [DecidableEq ι] in
theorem noSmall_mono {S T : Finset ι} (hN : NoSmall x S) (hTS : T ⊆ S) : NoSmall x T := by
  intro p hp
  have := hN p (isBal_mono hp hTS)
  rwa [← spt_eq_of_subset hTS fun i _ hi => hp.2.1 i hi] at this

/-- The support of a vertex of `P(S)` is a positive basis. -/
theorem isPosBasis_spt_of_isVert {S : Finset ι} (hN : NoSmall x S) {p : ι → ℝ}
    (hp : IsVert x S p) : IsPosBasis x (spt S p) := by
  refine ⟨hp.2, ?_, p, ?_, fun i hi => hp.1.pos_of_mem hi⟩
  · rw [eq_bot_iff]
    intro δ hδ
    obtain ⟨hout, hs1, hs2⟩ := hδ
    have hδS : δ ∈ depSub x S := by
      refine ⟨fun i hi => hout i fun h => hi (spt_subset p h), ?_, ?_⟩
      · rw [← sum_subset (spt_subset p) fun i _ hi => hout i hi]; exact hs1
      · rw [← sum_subset (spt_subset p) fun i _ hi => by rw [hout i hi, zero_smul]]; exact hs2
    rw [Submodule.mem_bot]
    funext i
    exact hp.dep_eq_zero hN hδS hout i
  · exact isBal_restrict hp.1 (spt_subset p) fun i hi hiT => by
      by_contra h; exact hiT (mem_spt.mpr ⟨hi, h⟩)

/-- The balancing vector of a positive basis `B ⊆ S` is a vertex of `P(S)` with support `B`. -/
theorem IsPosBasis.exists_isVert {B S : Finset ι} (h : IsPosBasis x B) (hBS : B ⊆ S) :
    ∃ p, IsVert x S p ∧ spt S p = B := by
  obtain ⟨hc, -, p, hp, hpos⟩ := h
  have hsp : spt S p = B := by
    ext i
    rw [mem_spt]
    constructor
    · rintro ⟨-, hi⟩; by_contra hiB; exact hi (hp.2.1 i hiB)
    · intro hi; exact ⟨hBS hi, (hpos i hi).ne'⟩
  exact ⟨p, ⟨isBal_mono hp hBS, by rw [hsp]; exact hc⟩, hsp⟩

/-- **Vertices are positive bases** (Lemma `lem:band`(1)): in the band, the supports of the
vertices of `P(S)` are exactly the positive bases contained in `S`. -/
theorem isPosBasis_iff_exists_isVert {S : Finset ι} (hN : NoSmall x S) {B : Finset ι}
    (hBS : B ⊆ S) : IsPosBasis x B ↔ ∃ p, IsVert x S p ∧ spt S p = B := by
  constructor
  · intro h; exact h.exists_isVert hBS
  · rintro ⟨p, hp, rfl⟩; exact isPosBasis_spt_of_isVert hN hp

/-- In the band, every nonempty `P(S)` contains a positive basis. -/
theorem exists_isPosBasis_of_isBal {S : Finset ι} (hN : NoSmall x S) {q : ι → ℝ}
    (hq : IsBal x S q) : ∃ B ⊆ S, IsPosBasis x B := by
  obtain ⟨p, hp⟩ := exists_vert hN hq
  exact ⟨spt S p, spt_subset p, isPosBasis_spt_of_isVert hN hp⟩

/-- In the band, a positive basis is just a set of `m + 1` labels carrying a dependence. -/
theorem isPosBasis_iff_of_noSmall {S B : Finset ι} (hN : NoSmall x S) (hBS : B ⊆ S) :
    IsPosBasis x B ↔ B.card = m + 1 ∧ ∃ p, IsBal x B p := by
  constructor
  · rintro ⟨hc, -, p, hp, -⟩; exact ⟨hc, p, hp⟩
  · rintro ⟨hc, p, hp⟩
    have hNB := noSmall_mono hN hBS
    have hsp : spt B p = B := eq_of_subset_of_card_le (spt_subset p) (by rw [hc]; exact hNB p hp)
    have hv : IsVert x B p := ⟨hp, by rw [hsp, hc]⟩
    have := isPosBasis_spt_of_isVert hNB hv
    rwa [hsp] at this

/-- **Lemma `lem:band`(1), relative interior**: in the band, a nonempty `P(S)` has a point with
all coordinates of `S` positive. -/
theorem exists_isBal_pos {S : Finset ι} (hN : NoSmall x S) {q : ι → ℝ} (hq : IsBal x S q) :
    ∃ p, IsBal x S p ∧ ∀ j ∈ S, 0 < p j := by
  obtain ⟨B, hBS, hB⟩ := exists_isPosBasis_of_isBal hN hq
  exact hB.exists_isBal_pos hBS

omit [DecidableEq ι] in
/-- **Simplicity** (Lemma `lem:band`(1)): every vertex of `P(S)` has exactly `|S| - m - 1`
vanishing coordinates in `S`. -/
theorem isVert_card_zeros {S : Finset ι} {p : ι → ℝ} (hp : IsVert x S p) :
    (S.filter fun i => p i = 0).card = S.card - (m + 1) := by
  have h := card_filter_add_card_filter_not (s := S) (fun i => p i = 0)
  have h2 : (S.filter fun i => ¬ p i = 0) = spt S p := rfl
  rw [h2, hp.2] at h
  omega

/-- **Facets** (Lemma `lem:band`(1)): in the band, a coordinate `i ∈ S` that vanishes somewhere on
`P(S)` vanishes on a facet: some point of `P(S)` has `pᵢ = 0` and all other coordinates of `S`
positive. -/
theorem exists_facet {S : Finset ι} (hN : NoSmall x S) {q : ι → ℝ} (hq : IsBal x S q) {i : ι}
    (hqi : q i = 0) : ∃ p, IsBal x S p ∧ p i = 0 ∧ ∀ j ∈ S, j ≠ i → 0 < p j := by
  have hq' : IsBal x (S.erase i) q := isBal_restrict hq (erase_subset i S) fun j _ hj => by
    have : j = i := by by_contra h; exact hj (mem_erase.mpr ⟨h, ‹_›⟩)
    rw [this, hqi]
  obtain ⟨p, hp, hpos⟩ := exists_isBal_pos (noSmall_mono hN (erase_subset i S)) hq'
  exact ⟨p, isBal_mono hp (erase_subset i S), hp.2.1 i (notMem_erase i S),
    fun j hj hji => hpos j (mem_erase.mpr ⟨hji, hj⟩)⟩

/-- **Distinct facets** (Lemma `lem:band`(1)): distinct coordinates vanishing somewhere on `P(S)`
vanish on distinct facets. -/
theorem facet_ne {S : Finset ι} (hN : NoSmall x S) {q : ι → ℝ} (hq : IsBal x S q)
    {i j : ι} (hj : j ∈ S) (hqi : q i = 0) (hij : i ≠ j) :
    ∃ p, IsBal x S p ∧ p i = 0 ∧ p j ≠ 0 := by
  obtain ⟨p, hp, hpi, hpos⟩ := exists_facet hN hq hqi
  exact ⟨p, hp, hpi, (hpos j hj hij.symm).ne'⟩

/-- **Edges** (Lemma `lem:band`(1)): in the band, if `P(S)` has a point supported in an
`(m+2)`-set `U ⊆ S`, then `U` contains exactly two vertex supports, `U \ {a}` and `U \ {b}` with
`a ≠ b`: the two vertices of an edge differ by exchanging one label. -/
theorem vertSupps_eq_pair {S U : Finset ι} (hN : NoSmall x S) (hUS : U ⊆ S)
    (hU : U.card = m + 2) {q : ι → ℝ} (hq : IsBal x S q) (hqU : spt S q ⊆ U) :
    ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ vertSupps x S U = {U.erase a, U.erase b} := by
  obtain ⟨i, hiS, hi⟩ : ∃ i ∈ S, 0 < q i := by
    by_contra h; push Not at h
    have := sum_nonpos h; rw [hq.2.2.1] at this; linarith
  obtain ⟨p, hp, hpq, -⟩ := exists_vert_pos hN hq hi
  have hpU : spt S p ⊆ U := hpq.trans hqU
  obtain ⟨p', hp', hp'U, hne⟩ := exists_exchange hN hp hUS hU hpU
  obtain ⟨a, haU, hpa⟩ := hp.exists_erase hU hpU
  obtain ⟨b, hbU, hpb⟩ := hp'.exists_erase hU hp'U
  have hab : a ≠ b := by
    rintro rfl
    exact hne (hp.eq_of_spt_eq hN hp' (hpb.trans hpa.symm))
  refine ⟨a, haU, b, hbU, hab, ?_⟩
  ext C
  rw [mem_vertSupps, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hCU, r, hr, rfl⟩
    by_contra hC
    push Not at hC
    refine not_three_verts hN hU hp hp' hr hpU hp'U hCU hne.symm ?_ ?_
    · rintro rfl; exact hC.1 hpa
    · rintro rfl; exact hC.2 hpb
  · rintro (rfl | rfl)
    · exact ⟨erase_subset a U, p, hp, hpa⟩
    · exact ⟨erase_subset b U, p', hp', hpb⟩

end Vertices

/-! ## Dimension of the balancing polytope -/

section Dimension

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → Eu m}

/-- The augmentation map `v ↦ ∑ᵢ vᵢ (xᵢ, 1)`. -/
def augLin (x : ι → Eu m) : (ι → ℝ) →ₗ[ℝ] Eu (m + 1) :=
  Fintype.linearCombination ℝ fun i => app (x i) 1

omit [DecidableEq ι] in
theorem augLin_apply (v : ι → ℝ) : augLin x v = app (∑ i, v i • x i) (∑ i, v i) := by
  rw [augLin, Fintype.linearCombination_apply]
  simp [smul_app, sum_app]

/-- Vectors supported in `S`. -/
def supported (S : Finset ι) : Submodule ℝ (ι → ℝ) where
  carrier := {v | ∀ i, i ∉ S → v i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' c v hv i hi := by simp [hv i hi]

/-- Extension by zero from `S`, as a linear map. -/
def extZeroMap (S : Finset ι) : (S → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun v i := if h : i ∈ S then v ⟨i, h⟩ else 0
  map_add' v w := by
    funext i; by_cases h : i ∈ S <;> simp [h]
  map_smul' c v := by
    funext i; by_cases h : i ∈ S <;> simp [h]

omit [Fintype ι] in
theorem finrank_supported (S : Finset ι) : finrank ℝ (supported S) = S.card := by
  have hinj : Function.Injective (extZeroMap S) := by
    intro v w hvw
    funext k
    have := congrFun hvw k
    simpa [extZeroMap, k.2] using this
  have hrange : LinearMap.range (extZeroMap S) = supported S := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩ i hi
      simp [extZeroMap, hi]
    · intro hv
      refine ⟨fun k => v k, funext fun i => ?_⟩
      by_cases hi : i ∈ S
      · simp [extZeroMap, hi]
      · simp [extZeroMap, hi, hv i hi]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj]
  simp

omit [Fintype ι] [DecidableEq ι] in
theorem depSub_le_supported (S : Finset ι) : depSub x S ≤ supported S := fun _ h => h.1

/-- **Dimension** (Lemma `lem:band`(1)): if `S` contains a positive basis (in the band: if `P(S)`
is nonempty), the direction space of `P(S)` has dimension `|S| - m - 1 = |S| - d - 1`. -/
theorem IsPosBasis.finrank_depSub {B S : Finset ι} (h : IsPosBasis x B) (hBS : B ⊆ S) :
    finrank ℝ (depSub x S) = S.card - (m + 1) := by
  set g := (augLin x).domRestrict (supported S)
  have hsurj : LinearMap.range g = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    obtain ⟨e, he, heB⟩ := exists_enum h.card
    obtain ⟨hdet, -⟩ := (isPosBasis_iff_of_enum he heB).mp h
    set w : Fin (m + 1) → ℝ := (augMat x e)⁻¹ *ᵥ fun k => z k
    have hw : augMat x e *ᵥ w = fun k => z k := by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
    rw [augMat_mulVec] at hw
    have hsupp : ext0 e w ∈ supported S := fun i hi =>
      ext0_of_notMem _ fun k hk => hi (hBS (by rw [← heB, ← hk]; simp))
    refine ⟨⟨ext0 e w, hsupp⟩, ?_⟩
    have hz : z = app (∑ l, w l • x (e l)) (∑ l, w l) := by ext k; exact (congrFun hw k).symm
    change augLin x (ext0 e w) = z
    rw [augLin_apply, hz]
    have hsub : univ.image e ⊆ univ := subset_univ _
    have hout : ∀ i ∈ (univ : Finset ι), i ∉ univ.image e → ext0 e w i = 0 := fun i _ hi =>
      ext0_of_notMem _ fun k hk => hi (mem_image.mpr ⟨k, mem_univ _, hk⟩)
    rw [← sum_subset hsub fun i hi hi' => by rw [hout i hi hi', zero_smul],
      ← sum_subset hsub hout, sum_image_ext0 he, sum_image_ext0' he]
  have hker : LinearMap.ker g = Submodule.comap (supported S).subtype (depSub x S) := by
    ext ⟨v, hv⟩
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
    change augLin x v = 0 ↔ v ∈ depSub x S
    rw [augLin_apply, ← app_zero]
    have hs1 : ∑ i, v i = ∑ i ∈ S, v i :=
      (sum_subset (subset_univ S) fun i _ hi => hv i hi).symm
    have hs2 : ∑ i, v i • x i = ∑ i ∈ S, v i • x i :=
      (sum_subset (subset_univ S) fun i _ hi => by rw [hv i hi, zero_smul]).symm
    rw [hs1, hs2]
    constructor
    · intro he
      obtain ⟨h1, h2⟩ := app_inj he
      exact ⟨hv, h2, h1⟩
    · rintro ⟨-, h2, h1⟩; rw [h1, h2]
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [hsurj, finrank_top, finrank_euclideanSpace_fin, hker,
    (Submodule.comapSubtypeEquivOfLe (depSub_le_supported S)).finrank_eq,
    finrank_supported] at hrn
  omega

/-- **Dimension in the band** (Lemma `lem:band`(1)): `dim P(S) = |S| - m - 1` whenever `P(S)` is
nonempty. -/
theorem finrank_depSub {S : Finset ι} (hN : NoSmall x S) {q : ι → ℝ} (hq : IsBal x S q) :
    finrank ℝ (depSub x S) = S.card - (m + 1) := by
  obtain ⟨B, hBS, hB⟩ := exists_isPosBasis_of_isBal hN hq
  exact hB.finrank_depSub hBS

/-- **Facets have codimension one** (Lemma `lem:band`(1)): for a coordinate vanishing somewhere on
`P(S)`, the face `{pᵢ = 0}` has dimension `|S| - m - 2`. -/
theorem finrank_depSub_erase {S : Finset ι} (hN : NoSmall x S) {q : ι → ℝ} (hq : IsBal x S q)
    {i : ι} (hi : i ∈ S) (hqi : q i = 0) :
    finrank ℝ (depSub x (S.erase i)) = S.card - (m + 2) := by
  have hq' : IsBal x (S.erase i) q := isBal_restrict hq (erase_subset i S) fun j _ hj => by
    have : j = i := by by_contra h; exact hj (mem_erase.mpr ⟨h, ‹_›⟩)
    rw [this, hqi]
  rw [finrank_depSub (noSmall_mono hN (erase_subset i S)) hq', card_erase_of_mem hi]
  omega

end Dimension

/-! ## Full positive span -/

section FullPosSpan

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → Eu m}

/-- *Full positive span* (manuscript, §`subsec:dependences`): `0` lies in the interior of the
convex hull of the points. -/
def FullPosSpan (x : ι → Eu m) : Prop := (0 : Eu m) ∈ interior (convexHull ℝ (Set.range x))

omit [Fintype ι] in
theorem IsPosBasis.fullPosSpan {B : Finset ι} (h : IsPosBasis x B) : FullPosSpan x := by
  obtain ⟨ε, hε, hball⟩ := h.exists_ball
  refine interior_mono (convexHull_mono (Set.image_subset_range x (B : Set ι))) ?_
  exact mem_interior.mpr ⟨_, hball, Metric.isOpen_ball, Metric.mem_ball_self hε⟩

theorem FullPosSpan.exists_isBal (h : FullPosSpan x) : ∃ p, IsBal x univ p := by
  obtain ⟨w, hw0, -, hw1, hwx⟩ := convexHull_image_subset (x := x) univ
    (by rw [coe_univ, Set.image_univ]; exact interior_subset h)
  exact ⟨w, hw0, fun i hi => absurd (mem_univ i) hi, hw1, hwx⟩

/-- **Lemma `lem:band`(1)**: in the band, a positive dependence forces full positive span. -/
theorem fullPosSpan_iff_exists_isBal (hN : NoSmall x univ) :
    FullPosSpan x ↔ ∃ p, IsBal x univ p := by
  refine ⟨FullPosSpan.exists_isBal, fun ⟨p, hp⟩ => ?_⟩
  obtain ⟨B, -, hB⟩ := exists_isPosBasis_of_isBal hN hp
  exact hB.fullPosSpan

theorem fullPosSpan_iff_exists_isPosBasis (hN : NoSmall x univ) :
    FullPosSpan x ↔ ∃ B, IsPosBasis x B := by
  rw [fullPosSpan_iff_exists_isBal hN]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨B, -, hB⟩ := exists_isPosBasis_of_isBal hN hp
    exact ⟨B, hB⟩
  · rintro ⟨B, hB⟩
    exact FullPosSpan.exists_isBal hB.fullPosSpan

/-- With full positive span, some positive dependence has all coordinates positive (no band
hypothesis). -/
theorem FullPosSpan.exists_isBal_pos (h : FullPosSpan x) :
    ∃ p, IsBal x univ p ∧ ∀ j, 0 < p j := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have hj : ∀ j, ∃ p, IsBal x univ p ∧ 0 < p j := by
    intro j
    set c : ℝ := ε / (2 * (‖x j‖ + 1)) with hc
    have hc0 : 0 < c := by positivity
    have hy : -(c • x j) ∈ Metric.ball (0 : Eu m) ε := by
      rw [mem_ball_zero_iff, norm_neg, norm_smul, Real.norm_of_nonneg hc0.le, hc]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (x j)]
    obtain ⟨w, hw0, -, hw1, hwx⟩ := convexHull_image_subset (x := x) univ
      (by rw [coe_univ, Set.image_univ]; exact hball hy)
    refine ⟨(1 + c)⁻¹ • (w + c • Pi.single j 1), ⟨fun i => ?_, fun i hi => absurd
      (mem_univ i) hi, ?_, ?_⟩, ?_⟩
    · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      refine mul_nonneg (by positivity) (add_nonneg (hw0 i) (mul_nonneg hc0.le ?_))
      by_cases hij : i = j <;> simp [hij]
    · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← mul_sum, sum_add_distrib, hw1]
      rw [sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
      simp only [Pi.single_eq_same, mul_one]
      field_simp
    · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_smul, sum_add_distrib,
        ← smul_smul, ← smul_sum, hwx]
      rw [sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
      simp
    · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      exact mul_pos (by positivity) (by linarith [hw0 j])
  choose q hq hqj using hj
  have hne : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    rw [FullPosSpan, Set.range_eq_empty x, convexHull_empty, interior_empty] at h
    exact h
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨∑ k, (Fintype.card ι : ℝ)⁻¹ • q k, isBal_sum univ _ q (fun _ _ => by positivity)
    (by simp [sum_const, nsmul_eq_mul, hcard.ne']) fun k _ => hq k, fun j => ?_⟩
  rw [Finset.sum_apply]
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun k => ((Fintype.card ι : ℝ)⁻¹ • q k) j)
    (fun k _ => by simpa using mul_nonneg (by positivity) ((hq k).1 j)) (mem_univ j))
  simpa using mul_pos (by positivity) (hqj j)

end FullPosSpan

/-! ## Lemma `lem:band`(2): closedness and local constancy -/

section LocallyConstant

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The existence of a positive dependence on a fixed label set is a closed condition. -/
theorem isClosed_setOf_exists_isBal (B : Finset ι) :
    IsClosed {x : ι → Eu m | ∃ p, IsBal x B p} := by
  let K : Set (ι → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}
  have hKc : IsClosed K := by
    have : K = (⋂ i, {p : ι → ℝ | 0 ≤ p i}) ∩ {p | ∑ i, p i = 1} := by
      ext p; simp [K, Set.mem_iInter]
    rw [this]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have hKsub : K ⊆ Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := fun p hp i _ =>
    ⟨hp.1 i, by rw [← hp.2]; exact single_le_sum (fun j _ => hp.1 j) (mem_univ i)⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    ((isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hKc hKsub)
  let Z : Set ((ι → Eu m) × K) := {z | IsBal z.1 B (z.2 : ι → ℝ)}
  have hZ : IsClosed Z := by
    have : Z = (⋂ i, {z : (ι → Eu m) × K | 0 ≤ (z.2 : ι → ℝ) i}) ∩
        (⋂ i, ⋂ (_ : i ∉ B), {z : (ι → Eu m) × K | (z.2 : ι → ℝ) i = 0}) ∩
        {z | ∑ i ∈ B, (z.2 : ι → ℝ) i = 1} ∩ {z | ∑ i ∈ B, (z.2 : ι → ℝ) i • z.1 i = 0} := by
      ext z
      simp only [Z, IsBal, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      tauto
    rw [this]
    refine (((isClosed_iInter fun i => isClosed_le continuous_const ?_).inter
      (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const)).inter
      (isClosed_eq ?_ continuous_const)).inter (isClosed_eq ?_ continuous_const)
    · exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    · exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    · exact continuous_finsetSum _ fun i _ =>
        (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    · exact continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).smul
          ((continuous_apply i).comp continuous_fst)
  have himg : {x : ι → Eu m | ∃ p, IsBal x B p} = Prod.fst '' Z := by
    ext x
    constructor
    · rintro ⟨p, hp⟩
      have hpK : p ∈ K := ⟨hp.1, by
        rw [← sum_subset (subset_univ B) fun i _ hi => hp.2.1 i hi]; exact hp.2.2.1⟩
      exact ⟨(x, ⟨p, hpK⟩), hp, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, hz⟩
  rw [himg]
  exact isClosedMap_fst_of_compactSpace _ hZ

/-- **Lemma `lem:band`(2), both inclusions**: at a tuple in the band, whether a fixed label set is a
positive basis is locally constant. -/
theorem eventually_isPosBasis_iff {x₀ : ι → Eu m} (hN : NoSmall x₀ univ) (B : Finset ι) :
    ∀ᶠ x in 𝓝 x₀, IsPosBasis x B ↔ IsPosBasis x₀ B := by
  by_cases h : IsPosBasis x₀ B
  · exact h.eventually.mono fun x hx => ⟨fun _ => h, fun _ => hx⟩
  · have hnot : x₀ ∉ {x : ι → Eu m | ∃ p, IsBal x B p} ∨ B.card ≠ m + 1 := by
      by_contra hc
      push Not at hc
      exact h ((isPosBasis_iff_of_noSmall hN (subset_univ B)).mpr ⟨hc.2, hc.1⟩)
    rcases hnot with hx | hc
    · refine eventually_of_mem ((isClosed_setOf_exists_isBal B).isOpen_compl.mem_nhds hx)
        fun x hx => ?_
      exact ⟨fun ⟨_, _, p, hp, _⟩ => absurd ⟨p, hp⟩ hx, fun h' => absurd h' h⟩
    · exact Eventually.of_forall fun x => ⟨fun h' => absurd h'.card hc, fun h' => absurd h' h⟩

/-- The list of positive bases among the labels. -/
def posBasesOf (x : ι → Eu m) : Finset (Finset ι) := by
  classical exact univ.filter fun B => IsPosBasis x B

omit [DecidableEq ι] in
theorem mem_posBasesOf {x : ι → Eu m} {B : Finset ι} : B ∈ posBasesOf x ↔ IsPosBasis x B := by
  classical
  unfold posBasesOf
  simp

/-- **Lemma `lem:band`(2)**: in the band, the list of positive bases is locally constant. -/
theorem eventually_posBases_eq {x₀ : ι → Eu m} (hN : NoSmall x₀ univ) :
    ∀ᶠ x in 𝓝 x₀, posBasesOf x = posBasesOf x₀ := by
  have := eventually_all.mpr fun B : Finset ι => eventually_isPosBasis_iff hN B
  exact this.mono fun x hx => by ext B; rw [mem_posBasesOf, mem_posBasesOf]; exact hx B

/-- **Lemma `lem:band`(2)**: in the band, full positive span is locally constant. -/
theorem eventually_fullPosSpan_iff {x₀ : ι → Eu m} (hN : NoSmall x₀ univ) :
    ∀ᶠ x in 𝓝 x₀, FullPosSpan x ↔ FullPosSpan x₀ := by
  by_cases h : FullPosSpan x₀
  · obtain ⟨B, hB⟩ := (fullPosSpan_iff_exists_isPosBasis hN).mp h
    exact hB.eventually.mono fun x hx => ⟨fun _ => h, fun _ => hx.fullPosSpan⟩
  · have hx : x₀ ∉ {x : ι → Eu m | ∃ p, IsBal x univ p} := fun hb =>
      h ((fullPosSpan_iff_exists_isBal hN).mpr hb)
    refine eventually_of_mem ((isClosed_setOf_exists_isBal univ).isOpen_compl.mem_nhds hx)
      fun x hx' => ?_
    exact ⟨fun h' => absurd h'.exists_isBal hx', fun h' => absurd h' h⟩

/-- Unit tuples with pair bound `-α` (closed diameter `arccos(-α)`). -/
def bandTup (m : ℕ) (ι : Type*) (α : ℝ) : Set (ι → Eu m) := {x | IsUnit x ∧ PairBound x α}

omit [Fintype ι] [DecidableEq ι] in
theorem isClosed_bandTup (α : ℝ) : IsClosed (bandTup m ι α) := by
  have : bandTup m ι α = (⋂ i, {x : ι → Eu m | ‖x i‖ = 1}) ∩
      ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {x : ι → Eu m | -α ≤ ⟪x i, x j⟫} := by
    ext x; simp [bandTup, IsUnit, PairBound]
  rw [this]
  exact (isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop))

omit [Fintype ι] [DecidableEq ι] in
/-- Tuples in the band have no small circuits. -/
theorem noSmall_of_mem_bandTup {α : ℝ} (hα : 0 ≤ α) (hαm : α * ((m : ℝ) - 1) < 1)
    {x : ι → Eu m} (hx : x ∈ bandTup m ι α) (S : Finset ι) : NoSmall x S :=
  noSmall_of_pairBound (fun i _ => hx.1 i) hα hαm fun i _ j _ hij => hx.2 i j hij

/-- **Lemma `lem:band`(2)**: full positive span is open and closed in the space of tuples in the
band. -/
theorem isClopen_fullPosSpan {α : ℝ} (hα : 0 ≤ α) (hαm : α * ((m : ℝ) - 1) < 1) :
    IsClopen {x : bandTup m ι α | FullPosSpan (x : ι → Eu m)} := by
  have hlc : IsLocallyConstant fun x : bandTup m ι α => FullPosSpan (x : ι → Eu m) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    have h := eventually_fullPosSpan_iff (noSmall_of_mem_bandTup hα hαm x.2 univ)
    exact ((continuous_subtype_val.tendsto x).eventually h).mono fun y hy => propext hy
  simpa using hlc.isClopen_fiber True

/-- **Lemma `lem:band`(2)**: the list of positive bases is locally constant on the band. -/
theorem isLocallyConstant_posBases {α : ℝ} (hα : 0 ≤ α) (hαm : α * ((m : ℝ) - 1) < 1) :
    IsLocallyConstant fun x : bandTup m ι α => posBasesOf (x : ι → Eu m) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  exact (continuous_subtype_val.tendsto x).eventually
    (eventually_posBases_eq (noSmall_of_mem_bandTup hα hαm x.2 univ))

/-- Each positive-basis condition is open and closed in the band. -/
theorem isClopen_isPosBasis {α : ℝ} (hα : 0 ≤ α) (hαm : α * ((m : ℝ) - 1) < 1)
    (B : Finset ι) : IsClopen {x : bandTup m ι α | IsPosBasis (x : ι → Eu m) B} := by
  have hlc : IsLocallyConstant fun x : bandTup m ι α => IsPosBasis (x : ι → Eu m) B := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    have h := eventually_isPosBasis_iff (noSmall_of_mem_bandTup hα hαm x.2 univ) B
    exact ((continuous_subtype_val.tendsto x).eventually h).mono fun y hy => propext hy
  simpa using hlc.isClopen_fiber True

end LocallyConstant

end SphericalRips.Law
