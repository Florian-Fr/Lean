module

public import TopComb.Combinatorics.Pseudomanifold.Barycentric
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# A colorful quantitative KKM theorem for pseudomanifolds

Theorem 4.9 of M. Asada, F. Frick, V. Pisharody, M. Polevy, D. Stoner, L. H. Tsang, Z. Wellner,
*Fair division and generalizations of Sperner- and KKM-type results*, arXiv:1701.04955: let `K`
be a weak `(n + 1)`-pseudomanifold whose boundary `∂K` is a closed `n`-pseudomanifold, realized by
placing its vertices at points `e i` of a normed space, and let `C 0, …, C (n + 1)` be `n + 2`
KKM covers of the realization `|K|` indexed by the vertices of `∂K`. Then at least
`(f_n(∂K) - 2) / n` sets `I` of `n + 2` vertices of `∂K` admit a bijection `π` from
`{0, …, n + 1}` with `C 0 (π 0) ∩ ⋯ ∩ C (n + 1) (π (n + 1))` meeting `|K|` (`numFacets_le_kkm`).

The proof follows the paper. Iterated barycentric subdivisions `L` of `K`, with each vertex placed
at the barycenter of the vertices of the face it subdivides, have faces of diameter at most
`(1 - 1 / (n + 2)) ^ r` times that of the faces of `K` (`IsFineSubdivision`,
`exists_isFineSubdivision`); their boundaries are carried subdivisions of `∂K`. Coloring each
vertex of `L` by a set of each cover containing it gives `n + 2` Sperner colorings, and Theorem 4.8
(`numFacets_le_colorful`) gives the color sets; a compactness argument
(`exists_pos_of_forall_close`) shows that for `L` fine enough every color set found this way has
a common point of the corresponding sets.
-/

@[expose] public section

open PreAbstractSimplicialComplex

namespace TopComb.Pseudomanifold

universe u

variable {ι : Type u} [DecidableEq ι]

/-! ### The identity subdivision -/

omit [DecidableEq ι] in
theorem carriedSub_singleton_eq {L : PreAbstractSimplicialComplex ι} {τ : Finset ι} (hτ : τ ∈ L) :
    carriedSub L (fun x => {x}) τ = simplex τ := by
  refine SetLike.ext fun ρ => ?_
  rw [mem_carriedSub, mem_simplex]
  simp only [Finset.singleton_subset_iff]
  exact ⟨fun ⟨hρ, h⟩ => ⟨nonempty_of_mem hρ, h⟩,
    fun ⟨hne, h⟩ => ⟨mem_of_mem_of_subset hτ h hne, h⟩⟩

/-- A finite complex is a carried subdivision of itself, each vertex carried by itself. -/
theorem isCarriedSubdivision_self {L : PreAbstractSimplicialComplex ι} (hL : L.faces.Finite) :
    IsCarriedSubdivision L L (fun x => {x}) := by
  refine ⟨hL, fun x hx => hx, fun ρ hρ => ⟨ρ, hρ, fun x hx => Finset.singleton_subset_iff.mpr hx⟩,
    fun τ hτ => ?_, fun τ hτ h2 ρ => ?_, fun b hb => ?_⟩
  · rw [carriedSub_singleton_eq hτ]
    have := (nonempty_of_mem hτ).card_pos
    exact (isPseudomanifold_simplex (d := τ.card - 1) (by omega)).isWeakPseudomanifold
  · rw [carriedSub_singleton_eq hτ, pseudomanifoldBoundary_simplex (by omega) (by omega),
      mem_simplexBoundary]
    constructor
    · rintro ⟨hne, hρτ⟩
      obtain ⟨b, hbτ, hbρ⟩ := Finset.exists_of_ssubset hρτ
      have hsub : ρ ⊆ τ.erase b := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => hbρ (h ▸ hx), hρτ.subset hx⟩
      refine ⟨b, hbτ, ?_⟩
      rw [carriedSub_singleton_eq (mem_of_mem_of_subset hτ (Finset.erase_subset b τ)
        (hne.mono hsub))]
      exact mem_simplex.mpr ⟨hne, hsub⟩
    · rintro ⟨b, hbτ, hρ⟩
      obtain ⟨hρL, hρb⟩ := mem_carriedSub.mp hρ
      have hsub : ρ ⊆ τ.erase b := fun x hx => Finset.singleton_subset_iff.mp (hρb x hx)
      refine ⟨nonempty_of_mem hρL, Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub.trans (Finset.erase_subset b τ), fun h => ?_⟩⟩
      have := hsub (h ▸ hbτ)
      simp at this
  · rw [carriedSub_singleton_eq hb]
    have : {x | ({x} : Finset ι) ∈ simplex {b}} = {b} := by
      ext x
      simp [mem_simplex]
    rw [this, Set.ncard_singleton]
    exact odd_one

/-! ### Barycenters -/

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The barycenter of the points `p x`, `x ∈ σ`. -/
noncomputable def bary {α : Type*} (p : α → E) (σ : Finset α) : E :=
  (σ.card : ℝ)⁻¹ • ∑ x ∈ σ, p x

theorem bary_mem_convex {α : Type*} {p : α → E} {σ : Finset α} (hσ : σ.Nonempty) {S : Set E}
    (hS : Convex ℝ S) (h : ∀ x ∈ σ, p x ∈ S) : bary p σ ∈ S := by
  unfold bary
  rw [Finset.smul_sum]
  refine hS.sum_mem (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) ?_ h
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hσ.card_pos.ne')]

theorem norm_sub_bary_le {α : Type*} [DecidableEq α] {p : α → E} {τ : Finset α} {D : ℝ}
    (hD : ∀ x ∈ τ, ∀ y ∈ τ, ‖p x - p y‖ ≤ D) {x : α} (hx : x ∈ τ) :
    ‖p x - bary p τ‖ ≤ (1 - (τ.card : ℝ)⁻¹) * D := by
  have hc : (0 : ℝ) < τ.card := by exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
  have heq : p x - bary p τ = (τ.card : ℝ)⁻¹ • ∑ y ∈ τ, (p x - p y) := by
    unfold bary
    rw [Finset.sum_sub_distrib, Finset.sum_const, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hc.ne', one_smul]
  have hsum : ‖∑ y ∈ τ, (p x - p y)‖ ≤ ((τ.card : ℝ) - 1) * D := by
    rw [← Finset.add_sum_erase τ _ hx, sub_self, zero_add]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ D fun y hy =>
      hD x hx y (Finset.mem_of_mem_erase hy)).trans ?_
    rw [nsmul_eq_mul, Finset.card_erase_of_mem hx, Nat.cast_sub (Finset.card_pos.mpr ⟨x, hx⟩),
      Nat.cast_one]
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
  calc (τ.card : ℝ)⁻¹ * ‖∑ y ∈ τ, (p x - p y)‖ ≤ (τ.card : ℝ)⁻¹ * (((τ.card : ℝ) - 1) * D) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hc.le)
    _ = (1 - (τ.card : ℝ)⁻¹) * D := by field_simp

/-- The barycenter of a face `σ` of `τ` is at distance at most `(1 - 1 / N) D` from that of `τ`,
if `τ` has at most `N` points, pairwise at distance at most `D`. -/
theorem norm_bary_sub_bary_le {α : Type*} [DecidableEq α] {p : α → E} {σ τ : Finset α} {D : ℝ}
    (hστ : σ ⊆ τ) (hσ : σ.Nonempty) (hD : ∀ x ∈ τ, ∀ y ∈ τ, ‖p x - p y‖ ≤ D) {N : ℕ}
    (hN : τ.card ≤ N) : ‖bary p σ - bary p τ‖ ≤ (1 - (N : ℝ)⁻¹) * D := by
  obtain ⟨x, hx⟩ := hσ
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD x (hστ hx) x (hστ hx))
  have hc : (0 : ℝ) < τ.card := by exact_mod_cast Finset.card_pos.mpr ⟨x, hστ hx⟩
  have hle : 1 - (τ.card : ℝ)⁻¹ ≤ 1 - (N : ℝ)⁻¹ :=
    sub_le_sub_left (inv_anti₀ hc (by exact_mod_cast hN)) 1
  have hmem := bary_mem_convex ⟨x, hx⟩ (convex_closedBall (bary p τ) ((1 - (N : ℝ)⁻¹) * D))
    fun y hy => mem_closedBall_iff_norm.mpr
      ((norm_sub_bary_le hD (hστ hy)).trans (mul_le_mul_of_nonneg_right hle hD0))
  exact mem_closedBall_iff_norm.mp hmem

/-! ### Fine subdivisions -/

/-- `L` is a subdivision of `K` with vertices placed at the points `p x`, of mesh at most `D`:
`L` is a finite weak `(n + 1)`-pseudomanifold whose boundary is a carried subdivision of `∂K`
(with carrier `κ`), every vertex `x` of `L` lies in the simplex of `K` spanned by the points
`e i`, `i ∈ μ x` (a face of `K` for the vertices of any face of `L`), every vertex of `∂L` lies in
the simplex spanned by its carrier, and the vertices of a face of `L` are pairwise at distance at
most `D`. -/
structure IsFineSubdivision (K : PreAbstractSimplicialComplex ι) (n : ℕ) (e : ι → E)
    {α : Type*} [DecidableEq α] (L : PreAbstractSimplicialComplex α) (κ μ : α → Finset ι)
    (p : α → E) (D : ℝ) : Prop where
  isWeakPseudomanifold : L.IsWeakPseudomanifold (n + 1)
  finite : L.faces.Finite
  carried : IsCarriedSubdivision (L.pseudomanifoldBoundary (n + 1))
    (K.pseudomanifoldBoundary (n + 1)) κ
  biUnion_mem : ∀ ρ ∈ L, ρ.biUnion μ ∈ K
  mem_convexHull : ∀ x, ({x} : Finset α) ∈ L → p x ∈ convexHull ℝ (e '' (μ x : Set ι))
  mem_convexHull_boundary : ∀ x, ({x} : Finset α) ∈ L.pseudomanifoldBoundary (n + 1) →
    p x ∈ convexHull ℝ (e '' (κ x : Set ι))
  norm_sub_le : ∀ ρ ∈ L, ∀ x ∈ ρ, ∀ y ∈ ρ, ‖p x - p y‖ ≤ D

theorem finite_chainSubdivision {α : Type*} {L : PreAbstractSimplicialComplex α}
    (hL : L.faces.Finite) : (chainSubdivision L).faces.Finite := by
  refine (hL.toFinset.powerset.finite_toSet).subset fun C hC => ?_
  exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun σ hσ =>
    hL.mem_toFinset.mpr (hC.2.1 σ hσ))

omit [DecidableEq ι] in
theorem convexHull_image_mono {e : ι → E} {s t : Finset ι} (h : s ⊆ t) :
    convexHull ℝ (e '' (s : Set ι)) ⊆ convexHull ℝ (e '' (t : Set ι)) :=
  convexHull_mono (Set.image_mono (Finset.coe_subset.mpr h))

/-- The barycentric subdivision of a fine subdivision, with vertices at barycenters, is finer by
the factor `1 - 1 / (n + 2)`. -/
theorem IsFineSubdivision.chainSubdivision {K : PreAbstractSimplicialComplex ι} {n : ℕ}
    {e : ι → E} {α : Type*} [DecidableEq α] {L : PreAbstractSimplicialComplex α}
    {κ μ : α → Finset ι} {p : α → E} {D : ℝ} (h : IsFineSubdivision K n e L κ μ p D) :
    IsFineSubdivision K n e (Pseudomanifold.chainSubdivision L) (baryCarrier κ)
      (baryCarrier μ) (bary p) ((1 - ((n + 2 : ℕ) : ℝ)⁻¹) * D) := by
  have hbd := pseudomanifoldBoundary_chainSubdivision h.isWeakPseudomanifold
  refine ⟨(isWeakPseudomanifold_chainSubdivision h.isWeakPseudomanifold).1,
    finite_chainSubdivision h.finite, ?_, fun C hC => ?_, fun σ hσ => ?_, fun σ hσ => ?_,
    fun C hC σ hσ σ' hσ' => ?_⟩
  · rw [hbd]
    exact h.carried.chainSubdivision
  · obtain ⟨hne, hCL, hch⟩ := hC
    obtain ⟨T, hT, htop⟩ := exists_top_of_chain hch hne
    have heq : C.biUnion (baryCarrier μ) = T.biUnion μ := by
      refine Finset.Subset.antisymm (Finset.biUnion_subset.mpr fun σ hσ =>
        Finset.biUnion_subset_biUnion_of_subset_left μ (htop σ hσ)) ?_
      exact Finset.subset_biUnion_of_mem (baryCarrier μ) hT
    rw [heq]
    exact h.biUnion_mem T (hCL T hT)
  · rw [singleton_mem_chainSubdivision] at hσ
    exact bary_mem_convex (nonempty_of_mem hσ) (convex_convexHull ℝ _) fun x hx =>
      convexHull_image_mono (Finset.subset_biUnion_of_mem μ hx)
        (h.mem_convexHull x (singleton_mem_of_mem hσ hx))
  · rw [hbd, singleton_mem_chainSubdivision] at hσ
    exact bary_mem_convex (nonempty_of_mem hσ) (convex_convexHull ℝ _) fun x hx =>
      convexHull_image_mono (Finset.subset_biUnion_of_mem κ hx)
        (h.mem_convexHull_boundary x (singleton_mem_of_mem hσ hx))
  · obtain ⟨-, hCL, hch⟩ := hC
    have key : ∀ {σ σ'}, σ ∈ C → σ' ∈ C → σ ⊆ σ' →
        ‖bary p σ - bary p σ'‖ ≤ (1 - ((n + 2 : ℕ) : ℝ)⁻¹) * D := fun hσ hσ' hss =>
      norm_bary_sub_bary_le hss (nonempty_of_mem (hCL _ hσ)) (h.norm_sub_le _ (hCL _ hσ'))
        (h.isWeakPseudomanifold.isPure.card_le (hCL _ hσ'))
    rcases chain_total hch hσ hσ' with hss | hss
    · exact key hσ hσ' hss
    · rw [norm_sub_rev]
      exact key hσ' hσ hss

theorem finite_vertices {α : Type*} {L : PreAbstractSimplicialComplex α} (hL : L.faces.Finite) :
    {x | ({x} : Finset α) ∈ L}.Finite :=
  (hL.biUnion fun σ _ => σ.finite_toSet).subset fun x hx =>
    Set.mem_biUnion hx (Finset.mem_coe.mpr (Finset.mem_singleton_self x))

/-- Iterated barycentric subdivisions of `K` give fine subdivisions of mesh at most
`(1 - 1 / (n + 2)) ^ r D`. -/
theorem exists_isFineSubdivision [Nonempty ι] {K : PreAbstractSimplicialComplex ι} {n : ℕ}
    (hK : K.IsWeakPseudomanifold (n + 1)) (hKfin : K.faces.Finite) (e : ι → E) {D : ℝ}
    (hD : ∀ ρ ∈ K, ∀ x ∈ ρ, ∀ y ∈ ρ, ‖e x - e y‖ ≤ D) (r : ℕ) :
    ∃ (α : Type u) (_ : DecidableEq α) (_ : Nonempty α) (L : PreAbstractSimplicialComplex α)
      (κ μ : α → Finset ι) (p : α → E),
      IsFineSubdivision K n e L κ μ p ((1 - ((n + 2 : ℕ) : ℝ)⁻¹) ^ r * D) := by
  induction r with
  | zero =>
    refine ⟨ι, inferInstance, inferInstance, K, fun x => {x}, fun x => {x}, e, ?_⟩
    rw [pow_zero, one_mul]
    refine ⟨hK, hKfin, isCarriedSubdivision_self (hKfin.subset
      fun ρ hρ => pseudomanifoldBoundary_le K (n + 1) hρ), fun ρ hρ => ?_,
      fun x _ => ?_, fun x _ => ?_, hD⟩
    · rwa [Finset.biUnion_singleton_eq_self]
    · exact subset_convexHull ℝ _ ⟨x, by simp, rfl⟩
    · exact subset_convexHull ℝ _ ⟨x, by simp, rfl⟩
  | succ r ih =>
    obtain ⟨α, _, _, L, κ, μ, p, h⟩ := ih
    refine ⟨Finset α, inferInstance, ⟨∅⟩, Pseudomanifold.chainSubdivision L, baryCarrier κ,
      baryCarrier μ, bary p, ?_⟩
    rw [pow_succ, mul_comm _ (1 - _), mul_assoc]
    exact h.chainSubdivision

/-! ### Compactness -/

omit [DecidableEq ι] [NormedSpace ℝ E] in
/-- If closed sets `A 0, …, A m` have no common point in a compact set `R`, then points of
`R ∩ A 0, …, R ∩ A m` cannot be pairwise arbitrarily close. -/
theorem exists_pos_of_forall_close {m : ℕ} {R : Set E} (hR : IsCompact R)
    {A : Fin (m + 1) → Set E} (hA : ∀ j, IsClosed (A j)) :
    ∃ η > 0, ∀ y : Fin (m + 1) → E, (∀ j, y j ∈ R ∧ y j ∈ A j) →
      (∀ j k, ‖y j - y k‖ ≤ η) → ∃ x ∈ R, ∀ j, x ∈ A j := by
  by_cases hx : ∃ x ∈ R, ∀ j, x ∈ A j
  · exact ⟨1, one_pos, fun _ _ _ => hx⟩
  by_cases hne : ∀ j, (R ∩ A j).Nonempty
  swap
  · push Not at hne
    obtain ⟨j, hj⟩ := hne
    refine ⟨1, one_pos, fun y hy _ => ?_⟩
    have : y j ∈ R ∩ A j := hy j
    rw [hj] at this
    exact this.elim
  rcases R.eq_empty_or_nonempty with hRe | hRne
  · refine ⟨1, one_pos, fun y hy _ => ?_⟩
    have := (hy 0).1
    rw [hRe] at this
    exact this.elim
  set f : E → ℝ := fun x => ∑ j, Metric.infDist x (R ∩ A j) with hfdef
  have hf : Continuous f := continuous_finsetSum _ fun j _ => Metric.continuous_infDist_pt _
  obtain ⟨x0, hx0, hmin⟩ := hR.exists_isMinOn hRne hf.continuousOn
  have hpos : 0 < f x0 := by
    push Not at hx
    obtain ⟨k, hk⟩ := hx x0 hx0
    have hk' : 0 < Metric.infDist x0 (R ∩ A k) :=
      ((hR.isClosed.inter (hA k)).notMem_iff_infDist_pos (hne k)).mp fun h => hk h.2
    exact lt_of_lt_of_le hk' (Finset.single_le_sum (f := fun j => Metric.infDist x0 (R ∩ A j))
      (fun j _ => Metric.infDist_nonneg) (Finset.mem_univ k))
  have hm : (0 : ℝ) < m + 2 := by positivity
  refine ⟨f x0 / (m + 2), by positivity, fun y hy hclose => ?_⟩
  exfalso
  have h1 : f (y 0) ≤ ∑ _j : Fin (m + 1), f x0 / (m + 2) :=
    Finset.sum_le_sum fun j _ => (Metric.infDist_le_dist_of_mem
      (show y j ∈ R ∩ A j from ⟨(hy j).1, (hy j).2⟩)).trans
      (by rw [dist_eq_norm]; exact hclose 0 j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 : f x0 ≤ f (y 0) := isMinOn_iff.mp hmin _ (hy 0).1
  have h3 : ((m + 1 : ℕ) : ℝ) * (f x0 / (m + 2)) < f x0 := by
    rw [mul_div_assoc', div_lt_iff₀ hm]
    push_cast
    nlinarith
  linarith

/-! ### Theorem 4.9 -/

/-- The realization `|K|` of `K` with vertices placed at the points `e i`: the union of the
simplices spanned by the faces. -/
def realization (K : PreAbstractSimplicialComplex ι) (e : ι → E) : Set E :=
  ⋃ σ ∈ K, convexHull ℝ (e '' (σ : Set ι))

omit [DecidableEq ι] in
theorem isCompact_realization {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (e : ι → E) : IsCompact (realization K e) :=
  hK.isCompact_biUnion fun σ _ => (σ.finite_toSet.image e).isCompact_convexHull (𝕜 := ℝ)

/-- `C` is a KKM cover of the realization `|K|` of a `d`-dimensional complex `K` with vertices at
the points `e i`: the sets `C i` are closed, those indexed by the vertices of the boundary `∂K`
cover `|K|`, and the simplex of each face `τ` of `∂K` is covered by the `C i`, `i ∈ τ`. -/
structure IsKKMCover (K : PreAbstractSimplicialComplex ι) (d : ℕ) (e : ι → E) (C : ι → Set E) :
    Prop where
  isClosed : ∀ i, IsClosed (C i)
  cover : ∀ x ∈ realization K e, ∃ i, ({i} : Finset ι) ∈ K.pseudomanifoldBoundary d ∧ x ∈ C i
  subset_biUnion : ∀ τ ∈ K.pseudomanifoldBoundary d, ∀ x ∈ convexHull ℝ (e '' (τ : Set ι)),
    ∃ i ∈ τ, x ∈ C i

/-- The sets `I` of `d + 1` vertices of `∂K` for which some bijection `π : {0, …, d} → I` gives
`C 0 (π 0) ∩ ⋯ ∩ C d (π d) ∩ |K| ≠ ∅`. -/
def kkmColorSets (K : PreAbstractSimplicialComplex ι) (d : ℕ) (e : ι → E)
    (C : Fin (d + 1) → ι → Set E) : Set (Finset ι) :=
  {I | I.card = d + 1 ∧ (∀ i ∈ I, ({i} : Finset ι) ∈ K.pseudomanifoldBoundary d) ∧
    ∃ π : Fin (d + 1) → ι, Finset.univ.image π = I ∧
      ∃ x ∈ realization K e, ∀ j, x ∈ C j (π j)}

theorem finite_kkmColorSets {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) (d : ℕ)
    (e : ι → E) (C : Fin (d + 1) → ι → Set E) : (kkmColorSets K d e C).Finite := by
  have hV := finite_vertices (hK.subset fun ρ hρ => pseudomanifoldBoundary_le K d hρ)
  refine (hV.toFinset.powerset.finite_toSet).subset fun I hI => ?_
  exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun i hi => hV.mem_toFinset.mpr (hI.2.1 i hi))

/-- **Theorem 4.9 of arXiv:1701.04955** (colorful quantitative KKM theorem for pseudomanifolds).
Let `K` be a finite weak `(n + 1)`-pseudomanifold whose boundary `∂K` is a closed
`n`-pseudomanifold (`n ≥ 1`), realized with vertices at the points `e i`, and let
`C 0, …, C (n + 1)` be KKM covers of `|K|`. Then `f - 2 ≤ n m`, where `f` is the number of facets
of `∂K` and `m` the number of sets `I` of `n + 2` vertices of `∂K` with a bijection
`π : {0, …, n + 1} → I` such that `C 0 (π 0) ∩ ⋯ ∩ C (n + 1) (π (n + 1))` meets `|K|`. -/
theorem numFacets_le_kkm {n : ℕ} (hn : 1 ≤ n) {K : PreAbstractSimplicialComplex ι}
    (hK : K.IsWeakPseudomanifold (n + 1)) (hKfin : K.faces.Finite)
    (hB : IsClosedPseudomanifold (K.pseudomanifoldBoundary (n + 1)) n) (e : ι → E)
    {C : Fin (n + 2) → ι → Set E} (hC : ∀ j, IsKKMCover K (n + 1) e (C j)) :
    numFacets (K.pseudomanifoldBoundary (n + 1)) n ≤
      n * (kkmColorSets K (n + 1) e C).ncard + 2 := by
  classical
  by_cases hι : Nonempty ι
  swap
  · have : numFacets (K.pseudomanifoldBoundary (n + 1)) n = 0 := by
      have hempty : {σ | σ ∈ K.pseudomanifoldBoundary (n + 1) ∧ σ.card = n + 1} = ∅ :=
        Set.eq_empty_of_forall_notMem fun σ hσ => by
          obtain ⟨x, -⟩ := nonempty_of_mem hσ.1
          exact hι ⟨x⟩
      unfold numFacets
      rw [hempty, Set.ncard_empty]
    omega
  set B := K.pseudomanifoldBoundary (n + 1) with hBdef
  set R := realization K e with hRdef
  have hBfin : B.faces.Finite := hKfin.subset fun ρ hρ => pseudomanifoldBoundary_le K (n + 1) hρ
  have hV := finite_vertices hBfin
  -- a uniform `η` for all candidate bijections
  have hev : ∀ᶠ η in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ π ∈ Set.pi Set.univ (fun _ => {i | ({i} :
      Finset ι) ∈ B}), ∀ y : Fin (n + 2) → E, (∀ j, y j ∈ R ∧ y j ∈ C j (π j)) →
        (∀ j k, ‖y j - y k‖ ≤ η) → ∃ x ∈ R, ∀ j, x ∈ C j (π j) := by
    refine (Set.Finite.pi fun _ => hV).eventually_all.mpr fun π _ => ?_
    obtain ⟨η, hη, hηπ⟩ := exists_pos_of_forall_close (isCompact_realization hKfin e)
      (A := fun j => C j (π j)) fun j => (hC j).isClosed (π j)
    filter_upwards [Ioo_mem_nhdsGT hη] with η' hη' y hy hclose
    exact hηπ y hy fun j k => (hclose j k).trans hη'.2.le
  obtain ⟨η, hηπ, hη⟩ := (hev.and self_mem_nhdsWithin).exists
  -- the mesh of `K`
  obtain ⟨M, hM⟩ := (((finite_vertices hKfin).image e).isBounded).exists_norm_le
  have hD : ∀ ρ ∈ K, ∀ x ∈ ρ, ∀ y ∈ ρ, ‖e x - e y‖ ≤ 2 * |M| + 1 := by
    intro ρ hρ x hx y hy
    have h1 := hM _ ⟨x, singleton_mem_of_mem hρ hx, rfl⟩
    have h2 := hM _ ⟨y, singleton_mem_of_mem hρ hy, rfl⟩
    have := norm_sub_le (e x) (e y)
    have := le_abs_self M
    linarith
  have hq0 : 0 ≤ 1 - ((n + 2 : ℕ) : ℝ)⁻¹ := by
    rw [sub_nonneg]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ n + 2 by omega))
  have hq1 : 1 - ((n + 2 : ℕ) : ℝ)⁻¹ < 1 := by
    have : (0 : ℝ) < ((n + 2 : ℕ) : ℝ)⁻¹ := by positivity
    linarith
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (show 0 < η / (2 * |M| + 1) by positivity) hq1
  obtain ⟨α, _, _, L, κ, μ, p, h⟩ := exists_isFineSubdivision hK hKfin e hD r
  have hmesh : (1 - ((n + 2 : ℕ) : ℝ)⁻¹) ^ r * (2 * |M| + 1) ≤ η := by
    rw [lt_div_iff₀ (by positivity)] at hr
    exact hr.le
  -- the colorings
  have hex : ∀ j x, ({x} : Finset α) ∈ L → ∃ i, ({i} : Finset ι) ∈ B ∧ p x ∈ C j i ∧
      (({x} : Finset α) ∈ L.pseudomanifoldBoundary (n + 1) → i ∈ κ x) := by
    intro j x hx
    by_cases hxb : ({x} : Finset α) ∈ L.pseudomanifoldBoundary (n + 1)
    · obtain ⟨i, hi, hiC⟩ := (hC j).subset_biUnion _ (h.carried.carrier_mem x hxb) _
        (h.mem_convexHull_boundary x hxb)
      exact ⟨i, singleton_mem_of_mem (h.carried.carrier_mem x hxb) hi, hiC, fun _ => hi⟩
    · have hμ : μ x ∈ K := by
        have := h.biUnion_mem _ hx
        rwa [Finset.singleton_biUnion] at this
      obtain ⟨i, hi, hiC⟩ := (hC j).cover _ (Set.mem_biUnion hμ (h.mem_convexHull x hx))
      exact ⟨i, hi, hiC, fun h' => (hxb h').elim⟩
  set c : Fin (n + 2) → α → ι := fun j x => Classical.epsilon fun i =>
    ({i} : Finset ι) ∈ B ∧ p x ∈ C j i ∧
      (({x} : Finset α) ∈ L.pseudomanifoldBoundary (n + 1) → i ∈ κ x) with hcdef
  have hcspec : ∀ j x, ({x} : Finset α) ∈ L → ({c j x} : Finset ι) ∈ B ∧ p x ∈ C j (c j x) ∧
      (({x} : Finset α) ∈ L.pseudomanifoldBoundary (n + 1) → c j x ∈ κ x) := fun j x hx =>
    Classical.epsilon_spec (hex j x hx)
  have hc : ∀ j, IsSpernerColoringWrt (L.pseudomanifoldBoundary (n + 1)) κ (c j) :=
    fun j x hx => (hcspec j x (pseudomanifoldBoundary_le L (n + 1) hx)).2.2 hx
  have h1 := numFacets_le_colorful hn h.isWeakPseudomanifold h.finite hB h.carried hc
  have hsub : colorfulColorSets L (n + 1) c ⊆ kkmColorSets K (n + 1) e C := by
    rintro I ⟨hIc, σ, hσ, v, hv, rfl⟩
    have hvx : ∀ j, ({v j} : Finset α) ∈ L := fun j => singleton_mem_of_mem hσ (hv j)
    refine ⟨hIc, fun i hi => ?_, fun j => c j (v j), rfl, ?_⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
      exact (hcspec j (v j) (hvx j)).1
    · have hπ : (fun j => c j (v j)) ∈ Set.pi Set.univ (fun _ => {i | ({i} : Finset ι) ∈ B}) :=
        fun j _ => (hcspec j (v j) (hvx j)).1
      refine hηπ _ hπ (fun j => p (v j)) (fun j => ⟨?_, (hcspec j (v j) (hvx j)).2.1⟩)
        fun j k => (h.norm_sub_le σ hσ _ (hv j) _ (hv k)).trans hmesh
      have hμ : μ (v j) ∈ K := by
        have := h.biUnion_mem _ (hvx j)
        rwa [Finset.singleton_biUnion] at this
      exact Set.mem_biUnion hμ (h.mem_convexHull _ (hvx j))
  have h2 := Set.ncard_le_ncard hsub (finite_kkmColorSets hKfin (n + 1) e C)
  have := Nat.mul_le_mul_left n h2
  omega

end Geometry

end TopComb.Pseudomanifold
