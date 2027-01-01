module

public import TopComb.SpacesWithCenters.Basic
public import TopComb.Simplicial.StraightLine
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
public import TauCeti.Order.Chain
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Realizing simplices in spaces with centers

Let `X` be a complete metric space with `λ`-centers below `D₀`, let `K` be a simplicial complex and
`f` a map from the vertices of `K` to `X` with `diam f(σ) < D₀` for every simplex `σ`. Then `f`
extends to a continuous map `F : |K| → X`, for the weak topology on `|K|`, such that `F` on `|σ|`
depends only on `f` on the vertices of `σ`, and `d(F(p), f(v)) ≤ λ/(1 - λ) · diam f(σ)` for
`p ∈ |σ|` and every vertex `v` of `σ` (`TopComb.SpacesWithCenters.HasCenters.exists_extension`,
Proposition 2.9 of R. Komendarczyk, *Homotopy stability and Vietoris–Rips reconstruction for spaces
with centers*, arXiv:2612.46767).

The construction is `TopComb.SpacesWithCenters.CenterMap.realize`. A point `p ∈ |K|` has a point
`pₙ` in the realization of the iterated barycentric subdivision `sdⁿ K`, and the vertices of
`sdⁿ K` have values in `X`, the value of a simplex `τ` of `sdⁿ⁻¹ K` being the center of the values
of its vertices. The value `F(p)` is the limit of the centers of the values at the vertices of the
simplex that carries `pₙ`. The bound follows from a geometric series, the dependence on the carrier
of `p` holds by definition, and continuity at `p` follows since all points near `p` have
carriers that contain the carrier of `p`, in each of the subdivisions.
-/

@[expose] public section

noncomputable section

open Metric AbstractSimplicialComplex Filter Topology TauCeti.SetLike

namespace TopComb.SpacesWithCenters

universe u v

attribute [local instance] Classical.decEq

/-! ### Carriers in the barycentric subdivision -/

section Carrier

variable {V : Type v} (K : AbstractSimplicialComplex V)

/-- The barycentric subdivision of a simplicial complex. -/
abbrev sd : AbstractSimplicialComplex (Face K) :=
  TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K.toPreAbstractSimplicialComplex

/-- The point of `|sd K|` corresponding to a point of `|K|`. -/
def toSd : Realization K → Realization (sd K) :=
  (barycentricSubdivisionRealizationHomeomorph K).symm

theorem continuous_toSd : Continuous (toSd K) :=
  (barycentricSubdivisionRealizationHomeomorph K).symm.continuous

theorem barycentricSubdivisionRealizationMap_toSd (p : Realization K) :
    barycentricSubdivisionRealizationMap K (toSd K p) = p := by
  rw [← barycentricSubdivisionRealizationHomeomorph_apply]
  exact Homeomorph.apply_symm_apply _ _

theorem support_nonempty (p : Realization K) : p.1.support.Nonempty :=
  (K.isRelLowerSet_faces (support_mem K p)).1

variable {K}

theorem face_nonempty (σ : Face K) : σ.1.Nonempty := (K.isRelLowerSet_faces σ.2).1

/-- A simplex of `K` that carries a coordinate of a point of `|sd K|` is contained in the carrier
of the corresponding point of `|K|`. -/
theorem subset_support_barycentricSubdivisionRealizationMap (q : Realization (sd K)) {τ : Face K}
    (hτ : τ ∈ q.1.support) :
    τ.1 ⊆ (barycentricSubdivisionRealizationMap K q).1.support := by
  intro v hv
  rw [Finsupp.mem_support_iff, barycentricSubdivisionRealizationMap_val,
    barycentricSubdivisionLinearMap_apply]
  refine (lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun σ : Face K =>
    q.1 σ * if v ∈ σ.1 then (σ.1.card : ℝ)⁻¹ else 0) (fun σ _ => ?_) hτ)).ne'
  · have hc : (0 : ℝ) < τ.1.card := by exact_mod_cast Finset.card_pos.2 ⟨v, hv⟩
    have := Realization.pos_of_mem_support _ q hτ
    simp only [hv, ite_true]
    positivity
  · refine mul_nonneg (Realization.nonneg _ q σ) ?_
    split_ifs <;> positivity

/-- The carrier of a point of `|K|` is the largest simplex in the carrier of the corresponding
point of `|sd K|`. -/
theorem exists_mem_support_eq (q : Realization (sd K)) :
    ∃ σ ∈ q.1.support, σ.1 = (barycentricSubdivisionRealizationMap K q).1.support := by
  have hq := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp
    (support_mem _ q)
  obtain ⟨σ, hσ, hmax⟩ := hq.2.exists_isGreatest q.1.support.finite_toSet hq.1
  refine ⟨σ, hσ, (subset_support_barycentricSubdivisionRealizationMap q hσ).antisymm ?_⟩
  intro v hv
  rw [Finsupp.mem_support_iff, barycentricSubdivisionRealizationMap_val,
    barycentricSubdivisionLinearMap_apply] at hv
  obtain ⟨τ, hτ, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  have hvτ : v ∈ τ.1 := by
    by_contra hvτ
    simp [hvτ] at h
  exact hmax hτ hvτ

theorem subset_support_of_mem_support_toSd (p : Realization K) {τ : Face K}
    (hτ : τ ∈ (toSd K p).1.support) : τ.1 ⊆ p.1.support := by
  have h := subset_support_barycentricSubdivisionRealizationMap _ hτ
  rwa [barycentricSubdivisionRealizationMap_toSd] at h

theorem carrier_mem_support_toSd (p : Realization K) : carrier K p ∈ (toSd K p).1.support := by
  obtain ⟨σ, hσ, h⟩ := exists_mem_support_eq (toSd K p)
  rw [barycentricSubdivisionRealizationMap_toSd] at h
  have : carrier K p = σ := Subtype.ext (by rw [carrier_val, h])
  rwa [this]

/-- Near a point, all carriers contain the carrier of the point. -/
theorem eventually_support_subset (p : Realization K) :
    ∀ᶠ q in 𝓝 p, p.1.support ⊆ q.1.support := by
  have h : ∀ v ∈ p.1.support, ∀ᶠ q in 𝓝 p, q.1 v ≠ 0 := fun v hv =>
    (((continuous_apply v).comp (continuous_realization_coe K)).continuousAt.eventually_ne
      (Finsupp.mem_support_iff.1 hv))
  filter_upwards [(Finset.eventually_all p.1.support).2 h] with q hq v hv
  exact Finsupp.mem_support_iff.2 (hq v hv)

end Carrier

/-! ### The construction -/

namespace CenterMap

variable {X : Type u} [MetricSpace X] {lam D₀ : ℝ} (c : CenterMap X lam D₀)

/-- The values of a vertex map at the vertices of the barycentric subdivision: the value at `σ` is
the center of the values at the vertices of `σ`. -/
def subdivide {V : Type v} (K : AbstractSimplicialComplex V) (f : V → X) : Face K → X :=
  fun σ => c.center (σ.1.image f) ((face_nonempty σ).image f)

/-- The center of the values at the vertices of the simplex carrying `p` in the `n`-th barycentric
subdivision. -/
def approx : ℕ → ∀ {V : Type v} (K : AbstractSimplicialComplex V) (_ : V → X), Realization K → X
  | 0, _, K, f, p => c.center (p.1.support.image f) ((support_nonempty K p).image f)
  | n + 1, _, K, f, p => approx n (sd K) (c.subdivide K f) (toSd K p)

variable {V : Type v} {K : AbstractSimplicialComplex V} {f : V → X}

theorem dist_image_le {f : V → X} {s : Finset V} {d : ℝ}
    (h : ∀ u ∈ s, ∀ w ∈ s, dist (f u) (f w) ≤ d) :
    ∀ x ∈ s.image f, ∀ y ∈ s.image f, dist x y ≤ d := by
  simpa [Finset.forall_mem_image] using h

theorem dist_subdivide_le {τ : Face K} {d : ℝ} (hd : d < D₀)
    (h : ∀ u ∈ τ.1, ∀ w ∈ τ.1, dist (f u) (f w) ≤ d) {v : V} (hv : v ∈ τ.1) :
    dist (c.subdivide K f τ) (f v) ≤ lam * d :=
  c.dist_center_le_of_forall _ hd (dist_image_le h) (Finset.mem_image_of_mem f hv)

/-- Centers of nested simplices are close. -/
theorem dist_subdivide_subdivide_le {ρ : Finset (Face K)} (hρ : ρ ∈ sd K) {d : ℝ} (hd : d < D₀)
    (h : ∀ τ ∈ ρ, ∀ u ∈ τ.1, ∀ w ∈ τ.1, dist (f u) (f w) ≤ d) :
    ∀ τ ∈ ρ, ∀ τ' ∈ ρ, dist (c.subdivide K f τ) (c.subdivide K f τ') ≤ lam * d := by
  intro τ hτ τ' hτ'
  rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
    hρ hτ hτ' with hs | hs
  · rw [dist_comm]
    exact c.dist_center_center_le_of_forall _ hd (dist_image_le (h τ' hτ')) _
      (Finset.image_subset_image hs)
  · exact c.dist_center_center_le_of_forall _ hd (dist_image_le (h τ hτ)) _
      (Finset.image_subset_image hs)

theorem dist_subdivide_support_le {p : Realization K} {d : ℝ} (hd : d < D₀)
    (h : ∀ u ∈ p.1.support, ∀ w ∈ p.1.support, dist (f u) (f w) ≤ d) :
    ∀ τ ∈ (toSd K p).1.support, ∀ τ' ∈ (toSd K p).1.support,
      dist (c.subdivide K f τ) (c.subdivide K f τ') ≤ lam * d :=
  c.dist_subdivide_subdivide_le (support_mem _ _) hd fun _ hτ _ hu _ hw =>
    h _ (subset_support_of_mem_support_toSd p hτ hu) _ (subset_support_of_mem_support_toSd p hτ hw)

include c in
theorem lam_mul_lt {d : ℝ} (hd : d < D₀) : lam * d < D₀ := by
  rcases le_or_gt 0 d with h | h
  · nlinarith [c.lt_one]
  · nlinarith [c.lam_pos, c.pos]

theorem dist_approx_zero_le {p : Realization K} {d : ℝ} (hd : d < D₀)
    (h : ∀ u ∈ p.1.support, ∀ w ∈ p.1.support, dist (f u) (f w) ≤ d) {v : V}
    (hv : v ∈ p.1.support) : dist (c.approx 0 K f p) (f v) ≤ lam * d :=
  c.dist_center_le_of_forall _ hd (dist_image_le h) (Finset.mem_image_of_mem f hv)

theorem dist_approx_succ_le (n : ℕ) {V : Type v} {K : AbstractSimplicialComplex V} {f : V → X}
    {p : Realization K} {d : ℝ} (hd : d < D₀)
    (h : ∀ u ∈ p.1.support, ∀ w ∈ p.1.support, dist (f u) (f w) ≤ d) :
    dist (c.approx n K f p) (c.approx (n + 1) K f p) ≤ lam ^ 2 * d * lam ^ n := by
  induction n generalizing V d with
  | zero =>
    have := c.dist_approx_zero_le (c.lam_mul_lt hd) (c.dist_subdivide_support_le hd h)
      (carrier_mem_support_toSd p)
    have he : c.subdivide K f (carrier K p) = c.approx 0 K f p := by
      simp only [subdivide, approx, carrier_val]
    rw [dist_comm, ← he]
    calc dist (c.approx (0 + 1) K f p) (c.subdivide K f (carrier K p)) ≤ lam * (lam * d) := this
      _ = lam ^ 2 * d * lam ^ 0 := by ring
  | succ n ih =>
    refine (ih (c.lam_mul_lt hd) (c.dist_subdivide_support_le hd h)).trans (le_of_eq (by ring))

/-- The centers at the carriers of `p`, compared with the value of `f` at any vertex of a simplex
that contains `p`. -/
theorem dist_approx_le (n : ℕ) {V : Type v} {K : AbstractSimplicialComplex V} {f : V → X}
    {p : Realization K} {σ : Finset V} (hσ : σ ∈ K) (hp : p.1.support ⊆ σ) {d : ℝ} (hd : d < D₀)
    (h : ∀ u ∈ σ, ∀ w ∈ σ, dist (f u) (f w) ≤ d) {v : V} (hv : v ∈ σ) :
    dist (c.approx n K f p) (f v) ≤
      lam * (1 - lam ^ n) / (1 - lam) * d + 2 * lam ^ (n + 1) * d := by
  have h0 := c.dist_subdivide_le (K := K) (τ := ⟨σ, hσ⟩) hd h hv
  induction n generalizing V d with
  | zero =>
    have h1 := c.dist_center_center_le_of_forall ((face_nonempty ⟨σ, hσ⟩).image f) hd
      (dist_image_le h) ((support_nonempty K p).image f) (Finset.image_subset_image hp)
    have h2 := dist_triangle_left (c.approx 0 K f p) (f v) (c.subdivide K f ⟨σ, hσ⟩)
    refine (h2.trans (add_le_add h1 h0)).trans (le_of_eq (by ring))
  | succ n ih =>
    have hle : ∀ τ ∈ insert (⟨σ, hσ⟩ : Face K) (toSd K p).1.support, τ.1 ⊆ σ := by
      intro τ hτ
      rcases Finset.mem_insert.1 hτ with rfl | hτ
      · exact subset_rfl
      · exact (subset_support_of_mem_support_toSd p hτ).trans hp
    have hρ : insert (⟨σ, hσ⟩ : Face K) (toSd K p).1.support ∈ sd K := by
      rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff']
      refine ⟨Finset.insert_nonempty _ _, fun τ hτ τ' hτ' => ?_⟩
      rcases Finset.mem_insert.1 hτ with rfl | hτ₁
      · exact Or.inr (hle τ' hτ')
      rcases Finset.mem_insert.1 hτ' with rfl | hτ₂
      · exact Or.inl (hle τ hτ)
      exact TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
        (support_mem _ (toSd K p)) hτ₁ hτ₂
    have h1 := c.dist_subdivide_subdivide_le hρ hd fun τ hτ u hu w hw =>
      h u (hle τ hτ hu) w (hle τ hτ hw)
    have h2 := ih hρ (Finset.subset_insert _ _) (c.lam_mul_lt hd) h1 (Finset.mem_insert_self _ _)
      (c.dist_subdivide_le (K := sd K) (τ := ⟨_, hρ⟩) (c.lam_mul_lt hd) h1
        (Finset.mem_insert_self _ _))
    have h3 := dist_triangle (c.approx (n + 1) K f p) (c.subdivide K f ⟨σ, hσ⟩) (f v)
    refine (h3.trans (add_le_add h2 h0)).trans (le_of_eq ?_)
    have := c.one_sub_pos.ne'
    field_simp
    ring

theorem approx_congr (n : ℕ) {V : Type v} {K : AbstractSimplicialComplex V} {f g : V → X}
    {p : Realization K} (h : ∀ v ∈ p.1.support, f v = g v) :
    c.approx n K f p = c.approx n K g p := by
  induction n generalizing V with
  | zero =>
    have : p.1.support.image f = p.1.support.image g := Finset.image_congr h
    simp only [approx, this]
  | succ n ih =>
    refine ih fun τ hτ => ?_
    have : τ.1.image f = τ.1.image g :=
      Finset.image_congr fun v hv => h v (subset_support_of_mem_support_toSd p hτ hv)
    simp only [subdivide, this]

variable [CompleteSpace X]

/-- The vertex map `f` satisfies the hypothesis of Proposition 2.9 of arXiv:2612.46767: the
values at the vertices of every simplex form a set of diameter `< D₀`. -/
def IsAdmissible {X : Type u} [MetricSpace X] (D₀ : ℝ) (K : AbstractSimplicialComplex V)
    (f : V → X) : Prop :=
  ∀ σ ∈ K, diam (f '' (σ : Set V)) < D₀

theorem dist_le_diam_image {X : Type u} [MetricSpace X] {f : V → X} {σ : Finset V} :
    ∀ u ∈ σ, ∀ w ∈ σ, dist (f u) (f w) ≤ diam (f '' (σ : Set V)) := fun _ hu _ hw =>
  dist_le_diam_of_mem (σ.finite_toSet.image f).isBounded (Set.mem_image_of_mem f hu)
    (Set.mem_image_of_mem f hw)

/-- The value `F(p)` at a point of `|K|`: the limit of the centers at the carriers of `p` in the
iterated barycentric subdivisions. -/
def value {V : Type v} (K : AbstractSimplicialComplex V) (f : V → X) (p : Realization K) : X :=
  haveI : Nonempty X := ⟨f (support_nonempty K p).choose⟩
  limUnder atTop fun n => c.approx n K f p

theorem tendsto_approx {p : Realization K} {d : ℝ} (hd : d < D₀)
    (h : ∀ u ∈ p.1.support, ∀ w ∈ p.1.support, dist (f u) (f w) ≤ d) :
    Tendsto (fun n => c.approx n K f p) atTop (𝓝 (c.value K f p)) :=
  haveI : Nonempty X := ⟨f (support_nonempty K p).choose⟩
  (cauchySeq_of_le_geometric lam (lam ^ 2 * d) c.lt_one
    fun n => c.dist_approx_succ_le n hd h).tendsto_limUnder

theorem dist_value_le {p : Realization K} {d : ℝ} (hd : d < D₀)
    (h : ∀ u ∈ p.1.support, ∀ w ∈ p.1.support, dist (f u) (f w) ≤ d) {v : V}
    (hv : v ∈ p.1.support) : dist (c.value K f p) (f v) ≤ lam / (1 - lam) * d := by
  have h1 := dist_le_of_le_geometric_of_tendsto₀ lam (lam ^ 2 * d) c.lt_one
    (fun n => c.dist_approx_succ_le n hd h) (c.tendsto_approx hd h)
  have h2 := c.dist_approx_zero_le hd h hv
  have h3 := dist_triangle_left (c.value K f p) (f v) (c.approx 0 K f p)
  have h4 := c.one_sub_pos
  calc _ ≤ lam ^ 2 * d / (1 - lam) + lam * d := h3.trans (add_le_add h1 h2)
    _ = lam / (1 - lam) * d := by field_simp; ring

theorem value_toSd {p : Realization K} {d : ℝ} (hd : d < D₀)
    (h : ∀ u ∈ p.1.support, ∀ w ∈ p.1.support, dist (f u) (f w) ≤ d) :
    c.value (sd K) (c.subdivide K f) (toSd K p) = c.value K f p :=
  tendsto_nhds_unique (c.tendsto_approx (c.lam_mul_lt hd) (c.dist_subdivide_support_le hd h))
    ((tendsto_add_atTop_iff_nat 1).2 (c.tendsto_approx hd h))

/-- Near `p`, the values are within `2 λ/(1 - λ) · d · λⁿ` of the value at `p`. -/
theorem eventually_dist_value_le (n : ℕ) {V : Type v} {K : AbstractSimplicialComplex V}
    {f : V → X} {d : ℝ}
    (h : ∀ σ ∈ K, ∃ e ≤ d, e < D₀ ∧ ∀ u ∈ σ, ∀ w ∈ σ, dist (f u) (f w) ≤ e) (p : Realization K) :
    ∀ᶠ q in 𝓝 p, dist (c.value K f q) (c.value K f p) ≤ 2 * (lam / (1 - lam)) * d * lam ^ n := by
  have hpos : 0 ≤ lam / (1 - lam) := div_nonneg c.lam_nonneg c.one_sub_pos.le
  induction n generalizing V d with
  | zero =>
    filter_upwards [eventually_support_subset p] with q hq
    obtain ⟨v, hv⟩ := support_nonempty K p
    obtain ⟨e, he, heD, h1⟩ := h _ (support_mem K p)
    obtain ⟨e', he', heD', h2⟩ := h _ (support_mem K q)
    have h3 := c.dist_value_le heD h1 hv
    have h4 := c.dist_value_le heD' h2 (hq hv)
    have h5 := dist_triangle_right (c.value K f q) (c.value K f p) (f v)
    have h6 := mul_le_mul_of_nonneg_left he hpos
    have h7 := mul_le_mul_of_nonneg_left he' hpos
    rw [pow_zero]
    linarith
  | succ n ih =>
    have hs : ∀ ρ ∈ sd K, ∃ e ≤ lam * d, e < D₀ ∧ ∀ τ ∈ ρ, ∀ τ' ∈ ρ,
        dist (c.subdivide K f τ) (c.subdivide K f τ') ≤ e := by
      intro ρ hρ
      have hρ' := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp hρ
      obtain ⟨σ, hσ, hmax⟩ := hρ'.2.exists_isGreatest ρ.finite_toSet hρ'.1
      obtain ⟨e, he, heD, h1⟩ := h σ.1 σ.2
      exact ⟨lam * e, mul_le_mul_of_nonneg_left he c.lam_nonneg, c.lam_mul_lt heD,
        c.dist_subdivide_subdivide_le hρ heD fun τ hτ u hu w hw =>
          h1 u (hmax hτ hu) w (hmax hτ hw)⟩
    filter_upwards [(continuous_toSd K).continuousAt.eventually (ih hs (toSd K p))] with q hq
    obtain ⟨e, -, heD, h1⟩ := h _ (support_mem K p)
    obtain ⟨e', -, heD', h2⟩ := h _ (support_mem K q)
    rw [c.value_toSd heD h1, c.value_toSd heD' h2] at hq
    exact hq.trans (le_of_eq (by ring))

/-- **Realizing simplices**: the continuous extension `F : |K| → X` of a vertex map `f` with
`diam f(σ) < D₀` for every simplex `σ`. -/
def realize (K : AbstractSimplicialComplex V) (f : V → X) (hf : IsAdmissible D₀ K f) :
    C(Realization K, X) where
  toFun := c.value K f
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro p
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hlim : Tendsto (fun n : ℕ => 2 * (lam / (1 - lam)) * D₀ * lam ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one c.lam_nonneg c.lt_one).const_mul
        (2 * (lam / (1 - lam)) * D₀)
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    filter_upwards [c.eventually_dist_value_le n
      (fun σ hσ => ⟨_, (hf σ hσ).le, hf σ hσ, dist_le_diam_image⟩) p] with q hq
    exact hq.trans_lt hn

/-- The distance from `F(p)` to the values at the vertices of the simplex carrying `p`. -/
theorem dist_realize_le (hf : IsAdmissible D₀ K f) (p : Realization K) {d : ℝ} (hd : d < D₀)
    (h : ∀ u ∈ p.1.support, ∀ w ∈ p.1.support, dist (f u) (f w) ≤ d) {v : V}
    (hv : v ∈ p.1.support) : dist (c.realize K f hf p) (f v) ≤ lam / (1 - lam) * d :=
  c.dist_value_le hd h hv

/-- The bound of Proposition 2.9 of arXiv:2612.46767. -/
theorem dist_realize_le_diam (hf : IsAdmissible D₀ K f) {σ : Finset V} (hσ : σ ∈ K)
    {p : Realization K} (hp : p.1.support ⊆ σ) {v : V} (hv : v ∈ σ) :
    dist (c.realize K f hf p) (f v) ≤ lam / (1 - lam) * diam (f '' (σ : Set V)) := by
  have hd := hf σ hσ
  have hsub : ∀ u ∈ p.1.support, ∀ w ∈ p.1.support, dist (f u) (f w) ≤ diam (f '' (σ : Set V)) :=
    fun u hu w hw => dist_le_diam_image u (hp hu) w (hp hw)
  refine le_of_tendsto_of_tendsto' ((c.tendsto_approx hd hsub).dist tendsto_const_nhds) ?_
    fun n => c.dist_approx_le n hσ hp hd dist_le_diam_image hv
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one c.lam_nonneg c.lt_one
  have h1 := (((h0.const_sub 1).const_mul lam).div_const (1 - lam)).mul_const
    (diam (f '' (σ : Set V)))
  have h2 := (((tendsto_add_atTop_iff_nat 1).2 h0).const_mul 2).mul_const
    (diam (f '' (σ : Set V)))
  simpa using h1.add h2

/-- The extension agrees with `f` on the vertices. -/
theorem realize_vertex (hf : IsAdmissible D₀ K f) (v : V) :
    c.realize K f hf (vertex K v) = f v := by
  have h := c.dist_realize_le hf (vertex K v) c.pos (d := 0) (v := v) (by simp) (by simp)
  simpa using h

/-- On `|σ|` the extension depends only on the values of `f` at the vertices of `σ`. -/
theorem realize_congr {g : V → X} (hf : IsAdmissible D₀ K f) (hg : IsAdmissible D₀ K g)
    {p : Realization K} (h : ∀ v ∈ p.1.support, f v = g v) :
    c.realize K f hf p = c.realize K g hg p := by
  change c.value K f p = c.value K g p
  simp only [value, fun n => c.approx_congr n h]

end CenterMap

/-- **Proposition 2.9 of arXiv:2612.46767 (realizing simplices).** Let `X` be complete with
`λ`-centers below `D₀` and let `K` be a simplicial complex. To every map `f` from the vertices of
`K` to `X` with `diam f(σ) < D₀` for every simplex `σ` one can assign a continuous map
`F = E f : |K| → X` that extends `f`, such that `d(F(p), f(v)) ≤ λ/(1 - λ) · diam f(σ)` for every
simplex `σ`, every `p ∈ |σ|` and every vertex `v` of `σ`, and such that `F` on `|σ|` depends only
on `f` on the vertices of `σ`: if `f = g` on `σ`, then `E f = E g` on `|σ|`. -/
theorem HasCenters.exists_extension {X : Type u} [MetricSpace X] [CompleteSpace X] {lam D₀ : ℝ}
    (h : HasCenters X lam D₀) {V : Type v} (K : AbstractSimplicialComplex V) :
    ∃ E : {f : V → X // ∀ σ ∈ K, diam (f '' (σ : Set V)) < D₀} → C(Realization K, X),
      (∀ f v, E f (vertex K v) = f.1 v) ∧
      (∀ f, ∀ σ ∈ K, ∀ p : Realization K, p.1.support ⊆ σ → ∀ v ∈ σ,
        dist (E f p) (f.1 v) ≤ lam / (1 - lam) * diam (f.1 '' (σ : Set V))) ∧
      ∀ f g, ∀ σ ∈ K, (∀ v ∈ σ, f.1 v = g.1 v) →
        ∀ p : Realization K, p.1.support ⊆ σ → E f p = E g p := by
  obtain ⟨c⟩ := h
  exact ⟨fun f => c.realize K f.1 f.2, fun f v => c.realize_vertex f.2 v,
    fun f σ hσ p hp v hv => c.dist_realize_le_diam f.2 hσ hp hv,
    fun f g σ _ hfg p hp => c.realize_congr f.2 g.2 fun v hv => hfg v (hp hv)⟩

end TopComb.SpacesWithCenters
