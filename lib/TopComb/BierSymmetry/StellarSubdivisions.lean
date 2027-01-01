module

public import TopComb.BierSymmetry.PolarSupport
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Basic

/-!
# Stellar subdivisions of polytopal complexes

A stellar subdivision of a polytopal complex is polytopal (G. Ewald and G. C. Shephard, 1974). Let
the points `p v` support the complex `K` (`TopComb.BierSymmetry.IsPolarSupport`), and let `σ` be a
face with the barycenter `x`. The stellar subdivision at `σ` with a further vertex `w` is supported
by the points `p v` and the point `(1 + ε) • x` for `w`, if `ε > 0` is small.

* For a face `ρ` that does not contain `σ`, the functional of `ρ` is less than one at `x`.
* For a face `ρ ∪ {w}`, where `ρ ∪ σ` is a face of `K`, the functional of `ρ ∪ σ` is tilted by a
  functional that vanishes on `ρ` and is one on the rest of `σ`.
* Conversely, let `g` be a functional that is at most one at all points. If `ρ ∪ σ` is not a face,
  then `g x` has a bound less than one that does not depend on `g`, for all `g` that are one on `ρ`.
  This uses that the values of these functionals at the points form a compact set.

## Main results

* `TopComb.BierSymmetry.IsPolarSupport.exists_sum_le`: the bound.
* `TopComb.BierSymmetry.IsPolarSupport.eventually_stellarSubdivision`: the points for the
  subdivision.
* `TopComb.IsPolytopal.stellarSubdivision`: **stellar subdivisions of polytopal complexes are
  polytopal**.

## References

* G. Ewald, G. C. Shephard, *Stellar subdivisions of boundary complexes of convex polytopes*,
  Math. Ann. 210 (1974), 7–16.
-/

@[expose] public section

open Finset Module PreAbstractSimplicialComplex TauCeti.SetLike TauCeti.PreAbstractSimplicialComplex
open Filter Topology

namespace TopComb.BierSymmetry

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V}

namespace IsPolarSupport

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {p : V → E}

/-! ### The values of the functionals -/

section Values

open scoped Classical in
/-- The values of a functional at the points of the vertices of `K`. -/
noncomputable def valueMap (K : PreAbstractSimplicialComplex V) (p : V → E) :
    Dual ℝ E →ₗ[ℝ] (V → ℝ) :=
  LinearMap.pi fun v => (if v ∈ K.vertices then (1 : ℝ) else 0) • LinearMap.applyₗ (p v)

omit [DecidableEq V] in
theorem valueMap_apply (g : Dual ℝ E) {v : V} (hv : v ∈ K.vertices) :
    valueMap K p g v = g (p v) := by
  simp only [valueMap, LinearMap.pi_apply, ite_eq_left hv, one_smul]
  rfl

omit [DecidableEq V] in
theorem valueMap_apply_of_notMem (g : Dual ℝ E) {v : V} (hv : v ∉ K.vertices) :
    valueMap K p g v = 0 := by
  simp only [valueMap, LinearMap.pi_apply, ite_eq_right hv, zero_smul, LinearMap.zero_apply]

omit [DecidableEq V] in
theorem valueMap_eq_zero (h : IsPolarSupport K p) {g : Dual ℝ E}
    (hg : ∀ v, valueMap K p g v ≤ 0) : valueMap K p g = 0 := funext fun v => by
  by_cases hv : v ∈ K.vertices
  · rw [valueMap_apply g hv]
    exact h.eq_zero g (fun v hv => valueMap_apply (p := p) g hv ▸ hg v) v hv
  · exact valueMap_apply_of_notMem g hv

omit [DecidableEq V] in
/-- The value vectors of the functionals that are at most one at the points are bounded. -/
theorem exists_norm_valueMap_le [Fintype V] (h : IsPolarSupport K p) :
    ∃ C : ℝ, ∀ g : Dual ℝ E, (∀ v, valueMap K p g v ≤ 1) → ‖valueMap K p g‖ ≤ C := by
  let φ := valueMap K p
  let S : Set (V → ℝ) := (LinearMap.range φ : Set (V → ℝ)) ∩ Metric.sphere 0 1
  have hS : IsCompact S :=
    (isCompact_sphere _ _).inter_left (LinearMap.range φ).isClosed_of_finiteDimensional
  have hmem : ∀ g, φ g ≠ 0 → ‖φ g‖⁻¹ • φ g ∈ S := fun g hg =>
    ⟨(LinearMap.range φ).smul_mem _ ⟨g, rfl⟩, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]⟩
  rcases S.eq_empty_or_nonempty with he | ⟨a₀, ha₀⟩
  · refine ⟨0, fun g _ => ?_⟩
    have h₀ : φ g = 0 := by
      by_contra hcon
      exact Set.notMem_empty _ (he ▸ hmem g hcon)
    exact (congrArg norm h₀).trans_le norm_zero.le
  have hV : (univ : Finset V).Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have : IsEmpty V := univ_eq_empty_iff.mp hcon
    have h₁ := ha₀.2
    rw [Subsingleton.elim a₀ 0] at h₁
    simp at h₁
  -- the largest value has a positive lower bound on the unit sphere
  let m : (V → ℝ) → ℝ := fun a => univ.sup' hV a
  have hm : Continuous m := Continuous.finset_sup'_apply hV fun v _ => continuous_apply v
  obtain ⟨a, haS, ha⟩ := hS.exists_isMinOn ⟨a₀, ha₀⟩ hm.continuousOn
  have hpos : 0 < m a := by
    by_contra hcon
    obtain ⟨⟨g, rfl⟩, ha₁⟩ := haS
    have : φ g = 0 := h.valueMap_eq_zero fun v =>
      (le_sup' (φ g) (mem_univ v)).trans (not_lt.mp hcon)
    rw [this] at ha₁
    simp at ha₁
  refine ⟨(m a)⁻¹, fun g hg => ?_⟩
  change ‖φ g‖ ≤ _
  rcases eq_or_ne (φ g) 0 with h₀ | h₀
  · rw [h₀, norm_zero]
    exact (inv_pos.mpr hpos).le
  have hn := norm_pos_iff.mpr h₀
  obtain ⟨u, -, hu⟩ := exists_mem_eq_sup' hV (‖φ g‖⁻¹ • φ g)
  have h₅ : m a ≤ ‖φ g‖⁻¹ := by
    refine (ha (hmem g h₀)).trans ?_
    change univ.sup' hV _ ≤ _
    rw [hu]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hn.le) (hg u)
  exact (le_inv_comm₀ hpos hn).mp h₅

/-- **The bound.** Let `σ` be a face and let `ρ` be a set of vertices such that `ρ ∪ σ` is not a
face. There is a constant `c < 1` such that the mean value on `σ` is at most `c`, for every
functional that is at most one at all points and has the value one on `ρ`. -/
theorem exists_sum_le [Finite V] (h : IsPolarSupport K p) {σ ρ : Finset V} (hσ : σ ∈ K)
    (hρ : ∀ v ∈ ρ, v ∈ K.vertices) (hρσ : ρ ∪ σ ∉ K) :
    ∃ c < (σ.card : ℝ), ∀ g : Dual ℝ E, (∀ v ∈ K.vertices, g (p v) ≤ 1) →
      (∀ v ∈ ρ, g (p v) = 1) → ∑ v ∈ σ, g (p v) ≤ c := by
  have := Fintype.ofFinite V
  let φ := valueMap K p
  let S : Set (V → ℝ) := (LinearMap.range φ : Set (V → ℝ)) ∩
    {a | (∀ v, a v ≤ 1) ∧ ∀ v ∈ ρ, a v = 1}
  have hS : IsCompact S := by
    obtain ⟨C, hC⟩ := h.exists_norm_valueMap_le
    refine (isCompact_closedBall (0 : V → ℝ) C).of_isClosed_subset ?_ ?_
    · refine (LinearMap.range φ).isClosed_of_finiteDimensional.inter ?_
      rw [Set.ofPred_and]
      refine IsClosed.inter ?_ ?_
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun v => isClosed_le (continuous_apply v) continuous_const
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun v => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply v) continuous_const
    · rintro _ ⟨⟨g, rfl⟩, hg, -⟩
      exact mem_closedBall_zero_iff.mpr (hC g hg)
  have hS' : ∀ g : Dual ℝ E, (∀ v ∈ K.vertices, g (p v) ≤ 1) → (∀ v ∈ ρ, g (p v) = 1) →
      φ g ∈ S := fun g h₁ h₂ => by
    refine ⟨⟨g, rfl⟩, fun v => ?_, fun v hv => (valueMap_apply g (hρ v hv)).trans (h₂ v hv)⟩
    by_cases hv : v ∈ K.vertices
    · exact (valueMap_apply g hv).trans_le (h₁ v hv)
    · exact (valueMap_apply_of_notMem g hv).trans_le zero_le_one
  have hsum : ∀ g, ∑ v ∈ σ, φ g v = ∑ v ∈ σ, g (p v) := fun g =>
    sum_congr rfl fun v hv => valueMap_apply g (subset_vertices hσ hv)
  rcases S.eq_empty_or_nonempty with he | hne
  · exact ⟨σ.card - 1, by linarith, fun g h₁ h₂ => (Set.notMem_empty _ (he ▸ hS' g h₁ h₂)).elim⟩
  obtain ⟨a, haS, ha⟩ := hS.exists_isMaxOn (f := fun a : V → ℝ => ∑ v ∈ σ, a v) hne
    (continuous_finsetSum _ fun v _ => continuous_apply v).continuousOn
  refine ⟨∑ v ∈ σ, a v, ?_, fun g h₁ h₂ => (hsum g).symm.trans_le (ha (hS' g h₁ h₂))⟩
  obtain ⟨⟨g, rfl⟩, h₁, h₂⟩ := haS
  by_contra hcon
  have h₃ : ∀ v ∈ σ, φ g v = 1 := by
    have h₄ : ∑ v ∈ σ, φ g v = ∑ v ∈ σ, (1 : ℝ) :=
      le_antisymm (sum_le_sum fun v _ => h₁ v) (by simpa using not_lt.mp hcon)
    exact (sum_eq_sum_iff_of_le fun v _ => h₁ v).mp h₄
  refine hρσ (h.mem g (fun v hv => (valueMap_apply g hv).symm.trans_le (h₁ v)) _
    ((K.isRelLowerSet_faces hσ).1.mono subset_union_right) fun v hv => ?_)
  rcases mem_union.mp hv with hv | hv
  · exact ⟨hρ v hv, (valueMap_apply g (hρ v hv)).symm.trans (h₂ v hv)⟩
  · exact ⟨subset_vertices hσ hv, (valueMap_apply g (subset_vertices hσ hv)).symm.trans (h₃ v hv)⟩

end Values

/-! ### The points of the subdivision -/

section Subdivision

/-- The points for the stellar subdivision at `σ` with the vertex `w`: the point of `w` is the
barycenter of the points of `σ`, multiplied by `1 + ε`. -/
noncomputable def stellarPoints (p : V → E) (σ : Finset V) (w : V) (ε : ℝ) : V → E :=
  Function.update p w (((1 + ε) * (σ.card : ℝ)⁻¹) • ∑ v ∈ σ, p v)

theorem apply_stellarPoints_self (g : Dual ℝ E) (σ : Finset V) (w : V) (ε : ℝ) :
    g (stellarPoints p σ w ε w) = (1 + ε) * (σ.card : ℝ)⁻¹ * ∑ v ∈ σ, g (p v) := by
  rw [stellarPoints, Function.update_self, map_smul, map_sum, smul_eq_mul]

theorem stellarPoints_of_ne {σ : Finset V} {w v : V} {ε : ℝ} (hv : v ≠ w) :
    stellarPoints p σ w ε v = p v := Function.update_of_ne hv _ _

/-- A functional for a face that does not contain `σ`. -/
theorem eventually_dual_of_not_subset (h : IsPolarSupport K p) {σ ρ : Finset V} (hσ : σ ∈ K)
    (hρ : ρ ∈ K) (hρσ : ¬ σ ⊆ ρ) :
    ∃ g : Dual ℝ E, (∀ v ∈ ρ, g (p v) = 1) ∧ (∀ v ∈ K.vertices, v ∉ ρ → g (p v) < 1) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 + ε) * (σ.card : ℝ)⁻¹ * ∑ v ∈ σ, g (p v) < 1 := by
  obtain ⟨g, h₁, h₂⟩ := h.exists_dual ρ hρ
  refine ⟨g, h₁, h₂, ?_⟩
  have hc : (0 : ℝ) < σ.card := by exact_mod_cast card_pos.mpr (K.isRelLowerSet_faces hσ).1
  obtain ⟨u, huσ, huρ⟩ := not_subset.mp hρσ
  have h₃ : ∑ v ∈ σ, g (p v) < σ.card := by
    have : ∑ v ∈ σ, g (p v) < ∑ v ∈ σ, (1 : ℝ) := by
      refine sum_lt_sum (fun v hv => ?_) ⟨u, huσ, h₂ u (subset_vertices hσ huσ) huρ⟩
      by_cases hvρ : v ∈ ρ
      · exact (h₁ v hvρ).le
      · exact (h₂ v (subset_vertices hσ hv) hvρ).le
    simpa using this
  have h₄ : Tendsto (fun ε : ℝ => (1 + ε) * (σ.card : ℝ)⁻¹ * ∑ v ∈ σ, g (p v)) (𝓝[>] 0)
      (𝓝 ((1 + 0) * (σ.card : ℝ)⁻¹ * ∑ v ∈ σ, g (p v))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  refine h₄.eventually_lt_const ?_
  rw [add_zero, one_mul, inv_mul_lt_one₀ hc]
  exact h₃

/-- Functionals for a face that contains the additional vertex: the functional of `ρ ∪ σ` is
tilted. -/
theorem eventually_exists_dual_of_union_mem [Finite V] (h : IsPolarSupport K p) {σ ρ : Finset V}
    (hσ : σ ∈ K) (hρ : ρ ∪ σ ∈ K) (hρσ : ¬ σ ⊆ ρ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ g : Dual ℝ E, (∀ v ∈ ρ, g (p v) = 1) ∧
      (∀ v ∈ K.vertices, v ∉ ρ → g (p v) < 1) ∧
      (1 + ε) * (σ.card : ℝ)⁻¹ * ∑ v ∈ σ, g (p v) = 1 := by
  have := Fintype.ofFinite V
  obtain ⟨g, h₁, h₂⟩ := h.exists_dual _ hρ
  -- the functional that vanishes on `ρ` and is one on the rest of `σ`
  obtain ⟨l, hl⟩ : ∃ l : Dual ℝ E, ∀ v ∈ ρ ∪ σ, l (p v) = if v ∈ ρ then 0 else 1 := by
    have hli := h.linearIndependent hρ
    let c : ((ρ ∪ σ : Finset V) : Type _) → ℝ := fun v => if (v : V) ∈ ρ then 0 else 1
    obtain ⟨l, hl⟩ := LinearMap.exists_extend (Finsupp.linearCombination ℝ c ∘ₗ hli.repr)
    refine ⟨l, fun v hv => ?_⟩
    have h₃ := LinearMap.congr_fun hl ⟨p v, Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hli.repr_eq_single ⟨v, hv⟩ _ rfl] at h₃
    simpa [c] using h₃
  have hc : (0 : ℝ) < σ.card := by exact_mod_cast card_pos.mpr (K.isRelLowerSet_faces hσ).1
  have hk : (0 : ℝ) < (σ \ ρ).card := by
    exact_mod_cast card_pos.mpr (sdiff_nonempty.mpr hρσ)
  -- the size of the tilt
  let s : ℝ → ℝ := fun ε => ε * σ.card / ((1 + ε) * (σ \ ρ).card)
  have hs : Tendsto s (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt s 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      rw [add_zero, one_mul]
      exact hk.ne'
    have h₃ : s 0 = 0 := by simp [s]
    have h₄ := this.tendsto
    rw [h₃] at h₄
    exact h₄.mono_left nhdsWithin_le_nhds
  have h₅ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v, v ∈ K.vertices → v ∉ ρ ∪ σ →
      g (p v) - s ε * l (p v) < 1 := by
    refine eventually_all.mpr fun v => ?_
    by_cases hv : v ∈ K.vertices ∧ v ∉ ρ ∪ σ
    · have h₆ : Tendsto (fun ε => g (p v) - s ε * l (p v)) (𝓝[>] 0)
          (𝓝 (g (p v) - 0 * l (p v))) := tendsto_const_nhds.sub (hs.mul_const _)
      rw [zero_mul, sub_zero] at h₆
      filter_upwards [h₆.eventually_lt_const (h₂ v hv.1 hv.2)] with ε hε _ _ using hε
    · exact .of_forall fun ε h₆ h₇ => (hv ⟨h₆, h₇⟩).elim
  filter_upwards [h₅, self_mem_nhdsWithin] with ε hε hε₀
  have hε₀ : 0 < ε := hε₀
  have hsε : 0 < s ε := by positivity
  refine ⟨g - s ε • l, fun v hv => ?_, fun v hv hvρ => ?_, ?_⟩
  · change g (p v) - s ε * l (p v) = 1
    rw [h₁ v (mem_union_left _ hv), hl v (mem_union_left _ hv), ite_eq_left hv, mul_zero, sub_zero]
  · change g (p v) - s ε * l (p v) < 1
    by_cases hvσ : v ∈ σ
    · rw [h₁ v (mem_union_right _ hvσ), hl v (mem_union_right _ hvσ), ite_eq_right hvρ]
      linarith
    · exact hε v hv (by simp [hvρ, hvσ])
  · have h₆ : ∑ v ∈ σ, (g - s ε • l) (p v) = σ.card - s ε * (σ \ ρ).card := by
      have h₇ : ∀ v ∈ σ, (g - s ε • l) (p v) = 1 - s ε * if v ∈ ρ then 0 else 1 := fun v hv => by
        change g (p v) - s ε * l (p v) = _
        rw [h₁ v (mem_union_right _ hv), hl v (mem_union_right _ hv)]
      rw [sum_congr rfl h₇, sum_sub_distrib, ← mul_sum, sum_ite, sum_const_zero, zero_add]
      simp [← sdiff_eq_filter]
    rw [h₆]
    simp only [s]
    field_simp
    ring

/-- If `ρ ∪ σ` is not a face, no functional that is one on `ρ` and at most one elsewhere has the
value one at the additional point. -/
theorem eventually_forall_dual_of_union_notMem [Finite V] (h : IsPolarSupport K p)
    {σ ρ : Finset V} (hσ : σ ∈ K) (hρ : ∀ v ∈ ρ, v ∈ K.vertices) (hρσ : ρ ∪ σ ∉ K) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ g : Dual ℝ E, (∀ v ∈ K.vertices, g (p v) ≤ 1) →
      (∀ v ∈ ρ, g (p v) = 1) → (1 + ε) * (σ.card : ℝ)⁻¹ * ∑ v ∈ σ, g (p v) < 1 := by
  obtain ⟨c, hc, h₁⟩ := h.exists_sum_le hσ hρ hρσ
  have hc' : (0 : ℝ) < σ.card := by exact_mod_cast card_pos.mpr (K.isRelLowerSet_faces hσ).1
  have h₂ : Tendsto (fun ε : ℝ => (1 + ε) * (σ.card : ℝ)⁻¹ * c) (𝓝[>] 0)
      (𝓝 ((1 + 0) * (σ.card : ℝ)⁻¹ * c)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h₃ : (1 + 0) * (σ.card : ℝ)⁻¹ * c < 1 := by
    rwa [add_zero, one_mul, inv_mul_lt_one₀ hc']
  filter_upwards [h₂.eventually_lt_const h₃, self_mem_nhdsWithin] with ε hε hε₀ g hg hgρ
  have hε₀ : 0 < ε := hε₀
  exact (mul_le_mul_of_nonneg_left (h₁ g hg hgρ) (by positivity)).trans_lt hε

/-- **The points of the stellar subdivision.** If the points `p v` support `K`, then for all small
`ε > 0` the points `stellarPoints p σ w ε v` support the stellar subdivision of `K` at `σ` with the
vertex `w`. -/
theorem eventually_stellarSubdivision [Finite V] (h : IsPolarSupport K p) {σ : Finset V} {w : V}
    (hσ : σ ∈ K) (hw : ({w} : Finset V) ∉ K) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsPolarSupport (stellarSubdivision K σ w) (stellarPoints p σ w ε) := by
  have := Fintype.ofFinite V
  have hA : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ρ : Finset V, ρ ∈ K ∧ ¬ σ ⊆ ρ → ∃ g : Dual ℝ E,
      (∀ v ∈ ρ, g (p v) = 1) ∧ (∀ v ∈ K.vertices, v ∉ ρ → g (p v) < 1) ∧
        (1 + ε) * (σ.card : ℝ)⁻¹ * ∑ v ∈ σ, g (p v) < 1 := by
    refine eventually_all.mpr fun ρ => eventually_imp_distrib_left.mpr fun ⟨h₁, h₂⟩ => ?_
    obtain ⟨g, h₃, h₄, h₅⟩ := h.eventually_dual_of_not_subset hσ h₁ h₂
    exact h₅.mono fun ε hε => ⟨g, h₃, h₄, hε⟩
  have hB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ρ : Finset V, ρ ∪ σ ∈ K ∧ ¬ σ ⊆ ρ → ∃ g : Dual ℝ E,
      (∀ v ∈ ρ, g (p v) = 1) ∧ (∀ v ∈ K.vertices, v ∉ ρ → g (p v) < 1) ∧
        (1 + ε) * (σ.card : ℝ)⁻¹ * ∑ v ∈ σ, g (p v) = 1 :=
    eventually_all.mpr fun ρ => eventually_imp_distrib_left.mpr fun ⟨h₁, h₂⟩ =>
      h.eventually_exists_dual_of_union_mem hσ h₁ h₂
  have hC : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ρ : Finset V, (∀ v ∈ ρ, v ∈ K.vertices) ∧ ρ ∪ σ ∉ K →
      ∀ g : Dual ℝ E, (∀ v ∈ K.vertices, g (p v) ≤ 1) → (∀ v ∈ ρ, g (p v) = 1) →
        (1 + ε) * (σ.card : ℝ)⁻¹ * ∑ v ∈ σ, g (p v) < 1 :=
    eventually_all.mpr fun ρ => eventually_imp_distrib_left.mpr fun ⟨h₁, h₂⟩ =>
      h.eventually_forall_dual_of_union_notMem hσ h₁ h₂
  filter_upwards [hA, hB, hC, self_mem_nhdsWithin] with ε hA hB hC hε
  have hε : 0 < ε := hε
  have hc : (0 : ℝ) < σ.card := by exact_mod_cast card_pos.mpr (K.isRelLowerSet_faces hσ).1
  have hne : ∀ v ∈ K.vertices, v ≠ w := fun v hv he => hw (he ▸ hv)
  have hwK : ∀ τ ∈ K, w ∉ τ := fun τ hτ => notMem_of_singleton_notMem hw hτ
  have hp : ∀ v ∈ K.vertices, stellarPoints p σ w ε v = p v := fun v hv =>
    stellarPoints_of_ne (hne v hv)
  have hwv : w ∈ (stellarSubdivision K σ w).vertices := singleton_mem_stellarSubdivision_iff.mpr hσ
  -- the bounds at the points of `K`
  have hle : ∀ (g : Dual ℝ E) (c : ℝ), 0 ≤ c →
      (∀ v ∈ (stellarSubdivision K σ w).vertices, g (stellarPoints p σ w ε v) ≤ c) →
      ∀ v ∈ K.vertices, g (p v) ≤ c := by
    intro g c hc₀ hg v hv
    by_cases hσv : σ ⊆ {v}
    · have he : σ = {v} := (subset_singleton_iff.mp hσv).resolve_left
        (K.isRelLowerSet_faces hσ).1.ne_empty
      have h₁ := hg w hwv
      rw [apply_stellarPoints_self, he, sum_singleton, card_singleton, Nat.cast_one, inv_one,
        mul_one] at h₁
      by_contra hcon
      push Not at hcon
      nlinarith
    · rw [← hp v hv]
      exact hg v ((mem_stellarSubdivision_iff_of_notMem
        (notMem_singleton.mpr (hne v hv).symm)).mpr ⟨hv, hσv⟩)
  refine ⟨fun g hg v hv => ?_, fun g hg τ hτ hτg => ?_, fun τ hτ => ?_⟩
  · have h₁ := h.eq_zero g (hle g 0 le_rfl hg)
    rcases eq_or_singleton_mem_of_singleton_mem_stellarSubdivision hv with rfl | hv
    · rw [apply_stellarPoints_self, sum_eq_zero fun u hu => h₁ u (subset_vertices hσ hu), mul_zero]
    · rw [hp v hv, h₁ v hv]
  · have h₁ := hle g 1 zero_le_one hg
    have hτK : ∀ v ∈ τ, v ≠ w → v ∈ K.vertices ∧ g (p v) = 1 := fun v hv hvw => by
      have hvK :=
        (eq_or_singleton_mem_of_singleton_mem_stellarSubdivision (hτg v hv).1).resolve_left
        hvw
      exact ⟨hvK, hp v hvK ▸ (hτg v hv).2⟩
    have hσg : ¬ ∀ v ∈ σ, g (p v) = 1 := fun hcon => by
      have h₂ := hg w hwv
      rw [apply_stellarPoints_self, sum_congr rfl hcon, sum_const, nsmul_eq_mul, mul_one, mul_assoc,
        inv_mul_cancel₀ hc.ne', mul_one] at h₂
      linarith
    by_cases hwτ : w ∈ τ
    · refine mem_stellarSubdivision_iff.mpr (.inr ⟨hwτ, fun hcon => hσg fun v hv =>
        (hτK v (mem_of_mem_erase (hcon hv)) (ne_of_mem_erase (hcon hv))).2, ?_⟩)
      by_contra hcon
      have h₂ := hC _ ⟨fun v hv => (hτK v (mem_of_mem_erase hv) (ne_of_mem_erase hv)).1, hcon⟩ g h₁
        fun v hv => (hτK v (mem_of_mem_erase hv) (ne_of_mem_erase hv)).2
      have h₃ := (hτg w hwτ).2
      rw [apply_stellarPoints_self] at h₃
      exact h₂.ne h₃
    · have hvw : ∀ v ∈ τ, v ≠ w := fun v hv he => hwτ (he ▸ hv)
      exact (mem_stellarSubdivision_iff_of_notMem hwτ).mpr
        ⟨h.mem g h₁ τ hτ fun v hv => hτK v hv (hvw v hv),
          fun hcon => hσg fun v hv => (hτK v (hcon hv) (hvw v (hcon hv))).2⟩
  · rcases mem_stellarSubdivision_iff.mp hτ with ⟨hwτ, hτK, hστ⟩ | ⟨hwτ, hστ, hτK⟩
    · obtain ⟨g, h₁, h₂, h₃⟩ := hA τ ⟨hτK, hστ⟩
      refine ⟨g, fun v hv => (hp v (subset_vertices hτK hv)).symm ▸ h₁ v hv, fun v hv hvτ => ?_⟩
      rcases eq_or_singleton_mem_of_singleton_mem_stellarSubdivision hv with rfl | hv
      · rwa [apply_stellarPoints_self]
      · rw [hp v hv]
        exact h₂ v hv hvτ
    · obtain ⟨g, h₁, h₂, h₃⟩ := hB _ ⟨hτK, hστ⟩
      refine ⟨g, fun v hv => ?_, fun v hv hvτ => ?_⟩
      · by_cases hvw : v = w
        · rw [hvw, apply_stellarPoints_self, h₃]
        · rw [stellarPoints_of_ne hvw]
          exact h₁ v (mem_erase.mpr ⟨hvw, hv⟩)
      · have hvw : v ≠ w := fun he => hvτ (he ▸ hwτ)
        have hvK := (eq_or_singleton_mem_of_singleton_mem_stellarSubdivision hv).resolve_left hvw
        rw [stellarPoints_of_ne hvw]
        exact h₂ v hvK fun hcon => hvτ (mem_of_mem_erase hcon)

end Subdivision

end IsPolarSupport

end TopComb.BierSymmetry

namespace TopComb

/-- **Stellar subdivisions of polytopal complexes are polytopal** (G. Ewald and G. C. Shephard,
1974): if `K` is isomorphic to the boundary complex of a simplicial polytope, `σ` is a face of `K`,
and `w` is not a vertex of `K`, then the stellar subdivision of `K` at `σ` with the additional
vertex `w` is isomorphic to the boundary complex of a simplicial polytope. -/
theorem IsPolytopal.stellarSubdivision {V : Type*} [DecidableEq V] [Finite V]
    {K : PreAbstractSimplicialComplex V} (h : IsPolytopal K) {σ : Finset V} {w : V} (hσ : σ ∈ K)
    (hw : ({w} : Finset V) ∉ K) : IsPolytopal (stellarSubdivision K σ w) := by
  obtain ⟨n, p, hp⟩ := BierSymmetry.isPolytopal_iff.mp h
  obtain ⟨ε, hε⟩ := (hp.eventually_stellarSubdivision hσ hw).exists
  exact hε.isPolytopal

end TopComb
