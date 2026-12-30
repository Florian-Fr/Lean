module

public import TopComb.AlexandrovSpaces.Spheres
public import TopComb.Index.QuotientJoinIndex
public import TopComb.Spaces.QuotientJoinTopology
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Maps to the join of a sphere with a space

Let `S` be the unit sphere of a Euclidean space `E` with the antipodal action of `ℤˣ = {1, -1}`, and
let `Y` be a space with an involution.

* `TopComb.QuotientJoin.radial x₀ : E × Y → S ∗ Y` sends `(t • x, y)` with `x ∈ S` and `t ≥ 0` to
  `[x, y, min t 1]`. It is continuous (`continuous_radial`) for every space `Y`, and it is
  equivariant (`radial_smul`).
* `TopComb.exists_odd_map_quotientJoin`: let `B` be a compact space with an involution, `b : B → E`
  an odd map, and `K t`, `0 ≤ t ≤ t₀`, an increasing family of closed invariant sets with
  `K 0 = ⋂ t > 0, K t`. An odd map `θ` from an open invariant neighbourhood of the zeros of `b` in
  `K 0` to `Y` gives an odd map `K ε → S ∗ Y` for some `ε > 0`: it is the direction of `b` where
  `‖b‖ ≥ δ`, it is `θ` at the zeros of `b`, and it interpolates between them in the join. This is
  Lemma 2.7 of S. Lim, F. Mémoli, Q. Wang, *The first plateau for the Vietoris–Rips coindex of
  spheres*, arXiv:2612.10355.

The point `QuotientJoin.mk (x, y, t)` is `[x, y, 1 - t]` in the notation of the paper.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval TopComb.Discontinuity TopComb.AlexandrovSpaces
open scoped NNReal

namespace TopComb

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace Y]

namespace QuotientJoin

/-- The map `(t • x, y) ↦ [x, y, min t 1]` from `E × Y` to the join of the unit sphere with `Y`. The
point `x₀` represents the direction at the origin; the value does not depend on it. -/
def radial (x₀ : AngSphere E) (p : E × Y) : QuotientJoin (AngSphere E) Y := by
  classical
  exact mk (if h : p.1 = 0 then x₀ else AngSphere.normalize p.1 h, p.2,
    projIcc 0 1 zero_le_one ‖p.1‖)

theorem radial_zero (x₀ x : AngSphere E) (y : Y) : radial x₀ ((0 : E), y) = mk (x, y, 0) := by
  rw [radial]
  exact mk_eq_mk_iff.2 (.inr (.inl ⟨by simp, rfl, rfl⟩))

theorem radial_of_ne_zero (x₀ : AngSphere E) {v : E} (h : v ≠ 0) (y : Y) :
    radial x₀ (v, y) = mk (AngSphere.normalize v h, y, projIcc 0 1 zero_le_one ‖v‖) := by
  rw [radial, dite_eq_right h]

/-- Outside the open unit ball the point of `Y` does not matter. -/
theorem radial_of_one_le (x₀ : AngSphere E) {v : E} (h : v ≠ 0) (hv : 1 ≤ ‖v‖) (y y' : Y) :
    radial x₀ (v, y) = mk (AngSphere.normalize v h, y', 1) := by
  rw [radial_of_ne_zero x₀ h, projIcc_of_right_le _ hv]
  exact mk_one _ _ _

theorem normalize_smul {t : ℝ} (ht : 0 < t) {v : E} (hv : v ≠ 0) (h : t • v ≠ 0) :
    AngSphere.normalize (t • v) h = AngSphere.normalize v hv := by
  apply AngSphere.ext
  rw [AngSphere.coe_normalize, AngSphere.coe_normalize, norm_smul, Real.norm_of_nonneg ht.le,
    smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ ht.ne', one_mul]

theorem radial_smul_coe (x₀ x : AngSphere E) (y : Y) (t : ℝ≥0) :
    radial x₀ ((t : ℝ) • (x : E), y) = mk (x, y, projIcc 0 1 zero_le_one (t : ℝ)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [NNReal.coe_zero, zero_smul, radial_zero x₀ x, projIcc_left]
    rfl
  · have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    have h : (t : ℝ) • (x : E) ≠ 0 := smul_ne_zero ht'.ne' x.coe_ne_zero
    rw [radial_of_ne_zero x₀ h, normalize_smul ht' x.coe_ne_zero, AngSphere.normalize_coe, norm_smul,
      AngSphere.coe_norm, mul_one, Real.norm_of_nonneg ht'.le]

/-- Polar coordinates `(x, t) ↦ t • x` form a proper map. -/
theorem isProperMap_polar [FiniteDimensional ℝ E] :
    IsProperMap fun p : AngSphere E × ℝ≥0 => (p.2 : ℝ) • (p.1 : E) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hc : Continuous fun p : AngSphere E × ℝ≥0 => (p.2 : ℝ) • (p.1 : E) :=
    (NNReal.continuous_coe.comp continuous_snd).smul (AngSphere.continuous_coe.comp continuous_fst)
  refine isProperMap_iff_isCompact_preimage.2 ⟨hc, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine (isCompact_univ.prod (isCompact_closedBall (0 : ℝ≥0) R)).of_isClosed_subset
    (hK.isClosed.preimage hc) fun p hp => ⟨mem_univ _, ?_⟩
  have h := hR _ hp
  rw [norm_smul, AngSphere.coe_norm, mul_one] at h
  simpa [NNReal.dist_eq] using h

theorem continuous_radial [FiniteDimensional ℝ E] (x₀ : AngSphere E) :
    Continuous (radial (Y := Y) x₀) := by
  let q (p : (AngSphere E × ℝ≥0) × Y) : E × Y := ((p.1.2 : ℝ) • (p.1.1 : E), p.2)
  have hq : IsProperMap q := isProperMap_polar.prodMap (isProperMap_id (X := Y))
  have hs : Function.Surjective q := by
    rintro ⟨v, y⟩
    by_cases h : v = 0
    · exact ⟨((x₀, 0), y), Prod.ext (by simp [q, h]) rfl⟩
    · refine ⟨((AngSphere.normalize v h, ‖v‖₊), y), Prod.ext ?_ rfl⟩
      change ‖v‖ • (AngSphere.normalize v h : E) = v
      rw [AngSphere.coe_normalize, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]
  refine (hq.isClosedMap.isQuotientMap hq.continuous hs).continuous_iff.2 ?_
  have h : radial x₀ ∘ q = fun p => mk (p.1.1, p.2, projIcc 0 1 zero_le_one (p.1.2 : ℝ)) :=
    funext fun p => radial_smul_coe x₀ p.1.1 p.2 p.1.2
  rw [h]
  exact continuous_mk.comp (continuous_fst.fst.prodMk (continuous_snd.prodMk
    (continuous_projIcc.comp (NNReal.continuous_coe.comp continuous_fst.snd))))

/-- The radial map is equivariant for the antipodal action. -/
theorem radial_smul [MulAction ℤˣ Y] (x₀ : AngSphere E) (g : ℤˣ) (v : E) (y : Y) :
    radial x₀ (g • v, g • y) = g • radial x₀ (v, y) := by
  by_cases h : v = 0
  · subst h
    rw [smul_zero, radial_zero x₀ (g • x₀), radial_zero x₀ x₀]
    rfl
  · have hg : g • v ≠ 0 := by
      rcases Int.units_eq_one_or g with rfl | rfl <;> simpa using h
    have hn : ‖g • v‖ = ‖v‖ := by
      rcases Int.units_eq_one_or g with rfl | rfl <;> simp
    rw [radial_of_ne_zero x₀ hg, radial_of_ne_zero x₀ h, smul_mk, hn]
    refine congrArg (fun x => mk (x, g • y, projIcc 0 1 zero_le_one ‖v‖)) (AngSphere.ext ?_)
    rw [coe_units_smul, AngSphere.coe_normalize, AngSphere.coe_normalize, hn, smul_comm]

end QuotientJoin

/-! ### Gluing over the join parameter -/

/-- For an increasing family of closed sets in a compact space, a neighbourhood of the zeros of `b`
in the intersection contains the points with `‖b‖ ≤ ε` in the set of parameter `ε`, for some
`ε > 0`. -/
theorem exists_inter_norm_le_subset {B V : Type*} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup V] {b : B → V} (hb : Continuous b) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {K : ℝ → Set B} (hK : ∀ t ∈ Ioc 0 t₀, IsClosed (K t))
    (hKm : ∀ s t, 0 < s → s ≤ t → t ≤ t₀ → K s ⊆ K t) {U : Set B} (hU : IsOpen U)
    (hZ : (⋂ t ∈ Ioc 0 t₀, K t) ∩ b ⁻¹' {0} ⊆ U) :
    ∃ ε ∈ Ioc 0 t₀, K ε ∩ {z | ‖b z‖ ≤ ε} ⊆ U := by
  by_contra! hne
  let A (t : Ioc (0 : ℝ) t₀) : Set B := (K t ∩ {z | ‖b z‖ ≤ t}) ∩ Uᶜ
  have hA (t : Ioc (0 : ℝ) t₀) : IsClosed (A t) :=
    ((hK t t.2).inter (isClosed_le hb.norm continuous_const)).inter hU.isClosed_compl
  have : Nonempty (Ioc (0 : ℝ) t₀) := ⟨⟨t₀, ht₀, le_rfl⟩⟩
  have hdir : Directed (· ⊇ ·) A := by
    have hmono : ∀ s t : Ioc (0 : ℝ) t₀, s ≤ t → A s ⊆ A t := fun s t hst z hz =>
      ⟨⟨hKm s t s.2.1 hst t.2.2 hz.1.1, le_trans (α := ℝ) hz.1.2 hst⟩, hz.2⟩
    intro s t
    exact ⟨min s t, hmono _ _ (min_le_left s t), hmono _ _ (min_le_right s t)⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A hdir
    (fun t => inter_compl_nonempty_iff.2 (hne t t.2)) (fun t => (hA t).isCompact) hA
  rw [mem_iInter] at hz
  refine (hz ⟨t₀, ht₀, le_rfl⟩).2 (hZ ⟨mem_iInter₂.2 fun t ht => (hz ⟨t, ht⟩).1.1, ?_⟩)
  rw [mem_preimage, mem_singleton_iff, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun η hη => ?_
  have h := (hz ⟨min η t₀, lt_min hη ht₀, min_le_right _ _⟩).1.2
  rw [zero_add]
  exact le_trans (α := ℝ) h (min_le_left _ _)

variable [FiniteDimensional ℝ E]

/-- **Lemma 2.7 of arXiv:2612.10355: an odd map to a join from a map near a zero set.** Let `B` be a
compact space with an involution, `b : B → E` an odd map, and `K t`, `0 ≤ t ≤ t₀`, invariant closed
sets, increasing in `t`, with `K 0 = ⋂ t > 0, K t`. Let `θ : U → Y` be an odd map on an open
invariant neighbourhood of `K 0 ∩ b ⁻¹' {0}`. Then there are `0 < ε ≤ t₀` and `δ > 0` such that `U`
contains the points of `K ε` with `‖b‖ ≤ δ`, and an odd map `Ψ` from `K ε` to the join of the unit
sphere of `E` with `Y` which is `θ` at the zeros of `b`, the direction of `b` where `‖b‖ ≥ δ`, and
the point with both coordinates and join parameter `‖b‖ / δ` between. -/
theorem exists_odd_map_quotientJoin [Nonempty (AngSphere E)] {B : Type*} [TopologicalSpace B]
    [CompactSpace B] [MulAction ℤˣ B] [MulAction ℤˣ Y] [Nonempty Y] {b : B → E}
    (hb : Continuous b) (hbo : ∀ (g : ℤˣ) z, b (g • z) = g • b z) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {K : ℝ → Set B} (hK : ∀ t ∈ Icc 0 t₀, IsClosed (K t))
    (hKi : ∀ t ∈ Icc 0 t₀, ∀ (g : ℤˣ), ∀ z ∈ K t, g • z ∈ K t)
    (hKm : ∀ s t, 0 ≤ s → s ≤ t → t ≤ t₀ → K s ⊆ K t) (hK0 : ⋂ t ∈ Ioc 0 t₀, K t = K 0)
    {U : Set B} (hU : IsOpen U) (hUi : ∀ (g : ℤˣ), ∀ z ∈ U, g • z ∈ U)
    (hZ : K 0 ∩ b ⁻¹' {0} ⊆ U) (θ : C(U, Y))
    (hθ : ∀ (g : ℤˣ) (z : U), θ ⟨g • (z : B), hUi g z z.2⟩ = g • θ z) :
    ∃ (ε : ℝ) (hε : ε ∈ Ioc 0 t₀) (δ : ℝ) (_ : 0 < δ) (_ : ∀ z ∈ K ε, ‖b z‖ ≤ δ → z ∈ U)
      (Ψ : C(K ε, QuotientJoin (AngSphere E) Y)),
      (∀ (g : ℤˣ) (z : K ε), Ψ ⟨g • (z : B), hKi ε (Ioc_subset_Icc_self hε) g z z.2⟩ = g • Ψ z) ∧
      (∀ (z : K ε) (hz : (z : B) ∈ U), b z = 0 → ∀ x : AngSphere E,
        Ψ z = QuotientJoin.mk (x, θ ⟨z, hz⟩, 0)) ∧
      (∀ (z : K ε) (hz : (z : B) ∈ U) (h : b z ≠ 0) (t : I), (t : ℝ) = ‖b z‖ / δ →
        Ψ z = QuotientJoin.mk (AngSphere.normalize (b z) h, θ ⟨z, hz⟩, t)) ∧
      ∀ (z : K ε) (h : b z ≠ 0), δ ≤ ‖b z‖ → ∀ y : Y,
        Ψ z = QuotientJoin.mk (AngSphere.normalize (b z) h, y, 1) := by
  classical
  obtain ⟨ε, hε, hs⟩ := exists_inter_norm_le_subset hb ht₀ (fun t ht => hK t (Ioc_subset_Icc_self ht))
    (fun s t hs => hKm s t hs.le) hU (hK0 ▸ hZ)
  have hs' : ∀ z ∈ K ε, ‖b z‖ ≤ ε → z ∈ U := fun z hz h => hs ⟨hz, h⟩
  let x₀ : AngSphere E := Classical.arbitrary _
  let y₀ : Y := Classical.arbitrary _
  let c (z : K ε) : E := ε⁻¹ • b z
  have hε0 := hε.1
  have hcc : Continuous c := (hb.comp continuous_subtype_val).const_smul _
  have hcn (z : K ε) : ‖c z‖ = ‖b z‖ / ε := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε0.le), inv_mul_eq_div]
  let θ' (z : K ε) : Y := if h : (z : B) ∈ U then θ ⟨z, h⟩ else y₀
  let ψ (z : K ε) : QuotientJoin (AngSphere E) Y := QuotientJoin.radial x₀ (c z, θ' z)
  have hne {z : K ε} (h : b z ≠ 0) : c z ≠ 0 := smul_ne_zero (inv_ne_zero hε0.ne') h
  have hfar (z : K ε) (h : b z ≠ 0) (h1 : ε ≤ ‖b z‖) (y : Y) :
      ψ z = QuotientJoin.mk (AngSphere.normalize (b z) h, y, 1) := by
    have := QuotientJoin.radial_of_one_le x₀ (hne h) (by rwa [hcn, one_le_div hε0]) (θ' z) y
    rwa [QuotientJoin.normalize_smul (inv_pos.2 hε0) h] at this
  have hψ : Continuous ψ := by
    have h1 : IsClosed {z : K ε | ‖b z‖ ≤ ε} :=
      isClosed_le (hb.comp continuous_subtype_val).norm continuous_const
    have h2 : IsClosed {z : K ε | ε ≤ ‖b z‖} :=
      isClosed_le continuous_const (hb.comp continuous_subtype_val).norm
    refine continuousOn_univ.1 ?_
    rw [show (univ : Set (K ε)) = {z : K ε | ‖b z‖ ≤ ε} ∪ {z : K ε | ε ≤ ‖b z‖} from
      (eq_univ_of_forall fun z : K ε => le_total ‖b z‖ ε).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ h1 h2
    · refine (QuotientJoin.continuous_radial x₀).comp_continuousOn
        (hcc.continuousOn.prodMk ?_)
      rw [continuousOn_iff_continuous_domRestrict]
      have : {z : K ε | ‖b z‖ ≤ ε}.domRestrict θ' =
          fun z => θ ⟨z.1.1, hs' z.1.1 z.1.2 z.2⟩ :=
        funext fun z => dite_eq_left (hs' z.1.1 z.1.2 z.2)
      rw [this]
      exact θ.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    · refine ((QuotientJoin.continuous_radial x₀).comp
        (hcc.prodMk (continuous_const (y := y₀)))).continuousOn.congr fun z hz => ?_
      have h : b z ≠ 0 := norm_pos_iff.1 (hε0.trans_le hz)
      rw [hfar z h hz y₀]
      have := QuotientJoin.radial_of_one_le x₀ (hne h) (by rwa [hcn, one_le_div hε0]) y₀ y₀
      rw [QuotientJoin.normalize_smul (inv_pos.2 hε0) h] at this
      exact this.symm
  have hψo (g : ℤˣ) (z : K ε) :
      ψ ⟨g • (z : B), hKi ε (Ioc_subset_Icc_self hε) g z z.2⟩ = g • ψ z := by
    have hc : c ⟨g • (z : B), hKi ε (Ioc_subset_Icc_self hε) g z z.2⟩ = g • c z := by
      change ε⁻¹ • b (g • (z : B)) = g • ε⁻¹ • b z
      rw [hbo, smul_comm]
    have hn : ‖g • b z‖ = ‖b z‖ := by
      rcases Int.units_eq_one_or g with rfl | rfl <;> simp
    rcases le_total ‖b z‖ ε with h | h
    · have hz := hs' z z.2 h
      have hθ' : θ' ⟨g • (z : B), hKi ε (Ioc_subset_Icc_self hε) g z z.2⟩ = g • θ' z := by
        change (if h : g • (z : B) ∈ U then θ ⟨g • (z : B), h⟩ else y₀) =
          g • (if h : (z : B) ∈ U then θ ⟨z, h⟩ else y₀)
        rw [dite_eq_left (hUi g z hz), dite_eq_left hz]
        exact hθ g ⟨z, hz⟩
      change QuotientJoin.radial x₀ _ = g • QuotientJoin.radial x₀ _
      rw [hc, hθ', QuotientJoin.radial_smul]
    · have hb0 : b z ≠ 0 := norm_pos_iff.1 (hε0.trans_le h)
      have hb0' : b (g • (z : B)) ≠ 0 := by
        rw [hbo, ← norm_pos_iff, hn]; exact norm_pos_iff.2 hb0
      rw [hfar z hb0 h y₀, hfar _ hb0' (by change ε ≤ ‖b (g • (z : B))‖; rwa [hbo, hn]) (g • y₀),
        QuotientJoin.smul_mk]
      refine congrArg (fun x => QuotientJoin.mk (x, g • y₀, (1 : I))) (AngSphere.ext ?_)
      simp only [coe_units_smul, AngSphere.coe_normalize, hbo, hn]
      rw [smul_comm]
  refine ⟨ε, hε, ε, hε0, hs', ⟨ψ, hψ⟩, hψo, fun z hz h x => ?_, fun z hz h t ht => ?_, hfar⟩
  · change QuotientJoin.radial x₀ (ε⁻¹ • b z, θ' z) = _
    rw [h, smul_zero, QuotientJoin.radial_zero x₀ x]
    exact congrArg (fun y => QuotientJoin.mk (x, y, (0 : I))) (dite_eq_left hz)
  · change QuotientJoin.radial x₀ (c z, θ' z) = _
    rw [QuotientJoin.radial_of_ne_zero x₀ (hne h), QuotientJoin.normalize_smul (inv_pos.2 hε0) h,
      hcn, ← ht, projIcc_val]
    exact congrArg (fun y => QuotientJoin.mk (AngSphere.normalize (b z) h, y, t))
      (dite_eq_left hz)

end TopComb
