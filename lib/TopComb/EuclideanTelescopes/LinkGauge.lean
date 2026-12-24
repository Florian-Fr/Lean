module

public import TopComb.EuclideanTelescopes.Gauge
public import TopComb.EuclideanTelescopes.OpenModel
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Regular neighborhoods in the boundary of a simplex

Let `K` be a simplicial complex on the finite set `ι` which does not contain the simplex `ι`. The
points `x ∈ ℝ^ι` with `max x = 1` and `min x = 0` form a sphere `Σ`, and
`TopComb.boundaryModel K ⊆ Σ` is the open subset of the points whose places of the value `1` are a
face of `K`. It has a gauge (`TopComb.linkGauge`), invariant under the automorphisms of `K`: the
function `φ(x) = max_s min_{v ∈ s} x_v`, for the nonempty sets `s ⊆ ι` which are not in `K`,
has values in `[0, 1)` on the open subset, and `φ(xᵖ) = φ(x)ᵖ` for the coordinatewise powers `xᵖ`,
`p > 0`; the gauge is `-1 / log φ`.

The open model `{x ∈ ℝ^ι | the largest coordinates of x belong to a face of K}` is the product of
`TopComb.boundaryModel K` with `ℝ²`, through `x = c + e^s w` (`TopComb.boundaryModelHomeomorph`).

This is used for Theorem I.8.1 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 58; the sublevel sets of the gauge take the place of the regular
neighborhood in the boundary of the simplex, p. 57.
-/

@[expose] public section

noncomputable section

open Set Topology Filter

namespace TopComb

variable {ι : Type*} [Fintype ι] [Nonempty ι] {K : PreAbstractSimplicialComplex ι}

/-! ### The function `φ` -/

theorem threshold_le_iff (hu : Finset.univ ∉ K) {x : ι → ℝ} {c : ℝ} :
    threshold K x ≤ c ↔ ∀ s : Finset ι, s.Nonempty → s ∉ K → ∃ v ∈ s, x v ≤ c := by
  have h1 (s : Finset ι) (h : s.Nonempty ∧ s ∉ K) : thresholdTerm K s x = s.inf' h.1 x :=
    dite_eq_left h
  rw [threshold, Finset.sup'_le_iff]
  constructor
  · intro h s hs hsK
    have h2 := h s (Finset.mem_univ s)
    rwa [h1 s ⟨hs, hsK⟩, Finset.inf'_le_iff] at h2
  · intro h s _
    by_cases hs : s.Nonempty ∧ s ∉ K
    · rw [h1 s hs, Finset.inf'_le_iff]
      exact h s hs.1 hs.2
    · obtain ⟨v, hv, hvc⟩ := h _ Finset.univ_nonempty hu
      rw [thresholdTerm, dite_eq_right hs]
      linarith [Finset.inf'_le x hv]

theorem threshold_nonneg (hu : Finset.univ ∉ K) {x : ι → ℝ} (hx : ∀ v, 0 ≤ x v) :
    0 ≤ threshold K x := by
  obtain ⟨v, -, hv⟩ := (threshold_le_iff hu).1 (le_refl (threshold K x)) _ Finset.univ_nonempty hu
  exact (hx v).trans hv

/-- `φ` is invariant under the automorphisms of `K`. -/
theorem threshold_comp_perm (hu : Finset.univ ∉ K) {π : Equiv.Perm ι}
    (hπ : ∀ s, s.map π.toEmbedding ∈ K ↔ s ∈ K) (x : ι → ℝ) :
    threshold K (x ∘ π) = threshold K x := by
  apply le_antisymm
  · refine (threshold_le_iff hu).2 fun s hs hsK => ?_
    obtain ⟨v, hv, hvc⟩ := (threshold_le_iff hu).1 (le_refl (threshold K x))
      (s.map π.toEmbedding) (hs.map) ((hπ s).not.2 hsK)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
    exact ⟨w, hw, hvc⟩
  · refine (threshold_le_iff hu).2 fun s hs hsK => ?_
    have h1 : (s.map π.symm.toEmbedding).map π.toEmbedding = s := by
      ext v
      simp
    obtain ⟨v, hv, hvc⟩ := (threshold_le_iff hu).1 (le_refl (threshold K (x ∘ π)))
      (s.map π.symm.toEmbedding) hs.map fun h => hsK (h1 ▸ (hπ _).2 h)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
    exact ⟨w, hw, by simpa using hvc⟩

/-- `φ(xᵖ) = φ(x)ᵖ`. -/
theorem threshold_rpow (hu : Finset.univ ∉ K) {x : ι → ℝ} (hx : ∀ v, 0 ≤ x v) {p : ℝ}
    (hp : 0 < p) : threshold K (fun v => x v ^ p) = threshold K x ^ p := by
  apply le_antisymm
  · refine (threshold_le_iff hu).2 fun s hs hsK => ?_
    obtain ⟨v, hv, hvc⟩ := (threshold_le_iff hu).1 (le_refl (threshold K x)) s hs hsK
    exact ⟨v, hv, Real.rpow_le_rpow (hx v) hvc hp.le⟩
  · have h0 := threshold_nonneg hu (x := fun v => x v ^ p) fun v => Real.rpow_nonneg (hx v) p
    have h1 : threshold K x ≤ threshold K (fun v => x v ^ p) ^ p⁻¹ := by
      refine (threshold_le_iff hu).2 fun s hs hsK => ?_
      obtain ⟨v, hv, hvc⟩ := (threshold_le_iff hu).1
        (le_refl (threshold K fun v => x v ^ p)) s hs hsK
      exact ⟨v, hv, (Real.le_rpow_inv_iff_of_pos (hx v) h0 hp).2 hvc⟩
    exact (Real.le_rpow_inv_iff_of_pos (threshold_nonneg hu hx) h0 hp).1 h1

/-! ### The open subset of the sphere -/

variable (K) in
/-- The points `x ∈ ℝ^ι` with largest coordinate `1` and smallest coordinate `0` whose places of the
value `1` are a face of `K`. -/
def boundaryModel : Set (ι → ℝ) :=
  {x | (∀ v, 0 ≤ x v ∧ x v ≤ 1) ∧ (∃ v, x v = 1) ∧ (∃ v, x v = 0) ∧ argmaxSet x ∈ K}

theorem threshold_lt_one_iff (hu : Finset.univ ∉ K) {x : ι → ℝ} (h : ∀ v, x v ≤ 1)
    (h1 : ∃ v, x v = 1) : threshold K x < 1 ↔ argmaxSet x ∈ K := by
  obtain ⟨u, hu1⟩ := h1
  constructor
  · intro hlt
    by_contra hK
    obtain ⟨v, hv, hvc⟩ := (threshold_le_iff hu).1 (le_refl (threshold K x)) _
      (argmaxSet_nonempty x) hK
    have := mem_argmaxSet.1 hv u
    linarith
  · intro hK
    have h2 : threshold K x < x u := threshold_lt hK (mem_argmaxSet.2 fun w => hu1 ▸ h w)
    rwa [hu1] at h2

/-- The function `-1 / log t` on `[0, 1)`, with the value `0` at `0`. -/
def invLog (t : ℝ) : ℝ := (-Real.log t)⁻¹

theorem continuousAt_invLog {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : ContinuousAt invLog t := by
  rcases h0.eq_or_lt with rfl | h0
  · rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
    have h2 : invLog 0 = 0 := by simp [invLog]
    rw [h2]
    exact (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsNE_zero).inv_tendsto_atTop
  · exact ((Real.continuousAt_log h0.ne').neg).inv₀ (neg_ne_zero.2 (Real.log_neg h0 h1).ne)

theorem invLog_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : 0 ≤ invLog t :=
  inv_nonneg.2 (neg_nonneg.2 (Real.log_nonpos h0 h1.le))

theorem invLog_rpow {t : ℝ} (h0 : 0 ≤ t) (s : ℝ) :
    invLog (t ^ Real.exp (-s)) = Real.exp s * invLog t := by
  rcases h0.eq_or_lt with rfl | h0
  · rw [Real.zero_rpow (Real.exp_pos _).ne']
    simp [invLog]
  · rw [invLog, invLog, Real.log_rpow h0, ← mul_neg, mul_inv, Real.exp_neg, inv_inv]

theorem le_exp_of_invLog_le {t c : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) (h : invLog t ≤ c) :
    t ≤ Real.exp (-c⁻¹) := by
  rcases h0.eq_or_lt with rfl | h0
  · exact (Real.exp_pos _).le
  · have h2 : 0 < -Real.log t := neg_pos.2 (Real.log_neg h0 h1)
    have h3 : c⁻¹ ≤ -Real.log t := inv_le_of_inv_le₀ h2 h
    rw [← Real.log_le_iff_le_exp h0]
    linarith

omit [Nonempty ι] in
theorem argmaxSet_rpow {x : ι → ℝ} (hx : ∀ v, 0 ≤ x v) {p : ℝ} (hp : 0 < p) :
    argmaxSet (fun v => x v ^ p) = argmaxSet x := by
  ext v
  simp only [mem_argmaxSet]
  exact forall_congr' fun w => Real.rpow_le_rpow_iff (hx w) (hx v) hp

/-- **The gauge of the open subset of the sphere**: the flow is given by the coordinatewise powers
`x ↦ x^{exp(-s)}`, the function is `-1 / log φ(x)`. -/
def linkGauge (hu : Finset.univ ∉ K) : Gauge (boundaryModel K) :=
  have hφ (x : boundaryModel K) : 0 ≤ threshold K x.1 ∧ threshold K x.1 < 1 :=
    ⟨threshold_nonneg hu fun v => (x.2.1 v).1,
      (threshold_lt_one_iff hu (fun v => (x.2.1 v).2) x.2.2.1).2 x.2.2.2.2⟩
  { flow := fun s x => ⟨fun v => x.1 v ^ Real.exp (-s), by
      have h0 := Real.exp_pos (-s)
      refine ⟨fun v => ⟨Real.rpow_nonneg (x.2.1 v).1 _, Real.rpow_le_one (x.2.1 v).1 (x.2.1 v).2
        h0.le⟩, x.2.2.1.imp fun v hv => ?_, x.2.2.2.1.imp fun v hv => ?_, ?_⟩
      · change x.1 v ^ _ = 1
        rw [hv, Real.one_rpow]
      · change x.1 v ^ _ = 0
        rw [hv, Real.zero_rpow h0.ne']
      · rw [argmaxSet_rpow (fun v => (x.2.1 v).1) h0]
        exact x.2.2.2.2⟩
    toFun := fun x => invLog (threshold K x.1)
    continuous_flow := by
      refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
      refine Continuous.rpow ?_ ?_ fun p => .inr (Real.exp_pos _)
      · exact (continuous_apply v).comp (continuous_subtype_val.comp continuous_snd)
      · exact Real.continuous_exp.comp continuous_fst.neg
    flow_zero := fun x => Subtype.ext (funext fun v => by simp)
    flow_add := fun s t x => Subtype.ext (funext fun v => by
      change x.1 v ^ Real.exp (-(s + t)) = (x.1 v ^ Real.exp (-t)) ^ Real.exp (-s)
      rw [← Real.rpow_mul (x.2.1 v).1, ← Real.exp_add]
      congr 2
      ring)
    continuous_toFun := continuous_iff_continuousAt.2 fun x =>
      (continuousAt_invLog (hφ x).1 (hφ x).2).comp
        (f := fun x : boundaryModel K => threshold K x.1)
        (continuous_threshold.comp continuous_subtype_val).continuousAt
    nonneg := fun x => invLog_nonneg (hφ x).1 (hφ x).2
    apply_flow := fun s x => by
      change invLog (threshold K fun v => x.1 v ^ Real.exp (-s)) = _
      rw [threshold_rpow hu (fun v => (x.2.1 v).1) (Real.exp_pos _), invLog_rpow (hφ x).1]
    isCompact_le := fun c => by
      let c' := max c 1
      have hc' : 0 < c' := lt_max_of_lt_right one_pos
      let T : Set (ι → ℝ) := (univ.pi fun _ => Icc 0 1) ∩ ((⋃ v, {x | x v = 1}) ∩
        ((⋃ v, {x | x v = 0}) ∩ {x | threshold K x ≤ Real.exp (-c'⁻¹)}))
      have hT : IsCompact T := (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
        ((isClosed_iUnion_of_finite fun v =>
          isClosed_eq (continuous_apply v) continuous_const).inter
        ((isClosed_iUnion_of_finite fun v =>
          isClosed_eq (continuous_apply v) continuous_const).inter
          (isClosed_le continuous_threshold continuous_const)))
      have hTr : T ⊆ range (Subtype.val : boundaryModel K → ι → ℝ) := by
        rintro x ⟨hx, h1, h2, h3⟩
        have h1' := mem_iUnion.1 h1
        rw [Subtype.range_coe]
        refine ⟨fun v => hx v trivial, h1', mem_iUnion.1 h2, ?_⟩
        refine (threshold_lt_one_iff hu (fun v => (hx v trivial).2) h1').1 (lt_of_le_of_lt h3 ?_)
        exact Real.exp_zero ▸ Real.exp_lt_exp.2 (neg_neg_of_pos (inv_pos.2 hc'))
      refine (IsInducing.subtypeVal.isCompact_preimage' hT hTr).of_isClosed_subset ?_ ?_
      · exact isClosed_le (continuous_iff_continuousAt.2 fun x =>
          (continuousAt_invLog (hφ x).1 (hφ x).2).comp
            (f := fun x : boundaryModel K => threshold K x.1)
            (continuous_threshold.comp continuous_subtype_val).continuousAt) continuous_const
      · intro x hx
        exact ⟨fun v _ => x.2.1 v, mem_iUnion.2 x.2.2.1, mem_iUnion.2 x.2.2.2.1,
          le_exp_of_invLog_le (hφ x).1 (hφ x).2 (le_trans hx (le_max_left _ _))⟩ }

/-- The gauge is invariant under the automorphisms of `K`. -/
theorem linkGauge_comp_perm (hu : Finset.univ ∉ K) {π : Equiv.Perm ι}
    (hπ : ∀ s, s.map π.toEmbedding ∈ K ↔ s ∈ K) {x y : boundaryModel K} (h : y.1 = x.1 ∘ π) :
    linkGauge hu y = linkGauge hu x := by
  change invLog (threshold K y.1) = invLog (threshold K x.1)
  rw [h, threshold_comp_perm hu hπ]

/-- The vertices of `K` are zeros of the gauge. -/
theorem exists_linkGauge_eq_zero (hu : Finset.univ ∉ K) {s : Finset ι} (hs : s ∈ K) :
    ∃ x, linkGauge hu x = 0 := by
  classical
  obtain ⟨u, hus⟩ := (K.isRelLowerSet_faces hs).1
  have hK : ({u} : Finset ι) ∈ K := (K.isRelLowerSet_faces hs).2
    (Finset.singleton_subset_iff.2 hus) (Finset.singleton_nonempty u)
  obtain ⟨w, hw⟩ : ∃ w, w ≠ u := by
    by_contra! h
    refine hu ?_
    convert hK using 1
    ext v
    simp [h v]
  let x : ι → ℝ := fun v => if v = u then 1 else 0
  have h01 (v) : 0 ≤ x v ∧ x v ≤ 1 := by
    by_cases h : v = u <;> simp [x, h]
  have hxu : x u = 1 := ite_eq_left rfl
  have hx : threshold K x = 0 := by
    refine le_antisymm ((threshold_le_iff hu).2 fun t ht htK => ?_)
      (threshold_nonneg hu fun v => (h01 v).1)
    by_contra! h
    refine htK ((K.isRelLowerSet_faces hK).2 (fun v hv => ?_) ht)
    by_contra hvu
    have h1 : x v = 0 := ite_eq_right fun h => hvu (Finset.mem_singleton.2 h)
    exact lt_irrefl _ (h1 ▸ h v hv)
  refine ⟨⟨x, h01, ⟨u, hxu⟩, ⟨w, ite_eq_right hw⟩, ?_⟩, ?_⟩
  · exact (threshold_lt_one_iff hu (fun v => (h01 v).2) ⟨u, hxu⟩).1 (hx ▸ one_pos)
  · change invLog (threshold K x) = 0
    rw [hx]
    simp [invLog]

/-! ### The open model as a product -/

omit [Fintype ι] [Nonempty ι] in
theorem argmaxSet_affine [Fintype ι] (x : ι → ℝ) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    argmaxSet (fun v => c + a * x v) = argmaxSet x := by
  ext v
  simp only [mem_argmaxSet]
  exact forall_congr' fun w => by rw [add_le_add_iff_left, mul_le_mul_iff_right₀ ha]

/-- The smallest coordinate. -/
def lowestCoord (x : ι → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty x

/-- The largest coordinate. -/
def highestCoord (x : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty x

theorem lowestCoord_le (x : ι → ℝ) (v : ι) : lowestCoord x ≤ x v :=
  Finset.inf'_le x (Finset.mem_univ v)

theorem le_highestCoord (x : ι → ℝ) (v : ι) : x v ≤ highestCoord x :=
  Finset.le_sup' x (Finset.mem_univ v)

theorem exists_eq_lowestCoord (x : ι → ℝ) : ∃ v, x v = lowestCoord x := by
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
  exact ⟨v, hv.symm⟩

theorem exists_eq_highestCoord (x : ι → ℝ) : ∃ v, x v = highestCoord x := by
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  exact ⟨v, hv.symm⟩

theorem lowestCoord_lt_highestCoord (hu : Finset.univ ∉ K) {x : ι → ℝ} (hx : argmaxSet x ∈ K) :
    lowestCoord x < highestCoord x := by
  by_contra! h
  refine hu ?_
  convert hx using 1
  exact (Finset.eq_univ_iff_forall.2 fun v => mem_argmaxSet.2 fun w =>
    ((le_highestCoord x w).trans h).trans (lowestCoord_le x v)).symm

theorem lowestCoord_affine {x : ι → ℝ} (h0 : ∀ v, 0 ≤ x v) (h : ∃ v, x v = 0) (c : ℝ) {a : ℝ}
    (ha : 0 < a) : lowestCoord (fun v => c + a * x v) = c := by
  obtain ⟨u, hu⟩ := h
  refine le_antisymm ((lowestCoord_le _ u).trans (by rw [hu]; simp)) ?_
  obtain ⟨v, hv⟩ := exists_eq_lowestCoord fun v => c + a * x v
  rw [← hv]
  exact le_add_of_nonneg_right (mul_nonneg ha.le (h0 v))

theorem highestCoord_affine {x : ι → ℝ} (h1 : ∀ v, x v ≤ 1) (h : ∃ v, x v = 1) (c : ℝ) {a : ℝ}
    (ha : 0 < a) : highestCoord (fun v => c + a * x v) = c + a := by
  obtain ⟨u, hu⟩ := h
  refine le_antisymm ?_ (le_trans (by rw [hu, mul_one]) (le_highestCoord _ u))
  obtain ⟨v, hv⟩ := exists_eq_highestCoord fun v => c + a * x v
  rw [← hv]
  exact add_le_add_right (mul_le_of_le_one_right ha.le (h1 v)) c

/-- **The open model is a product**: every `x ∈ ℝ^ι` whose largest coordinates belong to a face of
`K` is uniquely `x = c + e^s w` with `w` in the open subset of the sphere. -/
def boundaryModelHomeomorph (hu : Finset.univ ∉ K) : boundaryModel K × (ℝ × ℝ) ≃ₜ openModel K :=
  have hpos (x : openModel K) : 0 < highestCoord x.1 - lowestCoord x.1 :=
    sub_pos.2 (lowestCoord_lt_highestCoord hu x.2)
  have hmin : Continuous fun x : openModel K => lowestCoord x.1 :=
    (Continuous.finset_inf'_apply _ fun v _ => continuous_apply v).comp continuous_subtype_val
  have hmax : Continuous fun x : openModel K => highestCoord x.1 :=
    (Continuous.finset_sup'_apply _ fun v _ => continuous_apply v).comp continuous_subtype_val
  { toFun := fun p => ⟨fun v => p.2.2 + Real.exp p.2.1 * p.1.1 v, by
      change argmaxSet _ ∈ K
      rw [argmaxSet_affine _ _ (Real.exp_pos _)]
      exact p.1.2.2.2.2⟩
    invFun := fun x => (⟨fun v =>
        (x.1 v - lowestCoord x.1) / (highestCoord x.1 - lowestCoord x.1), by
      have h := hpos x
      refine ⟨fun v => ⟨div_nonneg (sub_nonneg.2 (lowestCoord_le _ v)) h.le,
        (div_le_one h).2 (sub_le_sub_right (le_highestCoord _ v) _)⟩, ?_, ?_, ?_⟩
      · obtain ⟨v, hv⟩ := exists_eq_highestCoord x.1
        refine ⟨v, ?_⟩
        change (x.1 v - _) / _ = 1
        rw [hv, div_self h.ne']
      · obtain ⟨v, hv⟩ := exists_eq_lowestCoord x.1
        refine ⟨v, ?_⟩
        change (x.1 v - _) / _ = 0
        rw [hv, sub_self, zero_div]
      · have h2 : (fun v => (x.1 v - lowestCoord x.1) / (highestCoord x.1 - lowestCoord x.1)) =
          fun v =>
            -(lowestCoord x.1 * (highestCoord x.1 - lowestCoord x.1)⁻¹) +
              (highestCoord x.1 - lowestCoord x.1)⁻¹ * x.1 v := funext fun v => by ring
        rw [h2, argmaxSet_affine _ _ (inv_pos.2 h)]
        exact x.2⟩, Real.log (highestCoord x.1 - lowestCoord x.1), lowestCoord x.1)
    left_inv := fun p => by
      have h0 := Real.exp_pos p.2.1
      have h1 := lowestCoord_affine (fun v => (p.1.2.1 v).1) p.1.2.2.2.1 p.2.2 h0
      have h2 := highestCoord_affine (fun v => (p.1.2.1 v).2) p.1.2.2.1 p.2.2 h0
      refine Prod.ext (Subtype.ext (funext fun v => ?_)) (Prod.ext ?_ h1)
      · change (p.2.2 + Real.exp p.2.1 * p.1.1 v - lowestCoord _) /
          (highestCoord _ - lowestCoord _) = _
        rw [h1, h2, add_sub_cancel_left, add_sub_cancel_left, mul_div_cancel_left₀ _ h0.ne']
      · change Real.log (highestCoord _ - lowestCoord _) = _
        rw [h1, h2, add_sub_cancel_left, Real.log_exp]
    right_inv := fun x => Subtype.ext (funext fun v => by
      change lowestCoord x.1 + Real.exp (Real.log (highestCoord x.1 - lowestCoord x.1)) *
        ((x.1 v - lowestCoord x.1) / (highestCoord x.1 - lowestCoord x.1)) = x.1 v
      rw [Real.exp_log (hpos x), mul_div_cancel₀ _ (hpos x).ne', add_sub_cancel])
    continuous_toFun := by
      refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
      have h1 : Continuous fun p : boundaryModel K × (ℝ × ℝ) => p.1.1 v :=
        (continuous_apply v).comp (continuous_subtype_val.comp continuous_fst)
      fun_prop
    continuous_invFun := by
      refine Continuous.prodMk (Continuous.subtype_mk (continuous_pi fun v => ?_) _)
        (((hmax.sub hmin).log fun x => (hpos x).ne').prodMk hmin)
      exact (((continuous_apply v).comp continuous_subtype_val).sub hmin).div (hmax.sub hmin)
        fun x => (hpos x).ne' }

theorem coe_boundaryModelHomeomorph (hu : Finset.univ ∉ K) (p : boundaryModel K × (ℝ × ℝ)) (v : ι) :
    (boundaryModelHomeomorph hu p : ι → ℝ) v = p.2.2 + Real.exp p.2.1 * p.1.1 v := rfl

end TopComb
