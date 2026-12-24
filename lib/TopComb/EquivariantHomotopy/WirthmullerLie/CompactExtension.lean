module

public import TopComb.EquivariantHomotopy.StableTheory.OrbitCollapse

/-!
# Extension by a constant along a compact family of points

The collapse maps of equivariant tubular neighbourhoods are of the following form. Let `K` be a
compact space, `j : K → S` a continuous map to a Hausdorff space and `O ⊆ K` a set with open image
`j(O)`. A map `F : K → B` which is constant on the fibres of `j` and equal to `b₀` outside of `O`
defines the map `S → B` which sends `j(k)` to `F(k)` and all points outside of `j(O)` to `b₀`. This
is `TopComb.extendBy j O F b₀`; it is continuous, also for families of maps `F` with an arbitrary
parameter space (`TopComb.continuous_extendBy`).

For maps into the one-point compactification `S^V` of a finite dimensional normed space we use
* `TopComb.fracPoint d v`, which is `v / d` for `d > 0` and `∞` for `d ≤ 0`, and is continuous where
  `d > 0` or `v ≠ 0` (`TopComb.continuous_fracPoint`);
* `TopComb.ballExpand v = v / (1 - ‖v‖)`, the map which expands the open unit ball to `V` and sends
  its complement to `∞` (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 148).
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint

namespace TopComb

/-! ### Extension by a constant -/

section Extend

variable {K S B T : Type*}

open Classical in
/-- **Extension by a constant**: the map `S → B` which sends `j(k)` to `F(k)` for `k ∈ O` and all
other points to `b₀`. -/
def extendBy (j : K → S) (O : Set K) (F : K → B) (b₀ : B) (s : S) : B :=
  if h : ∃ k ∈ O, j k = s then F h.choose else b₀

theorem extendBy_apply {j : K → S} {O : Set K} {F : K → B} {b₀ : B} (h₀ : ∀ k ∉ O, F k = b₀)
    (hj : ∀ k k', j k = j k' → F k = F k') (k : K) : extendBy j O F b₀ (j k) = F k := by
  by_cases h : ∃ k' ∈ O, j k' = j k
  · exact (dite_eq_left h).trans (hj _ _ h.choose_spec.2)
  · exact (dite_eq_right h).trans (h₀ k fun hk ↦ h ⟨k, hk, rfl⟩).symm

theorem extendBy_of_notMem {j : K → S} {O : Set K} {F : K → B} {b₀ : B} {s : S}
    (h : s ∉ j '' O) : extendBy j O F b₀ s = b₀ :=
  dite_eq_right h

/-- To prove a statement on the values of `extendBy` it suffices to consider the points `j(k)`,
`k ∈ O`, and the points outside of `j(O)`. -/
theorem forall_extendBy {j : K → S} {O : Set K} {p : S → Prop} (h : ∀ k ∈ O, p (j k))
    (h' : ∀ s ∉ j '' O, p s) (s : S) : p s := by
  by_cases hs : s ∈ j '' O
  · obtain ⟨k, hk, rfl⟩ := hs
    exact h k hk
  · exact h' s hs

variable [TopologicalSpace K] [TopologicalSpace S] [TopologicalSpace B] [TopologicalSpace T]

/-- **Continuity of the extension by a constant**, with parameters: a function on `T × S` which is
given by a continuous function on `T × K` and is constant outside of the open set `j(O)`. -/
theorem continuous_extendBy [CompactSpace K] [T2Space S] {j : K → S} (hj : Continuous j)
    {O : Set K} (hO : IsOpen (j '' O)) {F : T → K → B} (hF : Continuous fun p : T × K ↦ F p.1 p.2)
    {b₀ : B} (h₀ : ∀ t, ∀ k ∉ O, F t k = b₀) (hw : ∀ t k k', j k = j k' → F t k = F t k') :
    Continuous fun p : T × S ↦ extendBy j O (F p.1) b₀ p.2 := by
  have hc : IsClosedMap (Prod.map (id : T → T) j) :=
    (isProperMap_id.prodMap hj.isProperMap).isClosedMap
  refine continuous_iff_isClosed.2 fun C hC ↦ ?_
  have h1 := hc _ (hC.preimage hF)
  have h2 : IsClosed {p : T × S | p.2 ∉ j '' O} := (hO.isClosed_compl).preimage continuous_snd
  by_cases hb : b₀ ∈ C
  · convert h1.union h2 using 1
    ext ⟨t, s⟩
    constructor
    · intro h
      by_cases hs : s ∈ j '' O
      · obtain ⟨k, hk, rfl⟩ := hs
        refine .inl ⟨(t, k), ?_, rfl⟩
        rwa [mem_preimage, extendBy_apply (h₀ t) (hw t)] at h
      · exact .inr hs
    · rintro (⟨⟨t, k⟩, hk, h⟩ | h)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        change extendBy j O (F t) b₀ (j k) ∈ C
        rwa [extendBy_apply (h₀ t) (hw t)]
      · change extendBy j O (F t) b₀ s ∈ C
        rwa [extendBy_of_notMem h]
  · convert h1 using 1
    ext ⟨t, s⟩
    constructor
    · intro h
      by_cases hs : s ∈ j '' O
      · obtain ⟨k, hk, rfl⟩ := hs
        refine ⟨(t, k), ?_, rfl⟩
        rwa [mem_preimage, extendBy_apply (h₀ t) (hw t)] at h
      · rw [mem_preimage, extendBy_of_notMem hs] at h
        exact (hb h).elim
    · rintro ⟨⟨t, k⟩, hk, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      change extendBy j O (F t) b₀ (j k) ∈ C
      rwa [extendBy_apply (h₀ t) (hw t)]

end Extend

/-! ### Quotients in the one-point compactification -/

section Frac

variable {V T : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace T]

omit [NormedSpace ℝ V] in
/-- A function to `S^V` which is continuous with values in `V` on an open set `O`, is `∞` outside of
`O` and has norms tending to infinity at the boundary of `O` is continuous. -/
theorem continuous_onePoint_of_norm {O : Set T} (hO : IsOpen O) {n : T → V}
    (hn : ContinuousOn n O) {f : T → OnePoint V} (hf : ∀ t ∈ O, f t = n t)
    (hf' : ∀ t ∉ O, f t = ∞) (h : ∀ t ∉ O, ∀ R : ℝ, ∀ᶠ t' in 𝓝 t, t' ∈ O → R < ‖n t'‖) :
    Continuous f := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  by_cases ht : t ∈ O
  · refine ContinuousAt.congr (f := fun t ↦ (n t : OnePoint V)) ?_ ?_
    · exact OnePoint.continuous_coe.continuousAt.comp (hn.continuousAt (hO.mem_nhds ht))
    · filter_upwards [hO.mem_nhds ht] with t' ht' using (hf t' ht').symm
  · rw [ContinuousAt, hf' t ht]
    refine tendsto_infty_of_norm fun R ↦ ?_
    filter_upwards [h t ht R] with t' h1 w hw
    by_cases ht' : t' ∈ O
    · rw [hf t' ht'] at hw
      exact OnePoint.coe_injective hw ▸ h1 ht'
    · rw [hf' t' ht'] at hw
      exact (OnePoint.infty_ne_coe _ hw).elim

/-- The point `v / d` of `S^V`, which is `∞` for `d ≤ 0`. -/
def fracPoint (d : ℝ) (v : V) : OnePoint V :=
  if 0 < d then ((d⁻¹ • v : V) : OnePoint V) else ∞

theorem fracPoint_of_pos {d : ℝ} (hd : 0 < d) (v : V) :
    fracPoint d v = ((d⁻¹ • v : V) : OnePoint V) := ite_eq_left hd

theorem fracPoint_of_nonpos {d : ℝ} (hd : d ≤ 0) (v : V) : fracPoint d v = ∞ :=
  ite_eq_right hd.not_gt

theorem fracPoint_one (v : V) : fracPoint 1 v = v := by
  rw [fracPoint_of_pos one_pos, inv_one, one_smul]

/-- If `x > 0` and `d ≤ 0` at a point, then `x / d` is large at the points near by with `d > 0`. -/
theorem eventually_lt_div {d x : T → ℝ} (hd : Continuous d) (hx : Continuous x) {t : T}
    (h : d t ≤ 0) (h' : 0 < x t) (R : ℝ) : ∀ᶠ t' in 𝓝 t, 0 < d t' → R < x t' / d t' := by
  have h1 : ∀ᶠ t' in 𝓝 t, x t / 2 < x t' :=
    hx.continuousAt.eventually (lt_mem_nhds (half_lt_self h'))
  have h2 : ∀ᶠ t' in 𝓝 t, d t' < x t / 2 / (|R| + 1) :=
    hd.continuousAt.eventually (gt_mem_nhds (h.trans_lt (by positivity)))
  filter_upwards [h1, h2] with t' h1 h2 h3
  rw [lt_div_iff₀ h3]
  rw [lt_div_iff₀ (by positivity)] at h2
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self R) h3.le]

/-- `v / d` is a continuous function to `S^V` if `v ≠ 0` for `d ≤ 0`. -/
theorem continuous_fracPoint {d : T → ℝ} {v : T → V} (hd : Continuous d) (hv : Continuous v)
    (h : ∀ t, d t ≤ 0 → v t ≠ 0) : Continuous fun t ↦ fracPoint (d t) (v t) := by
  refine continuous_onePoint_of_norm (O := {t | 0 < d t}) (n := fun t ↦ (d t)⁻¹ • v t)
    (isOpen_lt continuous_const hd) ?_ (fun t ht ↦ fracPoint_of_pos ht _)
    (fun t ht ↦ fracPoint_of_nonpos (not_lt.1 ht) _) fun t ht R ↦ ?_
  · exact (hd.continuousOn.inv₀ fun t ht ↦ ne_of_gt ht).smul hv.continuousOn
  · filter_upwards [eventually_lt_div hd hv.norm (not_lt.1 ht) (norm_pos_iff.2 (h t (not_lt.1 ht)))
      R] with t' h1 h2
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (le_of_lt h2), ← div_eq_inv_mul]
    exact h1 h2

/-- **The expansion of the open unit ball**: `v ↦ v / (1 - ‖v‖)` for `‖v‖ < 1`, and `v ↦ ∞`
otherwise. -/
def ballExpand (v : V) : OnePoint V := fracPoint (1 - ‖v‖) v

theorem ballExpand_of_lt {v : V} (hv : ‖v‖ < 1) :
    ballExpand v = (((1 - ‖v‖)⁻¹ • v : V) : OnePoint V) := fracPoint_of_pos (sub_pos.2 hv) v

theorem ballExpand_of_le {v : V} (hv : 1 ≤ ‖v‖) : ballExpand v = ∞ :=
  fracPoint_of_nonpos (sub_nonpos.2 hv) v

theorem ballExpand_zero : ballExpand (0 : V) = ((0 : V) : OnePoint V) := by
  rw [ballExpand_of_lt (by rw [norm_zero]; exact one_pos), smul_zero]

theorem continuous_ballExpand : Continuous (ballExpand : V → OnePoint V) :=
  continuous_fracPoint (by fun_prop) continuous_id fun v hv h ↦ by
    obtain rfl : v = 0 := h
    rw [norm_zero] at hv
    linarith

theorem fracPoint_smul {G : Type*} [Group G] [DistribMulAction G V] [SMulCommClass G ℝ V] (g : G)
    (d : ℝ) (v : V) : fracPoint d (g • v) = g • fracPoint d v := by
  by_cases h : 0 < d
  · rw [fracPoint_of_pos h, fracPoint_of_pos h, ← smul_comm]
    rfl
  · rw [fracPoint_of_nonpos (not_lt.1 h), fracPoint_of_nonpos (not_lt.1 h)]
    rfl

theorem ballExpand_smul {G : Type*} [Group G] [DistribMulAction G V] [SMulCommClass G ℝ V] {g : G}
    {v : V} (h : ‖g • v‖ = ‖v‖) : ballExpand (g • v) = g • ballExpand v := by
  rw [ballExpand, h, fracPoint_smul]
  rfl

/-- The expansion commutes with the reflection `v ↦ -v`. -/
theorem ballExpand_neg (v : V) : ballExpand (-v) = OnePoint.map Neg.neg (ballExpand v) := by
  by_cases h : ‖v‖ < 1
  · rw [ballExpand_of_lt h, ballExpand_of_lt ((norm_neg v).trans_lt h), norm_neg, smul_neg]
    rfl
  · rw [ballExpand_of_le (not_lt.1 h), ballExpand_of_le ((norm_neg v).symm ▸ not_lt.1 h)]
    rfl

end Frac

end TopComb
