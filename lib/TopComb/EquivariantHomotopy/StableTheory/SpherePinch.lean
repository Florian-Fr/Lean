module

public import TopComb.EquivariantHomotopy.StableTheory.Pinch
public import TopComb.EquivariantHomotopy.Suspension.Multiples
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The group structure on homotopy classes of maps out of a suspension

The one-point compactification `S^ℝ` is the unit interval with its end points identified
(`TopComb.isCollapse_lineCoord`). The usual sum of loops is a pinch of `S^ℝ`
(`TopComb.linePinch`). For a representation `W` of a group `G` which is isomorphic to
`ℝ ⊕ ℝ ⊕ L` with trivial action on `ℝ ⊕ ℝ`, the two coordinates give two commuting pinches of
`S^W` (`TopComb.sphereDoublePinch`), and hence the structure of an abelian group on each homotopy
set `[S^W ∧ X, B]⁰_G` (`TopComb.repAddCommGroup`); see T. tom Dieck, *Transformation Groups*, de
Gruyter, 1987, p. 140.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint unitInterval TauCeti

namespace TopComb

/-! ### Maps out of a collapsed space -/

section Collapse

variable {P Z C : Type*} [TopologicalSpace P] [TopologicalSpace Z] {q : P → Z} {A : Set P}
  {z₀ : Z}

/-- The map `Z → C` induced by a map `f : P → C` which is constant on `A`, where `q : P → Z`
collapses `A`. -/
def IsCollapse.desc (hq : IsCollapse q A z₀) (f : P → C) (z : Z) : C :=
  f (Function.surjInv hq.isQuotientMap.surjective z)

theorem IsCollapse.desc_apply (hq : IsCollapse q A z₀) {f : P → C} {c₀ : C}
    (hf : ∀ p ∈ A, f p = c₀) (p : P) : hq.desc f (q p) = f p := by
  rcases hq.eq_of_map_eq _ _ (Function.surjInv_eq hq.isQuotientMap.surjective (q p)) with
    h | ⟨h, h'⟩
  · exact congrArg f h
  · exact (hf _ h).trans (hf p h').symm

theorem IsCollapse.desc_base (hq : IsCollapse q A z₀) {f : P → C} {c₀ : C}
    (hf : ∀ p ∈ A, f p = c₀) (hA : A.Nonempty) : hq.desc f z₀ = c₀ := by
  obtain ⟨p, hp⟩ := hA
  exact (congrArg _ (hq.map_eq p hp).symm).trans ((hq.desc_apply hf p).trans (hf p hp))

theorem IsCollapse.continuous_desc [TopologicalSpace C] (hq : IsCollapse q A z₀) {T : Type*}
    [TopologicalSpace T] [LocallyCompactSpace T] {f : T → P → C} {c₀ : T → C}
    (hf : ∀ t, ∀ p ∈ A, f t p = c₀ t) (hc : Continuous fun p : T × P ↦ f p.1 p.2) :
    Continuous fun p : T × Z ↦ hq.desc (f p.1) p.2 := by
  have h1 : IsQuotientMap (Prod.map q (id : T → T)) :=
    hq.isQuotientMap.prodMap_id_of_locallyCompact
  have h2 : Continuous fun p : Z × T ↦ hq.desc (f p.2) p.1 := by
    rw [h1.continuous_iff]
    refine (hc.comp continuous_swap).congr fun p ↦ ?_
    exact (hq.desc_apply (hf p.2) p.1).symm
  exact h2.comp continuous_swap

/-- The one-point compactification of an open subset `U` of a compact Hausdorff space `K`, with
`U ≠ K`, is obtained from `K` by collapsing the complement of `U`. -/
theorem isCollapse_onePoint {K V : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V] {U : Set K} (hU : IsOpen U)
    (hUc : Uᶜ.Nonempty) (e : U ≃ₜ V) {q : K → OnePoint V} (hq : ∀ x : U, q x = (e x : OnePoint V))
    (hq' : ∀ x ∉ U, q x = ∞) : IsCollapse q Uᶜ ∞ := by
  have hpre : ∀ C : Set (OnePoint V), ∞ ∉ C → q ⁻¹' C = Subtype.val '' (e ⁻¹' ((↑) ⁻¹' C)) := by
    intro C hC
    ext x
    constructor
    · intro hx
      have hxU : x ∈ U := by
        by_contra h
        rw [mem_preimage, hq' x h] at hx
        exact hC hx
      refine ⟨⟨x, hxU⟩, ?_, rfl⟩
      rw [mem_preimage, mem_preimage, ← hq ⟨x, hxU⟩]
      exact hx
    · rintro ⟨x, hx, rfl⟩
      rw [mem_preimage, hq x]
      exact hx
  have hcont : Continuous q := by
    rw [continuous_iff_isClosed]
    intro C hC
    by_cases h : ∞ ∈ C
    · rw [← isOpen_compl_iff, ← preimage_compl, hpre Cᶜ (fun h' ↦ h' h)]
      exact hU.isOpenMap_subtype_val _
        ((hC.isOpen_compl.preimage OnePoint.continuous_coe).preimage e.continuous)
    · rw [hpre C h]
      have hK : IsCompact ((↑) ⁻¹' C : Set V) := ((isClosed_iff_of_notMem h).1 hC).2
      exact ((e.isCompact_preimage.2 hK).image continuous_subtype_val).isClosed
  refine ⟨hcont.isClosedMap.isQuotientMap hcont fun z ↦ ?_, hq', fun x y h ↦ ?_⟩
  · cases z with
    | infty =>
      obtain ⟨x, hx⟩ := hUc
      exact ⟨x, hq' x hx⟩
    | coe v => exact ⟨e.symm v, by rw [hq, e.apply_symm_apply]⟩
  · by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
    · have h1 : (e ⟨x, hx⟩ : OnePoint V) = e ⟨y, hy⟩ := by
        rw [← hq ⟨x, hx⟩, ← hq ⟨y, hy⟩]
        exact h
      exact .inl (congrArg Subtype.val (e.injective (OnePoint.coe_injective h1)))
    · rw [hq ⟨x, hx⟩, hq' y hy] at h
      exact absurd h (OnePoint.coe_ne_infty _)
    · rw [hq ⟨y, hy⟩, hq' x hx] at h
      exact absurd h.symm (OnePoint.coe_ne_infty _)
    · exact .inr ⟨hx, hy⟩

end Collapse

/-! ### The sphere `S^ℝ` as a quotient of the interval -/

section Line

variable {G : Type*} [Group G]

/-- The interior of the unit interval. -/
def openInterval : Set I := {t | t ≠ 0 ∧ t ≠ 1}

theorem isOpen_openInterval : IsOpen openInterval :=
  isOpen_ne.inter isOpen_ne

theorem notMem_openInterval {t : I} : t ∉ openInterval ↔ t = 0 ∨ t = 1 := by
  rw [openInterval, mem_ofPred_eq, not_and_or, not_not, not_not]

theorem lineAngle_mem {t : I} (ht : t ∈ openInterval) :
    Real.pi * t - Real.pi / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have h0 : (0 : ℝ) < t := unitInterval.pos_iff_ne_zero.2 ht.1
  have h1 : (t : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 ht.2
  have hp := Real.pi_pos
  constructor <;> nlinarith

variable (G) in
/-- The homeomorphism of the open interval with `ℝ` given by the tangent. -/
def openIntervalHomeomorph : openInterval ≃ₜ TrivialRep G 1 where
  toFun t := fun _ ↦ Real.tan (Real.pi * (t : I) - Real.pi / 2)
  invFun x := ⟨⟨(Real.arctan (x 0) + Real.pi / 2) / Real.pi, by
      have h := Real.arctan_mem_Ioo (x 0)
      constructor
      · exact div_nonneg (by linarith [h.1]) Real.pi_pos.le
      · rw [div_le_one Real.pi_pos]
        linarith [h.2]⟩, by
      have h := Real.arctan_mem_Ioo (x 0)
      constructor <;> intro h' <;> have h' := congrArg Subtype.val h' <;>
        change (Real.arctan (x 0) + Real.pi / 2) / Real.pi = _ at h' <;>
        rw [div_eq_iff Real.pi_pos.ne'] at h' <;> norm_num at h' <;> linarith [h.1, h.2]⟩
  left_inv t := by
    refine Subtype.ext (Subtype.ext ?_)
    change (Real.arctan (Real.tan _) + Real.pi / 2) / Real.pi = _
    rw [Real.arctan_tan (lineAngle_mem t.2).1 (lineAngle_mem t.2).2, sub_add_cancel,
      mul_div_cancel_left₀ _ Real.pi_pos.ne']
  right_inv x := by
    refine funext fun i ↦ ?_
    change Real.tan (Real.pi * ((Real.arctan (x 0) + Real.pi / 2) / Real.pi) - Real.pi / 2) = x i
    rw [mul_div_cancel₀ _ Real.pi_pos.ne', add_sub_cancel_right, Real.tan_arctan,
      Subsingleton.elim i 0]
  continuous_toFun := by
    refine continuous_pi fun _ ↦ Real.continuousOn_tan_Ioo.comp_continuous (by fun_prop)
      fun t ↦ lineAngle_mem t.2
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact ((Real.continuous_arctan.comp (continuous_apply 0)).add continuous_const).div_const _

open scoped Classical in
variable (G) in
/-- The map `I → S^ℝ` which collapses the end points to `∞`. -/
def lineCoord (t : I) : OnePoint (TrivialRep G 1) :=
  if h : t ∈ openInterval then (openIntervalHomeomorph G ⟨t, h⟩ : OnePoint (TrivialRep G 1)) else ∞

omit [Group G] in
variable (G) in
/-- `S^ℝ` is the interval with its end points identified. -/
theorem isCollapse_lineCoord : IsCollapse (lineCoord G) openIntervalᶜ ∞ :=
  isCollapse_onePoint isOpen_openInterval ⟨0, fun h ↦ h.1 rfl⟩ (openIntervalHomeomorph G)
    (fun x ↦ dite_eq_left x.2) fun _ hx ↦ dite_eq_right hx

omit [Group G] in
theorem lineCoord_zero : lineCoord G 0 = ∞ :=
  (isCollapse_lineCoord G).map_eq 0 fun h ↦ h.1 rfl

omit [Group G] in
theorem lineCoord_one : lineCoord G 1 = ∞ :=
  (isCollapse_lineCoord G).map_eq 1 fun h ↦ h.2 rfl

omit [Group G] in
theorem lineCoord_surjective : Function.Surjective (lineCoord G) :=
  (isCollapse_lineCoord G).isQuotientMap.surjective

omit [Group G] in
theorem continuous_lineCoord : Continuous (lineCoord G) :=
  (isCollapse_lineCoord G).isQuotientMap.continuous

omit [Group G] in
theorem lineCoord_eq_infty_iff {t : I} : lineCoord G t = ∞ ↔ t = 0 ∨ t = 1 := by
  rw [← lineCoord_zero, (isCollapse_lineCoord G).map_eq_map_iff, mem_compl_iff, mem_compl_iff,
    notMem_openInterval, notMem_openInterval]
  constructor
  · rintro (h | h)
    exacts [.inl h, h.1]
  · exact fun h ↦ .inr ⟨h, .inl rfl⟩

theorem trivialRep_smul (g : G) (x : OnePoint (TrivialRep G 1)) : g • x = x := by
  cases x <;> rfl

/-- The pointed self-map of `S^ℝ` defined by a map of the interval which preserves the set of end
points. -/
def lineMap (α : C(I, I)) (hα : ∀ t, t ∉ openInterval → α t ∉ openInterval) :
    PointedEquivariantMap G (OnePoint (TrivialRep G 1)) (OnePoint (TrivialRep G 1)) ∞ ∞ :=
  have h : ∀ t ∈ openIntervalᶜ, lineCoord G (α t) = ∞ := fun t ht ↦
    (isCollapse_lineCoord G).map_eq _ (hα t ht)
  ⟨⟨⟨(isCollapse_lineCoord G).desc fun t ↦ lineCoord G (α t),
      ((isCollapse_lineCoord G).continuous_desc (T := Unit) (f := fun _ t ↦ lineCoord G (α t))
        (fun _ ↦ h) (continuous_lineCoord.comp (α.continuous.comp continuous_snd))).comp
        (continuous_const.prodMk continuous_id : Continuous fun z ↦ ((), z))⟩,
      fun g x ↦ (congrArg _ (trivialRep_smul g x)).trans (trivialRep_smul g _).symm⟩, by
    exact (isCollapse_lineCoord G).desc_base h ⟨0, fun h ↦ h.1 rfl⟩⟩

theorem lineMap_lineCoord (α : C(I, I)) (hα : ∀ t, t ∉ openInterval → α t ∉ openInterval)
    (t : I) : (lineMap (G := G) α hα).1 (lineCoord G t) = lineCoord G (α t) :=
  (isCollapse_lineCoord G).desc_apply (c₀ := ∞)
    (fun t ht ↦ (isCollapse_lineCoord G).map_eq _ (hα t ht)) t

/-- A homotopy of maps of the interval which preserve the set of end points defines a homotopy of
self-maps of `S^ℝ`. -/
theorem lineMap_homotopic {α β : C(I, I)} {hα : ∀ t, t ∉ openInterval → α t ∉ openInterval}
    {hβ : ∀ t, t ∉ openInterval → β t ∉ openInterval} (K : C(I × I, I))
    (hK : ∀ s t, t ∉ openInterval → K (s, t) ∉ openInterval) (h0 : ∀ t, K (0, t) = α t)
    (h1 : ∀ t, K (1, t) = β t) :
    PointedEquivariantHomotopic (lineMap (G := G) α hα) (lineMap β hβ) := by
  have h : ∀ s, ∀ t ∈ openIntervalᶜ, lineCoord G (K (s, t)) = ∞ := fun s t ht ↦
    (isCollapse_lineCoord G).map_eq _ (hK s t ht)
  refine ⟨{
    toFun := fun p ↦ (isCollapse_lineCoord G).desc (fun t ↦ lineCoord G (K (p.1, t))) p.2
    continuous_toFun := (isCollapse_lineCoord G).continuous_desc h
      (continuous_lineCoord.comp K.continuous)
    map_zero_left := fun x ↦ ?_
    map_one_left := fun x ↦ ?_
    prop' := fun s g x ↦ (congrArg (fun x ↦ (isCollapse_lineCoord G).desc
      (fun t ↦ lineCoord G (K (s, t))) x) (trivialRep_smul g x)).trans
        (trivialRep_smul g _).symm },
    fun s ↦ ?_⟩
  · exact congrArg (fun f ↦ (isCollapse_lineCoord G).desc f x)
      (funext fun t ↦ congrArg (lineCoord G) (h0 t))
  · exact congrArg (fun f ↦ (isCollapse_lineCoord G).desc f x)
      (funext fun t ↦ congrArg (lineCoord G) (h1 t))
  · exact (isCollapse_lineCoord G).desc_base (h s) ⟨0, fun h ↦ h.1 rfl⟩

/-- The map `s ↦ (1 - s) a + s b` of the interval. -/
def segmentMap (α β : C(I, I)) : C(I × I, I) :=
  ⟨fun p ↦ ⟨(1 - (p.1 : ℝ)) * α p.2 + p.1 * β p.2, by
    have h1 := p.1.2
    have h2 := (α p.2).2
    have h3 := (β p.2).2
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 h1.2) h2.1, mul_nonneg h1.1 h3.1]
    · nlinarith [mul_le_mul_of_nonneg_left h2.2 (sub_nonneg.2 h1.2),
        mul_le_mul_of_nonneg_left h3.2 h1.1]⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

/-- Two maps of the interval which agree on the end points define homotopic maps of `S^ℝ`. -/
theorem lineMap_homotopic_of_eq {α β : C(I, I)} {hα : ∀ t, t ∉ openInterval → α t ∉ openInterval}
    {hβ : ∀ t, t ∉ openInterval → β t ∉ openInterval} (h0 : α 0 = β 0) (h1 : α 1 = β 1) :
    PointedEquivariantHomotopic (lineMap (G := G) α hα) (lineMap β hβ) := by
  refine lineMap_homotopic (segmentMap α β) (fun s t ht ↦ ?_) (fun t ↦ Subtype.ext ?_)
    fun t ↦ Subtype.ext ?_
  · have h : segmentMap α β (s, t) = α t := by
      refine Subtype.ext ?_
      change (1 - (s : ℝ)) * α t + s * β t = α t
      rcases notMem_openInterval.1 ht with rfl | rfl
      · rw [h0]
        ring
      · rw [h1]
        ring
    rw [h]
    exact hα t ht
  · change (1 - ((0 : I) : ℝ)) * α t + (0 : I) * β t = α t
    simp
  · change (1 - ((1 : I) : ℝ)) * α t + (1 : I) * β t = β t
    simp

/-- The map `t ↦ min(2t, 1)`. -/
def firstHalf : C(I, I) := ⟨fun t ↦ projIcc 0 1 zero_le_one (2 * (t : ℝ)), by fun_prop⟩

/-- The map `t ↦ max(2t - 1, 0)`. -/
def secondHalf : C(I, I) := ⟨fun t ↦ projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1), by fun_prop⟩

/-- The map `t ↦ min(2t, 2 - 2t)`. -/
def foldPath : C(I, I) :=
  ⟨fun t ↦ projIcc 0 1 zero_le_one (min (2 * (t : ℝ)) (2 - 2 * t)), by fun_prop⟩

theorem firstHalf_zero : firstHalf 0 = 0 := by
  refine projIcc_of_le_left (zero_le_one : (0 : ℝ) ≤ 1) ?_
  simp

theorem firstHalf_of_le {t : I} (h : 1 ≤ 2 * (t : ℝ)) : firstHalf t = 1 :=
  projIcc_of_right_le (zero_le_one : (0 : ℝ) ≤ 1) h

theorem firstHalf_one : firstHalf 1 = 1 := firstHalf_of_le (by simp)

theorem secondHalf_of_le {t : I} (h : 2 * (t : ℝ) ≤ 1) : secondHalf t = 0 :=
  projIcc_of_le_left (zero_le_one : (0 : ℝ) ≤ 1) (by linarith)

theorem secondHalf_zero : secondHalf 0 = 0 := secondHalf_of_le (by simp)

theorem secondHalf_one : secondHalf 1 = 1 := by
  refine projIcc_of_right_le (zero_le_one : (0 : ℝ) ≤ 1) ?_
  norm_num

theorem foldPath_zero : foldPath 0 = 0 := by
  refine projIcc_of_le_left (zero_le_one : (0 : ℝ) ≤ 1) ?_
  simp

theorem foldPath_one : foldPath 1 = 0 := by
  refine projIcc_of_le_left (zero_le_one : (0 : ℝ) ≤ 1) ?_
  simp

theorem coe_firstHalf {t : I} (h : 2 * (t : ℝ) ≤ 1) : (firstHalf t : ℝ) = 2 * t :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one (⟨by linarith [t.2.1], h⟩ :
    2 * (t : ℝ) ∈ Icc (0 : ℝ) 1))

theorem coe_secondHalf {t : I} (h : 1 ≤ 2 * (t : ℝ)) : (secondHalf t : ℝ) = 2 * t - 1 :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one (⟨by linarith, by linarith [t.2.2]⟩ :
    2 * (t : ℝ) - 1 ∈ Icc (0 : ℝ) 1))

theorem coe_foldPath (t : I) : (foldPath t : ℝ) = min (2 * (t : ℝ)) (2 - 2 * t) := by
  refine congrArg Subtype.val (projIcc_of_mem zero_le_one (⟨?_, ?_⟩ :
    min (2 * (t : ℝ)) (2 - 2 * t) ∈ Icc (0 : ℝ) 1))
  · exact le_min (by linarith [t.2.1]) (by linarith [t.2.2])
  · rcases le_total (2 * (t : ℝ)) 1 with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)

theorem notMem_of_ends {α : C(I, I)} (h0 : α 0 = 0 ∨ α 0 = 1) (h1 : α 1 = 0 ∨ α 1 = 1) (t : I)
    (ht : t ∉ openInterval) : α t ∉ openInterval := by
  rcases notMem_openInterval.1 ht with rfl | rfl
  exacts [notMem_openInterval.2 h0, notMem_openInterval.2 h1]

variable (G) in
/-- The pinch of `S^ℝ` which corresponds to the sum of loops. -/
def linePinch : Pinch G (∞ : OnePoint (TrivialRep G 1)) where
  left := lineMap firstHalf (notMem_of_ends (.inl firstHalf_zero) (.inr firstHalf_one))
  right := lineMap secondHalf (notMem_of_ends (.inl secondHalf_zero) (.inr secondHalf_one))
  disj x := by
    obtain ⟨t, rfl⟩ := lineCoord_surjective x
    rw [lineMap_lineCoord, lineMap_lineCoord, lineCoord_eq_infty_iff, lineCoord_eq_infty_iff]
    rcases le_total (2 * (t : ℝ)) 1 with h | h
    · exact .inr (.inl (secondHalf_of_le h))
    · exact .inl (.inr (firstHalf_of_le h))

theorem lineMap_id (h) : lineMap (G := G) (ContinuousMap.id I) h = .id G ∞ := by
  refine Subtype.ext (EquivariantMap.ext fun x ↦ ?_)
  obtain ⟨t, rfl⟩ := lineCoord_surjective x
  exact lineMap_lineCoord _ _ t

theorem linePinch_left : PointedEquivariantHomotopic (linePinch G).left (.id G ∞) := by
  rw [← lineMap_id fun _ ht ↦ ht, linePinch]
  exact lineMap_homotopic_of_eq (hα := notMem_of_ends (.inl firstHalf_zero) (.inr firstHalf_one))
    firstHalf_zero firstHalf_one

theorem linePinch_right : PointedEquivariantHomotopic (linePinch G).right (.id G ∞) := by
  rw [← lineMap_id fun _ ht ↦ ht, linePinch]
  exact lineMap_homotopic_of_eq
    (hα := notMem_of_ends (.inl secondHalf_zero) (.inr secondHalf_one))
    secondHalf_zero secondHalf_one

variable (G) in
/-- The inversion `t ↦ 1 - t` of `S^ℝ`. -/
def lineInv : PointedEquivariantMap G (OnePoint (TrivialRep G 1)) (OnePoint (TrivialRep G 1)) ∞ ∞ :=
  lineMap ⟨σ, continuous_symm⟩ (notMem_of_ends (.inr symm_zero) (.inl symm_one))

variable (G) in
/-- The sum of the identity and the inversion of `S^ℝ`. -/
def lineFold :
    PointedEquivariantMap G (OnePoint (TrivialRep G 1)) (OnePoint (TrivialRep G 1)) ∞ ∞ :=
  lineMap foldPath (notMem_of_ends (.inl foldPath_zero) (.inl foldPath_one))

theorem lineFold_of_right (x : OnePoint (TrivialRep G 1)) (h : (linePinch G).right.1 x = ∞) :
    (lineFold G).1 x = (linePinch G).left.1 x := by
  obtain ⟨t, rfl⟩ := lineCoord_surjective x
  rw [linePinch, lineMap_lineCoord, lineCoord_eq_infty_iff] at h
  rw [linePinch, lineFold, lineMap_lineCoord, lineMap_lineCoord]
  rcases le_total (2 * (t : ℝ)) 1 with h1 | h1
  · refine congrArg (lineCoord G) (Subtype.ext ?_)
    rw [coe_foldPath, coe_firstHalf h1, min_eq_left (by linarith)]
  · rw [firstHalf_of_le h1, lineCoord_one, lineCoord_eq_infty_iff]
    have h2 : (foldPath t : ℝ) = 1 - secondHalf t := by
      rw [coe_foldPath, coe_secondHalf h1, min_eq_right (by linarith)]
      ring
    rcases h with h | h
    · exact .inr (Subtype.ext (by rw [h2, h]; simp))
    · exact .inl (Subtype.ext (by rw [h2, h]; simp))

theorem lineFold_of_left (x : OnePoint (TrivialRep G 1)) (h : (linePinch G).left.1 x = ∞) :
    (lineFold G).1 x = (lineInv G).1 ((linePinch G).right.1 x) := by
  obtain ⟨t, rfl⟩ := lineCoord_surjective x
  rw [linePinch, lineMap_lineCoord, lineCoord_eq_infty_iff] at h
  rw [linePinch, lineFold, lineInv, lineMap_lineCoord, lineMap_lineCoord, lineMap_lineCoord]
  rcases le_total (2 * (t : ℝ)) 1 with h1 | h1
  · rw [secondHalf_of_le h1]
    refine Eq.trans (lineCoord_eq_infty_iff.2 ?_) (lineCoord_eq_infty_iff.2 (.inr symm_zero)).symm
    have h2 : (foldPath t : ℝ) = firstHalf t := by
      rw [coe_foldPath, coe_firstHalf h1, min_eq_left (by linarith)]
    exact h.imp (fun h ↦ (Subtype.ext h2).trans h) fun h ↦ (Subtype.ext h2).trans h
  · refine congrArg (lineCoord G) (Subtype.ext ?_)
    change (foldPath t : ℝ) = 1 - secondHalf t
    rw [coe_foldPath, coe_secondHalf h1, min_eq_right (by linarith)]
    ring

theorem lineFold_homotopic (h : ∀ g : G, g • (∞ : OnePoint (TrivialRep G 1)) = ∞) :
    PointedEquivariantHomotopic (lineFold G) (.const ∞ h) := by
  have h1 : lineMap (G := G) (ContinuousMap.const I 0) (notMem_of_ends (.inl rfl) (.inl rfl)) =
      .const ∞ h := by
    refine Subtype.ext (EquivariantMap.ext fun x ↦ ?_)
    obtain ⟨t, rfl⟩ := lineCoord_surjective x
    exact (lineMap_lineCoord _ _ t).trans lineCoord_zero
  rw [← h1]
  exact lineMap_homotopic_of_eq foldPath_zero foldPath_one

end Line

/-! ### Extension of self-maps of `S^U` to `S^{U ⊕ V}` -/

section Extend

variable {G : Type*} [Group G] {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [FiniteDimensional ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [DistribMulAction G U] [DistribMulAction G V]
  [DistribMulAction G W] (φ : (U × V) ≃ₗ[ℝ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [DistribMulAction G V]
  [DistribMulAction G W] in
theorem sphereAdd_wedge (γ : PointedEquivariantMap G (OnePoint U) (OnePoint U) ∞ ∞) :
    ∀ p ∈ {p : OnePoint U × OnePoint V | p.1 = ∞ ∨ p.2 = ∞}, sphereAdd φ (γ.1 p.1, p.2) = ∞ :=
  fun _ hp ↦ (sphereAdd_eq_infty_iff φ _).2 (hp.imp (fun h ↦ (congrArg γ.1 h).trans γ.2) id)

/-- The self-map of `S^W`, `φ(u, v) ↦ φ(γ(u), v)`, of a self-map `γ` of `S^U` and an isomorphism
`φ : U ⊕ V ≅ W`. -/
def sphereExtend (γ : PointedEquivariantMap G (OnePoint U) (OnePoint U) ∞ ∞) :
    PointedEquivariantMap G (OnePoint W) (OnePoint W) ∞ ∞ :=
  ⟨⟨⟨(isCollapse_sphereAdd φ).desc fun p ↦ sphereAdd φ (γ.1 p.1, p.2),
      ((isCollapse_sphereAdd φ).continuous_desc (T := Unit)
        (f := fun _ p ↦ sphereAdd φ (γ.1 p.1, p.2)) (fun _ ↦ sphereAdd_wedge φ γ)
        ((continuous_sphereAdd φ).comp (((γ.1.continuous.comp continuous_fst).prodMk
          continuous_snd).comp continuous_snd))).comp
        (continuous_const.prodMk continuous_id : Continuous fun z ↦ ((), z))⟩,
      fun g w ↦ by
        obtain ⟨p, rfl⟩ := (isCollapse_sphereAdd φ).isQuotientMap.surjective w
        change (isCollapse_sphereAdd φ).desc (fun p ↦ sphereAdd φ (γ.1 p.1, p.2))
          (g • sphereAdd φ p) = g • (isCollapse_sphereAdd φ).desc
            (fun p ↦ sphereAdd φ (γ.1 p.1, p.2)) (sphereAdd φ p)
        rw [← sphereAdd_smul φ hφ, IsCollapse.desc_apply _ (sphereAdd_wedge φ γ),
          IsCollapse.desc_apply _ (sphereAdd_wedge φ γ), ← sphereAdd_smul φ hφ]
        exact congrArg (fun u ↦ sphereAdd φ (u, g • p.2)) (γ.1.map_smul g p.1)⟩,
    (isCollapse_sphereAdd φ).desc_base (sphereAdd_wedge φ γ) ⟨(∞, ∞), .inl rfl⟩⟩

theorem sphereExtend_sphereAdd (γ : PointedEquivariantMap G (OnePoint U) (OnePoint U) ∞ ∞)
    (p : OnePoint U × OnePoint V) :
    (sphereExtend φ hφ γ).1 (sphereAdd φ p) = sphereAdd φ (γ.1 p.1, p.2) :=
  (isCollapse_sphereAdd φ).desc_apply (sphereAdd_wedge φ γ) p

theorem sphereExtend_coe (γ : PointedEquivariantMap G (OnePoint U) (OnePoint U) ∞ ∞) (u : U)
    (v : V) : (sphereExtend φ hφ γ).1 (φ (u, v) : OnePoint W) =
      sphereAdd φ (γ.1 (u : OnePoint U), (v : OnePoint V)) :=
  sphereExtend_sphereAdd φ hφ γ ((u : OnePoint U), (v : OnePoint V))

omit [DistribMulAction G U] [DistribMulAction G V] in
theorem sphereExtend_ext {f f' : PointedEquivariantMap G (OnePoint W) (OnePoint W) ∞ ∞}
    (h : ∀ p : OnePoint U × OnePoint V, f.1 (sphereAdd φ p) = f'.1 (sphereAdd φ p)) : f = f' := by
  refine Subtype.ext (EquivariantMap.ext fun w ↦ ?_)
  obtain ⟨p, rfl⟩ := (isCollapse_sphereAdd φ).isQuotientMap.surjective w
  exact h p

theorem sphereExtend_id : sphereExtend φ hφ (.id G ∞) = .id G ∞ :=
  sphereExtend_ext φ fun p ↦ sphereExtend_sphereAdd φ hφ _ p

theorem sphereExtend_const (h : ∀ g : G, g • (∞ : OnePoint U) = ∞)
    (h' : ∀ g : G, g • (∞ : OnePoint W) = ∞) :
    sphereExtend φ hφ (.const ∞ h) = .const ∞ h' :=
  sphereExtend_ext φ fun p ↦ sphereExtend_sphereAdd φ hφ _ p

theorem sphereExtend_homotopic {γ γ' : PointedEquivariantMap G (OnePoint U) (OnePoint U) ∞ ∞}
    (h : PointedEquivariantHomotopic γ γ') :
    PointedEquivariantHomotopic (sphereExtend φ hφ γ) (sphereExtend φ hφ γ') := by
  obtain ⟨K, hK⟩ := h
  have hw : ∀ t, ∀ p ∈ {p : OnePoint U × OnePoint V | p.1 = ∞ ∨ p.2 = ∞},
      sphereAdd φ (K (t, p.1), p.2) = ∞ := fun t p hp ↦ (sphereAdd_eq_infty_iff φ _).2
    (hp.imp (fun h ↦ (congrArg (fun u ↦ K (t, u)) h).trans (hK t)) id)
  refine ⟨{
    toFun := fun q ↦ (isCollapse_sphereAdd φ).desc
      (fun p ↦ sphereAdd φ (K (q.1, p.1), p.2)) q.2
    continuous_toFun := (isCollapse_sphereAdd φ).continuous_desc hw
      ((continuous_sphereAdd φ).comp ((K.continuous.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)))
    map_zero_left := fun w ↦ congrArg (fun f ↦ (isCollapse_sphereAdd φ).desc f w)
      (funext fun p ↦ congrArg (fun u ↦ sphereAdd φ (u, p.2)) (K.apply_zero p.1))
    map_one_left := fun w ↦ congrArg (fun f ↦ (isCollapse_sphereAdd φ).desc f w)
      (funext fun p ↦ congrArg (fun u ↦ sphereAdd φ (u, p.2)) (K.apply_one p.1))
    prop' := fun t g w ↦ ?_ }, fun t ↦
      (isCollapse_sphereAdd φ).desc_base (hw t) ⟨(∞, ∞), .inl rfl⟩⟩
  obtain ⟨p, rfl⟩ := (isCollapse_sphereAdd φ).isQuotientMap.surjective w
  change (isCollapse_sphereAdd φ).desc (fun p ↦ sphereAdd φ (K (t, p.1), p.2))
    (g • sphereAdd φ p) = g • (isCollapse_sphereAdd φ).desc
      (fun p ↦ sphereAdd φ (K (t, p.1), p.2)) (sphereAdd φ p)
  rw [← sphereAdd_smul φ hφ, IsCollapse.desc_apply _ (hw t), IsCollapse.desc_apply _ (hw t),
    ← sphereAdd_smul φ hφ]
  exact congrArg (fun u ↦ sphereAdd φ (u, g • p.2)) (K.map_smul t g p.1)

/-- The pinch of `S^W` in the direction of the summand `U`, for an isomorphism `U ⊕ V ≅ W`. -/
def Pinch.extend (P : Pinch G (∞ : OnePoint U)) : Pinch G (∞ : OnePoint W) where
  left := sphereExtend φ hφ P.left
  right := sphereExtend φ hφ P.right
  disj w := by
    obtain ⟨p, rfl⟩ := (isCollapse_sphereAdd φ).isQuotientMap.surjective w
    rw [sphereExtend_sphereAdd, sphereExtend_sphereAdd, sphereAdd_eq_infty_iff,
      sphereAdd_eq_infty_iff]
    exact (P.disj p.1).imp .inl .inl

end Extend

/-! ### Two commuting pinches -/

section Double

variable {G : Type*} [Group G] {L W : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [FiniteDimensional ℝ L] [NormedAddCommGroup W] [NormedSpace ℝ W] [DistribMulAction G L]
  [DistribMulAction G W]

/-- The exchange of the first two summands of `ℝ ⊕ ℝ ⊕ L`. -/
def swapLines (φ : (TrivialRep G 1 × (TrivialRep G 1 × L)) ≃ₗ[ℝ] W) :
    (TrivialRep G 1 × (TrivialRep G 1 × L)) ≃ₗ[ℝ] W :=
  (LinearEquiv.prodAssoc ℝ _ _ L).symm.trans
    (((LinearEquiv.prodComm ℝ (TrivialRep G 1) (TrivialRep G 1)).prodCongr
      (LinearEquiv.refl ℝ L)).trans ((LinearEquiv.prodAssoc ℝ _ _ L).trans φ))

variable (φ : (TrivialRep G 1 × (TrivialRep G 1 × L)) ≃ₗ[ℝ] W)

omit [Group G] [FiniteDimensional ℝ L] [DistribMulAction G L] [DistribMulAction G W] in
theorem swapLines_apply (r s : TrivialRep G 1) (l : L) :
    swapLines φ (s, (r, l)) = φ (r, (s, l)) := rfl

variable (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)

include hφ in
omit [FiniteDimensional ℝ L] in
theorem swapLines_smul (g : G) (p) : swapLines φ (g • p) = g • swapLines φ p :=
  hφ g (p.2.1, (p.1, p.2.2))

theorem sphereExtend_comm
    (γ δ : PointedEquivariantMap G (OnePoint (TrivialRep G 1)) (OnePoint (TrivialRep G 1)) ∞ ∞)
    (w : OnePoint W) :
    (sphereExtend φ hφ γ).1 ((sphereExtend (swapLines φ) (swapLines_smul φ hφ) δ).1 w) =
      (sphereExtend (swapLines φ) (swapLines_smul φ hφ) δ).1 ((sphereExtend φ hφ γ).1 w) := by
  cases w with
  | infty => rw [(sphereExtend φ hφ γ).2, (sphereExtend _ (swapLines_smul φ hφ) δ).2,
      (sphereExtend φ hφ γ).2]
  | coe w =>
    obtain ⟨⟨r, s, l⟩, rfl⟩ := φ.surjective w
    have h1 : (sphereExtend (swapLines φ) (swapLines_smul φ hφ) δ).1 (φ (r, (s, l)) : OnePoint W) =
        sphereAdd (swapLines φ) (δ.1 (s : OnePoint (TrivialRep G 1)),
          ((r, l) : TrivialRep G 1 × L)) :=
      sphereExtend_coe (swapLines φ) (swapLines_smul φ hφ) δ s (r, l)
    rw [h1, sphereExtend_coe]
    -- Both sides depend only on the points `γ(r)` and `δ(s)`.
    have hδ : ∀ s' : OnePoint (TrivialRep G 1),
        (sphereExtend φ hφ γ).1 (sphereAdd (swapLines φ) (s', ((r, l) : TrivialRep G 1 × L))) =
          s'.elim ∞ fun s' ↦ sphereAdd φ (γ.1 (r : OnePoint (TrivialRep G 1)),
            ((s', l) : TrivialRep G 1 × L)) := fun s' ↦ by
      cases s' with
      | infty => exact (sphereExtend φ hφ γ).2
      | coe s' => exact sphereExtend_coe φ hφ γ r (s', l)
    have hγ : ∀ r' : OnePoint (TrivialRep G 1),
        (sphereExtend (swapLines φ) (swapLines_smul φ hφ) δ).1
            (sphereAdd φ (r', ((s, l) : TrivialRep G 1 × L))) =
          r'.elim ∞ fun r' ↦ sphereAdd (swapLines φ) (δ.1 (s : OnePoint (TrivialRep G 1)),
            ((r', l) : TrivialRep G 1 × L)) := fun r' ↦ by
      cases r' with
      | infty => exact (sphereExtend _ (swapLines_smul φ hφ) δ).2
      | coe r' => exact sphereExtend_coe (swapLines φ) (swapLines_smul φ hφ) δ s (r', l)
    rw [hδ, hγ]
    generalize γ.1 (r : OnePoint (TrivialRep G 1)) = r'
    generalize δ.1 (s : OnePoint (TrivialRep G 1)) = s'
    cases r' <;> cases s' <;> rfl

/-- **The double pinch of `S^W`** for a representation `W ≅ ℝ ⊕ ℝ ⊕ L` with trivial action on the
first two summands: the two pinches are the sums of loops in the first and the second
coordinate. -/
def sphereDoublePinch : DoublePinch G (∞ : OnePoint W) where
  fst := (linePinch G).extend φ hφ
  snd := (linePinch G).extend (swapLines φ) (swapLines_smul φ hφ)
  fst_left := by
    rw [← sphereExtend_id φ hφ]
    exact sphereExtend_homotopic φ hφ linePinch_left
  fst_right := by
    rw [← sphereExtend_id φ hφ]
    exact sphereExtend_homotopic φ hφ linePinch_right
  snd_left := by
    rw [← sphereExtend_id (swapLines φ) (swapLines_smul φ hφ)]
    exact sphereExtend_homotopic _ _ linePinch_left
  snd_right := by
    rw [← sphereExtend_id (swapLines φ) (swapLines_smul φ hφ)]
    exact sphereExtend_homotopic _ _ linePinch_right
  left_left := sphereExtend_comm φ hφ _ _
  left_right := sphereExtend_comm φ hφ _ _
  right_left := sphereExtend_comm φ hφ _ _
  right_right := sphereExtend_comm φ hφ _ _
  inv := sphereExtend φ hφ (lineInv G)
  fold := sphereExtend φ hφ (lineFold G)
  fold_of_right w h := by
    obtain ⟨p, rfl⟩ := (isCollapse_sphereAdd φ).isQuotientMap.surjective w
    rw [Pinch.extend, sphereExtend_sphereAdd, sphereAdd_eq_infty_iff] at h
    rw [Pinch.extend, sphereExtend_sphereAdd, sphereExtend_sphereAdd]
    rcases h with h | h
    · exact congrArg (fun u ↦ sphereAdd φ (u, p.2)) (lineFold_of_right p.1 h)
    · obtain ⟨u, v⟩ := p
      obtain rfl : v = ∞ := h
      rw [sphereAdd_infty_right, sphereAdd_infty_right]
  fold_of_left w h := by
    obtain ⟨p, rfl⟩ := (isCollapse_sphereAdd φ).isQuotientMap.surjective w
    rw [Pinch.extend, sphereExtend_sphereAdd, sphereAdd_eq_infty_iff] at h
    rw [Pinch.extend, sphereExtend_sphereAdd, sphereExtend_sphereAdd, sphereExtend_sphereAdd]
    rcases h with h | h
    · exact congrArg (fun u ↦ sphereAdd φ (u, p.2)) (lineFold_of_left p.1 h)
    · obtain ⟨u, v⟩ := p
      obtain rfl : v = ∞ := h
      rw [sphereAdd_infty_right, sphereAdd_infty_right]
  fold_homotopic hs₀ := by
    rw [← sphereExtend_const φ hφ (fun _ ↦ rfl) hs₀]
    exact sphereExtend_homotopic φ hφ (lineFold_homotopic fun _ ↦ rfl)

variable {X B : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  [TopologicalSpace B] [MulAction G B] {b₀ : B}

/-- **The abelian group `[S^W ∧ X, B]⁰_G`** for a representation `W ≅ ℝ ⊕ ℝ ⊕ L` with trivial action
on the first two summands (T. tom Dieck, *Transformation Groups*, p. 140). -/
abbrev repAddCommGroup (hx₀ : ∀ g : G, g • x₀ = x₀) (hb₀ : ∀ g : G, g • b₀ = b₀) :
    AddCommGroup (PointedEquivariantHomotopyClasses G (RepSuspension G W hx₀) B Smash.base b₀) :=
  (sphereDoublePinch φ hφ).addCommGroup OnePoint.isClosed_infty onePoint_smul_infty hx₀ hb₀

end Double

end TopComb
