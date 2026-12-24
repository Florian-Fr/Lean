module

public import TopComb.EuclideanTelescopes.OpenCells

/-!
# Spaces with a gauge: closed disks

A *gauge* on a space `X` is a continuous function `b : X → [0, ∞)` with compact sublevel sets,
together with a continuous flow `(φ_s)` on `X` with `b(φ_s x) = e^s b(x)` (`TopComb.Gauge`). An
example is the norm of `ℝᵏ`, with `φ_s(v) = e^s v`, and gauges `a` on `W` and `b` on `X` have the
sum `a + b` on `W × X`.

* `TopComb.Gauge.sublevelHomeomorph`: `{b < r}` is homeomorphic to `X`.
* `TopComb.Gauge.nonempty_homeomorph_sphere`: if `X ≅ ℝⁿ` and `b` has a zero, then the *double*
  `{(x, t) ∈ X × ℝ | b(x) + |t| = 1}` is homeomorphic to `Sⁿ`, since it is the union of the open
  cells `t > -1` and `t < 1`.
* `TopComb.Gauge.nonempty_homeomorph_closedBall_of_sphere`: if `X ≅ ℝⁿ`, `{b = 1} ≅ Sⁿ⁻¹` and `b`
  has a zero, then `{b ≤ 1} ≅ Dⁿ`.
* `TopComb.Gauge.nonempty_homeomorph_closedBall`: hence `{(x, t) | b(x) + |t| ≤ 1} ≅ Dⁿ⁺¹` if
  `X ≅ ℝⁿ` and `b` has a zero.

This is used for Theorem I.8.1 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 58. It takes the place of the theorem of J. H. C. Whitehead on regular
neighborhoods of collapsible complexes.
-/

@[expose] public section

noncomputable section

open Set Metric Topology Filter Module

namespace TopComb

/-- **A gauge** on a space `X`: a continuous flow `(φ_s)` and a continuous function `b ≥ 0` with
compact sublevel sets and `b(φ_s x) = e^s b(x)`. -/
structure Gauge (X : Type*) [TopologicalSpace X] where
  /-- The flow `φ_s(x)`. -/
  flow : ℝ → X → X
  /-- The function `b`. -/
  toFun : X → ℝ
  continuous_flow : Continuous fun p : ℝ × X => flow p.1 p.2
  flow_zero (x) : flow 0 x = x
  flow_add (s t x) : flow (s + t) x = flow s (flow t x)
  continuous_toFun : Continuous toFun
  nonneg (x) : 0 ≤ toFun x
  apply_flow (s x) : toFun (flow s x) = Real.exp s * toFun x
  isCompact_le (c : ℝ) : IsCompact {x | toFun x ≤ c}

namespace Gauge

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

instance : CoeFun (Gauge X) fun _ => X → ℝ := ⟨toFun⟩

/-- The norm of a finite-dimensional vector space is a gauge. -/
def norm (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    Gauge F where
  flow s v := Real.exp s • v
  toFun v := ‖v‖
  continuous_flow := by fun_prop
  flow_zero v := by rw [Real.exp_zero, one_smul]
  flow_add s t v := by rw [Real.exp_add, mul_smul]
  continuous_toFun := continuous_norm
  nonneg := norm_nonneg
  apply_flow s v := by rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
  isCompact_le c := by
    have := FiniteDimensional.proper_real F
    convert isCompact_closedBall (0 : F) c using 1
    ext v
    simp

/-- The sum of two gauges, on the product. -/
def prod (a : Gauge X) (b : Gauge Y) : Gauge (X × Y) where
  flow s p := (a.flow s p.1, b.flow s p.2)
  toFun p := a p.1 + b p.2
  continuous_flow :=
    (a.continuous_flow.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (b.continuous_flow.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  flow_zero p := by rw [a.flow_zero, b.flow_zero]
  flow_add s t p := by rw [a.flow_add, b.flow_add]
  continuous_toFun :=
    (a.continuous_toFun.comp continuous_fst).add (b.continuous_toFun.comp continuous_snd)
  nonneg p := add_nonneg (a.nonneg _) (b.nonneg _)
  apply_flow s p := by rw [a.apply_flow, b.apply_flow, mul_add]
  isCompact_le c := by
    refine ((a.isCompact_le c).prod (b.isCompact_le c)).of_isClosed_subset
      (isClosed_le ((a.continuous_toFun.comp continuous_fst).add
        (b.continuous_toFun.comp continuous_snd)) continuous_const) fun p hp => ⟨?_, ?_⟩
    · exact (le_add_of_nonneg_right (b.nonneg _)).trans hp
    · exact (le_add_of_nonneg_left (a.nonneg _)).trans hp

variable (b : Gauge X)

theorem flow_neg_flow (s : ℝ) (x : X) : b.flow (-s) (b.flow s x) = x := by
  rw [← b.flow_add, neg_add_cancel, b.flow_zero]

theorem flow_flow_neg (s : ℝ) (x : X) : b.flow s (b.flow (-s) x) = x := by
  rw [← b.flow_add, add_neg_cancel, b.flow_zero]

theorem apply_flow_log {l : ℝ} (hl : 0 < l) (x : X) : b (b.flow (Real.log l) x) = l * b x := by
  rw [b.apply_flow, Real.exp_log hl]

theorem apply_flow_neg_log {l : ℝ} (hl : 0 < l) (x : X) :
    b (b.flow (-Real.log l) x) = l⁻¹ * b x := by
  rw [← Real.log_inv, b.apply_flow_log (inv_pos.2 hl)]

/-- The flow with a variable time. -/
theorem continuous_flow_comp {Z : Type*} [TopologicalSpace Z] {s : Z → ℝ} {f : Z → X}
    (hs : Continuous s) (hf : Continuous f) : Continuous fun z => b.flow (s z) (f z) :=
  b.continuous_flow.comp (hs.prodMk hf)

/-- **The open sublevel sets are homeomorphic to the whole space**, through
`x ↦ φ_{-log(1 - b(x)/r)}(x)`. -/
def sublevelHomeomorph {r : ℝ} (hr : 0 < r) : {x | b x < r} ≃ₜ X :=
  have h1 (x : {x | b x < r}) : 0 < 1 - b x.1 / r := sub_pos.2 ((div_lt_one hr).2 x.2)
  have h2 (x : X) : 0 < 1 + b x / r := by have := div_nonneg (b.nonneg x) hr.le; linarith
  { toFun := fun x => b.flow (-Real.log (1 - b x.1 / r)) x
    invFun := fun x => ⟨b.flow (-Real.log (1 + b x / r)) x, by
      have h3 := h2 x
      rw [mem_ofPred_eq, b.apply_flow_neg_log h3, inv_mul_lt_iff₀ h3, add_mul, one_mul,
        div_mul_cancel₀ _ hr.ne']
      linarith⟩
    left_inv := fun x => Subtype.ext (by
      have h3 := h1 x
      have h4 : 1 + b (b.flow (-Real.log (1 - b x.1 / r)) x) / r = (1 - b x.1 / r)⁻¹ := by
        rw [b.apply_flow_neg_log h3, mul_div_assoc]
        have h5 := h3.ne'
        generalize b x.1 / r = c at h5 ⊢
        field_simp
        ring
      change b.flow (-Real.log (1 + b (b.flow (-Real.log (1 - b x.1 / r)) x) / r)) _ = _
      rw [h4, Real.log_inv, ← b.flow_add]
      simp [b.flow_zero])
    right_inv := fun x => by
      have h3 := h2 x
      have h4 : 1 - b (b.flow (-Real.log (1 + b x / r)) x) / r = (1 + b x / r)⁻¹ := by
        rw [b.apply_flow_neg_log h3, mul_div_assoc]
        have h5 := h3.ne'
        generalize b x / r = c at h5 ⊢
        field_simp
        ring
      change b.flow (-Real.log (1 - b (b.flow (-Real.log (1 + b x / r)) x) / r)) _ = _
      rw [h4, Real.log_inv, ← b.flow_add]
      simp [b.flow_zero]
    continuous_toFun := by
      have h3 : Continuous fun x : {x | b x < r} => 1 - b x.1 / r :=
        continuous_const.sub ((b.continuous_toFun.comp continuous_subtype_val).div_const r)
      exact b.continuous_flow_comp (h3.log fun x => (h1 x).ne').neg continuous_subtype_val
    continuous_invFun := by
      have h3 : Continuous fun x : X => 1 + b x / r :=
        continuous_const.add (b.continuous_toFun.div_const r)
      exact (b.continuous_flow_comp (h3.log fun x => (h2 x).ne').neg continuous_id).subtype_mk _ }

/-! ### The double -/

/-- The double `{(x, t) | b(x) + |t| = 1}`. -/
def double : Set (X × ℝ) := {p | b p.1 + |p.2| = 1}

theorem abs_param {β : ℝ} (hβ : 0 ≤ β) :
    2 / ((1 + β) * max 1 β) * β + |(1 - β) / (1 + β)| = 1 := by
  have h1 : 0 < 1 + β := by linarith
  rw [abs_div, abs_of_pos h1]
  rcases le_total β 1 with h | h
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]
    field_simp
    ring
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]
    have : β ≠ 0 := by linarith
    field_simp
    ring

theorem param_pos {β : ℝ} (hβ : 0 ≤ β) : 0 < 2 / ((1 + β) * max 1 β) := by
  have : 0 < max 1 β := lt_max_of_lt_left one_pos
  positivity

/-- **The upper cell of the double**: `X` is homeomorphic to the part `t > -1`. -/
def upperCell : X ≃ₜ {p : b.double | -1 < p.1.2} :=
  have hc (x : X) : 0 < 2 / ((1 + b x) * max 1 (b x)) := param_pos (b.nonneg x)
  have hβ (p : {p : b.double | -1 < p.1.2}) : 0 ≤ (1 - p.1.1.2) / (1 + p.1.1.2) := by
    have h1 : b p.1.1.1 + |p.1.1.2| = 1 := p.1.2
    have h2 : -1 < p.1.1.2 := p.2
    exact div_nonneg (by linarith [b.nonneg p.1.1.1, le_abs_self p.1.1.2]) (by linarith)
  have hval (p : {p : b.double | -1 < p.1.2}) :
      b (b.flow (-Real.log (2 / ((1 + (1 - p.1.1.2) / (1 + p.1.1.2)) *
        max 1 ((1 - p.1.1.2) / (1 + p.1.1.2))))) p.1.1.1) = (1 - p.1.1.2) / (1 + p.1.1.2) := by
    have h1 : b p.1.1.1 + |p.1.1.2| = 1 := p.1.2
    have h2 : 0 < 1 + p.1.1.2 := by linarith [show -1 < p.1.1.2 from p.2]
    have h3 := abs_param (hβ p)
    have h4 : (1 - (1 - p.1.1.2) / (1 + p.1.1.2)) / (1 + (1 - p.1.1.2) / (1 + p.1.1.2)) =
        p.1.1.2 := by
      field_simp
      ring
    rw [h4] at h3
    rw [b.apply_flow_neg_log (param_pos (hβ p)), inv_mul_eq_iff_eq_mul₀ (param_pos (hβ p)).ne']
    linarith
  { toFun := fun x => ⟨⟨(b.flow (Real.log (2 / ((1 + b x) * max 1 (b x)))) x,
        (1 - b x) / (1 + b x)), by
          change b (b.flow _ x) + _ = 1
          rw [b.apply_flow_log (hc x)]
          exact abs_param (b.nonneg x)⟩, by
        change -1 < (1 - b x) / (1 + b x)
        have := b.nonneg x
        rw [lt_div_iff₀ (by linarith)]
        linarith⟩
    invFun := fun p => b.flow (-Real.log (2 / ((1 + (1 - p.1.1.2) / (1 + p.1.1.2)) *
        max 1 ((1 - p.1.1.2) / (1 + p.1.1.2))))) p.1.1.1
    left_inv := fun x => by
      have h1 : 0 < 1 + b x := by linarith [b.nonneg x]
      have h2 : (1 - (1 - b x) / (1 + b x)) / (1 + (1 - b x) / (1 + b x)) = b x := by
        field_simp
        ring
      simp only [h2]
      exact b.flow_neg_flow _ _
    right_inv := fun p => by
      have h2 : 0 < 1 + p.1.1.2 := by linarith [show -1 < p.1.1.2 from p.2]
      refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
      · simp only [hval]
        exact b.flow_flow_neg _ _
      · simp only [hval]
        field_simp
        ring
    continuous_toFun := by
      have h1 := b.continuous_toFun
      have h2 (x : X) : 1 + b x ≠ 0 := by linarith [b.nonneg x]
      have h3 : Continuous fun x => 2 / ((1 + b x) * max 1 (b x)) :=
        continuous_const.div ((continuous_const.add h1).mul (continuous_const.max h1)) fun x =>
          mul_ne_zero (h2 x) (lt_max_of_lt_left one_pos).ne'
      refine ((Continuous.prodMk ?_ ?_).subtype_mk _).subtype_mk _
      · exact b.continuous_flow_comp (h3.log fun x => (hc x).ne') continuous_id
      · exact (continuous_const.sub h1).div (continuous_const.add h1) h2
    continuous_invFun := by
      have h1 : Continuous fun p : {p : b.double | -1 < p.1.2} => p.1.1.2 :=
        continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
      have h2 (p : {p : b.double | -1 < p.1.2}) : 1 + p.1.1.2 ≠ 0 := by
        linarith [show -1 < p.1.1.2 from p.2]
      have h3 : Continuous fun p : {p : b.double | -1 < p.1.2} =>
          (1 - p.1.1.2) / (1 + p.1.1.2) :=
        (continuous_const.sub h1).div (continuous_const.add h1) h2
      have h4 : Continuous fun p : {p : b.double | -1 < p.1.2} =>
          2 / ((1 + (1 - p.1.1.2) / (1 + p.1.1.2)) * max 1 ((1 - p.1.1.2) / (1 + p.1.1.2))) :=
        continuous_const.div ((continuous_const.add h3).mul (continuous_const.max h3)) fun p =>
          mul_ne_zero (by linarith [hβ p]) (lt_max_of_lt_left one_pos).ne'
      exact b.continuous_flow_comp (h4.log fun p => (param_pos (hβ p)).ne').neg
        (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) }

theorem isOpenEmbedding_upperCell : IsOpenEmbedding fun x => (b.upperCell x).1 :=
  (IsOpen.isOpenEmbedding_subtypeVal (isOpen_lt continuous_const
    (continuous_snd.comp continuous_subtype_val))).comp b.upperCell.isOpenEmbedding

theorem range_upperCell : range (fun x => (b.upperCell x).1) = {p : b.double | -1 < p.1.2} := by
  change range (Subtype.val ∘ b.upperCell) = _
  rw [range_comp, b.upperCell.surjective.range_eq, image_univ, Subtype.range_coe]

/-- The reflection `t ↦ -t` of the double. -/
def reflect : b.double ≃ₜ b.double where
  toFun p := ⟨(p.1.1, -p.1.2), (congrArg (b p.1.1 + ·) (abs_neg p.1.2)).trans p.2⟩
  invFun p := ⟨(p.1.1, -p.1.2), (congrArg (b p.1.1 + ·) (abs_neg p.1.2)).trans p.2⟩
  left_inv _ := Subtype.ext (Prod.ext rfl (neg_neg _))
  right_inv _ := Subtype.ext (Prod.ext rfl (neg_neg _))
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_snd.comp continuous_subtype_val).neg).subtype_mk _
  continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_snd.comp continuous_subtype_val).neg).subtype_mk _

theorem compactSpace_double : CompactSpace b.double := by
  refine isCompact_iff_compactSpace.1 (((b.prod (norm ℝ)).isCompact_le 1).of_isClosed_subset
    (isClosed_eq ((b.continuous_toFun.comp continuous_fst).add continuous_snd.abs)
      continuous_const) fun p hp => (show b p.1 + ‖p.2‖ ≤ 1 from le_of_eq hp))

/-- **The double of a cell is a sphere**: if `X ≅ ℝⁿ` and the gauge `b` has a zero, then
`{(x, t) | b(x) + |t| = 1}` is homeomorphic to `Sⁿ`. -/
theorem nonempty_homeomorph_sphere {n : ℕ} (e : X ≃ₜ EuclideanSpace ℝ (Fin n)) {q : X}
    (hq : b q = 0) :
    Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ b.double) := by
  have := e.isEmbedding.t2Space
  have := b.compactSpace_double
  have h1 := b.isOpenEmbedding_upperCell.comp e.symm.isOpenEmbedding
  have h2 := b.reflect.isOpenEmbedding.comp h1
  have hr1 : range ((fun x => (b.upperCell x).1) ∘ e.symm) = {p : b.double | -1 < p.1.2} := by
    rw [e.symm.surjective.range_comp, b.range_upperCell]
  have hr2 : range (b.reflect ∘ (fun x => (b.upperCell x).1) ∘ e.symm) =
      {p : b.double | p.1.2 < 1} := by
    rw [range_comp, hr1]
    ext p
    constructor
    · rintro ⟨p, hp, rfl⟩
      change -p.1.2 < 1
      linarith [show -1 < p.1.2 from hp]
    · intro hp
      refine ⟨b.reflect p, ?_, b.reflect.left_inv p⟩
      change -1 < -p.1.2
      linarith [show p.1.2 < 1 from hp]
  refine nonempty_homeomorph_sphere_of_two_cells h1 h2 ?_ ?_ finrank_euclideanSpace_fin
  · rw [hr1, hr2]
    refine eq_univ_of_forall fun p => ?_
    rcases lt_or_ge (p.1.2) 1 with h | h
    · exact Or.inr h
    · exact Or.inl (show -1 < p.1.2 by linarith)
  · rw [hr2]
    intro h
    have h3 : (⟨(q, 1), by change b q + |1| = 1; rw [hq, abs_one, zero_add]⟩ : b.double) ∈
        {p : b.double | p.1.2 < 1} := h ▸ mem_univ _
    exact lt_irrefl (1 : ℝ) h3

/-! ### Closed disks -/

/-- The collar `{b = 1} × (0, 1] → {b ≤ 1}`, `(z, l) ↦ φ_{log l}(z)`. -/
def collar (p : {x | b x = 1} × Ioc (0 : ℝ) 1) : {x | b x ≤ 1} :=
  ⟨b.flow (Real.log p.2) p.1, by
    rw [mem_ofPred_eq, b.apply_flow_log p.2.2.1, show b p.1.1 = 1 from p.1.2, mul_one]
    exact p.2.2.2⟩

theorem apply_collar (p : {x | b x = 1} × Ioc (0 : ℝ) 1) : b (b.collar p) = p.2 := by
  change b (b.flow _ _) = _
  rw [b.apply_flow_log p.2.2.1, show b p.1.1 = 1 from p.1.2, mul_one]

/-- The collar is a homeomorphism onto the part `b > 0` of `{b ≤ 1}`. -/
def collarHomeomorph : {x | b x = 1} × Ioc (0 : ℝ) 1 ≃ₜ {x : {x | b x ≤ 1} | 0 < b x.1} where
  toFun p := ⟨b.collar p, by rw [mem_ofPred_eq, b.apply_collar]; exact p.2.2.1⟩
  invFun x := (⟨b.flow (-Real.log (b x.1.1)) x.1.1, by
    rw [mem_ofPred_eq, b.apply_flow_neg_log x.2, inv_mul_cancel₀ (ne_of_gt x.2)]⟩,
    ⟨b x.1.1, x.2, x.1.2⟩)
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (b.apply_collar p))
    change b.flow (-Real.log (b (b.collar p))) (b.collar p) = _
    rw [b.apply_collar]
    exact b.flow_neg_flow _ _
  right_inv x := Subtype.ext (Subtype.ext (b.flow_flow_neg _ _))
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (b.continuous_flow_comp ?_ ?_) _) _
    · exact (continuous_subtype_val.comp continuous_snd).log fun p => ne_of_gt p.2.2.1
    · exact continuous_subtype_val.comp continuous_fst
  continuous_invFun := by
    have h1 : Continuous fun x : {x : {x | b x ≤ 1} | 0 < b x.1} => x.1.1 :=
      continuous_subtype_val.comp continuous_subtype_val
    have h2 := b.continuous_toFun.comp h1
    exact ((b.continuous_flow_comp (h2.log fun x => ne_of_gt x.2).neg h1).subtype_mk _).prodMk
      (h2.subtype_mk _)

theorem isOpenEmbedding_collar : IsOpenEmbedding b.collar :=
  (IsOpen.isOpenEmbedding_subtypeVal (isOpen_lt continuous_const
    (b.continuous_toFun.comp continuous_subtype_val))).comp b.collarHomeomorph.isOpenEmbedding

theorem range_collar : range b.collar = {x | 0 < b x.1} := by
  change range (Subtype.val ∘ b.collarHomeomorph) = _
  rw [range_comp, b.collarHomeomorph.surjective.range_eq, image_univ, Subtype.range_coe]

/-- An open cell in `{b ≤ 1}` around a zero `q` of `b`, with image `{b < r}`. -/
theorem exists_cell {E : Type*} [NormedAddCommGroup E] (e : X ≃ₜ E) {q : X} (hq : b q = 0)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ φ : E → {x | b x ≤ 1}, IsOpenEmbedding φ ∧ (φ 0 : X) = q ∧ range φ = {x | b x.1 < r} := by
  let ψ : E ≃ₜ {x | b x < r} :=
    ((Homeomorph.addRight (e q)).trans e.symm).trans (b.sublevelHomeomorph hr).symm
  have h1 : IsOpenEmbedding fun v => (ψ v : X) :=
    (IsOpen.isOpenEmbedding_subtypeVal (isOpen_lt b.continuous_toFun continuous_const)).comp
      ψ.isOpenEmbedding
  have h2 (v : E) : b (ψ v) ≤ 1 := (show b (ψ v) < r from (ψ v).2).le.trans hr1
  have h3 : range (fun v => (⟨ψ v, h2 v⟩ : {x | b x ≤ 1})) = {x | b x.1 < r} := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact (ψ v).2
    · intro hx
      exact ⟨ψ.symm ⟨x, hx⟩, Subtype.ext (by simp)⟩
  refine ⟨fun v => ⟨ψ v, h2 v⟩, ⟨h1.isEmbedding.codRestrict _ h2, ?_⟩, ?_, h3⟩
  · rw [h3]
    exact isOpen_lt (b.continuous_toFun.comp continuous_subtype_val) continuous_const
  · change b.flow (-Real.log (1 + b (e.symm (0 + e q)) / r)) (e.symm (0 + e q)) = q
    rw [zero_add, e.symm_apply_apply, hq, zero_div, add_zero, Real.log_one, neg_zero, b.flow_zero]

/-- A homeomorphism of `{b ≤ 1}` which fixes `q` and the points with `b ≥ r`, and which moves the
zeros of `b` away from a given closed set not containing `q`. -/
theorem exists_homeomorph_avoiding [T2Space X] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (e : X ≃ₜ E) {q : {x | b x ≤ 1}} (hq : b q.1 = 0)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {C : Set {x | b x ≤ 1}} (hC : IsClosed C) (hqC : q ∉ C) :
    ∃ Θ : {x | b x ≤ 1} ≃ₜ {x | b x ≤ 1}, Θ q = q ∧ (∀ x, r ≤ b x.1 → Θ x = x) ∧
      ∀ x, b x.1 = 0 → Θ x ∉ C := by
  obtain ⟨φ, hφ, hφ0, hφr⟩ := b.exists_cell e hq hr hr1
  have hφ0' : φ 0 = q := Subtype.ext hφ0
  have := FiniteDimensional.proper_real E
  have : CompactSpace {x | b x ≤ 1} := isCompact_iff_compactSpace.1 (b.isCompact_le 1)
  -- a ball which is mapped to the complement of `C`
  obtain ⟨ε, hε, hεC⟩ : ∃ ε > 0, ∀ v : E, ‖v‖ < ε → φ v ∉ C := by
    have h1 : φ ⁻¹' Cᶜ ∈ 𝓝 (0 : E) :=
      hφ.continuous.continuousAt.preimage_mem_nhds (hC.isOpen_compl.mem_nhds (hφ0' ▸ hqC))
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
    exact ⟨ε, hε, fun v hv => h2 (mem_ball_zero_iff.2 hv)⟩
  -- a ball which contains the zeros of `b`
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, ∀ v : E, b (φ v).1 = 0 → ‖v‖ ≤ r₀ := by
    have h1 : IsCompact {x : {x | b x ≤ 1} | b x.1 = 0} :=
      (isClosed_eq (b.continuous_toFun.comp continuous_subtype_val) continuous_const).isCompact
    have h2 : IsCompact (φ ⁻¹' {x | b x.1 = 0}) := hφ.isInducing.isCompact_preimage' h1 (by
      rw [hφr]
      exact fun x hx => (show b x.1 = 0 from hx).trans_lt hr)
    obtain ⟨r₀, h3⟩ := h2.isBounded.subset_closedBall 0
    exact ⟨r₀, fun v hv => mem_closedBall_zero_iff.1 (h3 hv)⟩
  obtain ⟨g, ⟨d, hd, hg1⟩, ⟨R, hg2⟩, hg3⟩ := exists_radial_squeeze_rel (E := E) hε r₀
  obtain ⟨Θ, hΘ1, hΘ2⟩ := exists_homeomorph_extend hφ g (isCompact_closedBall (0 : E) R)
    fun x hx => hg2 x (not_le.1 fun h => hx (mem_closedBall_zero_iff.2 h)).le
  refine ⟨Θ, ?_, fun x hx => hΘ2 x ?_, fun x hx => ?_⟩
  · rw [← hφ0', hΘ1, hg1 0 (by rw [norm_zero]; exact hd.le)]
  · rintro ⟨v, -, rfl⟩
    exact absurd (hφr ▸ mem_range_self v : φ v ∈ {x | b x.1 < r}) (not_lt.2 hx)
  · obtain ⟨v, rfl⟩ : x ∈ range φ := by
      rw [hφr]
      exact hx.trans_lt hr
    rw [hΘ1]
    exact hεC _ (hg3 v (hr₀ v hx))

/-- **Closed disks from cells with spherical boundary**: if `X ≅ ℝⁿ`, the set `{b = 1}` is
homeomorphic to the unit sphere of `ℝⁿ` and the gauge `b` has a zero, then `{b ≤ 1}` is homeomorphic
to the closed unit ball of `ℝⁿ`. -/
theorem nonempty_homeomorph_closedBall_of_sphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (e : X ≃ₜ E)
    (σ : sphere (0 : E) 1 ≃ₜ {x | b x = 1}) {q : X} (hq : b q = 0) :
    Nonempty (closedBall (0 : E) 1 ≃ₜ {x | b x ≤ 1}) := by
  have := e.isEmbedding.t2Space
  have := FiniteDimensional.proper_real E
  have hPc : CompactSpace {x | b x ≤ 1} := isCompact_iff_compactSpace.1 (b.isCompact_le 1)
  let q' : {x | b x ≤ 1} := ⟨q, by rw [mem_ofPred_eq, hq]; exact zero_le_one⟩
  let Y : Set {x | b x ≤ 1} := {q'}ᶜ
  have hYo : IsOpen Y := isOpen_compl_singleton
  have hY {x : {x | b x ≤ 1}} (hx : 0 < b x.1) : x ∈ Y := fun h =>
    hx.ne' ((congrArg (fun y : {x | b x ≤ 1} => b y.1) h).trans hq)
  let S := {x | b x = 1}
  have hSc : CompactSpace S := σ.compactSpace
  have hI : LocallyCompactSpace (Ioc (0 : ℝ) 1) :=
    (isOpen_Ioi.isLocallyClosed.inter isClosed_Iic.isLocallyClosed).locallyCompactSpace
  have hIs : SigmaCompactSpace (Ioc (0 : ℝ) 1) := inferInstance
  let c : S × Ioc (0 : ℝ) 1 → Y := fun p => ⟨b.collar p, hY (b.apply_collar p ▸ p.2.2.1)⟩
  have hc : IsOpenEmbedding c := ⟨b.isOpenEmbedding_collar.isEmbedding.codRestrict _ _, by
    have h1 : range c = Subtype.val ⁻¹' range b.collar := by
      ext y
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨p, rfl⟩
      · rintro ⟨p, hp⟩
        exact ⟨p, Subtype.ext hp⟩
    rw [h1]
    exact b.isOpenEmbedding_collar.isOpen_range.preimage continuous_subtype_val⟩
  have hYl : LocallyCompactSpace Y := hYo.locallyCompactSpace
  have : SecondCountableTopology X := e.secondCountableTopology
  have hYs : SigmaCompactSpace Y := inferInstance
  -- the collar can be deformed so that its image contains a given compact set
  obtain ⟨E₁⟩ : Nonempty (S × Ioc (0 : ℝ) 1 ≃ₜ Y) := by
    refine nonempty_homeomorph_of_engulfing (P := {f | ∃ Θ : Y ≃ₜ Y, f = Θ ∘ c})
      ⟨c, .refl _, rfl⟩ ?_ ?_
    · rintro _ ⟨Θ, rfl⟩
      exact Θ.isOpenEmbedding.comp hc
    rintro _ ⟨Θ, rfl⟩ K hK C hC
    obtain ⟨r, hr, hr1, hrK⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ p ∈ K, r ≤ p.2 := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨1, one_pos, le_rfl, fun p hp => hp.elim⟩
      · obtain ⟨p, -, hp⟩ := hK.exists_isMinOn hne
          (f := fun p => (p.2 : ℝ)) (by fun_prop)
        exact ⟨p.2, p.2.2.1, p.2.2.2, fun p' hp' => hp hp'⟩
    let C' : Set {x | b x ≤ 1} := (fun y => (Θ.symm y).1) '' C
    have hC' : IsCompact C' := hC.image (continuous_subtype_val.comp Θ.symm.continuous)
    obtain ⟨Θ', hq1, h1, h2⟩ := b.exists_homeomorph_avoiding e (q := q') hq hr hr1 hC'.isClosed (by
      rintro ⟨y, -, hy⟩
      exact (Θ.symm y).2 hy)
    let θ : Y ≃ₜ Y := Θ'.subtype fun x => not_congr
      ⟨fun h => (congrArg Θ' h).trans hq1, fun h => Θ'.injective (h.trans hq1.symm)⟩
    refine ⟨Θ ∘ θ ∘ c, ⟨θ.trans Θ, rfl⟩, fun p hp => ?_, fun y hy => ?_⟩
    · refine congrArg Θ (Subtype.ext (h1 _ ?_))
      rw [b.apply_collar]
      exact hrK p hp
    · have h3 : 0 < b (θ.symm (Θ.symm y)).1.1 := by
        refine lt_of_le_of_ne (b.nonneg _) fun h0 => h2 _ h0.symm ⟨y, hy, ?_⟩
        exact congrArg Subtype.val (θ.apply_symm_apply (Θ.symm y)).symm
      obtain ⟨p, hp⟩ : (θ.symm (Θ.symm y)).1 ∈ range b.collar := by
        rw [b.range_collar]
        exact h3
      refine ⟨p, ?_⟩
      have h4 : c p = θ.symm (Θ.symm y) := Subtype.ext hp
      change Θ (θ (c p)) = y
      rw [h4, θ.apply_symm_apply, Θ.apply_symm_apply]
  -- the closed ball and `{b ≤ 1}` are the one-point compactifications
  let N := Gauge.norm E
  have hN : {x : E | N x = 1} = sphere 0 1 := by
    ext x
    exact mem_sphere_zero_iff_norm.symm
  have hN' : {x : E | N x ≤ 1} = closedBall 0 1 := by
    ext x
    exact mem_closedBall_zero_iff.symm
  let i : S × Ioc (0 : ℝ) 1 → {x : E | N x ≤ 1} := N.collar ∘
    (((σ.symm.trans (Homeomorph.setCongr hN.symm)).prodCongr (Homeomorph.refl _)))
  have hi : IsOpenEmbedding i := N.isOpenEmbedding_collar.comp (Homeomorph.isOpenEmbedding _)
  have hir : range i = {(⟨0, by rw [hN']; simp⟩ : {x : E | N x ≤ 1})}ᶜ := by
    rw [(Homeomorph.surjective _).range_comp, N.range_collar]
    ext x
    exact norm_pos_iff.trans (not_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
  have : CompactSpace {x : E | N x ≤ 1} := isCompact_iff_compactSpace.1 (N.isCompact_le 1)
  let h₁ := OnePoint.equivOfIsEmbeddingOfRangeEq _ i hi.isEmbedding hir
  let h₂ := OnePoint.equivOfIsEmbeddingOfRangeEq q' (Subtype.val ∘ E₁)
    (IsEmbedding.subtypeVal.comp E₁.isEmbedding) (by
      rw [range_comp, E₁.surjective.range_eq, image_univ, Subtype.range_coe])
  exact ⟨((Homeomorph.setCongr hN'.symm).trans h₁.symm).trans h₂⟩

/-- **The closed double is a disk**: if `X ≅ ℝⁿ` and the gauge `b` has a zero, then
`{(x, t) | b(x) + |t| ≤ 1}` is homeomorphic to the closed unit ball `Dⁿ⁺¹`. -/
theorem nonempty_homeomorph_closedBall {n : ℕ} (e : X ≃ₜ EuclideanSpace ℝ (Fin n)) {q : X}
    (hq : b q = 0) :
    Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ
      {p : X × ℝ | b p.1 + |p.2| ≤ 1}) := by
  obtain ⟨σ⟩ := b.nonempty_homeomorph_sphere e hq
  let l : (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  refine (b.prod (norm ℝ)).nonempty_homeomorph_closedBall_of_sphere
    ((e.prodCongr (Homeomorph.refl ℝ)).trans l.toHomeomorph) σ (q := (q, 0)) ?_
  change b q + ‖(0 : ℝ)‖ = 0
  rw [hq, norm_zero, add_zero]

end Gauge

end TopComb
