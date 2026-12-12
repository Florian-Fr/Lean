module

public import TopComb.Index.Dihedral.Basic

@[expose] public section

/-!
# The join of two spheres and the joined test map

The join `(S^n)^{*2}` is the unit sphere of `ℝ^{n+1} × ℝ^{n+1}`; its points are pairs `z = (x, y)`
with `|x|² + |y|² = 1`, and `(Amb n)` is the ambient space of such pairs. For a pair `(F, G)` on
`(S^n)²` the **joined map** is
`J(F, G)(x, y) = (|x|² − |y|², |x||y| · (F, G)(x̂, ŷ))`,
read in the Walsh coordinates of `coordMap`. Its first coordinate is the sign representation `W₂`
of the swap. `J(F, G)` is continuous when `F`, `G` are (the factor `|x||y|` kills the
discontinuity of `x̂`, `ŷ` at `x = 0`, `y = 0`), and on the join its zeros are the points
`(x, y)` with `|x| = |y|` and `(x̂, ŷ)` a common zero of `F` and `G` (`joinMap_eq_zero_iff`).

* `normalize`, `ptOf`: the radial projections `x ↦ x̂`;
* `joinMap F G`: the joined map;
* `continuous_joinMap`, `joinMap_eq_zero_iff`.
-/

noncomputable section

open Finset Metric Filter Topology

namespace TopComb.Dihedral

/-- The ambient space `ℝ^{n+1} × ℝ^{n+1}` of the join `(S^n)^{*2}`. -/
abbrev Amb (n : ℕ) := Fin 2 → EuclideanSpace ℝ (Fin (n + 1))

/-- The target of the joined map: `W₂ ⊕ U₂^{⊕m} ⊕ (ℝ^e)²` in Walsh coordinates. -/
abbrev Tgt (m e : ℕ) := ℝ × ((Fin m → Fin 3 → ℝ) × (Fin 2 → Fin e → ℝ))

/-- A base point of `S^n`. -/
def basePt (n : ℕ) : Examples.Sphere n :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The radial projection `v ↦ v / |v|` to `S^n` (the base point at `v = 0`). -/
def normalize {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 1))) : Examples.Sphere n :=
  if h : v = 0 then basePt n else ⟨‖v‖⁻¹ • v, by
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

theorem normalize_coe {n : ℕ} {v : EuclideanSpace ℝ (Fin (n + 1))} (h : v ≠ 0) :
    (normalize v : EuclideanSpace ℝ (Fin (n + 1))) = ‖v‖⁻¹ • v := by
  simp [normalize, h]

theorem continuousAt_normalize {n : ℕ} {v : EuclideanSpace ℝ (Fin (n + 1))} (h : v ≠ 0) :
    ContinuousAt (normalize (n := n)) v := by
  have hev : (fun w => (normalize w : EuclideanSpace ℝ (Fin (n + 1)))) =ᶠ[𝓝 v]
      fun w => ‖w‖⁻¹ • w := by
    filter_upwards [isOpen_ne.mem_nhds h] with w hw
    exact normalize_coe hw
  rw [ContinuousAt, (IsEmbedding.subtypeVal).tendsto_nhds_iff]
  refine (Tendsto.congr' hev.symm ?_)
  have := ((continuous_norm.continuousAt (x := v)).inv₀ (norm_ne_zero_iff.2 h)).smul
    (continuousAt_id (x := v))
  rw [normalize_coe h]
  exact this

theorem normalize_smul {n : ℕ} {v : EuclideanSpace ℝ (Fin (n + 1))} {a : ℝ} (ha : 0 < a) :
    normalize (a • v) = normalize v := by
  by_cases hv : v = 0
  · simp [hv]
  · have hav : a • v ≠ 0 := smul_ne_zero ha.ne' hv
    apply Subtype.ext
    rw [normalize_coe hav, normalize_coe hv, norm_smul, Real.norm_of_nonneg ha.le, smul_smul,
      mul_inv, mul_comm a⁻¹, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]

theorem normalize_neg {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 1))) (hv : v ≠ 0) :
    normalize (-v) = -normalize v := by
  apply Subtype.ext
  rw [normalize_coe (neg_ne_zero.2 hv), coe_neg_sphere, normalize_coe hv, norm_neg, smul_neg]

/-- The radial projection `(x, y) ↦ (x̂, ŷ)`. -/
def ptOf {n : ℕ} (z : Amb n) : Pt n := fun i => normalize (z i)

/-- The **joined map** `J(F, G)(x, y) = (|x|² − |y|², |x||y| · (F, G)(x̂, ŷ))`. -/
def joinMap {n m e : ℕ} (F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ)
    (G : Pt n → Fin 2 → Fin e → ℝ) (z : Amb n) : Tgt m e :=
  (‖z 0‖ ^ 2 - ‖z 1‖ ^ 2, (‖z 0‖ * ‖z 1‖) • coordMap F G (ptOf z))

theorem continuous_ptOf_at {n : ℕ} {z : Amb n} (h0 : z 0 ≠ 0) (h1 : z 1 ≠ 0) :
    ContinuousAt (ptOf (n := n)) z := by
  refine continuousAt_pi.2 fun i => ?_
  have hi : z i ≠ 0 := by fin_cases i <;> assumption
  exact (continuousAt_normalize hi).comp (continuous_apply i).continuousAt (x := z)

/-- A product `a • b` is continuous when `a` is continuous, `b` is bounded, and `b` is continuous
where `a ≠ 0`. -/
theorem continuous_smul_of_bounded {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {a : X → ℝ} {b : X → V} (ha : Continuous a) {C : ℝ}
    (hC : ∀ x, ‖b x‖ ≤ C) (hb : ∀ x, a x ≠ 0 → ContinuousAt b x) :
    Continuous fun x => a x • b x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : a x = 0
  · have h0 : Tendsto a (𝓝 x) (𝓝 0) := hx ▸ ha.continuousAt
    have hbd : IsBoundedUnder (· ≤ ·) (𝓝 x) (norm ∘ b) :=
      ⟨C, Filter.eventually_map.2 (Filter.Eventually.of_forall fun y : X => hC y)⟩
    have := h0.zero_smul_isBoundedUnder_le hbd
    rw [ContinuousAt, hx, zero_smul]
    exact this
  · exact ha.continuousAt.smul (hb x hx)

/-- The **joined map** is continuous. -/
theorem continuous_joinMap {n m e : ℕ} {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (hF : Continuous F) (hG : Continuous G) :
    Continuous (joinMap F G) := by
  have hc : Continuous (coordMap F G) := by
    refine Continuous.prodMk (continuous_pi fun l => continuous_pi fun k => ?_) hG
    exact continuous_finsetSum _ fun β _ => continuous_const.mul
      ((continuous_apply β).comp ((continuous_apply l).comp hF))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine Continuous.prodMk (by fun_prop) (continuous_smul_of_bounded (by fun_prop)
    (fun z => hC _ (Set.mem_univ _)) fun z hz => ?_)
  have h0 : z 0 ≠ 0 := fun h => hz (by simp [h])
  have h1 : z 1 ≠ 0 := fun h => hz (by simp [h])
  exact hc.continuousAt.comp (continuous_ptOf_at h0 h1)

/-- On the join, the zeros of the joined map are the points `(x, y)` with `|x| = |y|` and
`(x̂, ŷ)` a common zero of `F` and `G`. -/
theorem joinMap_eq_zero_iff {n m e : ℕ} {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (hsum : ∀ x l, ∑ β, F x l β = 0) {z : Amb n}
    (hz : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 = 1) :
    joinMap F G z = 0 ↔ ‖z 0‖ = ‖z 1‖ ∧ ptOf z ∈ zeroSet F G := by
  constructor
  · intro h
    have h1 : ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 = 0 := congrArg Prod.fst h
    have h2 : (‖z 0‖ * ‖z 1‖) • coordMap F G (ptOf z) = 0 := congrArg Prod.snd h
    have heq : ‖z 0‖ = ‖z 1‖ :=
      (sq_eq_sq₀ (norm_nonneg (z 0)) (norm_nonneg (z 1))).1 (by linarith)
    have h0 : ‖z 0‖ ≠ 0 := fun h0 => by rw [← heq, h0] at hz; norm_num at hz
    have hpos : ‖z 0‖ * ‖z 1‖ ≠ 0 := mul_ne_zero h0 (heq ▸ h0)
    exact ⟨heq, (coordMap_eq_zero_iff hsum _).1 ((smul_eq_zero.1 h2).resolve_left hpos)⟩
  · rintro ⟨heq, hx⟩
    rw [joinMap, heq, sub_self, (coordMap_eq_zero_iff hsum _).2 hx, smul_zero]
    rfl

end TopComb.Dihedral
