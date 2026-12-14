module

public import MetricReconstruction.Crushing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section

/-!
# Examples C.1 and C.2 of arXiv:1706.04876

Both examples apply Lemma B.1 to a crushing onto two points at distance `1`.

* A crushing of the form `F(x, t) = a(x) + t (x − a(x))` in a normed space, where `a` is a
  retraction onto `A` (`segmentCrushing`); it has bounded speed `c` when `‖x − a(x)‖ ≤ c`. In
  `ℓ¹` and in Euclidean space, the distances `‖α + t β‖` grow with `t ≥ 0` when every coordinate
  satisfies `α_i β_i ≥ 0` (`norm_add_smul_le_of_L1`, `norm_add_smul_le_of_L2`).
* For a space with two points at distance `1`, `VR^m_≤(A; r)` is homeomorphic to `S^0` (`Bool`)
  for `0 ≤ r < 1` and contractible for `r ≥ 1` (`twoPoint_homeomorph`,
  `twoPoint_contractibleSpace`).
* Example C.1: `X = [0, 1] × {0, 1} ⊆ ℝ²` with the Euclidean metric and the crushing
  `F((s, i), t) = (ts, i)` of bounded speed `1` onto `{(0, 0), (0, 1)}`.
* Example C.2: the two rectangles `{(s, 0, z)}` and `{(s, 1 + s/2, z)}` (`s ∈ [0, 2]`,
  `z ∈ [0, 1]`) in `ℝ³` with the `ℓ¹` metric and the crushing `F((s, y, z), t) = (ts, ·, tz)` onto
  `{(0, 0, 0), (0, 1, 0)}`; its speed is at most `4` for the `ℓ¹` metric.
-/

noncomputable section

open TopComb Set
open scoped ContinuousMap

namespace MetricReconstruction

/-! ### Monotone distances -/

theorem abs_add_mul_le {α β t t' : ℝ} (h : 0 ≤ α * β) (h0 : 0 ≤ t') (h1 : t' ≤ t) :
    |α + t' * β| ≤ |α + t * β| := by
  rw [← sq_le_sq]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (add_nonneg (mul_nonneg two_pos.le h)
    (mul_nonneg (add_nonneg (h0.trans h1) h0) (sq_nonneg β)))]

theorem norm_add_smul_le_of_L1 {ι : Type*} [Fintype ι] (α β : PiLp 1 (fun _ : ι => ℝ))
    (h : ∀ i, 0 ≤ α i * β i) {t t' : ℝ} (h0 : 0 ≤ t') (h1 : t' ≤ t) :
    ‖α + t' • β‖ ≤ ‖α + t • β‖ := by
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
  exact Finset.sum_le_sum fun i _ => by
    simpa [Real.norm_eq_abs] using abs_add_mul_le (h i) h0 h1

theorem norm_add_smul_le_of_L2 {ι : Type*} [Fintype ι] (α β : EuclideanSpace ℝ ι)
    (h : ∀ i, 0 ≤ α i * β i) {t t' : ℝ} (h0 : 0 ≤ t') (h1 : t' ≤ t) :
    ‖α + t' • β‖ ≤ ‖α + t • β‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  simpa [Real.norm_eq_abs] using abs_add_mul_le (h i) h0 h1

/-! ### Segment crushings -/

section Segment

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set V}

/-- The crushing `F(x, t) = a(x) + t (x − a(x))` onto `A`, for a continuous retraction `a` onto
`A` such that the segments stay in `S` and the distances `‖α + t β‖`, with
`α = a(x) − a(y)` and `β = (x − a(x)) − (y − a(y))`, grow with `t`. -/
def segmentCrushing (A : Set S) (a : S → S) (ha : Continuous a) (hA : ∀ x, a x ∈ A)
    (hfix : ∀ x ∈ A, a x = x)
    (hmem : ∀ x : S, ∀ t : unitInterval, (a x : V) + (t : ℝ) • ((x : V) - a x) ∈ S)
    (hmono : ∀ x y : S, ∀ t t' : ℝ, 0 ≤ t' → t' ≤ t →
      ‖((a x : V) - a y) + t' • (((x : V) - a x) - ((y : V) - a y))‖ ≤
        ‖((a x : V) - a y) + t • (((x : V) - a x) - ((y : V) - a y))‖) :
    Crushing S A where
  toFun x t := ⟨(a x : V) + (t : ℝ) • ((x : V) - a x), hmem x t⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun p : S × unitInterval => ((a p.1 : S) : V) :=
      continuous_subtype_val.comp (ha.comp continuous_fst)
    have h2 : Continuous fun p : S × unitInterval => ((p.1 : S) : V) :=
      continuous_subtype_val.comp continuous_fst
    exact h1.add ((continuous_subtype_val.comp continuous_snd).smul (h2.sub h1))
  map_one x := Subtype.ext (by simp)
  map_zero_mem x := by
    convert hA x using 1
    exact Subtype.ext (by simp)
  map_mem x hx t := Subtype.ext (by simp [hfix x hx])
  dist_le x y t t' htt := by
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have key (s : ℝ) : ((a x : V) + s • ((x : V) - a x)) - ((a y : V) + s • ((y : V) - a y)) =
        ((a x : V) - a y) + s • (((x : V) - a x) - ((y : V) - a y)) := by
      module
    simp only [key]
    exact hmono x y t t' t'.2.1 htt

theorem segmentCrushing_boundedSpeed (A : Set S) (a : S → S) (ha : Continuous a)
    (hA : ∀ x, a x ∈ A) (hfix : ∀ x ∈ A, a x = x)
    (hmem : ∀ x : S, ∀ t : unitInterval, (a x : V) + (t : ℝ) • ((x : V) - a x) ∈ S)
    (hmono : ∀ x y : S, ∀ t t' : ℝ, 0 ≤ t' → t' ≤ t →
      ‖((a x : V) - a y) + t' • (((x : V) - a x) - ((y : V) - a y))‖ ≤
        ‖((a x : V) - a y) + t • (((x : V) - a x) - ((y : V) - a y))‖)
    {c : NNReal} (hc : ∀ x : S, ‖(x : V) - a x‖ ≤ c) :
    (segmentCrushing A a ha hA hfix hmem hmono).BoundedSpeed c := by
  intro x t t'
  change dist ((a x : V) + (t : ℝ) • ((x : V) - a x)) ((a x : V) + (t' : ℝ) • ((x : V) - a x)) ≤ _
  rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hc x) (abs_nonneg _)

end Segment

/-! ### Two points at distance `1` -/

section TwoPoint

variable {A : Type*} [MetricSpace A]

/-- If every face of `K` is a singleton, the Dirac embedding is an isometry of `X` onto `K^m`. -/
def isometryEquivOfSubsingleton {S : Type*} [SetLike S (Finset A)] (K : S)
    (hK : ∀ x : A, ({x} : Finset A) ∈ K) (h : ∀ σ ∈ K, ∀ x ∈ σ, ∀ y ∈ σ, x = y) :
    A ≃ᵢ ComplexThickening K where
  toFun := ComplexThickening.diracMap hK
  invFun μ := μ.1.support_nonempty.choose
  left_inv x := by
    have hx := (ComplexThickening.diracMap hK x).1.support_nonempty.choose_spec
    change _ ∈ (FiniteProbability.dirac x).weights.support at hx
    rw [FiniteProbability.support_dirac] at hx
    exact Finset.mem_singleton.mp hx
  right_inv μ := by
    set x := μ.1.support_nonempty.choose
    have hx : x ∈ μ.1.weights.support := μ.1.support_nonempty.choose_spec
    have hsupp : μ.1.weights.support = {x} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => h _ μ.2 y hy x hx⟩
    apply Subtype.ext
    have h' := (Convexity.StdSimplex.support_weights_eq_singleton (w := μ.1.toStdSimplex)).mp hsupp
    change (⟨Convexity.StdSimplex.single x⟩ : FiniteProbability A) = μ.1
    rw [← h']
  isometry_toFun := ComplexThickening.isometry_diracMap _

/-- If every nonempty finite set is a face of `K`, then `K^m` is contractible (the straight-line
homotopy to a Dirac mass). -/
theorem contractibleSpace_of_forall_mem {S : Type*} [SetLike S (Finset A)] (K : S) (x₀ : A)
    (h : ∀ σ : Finset A, σ.Nonempty → σ ∈ K) : ContractibleSpace (ComplexThickening K) := by
  let d : ComplexThickening K :=
    ⟨FiniteProbability.dirac x₀, h _ (FiniteProbability.dirac x₀).support_nonempty⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨d, ⟨{ toFun := fun p => ⟨FiniteProbability.mix p.1 p.2.1 d.1,
      h _ (FiniteProbability.mix _ _ _).support_nonempty⟩
                continuous_toFun := ComplexThickening.continuous_mix_of_continuous continuous_fst
                  continuous_snd continuous_const _
                map_zero_left := fun μ => Subtype.ext (FiniteProbability.mix_zero _ _)
                map_one_left := fun μ => Subtype.ext (FiniteProbability.mix_one _ _) }⟩⟩

variable {a b : A} (hA : ∀ x, x = a ∨ x = b) (hab : dist a b = 1)
include hA hab

theorem eq_of_dist_lt_one {x y : A} (h : dist x y < 1) : x = y := by
  rcases hA x with rfl | rfl <;> rcases hA y with rfl | rfl
  · rfl
  · linarith
  · rw [dist_comm] at h; linarith
  · rfl

open scoped Classical in
/-- A space with two points at distance `1` is homeomorphic to `S⁰ = Bool`. -/
def twoPointHomeomorphBool : A ≃ₜ Bool := by
  have hne : a ≠ b := by rintro rfl; simp at hab
  have : DiscreteTopology A := discreteTopology_iff_isOpen_singleton.mpr fun x => by
    convert Metric.isOpen_ball (x := x) (ε := 1) using 1
    ext y
    simp only [mem_singleton_iff, Metric.mem_ball]
    exact ⟨fun h => by simp [h], fun h => eq_of_dist_lt_one hA hab h⟩
  exact
    { toFun := fun x => decide (x = b)
      invFun := fun t => cond t b a
      left_inv := fun x => by rcases hA x with rfl | rfl <;> simp [hne]
      right_inv := fun t => by cases t <;> simp [hne]
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- For a space with two points at distance `1` and `0 ≤ r < 1`, `VR^m_≤(A; r)` is homeomorphic to
`S⁰ = Bool`. -/
theorem twoPoint_homeomorph {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Nonempty (ComplexThickening (vietorisRipsLe A r) ≃ₜ Bool) :=
  ⟨(isometryEquivOfSubsingleton _ (singleton_mem_vietorisRipsLe hr0) (fun _ hσ x hx y hy =>
    eq_of_dist_lt_one hA hab ((hσ.2 x hx y hy).trans_lt hr))).toHomeomorph.symm.trans
      (twoPointHomeomorphBool hA hab)⟩

/-- For a space with two points at distance `1` and `r ≥ 1`, `VR^m_≤(A; r)` is contractible. -/
theorem twoPoint_contractibleSpace {r : ℝ} (hr : 1 ≤ r) :
    ContractibleSpace (ComplexThickening (vietorisRipsLe A r)) := by
  refine contractibleSpace_of_forall_mem _ a fun σ hσ => ⟨hσ, fun x _ y _ => ?_⟩
  rcases hA x with rfl | rfl <;> rcases hA y with rfl | rfl <;>
    first | simp; linarith | (rw [hab]; exact hr) | (rw [dist_comm, hab]; exact hr)

end TwoPoint

/-- The conclusion of Examples C.1 and C.2 from a crushing of bounded speed onto two points at
distance `1`, by Lemma B.1. -/
theorem crushing_twoPoint {X : Type*} [MetricSpace X] {A : Set X} (F : Crushing X A) {c : NNReal}
    (hc : F.BoundedSpeed c) {a b : A} (hA : ∀ x, x = a ∨ x = b) (hab : dist a b = 1) :
    (∀ r : ℝ, 0 ≤ r → r < 1 → Nonempty (ComplexThickening (vietorisRipsLe X r) ≃ₕ Bool)) ∧
      ∀ r : ℝ, 1 ≤ r → ContractibleSpace (ComplexThickening (vietorisRipsLe X r)) := by
  refine ⟨fun r hr0 hr => ?_, fun r hr => ?_⟩
  · obtain ⟨e, -⟩ := lemma_B_1_vietorisRipsLe F hc r
    obtain ⟨h⟩ := twoPoint_homeomorph hA hab hr0 hr
    exact ⟨e.symm.trans h.toHomotopyEquiv⟩
  · obtain ⟨e, -⟩ := lemma_B_1_vietorisRipsLe F hc r
    have := twoPoint_contractibleSpace hA hab hr
    exact e.symm.contractibleSpace

/-! ### Example C.1 -/

/-- The set `X = [0, 1] × {0, 1} ⊆ ℝ²` of Example C.1 of arXiv:1706.04876 (Euclidean metric). -/
def exampleC1Set : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Icc (0 : ℝ) 1 ∧ (p 1 = 0 ∨ p 1 = 1)}

/-- The metric space `X` of Example C.1. -/
abbrev ExampleC1 : Type := exampleC1Set

/-- The subset `{(0, 0), (0, 1)}` of `X`. -/
def exampleC1Base : Set ExampleC1 := {p | (p : EuclideanSpace ℝ (Fin 2)) 0 = 0}

/-- The retraction `(s, i) ↦ (0, i)`. -/
def exampleC1Retraction (p : ExampleC1) : ExampleC1 :=
  ⟨(p : EuclideanSpace ℝ (Fin 2)) - (p : EuclideanSpace ℝ (Fin 2)) 0 • PiLp.single 2 0 1,
    by
      obtain ⟨p, hp0, hp1⟩ := p
      refine ⟨by simp, by simpa using hp1⟩⟩

theorem continuous_exampleC1Retraction : Continuous exampleC1Retraction :=
  (continuous_subtype_val.sub (((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).smul
    continuous_const)).subtype_mk _

/-- The crushing `F((s, i), t) = (ts, i)` of Example C.1 onto `{(0, 0), (0, 1)}`. -/
def exampleC1Crushing : Crushing ExampleC1 exampleC1Base :=
  segmentCrushing exampleC1Base exampleC1Retraction continuous_exampleC1Retraction
    (fun _ => by simp [exampleC1Base, exampleC1Retraction])
    (fun x hx => Subtype.ext (by simp [exampleC1Retraction, show (x : EuclideanSpace ℝ (Fin 2)) 0
      = 0 from hx]))
    (fun ⟨p, hp0, hp1⟩ t => by
      refine ⟨?_, by simpa [exampleC1Retraction] using hp1⟩
      simp [exampleC1Retraction]
      constructor <;> nlinarith [t.2.1, t.2.2, hp0.1, hp0.2])
    (fun x y t t' h0 h1 => norm_add_smul_le_of_L2 _ _ (fun i => by
      fin_cases i <;> simp [exampleC1Retraction]) h0 h1)

/-- The crushing of Example C.1 has bounded speed `1`. -/
theorem exampleC1Crushing_boundedSpeed : exampleC1Crushing.BoundedSpeed 1 := by
  refine segmentCrushing_boundedSpeed _ _ _ _ _ _ _ fun ⟨p, hp0, hp1⟩ => ?_
  simp [exampleC1Retraction, norm_smul]
  rw [abs_of_nonneg hp0.1]
  exact hp0.2

/-- **Example C.1** of arXiv:1706.04876: for `X = [0, 1] × {0, 1} ⊆ ℝ²`, `VR^m_≤(X; r)` is
homotopy equivalent to `S⁰` for `0 ≤ r < 1` and contractible for `r ≥ 1`. -/
theorem example_C_1 :
    (∀ r : ℝ, 0 ≤ r → r < 1 → Nonempty (ComplexThickening (vietorisRipsLe ExampleC1 r) ≃ₕ Bool)) ∧
      ∀ r : ℝ, 1 ≤ r → ContractibleSpace (ComplexThickening (vietorisRipsLe ExampleC1 r)) := by
  have hpa : !₂[(0 : ℝ), 0] ∈ exampleC1Set := by simp [exampleC1Set]
  have hpb : !₂[(0 : ℝ), 1] ∈ exampleC1Set := by simp [exampleC1Set]
  let a : exampleC1Base := ⟨⟨_, hpa⟩, by simp [exampleC1Base]⟩
  let b : exampleC1Base := ⟨⟨_, hpb⟩, by simp [exampleC1Base]⟩
  refine crushing_twoPoint exampleC1Crushing exampleC1Crushing_boundedSpeed (a := a) (b := b)
    (fun ⟨⟨p, hp0, hp1⟩, hp⟩ => ?_) ?_
  · change p 0 = 0 at hp
    rcases hp1 with h | h
    · exact Or.inl (Subtype.ext (Subtype.ext (PiLp.ext fun i => by
        fin_cases i <;> simp [a, hp, h])))
    · exact Or.inr (Subtype.ext (Subtype.ext (PiLp.ext fun i => by
        fin_cases i <;> simp [b, hp, h])))
  · simp [a, b, Subtype.dist_eq, EuclideanSpace.dist_eq]

/-! ### Example C.2 -/

/-- The union `X` of the rectangles `{(s, 0, z)}` and `{(s, 1 + s/2, z)}`, `s ∈ [0, 2]`,
`z ∈ [0, 1]`, in `ℝ³` with the `ℓ¹` metric (Example C.2 of arXiv:1706.04876). -/
def exampleC2Set : Set (PiLp 1 (fun _ : Fin 3 => ℝ)) :=
  {p | p 0 ∈ Icc (0 : ℝ) 2 ∧ p 2 ∈ Icc (0 : ℝ) 1 ∧ (p 1 = 0 ∨ p 1 = 1 + p 0 / 2)}

/-- The metric space `X` of Example C.2. -/
abbrev ExampleC2 : Type := exampleC2Set

/-- The subset `{(0, 0, 0), (0, 1, 0)}` of `X`. -/
def exampleC2Base : Set ExampleC2 :=
  {p | (p : PiLp 1 (fun _ : Fin 3 => ℝ)) 0 = 0 ∧ (p : PiLp 1 (fun _ : Fin 3 => ℝ)) 2 = 0}

/-- The second coordinate `0` or `1` of the corner of the rectangle containing `p`. -/
def exampleC2Level (p : PiLp 1 (fun _ : Fin 3 => ℝ)) : ℝ := 2 * p 1 / (2 + p 0)

theorem exampleC2Level_eq {p : PiLp 1 (fun _ : Fin 3 => ℝ)} (hp : p ∈ exampleC2Set) :
    (p 1 = 0 ∧ exampleC2Level p = 0) ∨ (p 1 = 1 + p 0 / 2 ∧ exampleC2Level p = 1) := by
  obtain ⟨hp0, -, hp1⟩ := hp
  have h2 : (2 : ℝ) + p 0 ≠ 0 := by linarith [hp0.1]
  rcases hp1 with h | h
  · exact Or.inl ⟨h, by simp [exampleC2Level, h]⟩
  · refine Or.inr ⟨h, ?_⟩
    rw [exampleC2Level, h, div_eq_one_iff_eq h2]
    ring

/-- The retraction onto the corner `(0, 0, 0)` or `(0, 1, 0)` of the rectangle containing `p`. -/
def exampleC2Retraction (p : ExampleC2) : ExampleC2 :=
  ⟨exampleC2Level p • (PiLp.single 1 (1 : Fin 3) (1 : ℝ) : PiLp 1 (fun _ : Fin 3 => ℝ)), by
    refine ⟨by simp, by simp, ?_⟩
    rcases exampleC2Level_eq p.2 with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]⟩

theorem exampleC2Retraction_apply (p : ExampleC2) (i : Fin 3) :
    (exampleC2Retraction p : PiLp 1 (fun _ : Fin 3 => ℝ)) i =
      if i = 1 then exampleC2Level p else 0 := by
  fin_cases i <;> simp [exampleC2Retraction]

theorem continuous_exampleC2Retraction : Continuous exampleC2Retraction := by
  have hl : Continuous fun p : ExampleC2 => exampleC2Level p := by
    refine (continuous_const.mul ((PiLp.continuous_apply 1 _ 1).comp continuous_subtype_val)).div
      (continuous_const.add ((PiLp.continuous_apply 1 _ 0).comp continuous_subtype_val))
      fun p => ?_
    have := p.2.1.1
    linarith
  exact (hl.smul continuous_const).subtype_mk _

/-- The crushing `F((s, y, z), t) = (ts, ·, tz)` of Example C.2 onto `{(0, 0, 0), (0, 1, 0)}`. -/
def exampleC2Crushing : Crushing ExampleC2 exampleC2Base :=
  segmentCrushing exampleC2Base exampleC2Retraction continuous_exampleC2Retraction
    (fun p => by simp [exampleC2Base, exampleC2Retraction_apply])
    (fun ⟨p, hp⟩ ⟨hb0, hb2⟩ => by
      refine Subtype.ext (PiLp.ext fun i => ?_)
      rw [exampleC2Retraction_apply]
      change p 0 = 0 at hb0
      change p 2 = 0 at hb2
      rcases exampleC2Level_eq hp with ⟨h1, h⟩ | ⟨h1, h⟩ <;> fin_cases i <;>
        simp [h, h1, hb0, hb2])
    (fun ⟨p, hp⟩ t => by
      obtain ⟨⟨h0a, h0b⟩, ⟨h2a, h2b⟩, -⟩ := id hp
      have ht0 := t.2.1
      have ht1 := t.2.2
      refine ⟨?_, ?_, ?_⟩
      · simp [exampleC2Retraction_apply]
        constructor <;> nlinarith
      · simp [exampleC2Retraction_apply]
        constructor <;> nlinarith
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, exampleC2Retraction_apply,
          smul_eq_mul]
        rcases exampleC2Level_eq hp with ⟨h1, h⟩ | ⟨h1, h⟩
        · left; simp [h, h1]
        · right; simp [h, h1]; ring)
    (fun ⟨x, hx⟩ ⟨y, hy⟩ t t' h0 h1 => norm_add_smul_le_of_L1 _ _ (fun i => by
      simp only [PiLp.sub_apply, exampleC2Retraction_apply]
      fin_cases i
      · simp
      · have hx0 := hx.1.1
        have hy0 := hy.1.1
        rcases exampleC2Level_eq hx with ⟨hx1, hlx⟩ | ⟨hx1, hlx⟩ <;>
          rcases exampleC2Level_eq hy with ⟨hy1, hly⟩ | ⟨hy1, hly⟩ <;>
          simp [hlx, hly, hx1, hy1] <;> nlinarith
      · simp) h0 h1)

/-- The crushing of Example C.2 has bounded speed `4` for the `ℓ¹` metric. -/
theorem exampleC2Crushing_boundedSpeed : exampleC2Crushing.BoundedSpeed 4 := by
  refine segmentCrushing_boundedSpeed _ _ _ _ _ _ _ fun ⟨p, hp⟩ => ?_
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, exampleC2Retraction_apply, Real.norm_eq_abs]
  obtain ⟨⟨h0a, h0b⟩, ⟨h2a, h2b⟩, -⟩ := id hp
  rcases exampleC2Level_eq hp with ⟨h1, h⟩ | ⟨h1, h⟩
  · simp [h, h1, abs_of_nonneg h0a, abs_of_nonneg h2a]
    linarith
  · simp [h, h1, abs_of_nonneg h0a, abs_of_nonneg h2a]
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- **Example C.2** of arXiv:1706.04876: for the two rectangles `X ⊆ ℝ³` with the `ℓ¹` metric,
`VR^m_≤(X; r)` is homotopy equivalent to `S⁰` for `0 ≤ r < 1` and contractible for `r ≥ 1`. -/
theorem example_C_2 :
    (∀ r : ℝ, 0 ≤ r → r < 1 → Nonempty (ComplexThickening (vietorisRipsLe ExampleC2 r) ≃ₕ Bool)) ∧
      ∀ r : ℝ, 1 ≤ r → ContractibleSpace (ComplexThickening (vietorisRipsLe ExampleC2 r)) := by
  have hpa : WithLp.toLp 1 ![(0 : ℝ), 0, 0] ∈ exampleC2Set := by simp [exampleC2Set]
  have hpb : WithLp.toLp 1 ![(0 : ℝ), 1, 0] ∈ exampleC2Set := by simp [exampleC2Set]
  let a : exampleC2Base := ⟨⟨_, hpa⟩, by simp [exampleC2Base]⟩
  let b : exampleC2Base := ⟨⟨_, hpb⟩, by simp [exampleC2Base]⟩
  refine crushing_twoPoint exampleC2Crushing exampleC2Crushing_boundedSpeed (a := a) (b := b)
    (fun ⟨⟨p, hp0, hp2, hp1⟩, hb0, hb2⟩ => ?_) ?_
  · change p 0 = 0 at hb0
    change p 2 = 0 at hb2
    rw [hb0] at hp1
    rcases hp1 with h | h
    · exact Or.inl (Subtype.ext (Subtype.ext (PiLp.ext fun i => by
        fin_cases i <;> simp [a, hb0, hb2, h])))
    · exact Or.inr (Subtype.ext (Subtype.ext (PiLp.ext fun i => by
        fin_cases i <;> simp [b, hb0, hb2, h])))
  · simp [a, b, Subtype.dist_eq, PiLp.dist_eq_of_L1, Fin.sum_univ_three]

end MetricReconstruction
