module

public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Topology.UnitInterval

/-!
# Contractions in a tube of an involution

Let `T` be an involution of a Hausdorff space `X` and `f` a function with `f ∘ T = -f`. A tube
(`TopComb.OddFunctionTubes.IsTubeOf`) is an open embedding `e` of a neighbourhood
`{A + W < 4 S}` of the zero section `{A + W = 0}` of a space `P` with two nonnegative functions `A`
and `W`, which are exchanged by an involution of `P` that corresponds to `T`, with `f ∘ e = (W - A)
/ 4`, and with a contraction of `P` that preserves `A` and multiplies `W` by `(1 - t)²`. The main
example is the sum of two copies of a vector bundle, with the points `(y, u, w)`, `A = |u|²` and `W
= |w|²`.

* `TopComb.OddFunctionTubes.IsTubeOf.level`: the function `min(A + W, 2 S)`, extended by `2 S`;
* `TopComb.OddFunctionTubes.IsTubeOf.exists_contraction`: a homotopy of `X`, constant outside of the
  tube, that contracts the coordinate `w` for `A + W ≤ S`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology unitInterval

namespace TopComb.OddFunctionTubes

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]

/-- **Tubes for odd functions**: an open embedding `e` of `{A + W < 4 S} ⊆ P` in `X` that carries
the exchange `τ` of `A` and `W` to `T`, with `f ∘ e = (W - A) / 4`. The maps `k t` preserve `A` and
multiply `W` by `(1 - t)²`. -/
structure IsTubeOf (T : X → X) (f : X → ℝ) (A W : P → ℝ) (k : ℝ → P → P) (τ : P → P) (e : P → X)
    (S : ℝ) : Prop where
  pos : 0 < S
  continuous_fst : Continuous A
  continuous_snd : Continuous W
  fst_nonneg : ∀ p, 0 ≤ A p
  snd_nonneg : ∀ p, 0 ≤ W p
  continuous_contract : Continuous fun q : ℝ × P => k q.1 q.2
  contract_zero : ∀ p, k 0 p = p
  fst_contract : ∀ t p, A (k t p) = A p
  snd_contract : ∀ t p, W (k t p) = (1 - t) ^ 2 * W p
  fst_swap : ∀ p, A (τ p) = W p
  snd_swap : ∀ p, W (τ p) = A p
  isCompact_le : ∀ c, IsCompact {p | A p + W p ≤ c}
  continuousOn : ContinuousOn e {p | A p + W p < 4 * S}
  injOn : InjOn e {p | A p + W p < 4 * S}
  isOpen_image : ∀ O ⊆ {p | A p + W p < 4 * S}, IsOpen O → IsOpen (e '' O)
  apply_swap : ∀ p, A p + W p < 4 * S → e (τ p) = T (e p)
  apply_eq : ∀ p, A p + W p < 4 * S → f (e p) = (W p - A p) / 4

namespace IsTubeOf

variable {T : X → X} {f : X → ℝ} {A W : P → ℝ} {k : ℝ → P → P} {τ : P → P} {e : P → X} {S : ℝ}

open Classical in
/-- The function `min(A + W, 2 S)` on the tube, extended by `2 S`. -/
def level (_ : IsTubeOf T f A W k τ e S) (x : X) : ℝ :=
  if h : x ∈ e '' {p | A p + W p < 4 * S} then min (A h.choose + W h.choose) (2 * S) else 2 * S

variable (h : IsTubeOf T f A W k τ e S)

include h

theorem isOpen_ball (c : ℝ) : IsOpen {p | A p + W p < c} :=
  isOpen_lt (h.continuous_fst.add h.continuous_snd) continuous_const

theorem level_apply {p : P} (hp : A p + W p < 4 * S) : h.level (e p) = min (A p + W p) (2 * S) := by
  have h1 : e p ∈ e '' {p | A p + W p < 4 * S} := ⟨p, hp, rfl⟩
  have h2 : h1.choose = p := h.injOn h1.choose_spec.1 hp h1.choose_spec.2
  rw [level, dite_eq_left h1, h2]

theorem level_of_notMem {x : X} (hx : x ∉ e '' {p | A p + W p < 4 * S}) : h.level x = 2 * S :=
  dite_eq_right hx

theorem level_le (x : X) : h.level x ≤ 2 * S := by
  by_cases hx : x ∈ e '' {p | A p + W p < 4 * S}
  · obtain ⟨p, hp, rfl⟩ := hx
    rw [h.level_apply hp]
    exact min_le_right _ _
  · exact (h.level_of_notMem hx).le

theorem level_nonneg (x : X) : 0 ≤ h.level x := by
  have hS := h.pos
  by_cases hx : x ∈ e '' {p | A p + W p < 4 * S}
  · obtain ⟨p, hp, rfl⟩ := hx
    rw [h.level_apply hp]
    exact le_min (add_nonneg (h.fst_nonneg p) (h.snd_nonneg p)) (by linarith)
  · rw [h.level_of_notMem hx]
    linarith

/-- The points with a level less than `2 S` lie in the tube. -/
theorem exists_of_level_lt {x : X} (hx : h.level x < 2 * S) :
    ∃ p, A p + W p < 2 * S ∧ e p = x ∧ h.level x = A p + W p := by
  by_cases hx' : x ∈ e '' {p | A p + W p < 4 * S}
  · obtain ⟨p, hp, rfl⟩ := hx'
    rw [h.level_apply hp] at hx ⊢
    have h1 : A p + W p < 2 * S := by
      by_contra! h2
      rw [min_eq_right h2] at hx
      exact lt_irrefl _ hx
    exact ⟨p, h1, rfl, min_eq_left h1.le⟩
  · rw [h.level_of_notMem hx'] at hx
    exact absurd hx (lt_irrefl _)

theorem nhds_apply {p : P} (hp : A p + W p < 4 * S) : 𝓝 (e p) = map e (𝓝 p) := by
  refine le_antisymm (fun U hU => ?_) (h.continuousOn.continuousAt
    ((h.isOpen_ball _).mem_nhds hp))
  obtain ⟨O, hO, hOo, hpO⟩ := mem_nhds_iff.1 (inter_mem hU ((h.isOpen_ball (4 * S)).mem_nhds hp))
  exact mem_of_superset ((h.isOpen_image O (fun q hq => (hO hq).2) hOo).mem_nhds ⟨p, hpO, rfl⟩)
    (image_subset_iff.2 fun q hq => (hO hq).1)

/-- Every point lies in the open tube or in an open set of points with the level `2 S`. -/
theorem mem_or_eventually [T2Space X] (x : X) :
    (∃ p, A p + W p < 4 * S ∧ e p = x) ∨ ∀ᶠ z in 𝓝 x, h.level z = 2 * S := by
  by_cases hx : x ∈ e '' {p | A p + W p < 4 * S}
  · obtain ⟨p, hp, rfl⟩ := hx
    exact .inl ⟨p, hp, rfl⟩
  · refine .inr ?_
    have hS := h.pos
    have h1 : {p | A p + W p ≤ 2 * S} ⊆ {p | A p + W p < 4 * S} := fun p hp => by
      have : A p + W p ≤ 2 * S := hp
      change A p + W p < 4 * S
      linarith
    have h2 := ((h.isCompact_le (2 * S)).image_of_continuousOn (h.continuousOn.mono h1)).isClosed
    filter_upwards [h2.isOpen_compl.mem_nhds fun h3 => hx (image_mono h1 h3)] with z hz
    refine (h.level_le z).antisymm (not_lt.1 fun h3 => hz ?_)
    obtain ⟨p, hp, hpz, -⟩ := h.exists_of_level_lt h3
    exact ⟨p, hp.le, hpz⟩

theorem continuous_level [T2Space X] : Continuous h.level := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases h.mem_or_eventually x with ⟨p, hp, rfl⟩ | h1
  · rw [ContinuousAt, h.nhds_apply hp, tendsto_map'_iff, h.level_apply hp]
    have h2 : Tendsto (fun q => min (A q + W q) (2 * S)) (𝓝 p) (𝓝 (min (A p + W p) (2 * S))) :=
      ((h.continuous_fst.add h.continuous_snd).min continuous_const).tendsto p
    refine h2.congr' ?_
    filter_upwards [(h.isOpen_ball _).mem_nhds hp] with q hq using (h.level_apply hq).symm
  · exact continuousAt_const.congr (h1.mono fun _ hz => hz.symm)

theorem swap_mem {p : P} (hp : A p + W p < 4 * S) : A (τ p) + W (τ p) < 4 * S := by
  rw [h.fst_swap, h.snd_swap]
  linarith

theorem level_invol (hT : ∀ x, T (T x) = x) (x : X) : h.level (T x) = h.level x := by
  have key : ∀ x, h.level x < 2 * S → h.level (T x) = h.level x := fun x hx => by
    obtain ⟨p, hp, rfl, -⟩ := h.exists_of_level_lt hx
    have hp' : A p + W p < 4 * S := by linarith [h.pos]
    rw [← h.apply_swap p hp', h.level_apply (h.swap_mem hp'), h.level_apply hp', h.fst_swap,
      h.snd_swap, add_comm]
  rcases (h.level_le x).lt_or_eq with h1 | h1
  · exact key x h1
  · refine (h.level_le _).antisymm (not_lt.1 fun h2 => ?_) |>.trans h1.symm
    have h3 := key _ h2
    rw [hT] at h3
    linarith

theorem contract_mem {p : P} {c : ℝ} (hp : A p + W p < c) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    A (k t p) + W (k t p) < c := by
  rw [h.fst_contract, h.snd_contract]
  have := h.snd_nonneg p
  nlinarith [mul_nonneg ht this, mul_nonneg (mul_nonneg ht (sub_nonneg.2 ht')) this]

/-- **The contraction of the coordinate `w` in the tube.** -/
theorem exists_contraction [T2Space X] : ∃ K : C(X × I, X), (∀ x, K (x, 0) = x) ∧
    (∀ x t, h.level x = 2 * S → K (x, t) = x) ∧
    (∀ p, A p + W p < 4 * S → ∀ t : I, ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ K (e p, t) = e (k s p)) ∧
    ∀ p, A p + W p ≤ S → K (e p, 1) = e (k 1 p) := by
  classical
  have hS := h.pos
  let l : ℝ → ℝ := fun q => max 0 (min 1 (2 - q / S))
  have hl0 : ∀ q, 0 ≤ l q := fun q => le_max_left _ _
  have hl1 : ∀ q, l q ≤ 1 := fun q => max_le zero_le_one (min_le_left _ _)
  have hlS : l (2 * S) = 0 := by
    have : 2 - 2 * S / S = 0 := by field_simp; ring
    simp [l, this]
  let K : X × I → X := fun q => if hx : q.1 ∈ e '' {p | A p + W p < 4 * S} then
    e (k (q.2 * l (h.level q.1)) hx.choose) else q.1
  have hK : ∀ p, A p + W p < 4 * S → ∀ t : I, K (e p, t) = e (k (t * l (h.level (e p))) p) :=
    fun p hp t => by
      have h1 : e p ∈ e '' {p | A p + W p < 4 * S} := ⟨p, hp, rfl⟩
      have h2 : h1.choose = p := h.injOn h1.choose_spec.1 hp h1.choose_spec.2
      have h3 : K (e p, t) = e (k (t * l (h.level (e p))) h1.choose) := dite_eq_left h1
      rw [h3, h2]
  have hK2 : ∀ x (t : I), h.level x = 2 * S → K (x, t) = x := fun x t hx => by
    by_cases h1 : x ∈ e '' {p | A p + W p < 4 * S}
    · obtain ⟨p, hp, rfl⟩ := h1
      rw [hK p hp, hx, hlS, mul_zero, h.contract_zero]
    · exact dite_eq_right h1
  have hc : Continuous K := by
    refine continuous_iff_continuousAt.2 ?_
    rintro ⟨x, t⟩
    rcases h.mem_or_eventually x with ⟨p, hp, rfl⟩ | h1
    · have h2 : 𝓝 (e p, t) = map (Prod.map e id) (𝓝 (p, t)) := by
        rw [nhds_prod_eq, nhds_prod_eq, h.nhds_apply hp, ← Filter.prod_map_map_eq', map_id]
      rw [ContinuousAt, h2, tendsto_map'_iff, hK p hp]
      have h3 : ContinuousOn (fun q : P × I => e (k (q.2 * l (min (A q.1 + W q.1) (2 * S))) q.1))
          {q | A q.1 + W q.1 < 4 * S} := by
        refine h.continuousOn.comp (h.continuous_contract.comp (Continuous.prodMk ?_
          _root_.continuous_fst)).continuousOn fun q hq => ?_
        · have := h.continuous_fst
          have := h.continuous_snd
          fun_prop
        · exact h.contract_mem hq (mul_nonneg q.2.2.1 (hl0 _))
            ((mul_le_of_le_one_right q.2.2.1 (hl1 _)).trans q.2.2.2)
      have h4 : {q : P × I | A q.1 + W q.1 < 4 * S} ∈ 𝓝 (p, t) :=
        ((h.isOpen_ball _).preimage _root_.continuous_fst).mem_nhds hp
      have h5 := (h3.continuousAt h4).tendsto
      rw [h.level_apply hp]
      refine h5.congr' ?_
      filter_upwards [h4] with q hq
      exact ((hK q.1 hq q.2).trans (by rw [h.level_apply hq])).symm
    · have h2 : ∀ᶠ q : X × I in 𝓝 (x, t), h.level q.1 = 2 * S :=
        (_root_.continuous_fst.tendsto (x, t)).eventually h1
      exact _root_.continuous_fst.continuousAt.congr (h2.mono fun q hq => (hK2 q.1 q.2 hq).symm)
  refine ⟨⟨K, hc⟩, fun x => ?_, fun x t hx => hK2 x t hx, fun p hp t => ⟨_,
    mul_nonneg t.2.1 (hl0 _), (mul_le_of_le_one_right t.2.1 (hl1 _)).trans t.2.2,
    hK p hp t⟩, fun p hp => ?_⟩
  · by_cases h1 : x ∈ e '' {p | A p + W p < 4 * S}
    · obtain ⟨p, hp, rfl⟩ := h1
      refine (hK p hp 0).trans ?_
      rw [Icc.coe_zero, zero_mul, h.contract_zero]
    · exact dite_eq_right h1
  · have hp' : A p + W p < 4 * S := by linarith
    refine (hK p hp' 1).trans ?_
    have h1 : l (h.level (e p)) = 1 := by
      rw [h.level_apply hp', min_eq_left (by linarith)]
      have : (A p + W p) / S ≤ 1 := (div_le_one hS).2 hp
      simp only [l]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    rw [h1, Icc.coe_one, one_mul]

end IsTubeOf

end TopComb.OddFunctionTubes
