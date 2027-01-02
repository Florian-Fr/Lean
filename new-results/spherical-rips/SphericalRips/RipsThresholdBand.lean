import SphericalRips.RipsLift
import SphericalRips.RipsCircuits
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Pentagon threshold: balancing polytopes of `d + 3` points in the no-small-circuit band

Setting of Section `sec:pentagon` of the manuscript (`SphericalRips.tex`): `q = d + 3`
unit vectors `x_i ∈ ℝ^d` with pairwise inner products at least `-α`, where
`0 < α < 1/(d-1)`.  By Lemma `lem:norm` (`wsum_ne_zero`) every positive dependence
uses at least `d + 1` points (`support_card`), so a balanced probability vector has at most two
zero coordinates (`no_three_zeros`).

We set up the plane of the balancing polytope `P(X)` as the space of variations
`V₀ = {v : ∑ vᵢ = 0, ∑ vᵢ xᵢ = 0}` (`V0`), of dimension at least two (`two_le_finrank_V0`),
and prove the basic vertex lemma (`eq_zero_of_vertex`): a variation vanishing at the two zero
coordinates of a balanced probability vector vanishes.  This gives uniqueness of vertices and,
with the dimension count, that the two coordinates of a vertex are independent on `V₀`
(`exists_of_inj`, the manuscript's "the plane of `P(X)` is parametrized by two coordinates").
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The standing hypotheses of Section `sec:pentagon`: `d + 3` unit vectors in `ℝ^d` with
closed pair bound `-α`, `0 < α`, `α (d - 1) < 1` (diameter below `ζ_{n-1}`, `n = d - 1`). -/
structure BandConfig (x : ι → Eu d) (α : ℝ) : Prop where
  unit : IsUnit x
  card : Fintype.card ι = d + 3
  pos : 0 < α
  band : α * ((d : ℝ) - 1) < 1
  pair : PairBound x α

/-- A vertex of the balancing polytope: a balanced probability vector with two zero
coordinates. -/
def IsVertex (x : ι → Eu d) (p : ι → ℝ) : Prop :=
  Balanced x p ∧ ∃ a b, a ≠ b ∧ p a = 0 ∧ p b = 0

variable {x : ι → Eu d} {α : ℝ}

/-- Lemma `lem:norm`: a nonnegative dependence with positive sum uses at least `d + 1`
points. -/
theorem BandConfig.support_card (hB : BandConfig x α) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hpos : 0 < ∑ i, p i) (hbal : ∑ i, p i • x i = 0) :
    d + 1 ≤ (univ.filter fun i => p i ≠ 0).card := by
  by_contra hlt
  push Not at hlt
  set s := univ.filter fun i => p i ≠ 0 with hs
  set P := ∑ i, p i
  have hsumS : ∑ i ∈ s, p i = P := sum_filter_ne_zero _
  have hvecS : ∑ i ∈ s, p i • x i = ∑ i, p i • x i :=
    sum_filter_of_ne fun i _ h => by intro h0; rw [h0, zero_smul] at h; exact h rfl
  have key := wsum_ne_zero (ι := s) (fun k => x k) (fun k => hB.unit k) hB.pos.le ?_
    (fun k l hkl => hB.pair k l (fun e => hkl (Subtype.ext e))) (fun k => p k / P)
    (fun k => div_nonneg (hp0 k) hpos.le) ?_
  · apply key
    rw [show (∑ k : s, (p k / P) • x k) = P⁻¹ • ∑ i ∈ s, p i • x i by
      rw [smul_sum, ← sum_coe_sort s]; exact sum_congr rfl fun k _ => by
        rw [smul_smul, div_eq_inv_mul]]
    rw [hvecS, hbal, smul_zero]
  · rw [Fintype.card_coe]
    have : ((s.card : ℕ) : ℝ) ≤ d := by exact_mod_cast (by omega : s.card ≤ d)
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right this 1) hB.pos.le
    linarith [hB.band]
  · rw [← sum_div, sum_coe_sort s (fun i => p i), hsumS, div_self hpos.ne']

/-- At most two zero coordinates. -/
theorem BandConfig.no_three_zeros (hB : BandConfig x α) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hpos : 0 < ∑ i, p i) (hbal : ∑ i, p i • x i = 0) {a b c : ι} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : p a = 0) (hb : p b = 0) (hc : p c = 0) : False := by
  have h1 := hB.support_card hp0 hpos hbal
  have hsub : (univ.filter fun i => p i ≠ 0) ⊆ univ \ {a, b, c} := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or]
    exact ⟨fun h => hi (h ▸ ha), fun h => hi (h ▸ hb), fun h => hi (h ▸ hc)⟩
  have h2 := card_le_card hsub
  rw [card_sdiff_of_subset (subset_univ _), card_univ, hB.card,
    card_insert_of_notMem (by simp [hab, hac]), card_pair hbc] at h2
  omega

omit [DecidableEq ι] in
theorem Balanced.sum_pos {p : ι → ℝ} (hp : Balanced x p) : 0 < ∑ i, p i := by
  rw [hp.2.1]; exact one_pos

/-! ## The plane of the balancing polytope -/

/-- The augmented linear map `v ↦ (∑ vᵢ xᵢ, ∑ vᵢ)`. -/
def augMap (x : ι → Eu d) : (ι → ℝ) →ₗ[ℝ] Eu d × ℝ :=
  LinearMap.prod (Fintype.linearCombination ℝ x) (Fintype.linearCombination ℝ fun _ => (1 : ℝ))

/-- The space of variations of balancing weights, `V₀ = ker(v ↦ (∑ vᵢ xᵢ, ∑ vᵢ))`. -/
def V0 (x : ι → Eu d) : Submodule ℝ (ι → ℝ) := LinearMap.ker (augMap x)

omit [DecidableEq ι] in
theorem mem_V0 {v : ι → ℝ} : v ∈ V0 x ↔ ∑ i, v i • x i = 0 ∧ ∑ i, v i = 0 := by
  simp [V0, augMap, Fintype.linearCombination_apply]

omit [DecidableEq ι] in
theorem BandConfig.two_le_finrank_V0 (hB : BandConfig x α) : 2 ≤ Module.finrank ℝ (V0 x) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (augMap x)
  have h2 : Module.finrank ℝ (LinearMap.range (augMap x)) ≤ d + 1 := by
    have := Submodule.finrank_le (LinearMap.range (augMap x))
    rwa [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self] at this
  rw [Module.finrank_fintype_fun_eq_card, hB.card] at h1
  change _ ≤ Module.finrank ℝ (LinearMap.ker (augMap x))
  omega

omit [DecidableEq ι] in
theorem Balanced.sub_mem_V0 {p p' : ι → ℝ} (hp : Balanced x p) (hp' : Balanced x p') :
    p - p' ∈ V0 x := by
  rw [mem_V0]
  simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, hp.2.2, hp'.2.2, hp.2.1, hp'.2.1,
    sub_self, and_self]

omit [DecidableEq ι] in
/-- Moving along a variation until a new coordinate vanishes. -/
theorem exists_new_zero {p v : ι → ℝ} (hp : Balanced x p) (hv : v ∈ V0 x) (hv0 : v ≠ 0) :
    ∃ t : ℝ, Balanced x (p + t • v) ∧ ∃ k, v k < 0 ∧ (p + t • v) k = 0 := by
  rw [mem_V0] at hv
  obtain ⟨k₀, hk₀⟩ : ∃ k, v k < 0 := by
    by_contra h; push Not at h
    apply hv0; funext i
    have := (sum_eq_zero_iff_of_nonneg fun j _ => h j).mp hv.2 i (mem_univ _)
    exact this
  set s := univ.filter fun k => v k < 0
  have hs : s.Nonempty := ⟨k₀, by simp [s, hk₀]⟩
  obtain ⟨k, hk, hmin⟩ := s.exists_min_image (fun k => p k / (-v k)) hs
  simp only [s, mem_filter, mem_univ, true_and] at hk
  set t := p k / (-v k)
  have hvk : 0 < -v k := by linarith
  have ht0 : 0 ≤ t := div_nonneg (hp.1 k) hvk.le
  refine ⟨t, ⟨fun i => ?_, ?_, ?_⟩, k, hk, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : v i < 0
    · have := hmin i (by simp [s, hi])
      have hvi : 0 < -v i := by linarith
      rw [le_div_iff₀ hvi] at this
      nlinarith
    · push Not at hi; nlinarith [hp.1 i]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hv.2,
      mul_zero, add_zero, hp.2.1]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, sum_add_distrib, mul_smul,
      ← smul_sum, hv.1, smul_zero, add_zero, hp.2.2]
  · have hvk0 : v k ≠ 0 := by linarith
    show p k + p k / -v k * v k = 0
    rw [div_mul_eq_mul_div, mul_div_assoc, div_neg, div_self hvk0]; ring

/-- **The vertex lemma.**  A variation vanishing at the two zero coordinates of a balanced
probability vector is zero. -/
theorem BandConfig.eq_zero_of_vertex (hB : BandConfig x α) {p : ι → ℝ} (hp : Balanced x p)
    {a b : ι} (hab : a ≠ b) (ha : p a = 0) (hb : p b = 0) {v : ι → ℝ} (hv : v ∈ V0 x)
    (hva : v a = 0) (hvb : v b = 0) : v = 0 := by
  by_contra hv0
  obtain ⟨t, hbal, k, hk, hzero⟩ := exists_new_zero hp hv hv0
  have hka : k ≠ a := fun h => by rw [h, hva] at hk; exact lt_irrefl _ hk
  have hkb : k ≠ b := fun h => by rw [h, hvb] at hk; exact lt_irrefl _ hk
  exact hB.no_three_zeros hbal.1 hbal.sum_pos hbal.2.2 hab hka.symm hkb.symm
    (by simp [ha, hva]) (by simp [hb, hvb]) hzero

/-- Vertices are determined by their two zero coordinates. -/
theorem BandConfig.vertex_unique (hB : BandConfig x α) {p p' : ι → ℝ} (hp : Balanced x p)
    (hp' : Balanced x p') {a b : ι} (hab : a ≠ b) (ha : p a = 0) (hb : p b = 0)
    (ha' : p' a = 0) (hb' : p' b = 0) : p = p' := by
  have := hB.eq_zero_of_vertex hp hab ha hb (hp'.sub_mem_V0 hp) (by simp [ha, ha'])
    (by simp [hb, hb'])
  exact (sub_eq_zero.mp this).symm

/-- Injectivity of two coordinates on `V₀`. -/
def InjPair (x : ι → Eu d) (j k : ι) : Prop :=
  ∀ v ∈ V0 x, v j = 0 → v k = 0 → v = 0

omit [DecidableEq ι] in
/-- Two coordinates injective on `V₀` are also surjective (dimension count). -/
theorem BandConfig.exists_of_inj (hB : BandConfig x α) {j k : ι} (hjk : InjPair x j k)
    (s t : ℝ) : ∃ v ∈ V0 x, v j = s ∧ v k = t := by
  let φ : V0 x →ₗ[ℝ] (Fin 2 → ℝ) :=
    (LinearMap.pi ![LinearMap.proj j, LinearMap.proj k]).comp (V0 x).subtype
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 := congrFun hv 0; have h1 := congrFun hv 1
    simp [φ] at h0 h1
    exact Subtype.ext (hjk v v.2 h0 h1)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun] at hle
  have heq : Module.finrank ℝ (V0 x) = Module.finrank ℝ (Fin 2 → ℝ) := by
    rw [Module.finrank_fin_fun]; have := hB.two_le_finrank_V0; omega
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinj
  obtain ⟨v, hv⟩ := hsurj ![s, t]
  refine ⟨v, v.2, ?_, ?_⟩
  · have := congrFun hv 0; simpa [φ] using this
  · have := congrFun hv 1; simpa [φ] using this

/-- The two zero coordinates of a vertex are injective on `V₀`. -/
theorem BandConfig.injPair_of_vertex (hB : BandConfig x α) {p : ι → ℝ} (hp : Balanced x p)
    {a b : ι} (hab : a ≠ b) (ha : p a = 0) (hb : p b = 0) : InjPair x a b :=
  fun _ hv hva hvb => hB.eq_zero_of_vertex hp hab ha hb hv hva hvb

end SphericalRips
