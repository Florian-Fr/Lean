module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.Combination
public import GeodesicComplexity.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.ContinuousMap.Basic

@[expose] public section

/-! # Embeddings of simplices (Lemma 2.1)

Lemma 2.1 of arXiv:2508.19362 builds an embedding of the simplex `Δ_{k+k'-1}` into a product
`Z × Y` from an embedding `p : T_k → Z` and a family `q(t)` of `k'` points of `Y`, affinely
independent for `t ∉ S_k` and all equal for `t ∈ S_k` (Definition 2.3 of the paper names `T_k`,
`S_k` and `D_{t,k'}`).

The simplex `Δ_{k+k'-1}` is `Δ (k + k' - 1)`, of points of `ℝ^(k + k')`; a point `x` of it is
written `(t, t')` with `t ∈ T_k` its first `k` coordinates and `t'` its last `k'`. The map is
`f (t, t') = (p t, ∑ᵢ (t'ᵢ / ∑ t') • q(t)ᵢ)`, written as
`q(t)₀ + ∑ᵢ (t'ᵢ / ∑ t') • (q(t)ᵢ - q(t)₀)` so that it is `(p t, y_t)` when `t' = 0`, that is,
when `t ∈ S_k`.

* `lemma_2_1`: Lemma 2.1, for a subset `Y` of any real normed space and any `k ≥ 0`.
-/

noncomputable section
namespace GeodesicComplexity

open Set Topology Filter

/-- `T_k`: the points of `ℝ^k` with nonnegative coordinates of sum at most `1`. -/
def T (k : ℕ) : Set (Fin k → ℝ) := {r | (∑ i, r i) ≤ 1 ∧ ∀ i, 0 ≤ r i}

/-- `S_k`: the points of `T_k` whose coordinates sum to `1`. -/
def S (k : ℕ) : Set (T k) := {t | ∑ i, t.1 i = 1}

/-- `D_{t,k'}`: the points of `Δ_{k+k'-1}` whose first `k` coordinates are `t`. -/
def D {k : ℕ} (t : T k) (k' : ℕ) : Set (Δ (k + k' - 1)) :=
  {x | ∀ i : Fin k, x.1 ⟨i, by omega⟩ = t.1 i}

namespace SimplexEmbedding

variable {k k' : ℕ}

/-- The first `k` coordinates of a point of `ℝ^(k + k')`. -/
def head (x : Fin (k + k') → ℝ) : Fin k → ℝ := fun i => x (Fin.castAdd k' i)

/-- The last `k'` coordinates of a point of `ℝ^(k + k')`. -/
def tail (x : Fin (k + k') → ℝ) : Fin k' → ℝ := fun i => x (Fin.natAdd k i)

lemma sum_head_add_sum_tail (x : Fin (k + k') → ℝ) :
    ∑ i, head x i + ∑ i, tail x i = ∑ i, x i :=
  (Fin.sum_univ_add x).symm

lemma tail_nonneg {x : Fin (k + k') → ℝ} (hx : (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1) (i : Fin k') :
    0 ≤ tail x i := hx.1 _

lemma head_nonneg {x : Fin (k + k') → ℝ} (hx : (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1) (i : Fin k) :
    0 ≤ head x i := hx.1 _

lemma sum_tail_eq {x : Fin (k + k') → ℝ} (hx : (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1) :
    ∑ i, tail x i = 1 - ∑ i, head x i := by
  have := sum_head_add_sum_tail x
  rw [hx.2] at this
  linarith

lemma head_mem_T {x : Fin (k + k') → ℝ} (hx : (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1) :
    head x ∈ T k := by
  refine ⟨?_, head_nonneg hx⟩
  have h1 := sum_tail_eq hx
  have h2 : 0 ≤ ∑ i, tail x i := Finset.sum_nonneg fun i _ => tail_nonneg hx i
  linarith

lemma ext_head_tail {x y : Fin (k + k') → ℝ} (h₁ : head x = head y) (h₂ : tail x = tail y) :
    x = y := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact congrFun h₁ j
  · exact congrFun h₂ j

lemma tail_eq_zero_of_sum {x : Fin (k + k') → ℝ} (hx : (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1)
    (h : ∑ i, tail x i = 0) : tail x = 0 := by
  funext i
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => tail_nonneg hx j).1 h i (Finset.mem_univ _)

/-- A point of `Δ_{k+k'}` as a vector of `ℝ^(k + (k' + 1))`. -/
abbrev vec (x : Δ (k + k')) : Fin (k + (k' + 1)) → ℝ := x.1

lemma vec_mem (x : Δ (k + k')) : (∀ j, 0 ≤ vec x j) ∧ ∑ j, vec x j = 1 := x.2

/-- The first `k` coordinates of a point of `Δ_{k+k'}`, as a point of `T_k`. -/
def headT (x : Δ (k + k')) : T k := ⟨head (vec x), head_mem_T (vec_mem x)⟩

lemma continuous_headT : Continuous (headT : Δ (k + k') → T k) := by
  change Continuous fun x : Δ (k + k') => (⟨head (vec x), head_mem_T (vec_mem x)⟩ : T k)
  have : Continuous fun x : Δ (k + k') => fun i => vec x (Fin.castAdd (k' + 1) i) :=
    continuous_pi fun i => (continuous_apply (Fin.castAdd (k' + 1) i)).comp' continuous_subtype_val
  exact this.subtype_mk _

lemma continuous_tail : Continuous fun x : Δ (k + k') => tail (vec x) :=
  show Continuous fun x : Δ (k + k') => fun i => vec x (Fin.natAdd k i) from
  continuous_pi fun i => (continuous_apply (Fin.natAdd k i)).comp' continuous_subtype_val

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second factor of the embedding of Lemma 2.1, for `k' + 1` points. -/
def snd (q : T k → Fin (k' + 1) → E) (x : Δ (k + k')) : E :=
  q (headT x) 0 + ∑ i, (tail (vec x) i / ∑ j, tail (vec x) j) • (q (headT x) i - q (headT x) 0)

/-- When the weights sum to `1`, `snd` is the affine combination of the points. -/
lemma snd_eq_sum (q : T k → Fin (k' + 1) → E) (x : Δ (k + k'))
    (hs : ∑ j, tail (vec x) j ≠ 0) :
    snd q x = ∑ i, (tail (vec x) i / ∑ j, tail (vec x) j) • q (headT x) i := by
  have hw : ∑ i, tail (vec x) i / ∑ j, tail (vec x) j = 1 := by
    rw [← Finset.sum_div, div_self hs]
  simp only [snd, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]
  abel

lemma weight_nonneg {x : Fin (k + k') → ℝ} (hx : (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1) (i : Fin k') :
    0 ≤ tail x i / ∑ j, tail x j :=
  div_nonneg (tail_nonneg hx i) (Finset.sum_nonneg fun j _ => tail_nonneg hx j)

lemma weight_le_one {x : Fin (k + k') → ℝ} (hx : (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1) (i : Fin k') :
    tail x i / ∑ j, tail x j ≤ 1 := by
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => tail_nonneg hx j)
    with h | h
  · rw [← h, div_zero]; exact zero_le_one
  · rw [div_le_one h]
    exact Finset.single_le_sum (fun j _ => tail_nonneg hx j) (Finset.mem_univ i)

lemma continuous_snd (q : T k → Fin (k' + 1) → E) (hq : Continuous q)
    (hq₂ : ∀ t ∈ S k, ∀ i, q t i = q t 0) :
    Continuous (snd q) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hQ : Continuous fun x : Δ (k + k') => q (headT x) :=
    hq.comp continuous_headT
  have hQi : ∀ i, Continuous fun x : Δ (k + k') => q (headT x) i :=
    fun i => (continuous_apply i).comp hQ
  have hsum : Continuous fun x : Δ (k + k') => ∑ j, tail (vec x) j :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_tail
  by_cases hs : ∑ j, tail (vec x) j = 0
  · -- `t ∈ S_k`: squeeze `snd` between `q(t)₀` and a bound that vanishes at `x`
    have hS : headT x ∈ S k := by
      have := sum_tail_eq (vec_mem x)
      change ∑ i, head (vec x) i = 1
      linarith
    have hx : snd q x = q (headT x) 0 := by
      simp [snd, hq₂ _ hS]
    rw [ContinuousAt, hx, tendsto_iff_norm_sub_tendsto_zero]
    let b : Δ (k + k') → ℝ := fun y =>
      ‖q (headT y) 0 - q (headT x) 0‖ + ∑ i, ‖q (headT y) i - q (headT y) 0‖
    have hb : Continuous b :=
      ((hQi 0).sub continuous_const).norm.add
        (continuous_finsetSum _ fun i _ => ((hQi i).sub (hQi 0)).norm)
    have hb0 : b x = 0 := by simp [b, hq₂ _ hS]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) (hb0 ▸ hb.tendsto x)
    calc ‖snd q y - q (headT x) 0‖
        = ‖(q (headT y) 0 - q (headT x) 0) +
            ∑ i, (tail (vec y) i / ∑ j, tail (vec y) j) • (q (headT y) i - q (headT y) 0)‖ := by
          congr 1; simp only [snd]; abel
      _ ≤ ‖q (headT y) 0 - q (headT x) 0‖ +
            ∑ i, ‖(tail (vec y) i / ∑ j, tail (vec y) j) • (q (headT y) i - q (headT y) 0)‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ b y := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
          rw [norm_smul, Real.norm_of_nonneg (weight_nonneg (vec_mem y) i)]
          exact mul_le_of_le_one_left (norm_nonneg _) (weight_le_one (vec_mem y) i)
  · have hw : ∀ i, ContinuousAt (fun y : Δ (k + k') =>
        tail (vec y) i / ∑ j, tail (vec y) j) x := fun i =>
      (((continuous_apply i).comp continuous_tail).continuousAt).div hsum.continuousAt hs
    exact ((hQi 0).continuousAt).add (tendsto_finsetSum _ fun i _ =>
      (hw i).smul (((hQi i).sub (hQi 0)).continuousAt))

lemma snd_mem_convexHull (q : T k → Fin (k' + 1) → E)
    (hq₂ : ∀ t ∈ S k, ∀ i, q t i = q t 0) (x : Δ (k + k')) :
    snd q x ∈ convexHull ℝ (range (q (headT x))) := by
  by_cases hs : ∑ j, tail (vec x) j = 0
  · have hS : headT x ∈ S k := by
      have := sum_tail_eq (vec_mem x)
      change ∑ i, head (vec x) i = 1
      linarith
    have hx : snd q x = q (headT x) 0 := by
      simp [snd, hq₂ _ hS]
    rw [hx]
    exact subset_convexHull ℝ _ (mem_range_self 0)
  · rw [snd_eq_sum q x hs]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => weight_nonneg (vec_mem x) i) ?_
      (fun i _ => subset_convexHull ℝ _ (mem_range_self i))
    rw [← Finset.sum_div, div_self hs]

lemma snd_injective_of_headT_eq (q : T k → Fin (k' + 1) → E)
    (hq₁ : ∀ t ∉ S k, AffineIndependent ℝ (q t))
    {x y : Δ (k + k')} (hxy : headT x = headT y)
    (h : snd q x = snd q y) : x = y := by
  have hh : head (vec x) = head (vec y) := congrArg Subtype.val hxy
  have hsum : ∑ j, tail (vec x) j = ∑ j, tail (vec y) j := by
    rw [sum_tail_eq (vec_mem x), sum_tail_eq (vec_mem y), hh]
  apply Subtype.ext
  change vec x = vec y
  refine ext_head_tail hh ?_
  by_cases hs : ∑ j, tail (vec x) j = 0
  · rw [tail_eq_zero_of_sum (vec_mem x) hs, tail_eq_zero_of_sum (vec_mem y) (hsum ▸ hs)]
  · have hS : headT x ∉ S k := by
      intro hS
      apply hs
      have := sum_tail_eq (vec_mem x)
      change ∑ i, head (vec x) i = 1 at hS
      linarith
    have hai := hq₁ _ hS
    rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq] at hai
    have hw1 : ∀ z : Δ (k + k'), ∑ j, tail (vec z) j ≠ 0 →
        ∑ i, tail (vec z) i / ∑ j, tail (vec z) j = 1 := fun z hz => by
      rw [← Finset.sum_div, div_self hz]
    have key := hai _ _ (hw1 x hs) (hw1 y (hsum ▸ hs)) (by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ (hw1 x hs),
        Finset.affineCombination_eq_linear_combination _ _ _ (hw1 y (hsum ▸ hs)),
        ← snd_eq_sum q x hs, hxy, ← snd_eq_sum q y (hsum ▸ hs), ← h])
    funext i
    have := congrFun key i
    rw [← hsum] at this
    exact (div_left_inj₀ hs).1 this

/-- The point `(t, t')` of `Δ_{k+k'}` with `t ∈ T_k` and `t'` nonnegative of sum `1 - ∑ t`. -/
def mk (t : T k) (t' : Fin (k' + 1) → ℝ) (h₀ : ∀ i, 0 ≤ t' i)
    (h₁ : ∑ i, t' i = 1 - ∑ i, t.1 i) : Δ (k + k') :=
  ⟨(Fin.append t.1 t' : Fin (k + (k' + 1)) → ℝ), by
    refine ⟨fun i => Fin.addCases (m := k) (n := k' + 1) (fun j => by simpa using t.2.2 j)
      (fun j => by simpa using h₀ j) i, ?_⟩
    change ∑ i : Fin (k + (k' + 1)), Fin.append t.1 t' i = 1
    rw [Fin.sum_univ_add]; simp [h₁]⟩

lemma head_mk (t : T k) (t' : Fin (k' + 1) → ℝ) (h₀ h₁) : head (vec (mk t t' h₀ h₁)) = t.1 := by
  funext i; simp [mk, head, vec]

lemma tail_mk (t : T k) (t' : Fin (k' + 1) → ℝ) (h₀ h₁) : tail (vec (mk t t' h₀ h₁)) = t' := by
  funext i; simp [mk, tail, vec]

lemma headT_mk (t : T k) (t' : Fin (k' + 1) → ℝ) (h₀ h₁) : headT (mk t t' h₀ h₁) = t :=
  Subtype.ext (head_mk t t' h₀ h₁)

end SimplexEmbedding

open SimplexEmbedding in
/-- **Lemma 2.1.** Let `p : T_k → Z` be an embedding and `q : T_k → E^{k'}` continuous, where
`Y` is a subset of a real normed space `E`, such that for `t ∉ S_k` the points `q(t)` are
affinely independent with convex hull in `Y`, and for `t ∈ S_k` they all equal one point
`y_t ∈ Y`. Then there is an embedding `f : Δ_{k+k'-1} → Z × Y` such that `f` has first factor
`p t` on `D_{t,k'}` and the second factor of `f (D_{t,k'})` is the convex hull of `q(t)`. -/
theorem lemma_2_1 {Z : Type*} [TopologicalSpace Z] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Y : Set E} {k k' : ℕ} (hk' : 0 < k') (p : C(T k, Z))
    (hp : IsEmbedding p) (q : C(T k, Fin k' → E))
    (hq₁ : ∀ t ∉ S k, AffineIndependent ℝ (q t) ∧ convexHull ℝ (range (q t)) ⊆ Y)
    (hq₂ : ∀ t ∈ S k, ∃ y ∈ Y, q t = fun _ => y) :
    ∃ f : C(Δ (k + k' - 1), Z × Y), IsEmbedding f ∧
      (∀ t x, x ∈ D t k' → (f x).1 = p t) ∧
      ∀ t, (fun x => ((f x).2 : E)) '' D t k' = convexHull ℝ (range (q t)) := by
  obtain ⟨k', rfl⟩ : ∃ m, k' = m + 1 := ⟨k' - 1, by omega⟩
  have hq₂' : ∀ t ∈ S k, ∀ i, q t i = q t 0 := fun t ht i => by
    obtain ⟨y, -, hy⟩ := hq₂ t ht
    rw [hy]
  have hY : ∀ x, snd q x ∈ Y := fun x => by
    by_cases hS : headT x ∈ S k
    · obtain ⟨y, hy, hqy⟩ := hq₂ _ hS
      have := snd_mem_convexHull q hq₂' x
      rw [hqy] at this
      have hr : range (fun _ : Fin (k' + 1) => y) = {y} := range_const
      rw [hr, convexHull_singleton] at this
      rw [mem_singleton_iff.1 this]; exact hy
    · exact (hq₁ _ hS).2 (snd_mem_convexHull q hq₂' x)
  have hcont : Continuous (snd q) := continuous_snd q q.continuous hq₂'
  -- the map `x ↦ (t, f₂ x)` into the Hausdorff space `T_k × Y`
  let g : Δ (k + k') → T k × Y := fun x => (headT x, ⟨snd q x, hY x⟩)
  have hgc : Continuous g := continuous_headT.prodMk (hcont.subtype_mk hY)
  have hgi : Function.Injective g := fun x y h => by
    simp only [g, Prod.mk.injEq, Subtype.mk.injEq] at h
    exact snd_injective_of_headT_eq q (fun t ht => (hq₁ t ht).1) h.1 h.2
  have hge : IsEmbedding g := (hgc.isClosedEmbedding hgi).isEmbedding
  refine ⟨⟨Prod.map p id ∘ g, (p.continuous.prodMap continuous_id).comp hgc⟩,
    (hp.prodMap IsEmbedding.id).comp hge, ?_, ?_⟩
  · intro t x hx
    change p (headT x) = p t
    congr 1
    exact Subtype.ext (funext hx)
  · intro t
    change (fun x => snd q x) '' D t (k' + 1) = _
    have hD : ∀ x ∈ D t (k' + 1), headT x = t := fun x hx => Subtype.ext (funext hx)
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have := snd_mem_convexHull q hq₂' x
      rwa [hD x hx] at this
    · intro z hz
      by_cases hS : t ∈ S k
      · have hsum : ∑ i, (0 : Fin (k' + 1) → ℝ) i = 1 - ∑ i, t.1 i := by
          have : ∑ i, t.1 i = 1 := hS
          simp [this]
        refine ⟨mk t 0 (fun _ => le_rfl) hsum, fun i => ?_, ?_⟩
        · exact congrFun (head_mk t 0 _ hsum) i
        · obtain ⟨y, -, hqy⟩ := hq₂ t hS
          rw [hqy, range_const, convexHull_singleton, mem_singleton_iff] at hz
          simp [snd, headT_mk, tail_mk, hqy, hz]
      · rw [convexHull_range_eq_exists_affineCombination] at hz
        obtain ⟨s, w, hw0, hw1, rfl⟩ := hz
        classical
        set w' : Fin (k' + 1) → ℝ := (s : Set (Fin (k' + 1))).indicator w with hw'
        have hw'0 : ∀ i, 0 ≤ w' i := fun i => by
          by_cases hi : i ∈ s <;> simp [w', hi, hw0]
        have hw'1 : ∑ i, w' i = 1 := by
          simpa [w', Finset.sum_indicator_subset _ s.subset_univ] using hw1
        have hc : 0 < 1 - ∑ i, t.1 i := by
          have : ∑ i, t.1 i ≠ 1 := hS
          exact sub_pos.2 (lt_of_le_of_ne t.2.1 this)
        have hsum : ∑ i, (1 - ∑ i, t.1 i) * w' i = 1 - ∑ i, t.1 i := by
          rw [← Finset.mul_sum, hw'1, mul_one]
        refine ⟨mk t (fun i => (1 - ∑ i, t.1 i) * w' i)
          (fun i => mul_nonneg hc.le (hw'0 i)) hsum, fun i => congrFun (head_mk t _ _ hsum) i, ?_⟩
        have hs0 : ∑ j, tail (vec (mk t (fun i => (1 - ∑ i, t.1 i) * w' i)
            (fun i => mul_nonneg hc.le (hw'0 i)) hsum)) j ≠ 0 := by
          rw [tail_mk, hsum]; exact hc.ne'
        beta_reduce
        rw [snd_eq_sum q _ hs0, Finset.affineCombination_indicator_subset _ _ s.subset_univ,
          Finset.affineCombination_eq_linear_combination _ _ _ hw'1]
        simp only [tail_mk, headT_mk, hsum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_div_cancel_left₀ _ hc.ne']

end GeodesicComplexity
