module

public import TopComb.Expansion.KuhnGrid
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The standard triangulation of `ℝⁿ`

The standard triangulation of `ℝⁿ` (Freudenthal, Kuhn) has the vertex set `ℤⁿ`; its simplices are
the finite chains of integer points for which the difference of any two is a vector with
coordinates in `{0, 1}`, up to sign. This is the abstract simplicial complex
`standardTriangulation n`, whose nonempty faces are those of `TopComb.Expansion.kuhnGrid n`. Here it
is shown that these simplices triangulate `ℝⁿ`: the map
`|standardTriangulation n| → ℝⁿ`, `∑ᵥ tᵥ v ↦ ∑ᵥ tᵥ v`, which is affine on each simplex and the
identity on the vertices, is a homeomorphism (`standardRealizationHomeomorph`).

* *Surjectivity* (`exists_chain_weights`): a function `r : Fin n → [0, 1]` is a convex combination
  of indicator functions of a chain of sets, by induction on the number of positive values.
* *Injectivity* (`sum_filter_eq`): let `x = ∑ᵤ tᵤ u` with the support of `t` in a simplex. The sum
  of the weights `tᵤ` with `uᵢ ≥ vᵢ` is `xᵢ - vᵢ + 1`, cut off to `[0, 1]`; the sum of the weights
  with `u ≥ v` is the least of these numbers (or `1`), because the support is a chain. So `x`
  determines all sums `∑_{u ≥ v} tᵤ`, and these determine `t`.
* *The inverse is continuous*, because every bounded set of `ℝⁿ` meets the images of finitely many
  simplices only.
-/

@[expose] public section

noncomputable section

open Finset TauCeti TauCeti.SetLike AbstractSimplicialComplex

namespace TopComb.PeriodicTriangulations

variable {n : ℕ}

/-- **The standard triangulation of `ℝⁿ`** as an abstract simplicial complex on `ℤⁿ`: the simplices
are the nonempty finite sets in which any two points `u`, `v` satisfy `u ≤ v ≤ u + 1` or
`v ≤ u ≤ v + 1`. -/
def standardTriangulation (n : ℕ) : AbstractSimplicialComplex (Fin n → ℤ) where
  faces := {s | s.Nonempty ∧ s ∈ Expansion.kuhnGrid n}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, Expansion.kuhnGrid_down _ hs.2 _ hts⟩⟩
  singleton_mem v := by
    refine ⟨singleton_nonempty v, fun u hu w hw => Or.inl ?_⟩
    rw [mem_singleton.1 hu, mem_singleton.1 hw]
    exact ⟨le_rfl, fun i => by simp⟩

theorem mem_standardTriangulation {s : Finset (Fin n → ℤ)} : s ∈ standardTriangulation n ↔
    s.Nonempty ∧ ∀ u ∈ s, ∀ v ∈ s, (u ≤ v ∧ v ≤ u + 1) ∨ (v ≤ u ∧ u ≤ v + 1) := Iff.rfl

/-- Two points of a simplex differ by at most one in each coordinate. -/
theorem sub_le_one {s : Finset (Fin n → ℤ)} (hs : s ∈ standardTriangulation n)
    {u v : Fin n → ℤ} (hu : u ∈ s) (hv : v ∈ s) (i : Fin n) : u i ≤ v i + 1 := by
  rcases hs.2 u hu v hv with h | h
  · exact (h.1 i).trans (by simp)
  · exact h.2 i

/-- A simplex is a chain. -/
theorem le_total_of_mem {s : Finset (Fin n → ℤ)} (hs : s ∈ standardTriangulation n)
    {u v : Fin n → ℤ} (hu : u ∈ s) (hv : v ∈ s) : u ≤ v ∨ v ≤ u :=
  (hs.2 u hu v hv).imp And.left And.left

/-! ### Injectivity -/

/-- The mass of the points with `i`-th coordinate at least `a`, for a convex combination of points
of a simplex. -/
theorem sum_filter_eq {s : Finset (Fin n → ℤ)} (hs : s ∈ standardTriangulation n)
    {t : (Fin n → ℤ) → ℝ} (h₀ : ∀ u ∈ s, 0 ≤ t u) (h₁ : ∑ u ∈ s, t u = 1) (i : Fin n) (a : ℤ) :
    ∑ u ∈ s with a ≤ u i, t u = max 0 (min 1 (∑ u ∈ s, t u * u i - a + 1)) := by
  have hle : ∀ b : ℝ, (∀ u ∈ s, b ≤ (u i : ℝ)) → b ≤ ∑ u ∈ s, t u * u i := fun b hb => by
    calc b = ∑ u ∈ s, t u * b := by rw [← sum_mul, h₁, one_mul]
      _ ≤ _ := sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hb u hu) (h₀ u hu)
  have hge : ∀ b : ℝ, (∀ u ∈ s, (u i : ℝ) ≤ b) → ∑ u ∈ s, t u * u i ≤ b := fun b hb => by
    calc _ ≤ ∑ u ∈ s, t u * b :=
          sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hb u hu) (h₀ u hu)
      _ = b := by rw [← sum_mul, h₁, one_mul]
  by_cases hA : ∀ u ∈ s, a ≤ u i
  · rw [filter_true_of_mem hA, h₁]
    have := hle a fun u hu => by exact_mod_cast hA u hu
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  push Not at hA
  obtain ⟨u₀, hu₀, h₀'⟩ := hA
  by_cases hB : ∀ u ∈ s, u i < a
  · rw [filter_false_of_mem fun u hu => not_le.2 (hB u hu), sum_empty]
    have := hge (a - 1) fun u hu => by exact_mod_cast Int.le_sub_one_of_lt (hB u hu)
    rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
  push Not at hB
  obtain ⟨u₁, hu₁, h₁'⟩ := hB
  have hval : ∀ u ∈ s, a - 1 ≤ u i ∧ u i ≤ a := fun u hu => by
    have := sub_le_one hs hu hu₀ i
    have := sub_le_one hs hu₁ hu i
    omega
  have hsum : ∑ u ∈ s with a ≤ u i, t u = ∑ u ∈ s, t u * u i - a + 1 := by
    have : ∑ u ∈ s, t u * u i - a + 1 = ∑ u ∈ s, t u * ((u i : ℝ) - a + 1) := by
      simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, h₁, one_mul,
        mul_one]
    rw [this, sum_filter]
    refine sum_congr rfl fun u hu => ?_
    obtain ⟨h, h'⟩ := hval u hu
    split_ifs with hc
    · rw [le_antisymm h' hc]; ring
    · have : u i = a - 1 := by omega
      rw [this]; push_cast; ring
  rw [← hsum, min_eq_right, max_eq_right]
  · exact sum_nonneg fun u hu => h₀ u (mem_filter.1 hu).1
  · rw [← h₁]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u hu _ => h₀ u hu

/-- The mass of the points `u ≥ v` is attained by one coordinate, or it is the total mass. -/
theorem exists_filter_le_eq {s : Finset (Fin n → ℤ)} (hs : s ∈ standardTriangulation n)
    (v : Fin n → ℤ) : (∀ u ∈ s, v ≤ u) ∨ ∃ i, s.filter (v ≤ ·) = s.filter (v i ≤ · i) := by
  by_cases h : ∀ u ∈ s, v ≤ u
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨u, hu, huv⟩ := h
  obtain ⟨w, hw, hmax⟩ := (s.filter fun u => ¬ v ≤ u).exists_maximal ⟨u, mem_filter.2 ⟨hu, huv⟩⟩
  obtain ⟨hws, hwv⟩ := mem_filter.1 hw
  obtain ⟨i, hi⟩ := not_forall.1 hwv
  refine ⟨i, filter_congr fun x hx => ⟨fun h => h i, fun h => ?_⟩⟩
  by_contra hxv
  have : x ≤ w := by
    rcases le_total_of_mem hs hx hws with h' | h'
    · exact h'
    · exact hmax (mem_filter.2 ⟨hx, hxv⟩) h'
  exact hi (h.trans (this i))

/-- A finitely supported function is zero if all its sums over upper sets are zero. -/
theorem eq_zero_of_sum_filter_le {t : (Fin n → ℤ) → ℝ} (s : Finset (Fin n → ℤ))
    (h : ∀ v, ∑ u ∈ s with v ≤ u, t u = 0) : ∀ u ∈ s, t u = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨u, hu, htu⟩ := hne
  obtain ⟨w, hw, hmax⟩ := (s.filter fun u => t u ≠ 0).exists_maximal ⟨u, mem_filter.2 ⟨hu, htu⟩⟩
  obtain ⟨hws, htw⟩ := mem_filter.1 hw
  refine htw ((sum_eq_single_of_mem w (mem_filter.2 ⟨hws, le_rfl⟩) fun x hx hxw => ?_).symm.trans
    (h w))
  by_contra htx
  obtain ⟨hxs, hwx⟩ := mem_filter.1 hx
  exact hxw (le_antisymm (hmax (mem_filter.2 ⟨hxs, htx⟩) hwx) hwx)

/-! ### The affine map -/

/-- The map from the realization of the standard triangulation to `ℝⁿ` that is affine on every
simplex and the identity on the vertices. -/
def standardRealizationMap (n : ℕ) (x : (standardTriangulation n).Realization) : Fin n → ℝ :=
  fun i => ∑ u ∈ x.1.support, x.1 u * u i

/-- The affine map as a sum over any simplex that contains the support. -/
theorem standardRealizationMap_eq {x : (standardTriangulation n).Realization}
    {s : Finset (Fin n → ℤ)} (hs : x.1.support ⊆ s) (i : Fin n) :
    standardRealizationMap n x i = ∑ u ∈ s, x.1 u * u i :=
  sum_subset hs fun u _ hu => by rw [Finsupp.notMem_support_iff.1 hu, zero_mul]

@[simp]
theorem standardRealizationMap_vertex (v : Fin n → ℤ) :
    standardRealizationMap n (vertex _ v) = fun i => (v i : ℝ) := by
  funext i
  rw [standardRealizationMap_eq (s := {v}) (by simp)]
  simp

theorem sum_support_eq_one (x : (standardTriangulation n).Realization) :
    ∑ u ∈ x.1.support, x.1 u = 1 := Realization.sum_eq_one _ x

theorem sum_filter_le_le {x y : (standardTriangulation n).Realization}
    (hxy : standardRealizationMap n x = standardRealizationMap n y) (v : Fin n → ℤ) :
    ∑ u ∈ x.1.support with v ≤ u, x.1 u ≤ ∑ u ∈ y.1.support with v ≤ u, y.1 u := by
  have hx := support_mem _ x
  have hy := support_mem _ y
  rcases exists_filter_le_eq hy v with h | ⟨i, h⟩
  · rw [filter_true_of_mem h, sum_support_eq_one, ← sum_support_eq_one x]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u _ _ => Realization.nonneg _ x u
  · rw [h, sum_filter_eq hy (fun u _ => Realization.nonneg _ y u) (sum_support_eq_one y)]
    have h₁ := sum_filter_eq hx (fun u _ => Realization.nonneg _ x u) (sum_support_eq_one x) i (v i)
    have h₂ := congrFun hxy i
    rw [standardRealizationMap, standardRealizationMap] at h₂
    rw [← h₂, ← h₁]
    exact sum_le_sum_of_subset_of_nonneg
      (fun u hu => mem_filter.2 ⟨(mem_filter.1 hu).1, (mem_filter.1 hu).2 i⟩)
      fun u _ _ => Realization.nonneg _ x u

/-- The simplices of the standard triangulation have disjoint relative interiors, and each of them
is embedded. -/
theorem injective_standardRealizationMap : Function.Injective (standardRealizationMap n) := by
  classical
  intro x y hxy
  let s := x.1.support ∪ y.1.support
  have hsum : ∀ (z : (standardTriangulation n).Realization), z.1.support ⊆ s → ∀ v,
      ∑ u ∈ s with v ≤ u, z.1 u = ∑ u ∈ z.1.support with v ≤ u, z.1 u := fun z hz v =>
    (sum_subset (filter_subset_filter _ hz) fun u hu hu' => Finsupp.notMem_support_iff.1 fun h =>
      hu' (mem_filter.2 ⟨h, (mem_filter.1 hu).2⟩)).symm
  have h : ∀ u ∈ s, x.1 u - y.1 u = 0 := by
    refine eq_zero_of_sum_filter_le s fun v => ?_
    rw [sum_sub_distrib, hsum x subset_union_left, hsum y subset_union_right, sub_eq_zero]
    exact le_antisymm (sum_filter_le_le hxy v) (sum_filter_le_le hxy.symm v)
  refine Subtype.ext (Finsupp.ext fun u => ?_)
  by_cases hu : u ∈ s
  · exact sub_eq_zero.1 (h u hu)
  · rw [Finsupp.notMem_support_iff.1 fun h => hu (mem_union_left _ h),
      Finsupp.notMem_support_iff.1 fun h => hu (mem_union_right _ h)]

/-! ### Surjectivity -/

/-- A function with values in `[0, c]` is a nonnegative combination, with total weight `c`, of
indicator functions of a chain of subsets of its support. -/
theorem exists_chain_weights {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℝ) (c : ℝ)
    (h₀ : ∀ i, 0 ≤ r i) (h₁ : ∀ i, r i ≤ c) (hc : 0 ≤ c) :
    ∃ w : Finset ι →₀ ℝ, (∀ S, 0 ≤ w S) ∧ (∀ S ∈ w.support, ∀ i ∈ S, 0 < r i) ∧
      IsChain (· ⊆ ·) (w.support : Set (Finset ι)) ∧ ∑ S ∈ w.support, w S = c ∧
      ∀ i, ∑ S ∈ w.support, (if i ∈ S then w S else 0) = r i := by
  induction hk : #{i | 0 < r i} using Nat.strong_induction_on generalizing r c with
  | _ k ih =>
    let T : Finset ι := {i | 0 < r i}
    have hT : ∀ i, i ∈ T ↔ 0 < r i := fun i => by simp [T]
    by_cases hne : T.Nonempty
    · obtain ⟨m, hmT, hmin⟩ := T.exists_min_image r hne
      have hm : 0 < r m := (hT m).1 hmT
      let r' : ι → ℝ := fun i => if i ∈ T then r i - r m else 0
      have hr' : ∀ i, 0 < r' i → i ∈ T.erase m := fun i hi => by
        by_cases hiT : i ∈ T
        · refine mem_erase.2 ⟨fun h => ?_, hiT⟩
          simp [r', h] at hi
        · simp [r', hiT] at hi
      have hcard : #{i | 0 < r' i} < k := by
        rw [← hk]
        exact (card_le_card fun i hi => hr' i (by simpa using hi)).trans_lt
          (card_erase_lt_of_mem hmT)
      obtain ⟨w, w₀, wT, wc, wsum, wr⟩ := ih _ hcard r' (c - r m)
        (fun i => by
          by_cases hiT : i ∈ T
          · simpa [r', hiT] using hmin i hiT
          · simp [r', hiT])
        (fun i => by
          by_cases hiT : i ∈ T
          · simpa [r', hiT] using h₁ i
          · simpa [r', hiT] using h₁ m)
        (sub_nonneg.2 (h₁ m)) rfl
      have hsub : ∀ S ∈ w.support, S ⊆ T.erase m := fun S hS i hi => hr' i (wT S hS i hi)
      have hTw : T ∉ w.support := fun h => notMem_erase m T (hsub T h hmT)
      have hsupp : (w + Finsupp.single T (r m)).support = insert T w.support := by
        rw [Finsupp.support_add_eq, Finsupp.support_single _ hm.ne', union_comm,
          insert_eq]
        rw [Finsupp.support_single _ hm.ne']
        exact disjoint_singleton_right.2 hTw
      have hval : ∀ S ∈ w.support, (w + Finsupp.single T (r m)) S = w S := fun S hS => by
        have hne : S ≠ T := fun h => hTw (h ▸ hS)
        rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right hne.symm, add_zero]
      have hvalT : (w + Finsupp.single T (r m)) T = r m := by
        rw [Finsupp.add_apply, Finsupp.notMem_support_iff.1 hTw, Finsupp.single_eq_same, zero_add]
      refine ⟨w + Finsupp.single T (r m), fun S => ?_, fun S hS i hi => ?_, ?_, ?_, fun i => ?_⟩
      · rw [Finsupp.add_apply]
        refine add_nonneg (w₀ S) ?_
        rw [Finsupp.single_apply]
        split_ifs
        exacts [hm.le, le_rfl]
      · rw [hsupp, mem_insert] at hS
        rcases hS with rfl | hS
        · exact (hT i).1 hi
        · exact (hT i).1 (mem_of_mem_erase (hsub S hS hi))
      · rw [hsupp, coe_insert]
        exact wc.insert fun S hS _ => Or.inr ((hsub S hS).trans (erase_subset _ _))
      · rw [hsupp, sum_insert hTw, hvalT, sum_congr rfl hval, wsum]
        ring
      · rw [hsupp, sum_insert hTw, hvalT]
        rw [sum_congr rfl fun S hS => by rw [hval S hS], wr i]
        by_cases hiT : i ∈ T
        · simp [r', hiT]
        · have := le_antisymm (not_lt.1 fun h => hiT ((hT i).2 h)) (h₀ i)
          simp [r', hiT, this]
    · have hr : ∀ i, r i = 0 := fun i =>
        le_antisymm (not_lt.1 fun h => hne ⟨i, (hT i).2 h⟩) (h₀ i)
      refine ⟨Finsupp.single ∅ c, fun S => ?_, fun S hS i hi => ?_, ?_, ?_, fun i => ?_⟩
      · rw [Finsupp.single_apply]
        split_ifs
        exacts [hc, le_rfl]
      · rw [mem_singleton.1 (Finsupp.support_single_subset hS)] at hi
        exact absurd hi (notMem_empty i)
      · refine Set.Subsingleton.isChain fun S hS S' hS' => ?_
        rw [mem_singleton.1 (Finsupp.support_single_subset hS),
          mem_singleton.1 (Finsupp.support_single_subset hS')]
      · exact Finsupp.sum_single_index (h := fun _ r => r) rfl
      · rw [hr i]
        refine sum_eq_zero fun S hS => ?_
        rw [mem_singleton.1 (Finsupp.support_single_subset hS)]
        simp

/-- The simplices of the standard triangulation cover `ℝⁿ`. -/
theorem surjective_standardRealizationMap : Function.Surjective (standardRealizationMap n) := by
  classical
  intro x
  obtain ⟨w, w₀, -, wc, wsum, wr⟩ := exists_chain_weights (fun i => Int.fract (x i)) 1
    (fun i => Int.fract_nonneg _) (fun i => (Int.fract_lt_one _).le) zero_le_one
  let e : Finset (Fin n) → Fin n → ℤ := fun S i => ⌊x i⌋ + if i ∈ S then 1 else 0
  have he : Function.Injective e := fun S S' h => by
    ext i
    have := congrFun h i
    by_cases h₁ : i ∈ S <;> by_cases h₂ : i ∈ S' <;> simp_all [e]
  have hle : ∀ {S S' : Finset (Fin n)}, S ⊆ S' → e S ≤ e S' ∧ e S' ≤ e S + 1 := fun {S S'} h => by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := @h i
      by_cases h₁ : i ∈ S <;> by_cases h₂ : i ∈ S' <;> simp_all [e]
    · have : e S' i ≤ ⌊x i⌋ + 1 := by by_cases h₂ : i ∈ S' <;> simp [e, h₂]
      have : ⌊x i⌋ ≤ e S i := by by_cases h₂ : i ∈ S <;> simp [e, h₂]
      change e S' i ≤ e S i + 1
      linarith
  let t := Finsupp.mapDomain e w
  have ht : t.support = w.support.image e := Finsupp.mapDomain_support_of_injective he w
  have htS : ∀ S, t (e S) = w S := fun S => Finsupp.mapDomain_apply_of_injective he w S
  have hmem : t ∈ (standardGeometricComplex (standardTriangulation n)).space := by
    refine mem_standardGeometricComplex_space_iff.2 ⟨fun v => ?_, ?_, ?_⟩
    · by_cases hv : v ∈ t.support
      · rw [ht] at hv
        obtain ⟨S, -, rfl⟩ := mem_image.1 hv
        rw [htS]
        exact w₀ S
      · rw [Finsupp.notMem_support_iff.1 hv]
    · rw [Finsupp.sum, ht, sum_image he.injOn, ← wsum]
      exact sum_congr rfl fun S _ => htS S
    · rw [ht]
      refine ⟨Nonempty.image ?_ _, ?_⟩
      · by_contra h
        rw [not_nonempty_iff_eq_empty.1 h, sum_empty] at wsum
        exact zero_ne_one wsum
      · intro u hu v hv
        obtain ⟨S, hS, rfl⟩ := mem_image.1 hu
        obtain ⟨S', hS', rfl⟩ := mem_image.1 hv
        rcases wc.total hS hS' with h | h
        · exact Or.inl (hle h)
        · exact Or.inr (hle h)
  refine ⟨⟨t, hmem⟩, funext fun i => ?_⟩
  change ∑ u ∈ t.support, t u * u i = x i
  rw [ht, sum_image he.injOn, sum_congr rfl fun S _ => by rw [htS]]
  have : ∀ S, w S * (e S i : ℝ) = w S * ⌊x i⌋ + if i ∈ S then w S else 0 := fun S => by
    by_cases h : i ∈ S <;> simp [e, h, mul_add]
  simp_rw [this]
  rw [sum_add_distrib, wr i, ← sum_mul, wsum, one_mul, Int.floor_add_fract]

/-! ### The homeomorphism -/

/-- The affine map is continuous. -/
theorem continuous_standardRealizationMap : Continuous (standardRealizationMap n) := by
  refine continuous_iff_faceInclusion.2 fun σ => continuous_pi fun i => ?_
  have h : (fun x => (standardRealizationMap n ∘ faceInclusion _ σ) x i)
      = fun x : StandardSimplex σ.1 => ∑ u ∈ σ.1, x.1 u * u i := by
    funext x
    rw [Function.comp_apply, standardRealizationMap_eq (s := σ.1), faceInclusion_val]
    rw [faceInclusion_val]
    exact StandardSimplex.support_subset x
  rw [h]
  have hc : Continuous fun x : StandardSimplex σ.1 => (x.1 : (Fin n → ℤ) → ℝ) :=
    continuous_induced_dom
  exact continuous_finsetSum _ fun u _ => ((continuous_apply u).comp hc).mul continuous_const

/-- The image of a simplex lies in the unit box around each of its vertices. -/
theorem abs_standardRealizationMap_sub_le {x : (standardTriangulation n).Realization}
    {s : Finset (Fin n → ℤ)} (hs : s ∈ standardTriangulation n) (hx : x.1.support ⊆ s)
    {v : Fin n → ℤ} (hv : v ∈ s) (i : Fin n) : |standardRealizationMap n x i - v i| ≤ 1 := by
  have h : standardRealizationMap n x i - v i = ∑ u ∈ x.1.support, x.1 u * ((u i : ℝ) - v i) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_support_eq_one, one_mul]
    rfl
  rw [h]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun u hu => ?_).trans
    (sum_support_eq_one x).le)
  rw [abs_mul, abs_of_nonneg (Realization.nonneg _ x u)]
  refine mul_le_of_le_one_right (Realization.nonneg _ x u) (abs_le.2 ⟨?_, ?_⟩)
  · have : ((v i : ℤ) : ℝ) ≤ u i + 1 := by exact_mod_cast sub_le_one hs hv (hx hu) i
    linarith
  · have : ((u i : ℤ) : ℝ) ≤ v i + 1 := by exact_mod_cast sub_le_one hs (hx hu) hv i
    linarith

/-- The images of the simplices form a locally finite family. -/
theorem locallyFinite_range_simplex : LocallyFinite fun σ : Face (standardTriangulation n) =>
    Set.range (standardRealizationMap n ∘ faceInclusion _ σ) := by
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
  let B : Finset (Fin n → ℤ) := Fintype.piFinset fun i => Finset.Icc (⌊x i⌋ - 2) (⌊x i⌋ + 3)
  refine Set.Finite.of_injOn (f := fun σ : Face (standardTriangulation n) => σ.1) (t := B.powerset)
    ?_ (fun σ _ τ _ h => Subtype.ext h) (finite_toSet _)
  rintro σ ⟨_, ⟨p, rfl⟩, hp⟩
  refine mem_coe.2 (mem_powerset.2 fun v hv => Fintype.mem_piFinset.2 fun i => ?_)
  have h₁ := abs_le.1 (abs_standardRealizationMap_sub_le (x := faceInclusion _ σ p) σ.2
    (by rw [faceInclusion_val]; exact StandardSimplex.support_subset p) hv i)
  have h₂ : |standardRealizationMap n (faceInclusion _ σ p) i - x i| < 1 :=
    (dist_le_pi_dist _ x i).trans_lt hp
  rw [abs_lt] at h₂
  have h₃ := Int.floor_le (x i)
  have h₄ := Int.lt_floor_add_one (x i)
  rw [Finset.mem_Icc]
  constructor
  · have : ((⌊x i⌋ - 2 : ℤ) : ℝ) ≤ v i := by push_cast; linarith [h₁.2]
    exact_mod_cast this
  · have : ((v i : ℤ) : ℝ) ≤ (⌊x i⌋ + 3 : ℤ) := by push_cast; linarith [h₁.1]
    exact_mod_cast this

/-- The affine map is closed. -/
theorem isClosedMap_standardRealizationMap : IsClosedMap (standardRealizationMap n) := by
  intro C hC
  have h : standardRealizationMap n '' C = ⋃ σ : Face (standardTriangulation n),
      (standardRealizationMap n ∘ faceInclusion _ σ) '' (faceInclusion _ σ ⁻¹' C) := by
    ext y
    simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage, Function.comp_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : faceInclusion _ (carrier _ x) ⟨x.1, mem_convexHull_carrier _ x⟩ = x :=
        Subtype.ext (faceInclusion_val _ _ _)
      exact ⟨carrier _ x, _, by rwa [this], by rw [this]⟩
    · rintro ⟨σ, p, hp, rfl⟩
      exact ⟨_, hp, rfl⟩
  rw [h]
  refine (locallyFinite_range_simplex.subset fun σ => Set.image_subset_range _ _).isClosed_iUnion
    fun σ => ?_
  exact ((hC.preimage (continuous_faceInclusion _ σ)).isCompact.image
    (continuous_standardRealizationMap.comp (continuous_faceInclusion _ σ))).isClosed

variable (n) in
/-- **The standard triangulation of `ℝⁿ`**: the map from the realization of the complex
`standardTriangulation n` to `ℝⁿ` that is affine on each simplex and the identity on the vertices
is a homeomorphism. -/
def standardRealizationHomeomorph : (standardTriangulation n).Realization ≃ₜ (Fin n → ℝ) :=
  (Equiv.ofBijective _ ⟨injective_standardRealizationMap,
    surjective_standardRealizationMap⟩).toHomeomorphOfContinuousClosed
    continuous_standardRealizationMap isClosedMap_standardRealizationMap

@[simp]
theorem standardRealizationHomeomorph_apply (x : (standardTriangulation n).Realization)
    (i : Fin n) : standardRealizationHomeomorph n x i = ∑ u ∈ x.1.support, x.1 u * u i := rfl

end TopComb.PeriodicTriangulations
