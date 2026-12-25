module

public import TopComb.Dimension.NerveMap
public import PaperLib.Topology.Dimension.ZeroDimensional
public import Mathlib.Topology.LocallyConstant.Basic
import PaperLib.Topology.Dimension.TotallyNormal

@[expose] public section

/-!
# Decomposition of metrizable spaces into zero-dimensional subspaces

A metrizable space `X` satisfies `dim X < n` if and only if it is the union of `n` subspaces of
covering dimension at most zero (`hasCoveringDimLT_iff_exists_cover_hasCoveringDimLE_zero`). There
is no separability assumption: this is the decomposition theorem of M. Katětov and K. Morita
(R. Engelking, *Theory of Dimensions, Finite and Infinite*, §4.1).

For the construction, let `dim X ≤ n`. Choose locally finite open coverings `U k`, indexed by the
points of `X`, of order at most `n + 1` and mesh at most `1/(k + 1)`, and maps `p k : X → X` such
that the closure of `U (k + 1) t` lies in `U k (p k t)` (`exists_refiningSequence`). For a point `x`
the finite sets `{t | x ∈ U k t}` form an inverse system. Let `stableIndices x k` be the set of the
indices at level `k` that lift to every higher level. These sets are finite and nonempty, they
depend upper semicontinuously on `x`, and their number of elements is monotone in `k` and bounded
by `n + 1`. On the subspace of the points for which this number is eventually equal to `m`, and
equal to `m` from level `i` on, the set `stableIndices x k` is locally constant for `k ≥ i`, which
gives partitions of arbitrarily small mesh.
-/

open Set Topology TopologicalSpace

namespace TopComb

/-- A pseudometrizable space with a sequence of locally constant functions whose fibres have mesh
tending to zero has covering dimension at most zero. No separability is needed. -/
theorem hasCoveringDimLE_zero_of_locallyConstant {Y : Type*} [PseudoMetricSpace Y] {C : ℕ → Type*}
    (c : ∀ k, Y → C k) (hc : ∀ k, IsLocallyConstant (c k))
    (hd : ∀ ε > 0, ∃ k, ∀ x y, c k x = c k y → dist x y < ε) : HasCoveringDimLE Y 0 := by
  classical
  refine hasCoveringDimLE_zero_iff_ultranormalSpace.mpr ⟨fun K L hK hL hKL => ?_⟩
  let F (k : ℕ) (x : Y) : Set Y := {y | ∀ l ≤ k, c l y = c l x}
  have hF (k x) : x ∈ F k x := fun _ _ => rfl
  have hFe {k l : ℕ} (hl : l ≤ k) {x y : Y} (hy : y ∈ F k x) : F l y = F l x := by
    ext z
    exact forall₂_congr fun i hi => by rw [hy i (hi.trans hl)]
  have hFo (k x) : F k x ∈ 𝓝 x :=
    (finite_Iic k).eventually_all.2 fun l _ => (hc l).eventually_eq x
  let Q (k : ℕ) (x : Y) : Prop := Disjoint (F k x) K ∨ Disjoint (F k x) L
  have hsmall {A : Set Y} (hA : IsClosed A) {x : Y} (hx : x ∉ A) : ∃ k, Disjoint (F k x) A := by
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (hA.isOpen_compl.mem_nhds hx)
    obtain ⟨k, hk⟩ := hd ε hε
    exact ⟨k, disjoint_left.2 fun y hy => hb (hk y x (hy k le_rfl))⟩
  have hQ (x : Y) : ∃ k, Q k x := by
    by_cases hx : x ∈ K
    · obtain ⟨k, hk⟩ := hsmall hL (disjoint_left.1 hKL hx)
      exact ⟨k, .inr hk⟩
    · obtain ⟨k, hk⟩ := hsmall hK hx
      exact ⟨k, .inl hk⟩
  let V : Set Y := {x | ∃ k, Disjoint (F k x) L ∧ ∀ l < k, ¬ Q l x}
  have hV (x : Y) : ∀ᶠ y in 𝓝 x, (y ∈ V ↔ x ∈ V) := by
    filter_upwards [hFo (Nat.find (hQ x)) x] with y hy
    have hQe {l : ℕ} (hl : l ≤ Nat.find (hQ x)) : Q l y ↔ Q l x := by
      change Disjoint (F l y) K ∨ Disjoint (F l y) L ↔ _
      rw [hFe hl hy]
    constructor
    · rintro ⟨k, hk, hk'⟩
      have hle : k ≤ Nat.find (hQ x) := not_lt.1 fun h =>
        hk' _ h ((hQe le_rfl).2 (Nat.find_spec (hQ x)))
      exact ⟨k, hFe hle hy ▸ hk, fun l hl h => hk' l hl ((hQe (hl.le.trans hle)).2 h)⟩
    · rintro ⟨k, hk, hk'⟩
      have hle : k ≤ Nat.find (hQ x) := not_lt.1 fun h => hk' _ h (Nat.find_spec (hQ x))
      exact ⟨k, (hFe hle hy).symm ▸ hk, fun l hl h => hk' l hl ((hQe (hl.le.trans hle)).1 h)⟩
  refine ⟨V, ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_),
    isOpen_iff_mem_nhds.2 fun x hx => ?_⟩, fun x hx => ?_, disjoint_left.2 ?_⟩
  · filter_upwards [hV x] with y hy using fun h => hx (hy.1 h)
  · filter_upwards [hV x] with y hy using hy.2 hx
  · refine ⟨Nat.find (hQ x), (Nat.find_spec (hQ x)).resolve_left fun h => ?_,
      fun l hl => Nat.find_min (hQ x) hl⟩
    exact disjoint_left.1 h (hF _ x) hx
  · rintro x ⟨k, hk, -⟩ hx
    exact disjoint_left.1 hk (hF k x) hx

variable {X : Type*}

/-- A sequence of locally finite open coverings of a metric space, indexed by the points of the
space, of order at most `n + 1` and of mesh tending to zero, together with maps of the index sets
such that the closure of every set of one covering lies in the corresponding set of the preceding
covering. -/
structure RefiningSequence (X : Type*) [PseudoMetricSpace X] (n : ℕ) where
  /-- The sets of the coverings. -/
  sets : ℕ → X → Set X
  /-- The maps of the index sets. -/
  map : ℕ → X → X
  isOpen : ∀ k t, IsOpen (sets k t)
  locallyFinite : ∀ k, LocallyFinite (sets k)
  exists_mem : ∀ k x, ∃ t, x ∈ sets k t
  ncard_le : ∀ k x, {t | x ∈ sets k t}.ncard ≤ n + 1
  dist_lt : ∀ k t x y, x ∈ sets k t → y ∈ sets k t → dist x y < 1 / (k + 1)
  closure_subset : ∀ k t, closure (sets (k + 1) t) ⊆ sets k (map k t)

section Metric

variable [MetricSpace X] {n : ℕ}

/-- A metric space of covering dimension at most `n` has a refining sequence of coverings of order
at most `n + 1`. -/
theorem nonempty_refiningSequence (hd : HasCoveringDimLE X n) :
    Nonempty (RefiningSequence X n) := by
  -- one step
  have step (k : ℕ) (U : X → Set X) (hU : ∀ t, IsOpen (U t)) (hc : ∀ x, ∃ t, x ∈ U t) :
      ∃ (V : X → Set X) (p : X → X), (∀ t, IsOpen (V t)) ∧ LocallyFinite V ∧
        (∀ x, ∃ t, x ∈ V t) ∧ (∀ x, {t | x ∈ V t}.ncard ≤ n + 1) ∧
        (∀ t x y, x ∈ V t → y ∈ V t → dist x y < 1 / ((k : ℝ) + 1)) ∧
        ∀ t, closure (V t) ⊆ U (p t) := by
    choose p hp using hc
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) / 2 := by positivity
    have h1 (x : X) : ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ closure W ⊆ U (p x) ∩
        Metric.ball x (1 / ((k : ℝ) + 1) / 2) := by
      obtain ⟨W, hW, hxW, h⟩ := normal_exists_closure_subset (isClosed_singleton (x := x))
        ((hU (p x)).inter (Metric.isOpen_ball (x := x) (ε := 1 / ((k : ℝ) + 1) / 2)))
        (singleton_subset_iff.2 ⟨hp x, Metric.mem_ball_self hpos⟩)
      exact ⟨W, hW, hxW rfl, h⟩
    choose W hW hxW hWU using h1
    obtain ⟨V, hVo, hVW, hVf, hVc, hVn⟩ := HasCoveringDimLE.exists_locallyFinite_shrinking hd W hW
      (eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, hxW x⟩)
    refine ⟨V, p, hVo, hVf, fun x => mem_iUnion.1 (hVc ▸ mem_univ x), fun x => ?_,
      fun t x y hx hy => ?_, fun t =>
        (closure_mono (hVW t)).trans ((hWU t).trans inter_subset_left)⟩
    · exact ENat.toNat_le_of_le_natCast (by exact_mod_cast hVn x)
    have hx' := (hWU t (subset_closure (hVW t hx))).2
    have hy' := (hWU t (subset_closure (hVW t hy))).2
    rw [Metric.mem_ball] at hx' hy'
    calc dist x y ≤ dist x t + dist y t := dist_triangle_right _ _ _
      _ < _ := by linarith
  let S : Type _ := {U : X → Set X // (∀ t, IsOpen (U t)) ∧ ∀ x, ∃ t, x ∈ U t}
  choose V p h1 h2 h3 h4 h5 h6 using fun (k : ℕ) (U : S) => step k U.1 U.2.1 U.2.2
  let U₀ : S := ⟨fun _ => univ, fun _ => isOpen_univ, fun x => ⟨x, trivial⟩⟩
  let W : ℕ → S := fun k => k.rec ⟨V 0 U₀, h1 0 U₀, h3 0 U₀⟩
    fun k U => ⟨V (k + 1) U, h1 (k + 1) U, h3 (k + 1) U⟩
  have hW (k : ℕ) : ∃ U : S, (W k).1 = V k U := by
    cases k with
    | zero => exact ⟨U₀, rfl⟩
    | succ k => exact ⟨W k, rfl⟩
  refine ⟨⟨fun k => (W k).1, fun k => p (k + 1) (W k), fun k => (W k).2.1, fun k => ?_,
    fun k => (W k).2.2, fun k => ?_, fun k => ?_, fun k => h6 (k + 1) (W k)⟩⟩
  · obtain ⟨U, hU⟩ := hW k
    exact hU ▸ h2 k U
  · obtain ⟨U, hU⟩ := hW k
    exact hU ▸ h4 k U
  · obtain ⟨U, hU⟩ := hW k
    exact hU ▸ h5 k U

end Metric

namespace RefiningSequence

variable [PseudoMetricSpace X] {n : ℕ} (R : RefiningSequence X n)

/-- The indices of the sets of the covering at level `k` that contain the point `x`. -/
def indices (x : X) (k : ℕ) : Set X := {t | x ∈ R.sets k t}

/-- The map of the index sets from level `k + j` to level `k`. -/
def iterMap (k : ℕ) : ℕ → X → X
  | 0 => id
  | j + 1 => iterMap k j ∘ R.map (k + j)

/-- The indices at level `k` that are images of indices of sets containing `x` at all higher
levels. -/
def stableIndices (x : X) (k : ℕ) : Set X :=
  {s | ∀ j, ∃ t ∈ R.indices x (k + j), R.iterMap k j t = s}

theorem finite_indices (x : X) (k : ℕ) : (R.indices x k).Finite :=
  (R.locallyFinite k).point_finite x

theorem map_mem_indices {x : X} {k : ℕ} {t : X} (h : t ∈ R.indices x (k + 1)) :
    R.map k t ∈ R.indices x k := R.closure_subset k t (subset_closure h)

theorem stableIndices_subset (x : X) (k : ℕ) : R.stableIndices x k ⊆ R.indices x k := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := hs 0
  exact ht

theorem finite_stableIndices (x : X) (k : ℕ) : (R.stableIndices x k).Finite :=
  (R.finite_indices x k).subset (R.stableIndices_subset x k)

theorem ncard_stableIndices_le (x : X) (k : ℕ) : (R.stableIndices x k).ncard ≤ n + 1 :=
  (ncard_le_ncard (R.stableIndices_subset x k) (R.finite_indices x k)).trans (R.ncard_le k x)

/-- The composition of the maps of index sets, with the lowest map split off. -/
theorem iterMap_succ' (k j : ℕ) (t : X) (h : k + 1 + j = k + (j + 1)) :
    R.iterMap k (j + 1) t = R.map k (R.iterMap (k + 1) j t) := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    have h1 := ih (R.map (k + (j + 1)) t) (by omega)
    change R.iterMap k (j + 1) (R.map (k + (j + 1)) t) = R.map k (R.iterMap (k + 1) j
      (R.map (k + 1 + j) t))
    rw [h1, show k + 1 + j = k + (j + 1) by omega]

/-- If an index has a lift at a higher level, it has a lift at all levels in between. -/
theorem exists_lift_of_le {x : X} {k i j : ℕ} (hij : i ≤ j) {s : X}
    (h : ∃ t ∈ R.indices x (k + j), R.iterMap k j t = s) :
    ∃ t ∈ R.indices x (k + i), R.iterMap k i t = s := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    obtain ⟨t, ht, hs⟩ := h
    exact ih ⟨R.map (k + j) t, R.map_mem_indices ht, hs⟩

/-- A compactness argument: if a property of indices at level `k` depends on finitely many indices
only and is satisfied at arbitrarily high levels, then it is satisfied by a stable index. -/
theorem exists_stableIndices {x : X} {k : ℕ} {P : X → Prop}
    (h : ∀ j, ∃ t ∈ R.indices x (k + j), P (R.iterMap k j t)) :
    ∃ s ∈ R.stableIndices x k, P s := by
  classical
  by_contra! hP
  have h1 (s : X) : P s → ∃ j, ¬ ∃ t ∈ R.indices x (k + j), R.iterMap k j t = s := fun hs => by
    by_contra! h2
    exact hP s h2 hs
  choose! f hf using h1
  obtain ⟨N, hN⟩ := ((R.finite_indices x k).image f).bddAbove
  obtain ⟨t, ht, hPt⟩ := h N
  have h3 : R.iterMap k N t ∈ R.indices x k := by
    obtain ⟨t', ht', h4⟩ := R.exists_lift_of_le (Nat.zero_le N) ⟨t, ht, rfl⟩
    exact h4 ▸ ht'
  exact hf _ hPt (R.exists_lift_of_le (hN (mem_image_of_mem f h3)) ⟨t, ht, rfl⟩)

theorem nonempty_stableIndices (x : X) (k : ℕ) : (R.stableIndices x k).Nonempty := by
  obtain ⟨s, hs, -⟩ := R.exists_stableIndices (x := x) (k := k) (P := fun _ => True) fun j => by
    obtain ⟨t, ht⟩ := R.exists_mem (k + j) x
    exact ⟨t, ht, trivial⟩
  exact ⟨s, hs⟩

/-- Every stable index is the image of a stable index at the next level. -/
theorem stableIndices_subset_image (x : X) (k : ℕ) :
    R.stableIndices x k ⊆ R.map k '' R.stableIndices x (k + 1) := by
  intro s hs
  obtain ⟨t, ht, h⟩ := R.exists_stableIndices (x := x) (k := k + 1) (P := fun t => R.map k t = s)
    fun j => by
      have h1 : k + 1 + j = k + (j + 1) := by omega
      obtain ⟨t, ht, h⟩ := hs (j + 1)
      refine ⟨t, by rwa [h1], ?_⟩
      rw [← R.iterMap_succ' k j t h1, h]
  exact ⟨t, ht, h⟩

/-- The number of stable indices is monotone in the level. -/
theorem monotone_ncard_stableIndices (x : X) : Monotone fun k => (R.stableIndices x k).ncard :=
  monotone_nat_of_le_succ fun k =>
    (ncard_le_ncard (R.stableIndices_subset_image x k) ((R.finite_stableIndices x _).image _)).trans
      (ncard_image_le (R.finite_stableIndices x _))

/-- The points for which `s` is a stable index at level `k` form a closed set. -/
theorem isClosed_setOf_mem_stableIndices (s : X) (k : ℕ) :
    IsClosed {x | s ∈ R.stableIndices x k} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨j, hj⟩ : ∃ j, ¬ ∃ t ∈ R.indices x (k + j), R.iterMap k j t = s := not_forall.1 hx
  let W : {t // R.iterMap k (j + 1) t = s} → Set X := fun t => R.sets (k + (j + 1)) t
  have hW : LocallyFinite W :=
    (R.locallyFinite (k + (j + 1))).comp_injective Subtype.val_injective
  have hxW : x ∉ closure (⋃ t, W t) := by
    rw [hW.closure_iUnion]
    rintro h
    obtain ⟨t, ht⟩ := mem_iUnion.1 h
    exact hj ⟨R.map (k + j) t, R.closure_subset (k + j) t ht, t.2⟩
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxW] with y hy hs
  obtain ⟨t, ht, hts⟩ := hs (j + 1)
  exact hy (subset_closure (mem_iUnion.2 ⟨⟨t, hts⟩, ht⟩))

/-- The stable indices depend upper semicontinuously on the point. -/
theorem eventually_stableIndices_subset (x : X) (k : ℕ) :
    ∀ᶠ y in 𝓝 x, R.stableIndices y k ⊆ R.stableIndices x k := by
  obtain ⟨O, hO, hf⟩ := R.locallyFinite k x
  have h1 : ∀ᶠ y in 𝓝 x, ∀ s ∈ {s | (R.sets k s ∩ O).Nonempty} \ R.stableIndices x k,
      s ∉ R.stableIndices y k :=
    (hf.subset sdiff_subset).eventually_all.2 fun s hs =>
      (R.isClosed_setOf_mem_stableIndices s k).isOpen_compl.mem_nhds hs.2
  filter_upwards [h1, hO] with y hy hyO s hs
  by_contra h
  exact hy s ⟨⟨y, R.stableIndices_subset y k hs, hyO⟩, h⟩ hs

/-- The points at which the number of stable indices is eventually equal to `m`. -/
def stratum (m : ℕ) : Set X := {x | ∃ i, ∀ k ≥ i, (R.stableIndices x k).ncard = m}

/-- Every point has a finite positive number of stable indices at all high levels. -/
theorem exists_mem_stratum (x : X) : ∃ r : Fin (n + 1), x ∈ R.stratum (r + 1) := by
  let f k := (R.stableIndices x k).ncard
  have hb : BddAbove (range f) := ⟨n + 1, by rintro _ ⟨k, rfl⟩; exact R.ncard_stableIndices_le x k⟩
  obtain ⟨i, hi⟩ : sSup (range f) ∈ range f := Nat.sSup_mem (range_nonempty f) hb
  have hpos : 0 < f i := (ncard_pos (R.finite_stableIndices x i)).2 (R.nonempty_stableIndices x i)
  have hle : f i ≤ n + 1 := R.ncard_stableIndices_le x i
  refine ⟨⟨f i - 1, by omega⟩, i, fun k hk => ?_⟩
  change f k = f i - 1 + 1
  have h1 : f i ≤ f k := R.monotone_ncard_stableIndices x hk
  have h2 : f k ≤ f i := hi ▸ le_csSup hb (mem_range_self k)
  omega

/-- The strata have covering dimension at most zero. -/
theorem hasCoveringDimLE_stratum (m : ℕ) : HasCoveringDimLE (R.stratum m) 0 := by
  let F (i : ℕ) : Set (R.stratum m) := {x | ∀ k ≥ i, (R.stableIndices x.1 k).ncard = m}
  have hF (i) : F i = {x | (R.stableIndices x.1 i).ncard < m}ᶜ := by
    ext x
    refine ⟨fun h => ?_, fun h k hk => ?_⟩
    · exact not_lt.2 (h i le_rfl).ge
    · obtain ⟨j, hj⟩ := x.2
      refine le_antisymm ?_ ((not_lt.1 h).trans (R.monotone_ncard_stableIndices x.1 hk))
      exact (R.monotone_ncard_stableIndices x.1 (le_max_left k j)).trans
        (hj _ (le_max_right k j)).le
  refine hasCoveringDimLE_of_countable_isClosed_cover (F := F) (fun i => ?_)
    (eq_univ_of_forall fun x => mem_iUnion.2 x.2) fun i => ?_
  · rw [hF, isClosed_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (R.eventually_stableIndices_subset x.1 i)] with y hy
    exact (ncard_le_ncard hy (R.finite_stableIndices x.1 i)).trans_lt hx
  · refine hasCoveringDimLE_zero_of_locallyConstant
      (fun k (x : F i) => R.stableIndices x.1.1 (i + k)) (fun k => ?_) fun ε hε => ?_
    · refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
      filter_upwards [(continuous_subtype_val.comp continuous_subtype_val).continuousAt.eventually
        (R.eventually_stableIndices_subset x.1.1 (i + k))] with y hy
      refine eq_of_subset_of_ncard_le hy ?_ (R.finite_stableIndices _ _)
      rw [x.2 (i + k) (Nat.le_add_right i k), y.2 (i + k) (Nat.le_add_right i k)]
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      refine ⟨k, fun x y hxy => ?_⟩
      obtain ⟨s, hs⟩ := R.nonempty_stableIndices x.1.1 (i + k)
      have hs' : s ∈ R.stableIndices y.1.1 (i + k) := by
        rw [← show R.stableIndices x.1.1 (i + k) = R.stableIndices y.1.1 (i + k) from hxy]
        exact hs
      refine (R.dist_lt (i + k) s _ _ (R.stableIndices_subset _ _ hs)
        (R.stableIndices_subset _ _ hs')).trans (lt_of_le_of_lt ?_ hk)
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

end RefiningSequence

/-- **Decomposition theorem** (Katětov, Morita). A metrizable space has covering dimension less
than `n` if and only if it is the union of `n` subspaces of covering dimension at most zero. -/
theorem hasCoveringDimLT_iff_exists_cover_hasCoveringDimLE_zero [TopologicalSpace X]
    [MetrizableSpace X] {n : ℕ} : HasCoveringDimLT X n ↔
      ∃ Z : Fin n → Set X, (⋃ i, Z i) = univ ∧ ∀ i, HasCoveringDimLE (Z i) 0 := by
  let _ := metrizableSpaceMetric X
  refine ⟨fun h => ?_, fun ⟨Z, hZ, hz⟩ => ?_⟩
  · cases n with
    | zero =>
      have := hasCoveringDimLT_zero_iff.mp h
      exact ⟨Fin.elim0, eq_univ_of_forall isEmptyElim, fun i => i.elim0⟩
    | succ n =>
      obtain ⟨R⟩ := nonempty_refiningSequence h
      exact ⟨fun r => R.stratum (r + 1), eq_univ_of_forall fun x =>
        mem_iUnion.2 (R.exists_mem_stratum x), fun r => R.hasCoveringDimLE_stratum _⟩
  · simpa only [Fintype.card_fin] using hasCoveringDimLT_of_finite_cover_hasCoveringDimLE_zero hZ hz

/-- One step of the decomposition: a metrizable space of covering dimension at most `n` contains a
subspace of covering dimension at most zero whose complement has covering dimension less than
`n`. -/
theorem exists_hasCoveringDimLE_zero_compl_lt [TopologicalSpace X] [MetrizableSpace X] {n : ℕ}
    (hd : HasCoveringDimLE X n) :
    ∃ A : Set X, HasCoveringDimLE A 0 ∧ HasCoveringDimLT (Aᶜ : Set X) n := by
  obtain ⟨Z, hZ, hz⟩ := hasCoveringDimLT_iff_exists_cover_hasCoveringDimLE_zero.1 hd
  refine ⟨Z 0, hz 0, hasCoveringDimLT_iff_exists_cover_hasCoveringDimLE_zero.2
    ⟨fun i => Subtype.val ⁻¹' Z i.succ, eq_univ_of_forall fun x => ?_, fun i => ?_⟩⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (hZ.ge (mem_univ x.1))
    cases k using Fin.cases with
    | zero => exact (x.2 hk).elim
    | succ j => exact mem_iUnion.2 ⟨j, hk⟩
  · exact (IsEmbedding.subtypeVal.restrict (mapsTo_preimage _ _)).hasCoveringDimLE (hz i.succ)

end TopComb
