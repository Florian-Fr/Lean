module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Jordan
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Simple polygons and the Jordan curve theorem

A closed polygon with vertices `p 0, …, p (n - 1)` (indices mod `n`) is the union `polygon p` of
its edges `edge p i = [p i, p (i + 1)]`. It is *simple* (`IsSimplePolygon`) if it has at least
three pairwise distinct vertices and two distinct edges meet only in common vertices; consecutive
edges may be collinear.

The piecewise linear parametrization `polygonPath p` of `[0, n]` is injective on `[0, n)` for a
simple polygon, so a simple polygon is homeomorphic to a circle (`IsSimplePolygon.isOArc`), and
the vendored Jordan curve theorem applies (`IsSimplePolygon.jordan`): the complement of a simple
polygon in the plane has exactly two components, one bounded and one unbounded, and the polygon is
the frontier of each. In particular every point of a simple polygon in the plane is a limit of
points whose component in the complement is bounded
(`IsSimplePolygon.exists_isBounded_connectedComponentIn`).

The polygon is compact and connected (`isCompact_polygon`, `isConnected_polygon`), every point
has a ball that meets the polygon only in the edges through that point
(`exists_ball_inter_polygon_subset`), and in a simple polygon a vertex lies only on its two edges
(`IsSimplePolygon.eq_or_eq_of_mem_edge`).
-/

@[expose] public section

noncomputable section

open Set Metric Fin.NatCast

namespace TopComb.Planar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} [NeZero n]

/-- The `i`-th edge `[p i, p (i + 1)]` of the closed polygon with vertices `p`, indices mod `n`. -/
def edge (p : Fin n → E) (i : Fin n) : Set E :=
  segment ℝ (p i) (p (i + 1))

/-- The closed polygon with vertices `p 0, …, p (n - 1)`: the union of its edges. -/
def polygon (p : Fin n → E) : Set E :=
  ⋃ i, edge p i

/-- A simple polygon: at least three pairwise distinct vertices, and two distinct edges meet only
in common vertices. Consecutive edges may be collinear. -/
structure IsSimplePolygon (p : Fin n → E) : Prop where
  three_le : 3 ≤ n
  injective : Function.Injective p
  inter_subset : ∀ i j, i ≠ j → edge p i ∩ edge p j ⊆ {p i, p (i + 1)} ∩ {p j, p (j + 1)}

theorem mem_polygon {p : Fin n → E} {x : E} : x ∈ polygon p ↔ ∃ i, x ∈ edge p i :=
  mem_iUnion

theorem edge_subset_polygon (p : Fin n → E) (i : Fin n) : edge p i ⊆ polygon p :=
  subset_iUnion (edge p) i

theorem left_mem_polygon (p : Fin n → E) (i : Fin n) : p i ∈ polygon p :=
  edge_subset_polygon p i (left_mem_segment ℝ _ _)

/-! ### The piecewise linear parametrization -/

/-- The piecewise linear parametrization of the polygon on `[0, n]`: a sum of tent functions,
equal to `(1 - t) • p k + t • p (k + 1)` at `k + t` for `t ∈ [0, 1]`. -/
def polygonPath (p : Fin n → E) (s : ℝ) : E :=
  ∑ k ∈ Finset.range (n + 1), max 0 (1 - |s - k|) • p (k : Fin n)

theorem continuous_polygonPath (p : Fin n → E) : Continuous (polygonPath p) := by
  unfold polygonPath
  fun_prop

private theorem natCast_succ_fin (k : ℕ) : (((k + 1 : ℕ) : Fin n)) = (k : Fin n) + 1 := by
  push_cast
  rfl

theorem polygonPath_add {p : Fin n → E} {k : ℕ} (hk : k < n) {t : ℝ} (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) :
    polygonPath p (k + t) = (1 - t) • p (k : Fin n) + t • p ((k : Fin n) + 1) := by
  unfold polygonPath
  rw [Finset.sum_eq_add k (k + 1) (by omega)]
  · have h1 : |(k : ℝ) + t - k| = t := by rw [add_sub_cancel_left, abs_of_nonneg ht₀]
    have h2 : |(k : ℝ) + t - ((k + 1 : ℕ) : ℝ)| = 1 - t := by
      rw [abs_sub_comm]; push_cast; rw [abs_of_nonneg (by linarith)]; ring
    rw [h1, h2, natCast_succ_fin, max_eq_right (by linarith), max_eq_right (by linarith)]
    congr 2
    ring
  · intro c _ hc
    have : (1 : ℝ) ≤ |(k : ℝ) + t - c| := by
      rcases Nat.lt_or_gt_of_ne hc.1 with h | h
      · have : (c : ℝ) + 1 ≤ k := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (k : ℝ) + 2 ≤ c := by
          have : k + 2 ≤ c := by omega
          exact_mod_cast this
        rw [abs_of_nonpos (by linarith)]; linarith
    rw [max_eq_left (by linarith), zero_smul]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

theorem polygonPath_natCast {p : Fin n → E} {k : ℕ} (hk : k < n) :
    polygonPath p k = p (k : Fin n) := by
  simpa using polygonPath_add (p := p) hk le_rfl zero_le_one

theorem polygonPath_n (p : Fin n → E) : polygonPath p n = p 0 := by
  have hn : n - 1 < n := Nat.sub_lt (Nat.pos_of_neZero n) one_pos
  have h := polygonPath_add (p := p) hn zero_le_one le_rfl
  have hc : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne n))]; ring
  rw [hc, sub_self, zero_smul, one_smul, zero_add, ← natCast_succ_fin,
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (NeZero.ne n)), Fin.natCast_self] at h
  exact h

theorem polygonPath_zero (p : Fin n → E) : polygonPath p 0 = p 0 := by
  simpa using polygonPath_natCast (p := p) (Nat.pos_of_neZero n)

omit [NeZero n] in
/-- A point `k + t` of `[0, n)` with `k = ⌊s⌋₊` and `t ∈ [0, 1)`. -/
theorem exists_floor_decomp {s : ℝ} (hs : s ∈ Ico (0 : ℝ) n) :
    ∃ k : ℕ, k < n ∧ ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ s = k + t := by
  refine ⟨⌊s⌋₊, (Nat.floor_lt hs.1).2 hs.2, s - ⌊s⌋₊, by linarith [Nat.floor_le hs.1],
    by linarith [Nat.lt_floor_add_one s], by ring⟩

theorem polygonPath_image_Icc (p : Fin n → E) : polygonPath p '' Icc 0 n = polygon p := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases eq_or_lt_of_le hs.2 with h | h
    · rw [h, polygonPath_n]; exact left_mem_polygon p 0
    obtain ⟨k, hk, t, ht₀, ht₁, rfl⟩ := exists_floor_decomp ⟨hs.1, h⟩
    rw [polygonPath_add hk ht₀ ht₁.le]
    refine edge_subset_polygon p k ?_
    rw [edge, segment_eq_image]
    exact ⟨t, ⟨ht₀, ht₁.le⟩, rfl⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_polygon.1 hx
    rw [edge, segment_eq_image] at hi
    obtain ⟨t, ht, rfl⟩ := hi
    refine ⟨i.val + t, ⟨add_nonneg (Nat.cast_nonneg _) ht.1, ?_⟩, ?_⟩
    · have : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
      linarith [ht.2]
    · rw [polygonPath_add i.isLt ht.1 ht.2, Fin.cast_val_eq_self]

theorem polygonPath_image_Ico (p : Fin n → E) : polygonPath p '' Ico 0 n = polygon p := by
  rw [← polygonPath_image_Icc]
  refine Subset.antisymm (image_mono Ico_subset_Icc_self) ?_
  rintro _ ⟨s, hs, rfl⟩
  rcases eq_or_lt_of_le hs.2 with h | h
  · exact ⟨0, ⟨le_rfl, by exact_mod_cast Nat.pos_of_neZero n⟩, by
      rw [h, polygonPath_n, polygonPath_zero]⟩
  · exact ⟨s, ⟨hs.1, h⟩, rfl⟩

theorem isCompact_polygon (p : Fin n → E) : IsCompact (polygon p) := by
  rw [← polygonPath_image_Icc]
  exact isCompact_Icc.image (continuous_polygonPath p)

theorem isClosed_polygon (p : Fin n → E) : IsClosed (polygon p) :=
  (isCompact_polygon p).isClosed

theorem isConnected_polygon (p : Fin n → E) : IsConnected (polygon p) := by
  rw [← polygonPath_image_Icc]
  exact (isConnected_Icc (Nat.cast_nonneg n)).image _ (continuous_polygonPath p).continuousOn

/-! ### Local structure -/

/-- Every point `x` has a ball that meets the polygon only in edges through `x`. -/
theorem exists_ball_inter_polygon_subset (p : Fin n → E) (x : E) :
    ∃ ρ > 0, ∀ y ∈ ball x ρ, y ∈ polygon p → ∃ i, x ∈ edge p i ∧ y ∈ edge p i := by
  classical
  let K : Set E := ⋃ i ∈ (Finset.univ.filter fun i => x ∉ edge p i), edge p i
  have hK : IsClosed K := by
    refine isClosed_biUnion_finset fun i _ => ?_
    rw [edge, segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  have hxK : x ∉ K := by
    simp only [K, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨i, hi, hx⟩
    exact hi hx
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl x hxK
  refine ⟨ρ, hρ, fun y hy hyN => ?_⟩
  obtain ⟨i, hi⟩ := mem_polygon.1 hyN
  by_contra hcon
  push Not at hcon
  refine hball hy ?_
  simp only [K, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨i, fun hx => hcon i hx hi, hi⟩

/-- A point `(1 - t) • a + t • b` with `t < 1` equal to `a` or `b`, `a ≠ b`, is `a`, at `t = 0`. -/
private theorem eq_zero_of_lineMap_mem_pair {a b : E} (hab : a ≠ b) {t : ℝ} (ht : t < 1)
    (h : (1 - t) • a + t • b ∈ ({a, b} : Set E)) : t = 0 := by
  rcases h with h | h
  · have : t • (b - a) = 0 := by
      have e : t • (b - a) = (1 - t) • a + t • b - a := by
        simp only [smul_sub, sub_smul, one_smul]; abel
      rw [e, h, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 h).symm hab
  · have : (1 - t) • (a - b) = 0 := by
      have e : (1 - t) • (a - b) = (1 - t) • a + t • b - b := by
        simp only [smul_sub, sub_smul, one_smul]; abel
      rw [e, h, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · linarith
    · exact absurd (sub_eq_zero.1 h) hab

private theorem natCast_fin_injective {k l : ℕ} (hk : k < n) (hl : l < n)
    (h : (k : Fin n) = (l : Fin n)) : k = l := by
  have := congrArg Fin.val h
  rwa [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at this

theorem fin_add_one_ne (h : 2 ≤ n) (i : Fin n) : i + 1 ≠ i := by
  intro h'
  have h1 : (1 : Fin n) = 0 := by
    calc (1 : Fin n) = i + 1 - i := by abel
      _ = 0 := by rw [h', sub_self]
  have := congrArg Fin.val h1
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
  exact one_ne_zero this

theorem IsSimplePolygon.injOn_polygonPath {p : Fin n → E} (hp : IsSimplePolygon p) :
    InjOn (polygonPath p) (Ico 0 n) := by
  intro s₁ hs₁ s₂ hs₂ heq
  obtain ⟨k₁, hk₁, t₁, ht₁₀, ht₁₁, rfl⟩ := exists_floor_decomp hs₁
  obtain ⟨k₂, hk₂, t₂, ht₂₀, ht₂₁, rfl⟩ := exists_floor_decomp hs₂
  rw [polygonPath_add hk₁ ht₁₀ ht₁₁.le, polygonPath_add hk₂ ht₂₀ ht₂₁.le] at heq
  have hne : ∀ i : Fin n, p i ≠ p (i + 1) := fun i h =>
    fin_add_one_ne (by linarith [hp.three_le]) i (hp.injective h).symm
  by_cases hk : ((k₁ : ℕ) : Fin n) = ((k₂ : ℕ) : Fin n)
  · rw [← hk] at heq
    have hkk := natCast_fin_injective hk₁ hk₂ hk
    subst hkk
    have : (t₁ - t₂) • (p ((k₁ : Fin n) + 1) - p k₁) = 0 := by
      rw [sub_smul, smul_sub, smul_sub]
      calc t₁ • p ((k₁ : Fin n) + 1) - t₁ • p (k₁ : Fin n) -
            (t₂ • p ((k₁ : Fin n) + 1) - t₂ • p (k₁ : Fin n))
          = ((1 - t₁) • p (k₁ : Fin n) + t₁ • p ((k₁ : Fin n) + 1)) -
            ((1 - t₂) • p (k₁ : Fin n) + t₂ • p ((k₁ : Fin n) + 1)) := by
            simp only [sub_smul, one_smul]; abel
        _ = 0 := by rw [heq, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · rw [sub_eq_zero.1 h]
    · exact absurd (sub_eq_zero.1 h).symm (hne _)
  · exfalso
    have hmem₁ : (1 - t₁) • p (k₁ : Fin n) + t₁ • p ((k₁ : Fin n) + 1) ∈
        edge p ((k₁ : ℕ) : Fin n) := by
      rw [edge, segment_eq_image]; exact ⟨t₁, ⟨ht₁₀, ht₁₁.le⟩, rfl⟩
    have hmem₂ : (1 - t₂) • p (k₂ : Fin n) + t₂ • p ((k₂ : Fin n) + 1) ∈
        edge p ((k₂ : ℕ) : Fin n) := by
      rw [edge, segment_eq_image]; exact ⟨t₂, ⟨ht₂₀, ht₂₁.le⟩, rfl⟩
    rw [← heq] at hmem₂
    have hsub := hp.inter_subset _ _ hk ⟨hmem₁, hmem₂⟩
    have h₁ := eq_zero_of_lineMap_mem_pair (hne _) ht₁₁ hsub.1
    have hsub₂ := hsub.2
    rw [heq] at hsub₂
    have h₂ := eq_zero_of_lineMap_mem_pair (hne _) ht₂₁ hsub₂
    subst h₁ h₂
    simp only [sub_zero, one_smul, zero_smul, add_zero] at heq
    exact hk (hp.injective heq)

/-- A simple polygon is homeomorphic to a circle. -/
theorem IsSimplePolygon.isOArc {p : Fin n → E} (hp : IsSimplePolygon p) :
    PaperLib.GraphMinor.Surface.IsOArc (polygon p) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have : Fact ((0 : ℝ) < n) := ⟨hn⟩
  have hmem : ∀ x : AddCircle (n : ℝ), AddCircle.liftIco (n : ℝ) 0 (polygonPath p) x ∈
      polygon p := by
    intro x
    rw [← polygonPath_image_Ico]
    refine ⟨(AddCircle.equivIco (n : ℝ) 0 x : ℝ), by simpa using (AddCircle.equivIco _ 0 x).2,
      ?_⟩
    rfl
  let f : AddCircle (n : ℝ) → polygon p := fun x => ⟨_, hmem x⟩
  have hfc : Continuous f := by
    refine Continuous.subtype_mk (AddCircle.liftIco_continuous ?_
      (continuous_polygonPath p).continuousOn) _
    rw [zero_add, polygonPath_zero, polygonPath_n]
  have hrep : ∀ x : AddCircle (n : ℝ), ∃ s ∈ Ico (0 : ℝ) n, (s : AddCircle (n : ℝ)) = x := by
    intro x
    refine ⟨(AddCircle.equivIco (n : ℝ) 0 x : ℝ), by simpa using (AddCircle.equivIco _ 0 x).2,
      ?_⟩
    exact (AddCircle.equivIco (n : ℝ) 0).symm_apply_apply x
  have hfi : Function.Injective f := by
    intro x y hxy
    obtain ⟨s, hs, rfl⟩ := hrep x
    obtain ⟨r, hr, rfl⟩ := hrep y
    have hs' : s ∈ Ico (0 : ℝ) (0 + n) := by rwa [zero_add]
    have hr' : r ∈ Ico (0 : ℝ) (0 + n) := by rwa [zero_add]
    have h := congrArg Subtype.val hxy
    simp only [f, AddCircle.liftIco_coe_apply hs', AddCircle.liftIco_coe_apply hr'] at h
    rw [hp.injOn_polygonPath hs hr h]
  have hfs : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rw [← polygonPath_image_Ico] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    have hs' : s ∈ Ico (0 : ℝ) (0 + n) := by rwa [zero_add]
    exact ⟨s, Subtype.ext (by simp only [f]; exact AddCircle.liftIco_coe_apply hs')⟩
  let e := hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfi, hfs⟩)
  exact ⟨(AddCircle.homeomorphCircle'.symm.trans
    (AddCircle.homeomorphAddCircle (2 * Real.pi) (n : ℝ) (by positivity) hn.ne')).trans e⟩

/-- In a simple polygon the vertex `p j` lies only on the edges `j - 1` and `j`. -/
theorem IsSimplePolygon.eq_or_eq_of_mem_edge {p : Fin n → E} (hp : IsSimplePolygon p)
    {j m : Fin n} (h : p j ∈ edge p m) : m = j ∨ m + 1 = j := by
  by_contra hcon
  push Not at hcon
  have hj : p j ∈ edge p j := left_mem_segment ℝ _ _
  have := (hp.inter_subset m j hcon.1 ⟨h, hj⟩).1
  rcases this with h' | h'
  · exact hcon.1 (hp.injective h').symm
  · exact hcon.2 (hp.injective h').symm

/-- A point of an edge other than its endpoints lies on no other edge of a simple polygon. -/
theorem IsSimplePolygon.eq_of_mem_edge {p : Fin n → E} (hp : IsSimplePolygon p) {x : E}
    {i m : Fin n} (hi : x ∈ edge p i) (hxi : x ≠ p i) (hxi' : x ≠ p (i + 1))
    (hm : x ∈ edge p m) : m = i := by
  by_contra hne
  rcases (hp.inter_subset i m (Ne.symm hne) ⟨hi, hm⟩).1 with h | h
  · exact hxi h
  · exact hxi' h

/-! ### The Jordan curve theorem for simple polygons -/

variable {p : Fin n → EuclideanSpace ℝ (Fin 2)}

/-- **The Jordan curve theorem for simple polygons**: the complement of a simple polygon in the
plane has exactly two components, one bounded and one unbounded, and the polygon is the frontier
of each. -/
theorem IsSimplePolygon.jordan (hp : IsSimplePolygon p) :
    ∃ A B, PaperLib.GraphMinor.Surface.IsJordanSplit (polygon p) A B ∧
      Bornology.IsBounded A ∧ ¬ Bornology.IsBounded B :=
  PaperLib.GraphMinor.Surface.jordan_plane hp.isOArc

/-- Every point of a simple polygon in the plane is a limit of points of the bounded component
of the complement. -/
theorem IsSimplePolygon.exists_isBounded_connectedComponentIn (hp : IsSimplePolygon p)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ polygon p) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ y ∈ ball x ρ, y ∉ polygon p ∧
      Bornology.IsBounded (connectedComponentIn (polygon p)ᶜ y) := by
  obtain ⟨A, B, ⟨-, hcomp, hfA, -⟩, hA, -⟩ := hp.jordan
  have hxA : x ∈ closure A := frontier_subset_closure (hfA ▸ hx)
  obtain ⟨y, hyA, hyx⟩ := Metric.mem_closure_iff.1 hxA ρ hρ
  have hAmem : A ∈ PaperLib.GraphMinor.Surface.componentsIn (univ \ polygon p) := by
    rw [hcomp]; exact Or.inl rfl
  obtain ⟨a, -, rfl⟩ := hAmem
  have hyN : y ∉ polygon p := (connectedComponentIn_subset _ _ hyA).2
  refine ⟨y, by rw [mem_ball, dist_comm]; exact hyx, hyN, ?_⟩
  rwa [compl_eq_univ_sdiff, ← connectedComponentIn_eq hyA]

end TopComb.Planar
