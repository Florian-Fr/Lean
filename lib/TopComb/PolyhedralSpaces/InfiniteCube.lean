module

public import TopComb.PolyhedralSpaces.Simplices

/-!
# The infinite-dimensional cube

The cubes `[0, 1]ⁱ` with the inclusions that add the last coordinate `0` form a polyhedral space of
infinite dimension: the set of all finitely supported sequences in `[0, 1]`. It has infinitely many
isometry types of cells.

* `CellAtlas.IsGlued.edist_eq_of_directed`: if every two cells lie in a third cell, then the
  distances in the cells are the distances in the space.
* `infiniteCube.atlas`, `infiniteCube.exists_isPolyhedral`: the polyhedral structure.
* `infiniteCube.edist_eq`: the glued metric is the Euclidean metric on finitely supported sequences.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Example 3.2.7.
-/

@[expose] public section

open Set Filter Real TauCeti
open scoped ENNReal

namespace TopComb.PolyhedralSpaces

namespace CellAtlas

variable {P T : Type*} {X : T → Type*} [∀ t, MetricSpace (X t)] {D : ∀ t, Set (X t)}
  {A : T → Type*} {C : CellAtlas P D A}

/-- If every two cells lie in a third cell, then the distances in the cells are the distances in the
glued space. -/
theorem IsGlued.edist_eq_of_directed [PseudoEMetricSpace P] (hC : C.IsGlued)
    (hdir : ∀ ⦃s t⦄ (a : A s) (b : A t), ∃ (r : T) (c : A r),
      range (C.chart a) ⊆ range (C.chart c) ∧ range (C.chart b) ⊆ range (C.chart c))
    {t : T} {a : A t} {p q : X t} {x y : P} (hp : C.Carries a p x) (hq : C.Carries a q y) :
    edist x y = ENNReal.ofReal (dist p q) := by
  have key : ∀ (n : ℕ) (t : T) (a : A t) (p q : X t) (x y : P) (L : ℝ), C.Carries a p x →
      C.Carries a q y → C.Joined n x y L → dist p q ≤ L := by
    intro n
    induction n with
    | zero =>
      rintro t a p q x _ L hp hq ⟨rfl, hL⟩
      rwa [hp.unique hq, dist_self]
    | succ n ih =>
      rintro t a p q x y L hp hq ⟨s, b, u, v, z, hu, hv, hj⟩
      obtain ⟨r, c, h1, h2⟩ := hdir a b
      obtain ⟨p', hp'⟩ := h1 ⟨⟨p, hp.1⟩, hp.2⟩
      obtain ⟨q', hq'⟩ := h1 ⟨⟨q, hq.1⟩, hq.2⟩
      obtain ⟨v', hv'⟩ := h2 ⟨⟨v, hv.1⟩, hv.2⟩
      have hp' : C.Carries c p' x := ⟨p'.2, hp'⟩
      have hq' : C.Carries c q' y := ⟨q'.2, hq'⟩
      have hv' : C.Carries c v' z := ⟨v'.2, hv'⟩
      have h3 := ih r c v' q' z y _ hv' hq' hj
      rw [hp.dist_eq hp' hq hq']
      linarith [dist_triangle (p' : X r) v' q', hu.dist_eq hp' hv hv']
  refine le_antisymm (hC.edist_le_dist hp hq) (le_of_forall_gt fun ρ hρ => ?_)
  obtain ⟨n, L, hj, hL⟩ := hC.edist_lt_iff.1 hρ
  exact (ENNReal.ofReal_le_ofReal (key n t a p q x y L hp hq hj)).trans_lt hL

end CellAtlas

/-- The **infinite-dimensional cube**: the finitely supported sequences with values in `[0, 1]`. -/
def infiniteCube : Type := {x : ℕ →₀ ℝ // ∀ k, x k ∈ Icc (0 : ℝ) 1}

namespace infiniteCube

/-- The cube `[0, 1]ⁱ`. -/
def cube (i : ℕ) : Set (EuclideanSpace ℝ (Fin i)) := {p | ∀ k, p k ∈ Icc (0 : ℝ) 1}

/-- The extension of a vector by zeros. -/
noncomputable def extend {i : ℕ} (p : EuclideanSpace ℝ (Fin i)) : ℕ →₀ ℝ :=
  Finsupp.onFinset (Finset.range i) (fun k => if h : k < i then p ⟨k, h⟩ else 0) fun k hk => by
    by_contra h
    exact hk (dite_eq_right fun h' => absurd (Finset.mem_range.2 h') h)

theorem extend_apply {i : ℕ} (p : EuclideanSpace ℝ (Fin i)) (k : Fin i) :
    extend p k = p k := by simp [extend]

theorem extend_of_le {i k : ℕ} (p : EuclideanSpace ℝ (Fin i)) (h : i ≤ k) : extend p k = 0 := by
  simp [extend, Nat.not_lt.2 h]

theorem dist_sq_eq {i N : ℕ} (p q : EuclideanSpace ℝ (Fin i)) (h : i ≤ N) :
    dist p q ^ 2 = ∑ k ∈ Finset.range N, (extend p k - extend q k) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ← Finset.sum_subset (Finset.range_subset_range.2 h) fun k _ hk => ?_, Finset.sum_range]
  · exact Finset.sum_congr rfl fun k _ => by
      rw [extend_apply, extend_apply, Real.dist_eq, sq_abs]
  · have hk := Nat.not_lt.1 fun h => hk (Finset.mem_range.2 h)
    rw [extend_of_le p hk, extend_of_le q hk]
    simp

theorem extend_mem {i : ℕ} {p : EuclideanSpace ℝ (Fin i)} (hp : p ∈ cube i) (k : ℕ) :
    extend p k ∈ Icc (0 : ℝ) 1 := by
  rcases lt_or_ge k i with h | h
  · exact extend_apply p ⟨k, h⟩ ▸ hp ⟨k, h⟩
  · rw [extend_of_le p h]
    simp

/-- A sequence in the cube that vanishes from `i` on belongs to the cube `[0, 1]ⁱ`. -/
theorem exists_extend_eq (x : infiniteCube) {i : ℕ} (h : ∀ k, i ≤ k → x.1 k = 0) :
    ∃ p ∈ cube i, extend p = x.1 := by
  refine ⟨WithLp.toLp 2 fun k => x.1 k, fun k => x.2 k, Finsupp.ext fun k => ?_⟩
  rcases lt_or_ge k i with hk | hk
  · exact extend_apply _ ⟨k, hk⟩
  · rw [extend_of_le _ hk, h k hk]

theorem exists_forall_eq_zero (x : infiniteCube) : ∃ i, ∀ k, i ≤ k → x.1 k = 0 := by
  obtain ⟨i, hi⟩ := x.1.support.bddAbove
  refine ⟨i + 1, fun k hk => Finsupp.notMem_support_iff.1 fun h => ?_⟩
  have := hi h
  lia

/-- The infinite-dimensional cube as a space glued from the cubes `[0, 1]ⁱ`, one for each
dimension. -/
noncomputable def atlas : CellAtlas infiniteCube cube (fun _ => Unit) where
  chart _ p := ⟨extend p.1, extend_mem p.2⟩
  exists_chart_eq x := by
    obtain ⟨i, hi⟩ := exists_forall_eq_zero x
    obtain ⟨p, hp, h⟩ := exists_extend_eq x hi
    exact ⟨i, (), ⟨p, hp⟩, Subtype.ext h⟩
  dist_eq {i j _ _ p p' q q'} h h' := by
    have h : extend p.1 = extend q.1 := congrArg Subtype.val h
    have h' : extend p'.1 = extend q'.1 := congrArg Subtype.val h'
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
    change dist p.1 p'.1 ^ 2 = dist q.1 q'.1 ^ 2
    rw [dist_sq_eq _ _ (le_max_left i j), dist_sq_eq _ _ (le_max_right i j), h, h']

theorem carries_iff {i : ℕ} {p : EuclideanSpace ℝ (Fin i)} {x : infiniteCube} :
    atlas.Carries (() : Unit) p x ↔ p ∈ cube i ∧ extend p = x.1 :=
  ⟨fun ⟨h, h'⟩ => ⟨h, congrArg Subtype.val h'⟩, fun ⟨h, h'⟩ => ⟨h, Subtype.ext h'⟩⟩

theorem mem_overlap_iff {i j : ℕ} {p : EuclideanSpace ℝ (Fin i)} :
    p ∈ atlas.overlap (s := i) (t := j) () () ↔ p ∈ cube i ∧ ∀ k : Fin i, j ≤ k → p k = 0 := by
  constructor
  · rintro ⟨x, hp, q, hq⟩
    rw [carries_iff] at hp hq
    refine ⟨hp.1, fun k hk => ?_⟩
    rw [← extend_apply, hp.2, ← hq.2, extend_of_le q hk]
  · rintro ⟨hp, h⟩
    let x : infiniteCube := ⟨extend p, extend_mem hp⟩
    obtain ⟨q, hq, hqx⟩ := exists_extend_eq x (i := j) fun k hk => by
      change extend p k = 0
      rcases lt_or_ge k i with hki | hki
      · exact (extend_apply p ⟨k, hki⟩).trans (h ⟨k, hki⟩ hk)
      · exact extend_of_le p hki
    exact ⟨x, carries_iff.2 ⟨hp, rfl⟩, q, carries_iff.2 ⟨hq, hqx⟩⟩

theorem isCompact_cube (i : ℕ) : IsCompact (cube i) := by
  have h : cube i = (EuclideanSpace.equiv (Fin i) ℝ) ⁻¹' (Set.pi univ fun _ => Icc 0 1) := by
    ext p
    exact ⟨fun h k _ => h k, fun h k => h k (mem_univ k)⟩
  rw [h]
  exact (EuclideanSpace.equiv (Fin i) ℝ).toHomeomorph.isCompact_preimage.2
    (isCompact_univ_pi fun _ => isCompact_Icc)

/-- **The infinite-dimensional cube is a polyhedral space** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Example 3.2.7). -/
theorem exists_isPolyhedral : ∃ H, atlas.IsPolyhedral 0 H := by
  -- the half-spaces of the inequalities `0 ≤ p k` and `p k ≤ 1`
  let f (i : ℕ) (k : Fin i) : EuclideanSpace ℝ (Fin i) →ᵃ[ℝ] ℝ :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin i) →L[ℝ] ℝ).toLinearMap.toAffineMap
  have hf (i : ℕ) (k : Fin i) (p : EuclideanSpace ℝ (Fin i)) : f i k p = p k := rfl
  let g (i : ℕ) (k : Fin i) : EuclideanSpace ℝ (Fin i) →ᵃ[ℝ] ℝ :=
    AffineMap.const ℝ _ (1 : ℝ) - f i k
  have hg (i : ℕ) (k : Fin i) (p : EuclideanSpace ℝ (Fin i)) : g i k p = 1 - p k := rfl
  have hf0 (i : ℕ) (k : Fin i) : (f i k).linear ≠ 0 := fun h => by
    have := LinearMap.congr_fun h (EuclideanSpace.single k 1)
    simp [f] at this
  have hg0 (i : ℕ) (k : Fin i) : (g i k).linear ≠ 0 := fun h => by
    have := LinearMap.congr_fun h (EuclideanSpace.single k 1)
    simp [g, f] at this
  choose a b hab using fun i k => exists_halfSpace_eq (f i k) (hf0 i k)
  choose a' b' hab' using fun i k => exists_halfSpace_eq (g i k) (hg0 i k)
  let H (i : ℕ) : Set (EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin i)) :=
    range (fun k => (a i k, b i k)) ∪ range fun k => (a' i k, b' i k)
  have hH (i : ℕ) : cube i = polyhedron (H i) := by
    ext p
    simp only [mem_polyhedron, H, mem_union, or_imp, forall_and, forall_mem_range]
    simp only [(hab _ _ _).1, (hab' _ _ _).1, hf, hg, sub_nonneg]
    exact ⟨fun h => ⟨fun k => (h k).1, fun k => (h k).2⟩, fun h k => ⟨h.1 k, h.2 k⟩⟩
  refine ⟨H, hH, fun i => (finite_range _).union (finite_range _), isCompact_cube,
    fun i p _ q _ => by simpa using pi_pos, fun {i j} _ _ => .inr
      ⟨(fun k => (a i k, b i k)) '' {k | j ≤ k}, ?_, ?_⟩⟩
  · exact (image_subset_range _ _).trans subset_union_left
  · ext p
    rw [mem_overlap_iff, face, ← hH]
    refine and_congr_right fun _ => ?_
    rw [forall_mem_image]
    exact forall₂_congr fun k _ => ((hab i k p).2.trans (by rw [hf])).symm

/-- The infinite-dimensional cube with the glued metric. -/
noncomputable instance : PseudoEMetricSpace infiniteCube :=
  inferInstanceAs (PseudoEMetricSpace atlas.Space)

theorem isGlued_atlas : atlas.IsGlued := fun _ _ => rfl

/-- The glued metric of the infinite-dimensional cube is the Euclidean metric. -/
theorem edist_eq (x y : infiniteCube) {N : ℕ}
    (hx : ∀ k, N ≤ k → x.1 k = 0) (hy : ∀ k, N ≤ k → y.1 k = 0) :
    edist x y = ENNReal.ofReal √(∑ k ∈ Finset.range N, (x.1 k - y.1 k) ^ 2) := by
  obtain ⟨p, hp, hpx⟩ := exists_extend_eq x hx
  obtain ⟨q, hq, hqy⟩ := exists_extend_eq y hy
  have hsub {i j : ℕ} (h : i ≤ j) :
      range (atlas.chart (t := i) ()) ⊆ range (atlas.chart (t := j) ()) := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, hq, h'⟩ := exists_extend_eq (atlas.chart (t := i) () p) (i := j)
      fun k hk => extend_of_le p.1 (h.trans hk)
    exact ⟨⟨q, hq⟩, Subtype.ext h'⟩
  rw [isGlued_atlas.edist_eq_of_directed (a := (() : Unit))
    (fun i j _ _ => ⟨max i j, (), hsub (le_max_left _ _), hsub (le_max_right _ _)⟩)
    (carries_iff.2 ⟨hp, hpx⟩) (carries_iff.2 ⟨hq, hqy⟩), ← hpx, ← hqy,
    ← dist_sq_eq p q le_rfl, Real.sqrt_sq dist_nonneg]

end infiniteCube

end TopComb.PolyhedralSpaces
