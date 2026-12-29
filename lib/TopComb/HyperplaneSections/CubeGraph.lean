module

public import TopComb.HyperplaneSections.Basic
public import TopComb.HyperplaneSections.CubeCounts
public import TopComb.Polytope.Cube
public import Mathlib.Analysis.Convex.Strict.Extreme

/-!
# Hyperplane sections of the cube

The cube `[0, 1]^d` is the interval `Set.Icc 0 1` in `Fin d → ℝ`. Its vertices are the vectors with
entries `0` and `1`, and two vertices are joined by an edge if and only if they differ in exactly
one entry. The numbers of vertices of the hyperplane sections are the numbers `cubeCut L t` for
lists `L` of `d` coefficients.

* `TopComb.HyperplaneSections.extremePoints_Icc_zero_one`: the vertices of the cube.
* `TopComb.HyperplaneSections.boolCube d`: the graph of the cube on `Fin d → Bool`.
* `TopComb.HyperplaneSections.cubeIso d`: it is isomorphic to the graph of the polytope.
* `TopComb.HyperplaneSections.cutNumber_boolCube`: its cut numbers are the numbers `cubeCut`.
* `TopComb.HyperplaneSections.mem_sectionVertexNumbers_cube_iff`: **the numbers of vertices of the
  sections of the cube**. It suffices to consider nonnegative coefficients in increasing order and
  levels that are not above the center.

## References

* J. A. De Loera, G. Lopez-Campos, A. J. Torres, *On the number of vertices in hyperplane
  cross-sections of convex polytopes*, arXiv:2412.12419v3, Section 5.
-/

@[expose] public section

open Set Convex TopComb.Polytopes

namespace TopComb.HyperplaneSections

variable {d : ℕ}

/-! ### The graph of the cube -/

/-- The vertex of the cube `[0, 1]^d` that is given by a Boolean vector. -/
def boolPoint (v : Fin d → Bool) : Fin d → ℝ := fun i => if v i then 1 else 0

theorem boolPoint_injective : Function.Injective (boolPoint (d := d)) := fun u v h => by
  funext i
  have h1 := congrFun h i
  simp only [boolPoint] at h1
  cases hu : u i <;> cases hv : v i <;> simp [hu, hv] at h1 ⊢

/-- **The vertices of the cube** are the vectors with entries `0` and `1`. -/
theorem extremePoints_Icc_zero_one :
    (Icc (0 : Fin d → ℝ) 1).extremePoints ℝ = range boolPoint := by
  rw [← pi_univ_Icc, extremePoints_pi]
  ext x
  simp only [Pi.zero_apply, Pi.one_apply, Set.extremePoints_Icc zero_le_one, mem_pi, mem_univ,
    true_implies, mem_insert_iff, mem_singleton_iff, mem_range]
  constructor
  · intro h
    refine ⟨fun i => decide (x i = 1), funext fun i => ?_⟩
    rcases h i with h | h <;> simp [boolPoint, h]
  · rintro ⟨v, rfl⟩ i
    cases h : v i <;> simp [boolPoint, h]

theorem isPolytope_Icc_zero_one (d : ℕ) : IsPolytope (Icc (0 : Fin d → ℝ) 1) :=
  TopComb.Polytope.isPolytope_Icc zero_le_one

/-- The cube is the convex hull of the vectors with entries `0` and `1`. -/
theorem convexHull_range_boolPoint :
    convexHull ℝ (range boolPoint) = Icc (0 : Fin d → ℝ) 1 := by
  rw [← extremePoints_Icc_zero_one, ← (isPolytope_Icc_zero_one d).convexHull_extremePoints]

/-- The neighbor of a vertex of the cube in the direction `i`. -/
def flipAt (v : Fin d → Bool) (i : Fin d) : Fin d → Bool := Function.update v i (!v i)

@[simp] theorem flipAt_same (v : Fin d → Bool) (i : Fin d) : flipAt v i i = !v i := by simp [flipAt]

theorem flipAt_of_ne (v : Fin d → Bool) {i j : Fin d} (h : j ≠ i) : flipAt v i j = v j := by
  simp [flipAt, h]

@[simp] theorem flipAt_flipAt (v : Fin d → Bool) (i : Fin d) : flipAt (flipAt v i) i = v := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · rw [flipAt_of_ne _ h, flipAt_of_ne _ h]

theorem flipAt_ne (v : Fin d → Bool) (i : Fin d) : flipAt v i ≠ v := fun h => by
  have := congrFun h i
  simp at this

theorem flipAt_injective (v : Fin d → Bool) : Function.Injective (flipAt v) := fun i j h => by
  by_contra hij
  have := congrFun h i
  rw [flipAt_same, flipAt_of_ne _ hij] at this
  simp at this

/-- The graph of the cube: two Boolean vectors are adjacent if they differ in one entry. -/
def boolCube (d : ℕ) : SimpleGraph (Fin d → Bool) where
  Adj u v := ∃ i, v = flipAt u i
  symm := ⟨by rintro u _ ⟨i, rfl⟩; exact ⟨i, (flipAt_flipAt u i).symm⟩⟩
  loopless := ⟨by rintro u ⟨i, h⟩; exact flipAt_ne u i h.symm⟩

theorem boolCube_adj {u v : Fin d → Bool} : (boolCube d).Adj u v ↔ ∃ i, v = flipAt u i := Iff.rfl

private theorem boolPoint_flip_of_ne (u : Fin d → Bool) {i j : Fin d} (h : j ≠ i) :
    boolPoint (flipAt u i) j = boolPoint u j := by simp [boolPoint, flipAt_of_ne _ h]

private theorem segment_flip (u : Fin d → Bool) (i : Fin d) :
    segment ℝ (boolPoint u) (boolPoint (flipAt u i)) =
      {x ∈ Icc (0 : Fin d → ℝ) 1 | ∀ j ≠ i, x j = boolPoint u j} := by
  have hmem (v : Fin d → Bool) : boolPoint v ∈ Icc (0 : Fin d → ℝ) 1 :=
    extremePoints_subset (by rw [extremePoints_Icc_zero_one]; exact mem_range_self v)
  apply subset_antisymm
  · have h1 : boolPoint u ∈ {x ∈ Icc (0 : Fin d → ℝ) 1 | ∀ j ≠ i, x j = boolPoint u j} :=
      ⟨hmem u, fun _ _ => rfl⟩
    have h2 : boolPoint (flipAt u i) ∈
        {x ∈ Icc (0 : Fin d → ℝ) 1 | ∀ j ≠ i, x j = boolPoint u j} :=
      ⟨hmem _, fun j hj => boolPoint_flip_of_ne u hj⟩
    refine (convex_iff_segment_subset.1 ?_) h1 h2
    intro x hx y hy a b ha hb hab
    refine ⟨convex_Icc _ _ hx.1 hy.1 ha hb hab, fun j hj => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2 j hj, hy.2 j hj]
    rw [← add_mul, hab, one_mul]
  · rintro x ⟨hx, hx'⟩
    have h0 : 0 ≤ x i := hx.1 i
    have h1 : x i ≤ 1 := hx.2 i
    cases hu : u i with
    | false =>
      refine ⟨1 - x i, x i, by linarith, h0, by ring, funext fun j => ?_⟩
      by_cases h : j = i
      · subst h; simp [boolPoint, hu]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, boolPoint_flip_of_ne u h, hx' j h]
        ring
    | true =>
      refine ⟨x i, 1 - x i, h0, by linarith, by ring, funext fun j => ?_⟩
      by_cases h : j = i
      · subst h; simp [boolPoint, hu]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, boolPoint_flip_of_ne u h, hx' j h]
        ring

/-- **The edges of the cube** join the vertices that differ in exactly one entry. -/
theorem isFace_segment_boolPoint_iff {u v : Fin d → Bool} (huv : u ≠ v) :
    IsFace (Icc (0 : Fin d → ℝ) 1) (segment ℝ (boolPoint u) (boolPoint v)) ↔
      ∃ i, v = flipAt u i := by
  rw [(isPolytope_Icc_zero_one d).isFace_iff_convex_and_isExtreme]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 huv
    refine ⟨i, ?_⟩
    have hvi : v i = !u i := by revert hi; cases u i <;> cases v i <;> simp
    have hmem (v : Fin d → Bool) : boolPoint v ∈ (Icc (0 : Fin d → ℝ) 1).extremePoints ℝ := by
      rw [extremePoints_Icc_zero_one]; exact mem_range_self v
    -- the midpoint of the edge is also the midpoint of two other vertices
    have h1 : boolPoint (flipAt u i) ∈ segment ℝ (boolPoint u) (boolPoint v) := by
      refine h.left_mem_of_mem_openSegment (extremePoints_subset (hmem (flipAt u i)))
        (extremePoints_subset (hmem (flipAt v i))) (z := (1 / 2 : ℝ) • boolPoint u +
          (1 / 2 : ℝ) • boolPoint v) ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, funext fun j => ?_⟩
      by_cases hj : j = i
      · subst hj
        cases hu : u j <;> simp [boolPoint, hvi, hu]
      · simp only [Pi.add_apply, Pi.smul_apply, boolPoint_flip_of_ne _ hj]
    have h2 : boolPoint (flipAt u i) = boolPoint u ∨ boolPoint (flipAt u i) = boolPoint v := by
      have h3 := inter_extremePoints_subset_extremePoints_of_subset
        ((convex_Icc (0 : Fin d → ℝ) 1).segment_subset (extremePoints_subset (hmem u))
          (extremePoints_subset (hmem v))) ⟨h1, hmem (flipAt u i)⟩
      rw [← convexHull_pair] at h3
      simpa using extremePoints_convexHull_subset h3
    rcases h2 with h2 | h2
    · exact absurd (boolPoint_injective h2) (flipAt_ne u i)
    · exact (boolPoint_injective h2).symm
  · rintro ⟨i, rfl⟩
    refine ⟨convex_segment _ _, ?_⟩
    rw [segment_flip]
    refine ⟨fun x hx => hx.1, fun x hx y hy z hz hxy => ⟨hx, fun j hj => ?_⟩⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hxy
    have h1 := hz.2 j hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    have hx0 : 0 ≤ x j := hx.1 j
    have hx1 : x j ≤ 1 := hx.2 j
    have hy0 : 0 ≤ y j := hy.1 j
    have hy1 : y j ≤ 1 := hy.2 j
    cases hu : u j <;> simp only [boolPoint, hu, Bool.false_eq_true, ite_false, ite_true] at h1 ⊢
    · nlinarith
    · nlinarith

/-- The graph of the cube as a polytope. -/
noncomputable def cubeIso (d : ℕ) : boolCube d ≃g graph (Icc (0 : Fin d → ℝ) 1) where
  toEquiv := (Equiv.ofInjective _ boolPoint_injective).trans
    (Set.equivOfEq extremePoints_Icc_zero_one.symm)
  map_rel_iff' := by
    intro u v
    rw [graph_adj, boolCube_adj]
    constructor
    · rintro ⟨h1, h2⟩
      exact (isFace_segment_boolPoint_iff fun h => h1 (by rw [h])).1 h2
    · intro h
      have huv : u ≠ v := by
        rintro rfl
        obtain ⟨i, hi⟩ := h
        exact flipAt_ne u i hi.symm
      exact ⟨fun h' => huv (Equiv.injective _ h'), (isFace_segment_boolPoint_iff huv).2 h⟩

theorem coe_cubeIso (v : Fin d → Bool) : (cubeIso d v : Fin d → ℝ) = boolPoint v := rfl

/-! ### The cut numbers -/

/-- The value of the functional with the coefficients `w` at a vertex of the cube. -/
def boolValue (w : Fin d → ℝ) (v : Fin d → Bool) : ℝ := ∑ i, if v i then w i else 0

private theorem sum_cons {n : ℕ} (g : (Fin (n + 1) → Bool) → ℕ) : ∑ v, g v =
    ∑ v : Fin n → Bool, g (Fin.cons false v) + ∑ v : Fin n → Bool, g (Fin.cons true v) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

private theorem boolValue_cons {n : ℕ} (w : Fin (n + 1) → ℝ) (b : Bool) (v : Fin n → Bool) :
    boolValue w (Fin.cons b v) = boolValue (fun i => w i.succ) v + if b then w 0 else 0 := by
  simp [boolValue, Fin.sum_univ_succ, add_comm]

private theorem sum_boolValue (w : Fin d → ℝ) (p : ℝ → Bool) :
    ∑ v, (p (boolValue w v)).toNat = sumCount (List.ofFn w) p := by
  induction d generalizing p with
  | zero => simp [boolValue, sumCount]
  | succ n ih =>
    rw [sum_cons, List.ofFn_succ, sumCount, ← ih, ← ih]
    simp [boolValue_cons]

private theorem sum_edges (w : Fin d → ℝ) (p q : ℝ → Bool) :
    ∑ v, ∑ i, (if v i then 0 else (p (boolValue w v) && q (boolValue w v + w i)).toNat) =
      edgeCount (List.ofFn w) p q := by
  induction d generalizing p q with
  | zero => simp [edgeCount]
  | succ n ih =>
    rw [sum_cons, List.ofFn_succ, edgeCount, ← ih, ← ih, ← sum_boolValue]
    simp only [boolValue_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true,
      ite_false, ite_true, add_zero, zero_add, Finset.sum_add_distrib, add_right_comm _ (w 0)]
    omega

private theorem boolValue_flip (w : Fin d → ℝ) {v : Fin d → Bool} {i : Fin d} (h : v i = false) :
    boolValue w (flipAt v i) = boolValue w v + w i := by
  rw [boolValue, boolValue, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => if v j then w j else 0) (Finset.mem_univ i), flipAt_same, h,
    Finset.sum_congr rfl fun j hj => by rw [flipAt_of_ne v (Finset.ne_of_mem_erase hj)]]
  simp [add_comm]

/-- **The cut numbers of the graph of the cube** are given by the recursion for `cubeCut`. -/
theorem cutNumber_boolCube (w : Fin d → ℝ) (t : ℝ) :
    cutNumber (boolCube d) (boolValue w) t = cubeCut (List.ofFn w) t := by
  have h1 : {v | boolValue w v = t}.ncard =
      sumCount (List.ofFn w) fun s => decide (s = t) := by
    rw [← sum_boolValue, ncard_eq_toFinset_card', Finset.card_eq_sum_card_fiberwise (f := id)
      (t := Finset.univ) (by simp)]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : boolValue w v = t
    · rw [Finset.card_eq_one.2 ⟨v, by ext x; simp; rintro rfl; exact h⟩]
      simp [h]
    · rw [Finset.card_eq_zero.2 (by ext x; simp; rintro h' rfl; exact h h')]
      simp [h]
  have h2 : {p : (Fin d → Bool) × (Fin d → Bool) | (boolCube d).Adj p.1 p.2 ∧
      boolValue w p.1 < t ∧ t < boolValue w p.2}.ncard = ∑ v, ∑ i,
        (decide (boolValue w v < t) && decide (t < boolValue w (flipAt v i))).toNat := by
    have h3 : {p : (Fin d → Bool) × (Fin d → Bool) | (boolCube d).Adj p.1 p.2 ∧
        boolValue w p.1 < t ∧ t < boolValue w p.2} =
          (fun p : (Fin d → Bool) × Fin d => (p.1, flipAt p.1 p.2)) ''
            {p | boolValue w p.1 < t ∧ t < boolValue w (flipAt p.1 p.2)} := by
      ext ⟨u, v⟩
      constructor
      · rintro ⟨⟨i, hi⟩, h⟩
        obtain rfl : v = flipAt u i := hi
        exact ⟨(u, i), h, rfl⟩
      · rintro ⟨⟨u', i⟩, h, h'⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        exact ⟨⟨i, rfl⟩, h⟩
    rw [h3, ncard_image_of_injective _ fun p q h => by
      obtain ⟨h4, h5⟩ := Prod.mk.inj h
      rw [h4] at h5
      exact Prod.ext h4 (flipAt_injective _ h5), ncard_eq_toFinset_card', ← Fintype.sum_prod_type',
      Set.toFinset_ofPred, Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : boolValue w p.1 < t ∧ t < boolValue w (flipAt p.1 p.2)
    · rw [ite_eq_left h]; simp [h.1, h.2]
    · rw [ite_eq_right h, eq_comm, Bool.toNat_eq_zero]
      simpa using h
  rw [cutNumber, h1, h2, cubeCut, add_assoc, ← sum_edges, ← sum_edges, Finset.sum_comm,
    Finset.sum_comm (s := Finset.univ (α := Fin d → Bool)), Finset.sum_comm
      (s := Finset.univ (α := Fin d → Bool)), ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  -- the vertices with the entry one in the position `i` are reflected
  let r : (Fin d → Bool) ≃ (Fin d → Bool) :=
    ⟨fun v => flipAt v i, fun v => flipAt v i, fun v => flipAt_flipAt v i,
      fun v => flipAt_flipAt v i⟩
  have h4 : ∑ v, (if v i then 0 else (decide (t < boolValue w v) &&
      decide (boolValue w v + w i < t)).toNat) = ∑ v, if v i then
        (decide (boolValue w v < t) && decide (t < boolValue w (flipAt v i))).toNat else 0 := by
    rw [← r.sum_comp]
    refine Finset.sum_congr rfl fun v _ => ?_
    change (if flipAt v i i then 0 else (decide (t < boolValue w (flipAt v i)) &&
      decide (boolValue w (flipAt v i) + w i < t)).toNat) = _
    cases hv : v i with
    | false => simp [hv]
    | true =>
      have h5 := boolValue_flip w (v := flipAt v i) (i := i) (by simp [hv])
      rw [flipAt_flipAt] at h5
      rw [flipAt_same, hv, ← h5, Bool.and_comm]
      rfl
  rw [h4, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases hv : v i with
  | false => simp [boolValue_flip w hv]
  | true => simp

/-! ### The numbers of vertices of the sections -/

private theorem cutNumber_eq_cubeCut (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) (t : ℝ) :
    cutNumber (graph (Icc (0 : Fin d → ℝ) 1)) (fun v => l v) t =
      cubeCut (List.ofFn fun i => l (Pi.single i 1)) t := by
  rw [← cutNumber_boolCube, ← cutNumber_comp_iso (cubeIso d)]
  congr 1
  funext v
  change l (boolPoint v) = _
  rw [LinearMap.pi_apply_eq_sum_univ l (boolPoint v), boolValue]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
    funext j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [h]
  cases hv : v i <;> simp [boolPoint, hv]

/-- Every positive cut number for a list of `d` coefficients that are not all zero is the number of
vertices of a section of the cube. -/
theorem mem_sectionVertexNumbers_cube_of_eq {m : ℕ} {L : List ℝ} {t : ℝ} (hd : L.length = d)
    (h0 : ∃ a ∈ L, a ≠ 0) (hm : 0 < m) (h : cubeCut L t = m) :
    m ∈ sectionVertexNumbers (Icc (0 : Fin d → ℝ) 1) := by
  subst hd
  obtain ⟨a, ha, ha0⟩ := h0
  let l : (Fin L.length → ℝ) →ₗ[ℝ] ℝ := ∑ i, L.get i • LinearMap.proj i
  have hl (i : Fin L.length) : l (Pi.single i 1) = L.get i := by
    simp [l, LinearMap.sum_apply, Pi.single_apply]
  refine (mem_sectionVertexNumbers_iff' (isPolytope_Icc_zero_one _)).2
    ⟨hm, l, t, fun h0 => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 ha
    rw [← hl, h0] at ha0
    exact ha0 rfl
  · rw [cutNumber_eq_cubeCut]
    simp only [hl]
    rw [List.ofFn_get, h]

/-- **The numbers of vertices of the sections of the cube**: it suffices to consider the functionals
with nonnegative coefficients in increasing order and levels that are not above the center. -/
theorem mem_sectionVertexNumbers_cube_iff {m : ℕ} :
    m ∈ sectionVertexNumbers (Icc (0 : Fin d → ℝ) 1) ↔ 0 < m ∧ ∃ (L : List ℝ) (t : ℝ),
      L.length = d ∧ (∀ a ∈ L, 0 ≤ a) ∧ (∃ a ∈ L, a ≠ 0) ∧ L.Pairwise (· ≤ ·) ∧ 2 * t ≤ L.sum ∧
        cubeCut L t = m := by
  constructor
  · intro h
    obtain ⟨hm, l, c, hl, h⟩ := (mem_sectionVertexNumbers_iff' (isPolytope_Icc_zero_one d)).1 h
    refine ⟨hm, ?_⟩
    rw [cutNumber_eq_cubeCut] at h
    -- absolute values, a permutation and the central symmetry
    let L₀ := List.ofFn fun i => l (Pi.single i 1)
    let L₁ := L₀.map fun a => |a|
    let L := L₁.insertionSort (· ≤ ·)
    have hp : L.Perm L₁ := L₁.perm_insertionSort (· ≤ ·)
    obtain ⟨t, ht⟩ := exists_cubeCut_map_abs L₀ c
    have hL : ∀ a ∈ L, 0 ≤ a := fun a ha => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 (hp.mem_iff.1 ha)
      exact abs_nonneg b
    have hcut : cubeCut L t = m := by rw [cubeCut_perm hp, ht, h]
    have hne : ∃ a ∈ L, a ≠ 0 := by
      by_contra! h0
      refine hl (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
      have h1 : |l (Pi.single i 1)| ∈ L :=
        hp.mem_iff.2 (List.mem_map.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, rfl⟩)
      simpa using h0 _ h1
    have hlen : L.length = d := by rw [hp.length_eq]; simp [L₁, L₀]
    have hsort : L.Pairwise (· ≤ ·) := L₁.pairwise_insertionSort (· ≤ ·)
    rcases le_total (2 * t) L.sum with h2 | h2
    · exact ⟨L, t, hlen, hL, hne, hsort, h2, hcut⟩
    · exact ⟨L, L.sum - t, hlen, hL, hne, hsort, by linarith, by rw [cubeCut_sum_sub hL, hcut]⟩
  · rintro ⟨hm, L, t, hd, -, h0, -, -, h⟩
    exact mem_sectionVertexNumbers_cube_of_eq hd h0 hm h

end TopComb.HyperplaneSections
