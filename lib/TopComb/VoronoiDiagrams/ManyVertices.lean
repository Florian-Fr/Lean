module

public import TopComb.VoronoiDiagrams.ParaboloidLifting

/-!
# Voronoi diagrams with many vertices

For every dimension `d ≥ 1` there are sets of `n` points in `ℝ^d` whose Voronoi diagram has at least
`(n / (4 (d + 1))) ^ ⌈d/2⌉` vertices, for all `n ≥ d + 1`. This is the largest possible order of
magnitude for fixed `d`.

Let `e_0, …, e_(d-1)` be the unit vectors. The points lie on lines that are pairwise orthogonal: the
`i`-th group consists of the points `e_(2i-1) + j e_(2i)` with `0 ≤ j < N i`; the first summand is
missing for `i = 0`, and for even `d` the last group is the single point `e_(d-1)`. If `j_i` and
`j_i + 1` are two neighbours in the `i`-th group, for each `i`, then exactly one point has these
`d + 1` points as its nearest sites.

## Main definitions

* `blockPoint d i j`: the points; `blockVertex d J`: the vertices of the diagram.

## Main results

* `singleton_blockVertex_mem_diagramFaces`: the points `blockVertex d J` are vertices.
* `prod_le_ncard_vertices`: the diagram has at least `∏ i, (N i - 1)` vertices.
* `exists_many_vertices`: **`n ≥ d + 1` points whose diagram has at least
  `(n / (4 (d + 1))) ^ ⌈d/2⌉` vertices**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 5.7 and Exercise 5.7.2.
-/

@[expose] public section

open Set Module
open scoped RealInnerProductSpace

namespace TopComb.VoronoiDiagrams

variable {d : ℕ} {i j : ℕ} {N J : ℕ → ℕ}

/-- The coordinate of `x` with the number `m`, and `0` if there is no such coordinate. -/
private noncomputable def coordOr (x : EuclideanSpace ℝ (Fin d)) (m : ℕ) : ℝ :=
  if h : m < d then x ⟨m, h⟩ else 0

/-- The unit vector of the coordinate `m`, and `0` if there is no such coordinate. -/
noncomputable def unitOr (d m : ℕ) : EuclideanSpace ℝ (Fin d) :=
  if h : m < d then EuclideanSpace.single ⟨m, h⟩ 1 else 0

/-- The point `e_(2i-1) + j e_(2i)` of `ℝ^d`, where the coordinates have the numbers `0, …, d - 1`,
and unit vectors that do not exist are replaced by `0`. -/
noncomputable def blockPoint (d i j : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (if i = 0 then 0 else unitOr d (2 * i - 1)) + (j : ℝ) • unitOr d (2 * i)

private theorem inner_unitOr (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪unitOr d m, x⟫ = coordOr x m := by
  unfold unitOr coordOr
  split_ifs with h
  · simp
  · simp

private theorem coordOr_unitOr (m k : ℕ) :
    coordOr (unitOr d m) k = if k = m ∧ m < d then 1 else 0 := by
  unfold unitOr coordOr
  by_cases hk : k < d <;> by_cases hm : m < d <;> simp [hk, hm]
  rintro rfl
  omega

private theorem coordOr_add (x y : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    coordOr (x + y) m = coordOr x m + coordOr y m := by
  unfold coordOr
  split_ifs <;> simp

private theorem coordOr_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    coordOr (c • x) m = c * coordOr x m := by
  unfold coordOr
  split_ifs <;> simp

private theorem coordOr_blockPoint (d i j m : ℕ) : coordOr (blockPoint d i j) m =
    if m < d then (if i ≠ 0 ∧ m = 2 * i - 1 then 1 else if m = 2 * i then (j : ℝ) else 0)
      else 0 := by
  rw [blockPoint, coordOr_add, coordOr_smul, coordOr_unitOr]
  by_cases hi : i = 0
  · subst hi
    have h0 : coordOr (0 : EuclideanSpace ℝ (Fin d)) m = 0 := by simp [coordOr]
    simp only [ite_true, h0]
    by_cases hm : m = 0 <;> by_cases hd : m < d <;> simp [hm]
  · rw [ite_eq_right hi, coordOr_unitOr]
    by_cases hd : m < d
    · by_cases h1 : m = 2 * i - 1
      · have h2 : ¬ m = 2 * i := by omega
        have h3 : 2 * i - 1 < d := h1 ▸ hd
        simp [h1, h3, hi, show ¬ (2 * i - 1 = 2 * i) by omega]
      · by_cases h2 : m = 2 * i
        · have h3 : 2 * i < d := h2 ▸ hd
          simp [h2, h3, show ¬ (2 * i = 2 * i - 1) by omega]
        · simp [hd, h1, h2]
    · have h1 : ¬ (m = 2 * i - 1 ∧ 2 * i - 1 < d) := fun h => hd (h.1 ▸ h.2)
      have h2 : ¬ (m = 2 * i ∧ 2 * i < d) := fun h => hd (h.1 ▸ h.2)
      simp [hd, h1, h2]

/-- The affine function of the lifted hyperplane of a point of the `i`-th group. -/
private theorem liftedForm_blockPoint (hi : i ≤ d / 2) (x : EuclideanSpace ℝ (Fin d)) :
    liftedForm (blockPoint d i j) 0 x =
      (if i = 0 then 0 else 2 * coordOr x (2 * i - 1) - 1) +
        if 2 * i < d then 2 * j * coordOr x (2 * i) - (j : ℝ) ^ 2 else 0 := by
  have h1 : ∀ y : EuclideanSpace ℝ (Fin d), ⟪blockPoint d i j, y⟫ =
      (if i = 0 then 0 else coordOr y (2 * i - 1)) + j * coordOr y (2 * i) := fun y => by
    rw [blockPoint, inner_add_left, inner_smul_left, inner_unitOr]
    split_ifs with h
    · simp
    · simp [inner_unitOr]
  have h2 : ¬ 2 * i < d → ∀ y : EuclideanSpace ℝ (Fin d), coordOr y (2 * i) = 0 := fun h y => by
    simp [coordOr, h]
  rw [liftedForm_apply, ← real_inner_self_eq_norm_sq, h1, h1, coordOr_blockPoint,
    coordOr_blockPoint]
  by_cases h0 : i = 0
  · subst h0
    by_cases hd : 0 < d
    · simp [hd]
      ring
    · have := h2 (by omega)
      simp only [mul_zero] at this
      simp [hd, this]
  · have h3 : 2 * i - 1 < d := by omega
    have h4 : ¬ (2 * i = 2 * i - 1) := by omega
    by_cases hd : 2 * i < d
    · simp [h0, hd, h3, h4]
      ring
    · simp [h0, hd, h3, h2 hd]

/-- The point of `ℝ^d` with the coordinate `J i + 1/2` at the place `2 i` and the coordinate
`(1 + v 0 - v i) / 2` at the place `2 i - 1`, where `v i = J i ^ 2 + J i`. -/
noncomputable def blockVertex (d : ℕ) (J : ℕ → ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun m : Fin d => if (m : ℕ) % 2 = 0 then (J (m / 2) : ℝ) + 1 / 2 else
    (1 + ((J 0 : ℝ) ^ 2 + J 0) - ((J ((m + 1) / 2) : ℝ) ^ 2 + J ((m + 1) / 2))) / 2

private theorem coordOr_blockVertex_even (h : 2 * i < d) :
    coordOr (blockVertex d J) (2 * i) = J i + 1 / 2 := by
  simp [coordOr, blockVertex, h]

private theorem coordOr_blockVertex_odd (h0 : i ≠ 0) (h : i ≤ d / 2) :
    coordOr (blockVertex d J) (2 * i - 1) =
      (1 + ((J 0 : ℝ) ^ 2 + J 0) - ((J i : ℝ) ^ 2 + J i)) / 2 := by
  have h1 : 2 * i - 1 < d := by omega
  have h2 : (2 * i - 1) % 2 ≠ 0 := by omega
  have h3 : (2 * i - 1 + 1) / 2 = i := by omega
  simp only [coordOr, blockVertex, h1, dite_true, h2, ite_false, h3]

/-- The values of the affine functions of the lifted hyperplanes at the point `blockVertex d J`. -/
private theorem liftedForm_blockVertex (hJ : ∀ i, d ≤ 2 * i → J i = 0) (hi : i ≤ d / 2) :
    liftedForm (blockPoint d i j) 0 (blockVertex d J) = ((J 0 : ℝ) ^ 2 + J 0) -
      if 2 * i < d then ((j : ℝ) - J i) * (j - J i - 1) else 0 := by
  rw [liftedForm_blockPoint hi]
  by_cases h0 : i = 0
  · subst h0
    by_cases hd : 0 < d
    · rw [coordOr_blockVertex_even (by omega)]
      simp [hd]
      ring
    · simp [hd, hJ 0 (by omega)]
  · rw [coordOr_blockVertex_odd h0 hi]
    by_cases hd : 2 * i < d
    · rw [coordOr_blockVertex_even hd]
      simp [hd, h0]
      ring
    · simp [hd, h0, hJ i (by omega)]
      ring

private theorem mul_sub_one_nonneg (a b : ℕ) :
    (0 : ℝ) ≤ ((a : ℝ) - b) * (a - b - 1) ∧
      (((a : ℝ) - b) * (a - b - 1) = 0 ↔ a = b ∨ a = b + 1) := by
  constructor
  · rcases Nat.lt_or_ge b a with h | h
    · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
    · have : (a : ℝ) ≤ b := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · rw [mul_eq_zero, sub_eq_zero, sub_sub, sub_eq_zero]
    norm_cast

variable (d N) in
/-- The points of the groups with `N i` points, for `i ≤ d / 2`. -/
noncomputable def blockSites (s : Σ i : Fin (d / 2 + 1), Fin (N i)) : EuclideanSpace ℝ (Fin d) :=
  blockPoint d s.1 s.2

theorem blockSites_injective (hN : ∀ i, d ≤ 2 * i → N i = 1) :
    Function.Injective (blockSites d N) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have h1 : ∀ m, coordOr (blockPoint d i j) m = coordOr (blockPoint d i' j') m := fun m => by
    rw [show blockPoint d i j = blockPoint d i' j' from h]
  have hi := i.2
  have hi' := i'.2
  have hii : i = i' := by
    by_contra hne
    have hne' : (i : ℕ) ≠ i' := fun h => hne (Fin.ext h)
    wlog hlt : (i : ℕ) ≠ 0 generalizing i i'
    · refine this (i := i') (j := j') (i' := i) (j' := j) h.symm (fun m => (h1 m).symm) hi' hi
        (Ne.symm hne) hne'.symm (by omega)
    have h2 := h1 (2 * i - 1)
    have h3 : 2 * (i : ℕ) - 1 < d := by omega
    have h4 : ¬ ((i' : ℕ) ≠ 0 ∧ 2 * (i : ℕ) - 1 = 2 * i' - 1) := by omega
    have h5 : ¬ 2 * (i : ℕ) - 1 = 2 * i' := by omega
    rw [coordOr_blockPoint, coordOr_blockPoint, ite_eq_left h3, ite_eq_left h3,
      ite_eq_left (c := (i : ℕ) ≠ 0 ∧ _) ⟨hlt, rfl⟩, ite_eq_right h4, ite_eq_right h5] at h2
    exact one_ne_zero h2
  subst hii
  by_cases hd : 2 * (i : ℕ) < d
  · have h2 := h1 (2 * i)
    rw [coordOr_blockPoint, coordOr_blockPoint, ite_eq_left hd, ite_eq_left hd,
      ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl] at h2
    have h3 : (j : ℕ) = j' := by exact_mod_cast h2
    rw [Fin.ext h3]
  · have h2 := hN i (by omega)
    have h3 := j.2
    have h4 := j'.2
    rw [show j = j' from Fin.ext (by omega)]

/-- **The vertices of the diagram**: if `J i + 1 < N i` for `2 i < d`, and `J i = 0` for the other
`i`, then `blockVertex d J` is a vertex of the Voronoi diagram of the groups. -/
theorem singleton_blockVertex_mem_diagramFaces (hN : ∀ i, 0 < N i)
    (hJ : ∀ i, d ≤ 2 * i → J i = 0) (hJN : ∀ i, 2 * i < d → J i + 1 < N i) :
    {blockVertex d J} ∈ diagramFaces (voronoiRegion (blockSites d N)) := by
  have hJ' : ∀ i, J i < N i := fun i => by
    by_cases h : 2 * i < d
    · have := hJN i h
      omega
    · rw [hJ i (by omega)]
      exact hN i
  have hreg : ∀ (x : EuclideanSpace ℝ (Fin d)) (s : Σ i : Fin (d / 2 + 1), Fin (N i)),
      x ∈ voronoiRegion (blockSites d N) s ↔ ∀ t, liftedForm (blockSites d N t) 0 x ≤
        liftedForm (blockSites d N s) 0 x := fun x s => by
    rw [voronoiRegion_eq_envelopeRegion]
    rfl
  have hval : ∀ s : Σ i : Fin (d / 2 + 1), Fin (N i),
      liftedForm (blockSites d N s) 0 (blockVertex d J) = ((J 0 : ℝ) ^ 2 + J 0) -
        if 2 * (s.1 : ℕ) < d then (((s.2 : ℕ) : ℝ) - J s.1) * ((s.2 : ℕ) - J s.1 - 1) else 0 :=
    fun s => liftedForm_blockVertex hJ (by have := s.1.2; omega)
  have hle : ∀ s, liftedForm (blockSites d N s) 0 (blockVertex d J) ≤ (J 0 : ℝ) ^ 2 + J 0 :=
    fun s => by
      rw [hval]
      split_ifs
      · linarith [(mul_sub_one_nonneg s.2 (J s.1)).1]
      · linarith
  -- the sites `J i` and `J i + 1` of the groups are nearest sites
  have hmem : ∀ s : Σ i : Fin (d / 2 + 1), Fin (N i),
      ((s.2 : ℕ) = J s.1 ∨ (s.2 : ℕ) = J s.1 + 1) →
        blockVertex d J ∈ voronoiRegion (blockSites d N) s := fun s hs => by
    rw [hreg]
    intro t
    refine (hle t).trans (le_of_eq ?_)
    rw [hval, (mul_sub_one_nonneg s.2 (J s.1)).2.2 hs]
    simp
  let σ : Set (Σ i : Fin (d / 2 + 1), Fin (N i)) :=
    {s | (s.2 : ℕ) = J s.1 ∨ (s.2 : ℕ) = J s.1 + 1}
  refine ⟨singleton_nonempty _, σ, ⟨⟨0, ⟨J 0, hJ' 0⟩⟩, .inl rfl⟩, ?_⟩
  symm
  refine eq_singleton_iff_unique_mem.2 ⟨mem_iInter₂.2 fun s hs => hmem s hs, fun y hy => ?_⟩
  have heq : ∀ s ∈ σ, ∀ t ∈ σ,
      liftedForm (blockSites d N s) 0 y = liftedForm (blockSites d N t) 0 y := fun s hs t ht =>
    ((hreg y t).1 (mem_iInter₂.1 hy t ht) s).antisymm ((hreg y s).1 (mem_iInter₂.1 hy s hs) t)
  have heven : ∀ i, 2 * i < d → coordOr y (2 * i) = J i + 1 / 2 := by
    intro i hi
    have h1 := heq ⟨⟨i, by omega⟩, ⟨J i, hJ' i⟩⟩ (.inl rfl)
      ⟨⟨i, by omega⟩, ⟨J i + 1, hJN i hi⟩⟩ (.inr rfl)
    simp only [blockSites] at h1
    rw [liftedForm_blockPoint (by omega), liftedForm_blockPoint (by omega), ite_eq_left hi,
      ite_eq_left hi, add_right_inj] at h1
    push_cast at h1
    linarith
  have hodd : ∀ i, i ≠ 0 → i ≤ d / 2 → coordOr y (2 * i - 1) =
      (1 + ((J 0 : ℝ) ^ 2 + J 0) - ((J i : ℝ) ^ 2 + J i)) / 2 := by
    intro i h0 hi
    have h1 := heq ⟨⟨i, by omega⟩, ⟨J i, hJ' i⟩⟩ (.inl rfl) ⟨0, ⟨J 0, hJ' 0⟩⟩ (.inl rfl)
    simp only [blockSites, Fin.val_zero] at h1
    rw [liftedForm_blockPoint hi, liftedForm_blockPoint (Nat.zero_le _), ite_eq_right h0,
      ite_eq_left rfl, ite_eq_left (show 2 * 0 < d by omega), heven 0 (by omega)] at h1
    by_cases hd : 2 * i < d
    · rw [ite_eq_left hd, heven i hd] at h1
      linarith
    · rw [ite_eq_right hd] at h1
      rw [hJ i (by omega)]
      push_cast
      linarith
  ext m
  have hm := m.2
  have hy' : y m = coordOr y m := by simp [coordOr]
  have hv : blockVertex d J m = coordOr (blockVertex d J) m := by simp [coordOr]
  rw [hy', hv]
  rcases Nat.even_or_odd' (m : ℕ) with ⟨i, hi | hi⟩
  · rw [hi, heven i (by omega), coordOr_blockVertex_even (by omega)]
  · rw [show (m : ℕ) = 2 * (i + 1) - 1 by omega, hodd _ (by omega) (by omega),
      coordOr_blockVertex_odd (by omega) (by omega)]

/-- **The number of the vertices**: the Voronoi diagram of the groups with `N i` points has at least
`∏ (N i - 1)` vertices, where the product extends over the `⌈d/2⌉` indices with `2 i < d`. -/
theorem prod_le_ncard_vertices (hN : ∀ i, 0 < N i) :
    ∏ i ∈ Finset.range ((d + 1) / 2), (N i - 1) ≤
      {x | {x} ∈ diagramFaces (voronoiRegion (blockSites d N))}.ncard := by
  let ext' : (∀ i : Fin ((d + 1) / 2), Fin (N i - 1)) → ℕ → ℕ := fun J i =>
    if h : i < (d + 1) / 2 then J ⟨i, h⟩ else 0
  have h1 : ∀ J, {blockVertex d (ext' J)} ∈ diagramFaces (voronoiRegion (blockSites d N)) := by
    intro J
    refine singleton_blockVertex_mem_diagramFaces hN (fun i hi => ?_) fun i hi => ?_
    · exact dite_eq_right (by omega)
    · have h : i < (d + 1) / 2 := by omega
      have h2 := (J ⟨i, h⟩).2
      simp only [ext', h, dite_true] at h2 ⊢
      omega
  have hfin : {x | {x} ∈ diagramFaces (voronoiRegion (blockSites d N))}.Finite :=
    (finite_diagramFaces _).preimage singleton_injective.injOn
  have := hfin.to_subtype
  have h2 : Function.Injective fun J : ∀ i : Fin ((d + 1) / 2), Fin (N i - 1) =>
      (⟨_, h1 J⟩ : {x | {x} ∈ diagramFaces (voronoiRegion (blockSites d N))}) := by
    intro J J' h
    have h3 : blockVertex d (ext' J) = blockVertex d (ext' J') := congrArg Subtype.val h
    funext i
    have hi := i.2
    have h4 := congrArg (fun x => coordOr x (2 * i)) h3
    rw [coordOr_blockVertex_even (by omega), coordOr_blockVertex_even (by omega)] at h4
    have h5 : ext' J i = ext' J' i := by
      have : (ext' J i : ℝ) = ext' J' i := by linarith
      exact_mod_cast this
    simp only [ext', hi, dite_true, Fin.eta] at h5
    exact Fin.ext h5
  have h3 := Nat.card_le_card_of_injective _ h2
  rw [Nat.card_eq_fintype_card, Fintype.card_pi, Nat.card_coe_set_eq] at h3
  simp only [Fintype.card_fin] at h3
  rwa [← Fin.prod_univ_eq_prod_range (fun i => N i - 1)]

/-- **Voronoi diagrams with many vertices** (J. Matoušek, *Lectures on Discrete Geometry*, p. 119
and Exercise 5.7.2): for `d ≥ 1` and `n ≥ d + 1` there are `n` different points in `ℝ^d` whose
Voronoi diagram has at least `(n / (4 (d + 1))) ^ ⌈d/2⌉` vertices. -/
theorem exists_many_vertices {n : ℕ} (hd : 1 ≤ d) (hn : d + 1 ≤ n) :
    ∃ p : Fin n → EuclideanSpace ℝ (Fin d), Function.Injective p ∧
      ((n : ℝ) / (4 * (d + 1))) ^ ((d + 1) / 2) ≤
        {x | {x} ∈ diagramFaces (voronoiRegion p)}.ncard := by
  obtain ⟨k, hk⟩ : ∃ k, (d + 1) / 2 = k := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, (n - (1 - d % 2)) / k = m := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have hdk : d + 1 = 2 * k + (1 - d % 2) := by omega
  have hm2 : 2 ≤ m := by
    rw [← hm, Nat.le_div_iff_mul_le (by omega)]
    omega
  have hmk : k * m ≤ n - (1 - d % 2) := by
    rw [← hm]
    exact Nat.mul_div_le _ _
  have hmk' : n - (1 - d % 2) < k * m + k := by
    rw [← hm]
    have := Nat.lt_mul_div_succ (n - (1 - d % 2)) (show 0 < k by omega)
    linarith
  obtain ⟨r, hr⟩ : ∃ r, n - (1 - d % 2) = (k - 1) * m + r ∧ m ≤ r := by
    refine ⟨n - (1 - d % 2) - (k - 1) * m, ?_, ?_⟩ <;>
    · have h1 : k * m = (k - 1) * m + m := by
        obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        ring
      omega
  let N : ℕ → ℕ := fun i => if i = 0 then r else if 2 * i < d then m else 1
  have hN0 : N 0 = r := rfl
  have hN : ∀ i, 0 < N i := fun i => by
    simp only [N]
    split_ifs <;> omega
  have hN1 : ∀ i, d ≤ 2 * i → N i = 1 := fun i hi => by
    simp only [N]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hsum : ∀ l ≤ k - 1, ∑ i ∈ Finset.range l, N (i + 1) = l * m := by
    intro l hl
    rw [Finset.sum_congr rfl fun i hi => ?_, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have := Finset.mem_range.1 hi
    simp only [N]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have hcard : Fintype.card (Σ i : Fin (d / 2 + 1), Fin (N i)) = n := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range, Finset.sum_range_succ', hN0]
    rcases Nat.mod_two_eq_zero_or_one d with h | h
    · obtain ⟨l, hl⟩ : ∃ l, d / 2 = l + 1 := ⟨d / 2 - 1, by omega⟩
      rw [hl, Finset.sum_range_succ, hsum l (by omega), hN1 (l + 1) (by omega),
        show l = k - 1 by omega]
      omega
    · rw [hsum _ (by omega), show d / 2 = k - 1 by omega]
      omega
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨blockSites d N ∘ e, (blockSites_injective hN1).comp e.injective, ?_⟩
  have hfaces : diagramFaces (voronoiRegion (blockSites d N ∘ e)) =
      diagramFaces (voronoiRegion (blockSites d N)) := by
    have h1 : ∀ i, voronoiRegion (blockSites d N ∘ e) i = voronoiRegion (blockSites d N) (e i) := by
      intro i
      ext x
      exact e.forall_congr_left.trans (by simp [voronoiRegion])
    ext C
    refine and_congr_right fun _ => ⟨fun ⟨σ, hσ, h⟩ => ⟨e '' σ, hσ.image e, ?_⟩,
      fun ⟨σ, hσ, h⟩ => ⟨e ⁻¹' σ, hσ.preimage e.surjective, ?_⟩⟩
    · rw [h, biInter_image]
      simp only [h1]
    · rw [h, ← image_preimage_eq σ e.surjective, biInter_image]
      simp only [h1, preimage_image_preimage]
  rw [hfaces]
  have h1 := prod_le_ncard_vertices (d := d) hN
  rw [hk] at h1 ⊢
  have h2 : ((n : ℝ) / (4 * (d + 1))) ≤ ((m - 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : n ≤ (m - 1) * (4 * (d + 1)) := by
      obtain ⟨l, rfl⟩ : ∃ l, m = l + 2 := ⟨m - 2, by omega⟩
      have h4 : (l + 2 - 1) * (4 * (2 * k)) ≤ (l + 2 - 1) * (4 * (d + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      have h5 : (l + 2 - 1) * (4 * (2 * k)) = 8 * (k * l) + 8 * k := by
        rw [show l + 2 - 1 = l + 1 by omega]
        ring
      have h6 : k * (l + 2) = k * l + 2 * k := by ring
      rw [h6] at hmk'
      omega
    exact_mod_cast h3
  calc ((n : ℝ) / (4 * (d + 1))) ^ k ≤ ((m - 1 : ℕ) : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) h2 k
    _ = (((m - 1) ^ k : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ((∏ i ∈ Finset.range k, (N i - 1) : ℕ) : ℝ) := by
        refine Nat.cast_le.2 ?_
        conv_lhs => rw [← Finset.card_range k, ← Finset.prod_const]
        refine Finset.prod_le_prod fun i hi => Nat.sub_le_sub_right ?_ 1
        have := Finset.mem_range.1 hi
        simp only [N]
        split_ifs <;> omega
    _ ≤ _ := Nat.cast_le.2 h1

end TopComb.VoronoiDiagrams
