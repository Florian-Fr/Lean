module

public import TopComb.Embedding.Constraint
public import TopComb.Embedding.Spaces
public import TopComb.Kneser.Greedy
public import TopComb.Tverberg.Constraints.RainbowComplex

@[expose] public section

/-!
# Kneser colorings for skeleta and joins of triples

The nonfaces of the `k`-skeleton of a `(2k+2)`-simplex pairwise intersect, by counting vertices.
For the join of `k+1` three-point sets, color each nonface by a triple containing at least
two of its vertices. These are the colorings used in Corollary 1.3 of arXiv:2010.11996.

Both complexes embed in `ℝ^(2k+1)`. For the skeleton, an affine projection has no collision
between points whose supports omit a common vertex. For the join, block weights and block
moments recover every coordinate, with the final block weight fixed by the total weight.
-/

noncomputable section

open Finset Topology

namespace TopComb.Embedding

/-- A one-coloring for the nonfaces of the simplex skeleton in Corollary 1.3 of
arXiv:2010.11996: two nonfaces have at least `k+2` of the `2k+3` vertices each, so they
intersect. -/
theorem skeleton_kneser_colorable (k : ℕ) :
    (kneserGraph ((Cx.full (2*k+2)).skel k).nonfaces).Colorable 1 := by
  refine (familyColorable_two_iff (F := ((Cx.full (2*k+2)).skel k).nonfaces)
    fun h => Finset.not_nonempty_empty h.1).mp
    (familyColorable_one_of_card_le (n := k+2) ?_ (by omega))
  intro s hs
  have hn : ¬ s.card ≤ k+1 := fun h => hs.2 ⟨hs.1, h⟩
  omega

/-- The `i`-th triple of consecutive vertices. -/
def tripleBlock (k : ℕ) (i : Fin (k+1)) : Finset (Fin (3*k+3)) :=
  univ.image (fun j : Fin 3 => ⟨3*i.val+j.val, by have := i.isLt; have := j.isLt; omega⟩)

theorem tripleBlock_card_le (k : ℕ) (i : Fin (k+1)) : (tripleBlock k i).card ≤ 3 := by
  simpa [tripleBlock] using card_image_le
    (s := (univ : Finset (Fin 3)))
    (f := fun j : Fin 3 => (⟨3*i.val+j.val, by have := i.isLt; have := j.isLt; omega⟩ :
      Fin (3*k+3)))

/-- The join of `k+1` three-point sets, with vertices grouped into consecutive triples. -/
def threeJoin (k : ℕ) : Cx (3*k+2) where
  faces := {s | s.Nonempty ∧ ∀ i : Fin (k+1), (s ∩ tripleBlock k i).card ≤ 1}
  nonempty_of_mem _ hs := hs.1
  down_closed _ hs _ hsub hne := ⟨hne, fun i =>
    (card_le_card (inter_subset_inter hsub subset_rfl)).trans (hs.2 i)⟩

theorem mem_tripleBlock {k : ℕ} {i : Fin (k+1)} {v : Fin (3*k+3)} :
    v ∈ tripleBlock k i ↔ v.val / 3 = i.val := by
  simp only [tripleBlock, mem_image, mem_univ, true_and, Fin.ext_iff]
  constructor
  · rintro ⟨j, hj⟩
    have := j.isLt
    omega
  · intro h
    exact ⟨⟨v.val % 3, Nat.mod_lt _ (by omega)⟩, by simp only; omega⟩

/-- The join of triples is the rainbow complex of the coloring `v ↦ ⌊v/3⌋`. -/
theorem threeJoin_eq_rainbowComplex (k : ℕ) :
    threeJoin k = rainbowComplex (fun v : Fin (3*k+3) => (⟨v.val / 3, by omega⟩ : Fin (k+1))) := by
  apply Cx.eq_of_faces_eq
  ext s
  refine and_congr_right fun _ => ⟨fun h a ha b hb hab => ?_, fun h i => ?_⟩
  · have hab' : a.val / 3 = b.val / 3 := congrArg Fin.val hab
    have hi : a.val / 3 < k+1 := by omega
    exact card_le_one.mp (h ⟨a.val / 3, hi⟩) a (mem_inter.mpr ⟨ha, mem_tripleBlock.mpr rfl⟩)
      b (mem_inter.mpr ⟨hb, mem_tripleBlock.mpr hab'.symm⟩)
  · refine card_le_one.mpr fun a ha b hb => h (mem_inter.mp ha).1 (mem_inter.mp hb).1 ?_
    apply Fin.ext
    change a.val / 3 = b.val / 3
    rw [mem_tripleBlock.mp (mem_inter.mp ha).2, mem_tripleBlock.mp (mem_inter.mp hb).2]

/-- Color a missing face by a triple in which it has at least two vertices.
The second coloring used in Corollary 1.3 of arXiv:2010.11996. -/
theorem threeJoin_kneser_colorable (k : ℕ) :
    (kneserGraph (threeJoin k).nonfaces).Colorable (k+1) := by
  classical
  have bad (s : (threeJoin k).nonfaces) :
      ∃ i : Fin (k+1), 2 ≤ (s.val ∩ tripleBlock k i).card := by
    by_contra! h
    apply s.property.2
    change s.val.Nonempty ∧ ∀ i : Fin (k+1), (s.val ∩ tripleBlock k i).card ≤ 1
    exact ⟨s.property.1, fun i => by have := h i; omega⟩
  choose color hcolor using bad
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro s t hadj heq
  have hs := hcolor s
  rw [heq] at hs
  have ht := hcolor t
  have hdisj : Disjoint (s.val ∩ tripleBlock k (color t))
      (t.val ∩ tripleBlock k (color t)) := hadj.2.mono inter_subset_left inter_subset_left
  have hsub : (s.val ∩ tripleBlock k (color t)) ∪ (t.val ∩ tripleBlock k (color t)) ⊆
      tripleBlock k (color t) := union_subset inter_subset_right inter_subset_right
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdisj] at hcard
  have htriple := tripleBlock_card_le k (color t)
  omega

/-! ### Explicit embeddings -/

/-- Dropping two coordinates while subtracting the penultimate one has a kernel whose
nonzero vectors have full support on each affine hyperplane of fixed coordinate sum. -/
theorem sparseProjection_injective {m : ℕ} {x y : Fin (m+2) → ℝ}
    (hsum : ∑ i, x i = ∑ i, y i) (hzero : ∃ i, x i = 0 ∧ y i = 0)
    (hproj : ∀ i : Fin m,
      x i.castSucc.castSucc - x (Fin.last m).castSucc =
      y i.castSucc.castSucc - y (Fin.last m).castSucc) : x = y := by
  let w : Fin (m+2) → ℝ := x-y
  have hw : ∑ i, w i = 0 := by simpa [w, sum_sub_distrib] using sub_eq_zero.mpr hsum
  have hp (i : Fin m) : w i.castSucc.castSucc = w (Fin.last m).castSucc := by
    have := hproj i
    dsimp [w]
    linarith
  have hw' : (m : ℝ) * w (Fin.last m).castSucc + w (Fin.last m).castSucc +
      w (Fin.last (m+1)) = 0 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hw
    simpa only [hp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using hw
  have hc : w (Fin.last m).castSucc = 0 := by
    obtain ⟨i, hxi, hyi⟩ := hzero
    have hi : w i = 0 := by simp [w, hxi, hyi]
    have hcases : ∀ i : Fin (m+2), w i = 0 → w (Fin.last m).castSucc = 0 := by
      intro j
      refine Fin.lastCases ?_ (fun l => ?_) j
      · intro h
        have hpos : (0 : ℝ) < (m : ℝ)+1 := by positivity
        nlinarith [hw', h]
      · refine Fin.lastCases ?_ (fun l => ?_) l
        · exact id
        · intro h
          rwa [hp] at h
    exact hcases i hi
  have hl : w (Fin.last (m+1)) = 0 := by simpa [hc] using hw'
  funext i
  apply sub_eq_zero.mp
  change w i = 0
  refine Fin.lastCases hl (fun j => ?_) i
  exact Fin.lastCases hc (fun l => by rw [hp, hc]) j

/-- An affine projection embedding the first complex of Corollary 1.3 of
arXiv:2010.11996 into `ℝ^(2k+1)`. -/
def skeletonEmbedding (k : ℕ) :
    C(((Cx.full (2*k+2)).skel k).space, EuclideanSpace ℝ (Fin (2*k+1))) :=
  ⟨fun x => WithLp.toLp 2 (fun i =>
      x.val i.castSucc.castSucc - x.val (Fin.last (2*k+1)).castSucc),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
      ((continuous_apply _).comp continuous_subtype_val).sub
        ((continuous_apply _).comp continuous_subtype_val))⟩

theorem skeletonEmbedding_injective (k : ℕ) : Function.Injective (skeletonEmbedding k) := by
  intro x y hxy
  apply Subtype.ext
  apply sparseProjection_injective (by rw [x.property.2.1, y.property.2.1])
  · have hcard : (supp x.val ∪ supp y.val).card < (univ : Finset (Fin (2*k+3))).card := by
      have hx : (supp x.val).card ≤ k+1 := x.property.2.2.2
      have hy : (supp y.val).card ≤ k+1 := y.property.2.2.2
      have hu := card_union_le (supp x.val) (supp y.val)
      simp only [card_univ, Fintype.card_fin]
      omega
    obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hcard
    have his : i ∉ supp x.val ∧ i ∉ supp y.val := by simpa using hi
    exact ⟨i, notMem_supp.mp his.1, notMem_supp.mp his.2⟩
  · intro i
    exact congrArg (fun z : EuclideanSpace ℝ (Fin (2*k+1)) => z i) hxy

/-- The simplex skeleton in Corollary 1.3 of arXiv:2010.11996 admits an embedding in
the stated Euclidean dimension. -/
theorem skeletonEmbedding_isEmbedding (k : ℕ) : IsEmbedding (skeletonEmbedding k) :=
  ((skeletonEmbedding k).continuous.isClosedEmbedding (skeletonEmbedding_injective k)).isEmbedding

/-- A vertex in the `i`-th triple. -/
def tripleVertex (k : ℕ) (i : Fin (k+1)) (j : Fin 3) : Fin (3*k+3) :=
  ⟨3*i.val+j.val, by have := i.isLt; have := j.isLt; omega⟩

theorem tripleVertex_mem (k : ℕ) (i : Fin (k+1)) (j : Fin 3) :
    tripleVertex k i j ∈ tripleBlock k i :=
  mem_image.mpr ⟨j, mem_univ j, rfl⟩

theorem tripleVertex_bijective (k : ℕ) :
    Function.Bijective (fun p : Fin (k+1) × Fin 3 => tripleVertex k p.1 p.2) := by
  constructor
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have heq : 3*i.val+j.val = 3*i'.val+j'.val := congrArg Fin.val h
    have hj := j.isLt
    have hj' := j'.isLt
    apply Prod.ext
    · apply Fin.ext
      change i.val = i'.val
      omega
    · apply Fin.ext
      change j.val = j'.val
      omega
  · intro v
    let i : Fin (k+1) := ⟨v.val/3, by have := v.isLt; omega⟩
    let j : Fin 3 := ⟨v.val%3, Nat.mod_lt _ (by omega)⟩
    refine ⟨(i, j), ?_⟩
    apply Fin.ext
    dsimp [tripleVertex, i, j]
    omega

/-- A vector supported at at most one index is determined by its total weight and
the first moment of its index. -/
theorem sparseRow_injective {n : ℕ} [NeZero n] {x y : Fin n → ℝ}
    (hx : (supp x).card ≤ 1) (hy : (supp y).card ≤ 1)
    (hsum : ∑ i, x i = ∑ i, y i)
    (hmoment : ∑ i, (i.val : ℝ) * x i = ∑ i, (i.val : ℝ) * y i) : x = y := by
  obtain ⟨a, ha⟩ := card_le_one_iff_subset_singleton.mp hx
  obtain ⟨b, hb⟩ := card_le_one_iff_subset_singleton.mp hy
  have hxa (i : Fin n) (hi : i ≠ a) : x i = 0 :=
    notMem_supp.mp (fun h => hi (mem_singleton.mp (ha h)))
  have hyb (i : Fin n) (hi : i ≠ b) : y i = 0 :=
    notMem_supp.mp (fun h => hi (mem_singleton.mp (hb h)))
  have hsx : ∑ i, x i = x a := sum_eq_single a (fun i _ hi => hxa i hi) (by simp)
  have hsy : ∑ i, y i = y b := sum_eq_single b (fun i _ hi => hyb i hi) (by simp)
  have hmx : ∑ i, (i.val : ℝ) * x i = (a.val : ℝ) * x a :=
    sum_eq_single a (fun i _ hi => by rw [hxa i hi, mul_zero]) (by simp)
  have hmy : ∑ i, (i.val : ℝ) * y i = (b.val : ℝ) * y b :=
    sum_eq_single b (fun i _ hi => by rw [hyb i hi, mul_zero]) (by simp)
  rw [hsx, hsy] at hsum
  rw [hmx, hmy, ← hsum] at hmoment
  by_cases hz : x a = 0
  · have hx0 : x = 0 := by
      funext i
      by_cases hi : i = a
      · simpa [hi] using hz
      · exact hxa i hi
    have hy0 : y = 0 := by
      funext i
      by_cases hi : i = b
      · simpa [hi] using hsum.symm.trans hz
      · exact hyb i hi
    exact hx0.trans hy0.symm
  · have hab : a = b := by
      apply Fin.ext
      exact_mod_cast mul_right_cancel₀ hz hmoment
    subst b
    funext i
    by_cases hi : i = a
    · simpa [hi] using hsum
    · rw [hxa i hi, hyb i hi]

def tripleWeight (k : ℕ) (x : Fin (3*k+3) → ℝ) (i : Fin (k+1)) : ℝ :=
  ∑ j : Fin 3, x (tripleVertex k i j)

def tripleMoment (k : ℕ) (x : Fin (3*k+3) → ℝ) (i : Fin (k+1)) : ℝ :=
  ∑ j : Fin 3, (j.val : ℝ) * x (tripleVertex k i j)

theorem tripleWeight_sum (k : ℕ) (x : Fin (3*k+3) → ℝ) :
    ∑ i, tripleWeight k x i = ∑ v, x v := by
  unfold tripleWeight
  calc
    ∑ i, ∑ j, x (tripleVertex k i j) =
        ∑ p : Fin (k+1) × Fin 3, x (tripleVertex k p.1 p.2) :=
      (Fintype.sum_prod_type (fun p : Fin (k+1) × Fin 3 =>
        x (tripleVertex k p.1 p.2))).symm
    _ = ∑ v, x v := (tripleVertex_bijective k).sum_comp x

theorem threeJoin_row_sparse (k : ℕ) (x : (threeJoin k).space) (i : Fin (k+1)) :
    (supp (fun j : Fin 3 => x.val (tripleVertex k i j))).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  have hrow : (supp x.val ∩ tripleBlock k i).card ≤ 1 := x.property.2.2.2 i
  have hxa : x.val (tripleVertex k i a) ≠ 0 :=
    (mem_supp (x := fun j : Fin 3 => x.val (tripleVertex k i j)) (v := a)).mp ha
  have hxb : x.val (tripleVertex k i b) ≠ 0 :=
    (mem_supp (x := fun j : Fin 3 => x.val (tripleVertex k i j)) (v := b)).mp hb
  have hab : tripleVertex k i a = tripleVertex k i b := card_le_one.mp hrow _
    (mem_inter.mpr ⟨mem_supp.mpr hxa, tripleVertex_mem k i a⟩) _
    (mem_inter.mpr ⟨mem_supp.mpr hxb, tripleVertex_mem k i b⟩)
  have hpair : (i, a) = (i, b) := by
    apply (tripleVertex_bijective k).1
    exact hab
  exact congrArg Prod.snd hpair

/-- Coordinates for the join of triples: the first `k` block weights and all `k+1`
block moments. The last weight is recovered from the total barycentric weight. -/
def threeJoinCoords (k : ℕ) (x : Fin (3*k+3) → ℝ) (i : Fin (2*k+1)) : ℝ :=
  if h : i.val < k then tripleWeight k x ⟨i.val, by omega⟩
  else tripleMoment k x ⟨i.val-k, by have := i.isLt; omega⟩

theorem threeJoinCoords_weight (k : ℕ) (x : Fin (3*k+3) → ℝ) (i : Fin k) :
    threeJoinCoords k x ⟨i.val, by have := i.isLt; omega⟩ =
      tripleWeight k x i.castSucc := by
  simp only [threeJoinCoords, i.isLt, dite_eq_left]
  rfl

theorem threeJoinCoords_moment (k : ℕ) (x : Fin (3*k+3) → ℝ) (i : Fin (k+1)) :
    threeJoinCoords k x ⟨k+i.val, by have := i.isLt; omega⟩ = tripleMoment k x i := by
  simp [threeJoinCoords, show ¬ k+i.val < k by omega]

/-- An explicit embedding of the second complex in Corollary 1.3 of arXiv:2010.11996
into `ℝ^(2k+1)`. -/
def threeJoinEmbedding (k : ℕ) : C((threeJoin k).space, EuclideanSpace ℝ (Fin (2*k+1))) :=
  ⟨fun x => WithLp.toLp 2 (threeJoinCoords k x.val),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      unfold threeJoinCoords
      split_ifs
      · exact continuous_finsetSum _ fun j _ =>
          (continuous_apply _).comp continuous_subtype_val
      · exact continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((continuous_apply _).comp continuous_subtype_val))⟩

theorem threeJoinEmbedding_injective (k : ℕ) : Function.Injective (threeJoinEmbedding k) := by
  intro x y hxy
  have hw (i : Fin k) : tripleWeight k x.val i.castSucc = tripleWeight k y.val i.castSucc := by
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin (2*k+1)) =>
      z ⟨i.val, by have := i.isLt; omega⟩) hxy
    change threeJoinCoords k x.val _ = threeJoinCoords k y.val _ at h
    simpa only [threeJoinCoords_weight] using h
  have hm (i : Fin (k+1)) : tripleMoment k x.val i = tripleMoment k y.val i := by
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin (2*k+1)) =>
      z ⟨k+i.val, by have := i.isLt; omega⟩) hxy
    change threeJoinCoords k x.val _ = threeJoinCoords k y.val _ at h
    simpa only [threeJoinCoords_moment] using h
  have hsum : ∑ i, tripleWeight k x.val i = ∑ i, tripleWeight k y.val i := by
    rw [tripleWeight_sum, tripleWeight_sum, x.property.2.1, y.property.2.1]
  have hwl : tripleWeight k x.val (Fin.last k) = tripleWeight k y.val (Fin.last k) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hsum
    have hp := sum_congr rfl (fun i (_ : i ∈ (univ : Finset (Fin k))) => hw i)
    linarith
  have hweights (i : Fin (k+1)) : tripleWeight k x.val i = tripleWeight k y.val i :=
    Fin.lastCases hwl hw i
  apply Subtype.ext
  funext v
  obtain ⟨⟨i, j⟩, rfl⟩ := (tripleVertex_bijective k).2 v
  exact congrFun (sparseRow_injective (threeJoin_row_sparse k x i) (threeJoin_row_sparse k y i)
    (hweights i) (hm i)) j

/-- The join of triples in Corollary 1.3 of arXiv:2010.11996 admits an embedding in
the stated Euclidean dimension. -/
theorem threeJoinEmbedding_isEmbedding (k : ℕ) : IsEmbedding (threeJoinEmbedding k) :=
  ((threeJoinEmbedding k).continuous.isClosedEmbedding (threeJoinEmbedding_injective k)).isEmbedding

end TopComb.Embedding
