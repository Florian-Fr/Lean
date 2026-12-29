module

public import TopComb.MatroidGeometry.BasisCoverings
public import TopComb.MatroidGeometry.PartitionMatroid
public import TopComb.TropicalConvexity.Hull

/-!
# The tropical colorful Carathéodory theorem with matroids

Let `M` be a matroid on `E` and let `V e`, `e ∈ E`, be points with `d` coordinates in `ℝ ∪ {-∞}`,
that is functions `ι → WithBot ℝ` with `|ι| = d`. The theorems give a base `B` of `M` such that `0`
is in the tropical convex hull of the points `V e`, `e ∈ B`.

* `exists_isBase_zero_mem_tropicalConvexHull`: **it suffices that `0` is in the tropical convex hull
  of `V(B ∪ C)` for every base `B` and every cocircuit `C`**, if the rank of `M` is at least
  `d + 1`. By `exists_isBase_mem_zero_mem_tropicalConvexHull` the base can be chosen with a
  prescribed element `e` that is not a loop.
* `exists_isBase_coe_mem_tropicalConvexHull_of_spanning`: for a matroid of any rank it suffices that
  the point is in the hull of `V(S)` for all spanning sets `S` whose complement has rank at most
  `d`. This is the tropical form of the theorem of Kalai and Meshulam.
* `exists_isBase_zero_mem_tropicalConvexHull_of_isCocircuit_union`: **it suffices that `0` is in the
  tropical convex hull of `V(C ∪ D)` for any two distinct cocircuits `C` and `D`**, if the rank is
  at least `d + 1`.
* `exists_colorful_coe_mem_tropicalConvexHull`: **the tropical colorful Carathéodory theorem** of
  Gaubert and Meunier, the case of a partition matroid. The versions
  `exists_colorful_coe_mem_tropicalConvexHull_of_union_transversal` and
  `exists_colorful_coe_mem_tropicalConvexHull_of_pairwise` have the weaker conditions of the two
  theorems for matroids.

The theorems hold for every point `p` with finite coordinates in the place of `0`. The condition on
the rank cannot be omitted, see `TopComb.TropicalConvexity.RankCondition`.

By the tropical Farkas lemma `0` is in the hull of `V(B)` if and only if the elements of `B` have
all `d + 1` sectors as neighbors in the covector graph. So the theorems follow from
`TopComb.MatroidGeometry.BasisCoverings`.

## References

* G. Loho, R. Sanyal, *Tropical Carathéodory with Matroids*, arXiv:1912.11262.
* S. Gaubert, F. Meunier, *Carathéodory, Helly and the others in the max-plus world*, Discrete
  Comput. Geom. 43 (2010), 648–662.
* G. Kalai, R. Meshulam, *A topological colorful Helly theorem*, Adv. Math. 191 (2005), 305–311.
-/

@[expose] public section

open Set Matroid TopComb.MatroidGeometry

namespace TopComb.TropicalConvexity

variable {ι E : Type*} [Fintype ι] {M : Matroid E} {V : E → ι → WithBot ℝ} {p : ι → ℝ} {e : E}

theorem coe_mem_tropicalConvexHull_image_iff {S : Set E} :
    (fun i => (p i : WithBot ℝ)) ∈ tropicalConvexHull (V '' S) ↔
      ∀ i, ∃ u ∈ S, i ∈ sectorIndices (fun i => (p i : WithBot ℝ)) (V u) := by
  simp only [coe_mem_tropicalConvexHull_iff, exists_mem_image]

/-! ### Matroids -/

/-- **The tropical colorful Carathéodory theorem for matroids and spanning sets.** Let `M` be a
matroid on `E` and `V e`, `e ∈ E`, points with `d` coordinates in `ℝ ∪ {-∞}`. If a point `p` with
finite coordinates is in the tropical convex hull of `V(S)` for every spanning set `S` whose
complement has rank at most `d`, then `p` is in the tropical convex hull of `V(B)` for some base
`B`. This is the tropical form of Theorem 1.2 of arXiv:1912.11262, which is due to Kalai and
Meshulam. -/
theorem exists_isBase_coe_mem_tropicalConvexHull_of_spanning
    (h : ∀ S, M.Spanning S → M.eRk (M.E \ S) ≤ Fintype.card ι →
      (fun i => (p i : WithBot ℝ)) ∈ tropicalConvexHull (V '' S)) :
    ∃ B, M.IsBase B ∧ (fun i => (p i : WithBot ℝ)) ∈ tropicalConvexHull (V '' B) := by
  simp only [coe_mem_tropicalConvexHull_image_iff] at h ⊢
  refine exists_isBase_forall_exists_mem fun U hU hr => h U hU ?_
  rwa [Fintype.card_option, Nat.cast_succ, ENat.lt_add_one_iff (ENat.natCast_ne_top _)] at hr

/-- **The tropical colorful Carathéodory theorem for matroids and a point `p`** with finite
coordinates and a prescribed element `e` of the base; see
`exists_isBase_mem_zero_mem_tropicalConvexHull`. -/
theorem exists_isBase_mem_coe_mem_tropicalConvexHull (hr : Fintype.card ι + 1 ≤ M.eRank)
    (h : ∀ B C, M.IsBase B → M.IsCocircuit C →
      (fun i => (p i : WithBot ℝ)) ∈ tropicalConvexHull (V '' (B ∪ C))) (he : M.IsNonloop e) :
    ∃ B, M.IsBase B ∧ e ∈ B ∧ (fun i => (p i : WithBot ℝ)) ∈ tropicalConvexHull (V '' B) := by
  simp only [coe_mem_tropicalConvexHull_image_iff] at h ⊢
  exact exists_isBase_mem_of_union_isCocircuit (by simpa using hr) he
    (sectorIndices_coe_nonempty p (V e)) h

/-- The tropical colorful Carathéodory theorem for matroids and a point `p` with finite coordinates;
see `exists_isBase_zero_mem_tropicalConvexHull`. -/
theorem exists_isBase_coe_mem_tropicalConvexHull (hr : Fintype.card ι + 1 ≤ M.eRank)
    (h : ∀ B C, M.IsBase B → M.IsCocircuit C →
      (fun i => (p i : WithBot ℝ)) ∈ tropicalConvexHull (V '' (B ∪ C))) :
    ∃ B, M.IsBase B ∧ (fun i => (p i : WithBot ℝ)) ∈ tropicalConvexHull (V '' B) := by
  simp only [coe_mem_tropicalConvexHull_image_iff] at h ⊢
  exact exists_isBase_of_union_isCocircuit (by simpa using hr) h

/-- **The tropical colorful Carathéodory theorem for matroids** (Theorem 1.3 of arXiv:1912.11262).
Let `M` be a matroid of rank at least `d + 1` on `E` and `V e`, `e ∈ E`, points with `d` coordinates
in `ℝ ∪ {-∞}`. If `0` is in the tropical convex hull of `V(B ∪ C)` for every base `B` and every
cocircuit `C` of `M`, then `0` is in the tropical convex hull of `V(B)` for some base `B`. -/
theorem exists_isBase_zero_mem_tropicalConvexHull (hr : Fintype.card ι + 1 ≤ M.eRank)
    (h : ∀ B C, M.IsBase B → M.IsCocircuit C → 0 ∈ tropicalConvexHull (V '' (B ∪ C))) :
    ∃ B, M.IsBase B ∧ 0 ∈ tropicalConvexHull (V '' B) :=
  exists_isBase_coe_mem_tropicalConvexHull (p := 0) hr h

/-- **The tropical colorful Carathéodory theorem for matroids with a prescribed element** (Corollary
2.7 of arXiv:1912.11262). Let `M` and `V` satisfy the conditions of
`exists_isBase_zero_mem_tropicalConvexHull`. If `e` is not a loop, then there is a base `B` with
`e ∈ B` such that `0` is in the tropical convex hull of `V(B)`. -/
theorem exists_isBase_mem_zero_mem_tropicalConvexHull (hr : Fintype.card ι + 1 ≤ M.eRank)
    (h : ∀ B C, M.IsBase B → M.IsCocircuit C → 0 ∈ tropicalConvexHull (V '' (B ∪ C)))
    (he : M.IsNonloop e) : ∃ B, M.IsBase B ∧ e ∈ B ∧ 0 ∈ tropicalConvexHull (V '' B) :=
  exists_isBase_mem_coe_mem_tropicalConvexHull (p := 0) hr h he

/-- The theorem on unions of two cocircuits for a point `p` with finite coordinates; see
`exists_isBase_zero_mem_tropicalConvexHull_of_isCocircuit_union`. -/
theorem exists_isBase_coe_mem_tropicalConvexHull_of_isCocircuit_union
    (hr : Fintype.card ι + 1 ≤ M.eRank)
    (h : ∀ C D, M.IsCocircuit C → M.IsCocircuit D → C ≠ D →
      (fun i => (p i : WithBot ℝ)) ∈ tropicalConvexHull (V '' (C ∪ D))) :
    ∃ B, M.IsBase B ∧ (fun i => (p i : WithBot ℝ)) ∈ tropicalConvexHull (V '' B) := by
  simp only [coe_mem_tropicalConvexHull_image_iff] at h ⊢
  exact exists_isBase_of_isCocircuit_union_isCocircuit (by simpa using hr)
    (fun u => sectorIndices_coe_nonempty p (V u)) h

/-- **The tropical colorful Carathéodory theorem for unions of two cocircuits** (Theorem 2.11 of
arXiv:1912.11262, for rank equal to `d + 1`). Let `M` be a matroid of rank at least `d + 1` on `E`
and `V e`, `e ∈ E`, points with `d` coordinates in `ℝ ∪ {-∞}`. If `0` is in the tropical convex hull
of `V(C ∪ D)` for any two distinct cocircuits `C` and `D` of `M`, then `0` is in the tropical convex
hull of `V(B)` for some base `B`. -/
theorem exists_isBase_zero_mem_tropicalConvexHull_of_isCocircuit_union
    (hr : Fintype.card ι + 1 ≤ M.eRank)
    (h : ∀ C D, M.IsCocircuit C → M.IsCocircuit D → C ≠ D →
      0 ∈ tropicalConvexHull (V '' (C ∪ D))) :
    ∃ B, M.IsBase B ∧ 0 ∈ tropicalConvexHull (V '' B) :=
  exists_isBase_coe_mem_tropicalConvexHull_of_isCocircuit_union (p := 0) hr h

/-! ### Color classes -/

section Transversals

variable {X κ : Type*} {C : κ → Set X}

private theorem fst_surjective (hne : ∀ i, (C i).Nonempty) :
    (Sigma.fst : (Σ i, C i) → κ).Surjective := fun i =>
  let ⟨x, hx⟩ := hne i
  ⟨⟨i, x, hx⟩, rfl⟩

private theorem exists_transversal {B : Set (Σ i, C i)} (hne : ∀ i, (C i).Nonempty)
    (hB : (partitionMatroid (Sigma.fst : (Σ i, C i) → κ)).IsBase B) :
    ∃ u : κ → X, (∀ i, u i ∈ C i) ∧ (fun x : Σ i, C i => (x.2 : X)) '' B = range u := by
  obtain ⟨g, hg, rfl⟩ := (isBase_partitionMatroid_iff_exists (fst_surjective hne)).1 hB
  have h : ∀ (x : Σ i, C i) (i : κ), x.1 = i → (x.2 : X) ∈ C i := by
    rintro x _ rfl
    exact x.2.2
  exact ⟨fun i => (g i).2, fun i => h _ i (hg i), (range_comp _ _).symm⟩

private theorem image_fst_preimage (i : κ) :
    (fun x : Σ i, C i => (x.2 : X)) '' (Sigma.fst ⁻¹' {i}) = C i := by
  ext x
  constructor
  · rintro ⟨⟨j, y⟩, rfl, rfl⟩
    exact y.2
  · exact fun hx => ⟨⟨i, x, hx⟩, rfl, rfl⟩

end Transversals

section Colorful

variable {κ : Type*} [Fintype κ] {C : κ → Set (ι → WithBot ℝ)}

/-- **A strong form of the tropical colorful Carathéodory theorem.** Let `C i`, `i ∈ κ`, be at least
`d + 1` nonempty sets of points with `d` coordinates in `ℝ ∪ {-∞}`. If a point `p` with finite
coordinates is in the tropical convex hull of `C i` and the points `u j`, `j ≠ i`, for all `i` and
all choices of `u j ∈ C j`, then `p` is in the tropical convex hull of a set of the form `{u i}`
with `u i ∈ C i`. This is `exists_isBase_coe_mem_tropicalConvexHull` for partition matroids. -/
theorem exists_colorful_coe_mem_tropicalConvexHull_of_union_transversal
    (hκ : Fintype.card ι + 1 ≤ Fintype.card κ) (hne : ∀ i, (C i).Nonempty)
    (h : ∀ i, ∀ u : κ → ι → WithBot ℝ, (∀ j, u j ∈ C j) →
      (fun i => (p i : WithBot ℝ)) ∈ tropicalConvexHull (C i ∪ u '' {i}ᶜ)) :
    ∃ u : κ → ι → WithBot ℝ, (∀ i, u i ∈ C i) ∧
      (fun i => (p i : WithBot ℝ)) ∈ tropicalConvexHull (range u) := by
  obtain ⟨B, hB, hpB⟩ := exists_isBase_coe_mem_tropicalConvexHull (p := p)
    (M := partitionMatroid (Sigma.fst : (Σ i, C i) → κ))
    (V := fun x => (x.2 : ι → WithBot ℝ))
    (by rw [eRank_partitionMatroid (fst_surjective hne), ENat.card_eq_coe_fintype_card]
        exact_mod_cast hκ) fun B K hB hK => by
      obtain ⟨i, rfl⟩ := (isCocircuit_partitionMatroid_iff (fst_surjective hne)).1 hK
      obtain ⟨u, hu, hBu⟩ := exists_transversal hne hB
      rw [image_union, hBu, image_fst_preimage, union_comm]
      exact tropicalConvexHull_mono (union_subset_union_right _ (image_subset_range _ _)) (h i u hu)
  obtain ⟨u, hu, hBu⟩ := exists_transversal hne hB
  exact ⟨u, hu, hBu ▸ hpB⟩

/-- **The tropical colorful Carathéodory theorem** (S. Gaubert, F. Meunier, *Carathéodory, Helly and
the others in the max-plus world* (2010)). Let `C i`, `i ∈ κ`, be at least `d + 1` sets of points
with `d` coordinates in `ℝ ∪ {-∞}`. If a point `p` with finite coordinates is in the tropical convex
hull of every set `C i`, then there are points `u i ∈ C i` such that `p` is in the tropical convex
hull of the points `u i`. -/
theorem exists_colorful_coe_mem_tropicalConvexHull (hκ : Fintype.card ι + 1 ≤ Fintype.card κ)
    (h : ∀ i, (fun i => (p i : WithBot ℝ)) ∈ tropicalConvexHull (C i)) :
    ∃ u : κ → ι → WithBot ℝ, (∀ i, u i ∈ C i) ∧
      (fun i => (p i : WithBot ℝ)) ∈ tropicalConvexHull (range u) :=
  exists_colorful_coe_mem_tropicalConvexHull_of_union_transversal hκ
    (fun i => (coe_mem_tropicalConvexHull_iff.1 (h i) none).imp fun _ h => h.1)
    fun i _ _ => tropicalConvexHull_mono subset_union_left (h i)

/-- **The tropical colorful Carathéodory theorem for unions of two color classes.** Let `C i`,
`i ∈ κ`, be at least `d + 1` nonempty sets of points with `d` coordinates in `ℝ ∪ {-∞}`. If a point
`p` with finite coordinates is in the tropical convex hull of `C i ∪ C j` for all `i ≠ j`, then
there are points `u i ∈ C i` such that `p` is in the tropical convex hull of the points `u i`. This
is `exists_isBase_coe_mem_tropicalConvexHull_of_isCocircuit_union` for partition matroids. -/
theorem exists_colorful_coe_mem_tropicalConvexHull_of_pairwise
    (hκ : Fintype.card ι + 1 ≤ Fintype.card κ) (hne : ∀ i, (C i).Nonempty)
    (h : ∀ i j, i ≠ j → (fun i => (p i : WithBot ℝ)) ∈ tropicalConvexHull (C i ∪ C j)) :
    ∃ u : κ → ι → WithBot ℝ, (∀ i, u i ∈ C i) ∧
      (fun i => (p i : WithBot ℝ)) ∈ tropicalConvexHull (range u) := by
  obtain ⟨B, hB, hpB⟩ := exists_isBase_coe_mem_tropicalConvexHull_of_isCocircuit_union (p := p)
    (M := partitionMatroid (Sigma.fst : (Σ i, C i) → κ))
    (V := fun x => (x.2 : ι → WithBot ℝ))
    (by rw [eRank_partitionMatroid (fst_surjective hne), ENat.card_eq_coe_fintype_card]
        exact_mod_cast hκ) fun K L hK hL hKL => by
      obtain ⟨i, rfl⟩ := (isCocircuit_partitionMatroid_iff (fst_surjective hne)).1 hK
      obtain ⟨j, rfl⟩ := (isCocircuit_partitionMatroid_iff (fst_surjective hne)).1 hL
      rw [image_union, image_fst_preimage, image_fst_preimage]
      exact h i j fun hij => hKL (by rw [hij])
  obtain ⟨u, hu, hBu⟩ := exists_transversal hne hB
  exact ⟨u, hu, hBu ▸ hpB⟩

end Colorful

end TopComb.TropicalConvexity
