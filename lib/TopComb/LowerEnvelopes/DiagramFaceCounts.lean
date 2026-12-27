module

public import TopComb.LowerEnvelopes.PolygonDiagrams

/-!
# The number of the faces of the projected envelope away from the walls

Consider the projection of the lower envelope of a family of polygons in space. The number of
the inner vertices, and the number of the vertices, edges and polygons that contain a point on no
wall, are bounded by the number of the germs of edges at the inner vertices.

A cell is a set of points at which all walls have given signs and the lowest polygons are given. If
the closure of a cell contains an inner vertex, then the cell is counted there. If the closure
contains a point of a wall, then the cell meets every parallel that is close to the wall on one of
its sides, and the parallel meets few cells by the bound for the lower envelope of segments.

## Main definitions

* `TopComb.LowerEnvelopes.PolygonFamily.innerVertices`: the vertices that lie on no wall.
* `TopComb.LowerEnvelopes.PolygonFamily.cellKey`: the data that describe a cell.

## Main results

* `TopComb.LowerEnvelopes.PolygonFamily.ncard_innerVertices_le`: there are at most as many inner
  vertices as germs.
* `TopComb.LowerEnvelopes.PolygonFamily.ncard_range_cellKey_line_le`: the number of the cells that
  meet a line.
* `TopComb.LowerEnvelopes.PolygonFamily.ncard_offWalls_faces_le`: the number of the faces that
  contain a point on no wall.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.5.
-/

@[expose] public section

open Filter Topology

namespace TopComb.LowerEnvelopes.PolygonFamily

variable {ι κ : Type*} {F : PolygonFamily ι κ} {S : Finset ι} {x y : ℝ × ℝ}

/-- **The inner vertices** of the projection of the lower envelope: the points on no wall at which
the gradients of the lowest functions do not lie on a line. -/
def innerVertices (F : PolygonFamily ι κ) (S : Finset ι) : Set (ℝ × ℝ) :=
  {x | F.OffWalls S x ∧ Spread F.slope (F.lowest S x)}

/-- The germs at an inner vertex correspond to the directions with ties. -/
theorem mem_germs_iff {u : ℝ × ℝ} : (x, u) ∈ F.germs S ↔
    x ∈ F.innerVertices S ∧ u ∈ tieDirections F.slope (F.lowest S x) :=
  ⟨fun h => ⟨⟨h.2.1, h.2.2.1⟩, h.1, h.2.2.2⟩, fun h => ⟨h.2.1, h.1.1, h.1.2, h.2.2⟩⟩

theorem innerVertices_subset : F.innerVertices S ⊆ Prod.fst '' F.germs S := by
  intro x hx
  obtain ⟨u, hu⟩ := nonempty_tieDirections (finite_lowest x) hx.2
  exact ⟨(x, u), mem_germs_iff.2 ⟨hx, hu⟩, rfl⟩

theorem finite_innerVertices : (F.innerVertices S).Finite :=
  (finite_germs.image _).subset innerVertices_subset

/-- There are at most as many inner vertices as germs. -/
theorem ncard_innerVertices_le : (F.innerVertices S).ncard ≤ (F.germs S).ncard :=
  (Set.ncard_le_ncard innerVertices_subset (finite_germs.image _)).trans
    (Set.ncard_image_le finite_germs)

/-- The number of germs is the sum of the numbers of the directions with ties at the inner
vertices. -/
theorem sum_ncard_tieDirections : ∑ x ∈ (finite_innerVertices (F := F) (S := S)).toFinset,
    (tieDirections F.slope (F.lowest S x)).ncard = (F.germs S).ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card _ (finite_germs (F := F) (S := S)),
    Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
      (t := (finite_innerVertices (F := F) (S := S)).toFinset)]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := (Set.Finite.mem_toFinset _).1 hx
    rw [← Set.ncard_coe_finset]
    rw [← Set.InjOn.ncard_image (f := fun u : ℝ × ℝ => (x, u))
      fun u _ v _ h => congrArg Prod.snd h]
    congr 1
    ext ⟨x', u⟩
    simp only [Set.mem_image, Prod.mk.injEq, Finset.coe_filter, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u', h1, rfl, rfl⟩
      exact ⟨mem_germs_iff.2 ⟨hx', h1⟩, rfl⟩
    · rintro ⟨h1, rfl⟩
      exact ⟨u, (mem_germs_iff.1 h1).2, rfl, rfl⟩
  · rintro ⟨x, u⟩ h
    exact (Set.Finite.mem_toFinset _).2
      (mem_germs_iff.1 ((Set.Finite.mem_toFinset _).1 h)).1

/-! ### Cells and their data -/

/-- The signs of the walls at `x` and the set of the lowest polygons above `x`. -/
noncomputable def cellKey (F : PolygonFamily ι κ) (S : Finset ι) (x : ℝ × ℝ) :
    (S → κ → SignType) × Set ι :=
  (fun i e => SignType.sign (F.wall i e x), F.lowest S x)

theorem cellKey_eq_iff : F.cellKey S y = F.cellKey S x ↔ F.SameCell S x y := by
  simp only [cellKey, Prod.mk.injEq, SameCell, funext_iff, Subtype.forall]

theorem finite_range_cellKey [Finite κ] : (Set.range (F.cellKey S)).Finite := by
  refine (Set.finite_univ.prod S.finite_toSet.finite_subsets).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨Set.mem_univ _, fun i hi => hi.1⟩

theorem mem_lowest_planeSection {q w : ℝ × ℝ} (hw : w ≠ 0) (i : S) (t : ℝ) :
    i ∈ (F.planeSection S q w).lowest t ↔ i.1 ∈ F.lowest S (q + t • w) := by
  simp only [SegmentFamily.lowest, lowest, Set.mem_ofPred_eq, mem_dom_planeSection hw,
    val_planeSection, Subtype.forall, i.2, true_and]

theorem lowest_eq_of_planeSection {q w : ℝ × ℝ} (hw : w ≠ 0) {s t : ℝ}
    (h : (F.planeSection S q w).lowest s = (F.planeSection S q w).lowest t) :
    F.lowest S (q + s • w) = F.lowest S (q + t • w) := by
  ext i
  constructor
  · intro hi
    exact (mem_lowest_planeSection hw ⟨i, hi.1⟩ t).1
      (h ▸ (mem_lowest_planeSection hw ⟨i, hi.1⟩ s).2 hi)
  · intro hi
    exact (mem_lowest_planeSection hw ⟨i, hi.1⟩ s).1
      (h.symm ▸ (mem_lowest_planeSection hw ⟨i, hi.1⟩ t).2 hi)

/-- The points of the line `{q + t w}` in which it crosses a wall. -/
def wallCrossings (F : PolygonFamily ι κ) (S : Finset ι) (q w : ℝ × ℝ) : Set ℝ :=
  {t | ∃ i ∈ S, ∃ e, (F.wall i e).linear w ≠ 0 ∧ F.wall i e (q + t • w) = 0}

theorem wallCrossings_bound [Fintype κ] (q w : ℝ × ℝ) : (F.wallCrossings S q w).Finite ∧
    (F.wallCrossings S q w).ncard ≤ S.card * Fintype.card κ := by
  have h : ∀ t ∈ F.wallCrossings S q w, ∃ r : S × κ, (F.wall r.1 r.2).linear w ≠ 0 ∧
      F.wall r.1 r.2 (q + t • w) = 0 := fun t ⟨i, hi, e, h⟩ => ⟨(⟨i, hi⟩, e), h⟩
  rcases (F.wallCrossings S q w).eq_empty_or_nonempty with h0 | ⟨t₀, ht₀⟩
  · simp [h0]
  have : Nonempty (S × κ) := ⟨(h t₀ ht₀).choose⟩
  choose! r hr using h
  have hinj : Set.InjOn r (F.wallCrossings S q w) := by
    intro s hs t ht hst
    obtain ⟨h1, h2⟩ := hr s hs
    obtain ⟨-, h3⟩ := hr t ht
    rw [← hst] at h3
    rw [F.wall_add, map_smul, smul_eq_mul] at h2 h3
    exact mul_right_cancel₀ h1 (by linarith)
  refine ⟨Set.Finite.of_injOn (fun _ _ => Set.mem_univ _) hinj Set.finite_univ, ?_⟩
  refine (Set.ncard_le_ncard_of_injOn r (fun _ _ => Set.mem_univ _) hinj
    Set.finite_univ).trans ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_coe]

private theorem sign_eq_of_mul_pos {a b : ℝ} (h : 0 < a * b) :
    SignType.sign b = SignType.sign a := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with h | h
  · rw [sign_pos h.1, sign_pos h.2]
  · rw [sign_neg h.1, sign_neg h.2]

/-- Along a line the signs of the walls are locally constant except at crossings with walls. -/
theorem eventually_sign_wall_eq [Finite κ] {q w : ℝ × ℝ} {t : ℝ}
    (ht : t ∉ F.wallCrossings S q w) : ∀ᶠ s in 𝓝 t, ∀ i ∈ S, ∀ e,
      SignType.sign (F.wall i e (q + s • w)) = SignType.sign (F.wall i e (q + t • w)) := by
  refine (Filter.eventually_all_finset S).2 fun i hi => eventually_all.2 fun e => ?_
  by_cases h1 : (F.wall i e).linear w = 0
  · refine Eventually.of_forall fun s => ?_
    simp only [F.wall_add, map_smul, h1, smul_zero]
  · have h2 : F.wall i e (q + t • w) ≠ 0 := fun h2 => ht ⟨i, hi, e, h1, h2⟩
    have h3 : Continuous fun s : ℝ => F.wall i e (q + t • w) * F.wall i e (q + s • w) :=
      continuous_const.mul ((F.continuous_wall i e).comp
        (continuous_const.add (continuous_id.smul continuous_const)))
    exact (continuousAt_const.eventually_lt h3.continuousAt (mul_self_pos.2 h2)).mono
      fun s hs => sign_eq_of_mul_pos hs

/-- **The cells on a line**: for `m` polygons with `e` sides a line meets at most
`2 (m e + 3 σ(m)) + 1` cells. -/
theorem ncard_range_cellKey_line_le [Fintype κ] (q : ℝ × ℝ) {w : ℝ × ℝ} (hw : w ≠ 0) :
    (Set.range fun t : ℝ => F.cellKey S (q + t • w)).ncard ≤
      2 * (S.card * Fintype.card κ + 3 * maxSegmentPieces S.card) + 1 := by
  obtain ⟨h1, h2⟩ := F.wallCrossings_bound (S := S) q w
  have h3 := (F.planeSection S q w).finite_changes
  have h4 := (F.planeSection S q w).ncard_changes_le
  rw [Fintype.card_coe] at h4
  have h5 := Set.ncard_union_le (F.wallCrossings S q w) (F.planeSection S q w).changes
  have h6 := (PlanarDiagram.ncard_range_le (g := fun t : ℝ => F.cellKey S (q + t • w))
    (h1.union h3) fun t ht => ?_).2
  · omega
  · simp only [Set.mem_union, not_or, SegmentFamily.changes, Set.mem_ofPred_eq, not_not] at ht
    filter_upwards [eventually_sign_wall_eq ht.1, ht.2] with s hs hs'
    exact cellKey_eq_iff.2 ⟨hs, lowest_eq_of_planeSection hw hs'⟩

/-! ### The number of the cells that avoid the walls -/

/-- The cells that avoid the walls and whose closure meets the wall `(l, e)`. -/
private def wallKeys (F : PolygonFamily ι κ) (S : Finset ι) (l : ι) (e : κ) :
    Set ((S → κ → SignType) × Set ι) :=
  {k | ∃ x, F.OffWalls S x ∧ F.cellKey S x = k ∧ ∃ y ∈ F.cellClosure S x, F.wall l e y = 0}

private theorem ncard_wallKeys_le [Fintype κ] {l : ι} (hl : l ∈ S) (e : κ) :
    (wallKeys F S l e).ncard ≤
      2 * (2 * (S.card * Fintype.card κ + 3 * maxSegmentPieces S.card) + 1) := by
  have hfin : (wallKeys F S l e).Finite := finite_range_cellKey.subset fun k ⟨x, _, h, _⟩ =>
    ⟨x, h⟩
  obtain ⟨q, v, w, hw, -, hφ, hline⟩ := exists_line_coordinates (F.linear_wall_ne_zero l e)
  -- the cell meets every parallel that is close enough
  have h1 : ∀ k ∈ wallKeys F S l e, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      k ∈ (Set.range fun t : ℝ => F.cellKey S (q + ε • v + t • w)) ∪
        Set.range fun t : ℝ => F.cellKey S (q + (-ε) • v + t • w) := by
    rintro k ⟨x, hx, rfl, y, hy, hy0⟩
    have hx0 := hx l hl e
    have h2 : ∀ δ : ℝ, 0 < δ / F.wall l e x → δ / F.wall l e x ≤ 1 →
        F.cellKey S x ∈ Set.range fun t : ℝ => F.cellKey S (q + δ • v + t • w) := by
      intro δ h3 h4
      have h5 := sameCell_add_smul hy h3 h4
      obtain ⟨t, ht⟩ := hline (y + (δ / F.wall l e x) • (x - y))
      rw [wall_add_smul_sub, hy0, mul_zero, zero_add, div_mul_cancel₀ _ hx0] at ht
      refine ⟨t, ?_⟩
      dsimp only
      rw [← ht]
      exact cellKey_eq_iff.2 h5
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (gt_mem_nhds (abs_pos.2 hx0))] with ε hε hε'
    replace hε : 0 < ε := hε
    rcases lt_or_gt_of_ne hx0 with h3 | h3
    · rw [abs_of_neg h3] at hε'
      refine Or.inr (h2 _ (div_pos_of_neg_of_neg (neg_lt_zero.2 hε) h3) ?_)
      exact (div_le_one_of_neg h3).2 (by linarith)
    · rw [abs_of_pos h3] at hε'
      exact Or.inl (h2 _ (div_pos hε h3) ((div_le_one h3).2 hε'.le))
  obtain ⟨ε, hε⟩ := ((eventually_all_finite hfin).2 h1).exists
  have h2 := Set.ncard_le_ncard hε ((finite_range_cellKey.subset (by
    rintro _ ⟨t, rfl⟩
    exact ⟨_, rfl⟩)).union (finite_range_cellKey.subset (by
    rintro _ ⟨t, rfl⟩
    exact ⟨_, rfl⟩)))
  have h3 := Set.ncard_union_le (Set.range fun t : ℝ => F.cellKey S (q + ε • v + t • w))
    (Set.range fun t : ℝ => F.cellKey S (q + (-ε) • v + t • w))
  have h4 := ncard_range_cellKey_line_le (F := F) (S := S) (q + ε • v) hw
  have h5 := ncard_range_cellKey_line_le (F := F) (S := S) (q + (-ε) • v) hw
  omega

/-- The cells that avoid the walls and whose closure contains the point `y`. -/
private def vertexKeys (F : PolygonFamily ι κ) (S : Finset ι) (y : ℝ × ℝ) :
    Set ((S → κ → SignType) × Set ι) :=
  {k | ∃ x, F.OffWalls S x ∧ F.cellKey S x = k ∧ y ∈ F.cellClosure S x}

private theorem ncard_vertexKeys_le [Finite κ] (hy : y ∈ F.innerVertices S) :
    (vertexKeys F S y).ncard ≤ 7 * (tieDirections F.slope (F.lowest S y)).ncard := by
  refine le_trans ?_ (ncard_range_minimizers_le (finite_lowest y) hy.2)
  have hfin : (Set.range (minimizers F.slope (F.lowest S y))).Finite :=
    (finite_lowest (F := F) (S := S) y).finite_subsets.subset (by
      rintro _ ⟨d, rfl⟩
      exact fun i hi => hi.1)
  refine le_trans (Set.ncard_le_ncard ?_ (hfin.image fun Q =>
    ((fun i e => SignType.sign (F.wall i e y) : S → κ → SignType), Q)))
    (Set.ncard_image_le hfin)
  rintro _ ⟨x, hx, rfl, hyx⟩
  refine ⟨F.lowest S x, ⟨x - y, ?_⟩, ?_⟩
  · have h : Tendsto (fun s : ℝ => y + s • (x - y)) (𝓝[>] 0) (𝓝 y) := by
      have h1 : Continuous fun s : ℝ => y + s • (x - y) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have h2 := h1.tendsto 0
      rw [zero_smul, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    obtain ⟨s, ⟨hs, hs0⟩, hs1⟩ := (((h.eventually (eventually_lowest_eq hy.1)).and
      self_mem_nhdsWithin).and (nhdsWithin_le_nhds (gt_mem_nhds one_pos))).exists
    rw [← lowest_eq_minimizers hs0 hs]
    exact (sameCell_add_smul hyx hs0 (le_of_lt hs1)).2
  · refine Prod.ext (funext fun i => funext fun e => ?_) rfl
    have h1 := hyx.1 i i.2 e
    have h2 := hy.1 i i.2 e
    change SignType.sign (F.wall i e y) = SignType.sign (F.wall i e x)
    rcases lt_or_gt_of_ne (hx i i.2 e) with h3 | h3
    · rw [sign_neg h3, sign_neg ((h1.2 h3.le).lt_of_ne h2)]
    · rw [sign_pos h3, sign_pos ((h1.1 h3.le).lt_of_ne (Ne.symm h2))]

/-- **The faces that contain a point on no wall**: for `m` polygons with `e` sides their number is
at most seven times the number of the germs plus `m e (4 (m e + 3 σ(m)) + 2)`. -/
theorem ncard_offWalls_faces_le [Fintype κ] [Nonempty κ] (hS : S.Nonempty) :
    (PlanarDiagram.face (F.lowest S) '' {x | F.OffWalls S x}).Finite ∧
    (PlanarDiagram.face (F.lowest S) '' {x | F.OffWalls S x}).ncard ≤
      7 * (F.germs S).ncard + S.card * Fintype.card κ *
        (4 * (S.card * Fintype.card κ + 3 * maxSegmentPieces S.card) + 2) := by
  classical
  set K := F.cellKey S '' {x | F.OffWalls S x} with hK
  have hKfin : K.Finite := finite_range_cellKey.subset (Set.image_subset_range _ _)
  -- a face is determined by a cell
  have h1 : ∀ k ∈ K, ∃ x, F.OffWalls S x ∧ F.cellKey S x = k := fun k hk => hk
  choose! r hr hr' using h1
  have h2 : PlanarDiagram.face (F.lowest S) '' {x | F.OffWalls S x} ⊆
      (fun k => PlanarDiagram.face (F.lowest S) (r k)) '' K := by
    rintro _ ⟨x, hx, rfl⟩
    have hk : F.cellKey S x ∈ K := ⟨x, hx, rfl⟩
    exact ⟨_, hk, face_eq_of_sameCell hx (cellKey_eq_iff.1 (hr' _ hk))⟩
  have h3 := (Set.ncard_le_ncard h2 (hKfin.image _)).trans (Set.ncard_image_le hKfin)
  refine ⟨(hKfin.image _).subset h2, h3.trans ?_⟩
  -- the cells at the inner vertices and at the walls
  have hWfin : ∀ l e, (wallKeys F S l e).Finite := fun l e =>
    finite_range_cellKey.subset fun k ⟨x, _, h, _⟩ => ⟨x, h⟩
  have hVfin : ∀ y, (vertexKeys F S y).Finite := fun y =>
    finite_range_cellKey.subset fun k ⟨x, _, h, _⟩ => ⟨x, h⟩
  set I := (finite_innerVertices (F := F) (S := S)).toFinset with hI
  set A := I.biUnion fun y => (hVfin y).toFinset with hA
  set B := (S ×ˢ (Finset.univ : Finset κ)).biUnion fun c => (hWfin c.1 c.2).toFinset with hB
  have h4 : K ⊆ (A ∪ B : Finset _) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Finset.coe_union]
    obtain ⟨y, hy, ⟨l, hl, e, h⟩ | h⟩ := exists_mem_cellClosure (F := F) (x := x) hS
    · refine Or.inr (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨(l, e), by simpa using hl, ?_⟩))
      exact (Set.Finite.mem_toFinset _).2 ⟨x, hx, rfl, y, hy, h⟩
    · refine Or.inl (Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨y, (Set.Finite.mem_toFinset _).2 h, ?_⟩))
      exact (Set.Finite.mem_toFinset _).2 ⟨x, hx, rfl, hy⟩
  have h5 : A.card ≤ 7 * (F.germs S).ncard := by
    rw [← sum_ncard_tieDirections, Finset.mul_sum]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun y hy => ?_)
    rw [← Set.ncard_eq_toFinset_card _ (hVfin y)]
    exact ncard_vertexKeys_le ((Set.Finite.mem_toFinset _).1 hy)
  have h6 : B.card ≤ S.card * Fintype.card κ *
      (4 * (S.card * Fintype.card κ + 3 * maxSegmentPieces S.card) + 2) := by
    refine (Finset.card_biUnion_le_card_mul _ _
      (4 * (S.card * Fintype.card κ + 3 * maxSegmentPieces S.card) + 2) fun c hc => ?_).trans
      (le_of_eq ?_)
    · rw [← Set.ncard_eq_toFinset_card _ (hWfin _ _)]
      exact (ncard_wallKeys_le (Finset.mem_product.1 hc).1 c.2).trans (by omega)
    · rw [Finset.card_product, Finset.card_univ]
  have h7 := Set.ncard_le_ncard h4 (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h7
  exact h7.trans ((Finset.card_union_le _ _).trans (add_le_add h5 h6))

end TopComb.LowerEnvelopes.PolygonFamily
