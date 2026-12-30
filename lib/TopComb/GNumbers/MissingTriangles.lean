module

public import TopComb.GNumbers.InducedEdges
public import TopComb.GNumbers.FlagSpheres
public import TopComb.GNumbers.StressDimension
public import TopComb.PolyhedralSpheres.LowDimensions

/-!
# Missing triangles in three-dimensional spheres with one affine stress of degree two

Let `K` be a homology sphere of dimension three with `g_2(K) = 1`. The bound for the numbers of
edges in sets of vertices of `TopComb.GNumbers.InducedEdges` is applied to the closed neighbourhoods
of the vertices and to unions of two of them.

* `TopComb.GNumbers.card_missingTriangles_le_one`: every vertex is in at most one missing face with
  three vertices.
* `TopComb.GNumbers.four_mul_card_inter_add_le`: a lower bound for the number of edges in the common
  part of the closed neighbourhoods of two vertices.
* `TopComb.GNumbers.pair_mem_of_mem_link`: if all missing faces of `K` have at most three vertices
  and `{x, y, z}` is a missing face, then `z` is joined to all vertices of the link of `{x, y}`.
* `TopComb.GNumbers.link_erase_eq`: **the links of the three edges of a missing face with three
  vertices agree**.

## References

* E. Nevo, E. Novinsky, *A characterization of simplicial polytopes with `g_2 = 1`*, J. Combin.
  Theory Ser. A 118 (2011), 387–395.
* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopComb.GTheorem
  TopComb.Pseudomanifold TopComb.TriangulatedSurfaces

namespace TopComb.GNumbers

/-! ### Links of vertices and edges -/

section Links

variable {k : Type*} [Field k] {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}

/-- Homology spheres of positive dimension are normal pseudomanifolds. -/
theorem isNormalPseudomanifold_of_isGorensteinStar [Finite ι] {d : ℕ} (hd : 1 ≤ d)
    (h : IsGorensteinStar k K d) : IsNormalPseudomanifold K d :=
  Rigidity.isNormalPseudomanifold_of_isCohenMacaulay (R := k) hd h.isPure h.ne_bot
    h.isCohenMacaulay (isGorensteinStar_iff.mp h).2.2

/-- Homology spheres of dimension one are cycles. -/
theorem isCycleComplex_of_isGorensteinStar [Finite ι] (h : IsGorensteinStar k K 1) :
    IsCycleComplex K :=
  isCycleComplex_iff.mpr ⟨Set.toFinite _, h.isClosedWeakPseudomanifold,
    h.isConnectedComplex one_ne_zero⟩

/-- In a homology sphere of dimension two `f_1 = 3 f_0 - 6`. -/
theorem faceCount_one_add_six [Finite ι] (h : IsGorensteinStar k K 2) :
    K.faceCount 1 + 6 = 3 * K.faceCount 0 := by
  have h1 : K.hNumber 3 2 = K.hNumber 3 1 := h.hNumber_sub_eq (i := 1) (by omega)
  rw [Rigidity.hNumber_two (by omega), hNumber_one (by omega)] at h1
  norm_num [Nat.choose_two_right] at h1
  omega

omit [DecidableEq ι] in
theorem face_mem_of_subset {σ τ : Finset ι} (hσ : σ ∈ K) (hτ : τ ⊆ σ) (hne : τ.Nonempty) : τ ∈ K :=
  (K.isRelLowerSet_faces hσ).2 hτ hne

theorem singleton_mem_left {u v : ι} (h : {u, v} ∈ K) : {u} ∈ K :=
  face_mem_of_subset h (by simp) (by simp)

theorem singleton_mem_right {u v : ι} (h : {u, v} ∈ K) : {v} ∈ K :=
  face_mem_of_subset h (by simp) (by simp)

variable [Fintype ι]

open Classical in
/-- The vertices of the complex `K` that are joined to `v` by an edge. -/
noncomputable def neighbors (K : PreAbstractSimplicialComplex ι) (v : ι) : Finset ι :=
  Finset.univ.filter fun u => u ≠ v ∧ {v, u} ∈ K

theorem mem_neighbors {u v : ι} : u ∈ neighbors K v ↔ u ≠ v ∧ {v, u} ∈ K := by
  simp [neighbors]

theorem notMem_neighbors_self {v : ι} : v ∉ neighbors K v := fun h => (mem_neighbors.mp h).1 rfl

open Classical in
/-- The set of the vertices of a complex. -/
noncomputable def vertexFinset (K : PreAbstractSimplicialComplex ι) : Finset ι :=
  Finset.univ.filter fun u => {u} ∈ K

omit [DecidableEq ι] in
theorem mem_vertexFinset {u : ι} : u ∈ vertexFinset K ↔ {u} ∈ K := by
  simp [vertexFinset]

omit [DecidableEq ι] in
theorem card_vertexFinset : (vertexFinset K).card = K.faceCount 0 := by
  rw [← Rigidity.ncard_vertices, ← Set.ncard_coe_finset]
  congr 1
  ext v
  exact mem_vertexFinset

omit [DecidableEq ι] in
theorem card_edgesIn_vertexFinset : (edgesIn K (vertexFinset K)).card = K.faceCount 1 := by
  rw [← faceCount_one_inducedOn]
  congr 1
  refine le_antisymm inducedOn_le fun σ hσ => ⟨hσ, fun v hv => mem_vertexFinset.mpr ?_⟩
  exact face_mem_of_subset hσ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)

theorem vertexFinset_link_singleton {v : ι} : vertexFinset (link K {v}) = neighbors K v := by
  ext u
  rw [mem_vertexFinset, mem_neighbors, mem_link_singleton (Finset.singleton_nonempty u),
    Finset.mem_singleton]
  exact and_congr_left fun _ => ne_comm

open Classical in
/-- The missing faces of `K` with three vertices that contain `v`. -/
noncomputable def missingTriangles (K : PreAbstractSimplicialComplex ι) (v : ι) :
    Finset (Finset ι) :=
  Finset.univ.filter fun M => Leray.IsMissingFace (augFaces K) M ∧ M.card = 3 ∧ v ∈ M

theorem mem_missingTriangles {M : Finset ι} {v : ι} : M ∈ missingTriangles K v ↔
    Leray.IsMissingFace (augFaces K) M ∧ M.card = 3 ∧ v ∈ M := by
  simp [missingTriangles]

omit [Fintype ι] in
/-- The pairs of vertices of a missing face with three vertices are edges. -/
theorem pair_mem_of_isMissingFace {M : Finset ι} (hM : Leray.IsMissingFace (augFaces K) M)
    (hc : M.card = 3) {u v : ι} (hu : u ∈ M) (hv : v ∈ M) : {u, v} ∈ K := by
  refine (mem_augFaces_of_nonempty (Finset.insert_nonempty _ _)).mp (hM.2 _ ?_)
  refine Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv), fun h => ?_⟩
  have := Finset.card_le_two (a := u) (b := v)
  rw [h] at this
  omega

/-- **Edges in the closed neighbourhood of a vertex** of a homology sphere of dimension three. -/
theorem four_mul_card_neighbors_add_le (h : IsGorensteinStar k K 3) {v : ι} (hv : {v} ∈ K) :
    4 * (neighbors K v).card + (missingTriangles K v).card ≤
      (edgesIn K (insert v (neighbors K v))).card + 6 := by
  classical
  have hl : IsGorensteinStar k (link K {v}) 2 :=
    h.isHomologyManifold.isGorensteinStar_link hv (by simp)
  have h1 := faceCount_one_add_six hl
  rw [← card_vertexFinset, vertexFinset_link_singleton, ← card_edgesIn_vertexFinset,
    vertexFinset_link_singleton] at h1
  have h2 := card_edgesIn_insert (K := K) (notMem_neighbors_self (K := K) (v := v))
  rw [Finset.filter_true_of_mem fun u hu => (mem_neighbors.mp hu).2] at h2
  have hinj : Set.InjOn (fun M : Finset ι => M.erase v) (missingTriangles K v) := by
    intro M hM M' hM' hMM
    rw [← Finset.insert_erase (mem_missingTriangles.mp hM).2.2,
      ← Finset.insert_erase (mem_missingTriangles.mp hM').2.2]
    exact congrArg (insert v) hMM
  have h3 : (edgesIn (link K {v}) (neighbors K v) ∪
      (missingTriangles K v).image fun M => M.erase v) ⊆ edgesIn K (neighbors K v) := by
    refine Finset.union_subset (fun e he => ?_) (fun e he => ?_)
    · obtain ⟨h3, h4, h5⟩ := mem_edgesIn.mp he
      exact mem_edgesIn.mpr ⟨h3, h4, (mem_link.mp h5).1⟩
    · obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hM, hc, hvM⟩ := mem_missingTriangles.mp hM
      have hc' : (M.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvM, hc]
      refine mem_edgesIn.mpr ⟨fun u hu => mem_neighbors.mpr ⟨Finset.ne_of_mem_erase hu, ?_⟩,
        hc', ?_⟩
      · exact pair_mem_of_isMissingFace hM hc hvM (Finset.mem_of_mem_erase hu)
      · exact (mem_augFaces_of_nonempty (Finset.card_pos.mp (by omega))).mp
          (hM.2 _ (Finset.erase_ssubset hvM))
  have h4 := Finset.card_le_card h3
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn hinj] at h4
  · omega
  · refine Finset.disjoint_left.mpr fun e he he' => ?_
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp he'
    obtain ⟨hM, hc, hvM⟩ := mem_missingTriangles.mp hM
    have h5 := ((mem_link_singleton (Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hvM, hc]; omega))).mp (mem_edgesIn.mp he).2.2).2
    rw [Finset.insert_erase hvM] at h5
    exact hM.1 (.inr h5)

end Links

/-! ### Spheres without missing faces with four vertices -/

section Counting

variable {k : Type*} [Field k] {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}

/-- Let all missing faces of `K` have at most three vertices. A nonempty set of vertices is a face
if all its pairs are edges and it contains no missing face with three vertices. -/
theorem mem_of_forall_pair_mem (h : ∀ M, Leray.IsMissingFace (augFaces K) M → M.card ≤ 3)
    {σ : Finset ι} (hne : σ.Nonempty) (h2 : ∀ u ∈ σ, ∀ v ∈ σ, {u, v} ∈ K)
    (h3 : ∀ M ⊆ σ, Leray.IsMissingFace (augFaces K) M → M.card ≠ 3) : σ ∈ K := by
  refine (mem_augFaces_of_nonempty hne).mp ?_
  by_contra hσ
  obtain ⟨M, hMσ, hM⟩ := Leray.exists_isMissingFace_subset hσ
  have h4 := h M hM
  have h5 := h3 M hMσ hM
  have h6 : M.card ≠ 0 := fun h0 => hM.1 (.inl (Finset.card_eq_zero.mp h0))
  rcases (by omega : M.card = 1 ∨ M.card = 2) with h7 | h7
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h7
    have hu := Finset.singleton_subset_iff.mp hMσ
    exact hM.1 (.inr (singleton_mem_left (h2 u hu u hu)))
  · obtain ⟨u, v, -, rfl⟩ := Finset.card_eq_two.mp h7
    exact hM.1 (.inr (h2 u (hMσ (by simp)) v (hMσ (by simp))))

/-- Let all missing faces of `K` have at most three vertices. If the pairs of the three vertices
`x`, `y`, `z` are edges, then `{x, y, z}` is a face or a missing face with three vertices. -/
theorem triple_mem_of_pairs (h : ∀ M, Leray.IsMissingFace (augFaces K) M → M.card ≤ 3) {x y z : ι}
    (hxy : {x, y} ∈ K) (hxz : {x, z} ∈ K) (hyz : {y, z} ∈ K)
    (h3 : Leray.IsMissingFace (augFaces K) {x, y, z} → ({x, y, z} : Finset ι).card ≠ 3) :
    {x, y, z} ∈ K := by
  refine mem_of_forall_pair_mem h (Finset.insert_nonempty _ _) ?_ fun M hMs hM hc3 => ?_
  · intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · simpa using singleton_mem_left hxy
    · exact hxy
    · exact hxz
    · rwa [Finset.pair_comm]
    · simpa using singleton_mem_right hxy
    · exact hyz
    · rwa [Finset.pair_comm]
    · rwa [Finset.pair_comm]
    · simpa using singleton_mem_right hxz
  · obtain rfl : M = {x, y, z} := Finset.eq_of_subset_of_card_le hMs (by
      rw [hc3]; exact Finset.card_le_three)
    exact h3 hM hc3

theorem isGorensteinStar_link_pair [Finite ι] (h : IsGorensteinStar k K 3) {x y : ι} (hxy : x ≠ y)
    (hK : {x, y} ∈ K) : IsGorensteinStar k (link K {x, y}) 1 :=
  h.isHomologyManifold.isGorensteinStar_link hK (by rw [Finset.card_pair hxy])

variable [Fintype ι]

/-- A homology sphere of dimension three with `g_2 = 1` has at most `4 |W| - 9` edges in a set
`W` of at least five vertices. -/
theorem card_edgesIn_add_nine_le (h : IsGorensteinStar k K 3) (hg : gNumber K 4 2 = 1)
    {W : Finset ι} (hW : W ⊆ vertexFinset K) (hc : 5 ≤ W.card) :
    (edgesIn K W).card + 9 ≤ 4 * W.card := by
  have h1 := card_edgesIn_add_choose_le (by norm_num)
    (isNormalPseudomanifold_of_isGorensteinStar (by norm_num) h)
    (fun v hv => mem_vertexFinset.mp (hW hv)) hc
  rw [show gNumber K (3 + 1) 2 = 1 from hg] at h1
  norm_num [Nat.choose_two_right] at h1
  omega

theorem insert_neighbors_subset {v : ι} (hv : {v} ∈ K) :
    insert v (neighbors K v) ⊆ vertexFinset K :=
  Finset.insert_subset (mem_vertexFinset.mpr hv) fun _ hu =>
    mem_vertexFinset.mpr (singleton_mem_right (mem_neighbors.mp hu).2)

theorem four_le_card_neighbors (h : IsGorensteinStar k K 3) {v : ι} (hv : {v} ∈ K) :
    4 ≤ (neighbors K v).card := by
  have hl : IsGorensteinStar k (link K {v}) 2 :=
    h.isHomologyManifold.isGorensteinStar_link hv (by simp)
  have h1 := add_two_le_faceCount_zero (by norm_num)
    (isNormalPseudomanifold_of_isGorensteinStar (by norm_num) hl)
  rwa [← card_vertexFinset, vertexFinset_link_singleton] at h1

/-- Each vertex is in at most one missing face with three vertices. -/
theorem card_missingTriangles_le_one (h : IsGorensteinStar k K 3) (hg : gNumber K 4 2 = 1) {v : ι}
    (hv : {v} ∈ K) : (missingTriangles K v).card ≤ 1 := by
  have h1 := four_mul_card_neighbors_add_le h hv
  have h2 := four_le_card_neighbors h hv
  have h3 := Finset.card_insert_of_notMem (notMem_neighbors_self (K := K) (v := v))
  have h4 := card_edgesIn_add_nine_le h hg (insert_neighbors_subset hv) (by omega)
  omega

/-- The common part of the closed neighbourhoods of two adjacent vertices contains many edges. -/
theorem four_mul_card_inter_add_le (h : IsGorensteinStar k K 3) (hg : gNumber K 4 2 = 1) {x y : ι}
    (hx : {x} ∈ K) (hy : {y} ∈ K) :
    4 * (insert x (neighbors K x) ∩ insert y (neighbors K y)).card +
      (missingTriangles K x).card + (missingTriangles K y).card ≤
      (edgesIn K (insert x (neighbors K x) ∩ insert y (neighbors K y))).card + 11 := by
  have h1 := four_mul_card_neighbors_add_le h hx
  have h1' := four_mul_card_neighbors_add_le h hy
  have h2 := four_le_card_neighbors h hx
  have h3 := Finset.card_insert_of_notMem (notMem_neighbors_self (K := K) (v := x))
  have h3' := Finset.card_insert_of_notMem (notMem_neighbors_self (K := K) (v := y))
  have h4 := Finset.card_le_card (Finset.subset_union_left (s₁ := insert x (neighbors K x))
    (s₂ := insert y (neighbors K y)))
  have h5 := card_edgesIn_add_nine_le h hg (Finset.union_subset (insert_neighbors_subset hx)
    (insert_neighbors_subset hy)) (by omega)
  have h6 := card_edgesIn_add_card_edgesIn_le K (insert x (neighbors K x))
    (insert y (neighbors K y))
  have h7 := Finset.card_union_add_card_inter (insert x (neighbors K x))
    (insert y (neighbors K y))
  omega

omit [Fintype ι] in
theorem singleton_mem_link_pair {x y w : ι} :
    {w} ∈ link K {x, y} ↔ w ≠ x ∧ w ≠ y ∧ {x, y, w} ∈ K := by
  rw [mem_link_iff_of_nonempty (Finset.singleton_nonempty w), Finset.disjoint_singleton_left,
    show ({w} : Finset ι) ∪ {x, y} = {x, y, w} by ext; simp; tauto]
  simp [and_assoc]

/-- Let all missing faces with three vertices that contain one of the adjacent vertices `x`, `y`
contain both. Then the edges of `K` between the vertices of the link of `{x, y}` are in this link,
and their number is the number of these vertices. -/
theorem card_edgesIn_vertexFinset_link (h : IsSphereInClass k 2 3 K) {x y : ι} (hxy : x ≠ y)
    (hK : {x, y} ∈ K) (hx : ∀ M ∈ missingTriangles K x, y ∈ M)
    (hy : ∀ M ∈ missingTriangles K y, x ∈ M) :
    (edgesIn K (vertexFinset (link K {x, y}))).card = (vertexFinset (link K {x, y})).card := by
  have hl := isGorensteinStar_link_pair h.isGorensteinStar hxy hK
  have h1 := Rigidity.faceCount_one_eq_faceCount_zero (Set.toFinite _)
    hl.isClosedWeakPseudomanifold
  rw [card_vertexFinset, ← h1, ← card_edgesIn_vertexFinset]
  congr 1
  ext e
  rw [mem_edgesIn, mem_edgesIn]
  refine and_congr_right fun he => and_congr_right fun hc => ⟨fun heK => ?_, fun hel =>
    (mem_link.mp hel).1⟩
  have hv {w : ι} (hw : w ∈ e) := singleton_mem_link_pair.mp (mem_vertexFinset.mp (he hw))
  refine mem_link.mpr ⟨heK, ?_, ?_⟩
  · refine Finset.disjoint_left.mpr fun w hw hw' => ?_
    rcases Finset.mem_insert.mp hw' with h2 | h2
    · exact (hv hw).1 h2
    · exact (hv hw).2.1 (Finset.mem_singleton.mp h2)
  · refine mem_of_forall_pair_mem h.card_le_of_isMissingFace
      (Finset.Nonempty.inr (Finset.insert_nonempty _ _)) (fun u hu v hv' => ?_) (fun M hMs hM hc3 =>
        ?_)
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu hv'
      rcases hu with hu | rfl | rfl <;> rcases hv' with hv' | rfl | rfl
      · exact face_mem_of_subset heK (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv'))
          (Finset.insert_nonempty _ _)
      · exact face_mem_of_subset (hv hu).2.2 (by intro; simp; tauto) (Finset.insert_nonempty _ _)
      · exact face_mem_of_subset (hv hu).2.2 (by intro; simp; tauto) (Finset.insert_nonempty _ _)
      · exact face_mem_of_subset (hv hv').2.2 (by intro; simp; tauto) (Finset.insert_nonempty _ _)
      · exact face_mem_of_subset hK (by simp) (Finset.insert_nonempty _ _)
      · exact hK
      · exact face_mem_of_subset (hv hv').2.2 (by intro; simp; tauto) (Finset.insert_nonempty _ _)
      · rwa [Finset.pair_comm]
      · exact face_mem_of_subset hK (by simp) (Finset.insert_nonempty _ _)
    · by_cases hxM : x ∈ M
      · have hyM := hx M (mem_missingTriangles.mpr ⟨hM, hc3, hxM⟩)
        -- the third vertex of `M` is in `e`
        obtain ⟨w, hwM, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show ({x, y} : Finset ι).card < M.card by rw [Finset.card_pair hxy, hc3]; norm_num)
        have hwe : w ∈ e := (Finset.mem_union.mp (hMs hwM)).resolve_right hw
        refine hM.1 (.inr ?_)
        have h5 : ({x, y, w} : Finset ι) = M := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro a ha
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl | rfl <;> assumption
          · rw [hc3, Finset.card_eq_three.mpr ⟨x, y, w, hxy, (hv hwe).1.symm, (hv hwe).2.1.symm,
              rfl⟩]
        rw [← h5]
        exact (hv hwe).2.2
      · have hyM : y ∉ M := fun hyM => hxM (hy M (mem_missingTriangles.mpr ⟨hM, hc3, hyM⟩))
        have h5 : M ⊆ e := fun a ha => (Finset.mem_union.mp (hMs ha)).resolve_right fun h6 => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h6
          rcases h6 with rfl | rfl <;> contradiction
        have := Finset.card_le_card h5
        omega

end Counting

/-! ### A missing face with three vertices -/

section Triangle

variable {k : Type*} [Field k] {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
  [Fintype ι] {T : Finset ι}

/-- The missing faces with three vertices that meet a missing face `T` with three vertices. -/
theorem eq_of_mem_missingTriangles (h : IsGorensteinStar k K 3) (hg : gNumber K 4 2 = 1)
    (hT : Leray.IsMissingFace (augFaces K) T) (hc : T.card = 3) {x : ι} (hx : x ∈ T)
    {M : Finset ι} (hM : M ∈ missingTriangles K x) : M = T :=
  Finset.card_le_one.mp (card_missingTriangles_le_one h hg
    (singleton_mem_left (pair_mem_of_isMissingFace hT hc hx hx))) M hM T
    (mem_missingTriangles.mpr ⟨hT, hc, hx⟩)

/-- The third vertex of a missing face `{x, y, z}` is joined to all vertices of the link of
`{x, y}`. -/
theorem pair_mem_of_mem_link (h : IsSphereInClass k 2 3 K) (hg : gNumber K 4 2 = 1) {x y z : ι}
    (hT : Leray.IsMissingFace (augFaces K) {x, y, z}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {w : ι} (hw : {w} ∈ link K {x, y}) : {z, w} ∈ K := by
  classical
  have hc : ({x, y, z} : Finset ι).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have hpx := pair_mem_of_isMissingFace hT hc (u := x) (v := y) (by simp) (by simp)
  have hpz := pair_mem_of_isMissingFace hT hc (u := x) (v := z) (by simp) (by simp)
  have hqz := pair_mem_of_isMissingFace hT hc (u := y) (v := z) (by simp) (by simp)
  have hux {M} (hM : M ∈ missingTriangles K x) := eq_of_mem_missingTriangles h.isGorensteinStar hg
    hT hc (by simp) hM
  have huy {M} (hM : M ∈ missingTriangles K y) := eq_of_mem_missingTriangles h.isGorensteinStar hg
    hT hc (by simp) hM
  set V := vertexFinset (link K {x, y}) with hV
  have hVm {u : ι} : u ∈ V ↔ u ≠ x ∧ u ≠ y ∧ {x, y, u} ∈ K := by
    rw [hV, mem_vertexFinset, singleton_mem_link_pair]
  have hzV : z ∉ V := fun hz => hT.1 (.inr (hVm.mp hz).2.2)
  have hyV : y ∉ insert z V := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hyz, fun hy => (hVm.mp hy).2.1 rfl⟩
  have hxV : x ∉ insert y (insert z V) := by
    rw [Finset.mem_insert, Finset.mem_insert, not_or, not_or]
    exact ⟨hxy, hxz, fun hx => (hVm.mp hx).1 rfl⟩
  have hinter : insert x (neighbors K x) ∩ insert y (neighbors K y) =
      insert x (insert y (insert z V)) := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_insert, mem_neighbors, hVm]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hux' : u = x
      · exact .inl hux'
      by_cases huy' : u = y
      · exact .inr (.inl huy')
      by_cases huz : u = z
      · exact .inr (.inr (.inl huz))
      refine .inr (.inr (.inr ⟨hux', huy', ?_⟩))
      have h1' := (h1.resolve_left hux').2
      have h2' := (h2.resolve_left huy').2
      refine triple_mem_of_pairs h.card_le_of_isMissingFace hpx h1' h2' fun hM hc3 => ?_
      have h4 := hux (mem_missingTriangles.mpr ⟨hM, hc3, by simp⟩)
      have h5 : z ∈ ({x, y, u} : Finset ι) := by rw [h4]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h5
      rcases h5 with h5 | h5 | h5
      · exact hxz h5.symm
      · exact hyz h5.symm
      · exact huz h5.symm
    · rintro (rfl | rfl | rfl | ⟨h1, h2, h3⟩)
      · exact ⟨.inl rfl, .inr ⟨hxy, by rwa [Finset.pair_comm]⟩⟩
      · exact ⟨.inr ⟨hxy.symm, hpx⟩, .inl rfl⟩
      · exact ⟨.inr ⟨hxz.symm, hpz⟩, .inr ⟨hyz.symm, hqz⟩⟩
      · have h4 := face_mem_of_subset h3 (τ := {x, u}) (by intro; simp; tauto) (by simp)
        have h5 := face_mem_of_subset h3 (τ := {y, u}) (by intro; simp; tauto) (by simp)
        exact ⟨.inr ⟨h1, h4⟩, .inr ⟨h2, h5⟩⟩
  have h1 := four_mul_card_inter_add_le h.isGorensteinStar hg (singleton_mem_left hpx)
    (singleton_mem_right hpx)
  have h2 := card_edgesIn_vertexFinset_link h hxy hpx (fun M hM => by rw [hux hM]; simp)
    (fun M hM => by rw [huy hM]; simp)
  rw [← hV] at h2
  have h3 : 1 ≤ (missingTriangles K x).card :=
    Finset.card_pos.mpr ⟨_, mem_missingTriangles.mpr ⟨hT, hc, by simp⟩⟩
  have h4 : 1 ≤ (missingTriangles K y).card :=
    Finset.card_pos.mpr ⟨_, mem_missingTriangles.mpr ⟨hT, hc, by simp⟩⟩
  rw [hinter, Finset.card_insert_of_notMem hxV, Finset.card_insert_of_notMem hyV,
    Finset.card_insert_of_notMem hzV, card_edgesIn_insert hxV, card_edgesIn_insert hyV,
    card_edgesIn_insert hzV, h2] at h1
  have h5 := (Finset.card_filter_le (insert y (insert z V)) fun u => {x, u} ∈ K).trans_eq
    (Finset.card_insert_of_notMem hyV)
  have h6 := Finset.card_filter_le (insert z V) fun u => {y, u} ∈ K
  rw [Finset.card_insert_of_notMem hzV] at h5 h6
  have h7 := Finset.eq_of_subset_of_card_le (Finset.filter_subset (fun u => {z, u} ∈ K) V)
    (by omega)
  exact (Finset.filter_eq_self.mp h7) _ (mem_vertexFinset.mpr hw)

/-- The faces of the link of `{x, y}` are faces of the link of `{x, z}`, if `{x, y, z}` is a missing
face. -/
theorem link_pair_le (h : IsSphereInClass k 2 3 K) (hg : gNumber K 4 2 = 1) {x y z : ι}
    (hT : Leray.IsMissingFace (augFaces K) {x, y, z}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    link K {x, y} ≤ link K {x, z} := by
  have hc : ({x, y, z} : Finset ι).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have hpx := pair_mem_of_isMissingFace hT hc (u := x) (v := y) (by simp) (by simp)
  have hpz := pair_mem_of_isMissingFace hT hc (u := x) (v := z) (by simp) (by simp)
  intro σ hσ
  obtain ⟨ρ, hρ, hσρ, hρc⟩ :=
    (isGorensteinStar_link_pair h.isGorensteinStar hxy hpx).isPure.exists_coface hσ
  have hne := ((link K {x, y}).isRelLowerSet_faces hσ).1
  refine face_mem_of_subset (K := link K {x, z}) ?_ hσρ hne
  obtain ⟨hρK, hdis, hρ'⟩ := mem_link.mp hρ
  have hv {w : ι} (hw : w ∈ ρ) := singleton_mem_link_pair.mp (face_mem_of_subset hρ
    (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w))
  have hz {w : ι} (hw : w ∈ ρ) := pair_mem_of_mem_link h hg hT hxy hxz hyz (face_mem_of_subset hρ
    (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w))
  have hzρ : z ∉ ρ := fun h1 => hT.1 (.inr (hv h1).2.2)
  have hyρ : y ∉ ρ := fun h1 => (hv h1).2.1 rfl
  refine mem_link.mpr ⟨hρK, ?_, ?_⟩
  · refine Finset.disjoint_left.mpr fun w hw hw' => ?_
    rcases Finset.mem_insert.mp hw' with h2 | h2
    · exact (hv hw).1 h2
    · exact hzρ (Finset.mem_singleton.mp h2 ▸ hw)
  refine mem_of_forall_pair_mem h.card_le_of_isMissingFace
    (Finset.Nonempty.inr (Finset.insert_nonempty _ _)) (fun u hu v hv' => ?_)
    (fun M hMs hM hc3 => ?_)
  · have h1 {w : ι} (hw : w ∈ ρ) : {x, w} ∈ K :=
      face_mem_of_subset (hv hw).2.2 (by intro; simp; tauto) (Finset.insert_nonempty _ _)
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu hv'
    rcases hu with hu | rfl | rfl <;> rcases hv' with hv' | rfl | rfl
    · exact face_mem_of_subset hρK (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv'))
        (Finset.insert_nonempty _ _)
    · rw [Finset.pair_comm]
      exact h1 hu
    · rw [Finset.pair_comm]
      exact hz hu
    · exact h1 hv'
    · simpa using singleton_mem_left hpz
    · exact hpz
    · exact hz hv'
    · rwa [Finset.pair_comm]
    · simpa using singleton_mem_right hpz
  · have key {a : ι} (haM : a ∈ M) (haT : a ∈ ({x, y, z} : Finset ι)) : False := by
      have h1 := eq_of_mem_missingTriangles h.isGorensteinStar hg hT hc haT
        (mem_missingTriangles.mpr ⟨hM, hc3, haM⟩)
      have h2 : y ∈ ρ ∪ {x, z} := hMs (by rw [h1]; simp)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h2 | h2 | h2
      · exact hyρ h2
      · exact hxy h2.symm
      · exact hyz h2
    have h5 : M ⊆ ρ := fun a ha => (Finset.mem_union.mp (hMs ha)).resolve_right fun h6 => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h6
      rcases h6 with rfl | rfl <;> exact key ha (by simp)
    have := Finset.card_le_card h5
    omega

/-- **The links of the three edges of a missing face `T` with three vertices agree.** -/
theorem link_erase_eq (h : IsSphereInClass k 2 3 K) (hg : gNumber K 4 2 = 1)
    (hT : Leray.IsMissingFace (augFaces K) T) (hc : T.card = 3) {a b : ι} (ha : a ∈ T)
    (hb : b ∈ T) : link K (T.erase a) = link K (T.erase b) := by
  have key {a b : ι} (ha : a ∈ T) (hb : b ∈ T) : link K (T.erase a) ≤ link K (T.erase b) := by
    by_cases hab : a = b
    · rw [hab]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show ((T.erase a).erase b).card = 1 by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩),
        Finset.card_erase_of_mem ha, hc])
    have hxT : x ∈ (T.erase a).erase b := hx ▸ Finset.mem_singleton_self x
    obtain ⟨hxb, hxa, -⟩ := by simpa only [Finset.mem_erase] using hxT
    have h1 : T.erase a = {x, b} := by
      rw [Finset.pair_comm, ← hx, Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩)]
    have h2 : T.erase b = {x, a} := by
      rw [Finset.pair_comm, ← hx, Finset.erase_right_comm,
        Finset.insert_erase (Finset.mem_erase.mpr ⟨hab, ha⟩)]
    have h3 : T = {x, b, a} := by
      rw [← Finset.insert_erase ha, h1]
      ext
      simp
      tauto
    rw [h1, h2]
    exact link_pair_le h hg (h3 ▸ hT) hxb hxa (Ne.symm hab)
  exact le_antisymm (key ha hb) (key hb ha)

end Triangle

end TopComb.GNumbers
