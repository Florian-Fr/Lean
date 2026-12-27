module

public import TopComb.Polytopes.PileObstructions
public import TopComb.Polytopes.DiagramRidges
public import TopComb.Polytopes.FacetGraphs
public import TopComb.Polytopes.LiftedPileFacets
public import TopComb.Polytopes.ShellableSubdivisions

/-!
# Piles of cubes that are not extendably shellable

* `TopComb.Polytopes.not_isExtendablyShellable_pileOfCubes`: **the pile of cubes of size
  `9 × 9 × 4`, or larger, is not extendably shellable**, although it is shellable.
* `TopComb.Polytopes.not_isExtendablyShellable_boundary_of_pile`: **a polytope of dimension four
  with an isomorphic copy of such a pile in its boundary does not have an extendably shellable
  boundary.**
* `TopComb.Polytopes.not_isExtendablyShellable_boundary_liftedPile`: the lifted piles are such
  polytopes.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Lemma 8.6 and Theorem 8.15.
-/

@[expose] public section

open Set Convex TopComb.CellShelling TopComb.Polytope TopComb.Polytopes.PileCodes
  TopComb.GeometricPolyhedralComplex

namespace TopComb.Polytopes

variable {Q : Type*} [PartialOrder Q] {z : Fin 3 → ℕ}

/-! ### The cubes of a pile as a family -/

/-- The rank of a cube of dimension three. -/
theorem grade_cube_eq_four [OrderBot Q] [GradeOrder ℕ Q] (hbot : grade ℕ (⊥ : Q) = 0)
    {e : WithBot (CubeFace 3) ↪o Q} (he : IsLowerSet (range e)) :
    grade ℕ (e ((⊤ : CubeFace 3) : WithBot (CubeFace 3))) = 4 := by
  have h1 {X : CubeFace 3} {j : Fin 3} (hj : X j = 0) :
      grade ℕ (e X) = grade ℕ (e (fixCoord X j 1 : CubeFace 3)) + 1 := by
    have h2 := covBy_of_isLowerSet_range he ((covBy_cubeFace_iff
      (Finset.card_pos.2 ⟨j, CubeFace.mem_free.2 hj⟩)).2 ⟨j, 1, hj, by decide, rfl⟩)
    exact (Order.covBy_iff_add_one_eq.1 (h2.grade ℕ)).symm
  have h2 := covBy_of_isLowerSet_range he (bot_covBy_coe
    (Y := fixCoord (fixCoord (fixCoord ⊤ 0 1) 1 1) 2 1) (by decide))
  have h3 := Order.covBy_iff_add_one_eq.1 (h2.grade ℕ)
  rw [map_bot_of_isLowerSet_range he, hbot] at h3
  rw [h1 (j := 0) rfl, h1 (j := 1) (by decide), h1 (j := 2) (by decide), ← h3]
  rfl

/-- The position in the pile next to a given one. -/
def pilePosition (z k : Fin 3 → ℕ) : Fin 3 → ℕ := fun i => min (k i) (z i - 1)

theorem pilePosition_lt (hz : ∀ i, 1 ≤ z i) (k : Fin 3 → ℕ) (i : Fin 3) :
    pilePosition z k i < z i := by
  have := hz i
  rw [pilePosition]
  omega

theorem pilePosition_eq {k : Fin 3 → ℕ} (hk : ∀ i, k i < z i) : pilePosition z k = k :=
  funext fun i => by
    have := hk i
    rw [pilePosition]
    omega

/-- The cubes of a pile in a poset that contains the face poset of the pile. Positions outside of
the pile are replaced by positions in the pile. -/
noncomputable def pileEmbedding (hz : ∀ i, 1 ≤ z i) (φ : (pileOfCubes z).FacePoset ↪o Q)
    (k : Fin 3 → ℕ) : WithBot (CubeFace 3) ↪o Q :=
  (latticeCubeEmbedding (pilePosition_lt hz k)).trans φ

variable {φ : (pileOfCubes z).FacePoset ↪o Q}

theorem pileCell_congr {k k' : Fin 3 → ℕ} (h : k = k') (hk : ∀ i, k i < z i)
    (hk' : ∀ i, k' i < z i) : pileCell hk = pileCell hk' := by
  subst h
  rfl

theorem cubeCell_pileEmbedding (hz : ∀ i, 1 ≤ z i) {k : Fin 3 → ℕ} (hk : ∀ i, k i < z i) :
    cubeCell (pileEmbedding hz φ) k = φ (pileCell hk) := by
  change φ (latticeCubeEmbedding _ _) = _
  rw [latticeCubeEmbedding_top, pileCell_congr (pilePosition_eq hk) _ hk]

/-- The cubes of a pile form a family of cells with the mutual position of unit cubes. -/
theorem isCubeFamily_pileEmbedding (hz : ∀ i, 1 ≤ z i) (hφ : IsLowerSet (range φ)) :
    IsCubeFamily (pileEmbedding hz φ) {k | ∀ i, k i < z i} := by
  refine ⟨fun k _ => ?_, fun k hk k' hk' Y => ?_⟩
  · rintro _ b hb ⟨x, rfl⟩
    obtain ⟨c, rfl⟩ := hφ hb (mem_range_self _)
    obtain ⟨y, rfl⟩ := isLowerSet_range_latticeCubeEmbedding _ (φ.le_iff_le.1 hb)
      (mem_range_self x)
    exact ⟨y, rfl⟩
  · change φ (latticeCubeEmbedding _ _) ≤ φ (latticeCubeEmbedding _ _) ↔ _
    rw [φ.le_iff_le, latticeCubeEmbedding_top, latticeCubeEmbedding_le_iff, pilePosition_eq hk,
      pilePosition_eq hk']

/-! ### The obstruction in a pile -/

theorem nodup_wallCodes_append_coreCodes : (wallCodes ++ coreCodes).Nodup := by
  decide +kernel

/-- The positions of the wall and the core lie in the pile of size `9 × 9 × 4`. -/
theorem decode_lt (hz : 9 ≤ z 0 ∧ 9 ≤ z 1 ∧ 4 ≤ z 2) {n : ℕ} (hn : n < 324) (i : Fin 3) :
    decode n i < z i := by
  obtain ⟨h0, h1, h2⟩ := hz
  fin_cases i
  · change n % 9 < z 0
    omega
  · change n / 9 % 9 < z 1
    omega
  · change n / 81 < z 2
    omega

theorem lt_of_mem_append {n : ℕ} (hn : n ∈ wallCodes ++ coreCodes) : n < 324 := by
  rcases List.mem_append.1 hn with hn | hn
  · exact lt_of_mem_wallCodes n hn
  · have := bounds_of_mem_coreCodes n hn
    omega

/-- **Complexes that contain a large pile of cubes.** Let `K` be a pure complex of dimension three
in which every element of rank three lies in at most two maximal cells. Suppose that `K` contains
an isomorphic copy of the pile of cubes in the box `[0, z 0] × [0, z 1] × [0, z 2]` with `z 0 ≥ 9`,
`z 1 ≥ 9` and `z 2 ≥ 4`, such that the cubes are maximal cells of `K`. Then `K` is not extendably
shellable. -/
theorem not_isExtendablyShellable_of_pile [OrderBot Q] [GradeOrder ℕ Q] {K : Set Q}
    (hbot : grade ℕ (⊥ : Q) = 0) (hrank : ∀ a, Maximal (· ∈ K) a → grade ℕ a = 4)
    (hthin : ∀ r a a' b, grade ℕ r = 3 → Maximal (· ∈ K) a → Maximal (· ∈ K) a' →
      Maximal (· ∈ K) b → a ≠ a' → r ≤ a → r ≤ a' → r ≤ b → b = a ∨ b = a')
    (hz : 9 ≤ z 0 ∧ 9 ≤ z 1 ∧ 4 ≤ z 2) (hφ : IsLowerSet (range φ))
    (hmax : ∀ (k : Fin 3 → ℕ) (hk : ∀ i, k i < z i), Maximal (· ∈ K) (φ (pileCell hk))) :
    ¬ IsExtendablyShellable K := by
  have hz₁ : ∀ i, 1 ≤ z i := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    exact ⟨by omega, by change 1 ≤ z 1; omega, by change 1 ≤ z 2; omega⟩
  have hE := isCubeFamily_pileEmbedding hz₁ hφ
  have hmax' : ∀ k, (∀ i, k i < z i) → Maximal (· ∈ K) (cubeCell (pileEmbedding hz₁ φ) k) :=
    fun k hk => by
      rw [cubeCell_pileEmbedding hz₁ hk]
      exact hmax k hk
  have hint : interiorPositions ⊆ {k | ∀ i, k i < z i} := by
    rintro k ⟨h0, h1, h2⟩ i
    fin_cases i
    · change k 0 < z 0
      omega
    · change k 1 < z 1
      omega
    · change k 2 < z 2
      omega
  -- the partial shelling
  have hs := isShelling_append_cubes (E := pileEmbedding hz₁ φ) (K := K) (u₀ := []) (u := [])
    steps_wallCodes_append_coreCodes nodup_wallCodes_append_coreCodes
    (fun n hn i => by
      have := decode_lt (z := ![9, 9, 4]) ⟨le_rfl, le_rfl, le_rfl⟩ (lt_of_mem_append hn) i
      fin_cases i
      · exact Nat.le_of_lt_succ this
      · exact Nat.le_of_lt_succ this
      · exact (Nat.le_of_lt_succ this).trans (by decide))
    (hE.mono (by rintro _ ⟨n, hn, rfl⟩; exact decode_lt hz (lt_of_mem_append hn)))
    (fun n _ m _ h => by rw [← positionCode_decode n, h, positionCode_decode])
    (fun n hn => hmax' _ (decode_lt hz (lt_of_mem_append hn))) (by simp) (by simp)
    ((isShelling_generated_iff (K := K) (by simp)).2 (by simp)) (fun _ => rfl) (by simp) (by simp)
  rw [List.nil_append, List.map_append] at hs
  refine not_isExtendablyShellable_of_core hbot hrank hthin (hE.mono hint)
    (fun k hk => hmax' k (hint hk)) (fun a ha => ?_) (fun k hk h => ?_) (fun k hk j s _ h => ?_)
    (fun n hn h3 Y hY hY2 h => ?_) hs
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ha
    exact hmax' _ (decode_lt hz (lt_of_mem_wallCodes n hn))
  · obtain ⟨n, hn, h⟩ := List.mem_map.1 h
    refine decode_notMem_interiorPositions hn ?_
    rwa [hE.eq_of_le (decode_lt hz (lt_of_mem_wallCodes n hn)) (hint hk) h.le]
  · obtain ⟨m, hm, hkm⟩ := h
    exact ⟨_, List.mem_map_of_mem hm,
      hE.le_of_isNeighbor (hint hk) (decode_lt hz (lt_of_mem_wallCodes m hm)) hkm⟩
  · obtain ⟨b, hb, hle⟩ := h
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb
    have hn' : n < 324 := lt_of_mem_append (List.mem_append_right _ hn)
    have hm' := lt_of_mem_wallCodes m hm
    have h4 := (hE.le_iff _ (decode_lt hz hn') _ (decode_lt hz hm') Y).1 hle
    have h5 := (mem_wallCodes_iff m hm').1 hm
    have h6 := (mem_coreCodes_top_iff n hn' h3).1 hn
    have a0 : m % 9 = n % 9 ∨ (Y 0 = 1 ∧ m % 9 = n % 9 + 1) ∨ (Y 0 = -1 ∧ m % 9 + 1 = n % 9) :=
      h4 0
    have a1 : m / 9 % 9 = n / 9 % 9 ∨ (Y 1 = 1 ∧ m / 9 % 9 = n / 9 % 9 + 1) ∨
        (Y 1 = -1 ∧ m / 9 % 9 + 1 = n / 9 % 9) := h4 1
    have a2 : m / 81 = n / 81 ∨ (Y 2 = 1 ∧ m / 81 = n / 81 + 1) ∨
        (Y 2 = -1 ∧ m / 81 + 1 = n / 81) := h4 2
    omega

/-! ### The pile itself -/

/-- **Large piles of cubes are not extendably shellable** (G. M. Ziegler, *Lectures on Polytopes*,
Lemma 8.6, for the pile of size `9 × 9 × 4`). -/
theorem not_isExtendablyShellable_pileOfCubes (hz : 9 ≤ z 0 ∧ 9 ≤ z 1 ∧ 4 ≤ z 2) :
    ¬ IsExtendablyShellable (univ : Set (pileOfCubes z).FacePoset) := by
  have hz₁ : ∀ i, 1 ≤ z i := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    exact ⟨by omega, by change 1 ≤ z 1; omega, by change 1 ≤ z 2; omega⟩
  have hbot : grade ℕ (⊥ : (pileOfCubes z).FacePoset) = 0 := faceRank_empty
  have hd : affineDim (⋃₀ (pileOfCubes z).cells) = 3 := by
    have h1 : affineDim (⋃₀ (pileOfCubes z).cells) ≤ Module.finrank ℝ (Fin 3 → ℝ) :=
      Submodule.finrank_le _
    have h2 := affineDim_mono (subset_sUnion_of_mem
      (mem_cells_pileOfCubes_and_affineDim_iff.2 ⟨0, hz₁, rfl⟩).1)
    rw [affineDim_latticeCube, Fintype.card_fin] at h2
    rw [Module.finrank_fin_fun] at h1
    exact h1.antisymm h2
  have hcell {a : (pileOfCubes z).FacePoset} (ha : Maximal (· ∈ univ) a) :
      a.1 ∈ (pileOfCubes z).cells ∧ affineDim a.1 = 3 := by
    obtain ⟨k, hk, rfl⟩ := (maximal_pileOfCubes_iff hz₁).1 ha
    exact mem_cells_pileOfCubes_and_affineDim_iff.2 ⟨k, hk, rfl⟩
  have hrankc {a : (pileOfCubes z).FacePoset} (ha : a.1 ∈ (pileOfCubes z).cells) :
      grade ℕ a = affineDim a.1 + 1 := faceRank_of_nonempty ((pileOfCubes z).nonempty ha)
  refine not_isExtendablyShellable_of_pile (φ := RelEmbedding.refl _) hbot (fun a ha => ?_)
    (fun r a a' b hr ha ha' hb hne h1 h2 h3 => ?_) hz ?_ fun k hk => ?_
  · rw [hrankc (hcell ha).1, (hcell ha).2]
  · have hrc : r.1 ∈ (pileOfCubes z).cells := by
      refine FacePoset.ne_bot_iff.1 ?_
      rintro rfl
      rw [hbot] at hr
      omega
    rw [hrankc hrc] at hr
    exact (eq_or_eq_of_ridge hd hrc hr (hcell ha).1 h1 (hcell ha).2 (hcell ha').1 h2 (hcell ha').2
      (fun h => hne (Subtype.ext h)) (hcell hb).1 h3 (hcell hb).2).imp Subtype.ext Subtype.ext
  · exact fun _ b _ _ => ⟨b, rfl⟩
  · exact (maximal_pileOfCubes_iff hz₁).2 ⟨k, hk, rfl⟩

/-! ### Polytopes of dimension four -/

section Polytope

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {P : Set V}

section Boundary

variable [hPf : Fact (IsPolytope P)] (hd : affineDim P = 4)
include hd

/-- The facets of a polytope of dimension four are the faces of rank four. -/
theorem maximal_boundary_iff_faceRank_eq_four {a : FaceLattice P} :
    Maximal (· ∈ Iio ⊤) a ↔ faceRank a.1 = 4 := by
  have hPne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hd
  have htop : faceRank P = 5 := by rw [faceRank_of_nonempty hPne, hd]
  rw [maximal_mem_Iio_iff]
  constructor
  · intro h
    have h1 := faceRank_covBy hPf.out h
    change faceRank P = _ at h1
    omega
  · intro h1
    refine ⟨lt_of_le_of_ne le_top fun h => ?_, fun c h2 h3 => ?_⟩
    · rw [h] at h1
      exact absurd (htop.symm.trans h1) (by decide)
    · have h4 := faceRank_lt hPf.out h2
      have h5 : faceRank c.1 < faceRank P := faceRank_lt hPf.out h3
      omega

theorem isFacet_of_maximal_boundary {a : FaceLattice P} (ha : Maximal (· ∈ Iio ⊤) a) :
    IsFacet P a.1 := by
  have h1 := (maximal_boundary_iff_faceRank_eq_four hd).1 ha
  have h2 : a.1.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [h, faceRank_empty] at h1
    omega
  rw [faceRank_of_nonempty h2] at h1
  exact isFacet_iff_affineDim_add_one.2 ⟨⟨a.2, h2⟩, by omega⟩

/-- A face of dimension two of a polytope of dimension four lies in at most two facets. -/
theorem eq_or_eq_of_faceRank_eq_three {r a a' b : FaceLattice P} (hr : faceRank r.1 = 3)
    (ha : Maximal (· ∈ Iio ⊤) a) (ha' : Maximal (· ∈ Iio ⊤) a') (hb : Maximal (· ∈ Iio ⊤) b)
    (hne : a ≠ a') (h1 : r ≤ a) (h2 : r ≤ a') (h3 : r ≤ b) : b = a ∨ b = a' := by
  have h4 := faceRank_covBy hPf.out (maximal_mem_Iio_iff.1 ha)
  change faceRank P = _ at h4
  have h5 := (maximal_boundary_iff_faceRank_eq_four hd).1 ha
  exact (facet_eq_or_eq_of_ridge hPf.out r.2 (by omega) (isFacet_of_maximal_boundary hd ha)
    (isFacet_of_maximal_boundary hd ha') (isFacet_of_maximal_boundary hd hb)
    (fun h => hne (Subtype.ext h)) h1 h2 h3).imp Subtype.ext Subtype.ext

end Boundary

/-- **Polytopes whose boundary contains a large pile of cubes** (G. M. Ziegler, *Lectures on
Polytopes*, Theorem 8.15(1)). Let `P` be a polytope of dimension four, and suppose that a subcomplex
of its boundary is isomorphic to the pile of cubes in the box `[0, z 0] × [0, z 1] × [0, z 2]` with
`z 0 ≥ 9`, `z 1 ≥ 9` and `z 2 ≥ 4`; the isomorphism is given by the embedding `φ` of the face poset
of the pile into the face lattice of `P`. Then the boundary of `P` is not extendably shellable. -/
theorem not_isExtendablyShellable_boundary_of_pile (hP : IsPolytope P) (hd : affineDim P = 4)
    (hz : 9 ≤ z 0 ∧ 9 ≤ z 1 ∧ 4 ≤ z 2) {φ : (pileOfCubes z).FacePoset ↪o FaceLattice P}
    (hφ : IsLowerSet (range φ)) : ¬ IsExtendablyShellable (Iio (⊤ : FaceLattice P)) := by
  have := Fact.mk hP
  have hbot : grade ℕ (⊥ : FaceLattice P) = 0 := faceRank_empty
  refine not_isExtendablyShellable_of_pile hbot
    (fun a ha => (maximal_boundary_iff_faceRank_eq_four hd).1 ha)
    (fun r a a' b hr => eq_or_eq_of_faceRank_eq_three hd hr) hz hφ fun k hk => ?_
  have h2 := (isCubeFamily_pileEmbedding (fun i => by have := hk i; omega) hφ).isLowerSet_range
    k hk
  have h3 := grade_cube_eq_four hbot h2
  change grade ℕ (cubeCell (pileEmbedding _ φ) k) = 4 at h3
  rw [cubeCell_pileEmbedding _ hk] at h3
  exact (maximal_boundary_iff_faceRank_eq_four hd).2 h3

/-- **The lower faces of a polytope** in `V × ℝ` as an isomorphic copy of the complex of their
projections. -/
theorem exists_embedding_lowerComplex {P : Set (V × ℝ)} (hP : IsPolytope P) :
    ∃ φ : (lowerComplex hP).FacePoset ↪o FaceLattice P, IsLowerSet (range φ) ∧
      ∀ F, F ≠ ⊥ → IsLowerFace P (φ F).1 ∧ Prod.fst '' (φ F).1 = F.1 := by
  have hface : ∀ C ∈ (lowerFaceComplex hP).cells, IsFace P C := fun C hC => hC.1
  let e := FacePoset.congr (Γ := lowerComplex hP) (Δ := lowerFaceComplex hP)
    (lowerFaceOrderIso hP).symm
  refine ⟨e.toOrderEmbedding.trans (facePosetEmbedding (Δ := lowerFaceComplex hP) hface), ?_, ?_⟩
  · rintro _ G hG ⟨F, rfl⟩
    have h1 := FacePoset.mem_of_isFace (e F) (Polytopes.isFace_of_subset G.2
      (facePosetEmbedding (Δ := lowerFaceComplex hP) hface (e F)).2 hG)
    exact ⟨e.symm ⟨G.1, h1⟩, Subtype.ext (congrArg (fun F : (lowerFaceComplex hP).FacePoset => F.1)
      (e.apply_symm_apply ⟨G.1, h1⟩))⟩
  · intro F hF
    have h1 := FacePoset.ne_bot_iff.1 hF
    have h2 : e F = FacePoset.ofCell ((lowerFaceOrderIso hP).symm ⟨F.1, h1⟩) :=
      FacePoset.congr_ofCell _ (⟨F.1, h1⟩ : (lowerComplex hP).cells)
    have h3 : (facePosetEmbedding (Δ := lowerFaceComplex hP) hface (e F)).1 =
        ((lowerFaceOrderIso hP).symm ⟨F.1, h1⟩).1 := congrArg Subtype.val h2
    refine ⟨h3 ▸ ((lowerFaceOrderIso hP).symm ⟨F.1, h1⟩).2, ?_⟩
    change Prod.fst '' (facePosetEmbedding (Δ := lowerFaceComplex hP) hface (e F)).1 = _
    rw [h3]
    exact congrArg Subtype.val ((lowerFaceOrderIso hP).apply_symm_apply ⟨F.1, h1⟩)

end Polytope

/-- **The pile of cubes in the boundary of the lifted pile.** -/
theorem exists_embedding_liftedPile {ι : Type*} [Fintype ι] {z : ι → ℕ} (hz : ∀ i, 1 ≤ z i)
    {f : ι → ℝ → ℝ} (hf : ∀ i, ∀ k : ℕ, 2 * f i (k + 1) < f i k + f i (k + 2)) :
    ∃ φ : (pileOfCubes z).FacePoset ↪o FaceLattice (liftedPile z f), IsLowerSet (range φ) ∧
      ∀ F, F ≠ ⊥ → IsLowerFace (liftedPile z f) (φ F).1 ∧ Prod.fst '' (φ F).1 = F.1 := by
  have h := exists_embedding_lowerComplex (isPolytope_liftedPile z f)
  rwa [lowerComplex_liftedPile hz hf] at h

/-- **The boundary of a large lifted pile is not extendably shellable** (G. M. Ziegler, *Lectures on
Polytopes*, Theorem 8.15(1)). Here `f` consists of functions that are strictly convex on the natural
numbers, and `z 0 ≥ 9`, `z 1 ≥ 9`, `z 2 ≥ 4`. -/
theorem not_isExtendablyShellable_boundary_liftedPile {f : Fin 3 → ℝ → ℝ}
    (hf : ∀ i, ∀ k : ℕ, 2 * f i (k + 1) < f i k + f i (k + 2))
    (hz : 9 ≤ z 0 ∧ 9 ≤ z 1 ∧ 4 ≤ z 2) :
    ¬ IsExtendablyShellable (Iio (⊤ : FaceLattice (liftedPile z f))) := by
  have hz₁ : ∀ i, 1 ≤ z i := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    exact ⟨by omega, by change 1 ≤ z 1; omega, by change 1 ≤ z 2; omega⟩
  have hP := isPolytope_liftedPile z f
  obtain ⟨φ, hφ, -⟩ := exists_embedding_liftedPile hz₁ hf
  exact not_isExtendablyShellable_boundary_of_pile hP
    (affineDim_liftedPile hz₁ hf ⟨0, by omega⟩) hz hφ

end TopComb.Polytopes
