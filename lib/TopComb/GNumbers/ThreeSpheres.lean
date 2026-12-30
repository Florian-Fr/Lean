module

public import TopComb.GNumbers.CycleJoins

/-!
# Three-dimensional spheres with one affine stress of degree two

Let `K` be a homology sphere of dimension three over a field such that all missing faces of `K` have
at most three vertices, and let `g_2(K) = 1`.

* `TopComb.GNumbers.exists_isMissingFace_card_eq_three`: `K` is not a flag complex.
* `TopComb.GNumbers.IsSphereInClass.isCycleJoinTriangle`: for every missing face `T` with three
  vertices, `K` is the join of the boundary of the triangle `T` and the link of an edge of `T`,
  which is a cycle.
* `TopComb.GNumbers.IsSphereInClass.exists_isCycleJoinTriangle`: **the case of dimension three of
  the theorem of Nevo and Novinsky**: `K` is the join of a cycle and the boundary of a triangle.
* `TopComb.GNumbers.IsSphereInClass.gNumber_two_eq_one_iff`: the converse is included.

The proof counts edges. A set `W` of at least five vertices contains at most `4 |W| - 9` edges, and
the closed neighbourhood `W` of a vertex contains `4 |W| - 10` edges and one more edge for each
missing triangle at the vertex. For two vertices `x`, `y` of a missing triangle `{x, y, z}` the
union and the intersection of the closed neighbourhoods show that `z` is joined to all vertices of
the link of `{x, y}`. It follows that the three edges of the triangle have the same link `C`. The
facets of the join of `C` and the boundary of the triangle are facets of `K`, and they are all
facets, as `K` is strongly connected. If there is no missing triangle, then the same count shows
that all links of edges have four vertices, so that `K` has nine vertices of degree six, and the
union of the closed neighbourhoods of two adjacent vertices contains too many edges.

## References

* E. Nevo, E. Novinsky, *A characterization of simplicial polytopes with `g_2 = 1`*, J. Combin.
  Theory Ser. A 118 (2011), 387–395.
* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905, Theorem 2.5.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopComb.GTheorem
  TopComb.Pseudomanifold TopComb.TriangulatedSurfaces

namespace TopComb.GNumbers

/-! ### The flag case -/

section Flag

variable {k : Type*} [Field k] {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
  [Fintype ι]

/-- In a flag homology sphere of dimension three with `g_2 = 1` all links of edges have four
vertices. This is a step in the proof that there are no such spheres. -/
private theorem card_vertexFinset_link_of_flag (h : IsSphereInClass k 2 3 K)
    (hg : gNumber K 4 2 = 1) (hno : ∀ M, Leray.IsMissingFace (augFaces K) M → M.card ≤ 2) {x y : ι}
    (hxy : x ≠ y) (hK : {x, y} ∈ K) :
    (vertexFinset (link K {x, y})).card = 4 ∧
      insert x (neighbors K x) ∩ insert y (neighbors K y) =
        insert x (insert y (vertexFinset (link K {x, y}))) ∧
      (edgesIn K (insert x (insert y (vertexFinset (link K {x, y}))))).card ≤ 13 := by
  classical
  have hmt (v : ι) : ∀ M, M ∉ missingTriangles K v := fun M hM => by
    obtain ⟨h1, h2, -⟩ := mem_missingTriangles.mp hM
    have := hno M h1
    omega
  set V := vertexFinset (link K {x, y}) with hV
  have hVm {u : ι} : u ∈ V ↔ u ≠ x ∧ u ≠ y ∧ {x, y, u} ∈ K := by
    rw [hV, mem_vertexFinset, singleton_mem_link_pair]
  have hyV : y ∉ V := fun hy => (hVm.mp hy).2.1 rfl
  have hxV : x ∉ insert y V := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hxy, fun hx => (hVm.mp hx).1 rfl⟩
  have hinter : insert x (neighbors K x) ∩ insert y (neighbors K y) = insert x (insert y V) := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_insert, mem_neighbors, hVm]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hux : u = x
      · exact .inl hux
      by_cases huy : u = y
      · exact .inr (.inl huy)
      refine .inr (.inr ⟨hux, huy, ?_⟩)
      refine triple_mem_of_pairs h.card_le_of_isMissingFace hK (h1.resolve_left hux).2
        (h2.resolve_left huy).2 fun hM => ?_
      have := hno _ hM
      omega
    · rintro (rfl | rfl | ⟨h1, h2, h3⟩)
      · exact ⟨.inl rfl, .inr ⟨hxy, by rwa [Finset.pair_comm]⟩⟩
      · exact ⟨.inr ⟨hxy.symm, hK⟩, .inl rfl⟩
      · have h4 := face_mem_of_subset h3 (τ := {x, u}) (by intro; simp; tauto) (by simp)
        have h5 := face_mem_of_subset h3 (τ := {y, u}) (by intro; simp; tauto) (by simp)
        exact ⟨.inr ⟨h1, h4⟩, .inr ⟨h2, h5⟩⟩
  have h1 := four_mul_card_inter_add_le h.isGorensteinStar hg (singleton_mem_left hK)
    (singleton_mem_right hK)
  have h2 := card_edgesIn_vertexFinset_link h hxy hK (fun M hM => absurd hM (hmt _ _))
    (fun M hM => absurd hM (hmt _ _))
  rw [← hV] at h2
  have h5 := (Finset.card_filter_le (insert y V) fun u => {x, u} ∈ K).trans_eq
    (Finset.card_insert_of_notMem hyV)
  have h6 := Finset.card_filter_le V fun u => {y, u} ∈ K
  have h7 : (edgesIn K (insert x (insert y V))).card ≤ 3 * V.card + 1 := by
    rw [card_edgesIn_insert hxV, card_edgesIn_insert hyV]
    omega
  rw [hinter, Finset.card_insert_of_notMem hxV, Finset.card_insert_of_notMem hyV] at h1
  -- the link has two pairs of vertices that are not adjacent
  have h8 : 4 ≤ V.card := by
    have key {F : Finset ι} (hF : F ∈ K) (hc : F.card ≤ 3) := exists_notMem_pair
      h.isGorensteinStar.isPure (fun ρ hρ hc => h.isGorensteinStar.encard_incidentFacets (.inr hρ)
        hc) hno hF hc
    have hsub {F : Finset ι} {u : ι} (hF : {x, y} ⊆ F) (hu : u ∉ F) (huF : insert u F ∈ K) :
        u ∈ V := by
      refine hVm.mpr ⟨fun h1 => hu (hF (by simp [h1])), fun h1 => hu (hF (by simp [h1])),
        face_mem_of_subset huF ?_ (Finset.insert_nonempty _ _)⟩
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl | rfl
      · exact .inr (hF (by simp))
      · exact .inr (hF (by simp))
      · exact .inl rfl
    obtain ⟨u, w, hu, hw, huK, hwK, huw⟩ := key hK (by rw [Finset.card_pair hxy]; norm_num)
    have huV := hsub subset_rfl hu huK
    have hwV := hsub subset_rfl hw hwK
    have hne : w ≠ u := by
      rintro rfl
      exact huw (by simpa using mem_vertexFinset.mp huV |> fun h => (mem_link.mp h).1)
    obtain ⟨a, b, ha, hb, haK, hbK, hab⟩ := key huK (by
      rw [Finset.card_insert_of_notMem hu, Finset.card_pair hxy])
    have haV := hsub (Finset.subset_insert _ _) ha haK
    have hbV := hsub (Finset.subset_insert _ _) hb hbK
    have hua {a : ι} (haK : insert a (insert u {x, y}) ∈ K) : {a, u} ∈ K :=
      face_mem_of_subset haK (by intro; simp; tauto) (Finset.insert_nonempty _ _)
    have hau : a ≠ u := fun h1 => ha (by simp [h1])
    have hbu : b ≠ u := fun h1 => hb (by simp [h1])
    have haw : a ≠ w := fun h1 => huw (h1 ▸ hua haK)
    have hbw : b ≠ w := fun h1 => huw (h1 ▸ hua hbK)
    have hba : b ≠ a := by
      rintro rfl
      exact hab (by simpa using mem_vertexFinset.mp hbV |> fun h => (mem_link.mp h).1)
    have h9 : ({u, w, a, b} : Finset ι) ⊆ V := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> assumption
    refine le_of_eq_of_le ?_ (Finset.card_le_card h9)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hba.symm]
    · simp [haw.symm, hbw.symm]
    · simp [hne.symm, hau.symm, hbu.symm]
  exact ⟨by omega, hinter, by omega⟩

/-- **Homology spheres of dimension three with `g_2 = 1` are not flag**: if all missing faces have
at most three vertices, then there is a missing face with three vertices. -/
theorem exists_isMissingFace_card_eq_three (h : IsSphereInClass k 2 3 K)
    (hg : gNumber K 4 2 = 1) : ∃ T, Leray.IsMissingFace (augFaces K) T ∧ T.card = 3 := by
  classical
  by_contra! hno'
  have hno : ∀ M, Leray.IsMissingFace (augFaces K) M → M.card ≤ 2 := fun M hM => by
    have h1 := h.card_le_of_isMissingFace M hM
    have h2 := hno' M hM
    omega
  have hfin {L : PreAbstractSimplicialComplex ι} : L.faces.Finite := Set.toFinite _
  -- the links of the vertices are octahedra
  have hdeg {v : ι} (hv : {v} ∈ K) : (neighbors K v).card = 6 := by
    have hl : IsGorensteinStar k (link K {v}) 2 :=
      h.isGorensteinStar.isHomologyManifold.isGorensteinStar_link hv (by simp)
    have h1 := faceCount_one_add_six hl
    have h2 := Rigidity.sum_faceCount_link (K := link K {v}) hfin 0
    rw [Finset.sum_congr rfl (g := fun _ => 4) fun u hu => ?_, Finset.sum_const, smul_eq_mul,
      Rigidity.card_toFinset_vertices hfin, zero_add, zero_add] at h2
    · rw [← vertexFinset_link_singleton, card_vertexFinset]
      omega
    · have hu' : {u} ∈ link K {v} := (Rigidity.finite_vertices hfin).mem_toFinset.mp hu
      obtain ⟨huv, huK⟩ := (mem_link_singleton (Finset.singleton_nonempty u)).mp hu'
      have hne : v ≠ u := fun h1 => huv (by simp [h1])
      rw [link_link (Finset.disjoint_singleton.mpr hne), ← card_vertexFinset]
      exact (card_vertexFinset_link_of_flag h hg hno hne huK).1
  have h1 : K.faceCount 1 + 10 = 4 * K.faceCount 0 + 1 := by
    have h1 := gNumber_two (d := 3) K (by norm_num)
    rw [show gNumber K (3 + 1) 2 = 1 from hg] at h1
    norm_num [Nat.choose_two_right] at h1
    omega
  have h2 : 6 * K.faceCount 0 = 2 * K.faceCount 1 := by
    have h2 := Rigidity.sum_faceCount_link (K := K) hfin 0
    rw [Finset.sum_congr rfl (g := fun _ => 6) fun v hv => ?_, Finset.sum_const, smul_eq_mul,
      Rigidity.card_toFinset_vertices hfin, zero_add, zero_add] at h2
    · omega
    · rw [← card_vertexFinset, vertexFinset_link_singleton]
      exact hdeg ((Rigidity.finite_vertices hfin).mem_toFinset.mp hv)
  -- the closed neighbourhoods of two adjacent vertices
  obtain ⟨v, hv⟩ := (h.isGorensteinStar.isConnectedComplex (by norm_num)).1
  obtain ⟨u, hu⟩ : (neighbors K v).Nonempty := Finset.card_pos.mp (by rw [hdeg hv]; norm_num)
  obtain ⟨huv, hK⟩ := mem_neighbors.mp hu
  have hu' := singleton_mem_right hK
  obtain ⟨h3, h4, h5⟩ := card_vertexFinset_link_of_flag h hg hno huv.symm hK
  have hinter : (insert v (neighbors K v) ∩ insert u (neighbors K u)).card = 6 := by
    rw [h4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, h3]
    · rw [mem_vertexFinset, singleton_mem_link_pair]
      simp
    · rw [Finset.mem_insert, not_or, mem_vertexFinset, singleton_mem_link_pair]
      simp [huv.symm]
  rw [← h4] at h5
  set P := insert v (neighbors K v) with hP
  set Q := insert u (neighbors K u) with hQ
  have hPc : P.card = 7 := by
    rw [hP, Finset.card_insert_of_notMem notMem_neighbors_self, hdeg hv]
  have hQc : Q.card = 7 := by
    rw [hQ, Finset.card_insert_of_notMem notMem_neighbors_self, hdeg hu']
  have h6 := Finset.card_union_add_card_inter P Q
  have h7 := card_edgesIn_add_card_edgesIn_le K P Q
  have h8 := four_mul_card_neighbors_add_le h.isGorensteinStar hv
  have h9 := four_mul_card_neighbors_add_le h.isGorensteinStar hu'
  rw [hdeg hv, ← hP] at h8
  rw [hdeg hu', ← hQ] at h9
  have hsub : P ∪ Q ⊆ vertexFinset K :=
    Finset.union_subset (insert_neighbors_subset hv) (insert_neighbors_subset hu')
  -- the ninth vertex
  obtain ⟨w, hw, hwPQ⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (P ∪ Q).card < (vertexFinset K).card by rw [card_vertexFinset]; omega)
  have hV : vertexFinset K = insert w (P ∪ Q) := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hw hsub) (by
      rw [Finset.card_insert_of_notMem hwPQ, card_vertexFinset]; omega)).symm
  have h10 : neighbors K w ⊆ (P ∪ Q).filter fun x => {w, x} ∈ K := fun x hx => by
    obtain ⟨hxw, hxK⟩ := mem_neighbors.mp hx
    refine Finset.mem_filter.mpr ⟨?_, hxK⟩
    have h11 := mem_vertexFinset.mpr (singleton_mem_right hxK)
    rw [hV] at h11
    exact (Finset.mem_insert.mp h11).resolve_left hxw
  have h11 := Finset.card_le_card h10
  have h12 := card_edgesIn_insert (K := K) hwPQ
  rw [← hV, card_edgesIn_vertexFinset] at h12
  rw [hdeg (mem_vertexFinset.mp hw)] at h11
  omega

end Flag

/-! ### The main result -/

section Main

variable {k : Type*} [Field k] {ι : Type*} [Finite ι] [DecidableEq ι]
  {K : PreAbstractSimplicialComplex ι} {T : Finset ι}

/-- Every facet of the sphere has two vertices in the missing face `T`. -/
private theorem card_inter_eq_two (h : IsSphereInClass k 2 3 K) (hg : gNumber K 4 2 = 1)
    (hT : Leray.IsMissingFace (augFaces K) T) (hc : T.card = 3) {F : Finset ι} (hF : F ∈ K)
    (hF4 : F.card = 4) : (F ∩ T).card = 2 := by
  have := Fintype.ofFinite ι
  have hlink {a b : ι} (ha : a ∈ T) (hb : b ∈ T) := link_erase_eq h hg hT hc ha hb
  have hTK : T ∉ K := fun h1 => hT.1 (.inr h1)
  have hpm := Rigidity.isPseudomanifold_of_isNormalPseudomanifold
    (isNormalPseudomanifold_of_isGorensteinStar (by norm_num) h.isGorensteinStar)
  -- a set `F` with two vertices in `T` contains all but one element of `T`
  have hex {F : Finset ι} (hF : (F ∩ T).card = 2) : ∃ c ∈ T, c ∉ F ∧ F ∩ T = T.erase c := by
    obtain ⟨c, hcT, hcF⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (F ∩ T).card < T.card by omega)
    have hcF' : c ∉ F := fun h1 => hcF (Finset.mem_inter.mpr ⟨h1, hcT⟩)
    refine ⟨c, hcT, hcF', Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_⟩
    · exact Finset.mem_erase.mpr ⟨fun h1 => hcF (h1 ▸ hx), (Finset.mem_inter.mp hx).2⟩
    · rw [Finset.card_erase_of_mem hcT, hc, hF]
  -- a facet with this property
  obtain ⟨c, hcT⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
  have hec : (T.erase c).card = 2 := by rw [Finset.card_erase_of_mem hcT, hc]
  have hecK : T.erase c ∈ K := (mem_augFaces_of_nonempty (Finset.card_pos.mp (by omega))).mp
    (hT.2 _ (Finset.erase_ssubset hcT))
  obtain ⟨F₀, hF₀, hF₀T, hF₀c⟩ := h.isGorensteinStar.isPure.exists_coface hecK
  have hP₀ : (F₀ ∩ T).card = 2 := by
    have h1 : T.erase c ⊆ F₀ ∩ T := Finset.subset_inter hF₀T (Finset.erase_subset _ _)
    have h2 := Finset.card_le_card h1
    have h3 := Finset.card_le_card (Finset.inter_subset_right (s₁ := F₀) (s₂ := T))
    have h4 : (F₀ ∩ T).card ≠ 3 := fun h4 => hTK (face_mem_of_subset hF₀
      (Finset.inter_eq_right.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by omega))) ⟨c, hcT⟩)
    omega
  -- the property is preserved in passing to adjacent facets
  have hstep {F G : Finset ι} (hF : F ∈ K) (hFc : F.card = 4) (hG : G ∈ K) (hGc : G.card = 4)
      (hFG : F ≠ G) (hI : (F ∩ G).card = 3) (hP : (F ∩ T).card = 2) : (G ∩ T).card = 2 := by
    obtain ⟨c, hcT, hcF, hFT⟩ := hex hP
    by_cases hsub : F ∩ T ⊆ G
    · have h1 := Finset.card_le_card (Finset.subset_inter hsub Finset.inter_subset_right)
      have h3 := Finset.card_le_card (Finset.inter_subset_right (s₁ := G) (s₂ := T))
      have h4 : (G ∩ T).card ≠ 3 := fun h4 => hTK (face_mem_of_subset hG
        (Finset.inter_eq_right.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by omega))) ⟨c, hcT⟩)
      omega
    · obtain ⟨b, hbFT, hbG⟩ := Finset.not_subset.mp hsub
      obtain ⟨hbF, hbT⟩ := Finset.mem_inter.mp hbFT
      have hbc : b ≠ c := fun h1 => hcF (h1 ▸ hbF)
      have hr : F ∩ G = F.erase b := by
        refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
        · obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
          exact Finset.mem_erase.mpr ⟨fun h3 => hbG (h3 ▸ h2), h1⟩
        · rw [Finset.card_erase_of_mem hbF, hFc, hI]
      have hrK : F ∩ G ∈ K := face_mem_of_subset hF Finset.inter_subset_left
        (Finset.card_pos.mp (by omega))
      -- the other facet that contains `F \ {b}`
      have hdis : Disjoint (F \ T) T := Finset.sdiff_disjoint
      have hsd : (F \ T).card = 2 := by
        have := Finset.card_sdiff_add_card_inter F T
        omega
      have hlk : F \ T ∈ link K (T.erase c) := mem_link.mpr
        ⟨face_mem_of_subset hF Finset.sdiff_subset (Finset.card_pos.mp (by omega)),
          hdis.mono_right (Finset.erase_subset _ _), by rwa [← hFT, Finset.sdiff_union_inter]⟩
      rw [hlink hcT hbT] at hlk
      have hF' := (mem_link.mp hlk).2.2
      have hF'c : (F \ T ∪ T.erase b).card = 4 := by
        rw [Finset.card_union_of_disjoint (hdis.mono_right (Finset.erase_subset _ _)), hsd,
          Finset.card_erase_of_mem hbT, hc]
      have hrF' : F ∩ G ⊆ F \ T ∪ T.erase b := fun x hx => by
        rw [hr] at hx
        obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hx
        by_cases hxT : x ∈ T
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h1, hxT⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h2, hxT⟩)
      have hbF' : b ∉ F \ T ∪ T.erase b := fun h1 => by
        rcases Finset.mem_union.mp h1 with h2 | h2
        · exact (Finset.mem_sdiff.mp h2).2 hbT
        · exact Finset.notMem_erase b T h2
      have h2 := h.isGorensteinStar.encard_incidentFacets (.inr hrK) hI
      have hFr : F ∈ K.incidentFacets 3 (F ∩ G) :=
        mem_incidentFacets_iff.mpr ⟨hF, Finset.inter_subset_left, hFc⟩
      have hGr : G ∈ K.incidentFacets 3 (F ∩ G) :=
        mem_incidentFacets_iff.mpr ⟨hG, Finset.inter_subset_right, hGc⟩
      have hF'r : F \ T ∪ T.erase b ∈ K.incidentFacets 3 (F ∩ G) :=
        mem_incidentFacets_iff.mpr ⟨hF', hrF', hF'c⟩
      have hGF' : G = F \ T ∪ T.erase b := by
        obtain ⟨X, Y, -, hXY⟩ := Set.encard_eq_two.mp h2
        have hne : F ≠ F \ T ∪ T.erase b := fun h1 => hbF' (h1 ▸ hbF)
        rw [hXY, Set.mem_insert_iff, Set.mem_singleton_iff] at hFr hGr hF'r
        rcases hFr with h3 | h3 <;> rcases hGr with h4 | h4 <;> rcases hF'r with h5 | h5
        all_goals first
          | exact h4.trans h5.symm
          | exact absurd (h3.trans h4.symm) hFG
          | exact absurd (h3.trans h5.symm) hne
      have h6 : G ∩ T = T.erase b := by
        rw [hGF', Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdis,
          Finset.empty_union, Finset.inter_eq_left.mpr (Finset.erase_subset _ _)]
      rw [h6, Finset.card_erase_of_mem hbT, hc]
  have hpath := (isPseudomanifold_iff.mp hpm).2 ⟨F₀, hF₀, hF₀c⟩ ⟨F, hF, hF4⟩
  have key : ∀ G : {σ : Finset ι // σ ∈ K ∧ σ.card = 3 + 1}, Relation.ReflTransGen
      (fun τ₁ τ₂ : {σ : Finset ι // σ ∈ K ∧ σ.card = 3 + 1} => RidgeAdjacent 3 τ₁.1 τ₂.1)
        ⟨F₀, hF₀, hF₀c⟩ G → (G.1 ∩ T).card = 2 := by
    intro G hG
    induction hG with
    | refl => exact hP₀
    | @tail A B _ hAB ih =>
      obtain ⟨h1, h2⟩ := ridgeAdjacent_iff_card_inter.mp hAB
      exact hstep A.2.1 A.2.2 B.2.1 B.2.2 h1 h2 ih
  exact key _ hpath

/-- **Homology spheres of dimension three with `g_2 = 1`, for a given missing face.** Let all
missing faces of a homology sphere `K` of dimension three have at most three vertices, and let
`g_2(K) = 1`. If `T` is a missing face with three vertices, then `K` is the join of the boundary of
the triangle `T` and a cycle, which is the link of each of the three edges of `T`. -/
theorem IsSphereInClass.isCycleJoinTriangle (h : IsSphereInClass k 2 3 K)
    (hg : gNumber K 4 2 = 1) (hT : Leray.IsMissingFace (augFaces K) T) (hc : T.card = 3) {t : ι}
    (ht : t ∈ T) : IsCycleJoinTriangle K (_root_.PreAbstractSimplicialComplex.link K (T.erase t))
      T := by
  have := Fintype.ofFinite ι
  have hlink {b : ι} (hb : b ∈ T) := link_erase_eq h hg hT hc ht hb
  have hec {b : ι} (hb : b ∈ T) : (T.erase b).card = 2 := by rw [Finset.card_erase_of_mem hb, hc]
  have heK {b : ι} (hb : b ∈ T) : T.erase b ∈ K :=
    (mem_augFaces_of_nonempty (Finset.card_pos.mp (by rw [hec hb]; norm_num))).mp
      (hT.2 _ (Finset.erase_ssubset hb))
  refine ⟨hc, isCycleComplex_of_isGorensteinStar (k := k)
    (h.isGorensteinStar.isHomologyManifold.isGorensteinStar_link (heK ht) (by rw [hec ht])),
    fun σ hσ => ?_, fun σ => ⟨fun hσ => ?_, fun ⟨h1, h2⟩ => ?_⟩⟩
  · obtain ⟨-, hd, hU⟩ := mem_link.mp hσ
    refine Finset.disjoint_left.mpr fun x hx hxT => ?_
    by_cases hxt : x = t
    · refine hT.1 (.inr (face_mem_of_subset hU (fun y hy => ?_) ⟨t, ht⟩))
      by_cases hyt : y = t
      · exact Finset.mem_union_left _ (hyt ▸ hxt ▸ hx)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hyt, hy⟩)
    · exact Finset.disjoint_left.mp hd hx (Finset.mem_erase.mpr ⟨hxt, hxT⟩)
  · refine ⟨fun h1 => hT.1 (augFaces_down _ hσ _ h1), ?_⟩
    rcases hσ with rfl | hσ
    · simp [empty_mem_augFaces]
    obtain ⟨F, hF, hσF, hFc⟩ := h.isGorensteinStar.isPure.exists_coface hσ
    have h2 := card_inter_eq_two h hg hT hc hF hFc
    obtain ⟨b, hbT, hbF⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (F ∩ T).card < T.card by omega)
    have h3 : F ∩ T = T.erase b := Finset.eq_of_subset_of_card_le
      (fun x hx => Finset.mem_erase.mpr ⟨fun h1 => hbF (h1 ▸ hx), (Finset.mem_inter.mp hx).2⟩)
      (by rw [hec hbT, h2])
    refine augFaces_down (F \ T) (.inr ?_) _ (Finset.sdiff_subset_sdiff hσF subset_rfl)
    rw [hlink hbT]
    have h4 := Finset.card_sdiff_add_card_inter F T
    refine mem_link.mpr ⟨face_mem_of_subset hF Finset.sdiff_subset (Finset.card_pos.mp (by omega)),
      Finset.sdiff_disjoint.mono_right (Finset.erase_subset _ _), ?_⟩
    rwa [← h3, Finset.sdiff_union_inter]
  · obtain ⟨b, hbT, hbσ⟩ := Finset.not_subset.mp h1
    have h3 : σ ⊆ σ \ T ∪ T.erase b := fun x hx => by
      by_cases hxT : x ∈ T
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun h4 => hbσ (h4 ▸ hx), hxT⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxT⟩)
    refine augFaces_down (σ \ T ∪ T.erase b) (.inr ?_) _ h3
    rcases h2 with h2 | h2
    · rw [h2, Finset.empty_union]
      exact heK hbT
    · rw [hlink hbT] at h2
      exact (mem_link.mp h2).2.2

/-- **The case of dimension three of the theorem of Nevo and Novinsky.** Let `K` be a homology
sphere of dimension three over a field whose missing faces have at most three vertices. If
`g_2(K) = 1`, then `K` is the join of a cycle and the boundary of a triangle. This is the case
`d = 4` of Theorem 2.5 of arXiv:2604.16905. -/
theorem IsSphereInClass.exists_isCycleJoinTriangle (h : IsSphereInClass k 2 3 K)
    (hg : gNumber K 4 2 = 1) : ∃ C T, IsCycleJoinTriangle K C T := by
  have := Fintype.ofFinite ι
  obtain ⟨T, hT, hc⟩ := exists_isMissingFace_card_eq_three h hg
  obtain ⟨t, ht⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨_, T, h.isCycleJoinTriangle hg hT hc ht⟩

/-- **The spheres with `g_2 = 1`**: a homology sphere `K` of dimension three whose missing faces
have at most three vertices has `g_2(K) = 1` if and only if it is the join of a cycle and the
boundary of a triangle. -/
theorem IsSphereInClass.gNumber_two_eq_one_iff (h : IsSphereInClass k 2 3 K) :
    gNumber K 4 2 = 1 ↔ ∃ C T, IsCycleJoinTriangle K C T :=
  ⟨h.exists_isCycleJoinTriangle, fun ⟨_, _, h1⟩ => h1.gNumber_two_eq_one⟩

end Main

end TopComb.GNumbers
