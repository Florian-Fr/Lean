module

public import TopComb.Unknot.LocalFlat
public import TopComb.Unknot.OpenFace
public import TopComb.PLMfd.DerivedNbhd
public import TopComb.PLMfd.ManifoldLink
public import TopComb.PLMfd.SphereNotBall

@[expose] public section

/-!
# Link pairs in full subcomplexes (B2, combinatorial part)

For a subcomplex `J` of `K` that is **full** (`TopComb.IsFullIn`: a point of a simplex `σ` of `K`
lying in `|J|` lies in the face of `σ` spanned by the vertices of `σ` in `|J|`, which is a simplex
of `J`), and a vertex `x ∈ |J|` of `K`:
* `TopComb.IsFullIn.space_faceLink`: `|lk(x, J)| = |lk(x, K)| ∩ |J|`;
* `TopComb.IsFullIn.coneSet_inter`: `x * |lk(x, K)|` meets `|J|` in `x * (|lk(x, K)| ∩ |J|)`;
* `TopComb.IsFullIn.mem_vertices`: `x` is a vertex of `J`.

These are the link-pair identities of B2. `TopComb.exists_triangulation_full` (below) provides full
triangulations of pairs `(B, D)` with a prescribed vertex, by a derived subdivision.
-/

noncomputable section

open Set Finset Geometry

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- `J` is a **full** subcomplex of `K`: `J ≤ K`, and every point `y` of a simplex `σ` of `K`
that lies in `|J|` lies in a simplex `τ ⊆ σ` of `J` that contains every vertex of `σ` in `|J|`. -/
def IsFullIn (J K : SimplicialComplex ℝ E) : Prop :=
  J ≤ K ∧ ∀ σ ∈ K.faces, ∀ y ∈ convexHull ℝ (σ : Set E), y ∈ J.space →
    ∃ τ ∈ J.faces, τ ⊆ σ ∧ y ∈ convexHull ℝ (τ : Set E) ∧ ∀ v ∈ σ, v ∈ J.space → v ∈ τ

namespace IsFullIn

variable {J K : SimplicialComplex ℝ E} (hJK : IsFullIn J K) {x : E}
include hJK

omit [DecidableEq E] in
/-- A vertex of `K` in `|J|` is a vertex of `J`. -/
theorem mem_vertices (hx : x ∈ K.vertices) (hxJ : x ∈ J.space) : x ∈ J.vertices := by
  have hxK : ({x} : Finset E) ∈ K.faces := hx
  obtain ⟨τ, hτJ, hτσ, -, hxτ⟩ := hJK.2 {x} hxK x (by simp) hxJ
  have : τ = {x} := Finset.Subset.antisymm hτσ (Finset.singleton_subset_iff.2
    (hxτ x (Finset.mem_singleton_self x) hxJ))
  rw [SimplicialComplex.mem_vertices, ← this]
  exact hτJ

omit hJK in
/-- A link simplex of `x` in `K` together with `x` is a simplex of `K`. -/
theorem insert_mem_faces {τ : Finset E} (hτ : τ ∈ (TopComb.faceLink K {x}).faces) :
    insert x τ ∈ K.faces := by
  rw [← Finset.union_singleton]
  exact hτ.2.2

/-- **`|lk(x, J)| = |lk(x, K)| ∩ |J|`.** -/
theorem space_faceLink (hxJ : x ∈ J.space) :
    (TopComb.faceLink J {x}).space = (TopComb.faceLink K {x}).space ∩ J.space := by
  ext y
  constructor
  · intro hy
    obtain ⟨τ, ⟨hτJ, hdisj, hτx⟩, hyτ⟩ := SimplicialComplex.mem_space_iff.1 hy
    exact ⟨SimplicialComplex.mem_space_iff.2 ⟨τ, ⟨hJK.1 hτJ, hdisj, hJK.1 hτx⟩, hyτ⟩,
      SimplicialComplex.mem_space_iff.2 ⟨τ, hτJ, hyτ⟩⟩
  · rintro ⟨hy, hyJ⟩
    obtain ⟨τ, hτ, hyτ⟩ := SimplicialComplex.mem_space_iff.1 hy
    have hσ := insert_mem_faces hτ
    obtain ⟨ρ, hρJ, hρσ, hyρ, hxρ⟩ := hJK.2 _ hσ y
      (convexHull_mono (by simp [Set.subset_insert]) hyτ) hyJ
    have hxρ' : x ∈ ρ := hxρ x (Finset.mem_insert_self x τ) hxJ
    -- `y` lies in the common face `ρ ∩ τ`
    have hyρτ : y ∈ convexHull ℝ ((ρ ∩ τ : Finset E) : Set E) := by
      have := K.inter_subset_convexHull (hJK.1 hρJ) hτ.1 ⟨hyρ, hyτ⟩
      simpa [Finset.coe_inter] using this
    have hne : (ρ ∩ τ).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hyρτ
    have hxτ : x ∉ τ := fun h => Finset.disjoint_singleton_right.1 hτ.2.1 h
    refine SimplicialComplex.mem_space_iff.2 ⟨ρ ∩ τ, ⟨J.down_closed hρJ Finset.inter_subset_left hne,
      Finset.disjoint_singleton_right.2 fun h => hxτ (Finset.mem_inter.1 h).2, ?_⟩, hyρτ⟩
    refine J.down_closed hρJ ?_ ⟨x, by simp⟩
    rw [Finset.union_singleton]
    exact Finset.insert_subset hxρ' Finset.inter_subset_left

/-- **The cone `x * |lk(x, K)|` meets `|J|` in `x * (|lk(x, K)| ∩ |J|)`**, when the latter link is
nonempty. -/
theorem coneSet_inter (hxJ : x ∈ J.space)
    (hne : ((TopComb.faceLink K {x}).space ∩ J.space).Nonempty) :
    coneSet x (TopComb.faceLink K {x}).space ∩ J.space =
      coneSet x ((TopComb.faceLink K {x}).space ∩ J.space) := by
  ext z
  constructor
  · rintro ⟨⟨y, hy, t, ht, rfl⟩, hzJ⟩
    obtain ⟨τ, hτ, hyτ⟩ := SimplicialComplex.mem_space_iff.1 hy
    have hσ := insert_mem_faces hτ
    have hzσ : t • y + (1 - t) • x ∈ convexHull ℝ ((insert x τ : Finset E) : Set E) :=
      convex_convexHull ℝ _ (convexHull_mono (by simp [Set.subset_insert]) hyτ)
        (subset_convexHull ℝ _ (by simp)) ht.1 (sub_nonneg.2 ht.2) (by ring)
    obtain ⟨ρ, hρJ, hρσ, hzρ, hxρ⟩ := hJK.2 _ hσ _ hzσ hzJ
    have hxρ' : x ∈ ρ := hxρ x (Finset.mem_insert_self x τ) hxJ
    set ρ' := ρ.erase x
    have hins : insert x ρ' = ρ := Finset.insert_erase hxρ'
    rcases ρ'.eq_empty_or_nonempty with h0 | hρ'
    · -- the point is the apex
      have : t • y + (1 - t) • x = x := by
        rw [← hins, h0] at hzρ
        simpa using hzρ
      rw [this]
      obtain ⟨w, hw⟩ := hne
      exact ⟨w, hw, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    · have hxτ : x ∉ τ := fun h => Finset.disjoint_singleton_right.1 hτ.2.1 h
      have hρ'K : ρ' ∈ (TopComb.faceLink K {x}).faces := by
        refine ⟨K.down_closed (hJK.1 hρJ) (Finset.erase_subset _ _) hρ',
          Finset.disjoint_singleton_right.2 (Finset.notMem_erase x ρ), ?_⟩
        rw [Finset.union_singleton, hins]
        exact hJK.1 hρJ
      have hρ'J : ρ' ∈ J.faces := J.down_closed hρJ (Finset.erase_subset _ _) hρ'
      rw [← hins, Finset.coe_insert, convexHull_insert (Finset.coe_nonempty.2 hρ')] at hzρ
      obtain ⟨_, rfl, w, hw, θ, a, hθ, ha, hθa, hzw⟩ := mem_convexJoin.1 hzρ
      refine ⟨w, ⟨SimplicialComplex.mem_space_iff.2 ⟨ρ', hρ'K, hw⟩,
        SimplicialComplex.mem_space_iff.2 ⟨ρ', hρ'J, hw⟩⟩, a, ⟨ha, by linarith⟩, ?_⟩
      rw [← hzw, show θ = 1 - a by linarith]
      module
  · rintro ⟨y, ⟨hy, hyJ⟩, t, ht, rfl⟩
    refine ⟨⟨y, hy, t, ht, rfl⟩, ?_⟩
    obtain ⟨τ, hτ, hyτ⟩ := SimplicialComplex.mem_space_iff.1 hy
    have hσ := insert_mem_faces hτ
    obtain ⟨ρ, hρJ, -, hyρ, hxρ⟩ := hJK.2 _ hσ y
      (convexHull_mono (by simp [Set.subset_insert]) hyτ) hyJ
    have hxρ' : x ∈ ρ := hxρ x (Finset.mem_insert_self x τ) hxJ
    exact SimplicialComplex.mem_space_iff.2 ⟨ρ, hρJ, convex_convexHull ℝ _ hyρ
      (subset_convexHull ℝ _ hxρ') ht.1 (sub_nonneg.2 ht.2) (by ring)⟩

end IsFullIn

/-! ### Full triangulations of pairs with a prescribed vertex -/

section Triangulate

variable [FiniteDimensional ℝ E]

omit [DecidableEq E] in
/-- Every point of `|K|` lies in the open simplex of some face of `K`. -/
theorem exists_mem_intrinsicInterior {K : SimplicialComplex ℝ E} {z : E} (hz : z ∈ K.space) :
    ∃ s ∈ K.faces, z ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  obtain ⟨s₀, hs₀, hzs₀⟩ := SimplicialComplex.mem_space_iff.1 hz
  obtain ⟨t, hts, htne, hzt⟩ := exists_mem_openFace hzs₀
  have htK : t ∈ K.faces := K.down_closed hs₀ hts htne
  exact ⟨t, htK, openFace_eq_intrinsicInterior (K.indep htK) ▸ hzt⟩

/-- **Full triangulations of pairs with a prescribed vertex.** For compact polyhedra `D ⊆ B` and
`x ∈ D` there are triangulations `K` of `B` and `J` of `D`, with `J` full in `K` and `x` a vertex
of `K`. (Triangulate `B` along the cells of `D` and the point `x`, then take the derived
subdivision.) -/
theorem exists_triangulation_full {B D : Set E} (hB : IsCompactPolyhedron B)
    (hD : IsCompactPolyhedron D) (hDB : D ⊆ B) {x : E} (hx : x ∈ D) :
    ∃ K J : SimplicialComplex ℝ E, Triangulates K B ∧ Triangulates J D ∧ IsFullIn J K ∧
      x ∈ K.vertices := by
  classical
  obtain ⟨SB, hSBf, hSB, rfl⟩ := isCompactPolyhedron_iff_cells.1 hB
  obtain ⟨SD, hSDf, hSD, rfl⟩ := isCompactPolyhedron_iff_cells.1 hD
  have : Finite SB := hSBf.to_subtype
  have : Finite SD := hSDf.to_subtype
  -- triangulate `B` along the cells of `D` and the point `x`
  have hxcell : TauCeti.IsConvexPolyhedron ({x} : Set E) := by
    have : Subsingleton (((({x} : Finset E)) : Set E)) := by
      rw [Finset.coe_singleton]; exact Set.subsingleton_singleton.coe_sort
    have := (isCell_convexHull (s := ({x} : Finset E))
      (affineIndependent_of_subsingleton ℝ _)).1
    rwa [Finset.coe_singleton, convexHull_singleton] at this
  have hDc : ∀ j : Option SD, TauCeti.IsConvexPolyhedron (Option.elim j {x} fun C => (C : Set E)) := by
    intro j
    cases j with
    | none => exact hxcell
    | some C => exact (hSD C C.2).1
  obtain ⟨K', hK', -, hDj, -⟩ := exists_triangulation_cells (C := fun C : SB => (C : Set E))
    (fun C => hSB C C.2) hDc (M := Empty) (F := ℝ) (f := Empty.elim) (fun m => m.elim)
  rw [← sUnion_eq_iUnion] at hK'
  -- the subcomplex on `D`
  set J' := subcomplexIn K' (⋃₀ SD)
  have hJ' : J'.space = ⋃₀ SD := by
    refine space_subcomplexIn_eq fun z hz => ?_
    obtain ⟨C, hC, hzC⟩ := hz
    obtain ⟨s, hs, hzs⟩ := exists_mem_intrinsicInterior (hK'.2 ▸ hDB ⟨C, hC, hzC⟩)
    exact ⟨s, hs, intrinsicInterior_subset hzs,
      (hDj s hs (some ⟨C, hC⟩) ⟨z, hzs, hzC⟩).trans (subset_sUnion_of_mem hC)⟩
  have hJ'K' : J' ≤ K' := subcomplexIn_le K' _
  -- `{x}` is a face of `K'`
  have hxK' : ({x} : Finset E) ∈ K'.faces := by
    obtain ⟨s, hs, hxs⟩ := exists_mem_intrinsicInterior (hK'.2 ▸ hDB hx)
    have hsx : convexHull ℝ (s : Set E) ⊆ {x} := hDj s hs none ⟨x, hxs, rfl⟩
    have hsub : s ⊆ {x} := fun v hv => by
      have := hsx (subset_convexHull ℝ _ (Finset.mem_coe.2 hv))
      simpa using this
    have hne := K'.nonempty_of_mem_faces hs
    rwa [Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.2 (by
      obtain ⟨v, hv⟩ := hne
      have := hsub hv
      rw [Finset.mem_singleton] at this
      exact this ▸ hv))] at hs
  -- the derived subdivision
  set Fs := hK'.1.toFinset
  have hFs : ∀ s, s ∈ Fs ↔ s ∈ K'.faces := fun s => hK'.1.mem_toFinset
  set b : Finset E → E := fun s => s.centroid ℝ id
  have hb : ∀ s ∈ K'.faces, b s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) :=
    fun s hs => centroid_mem_intrinsicInterior hs
  set Kd := derived hFs hb
  have hKd : Kd.IsSubdivision K' := isSubdivision_derived hFs hb
  set Jd := subcomplexIn Kd (⋃₀ SD)
  -- the derived face of the `J'`-part of a chain
  have hpart : ∀ c, IsChainIn Fs c → ∀ y ∈ convexHull ℝ ((c.image b : Finset E) : Set E),
      y ∈ ⋃₀ SD → (c.filter fun s => s ∈ J'.faces).image b ∈ Jd.faces ∧
        y ∈ convexHull ℝ (((c.filter fun s => s ∈ J'.faces).image b : Finset E) : Set E) := by
    intro c hc y hy hyD
    have hy' := derived_full hFs hb hJ'K' hc hy (hJ'.symm ▸ hyD)
    have hne : (c.filter fun s => s ∈ J'.faces).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hy'
    obtain ⟨t, ht, htop⟩ := (hc.mono (Finset.filter_subset _ _) hne).exists_top
    refine ⟨⟨image_mem_derived_faces hFs hb (hc.mono (Finset.filter_subset _ _) hne), ?_⟩, hy'⟩
    exact (convexHull_image_subset_top hFs hb (hc.mono (Finset.filter_subset _ _) hne) htop).trans
      (Finset.mem_filter.1 ht).2.2
  have hJd : Jd.space = ⋃₀ SD := by
    refine space_subcomplexIn_eq fun z hz => ?_
    have hzK : z ∈ Kd.space := by rw [hKd.space_eq, hK'.2]; exact hDB hz
    obtain ⟨σ, ⟨c, hc, rfl⟩, hzσ⟩ := SimplicialComplex.mem_space_iff.1 hzK
    obtain ⟨h1, h2⟩ := hpart c hc z hzσ hz
    exact ⟨_, h1.1, h2, h1.2⟩
  refine ⟨Kd, Jd, ⟨finite_faces_derived hFs hb, hKd.space_eq.trans hK'.2⟩,
    ⟨finite_faces_subcomplexIn (finite_faces_derived hFs hb) _, hJd⟩, ⟨subcomplexIn_le Kd _, ?_⟩, ?_⟩
  · rintro σ ⟨c, hc, rfl⟩ y hy hyJ
    obtain ⟨h1, h2⟩ := hpart c hc y hy (hJd ▸ hyJ)
    refine ⟨_, h1, Finset.image_subset_image (Finset.filter_subset _ _), h2, fun v hv hvJ => ?_⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hv
    have hsK : s ∈ K'.faces := (hFs s).1 (hc.2.1 hs)
    have : b s ∈ J'.space := by rw [hJ']; exact hJd ▸ hvJ
    exact Finset.mem_image_of_mem b (Finset.mem_filter.2 ⟨hs,
      (derivedPoint_mem_space_iff hb hJ'K' hsK).1 this⟩)
  · have hc : IsChainIn Fs {{x}} :=
      ⟨by simp, by simpa [Finset.singleton_subset_iff] using (hFs _).2 hxK', by simp⟩
    have := image_mem_derived_faces hFs hb hc
    have hbx : b {x} = x := Finset.centroid_singleton ℝ id x
    rw [SimplicialComplex.mem_vertices,
      show ({x} : Finset E) = ({{x}} : Finset (Finset E)).image b by simp [hbx]]
    exact this

omit [DecidableEq E] in
/-- **B2, generic form.** At a point `x` of a PL `(n+1)`-manifold `L` inside a PL
`(q+1)`-manifold `M`, there is a cone neighbourhood `x * Lk` of `x` in `M` whose trace on `L` is
the cone `x * (Lk ∩ L)`, where `Lk` is a PL `q`-sphere or ball and `Lk ∩ L` a PL `n`-sphere or
ball, each a ball exactly at boundary points (in the sense of `plManifoldBoundary`). -/
theorem exists_linkPair {q n : ℕ} {M L : Set E} (hM : IsPLManifold (q + 1) M)
    (hL : IsPLManifold (n + 1) L) (hLM : L ⊆ M) {x : E} (hx : x ∈ L) :
    ∃ Lk : Set E, IsConeNbhd M x Lk ∧ coneSet x Lk ∩ L = coneSet x (Lk ∩ L) ∧
      IsConeNbhd L x (Lk ∩ L) ∧
      (IsPLSphere q Lk ↔ x ∉ plManifoldBoundary q M) ∧
      (IsPLBallE q Lk ↔ x ∈ plManifoldBoundary q M) ∧
      (IsPLSphere n (Lk ∩ L) ↔ x ∉ plManifoldBoundary n L) ∧
      (IsPLBallE n (Lk ∩ L) ↔ x ∈ plManifoldBoundary n L) := by
  classical
  obtain ⟨K, J, hK, hJ, hJK, hxK⟩ := exists_triangulation_full hM.1 hL.1 hLM hx
  have hxJ : x ∈ J.space := hJ.2 ▸ hx
  have hJv := hJK.mem_vertices hxK hxJ
  have hsp := hJK.space_faceLink hxJ
  rw [hJ.2] at hsp
  have hNL := hL.isConeNbhd_vertexLink hJ hJv
  rw [hsp] at hNL
  have hne : ((TopComb.faceLink K {x}).space ∩ L).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h0 := hNL.2.2.2.2
    rw [h] at h0
    have : coneSet x (∅ : Set E) = ∅ := by
      ext z; simp [coneSet]
    rw [this] at h0
    exact (mem_of_mem_nhdsWithin hx h0)
  have hcone := hJK.coneSet_inter hxJ (by rwa [hJ.2])
  rw [hJ.2] at hcone
  refine ⟨_, hM.isConeNbhd_vertexLink hK hxK, hcone, hNL, hM.isPLSphere_vertexLink_iff hK hxK,
    hM.isPLBall_vertexLink_iff hK hxK, ?_, ?_⟩
  · rw [← hsp]; exact hL.isPLSphere_vertexLink_iff hJ hJv
  · rw [← hsp]; exact hL.isPLBall_vertexLink_iff hJ hJv

end Triangulate

end TopComb
