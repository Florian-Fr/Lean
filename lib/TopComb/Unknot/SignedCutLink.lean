module

public import TopComb.Unknot.SignedCutStar
public import TopComb.Unknot.LinkPair
public import TopComb.PLMfd.Absorb
public import TopComb.PLMfd.Ball
public import TopComb.PLTop.Codim
public import TopComb.MW.GenPos.PushOffK.ConeEmbed

@[expose] public section

/-!
# Lemma 1: the link of an embedded cone at a base vertex

Let `C` be an embedded cone with base `B ⊇ A`, and let `C`, `A` be full subcomplexes of a finite
triangulation `T`. At a vertex `v ∈ A`, the trace `C ∩ lk(v, T)` of the cone on the link is again
an embedded cone, with base containing `A ∩ lk(v, T)` (`exists_isPLCone_inter_faceLink`), and its
dimension drops by one (`dimLE_inter_faceLink`). In the model `u * B'` the link of a base vertex
`b` in the cone triangulation `u * K` is the cone `u * lk(b, K)` (`space_faceLink_cone`); the PL
type of the link is carried to `C` through a triangulation of the model on which the identification
`u * B' ≅ C` is affine (`exists_triangulation_full_affine`, `isConeNbhd_image_faceLink`), and the
cone neighbourhoods are compared by `IsConeNbhd.exists_plEquiv_rel`, relative to `A`.
-/

noncomputable section

open Set Geometry Topology

namespace TopComb

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
/-- A point that is the end of a segment in `S` is not isolated in `S`. -/
theorem acc_of_segment {S : Set E} {b w : E} (hbw : w ≠ b)
    (hseg : ∀ t ∈ Ioc (0 : ℝ) 1, t • w + (1 - t) • b ∈ S) :
    ∀ U ∈ 𝓝[S] b, ∃ z ∈ U, z ≠ b := by
  intro U hU
  have hc : Filter.Tendsto (fun t : ℝ => t • w + (1 - t) • b) (𝓝[>] 0) (𝓝[S] b) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : Continuous (fun t : ℝ => t • w + (1 - t) • b) := by fun_prop
      have h0 := hcont.tendsto 0
      simp only [zero_smul, sub_zero, one_smul, zero_add] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using hseg t ⟨ht.1, ht.2.le⟩
  obtain ⟨t, htU, ht⟩ := ((hc.eventually_mem hU).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  refine ⟨_, htU, fun h => ?_⟩
  have h' : t • (w - b) = (t • w + (1 - t) • b) - b := by module
  rw [h, sub_self] at h'
  exact hbw (sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_left ht.1.ne'))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- **Non-isolated points are carried along PL homeomorphisms.** -/
theorem PLEquiv.acc_image {X : Set E} {Y : Set F} (e : PLEquiv X Y) {f : E → F}
    (hfe : ∀ x : X, f x = e.toHomeomorph x) {x : E} (hx : x ∈ X)
    (hacc : ∀ U ∈ 𝓝[X] x, ∃ z ∈ U, z ≠ x) : ∀ U ∈ 𝓝[Y] (f x), ∃ z ∈ U, z ≠ f x := by
  obtain ⟨-, g, -, -, -, hge⟩ := e.exists_maps
  intro U hU
  have hfx : f x ∈ Y := by rw [hfe ⟨x, hx⟩]; exact (e.toHomeomorph ⟨x, hx⟩).2
  have hgf : g (f x) = x := by
    have := hge ⟨f x, hfx⟩
    simp only at this
    rw [this]
    have h1 : (⟨f x, hfx⟩ : Y) = e.toHomeomorph ⟨x, hx⟩ := Subtype.ext (hfe ⟨x, hx⟩)
    rw [h1, Homeomorph.symm_apply_apply]
  have hS : g '' (U ∩ Y) ∈ 𝓝[X] x := by
    have := e.symm.image_mem_nhdsWithin (f := g) (fun y => hge y) inter_subset_right hfx
      (Filter.inter_mem hU self_mem_nhdsWithin)
    rwa [hgf] at this
  obtain ⟨z, ⟨w, hw, rfl⟩, hzx⟩ := hacc _ hS
  exact ⟨w, hw.1, fun hwx => hzx (by rw [hwx, hgf])⟩

variable [DecidableEq E]

omit [FiniteDimensional ℝ E] in
/-- The space of a cone complex is the cone on the space. -/
theorem space_cone_eq {K : SimplicialComplex ℝ E} {u : E} (h : K.IsConeApex u) :
    (K.cone u h).space = insert u (coneSet u K.space) := by
  rw [SimplicialComplex.space_cone, coneSet_eq_convexJoin]

omit [FiniteDimensional ℝ E] in
/-- **The link of a base vertex in a cone complex is the cone on its link.** -/
theorem space_faceLink_cone {K : SimplicialComplex ℝ E} {u b : E} (h : K.IsConeApex u)
    (h' : (faceLink K {b}).IsConeApex u) (hb : b ∈ K.vertices) :
    (faceLink (K.cone u h) {b}).space = insert u (coneSet u (faceLink K {b}).space) := by
  have hbu : b ≠ u := fun hbu => h.notMem_space (hbu ▸ K.vertices_subset_space hb)
  have herase : ∀ ρ : Finset E, (ρ ∪ {b}).erase u = ρ.erase u ∪ {b} := fun ρ => by
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (s := {b}) (by simpa using hbu.symm)]
  have hfaces : ∀ ρ, ρ ∈ (faceLink (K.cone u h) {b}).faces ↔
      ρ ∈ ((faceLink K {b}).cone u h').faces := by
    intro ρ
    simp only [mem_faceLink_faces, SimplicialComplex.mem_cone_faces, herase,
      Finset.disjoint_singleton_right]
    constructor
    · rintro ⟨⟨hne, h1⟩, hbρ, -, h3⟩
      refine ⟨hne, h1.imp id fun h1 => ⟨h1, fun hb' => hbρ (Finset.mem_of_mem_erase hb'), ?_⟩⟩
      exact h3.resolve_left (Finset.nonempty_iff_ne_empty.1 (by simp))
    · rintro ⟨hne, h1 | ⟨h1, h2, h3⟩⟩
      · have hρ : ρ = {u} := by
          obtain ⟨w, hw⟩ := hne
          have hsub : ρ ⊆ {u} := fun z hz => by
            by_contra hzu
            have : z ∈ ρ.erase u := Finset.mem_erase.2 ⟨by simpa using hzu, hz⟩
            rw [h1] at this
            simp at this
          exact Finset.Subset.antisymm hsub (by
            have := hsub hw
            rw [Finset.mem_singleton] at this
            simpa [this] using hw)
        subst hρ
        refine ⟨⟨hne, .inl h1⟩, by simpa using hbu, by simp, .inr ?_⟩
        rw [h1, Finset.empty_union]
        exact hb
      · refine ⟨⟨hne, .inr h1⟩, fun hbρ => h2 (Finset.mem_erase.2 ⟨hbu, hbρ⟩), by simp, .inr h3⟩
  rw [← space_cone_eq h']
  ext x
  simp only [SimplicialComplex.mem_space_iff, hfaces]

omit [FiniteDimensional ℝ E] in
/-- **Fullness passes to the cone complex.** -/
theorem IsFullIn.cone {J K : SimplicialComplex ℝ E} (hJK : IsFullIn J K) {u : E}
    (h : K.IsConeApex u) : IsFullIn J (K.cone u h) := by
  refine ⟨hJK.1.trans (SimplicialComplex.le_cone (h := h)), fun σ hσ y hy hyJ => ?_⟩
  have hyK : y ∈ K.space := SimplicialComplex.space_mono hJK.1 hyJ
  obtain ⟨hσ', hy'⟩ := SimplicialComplex.erase_mem_faces_of_mem_convexHull h hσ hy hyK
  obtain ⟨τ, hτJ, hτσ, hyτ, hτ⟩ := hJK.2 _ hσ' y hy' hyJ
  refine ⟨τ, hτJ, hτσ.trans (Finset.erase_subset _ _), hyτ, fun w hw hwJ => hτ w ?_ hwJ⟩
  have hwu : w ≠ u := fun hwu => h.notMem_space (hwu ▸ SimplicialComplex.space_mono hJK.1 hwJ)
  exact Finset.mem_erase.2 ⟨hwu, hw⟩

omit [FiniteDimensional ℝ F] in
/-- **Full triangulations with a prescribed vertex on which a PL map is affine.** For compact
polyhedra `D ⊆ B`, `x ∈ D` and `f` PL on `B`, there are triangulations `K` of `B` and `J` of `D`,
with `J` full in `K`, `x` a vertex of `K` and `f` affine on every simplex of `K`. -/
theorem exists_triangulation_full_affine {B D : Set E} (hB : IsCompactPolyhedron B)
    (hD : IsCompactPolyhedron D) (hDB : D ⊆ B) {x : E} (hx : x ∈ D) {f : E → F}
    (hf : TauCeti.IsPLOn f B) :
    ∃ K J : SimplicialComplex ℝ E, Triangulates K B ∧ Triangulates J D ∧ IsFullIn J K ∧
      x ∈ K.vertices ∧ ∀ s ∈ K.faces, ∃ A : E →ᴬ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E)) := by
  classical
  have hBc := hB.isCompact
  obtain ⟨SB, hSBf, hSB, rfl⟩ := isCompactPolyhedron_iff_cells.1 hB
  obtain ⟨SD, hSDf, hSD, rfl⟩ := isCompactPolyhedron_iff_cells.1 hD
  have : Finite SB := hSBf.to_subtype
  have : Finite SD := hSDf.to_subtype
  have hxcell : TauCeti.IsConvexPolyhedron ({x} : Set E) := by
    have : Subsingleton (((({x} : Finset E)) : Set E)) := by
      rw [Finset.coe_singleton]; exact Set.subsingleton_singleton.coe_sort
    have := (isCell_convexHull (s := ({x} : Finset E))
      (affineIndependent_of_subsingleton ℝ _)).1
    rwa [Finset.coe_singleton, convexHull_singleton] at this
  have hDc : ∀ j : Option SD,
      TauCeti.IsConvexPolyhedron (Option.elim j {x} fun C => (C : Set E)) := by
    intro j
    cases j with
    | none => exact hxcell
    | some C => exact (hSD C C.2).1
  have hf' : ∀ _ : Unit, TauCeti.IsPiecewiseAffineOn f (⋃ C : SB, (C : Set E)) := fun _ => by
    rw [← sUnion_eq_iUnion]
    exact hf.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hBc
  obtain ⟨K', hK', -, hDj, haffK'⟩ := exists_triangulation_cells (C := fun C : SB => (C : Set E))
    (fun C => hSB C C.2) hDc (M := Unit) (F := F) (f := fun _ => f) hf'
  rw [← sUnion_eq_iUnion] at hK'
  set J' := subcomplexIn K' (⋃₀ SD)
  have hJ' : J'.space = ⋃₀ SD := by
    refine space_subcomplexIn_eq fun z hz => ?_
    obtain ⟨C, hC, hzC⟩ := hz
    obtain ⟨s, hs, hzs⟩ := exists_mem_intrinsicInterior (hK'.2 ▸ hDB ⟨C, hC, hzC⟩)
    exact ⟨s, hs, intrinsicInterior_subset hzs,
      (hDj s hs (some ⟨C, hC⟩) ⟨z, hzs, hzC⟩).trans (subset_sUnion_of_mem hC)⟩
  have hJ'K' : J' ≤ K' := subcomplexIn_le K' _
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
  set Fs := hK'.1.toFinset
  have hFs : ∀ s, s ∈ Fs ↔ s ∈ K'.faces := fun s => hK'.1.mem_toFinset
  set b : Finset E → E := fun s => s.centroid ℝ id
  have hb : ∀ s ∈ K'.faces, b s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) :=
    fun s hs => centroid_mem_intrinsicInterior hs
  set Kd := derived hFs hb
  have hKd : Kd.IsSubdivision K' := isSubdivision_derived hFs hb
  set Jd := subcomplexIn Kd (⋃₀ SD)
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
    ⟨finite_faces_subcomplexIn (finite_faces_derived hFs hb) _, hJd⟩,
    ⟨subcomplexIn_le Kd _, ?_⟩, ?_, ?_⟩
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
  · rintro σ ⟨c, hc, rfl⟩
    obtain ⟨t, ht, htop⟩ := hc.exists_top
    obtain ⟨A, hA⟩ := haffK' t ((hFs t).1 (hc.2.1 ht)) ()
    exact ⟨A, hA.mono (convexHull_image_subset_top hFs hb hc htop)⟩

/-- **Cone neighbourhoods along a PL homeomorphism affine on the simplices.** If `e : X ≅ Y` is
given by `f`, affine on the simplices of a triangulation `K` of `X`, then the image of the link of
a vertex `b` is the base of a cone neighbourhood of `f b` in `Y`, and `f` carries subcones from `b`
onto subcones from `f b`. -/
theorem isConeNbhd_image_faceLink {X : Set E} {Y : Set F} (e : PLEquiv X Y) {f : E → F}
    (hfe : ∀ x : X, f x = e.toHomeomorph x) (hf : TauCeti.IsPLOn f X)
    {K : SimplicialComplex ℝ E} (hK : Triangulates K X)
    (haff : ∀ s ∈ K.faces, ∃ A : E →ᴬ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E)))
    {b : E} (hb : b ∈ K.vertices) (hne : (faceLink K {b}).space.Nonempty) :
    IsConeNbhd Y (f b) (f '' (faceLink K {b}).space) ∧
      ∀ L' ⊆ (faceLink K {b}).space, f '' coneSet b L' = coneSet (f b) (f '' L') := by
  set L := (faceLink K {b}).space
  have hN := isConeNbhd_faceLink hK.1 hb hne
  rw [hK.2] at hN
  obtain ⟨hLp, hbL, hiL, hStX, hStN⟩ := hN
  have hLX : L ⊆ X := fun y hy => hStX ⟨y, hy, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hbX : b ∈ X := hK.2 ▸ K.vertices_subset_space hb
  have hinj : InjOn f X := fun x hx y hy hxy => by
    rw [hfe ⟨x, hx⟩, hfe ⟨y, hy⟩] at hxy
    exact congrArg Subtype.val (e.toHomeomorph.injective (Subtype.ext hxy))
  have hfY : ∀ x ∈ X, f x ∈ Y := fun x hx => by rw [hfe ⟨x, hx⟩]; exact Subtype.coe_prop _
  have hcombo : ∀ y ∈ L, ∀ t ∈ Icc (0 : ℝ) 1,
      f (t • y + (1 - t) • b) = t • f y + (1 - t) • f b := by
    intro y hy t ht
    obtain ⟨τ, hτ, hyτ⟩ := SimplicialComplex.mem_space_iff.1 hy
    obtain ⟨A, hA⟩ := haff _ (IsFullIn.insert_mem_faces hτ)
    exact eq_combo_of_eqOn (convex_convexHull ℝ _) hA
      (convexHull_mono (by simp [Set.subset_insert]) hyτ) (subset_convexHull ℝ _ (by simp)) ht
  have himg : ∀ L' ⊆ L, f '' coneSet b L' = coneSet (f b) (f '' L') := by
    intro L' hL'
    ext w
    constructor
    · rintro ⟨_, ⟨y, hy, t, ht, rfl⟩, rfl⟩
      exact ⟨f y, ⟨y, hy, rfl⟩, t, ht, hcombo y (hL' hy) t ht⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, t, ht, rfl⟩
      exact ⟨_, ⟨y, hy, t, ht, rfl⟩, hcombo y (hL' hy) t ht⟩
  refine ⟨⟨(PLEquiv.ofInjOn' hLp (hf.mono hLX) (hinj.mono hLX) rfl).isCompactPolyhedron hLp,
    ?_, ?_, ?_, ?_⟩, himg⟩
  · rintro ⟨y, hy, hyb⟩
    have hyb' := hinj (hLX hy) hbX hyb
    rw [hyb'] at hy
    exact hbL hy
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ t ht t' ht' heq
    rw [← hcombo y hy t ht, ← hcombo y' hy' t' ht'] at heq
    rcases hiL y hy y' hy' t ht t' ht' (hinj (hStX ⟨y, hy, t, ht, rfl⟩)
      (hStX ⟨y', hy', t', ht', rfl⟩) heq) with h | ⟨h1, rfl⟩
    · exact .inl h
    · exact .inr ⟨h1, rfl⟩
  · rw [← himg L subset_rfl]
    rintro _ ⟨x, hx, rfl⟩
    exact hfY x (hStX hx)
  · rw [← himg L subset_rfl]
    exact e.image_mem_nhdsWithin hfe hStX hbX hStN

end General

/-! ### Dimension of the link -/

section Link

variable {s : ℕ} {T : SimplicialComplex ℝ (Fin s → ℝ)} {v : Fin s → ℝ}

/-- A simplex covered by finitely many affine subspaces of dimension `≤ k` has at most `k + 1`
vertices. -/
theorem card_le_of_dimLE_convexHull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {σ : Finset E} (hσ : AffineIndependent ℝ ((↑) : σ → E))
    (hne : σ.Nonempty) {k : ℤ} (hd : DimLE (convexHull ℝ (σ : Set E)) k) :
    (σ.card : ℤ) - 1 ≤ k := by
  have hne' : (convexHull ℝ (σ : Set E)).Nonempty := (Finset.coe_nonempty.2 hne).convexHull
  have hball := isPLBall_of_isCell (isCell_convexHull hσ) hne'
  have hfr : Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (σ : Set E))) + 1 = σ.card := by
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    have := hσ.finrank_vectorSpan (n := σ.card - 1) (by
      rw [Fintype.card_coe]; have := hne.card_pos; omega)
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem] at this
    rw [this]
    have := hne.card_pos
    omega
  obtain ⟨y, hy⟩ := hne'
  by_contra hlt
  push Not at hlt
  refine MW.PushOffK.not_dimLE_of_isPLBall hball hy (hd.mono subset_rfl ?_)
  omega

/-- **The link of a full subcomplex has one dimension less.** -/
theorem dimLE_inter_faceLink {C : Set (Fin s → ℝ)} (hC : IsFullSub C T) (hTf : T.faces.Finite)
    (hvC : v ∈ C) {m : ℤ} (hd : DimLE C m) :
    DimLE (C ∩ (faceLink T {v}).space) (m - 1) := by
  classical
  obtain ⟨J, hJ, hJT⟩ := hC
  have hvJ : v ∈ J.space := hJ.2 ▸ hvC
  have heq : C ∩ (faceLink T {v}).space = ⋃ τ ∈ (faceLink J {v}).faces,
      convexHull ℝ (τ : Set (Fin s → ℝ)) := by
    rw [inter_comm, ← hJ.2, ← hJT.space_faceLink hvJ]
    rfl
  rw [heq]
  refine DimLE.biUnion (hTf.subset fun t ht => hJT.1 (mem_faceLink_faces.1 ht).1) fun τ hτ => ?_
  have hτJ : insert v τ ∈ J.faces := IsFullIn.insert_mem_faces hτ
  have hvτ : v ∉ τ := Finset.disjoint_singleton_right.1 (mem_faceLink_faces.1 hτ).2.1
  have hsub : convexHull ℝ ((insert v τ : Finset _) : Set (Fin s → ℝ)) ⊆ C :=
    hJ.2 ▸ J.convexHull_subset_space hτJ
  obtain ⟨n, P, hcov, hP⟩ := hd
  have hcard := card_le_of_dimLE_convexHull (J.indep hτJ) (Finset.insert_nonempty _ _)
    ⟨n, P, hsub.trans hcov, hP⟩
  rw [Finset.card_insert_of_notMem hvτ] at hcard
  refine dimLE_of_subset (P := affineSpan ℝ (τ : Set (Fin s → ℝ)))
    (convexHull_subset_affineSpan _) ?_
  rw [direction_affineSpan]
  have hτne := J.nonempty_of_mem_faces (mem_faceLink_faces.1 hτ).1
  have := (J.indep (mem_faceLink_faces.1 hτ).1).finrank_vectorSpan (n := τ.card - 1) (by
    rw [Fintype.card_coe]; have := hτne.card_pos; omega)
  rw [Subtype.range_coe_subtype, Finset.setOfPred_mem] at this
  rw [this]
  have := hτne.card_pos
  push_cast [Nat.cast_sub (by omega : 1 ≤ τ.card)] at hcard ⊢
  linarith

end Link

end TopComb
