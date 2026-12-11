module

public import TopComb.Unknot.CollarPush
public import TopComb.Unknot.ConeBoundary
public import TopComb.Unknot.LinkPair
public import TopComb.Unknot.LinkBoundary
public import TopComb.PLMfd.SphereNotBall

@[expose] public section

/-!
# A ball in a manifold: its boundary, and the link structure of its complement

Let `B` be a PL `(m+1)`-ball in a PL `(m+1)`-manifold `M`, off the boundary of `M`, and
`C = cl(M − B)`.

## Main results

* `TopComb.UKCollar.mem_nhdsWithin_of_not_mem_plBoundary` (invariance of domain): `B` is a
  neighbourhood in `M` of every point of `B − ∂B`.
* `TopComb.UKCollar.inter_closure_sdiff_eq`: `B ∩ C = ∂B`.
* `TopComb.UKCollar.exists_triangulation_full_family`: a triangulation of a compact polyhedron in
  which finitely many given subpolyhedra are full subcomplexes.
* `TopComb.UKCollar.coneSet_mem_nhdsWithin_of_lt`: the closed star of a vertex is a neighbourhood
  of every point of its open star.
* `TopComb.UKCollar.ballLink_structure`: at a vertex `u` of `∂B`, in a triangulation with `B`,
  `C`, `∂B` full, the complement meets the star in a cone: `C ∩ st(u) = u * D` with
  `D = cl(lk(u) − B)` a PL `m`-ball, `∂D = lk(u) ∩ ∂B`. This uses `BallComplementStmt` in
  dimension `m`, on the link sphere.
-/

noncomputable section

open Set Topology TauCeti Geometry TopComb

namespace TopComb

/-- `BallComplementStmt` in dimension `q`. -/
def BallComplementIn (q : ℕ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S B : Set E), IsPLSphere q S → IsPLBallE q B → B ⊆ S →
      IsPLBallE q (closure (S \ B)) ∧ plBoundary q (closure (S \ B)) = plBoundary q B ∧
        closure (S \ B) ∩ B = plBoundary q B

theorem ballComplementStmt_iff : BallComplementStmt ↔ ∀ q, BallComplementIn q :=
  ⟨fun h q E _ _ _ S B => h q E S B, fun h q E _ _ _ S B => h q E S B⟩

namespace UKCollar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Ambient formulas for a PL homeomorphism, without subtypes. -/
theorem exists_maps' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {X : Set E} {Y : Set F}
    (e : PLEquiv X Y) : ∃ f : E → F, ∃ g : F → E, TauCeti.IsPLOn f X ∧ TauCeti.IsPLOn g Y ∧ MapsTo f X Y ∧
      MapsTo g Y X ∧ (∀ x ∈ X, g (f x) = x) ∧ (∀ y ∈ Y, f (g y) = y) ∧
      (∀ x (hx : x ∈ X), f x = e.toHomeomorph ⟨x, hx⟩) ∧
      ∀ y (hy : y ∈ Y), g y = e.toHomeomorph.symm ⟨y, hy⟩ := by
  obtain ⟨f, g, hf, hg, hfe, hge⟩ := e.exists_maps
  have hfX : MapsTo f X Y := fun x hx => by rw [hfe ⟨x, hx⟩]; exact Subtype.coe_prop _
  have hgY : MapsTo g Y X := fun y hy => by rw [hge ⟨y, hy⟩]; exact Subtype.coe_prop _
  refine ⟨f, g, hf, hg, hfX, hgY, fun x hx => ?_, fun y hy => ?_, fun x hx => hfe ⟨x, hx⟩,
    fun y hy => hge ⟨y, hy⟩⟩
  · rw [hge ⟨f x, hfX hx⟩]
    have : (⟨f x, hfX hx⟩ : Y) = e.toHomeomorph ⟨x, hx⟩ := Subtype.ext (hfe ⟨x, hx⟩)
    rw [this, Homeomorph.symm_apply_apply]
  · rw [hfe ⟨g y, hgY hy⟩]
    have : (⟨g y, hgY hy⟩ : X) = e.toHomeomorph.symm ⟨y, hy⟩ := Subtype.ext (hge ⟨y, hy⟩)
    rw [this, Homeomorph.apply_symm_apply]

omit [FiniteDimensional ℝ E] in
theorem isPLBall_nonempty {n : ℕ} {B : Set E} (hB : IsPLBallE n B) : B.Nonempty := by
  obtain ⟨e⟩ := hB
  have h0 : (0 : Fin n → ℝ) ∈ unitCube n := ⟨le_rfl, fun _ => zero_le_one⟩
  exact ⟨_, (e.toHomeomorph ⟨0, h0⟩).2⟩

/-! ### Points of a ball in a manifold -/

omit [FiniteDimensional ℝ E] in
/-- **Invariance of domain for a ball in a manifold.** A PL `n`-ball `B ⊆ M` in a PL
`n`-manifold is a neighbourhood in `M` of each of its points off `∂B`. -/
theorem mem_nhdsWithin_of_not_mem_plBoundary {m : ℕ} {M B : Set E}
    (hM : IsPLManifold (m + 1) M) (hB : IsPLBallE (m + 1) B) (hBM : B ⊆ M) {x : E} (hxB : x ∈ B)
    (hx : x ∉ plBoundary (m + 1) B) : B ∈ 𝓝[M] x := by
  obtain ⟨e⟩ := hB
  obtain ⟨fe, ge, hfe, hge, hfeI, hgeB, hgf, hfg, hfee, hgee⟩ := exists_maps' e
  obtain ⟨B', hB'M, ⟨e'⟩, hB'x⟩ := hM.2 x (hBM hxB)
  obtain ⟨fe', ge', hfe', hge', hfeI', hgeB', hgf', hfg', hfee', -⟩ := exists_maps' e'
  have hxB' : x ∈ B' := mem_of_mem_nhdsWithin (hBM hxB) hB'x
  have hIc : IsClosed (unitCube (m + 1)) := (isCompact_unitCube (m + 1)).isClosed
  -- the chart point of `x` in `B` is an interior point of the cube
  have hzI := hgeB hxB
  have hzint : ge x ∈ interior (unitCube (m + 1)) := by
    by_contra hni
    refine hx ?_
    rw [e.plBoundary_eq]
    refine ⟨⟨ge x, hzI⟩, ⟨subset_closure hzI, hni⟩, ?_⟩
    rw [← hfee _ hzI, hfg x hxB]
  -- `B ∩ B'` pulls back to a neighbourhood of `ge x`
  have hBB' : B ∩ B' ∈ 𝓝[B] x :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_mono x hBM hB'x)
  have hpre : ge '' (B ∩ B') ∈ 𝓝[unitCube (m + 1)] (ge x) := by
    exact e.symm.image_mem_nhdsWithin (f := ge) (fun y => hgee y y.2) inter_subset_left hxB hBB'
  have hpre' : ge '' (B ∩ B') ∈ 𝓝 (ge x) := by
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hzint)]
    exact hpre
  obtain ⟨U, hUsub, hUo, hzU⟩ := mem_nhds_iff.1 (Filter.inter_mem hpre'
    (mem_interior_iff_mem_nhds.1 hzint))
  -- `fe` maps `U` into `B ∩ B'`
  have hUI : U ⊆ unitCube (m + 1) := fun w hw => (hUsub hw).2
  have hfeU : ∀ w ∈ U, fe w ∈ B ∩ B' := fun w hw => by
    obtain ⟨v, hv, hvw⟩ := (hUsub hw).1
    rw [← hvw, hfg v hv.1]; exact hv
  -- invariance of domain for `ge' ∘ fe` on `U`
  have hfc : ContinuousOn (ge' ∘ fe) U :=
    (hge'.continuousOn.mono subset_rfl).comp (hfe.continuousOn.mono hUI) fun w hw => (hfeU w hw).2
  have hfinj : InjOn (ge' ∘ fe) U := by
    intro w₁ h₁ w₂ h₂ he
    have h1 := congrArg fe' he
    simp only [Function.comp_apply, hfg' _ (hfeU w₁ h₁).2, hfg' _ (hfeU w₂ h₂).2] at h1
    rw [← hgf w₁ (hUI h₁), ← hgf w₂ (hUI h₂), h1]
  have hopen : IsOpen ((ge' ∘ fe) '' U) :=
    hUo.image_of_continuousOn_of_injOn (E := Fin (m + 1) → ℝ) (F := Fin (m + 1) → ℝ) hfc hfinj rfl
  have hz'f : ge' x ∈ (ge' ∘ fe) '' U :=
    ⟨ge x, hzU, by simp only [Function.comp_apply, hfg x hxB]⟩
  have hfUI : (ge' ∘ fe) '' U ⊆ unitCube (m + 1) := by
    rintro _ ⟨w, hw, rfl⟩; exact hgeB' (hfeU w hw).2
  -- push forward to `B'`
  have himg : fe' '' ((ge' ∘ fe) '' U) ∈ 𝓝[B'] x := by
    have := e'.image_mem_nhdsWithin (f := fe') (fun z => hfee' z z.2) hfUI (hgeB' hxB')
      (mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hz'f))
    rwa [hfg' x hxB'] at this
  have hsub : fe' '' ((ge' ∘ fe) '' U) ⊆ B := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    simp only [Function.comp_apply, hfg' _ (hfeU w hw).2]
    exact (hfeU w hw).1
  exact Filter.mem_of_superset (nhdsWithin_le_of_mem hB'x himg) hsub

/-! ### Full triangulations of several subpolyhedra -/

omit [FiniteDimensional ℝ E] in
/-- **One derived subdivision makes a subcomplex full.** For `J' ≤ K'` (finite), the derived
subdivision `K'′` triangulates `|K'|` and its simplices in `|J'|` form a full subcomplex. -/
theorem exists_derived_full [DecidableEq E] {K' : SimplicialComplex ℝ E} (hK' : K'.faces.Finite)
    {ι : Type*} {J' : ι → SimplicialComplex ℝ E} (hJ'K' : ∀ i, J' i ≤ K') :
    ∃ Kd : SimplicialComplex ℝ E, Triangulates Kd K'.space ∧
      ∀ i, Triangulates (subcomplexIn Kd (J' i).space) (J' i).space ∧
        IsFullIn (subcomplexIn Kd (J' i).space) Kd := by
  classical
  set Fs := hK'.toFinset
  have hFs : ∀ s, s ∈ Fs ↔ s ∈ K'.faces := fun s => hK'.mem_toFinset
  set b : Finset E → E := fun s => s.centroid ℝ id
  have hb : ∀ s ∈ K'.faces, b s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) :=
    fun s hs => centroid_mem_intrinsicInterior hs
  set Kd := derived hFs hb
  have hKd : Kd.IsSubdivision K' := isSubdivision_derived hFs hb
  refine ⟨Kd, ⟨finite_faces_derived hFs hb, hKd.space_eq⟩, fun i => ?_⟩
  set Jd := subcomplexIn Kd (J' i).space
  have hpart : ∀ c, IsChainIn Fs c → ∀ y ∈ convexHull ℝ ((c.image b : Finset E) : Set E),
      y ∈ (J' i).space → (c.filter fun s => s ∈ (J' i).faces).image b ∈ Jd.faces ∧
        y ∈ convexHull ℝ (((c.filter fun s => s ∈ (J' i).faces).image b : Finset E) : Set E) := by
    intro c hc y hy hyD
    have hy' := derived_full hFs hb (hJ'K' i) hc hy hyD
    have hne : (c.filter fun s => s ∈ (J' i).faces).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hy'
    obtain ⟨t, ht, htop⟩ := (hc.mono (Finset.filter_subset _ _) hne).exists_top
    refine ⟨⟨image_mem_derived_faces hFs hb (hc.mono (Finset.filter_subset _ _) hne), ?_⟩, hy'⟩
    exact (convexHull_image_subset_top hFs hb (hc.mono (Finset.filter_subset _ _) hne) htop).trans
      ((J' i).convexHull_subset_space (Finset.mem_filter.1 ht).2)
  have hJd : Jd.space = (J' i).space := by
    refine space_subcomplexIn_eq fun z hz => ?_
    have hzK : z ∈ Kd.space := by
      rw [hKd.space_eq]; exact SimplicialComplex.space_mono (hJ'K' i) hz
    obtain ⟨σ, ⟨c, hc, rfl⟩, hzσ⟩ := SimplicialComplex.mem_space_iff.1 hzK
    obtain ⟨h1, h2⟩ := hpart c hc z hzσ hz
    exact ⟨_, h1.1, h2, h1.2⟩
  refine ⟨⟨finite_faces_subcomplexIn (finite_faces_derived hFs hb) _, hJd⟩,
    ⟨subcomplexIn_le Kd _, ?_⟩⟩
  rintro σ ⟨c, hc, rfl⟩ y hy hyJ
  obtain ⟨h1, h2⟩ := hpart c hc y hy (hJd ▸ hyJ)
  refine ⟨_, h1, Finset.image_subset_image (Finset.filter_subset _ _), h2, fun v hv hvJ => ?_⟩
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hv
  have hsK : s ∈ K'.faces := (hFs s).1 (hc.2.1 hs)
  have : b s ∈ (J' i).space := hJd ▸ hvJ
  exact Finset.mem_image_of_mem b (Finset.mem_filter.2 ⟨hs,
    (derivedPoint_mem_space_iff hb (hJ'K' i) hsK).1 this⟩)

/-- **Full triangulations of a family.** A compact polyhedron `M` has a triangulation in which
each of finitely many compact subpolyhedra `D i` is the space of a full subcomplex. -/
theorem exists_triangulation_full_family {M : Set E} (hM : IsCompactPolyhedron M) {ι : Type*}
    [Finite ι] {D : ι → Set E} (hD : ∀ i, IsCompactPolyhedron (D i)) (hDM : ∀ i, D i ⊆ M) :
    ∃ K : SimplicialComplex ℝ E, Triangulates K M ∧ ∀ i, ∃ J : SimplicialComplex ℝ E,
      Triangulates J (D i) ∧ IsFullIn J K := by
  classical
  obtain ⟨K', hK', hsub, -⟩ := hM.exists_triangulation (ι := ι) (Y := D) hD hDM (M := Empty)
    (F := ℝ) (f := Empty.elim) (fun m => m.elim)
  obtain ⟨Kd, hKd, hJ⟩ := exists_derived_full hK'.1 (J' := fun i => subcomplexIn K' (D i))
    fun i => subcomplexIn_le K' _
  refine ⟨Kd, hK'.2 ▸ hKd, fun i => ?_⟩
  have h1 := (hJ i).1
  have h2 := (hJ i).2
  rw [(hsub i).2] at h1 h2
  exact ⟨_, h1, h2⟩

/-! ### The open star is open -/

omit [FiniteDimensional ℝ E] in
/-- **The closed star of a vertex is a neighbourhood of every point of the open star**, the
points `t y + (1 - t) v` of the cone with `t < 1`. -/
theorem coneSet_mem_nhdsWithin_of_lt [DecidableEq E] {K : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) {v : E} (hv : v ∈ K.vertices) (hne : (faceLink K {v}).space.Nonempty)
    {y : E} (hy : y ∈ (faceLink K {v}).space) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    coneSet v (faceLink K {v}).space ∈ 𝓝[K.space] (t • y + (1 - t) • v) := by
  rw [← space_faceStar_singleton hv hne]
  set O := ⋃ ρ ∈ {ρ | ρ ∈ K.faces ∧ v ∉ ρ}, convexHull ℝ (ρ : Set E)
  have hO : IsClosed O := by
    refine Set.Finite.isClosed_biUnion (hK.subset fun ρ (hρ : ρ ∈ K.faces ∧ _) => hρ.1)
      fun ρ _ => ?_
    exact (ρ.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hwO : t • y + (1 - t) • v ∉ O := fun h => by
    obtain ⟨ρ, ⟨hρ, hvρ⟩, hwρ⟩ := mem_iUnion₂.1 h
    obtain ⟨τ, ⟨hτK, hdτ, hτv⟩, hyτ⟩ := SimplicialComplex.mem_space_iff.1 hy
    rw [Finset.union_singleton] at hτv
    have hvτ : v ∉ τ := Finset.disjoint_singleton_right.1 hdτ
    have hw : t • y + (1 - t) • v ∈ convexHull ℝ ((insert v τ : Finset E) : Set E) :=
      convex_convexHull ℝ _ (convexHull_mono (by simp [Set.subset_insert]) hyτ)
        (subset_convexHull ℝ _ (by simp)) ht0 (by linarith) (by ring)
    have hwμ := K.inter_subset_convexHull hρ hτv ⟨hwρ, hw⟩
    have hsub : ρ ∩ insert v τ ⊆ τ := fun a ha => by
      rcases Finset.mem_insert.1 (Finset.mem_inter.1 ha).2 with rfl | h
      · exact absurd (Finset.mem_inter.1 ha).1 hvρ
      · exact h
    have hz : t • y + (1 - t) • v ∈ affineSpan ℝ (τ : Set E) :=
      convexHull_subset_affineSpan _ (convexHull_mono (by exact_mod_cast hsub) hwμ)
    have := cone_coord_unique (notMem_affineSpan_of_insert_mem hτv hvτ)
      (convexHull_subset_affineSpan _ hyτ) hz (t := t) (a := 1)
      (by rw [one_smul, sub_self, zero_smul, add_zero])
    linarith [this.1]
  refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (hO.isOpen_compl.mem_nhds hwO))
    fun x ⟨hxK, hxO⟩ => ?_
  obtain ⟨ρ, hρ, hxρ⟩ := SimplicialComplex.mem_space_iff.1 hxK
  by_cases hvρ : v ∈ ρ
  · refine SimplicialComplex.mem_space_iff.2 ⟨ρ, ⟨hρ, ?_⟩, hxρ⟩
    rwa [Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hvρ)]
  · exact absurd (mem_iUnion₂.2 ⟨ρ, ⟨hρ, hvρ⟩, hxρ⟩) hxO

/-! ### The boundary of a ball in a manifold -/

/-- **The boundary of `B` lies in the closure of `M − B`**, for `∂B` off `∂M`. -/
theorem plBoundary_subset_closure_sdiff {m : ℕ} {M B : Set E} (hM : IsPLManifold (m + 1) M)
    (hB : IsPLBallE (m + 1) B) (hBM : B ⊆ M) {x : E} (hx : x ∈ plBoundary (m + 1) B)
    (hxM : x ∉ plManifoldBoundary m M) : x ∈ closure (M \ B) := by
  classical
  have hxB : x ∈ B := plBoundary_subset _ _ hx
  have hBpoly : IsCompactPolyhedron B := hB.isPLManifold.1
  obtain ⟨K, J, hK, hJ, hJK, hxK⟩ := exists_triangulation_full hM.1 hBpoly hBM hxB
  have hxJ : x ∈ J.space := hJ.2 ▸ hxB
  have hxJv := hJK.mem_vertices hxK hxJ
  have hΛ := hM.isPLSphere_vertexLink_of_notMem hK hxK hxM
  have hΛB : IsPLBallE m (faceLink J {x}).space := by
    rw [hB.isPLManifold.isPLBall_vertexLink_iff hJ hxJv, hB.plManifoldBoundary_eq]; exact hx
  rw [hJK.space_faceLink hxJ, hJ.2] at hΛB
  obtain ⟨y, hyΛ, hyB⟩ : ∃ y ∈ (faceLink K {x}).space, y ∉ B := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    have : (faceLink K {x}).space ∩ B = (faceLink K {x}).space := inter_eq_left.2 h
    rw [this] at hΛB
    exact hΛ.not_isPLBall hΛB
  have hcone : coneSet x (faceLink K {x}).space ∩ J.space =
      coneSet x ((faceLink K {x}).space ∩ J.space) := hJK.coneSet_inter hxJ (by
        rw [hJ.2]; exact isPLBall_nonempty hΛB)
  rw [hJ.2] at hcone
  have hne : (faceLink K {x}).space.Nonempty := ⟨y, hyΛ⟩
  have hstarM : coneSet x (faceLink K {x}).space ⊆ M := by
    rw [← space_faceStar_singleton hxK hne, ← hK.2]
    exact SimplicialComplex.space_mono (faceStar_le K _)
  have hlim : Filter.Tendsto (fun t : ℝ => t • y + (1 - t) • x) (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => t • y + (1 - t) • x) := by fun_prop
    have := hc.tendsto 0
    simp only [zero_smul, sub_zero, one_smul, zero_add] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have hw : t • y + (1 - t) • x ∈ coneSet x (faceLink K {x}).space :=
    ⟨y, hyΛ, t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
  refine ⟨hstarM hw, fun hwB => hyB ?_⟩
  have hw' : t • y + (1 - t) • x ∈ coneSet x ((faceLink K {x}).space ∩ B) := by
    rw [← hcone]; exact ⟨hw, hwB⟩
  obtain ⟨y', ⟨hy'Λ, hy'B⟩, t', ht', he⟩ := hw'
  rcases isConeInjective_faceLink y hyΛ y' hy'Λ t ⟨ht.1.le, ht.2.le⟩ t' ht' he with h | h
  · exact absurd h.1 ht.1.ne'
  · exact h.2 ▸ hy'B

/-- **`B ∩ cl(M − B) = ∂B`** for a PL ball `B` in a PL manifold `M`, off `∂M`. -/
theorem inter_closure_sdiff_eq {m : ℕ} {M B : Set E} (hM : IsPLManifold (m + 1) M)
    (hB : IsPLBallE (m + 1) B) (hBM : B ⊆ M) (hint : B ∩ plManifoldBoundary m M = ∅) :
    B ∩ closure (M \ B) = plBoundary (m + 1) B := by
  refine Subset.antisymm (fun x ⟨hxB, hxC⟩ => ?_) fun x hx =>
    ⟨plBoundary_subset _ _ hx, plBoundary_subset_closure_sdiff hM hB hBM hx
      fun h => (eq_empty_iff_forall_notMem.1 hint) x ⟨plBoundary_subset _ _ hx, h⟩⟩
  by_contra hx
  have hN := mem_nhdsWithin_of_not_mem_plBoundary hM hB hBM hxB hx
  obtain ⟨U, hUo, hxU, hUB⟩ := mem_nhdsWithin.1 hN
  obtain ⟨w, hwU, hwM, hwB⟩ := mem_closure_iff.1 hxC U hUo hxU
  exact hwB (hUB ⟨hwU, hwM⟩)

/-! ### Stars and links in full subcomplexes, including empty links -/

section FullStar

variable [DecidableEq E] {K J : SimplicialComplex ℝ E}

omit [FiniteDimensional ℝ E] in
/-- The closed star of a vertex is the cone on its link, with the apex added (this matters only
when the link is empty). -/
theorem faceStar_space_eq_insert {v : E} (hv : v ∈ K.vertices) :
    (faceStar K {v}).space = insert v (coneSet v (faceLink K {v}).space) := by
  rcases (faceLink K {v}).space.eq_empty_or_nonempty with h | h
  · rw [h]
    have hc : coneSet v (∅ : Set E) = ∅ := by
      ext z; simp [coneSet]
    rw [hc, insert_empty_eq]
    ext z
    constructor
    · intro hz
      obtain ⟨ρ, ⟨hρK, hρv⟩, hzρ⟩ := SimplicialComplex.mem_space_iff.1 hz
      rw [Finset.union_singleton] at hρv
      set ρ' := (insert v ρ).erase v
      rcases ρ'.eq_empty_or_nonempty with h0 | hne
      · have hsub : ρ ⊆ {v} := fun a ha => by
          by_contra hav
          have : a ∈ ρ' := Finset.mem_erase.2 ⟨fun h => hav (by rw [h]; simp),
            Finset.mem_insert_of_mem ha⟩
          rw [h0] at this; simp at this
        have hρ1 : ρ = {v} := Finset.Subset.antisymm hsub (by
          obtain ⟨a, ha⟩ := K.nonempty_of_mem_faces hρK
          have := hsub ha
          rw [Finset.mem_singleton] at this
          exact Finset.singleton_subset_iff.2 (this ▸ ha))
        rw [hρ1, Finset.coe_singleton, convexHull_singleton] at hzρ
        exact hzρ
      · exfalso
        have hlk : ρ' ∈ (faceLink K {v}).faces := by
          refine ⟨K.down_closed hρv (Finset.erase_subset _ _) hne,
            Finset.disjoint_singleton_right.2 (Finset.notMem_erase v _), ?_⟩
          rwa [Finset.union_singleton, Finset.insert_erase (Finset.mem_insert_self v ρ)]
        obtain ⟨a, ha⟩ := hne
        have : a ∈ (faceLink K {v}).space := SimplicialComplex.mem_space_iff.2 ⟨ρ', hlk,
          subset_convexHull ℝ _ (Finset.mem_coe.2 ha)⟩
        rw [h] at this; exact this
    · intro hz
      rw [mem_singleton_iff] at hz
      subst hz
      have hz1 : ({z} : Finset E) ∈ K.faces := SimplicialComplex.mem_vertices.1 hv
      refine SimplicialComplex.mem_space_iff.2 ⟨{z}, ⟨hz1, by simpa using hz1⟩, ?_⟩
      simp
  · rw [space_faceStar_singleton hv h]
    refine (insert_eq_of_mem ?_).symm
    obtain ⟨y, hy⟩ := h
    exact ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩

omit [FiniteDimensional ℝ E] in
/-- **A segment from the apex to the link stays in a full subcomplex.** -/
theorem segment_mem_of_full (hJK : IsFullIn J K) {x : E} (hxJ : x ∈ J.space) {y : E}
    (hy : y ∈ (faceLink K {x}).space) (hyJ : y ∈ J.space) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t • y + (1 - t) • x ∈ J.space := by
  obtain ⟨τ, hτ, hyτ⟩ := SimplicialComplex.mem_space_iff.1 hy
  have hσ := IsFullIn.insert_mem_faces hτ
  obtain ⟨ρ, hρJ, -, hyρ, hxρ⟩ := hJK.2 _ hσ y
    (convexHull_mono (by simp [Set.subset_insert]) hyτ) hyJ
  have hxρ' : x ∈ ρ := hxρ x (Finset.mem_insert_self x τ) hxJ
  exact SimplicialComplex.mem_space_iff.2 ⟨ρ, hρJ, convex_convexHull ℝ _ hyρ
    (subset_convexHull ℝ _ hxρ') ht.1 (sub_nonneg.2 ht.2) (by ring)⟩

omit [FiniteDimensional ℝ E] in
/-- **The cone on the link meets a full subcomplex in the cone on its trace** (with the apex added,
for an empty trace). -/
theorem coneSet_inter_eq_insert (hJK : IsFullIn J K) {x : E} (hxJ : x ∈ J.space)
    (hne : (faceLink K {x}).space.Nonempty) :
    coneSet x (faceLink K {x}).space ∩ J.space =
      insert x (coneSet x ((faceLink K {x}).space ∩ J.space)) := by
  rcases ((faceLink K {x}).space ∩ J.space).eq_empty_or_nonempty with h | h
  · rw [h]
    have hc : coneSet x (∅ : Set E) = ∅ := by ext z; simp [coneSet]
    rw [hc, insert_empty_eq]
    ext z
    constructor
    · rintro ⟨⟨y, hy, t, ht, rfl⟩, hzJ⟩
      obtain ⟨τ, hτ, hyτ⟩ := SimplicialComplex.mem_space_iff.1 hy
      have hσ := IsFullIn.insert_mem_faces hτ
      have hzσ : t • y + (1 - t) • x ∈ convexHull ℝ ((insert x τ : Finset E) : Set E) :=
        convex_convexHull ℝ _ (convexHull_mono (by simp [Set.subset_insert]) hyτ)
          (subset_convexHull ℝ _ (by simp)) ht.1 (sub_nonneg.2 ht.2) (by ring)
      obtain ⟨ρ, hρJ, hρσ, hzρ, hxρ⟩ := hJK.2 _ hσ _ hzσ hzJ
      have hxρ' : x ∈ ρ := hxρ x (Finset.mem_insert_self x τ) hxJ
      set ρ' := ρ.erase x
      have hins : insert x ρ' = ρ := Finset.insert_erase hxρ'
      rcases ρ'.eq_empty_or_nonempty with h0 | hρ'
      · rw [← hins, h0] at hzρ
        simpa using hzρ
      · exfalso
        have hρ'K : ρ' ∈ (faceLink K {x}).faces := by
          refine ⟨K.down_closed (hJK.1 hρJ) (Finset.erase_subset _ _) hρ',
            Finset.disjoint_singleton_right.2 (Finset.notMem_erase x ρ), ?_⟩
          rw [Finset.union_singleton, hins]
          exact hJK.1 hρJ
        have hρ'J : ρ' ∈ J.faces := J.down_closed hρJ (Finset.erase_subset _ _) hρ'
        obtain ⟨a, ha⟩ := hρ'
        have hmem : a ∈ (faceLink K {x}).space ∩ J.space :=
          ⟨SimplicialComplex.mem_space_iff.2 ⟨ρ', hρ'K, subset_convexHull ℝ _ ha⟩,
            SimplicialComplex.mem_space_iff.2 ⟨ρ', hρ'J, subset_convexHull ℝ _ ha⟩⟩
        rw [h] at hmem; exact hmem
    · rintro rfl
      obtain ⟨y, hy⟩ := hne
      exact ⟨⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩, hxJ⟩
  · rw [hJK.coneSet_inter hxJ h]
    refine (insert_eq_of_mem ?_).symm
    obtain ⟨y, hy⟩ := h
    exact ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩

end FullStar

end UKCollar

end TopComb
