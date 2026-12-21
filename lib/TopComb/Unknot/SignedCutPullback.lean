module

public import TopComb.Unknot.SignedCutFamily
public import TopComb.PLMfd.PLSimplicial
public import TopComb.Unknot.CylCollapse

@[expose] public section

/-!
# Lemma 1, uses: triangulations for the pullback along a map injective on simplices

In the injective filling of the single-ball proof the signed function of a target triangulation
is pulled back along a map `F` that is affine and injective on every simplex of a source complex
`L`. This needs triangulations of `|L|` and of the target `M` for which `F` is simplicial and
injective on simplices, with given subpolyhedra as (full) subcomplexes.

* `SignedPullbackStmt`, `signedPullback`: for a finite complex `T₁` and a map `F` that sends
  every simplex of `T₁` injectively and affinely onto a simplex of `T₂`, the signed function of
  `(C, A)` on `T₂` pulls back to the signed function of `(F⁻¹ C, F⁻¹ A)` on `T₁`, and the preimages
  of full subcomplexes are full (`isFullSub_preimage`).
* `exists_isFullIn_derived`: in the derived subdivision of a complex, every subcomplex is
  triangulated by a full subcomplex.
* `SimplicialTriStmt`, `simplicialTri`: the simultaneous triangulations. The target is
  triangulated with the images `F(α)` of the simplices of `L`, the `X i` and the `Y j` as
  subcomplexes, then derived (so that the `X i` are full); the source is the subdivision of `L`
  of `TopComb.exists_isSubdivision_chain_image`, whose simplices map onto derived simplices.
-/

noncomputable section

open Set Geometry

namespace TopComb

/-! ### The pullback of a signed function -/

section Pullback

variable {s t : ℕ} {T₁ : SimplicialComplex ℝ (Fin s → ℝ)} {T₂ : SimplicialComplex ℝ (Fin t → ℝ)}
  {F : (Fin s → ℝ) → Fin t → ℝ}

/-- A point of a simplex `a` of `T₁` that `F` maps into a full subcomplex `D` of `T₂` lies in a
face of `a` all of whose vertices `F` maps into `D`. -/
theorem exists_face_of_isFullSub_image
    (hF : ∀ a ∈ T₁.faces, Finset.image F a ∈ T₂.faces ∧ InjOn F (a : Set (Fin s → ℝ)) ∧
      ∃ G : (Fin s → ℝ) →ᵃ[ℝ] (Fin t → ℝ), EqOn F G (convexHull ℝ (a : Set (Fin s → ℝ))))
    {D : Set (Fin t → ℝ)} (hD : IsFullSub D T₂) {a : Finset (Fin s → ℝ)} (ha : a ∈ T₁.faces)
    {x : Fin s → ℝ} (hx : x ∈ convexHull ℝ (a : Set (Fin s → ℝ))) (hxD : F x ∈ D) :
    ∃ a' ⊆ a, (∀ v ∈ a', F v ∈ D) ∧ x ∈ convexHull ℝ (a' : Set (Fin s → ℝ)) := by
  classical
  obtain ⟨G, hG⟩ := (hF a ha).2.2
  obtain ⟨a', ha', ha'a, hxa'⟩ := SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior
    ha hx
  have hGa' : a'.image G = a'.image F := Finset.image_congr fun v hv =>
    (hG (subset_convexHull ℝ _ (ha'a hv))).symm
  have himg : a'.image G ∈ T₂.faces := hGa' ▸ (hF a' ha').1
  have hGx := Cyl.image_mem_intrinsicInterior G himg hxa'
  rw [← hG hx] at hGx
  obtain ⟨τ, hτa, hτD, hxτ⟩ := hD.exists_face himg (intrinsicInterior_subset hGx) hxD
  have hτne : τ.Nonempty := by
    rcases τ.eq_empty_or_nonempty with rfl | hne
    · simp at hxτ
    · exact hne
  have hτ : τ ∈ T₂.faces := T₂.down_closed himg hτa hτne
  have hsub : a'.image G ⊆ τ := subset_of_mem_intrinsicInterior hτ himg hGx hxτ
  refine ⟨a', ha'a, fun v hv => ?_, intrinsicInterior_subset hxa'⟩
  rw [hG (subset_convexHull ℝ _ (ha'a hv))]
  exact hτD _ (hsub (Finset.mem_image_of_mem G hv))

/-- A face of a simplex of `T₁` all of whose vertices `F` maps into a full subcomplex `D` of `T₂`
is mapped into `D`. -/
theorem image_convexHull_subset_of_isFullSub
    (hF : ∀ a ∈ T₁.faces, Finset.image F a ∈ T₂.faces ∧ InjOn F (a : Set (Fin s → ℝ)) ∧
      ∃ G : (Fin s → ℝ) →ᵃ[ℝ] (Fin t → ℝ), EqOn F G (convexHull ℝ (a : Set (Fin s → ℝ))))
    {D : Set (Fin t → ℝ)} (hD : IsFullSub D T₂) {a : Finset (Fin s → ℝ)} (ha : a ∈ T₁.faces)
    (haD : ∀ v ∈ a, F v ∈ D) {x : Fin s → ℝ} (hx : x ∈ convexHull ℝ (a : Set (Fin s → ℝ))) :
    F x ∈ D := by
  classical
  obtain ⟨G, hG⟩ := (hF a ha).2.2
  have hGa : a.image G = a.image F := Finset.image_congr fun v hv =>
    (hG (subset_convexHull ℝ _ hv)).symm
  have hFx : F x ∈ convexHull ℝ ((a.image F : Finset (Fin t → ℝ)) : Set (Fin t → ℝ)) := by
    rw [hG hx, ← hGa, Finset.coe_image, ← G.image_convexHull]
    exact mem_image_of_mem G hx
  refine hD.convexHull_subset (hF a ha).1 subset_rfl (fun w hw => ?_) hFx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
  exact haD v hv

/-- **Preimages of full subcomplexes are full.** -/
theorem isFullSub_preimage (hT₁ : T₁.faces.Finite)
    (hF : ∀ a ∈ T₁.faces, Finset.image F a ∈ T₂.faces ∧ InjOn F (a : Set (Fin s → ℝ)) ∧
      ∃ G : (Fin s → ℝ) →ᵃ[ℝ] (Fin t → ℝ), EqOn F G (convexHull ℝ (a : Set (Fin s → ℝ))))
    {D : Set (Fin t → ℝ)} (hD : IsFullSub D T₂) : IsFullSub (F ⁻¹' D ∩ T₁.space) T₁ := by
  classical
  set D' := F ⁻¹' D ∩ T₁.space
  let J : SimplicialComplex ℝ (Fin s → ℝ) := T₁.restrict D'
  have hJf : ∀ a ∈ J.faces, a ∈ T₁.faces ∧ (a : Set (Fin s → ℝ)) ⊆ D' := fun a ha =>
    SimplicialComplex.mem_restrict_faces.1 ha
  have hmemJ : ∀ a ∈ T₁.faces, (∀ v ∈ a, F v ∈ D) → a ∈ J.faces := fun a ha haD =>
    SimplicialComplex.mem_restrict_faces.2 ⟨ha, fun v hv =>
      ⟨haD v hv, SimplicialComplex.convexHull_subset_space ha (subset_convexHull ℝ _ hv)⟩⟩
  -- a point of `D'` in a simplex `σ` lies in the face of the vertices mapped into `D`
  have hface : ∀ σ ∈ T₁.faces, ∀ y ∈ convexHull ℝ (σ : Set (Fin s → ℝ)), F y ∈ D →
      σ.filter (fun v => F v ∈ D) ∈ J.faces ∧
        y ∈ convexHull ℝ ((σ.filter fun v => F v ∈ D : Finset _) : Set (Fin s → ℝ)) := by
    intro σ hσ y hy hyD
    obtain ⟨a', ha'σ, ha'D, hya'⟩ := exists_face_of_isFullSub_image hF hD hσ hy hyD
    have hya : y ∈ convexHull ℝ ((σ.filter fun v => F v ∈ D : Finset _) : Set (Fin s → ℝ)) :=
      convexHull_mono (Finset.coe_subset.2 fun v hv =>
        Finset.mem_filter.2 ⟨ha'σ hv, ha'D v hv⟩) hya'
    have hne : (σ.filter fun v => F v ∈ D).Nonempty := by
      rcases (σ.filter fun v => F v ∈ D).eq_empty_or_nonempty with h | h
      · rw [h] at hya
        simp at hya
      · exact h
    exact ⟨hmemJ _ (T₁.down_closed hσ (Finset.filter_subset _ _) hne)
      fun v hv => (Finset.mem_filter.1 hv).2, hya⟩
  have hspace : J.space = D' := by
    ext y
    constructor
    · intro hy
      obtain ⟨a, ha, hya⟩ := SimplicialComplex.mem_space_iff.1 hy
      obtain ⟨haT, haD⟩ := hJf a ha
      exact ⟨image_convexHull_subset_of_isFullSub hF hD haT (fun v hv => (haD hv).1) hya,
        SimplicialComplex.convexHull_subset_space haT hya⟩
    · rintro ⟨hyD, hyT⟩
      obtain ⟨σ, hσ, hyσ⟩ := SimplicialComplex.mem_space_iff.1 hyT
      obtain ⟨h1, h2⟩ := hface σ hσ y hyσ hyD
      exact SimplicialComplex.mem_space_iff.2 ⟨_, h1, h2⟩
  refine ⟨J, ⟨hT₁.subset fun a ha => (hJf a ha).1, hspace⟩, ⟨fun a ha => (hJf a ha).1, ?_⟩⟩
  intro σ hσ y hy hyJ
  rw [hspace] at hyJ
  obtain ⟨h1, h2⟩ := hface σ hσ y hy hyJ.1
  refine ⟨_, h1, Finset.filter_subset _ _, h2, fun v hv hvJ => ?_⟩
  rw [hspace] at hvJ
  exact Finset.mem_filter.2 ⟨hv, hvJ.1⟩

end Pullback

/-- **Pullback of a signed function** along a map that sends every simplex of a finite complex
`T₁` injectively and affinely onto a simplex of `T₂`: the signed function `h` of `(C, A)` on `T₂`
(with `C`, `A` full) gives the signed function `h ∘ F` of `(F⁻¹ C, F⁻¹ A)` on `T₁`, and these
preimages are full subcomplexes of `T₁`. -/
def SignedPullbackStmt : Prop :=
  ∀ (s t : ℕ) (T₁ : SimplicialComplex ℝ (Fin s → ℝ)) (T₂ : SimplicialComplex ℝ (Fin t → ℝ))
    (F : (Fin s → ℝ) → Fin t → ℝ) (C A : Set (Fin t → ℝ)) (h : (Fin t → ℝ) → ℝ),
    T₁.faces.Finite →
    (∀ a ∈ T₁.faces, Finset.image F a ∈ T₂.faces ∧ InjOn F (a : Set (Fin s → ℝ)) ∧
      ∃ G : (Fin s → ℝ) →ᵃ[ℝ] (Fin t → ℝ), EqOn F G (convexHull ℝ (a : Set (Fin s → ℝ)))) →
    IsSignedFn T₂ C A h → IsFullSub C T₂ → IsFullSub A T₂ →
    IsSignedFn T₁ (F ⁻¹' C ∩ T₁.space) (F ⁻¹' A ∩ T₁.space) (h ∘ F) ∧
      IsFullSub (F ⁻¹' C ∩ T₁.space) T₁ ∧ IsFullSub (F ⁻¹' A ∩ T₁.space) T₁

theorem signedPullback : SignedPullbackStmt := by
  classical
  intro s t T₁ T₂ F C A h hT₁ hF hh hC hA
  refine ⟨⟨fun a ha => ?_, fun v hv => ?_⟩, isFullSub_preimage hT₁ hF hC,
    isFullSub_preimage hT₁ hF hA⟩
  · obtain ⟨G, hG⟩ := (hF a ha).2.2
    obtain ⟨g, hg⟩ := hh.1 _ (hF a ha).1
    have hGa : a.image G = a.image F := Finset.image_congr fun v hv =>
      (hG (subset_convexHull ℝ _ hv)).symm
    refine ⟨g.comp G, fun y hy => ?_⟩
    have hFy : F y ∈ convexHull ℝ ((a.image F : Finset (Fin t → ℝ)) : Set (Fin t → ℝ)) := by
      rw [hG hy, ← hGa, Finset.coe_image, ← G.image_convexHull]
      exact mem_image_of_mem G hy
    rw [Function.comp_apply, hg hFy, AffineMap.comp_apply, hG hy]
  · have hv1 : ({v} : Finset (Fin s → ℝ)) ∈ T₁.faces := hv
    have hFv : F v ∈ T₂.vertices := by
      have := (hF _ hv1).1
      rwa [Finset.image_singleton] at this
    have hvT : v ∈ T₁.space := T₁.vertices_subset_space hv
    rw [Function.comp_apply, hh.2 _ hFv]
    by_cases hAv : F v ∈ A <;> by_cases hCv : F v ∈ C <;> simp [hAv, hCv, hvT]

/-- **After a derived subdivision a subcomplex is full.** If the simplices of `K` lying in `X`
triangulate `X`, then in the derived subdivision of `K` the set `X` is triangulated by a full
subcomplex. -/
theorem exists_isFullIn_derived {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] {K : SimplicialComplex ℝ E} {Fs : Finset (Finset E)}
    (hFs : ∀ s, s ∈ Fs ↔ s ∈ K.faces) {b : Finset E → E}
    (hb : ∀ s ∈ K.faces, b s ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    {X : Set E} (hKX : (subcomplexIn K X).space = X) :
    ∃ J : SimplicialComplex ℝ E, Triangulates J X ∧ IsFullIn J (derived hFs hb) := by
  classical
  set Kd := derived hFs hb
  have hKd : Kd.IsSubdivision K := isSubdivision_derived hFs hb
  set J' := subcomplexIn K X
  have hJ'K : J' ≤ K := subcomplexIn_le K X
  set Jd := subcomplexIn Kd X
  have hpart : ∀ c, IsChainIn Fs c → ∀ y ∈ convexHull ℝ ((c.image b : Finset E) : Set E),
      y ∈ X → (c.filter fun s => s ∈ J'.faces).image b ∈ Jd.faces ∧
        y ∈ convexHull ℝ (((c.filter fun s => s ∈ J'.faces).image b : Finset E) : Set E) := by
    intro c hc y hy hyX
    have hy' := derived_full hFs hb hJ'K hc hy (hKX.symm ▸ hyX)
    have hne : (c.filter fun s => s ∈ J'.faces).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hy'
    obtain ⟨t, ht, htop⟩ := (hc.mono (Finset.filter_subset _ _) hne).exists_top
    refine ⟨⟨image_mem_derived_faces hFs hb (hc.mono (Finset.filter_subset _ _) hne), ?_⟩, hy'⟩
    refine (convexHull_image_subset_top hFs hb (hc.mono (Finset.filter_subset _ _) hne)
      htop).trans ?_
    rw [← hKX]
    exact J'.convexHull_subset_space (Finset.mem_filter.1 ht).2
  have hJd : Jd.space = X := by
    refine space_subcomplexIn_eq fun z hz => ?_
    have hzK : z ∈ Kd.space := by
      rw [hKd.space_eq]
      exact SimplicialComplex.space_mono hJ'K (hKX.symm ▸ hz)
    obtain ⟨σ, ⟨c, hc, rfl⟩, hzσ⟩ := SimplicialComplex.mem_space_iff.1 hzK
    obtain ⟨h1, h2⟩ := hpart c hc z hzσ hz
    exact ⟨_, h1.1, h2, h1.2⟩
  have hfin : Kd.faces.Finite := finite_faces_derived hFs hb
  refine ⟨Jd, ⟨finite_faces_subcomplexIn hfin _, hJd⟩, subcomplexIn_le Kd _, ?_⟩
  rintro σ ⟨c, hc, rfl⟩ y hy hyJ
  obtain ⟨h1, h2⟩ := hpart c hc y hy (hJd ▸ hyJ)
  refine ⟨_, h1, Finset.image_subset_image (Finset.filter_subset _ _), h2, fun v hv hvJ => ?_⟩
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
  have huK : u ∈ K.faces := (hFs u).1 (hc.2.1 hu)
  have : b u ∈ J'.space := by rw [hKX]; exact hJd ▸ hvJ
  exact Finset.mem_image_of_mem b (Finset.mem_filter.2 ⟨hu,
    (derivedPoint_mem_space_iff hb hJ'K huK).1 this⟩)

/-- **Simplicial triangulations for the pullback.** Let `F` be injective and affine on every
simplex of a finite complex `L`, with `F |L| ⊆ M` for a compact polyhedron `M`. For finitely many
compact subpolyhedra `X i`, `Y j ⊆ M` and subcomplexes `Z k` of `L` there are triangulations `T₁`
of `|L|` and `T₂` of `M` such that `F` maps every simplex of `T₁` injectively and affinely onto a
simplex of `T₂`, the `X i` are full subcomplexes of `T₂`, the `Y j` subcomplexes of `T₂` and the
`Z k` subcomplexes of `T₁`. -/
def SimplicialTriStmt : Prop :=
  ∀ (s t : ℕ) (L : SimplicialComplex ℝ (Fin s → ℝ)) (F : (Fin s → ℝ) → Fin t → ℝ)
    (M : Set (Fin t → ℝ)) (a b c : ℕ) (X : Fin a → Set (Fin t → ℝ)) (Y : Fin b → Set (Fin t → ℝ))
    (Z : Fin c → Set (Fin s → ℝ)),
    L.faces.Finite →
    (∀ α ∈ L.faces, InjOn F (convexHull ℝ (α : Set (Fin s → ℝ))) ∧
      ∃ G : (Fin s → ℝ) →ᵃ[ℝ] (Fin t → ℝ), EqOn F G (convexHull ℝ (α : Set (Fin s → ℝ)))) →
    IsCompactPolyhedron M → F '' L.space ⊆ M →
    (∀ i, IsCompactPolyhedron (X i) ∧ X i ⊆ M) → (∀ j, IsCompactPolyhedron (Y j) ∧ Y j ⊆ M) →
    (∀ k, ∃ J ≤ L, Triangulates J (Z k)) →
    ∃ (T₁ : SimplicialComplex ℝ (Fin s → ℝ)) (T₂ : SimplicialComplex ℝ (Fin t → ℝ)),
      Triangulates T₁ L.space ∧ Triangulates T₂ M ∧
      (∀ α ∈ T₁.faces, Finset.image F α ∈ T₂.faces ∧ InjOn F (α : Set (Fin s → ℝ)) ∧
        ∃ G : (Fin s → ℝ) →ᵃ[ℝ] (Fin t → ℝ), EqOn F G (convexHull ℝ (α : Set (Fin s → ℝ)))) ∧
      (∀ i, IsFullSub (X i) T₂) ∧ (∀ j, ∃ J ≤ T₂, Triangulates J (Y j)) ∧
      ∀ k, ∃ J ≤ T₁, Triangulates J (Z k)

theorem simplicialTri : SimplicialTriStmt := by
  classical
  intro s t L F M a b c X Y Z hL hF hM hFM hX hY hZ
  have : Finite L.faces := hL.to_subtype
  -- the affine maps, as continuous affine maps
  have hA' : ∀ α ∈ L.faces, ∃ A : (Fin s → ℝ) →ᴬ[ℝ] (Fin t → ℝ),
      EqOn F A (convexHull ℝ (α : Set (Fin s → ℝ))) := fun α hα => by
    obtain ⟨G, hG⟩ := (hF α hα).2
    exact ⟨⟨G, G.continuous_of_finiteDimensional⟩, hG⟩
  choose! A hA using hA'
  have hFα : ∀ α ∈ L.faces, IsCompactPolyhedron (F '' convexHull ℝ (α : Set (Fin s → ℝ))) :=
    fun α hα => by
      rw [(hA α hα).image_eq]
      have h := (A α).toAffineMap.image_convexHull (α : Set (Fin s → ℝ))
      simp only [ContinuousAffineMap.coe_toAffineMap] at h
      rw [h, ← Finset.coe_image]
      exact isCompactPolyhedron_convexHull_finset _
  have hFαM : ∀ α ∈ L.faces, F '' convexHull ℝ (α : Set (Fin s → ℝ)) ⊆ M := fun α hα =>
    (image_mono (SimplicialComplex.convexHull_subset_space hα)).trans hFM
  -- the target: the `X i`, the `Y j` and the `F(α)` as subcomplexes
  let W : Fin a ⊕ Fin b ⊕ L.faces → Set (Fin t → ℝ) :=
    Sum.elim X (Sum.elim Y fun α : L.faces =>
      F '' convexHull ℝ ((α.1 : Finset (Fin s → ℝ)) : Set (Fin s → ℝ)))
  obtain ⟨K₀, hK₀, hsub, -⟩ := hM.exists_triangulation (Y := W)
    (by rintro (i | j | α); exacts [(hX i).1, (hY j).1, hFα α α.2])
    (by rintro (i | j | α); exacts [(hX i).2, (hY j).2, hFαM α α.2])
    (M := Empty) (F := ℝ) (f := Empty.elim) (fun m => m.elim)
  -- the part of the target over `|L|`
  set K₀₀ := subcomplexIn K₀ (F '' L.space)
  have hK₀₀ : K₀₀.faces.Finite := finite_faces_subcomplexIn hK₀.1 _
  have hsp : K₀₀.space = F '' L.space := by
    refine space_subcomplexIn_eq fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨α, hα, hyα⟩ := SimplicialComplex.mem_space_iff.1 hy
    have hx' : F y ∈ (subcomplexIn K₀ (W (Sum.inr (Sum.inr ⟨α, hα⟩)))).space := by
      rw [(hsub _).2]
      exact mem_image_of_mem F hyα
    obtain ⟨u, ⟨hu, huW⟩, hyu⟩ := SimplicialComplex.mem_space_iff.1 hx'
    exact ⟨u, hu, hyu, huW.trans (image_mono (SimplicialComplex.convexHull_subset_space hα))⟩
  have hadapt : ∀ σ ∈ L.faces, ∀ τ ∈ K₀₀.faces,
      ∀ y ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (Fin t → ℝ))),
        y ∈ F '' convexHull ℝ (σ : Set (Fin s → ℝ)) →
          convexHull ℝ (τ : Set (Fin t → ℝ)) ⊆ F '' convexHull ℝ (σ : Set (Fin s → ℝ)) :=
    fun σ hσ τ hτ y hyτ hyσ =>
      subset_of_mem_intrinsicInterior_of_triangulates (hsub (Sum.inr (Sum.inr ⟨σ, hσ⟩))) hτ.1
        hyτ hyσ
  obtain ⟨K', hK'L, hK'fin, hK's⟩ := exists_isSubdivision_chain_image hL A hA hK₀₀ hsp hadapt
  -- the target triangulation: the derived subdivision of `K₀`
  have hFs : ∀ u, u ∈ hK₀.1.toFinset ↔ u ∈ K₀.faces := fun u => hK₀.1.mem_toFinset
  have hb : ∀ u ∈ K₀.faces, u.centroid ℝ id ∈
      intrinsicInterior ℝ (convexHull ℝ (u : Set (Fin t → ℝ))) :=
    fun u hu => centroid_mem_intrinsicInterior hu
  have hK₀d : (derived hFs hb).IsSubdivision K₀ := isSubdivision_derived hFs hb
  have hK₀dfin : (derived hFs hb).faces.Finite := finite_faces_derived hFs hb
  refine ⟨K', derived hFs hb, ⟨hK'fin, hK'L.space_eq⟩, ⟨hK₀dfin, hK₀d.space_eq.trans hK₀.2⟩,
    fun α hα => ?_, fun i => ?_, fun j => ?_, fun k => ?_⟩
  · obtain ⟨⟨ch, hch, he⟩, σ, hσ, hασ⟩ := hK's α hα
    have hch' : IsChainIn hK₀.1.toFinset ch := ⟨hch.1, fun u hu =>
      (hFs u).2 (hK₀₀.mem_toFinset.1 (hch.2.1 hu)).1, hch.2.2⟩
    obtain ⟨G, hG⟩ := (hF σ hσ).2
    exact ⟨he ▸ image_mem_derived_faces hFs hb hch',
      (hF σ hσ).1.mono ((subset_convexHull ℝ _).trans hασ), G, hG.mono hασ⟩
  · exact exists_isFullIn_derived hFs hb (hsub (Sum.inl i)).2
  · have h := IsSubdivision.triangulates_subcomplexIn hK₀d hK₀dfin
      (subcomplexIn_le K₀ (W (Sum.inr (Sum.inl j))))
    rw [(hsub (Sum.inr (Sum.inl j))).2] at h
    exact ⟨_, subcomplexIn_le _ _, h⟩
  · obtain ⟨J, hJL, hJ⟩ := hZ k
    have h := IsSubdivision.triangulates_subcomplexIn hK'L hK'fin hJL
    rw [hJ.2] at h
    exact ⟨_, subcomplexIn_le _ _, h⟩

end TopComb
