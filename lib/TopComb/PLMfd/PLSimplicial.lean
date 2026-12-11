module

public import TopComb.PLMfd.LinearSimplicial

@[expose] public section

/-!
# PL maps become simplicial after subdividing domain and range

This is RS 2.14–2.16, range side, with given subpolyhedra on both sides.

**Main theorem** (`TopComb.IsCompactPolyhedron.exists_triangulation_simplicial`).
Take a compact polyhedron `X`, a map `f` that is PL on `X`, and finitely many compact subpolyhedra
`P i ⊆ X` and `R j ⊆ f X`. Then there are triangulations `K` of `X` and `L` of `f X` such that:
* every `P i` is a subcomplex of `K`, and every `R j` a subcomplex of `L`;
* `f` maps the vertex set of every simplex of `K` onto the vertex set of a simplex of `L`;
* `f` is affine on every simplex of `K`.

**Proof.** It is the proof of `TopComb.exists_isSubdivision_simplicial_of_affine`, with
per-simplex affine maps.
1. `K₁` triangulates `X` with the `P i` as subcomplexes and `f = A σ` affine on each simplex
   (`TopComb.IsCompactPolyhedron.exists_triangulation`).
2. `K₀₀` triangulates `f X` with every `f σ` and every `R j` a subcomplex.
3. The cells are `σ ∩ f⁻¹ τ = σ ∩ (A σ)⁻¹ τ`. Because the cells are defined through `f` itself,
   the faces of a cell are cells. The core construction
   (`TopComb.exists_isSubdivision_chain_image`) subdivides them with points over the centroids of
   the `τ`, and extracts chains.
4. `L` is the derived subdivision of `K₀₀`. The `P i` and `R j` remain subcomplexes by
   `TopComb.IsSubdivision.triangulates_subcomplexIn`.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  2.14–2.16.
-/

noncomputable section

open Set Geometry TauCeti

namespace TopComb

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- **The core construction** (complex level). Let `f` be affine on every simplex of a finite
complex `K₁` (with affine maps `A σ`), and let `K₀₀` be a finite triangulation of `f |K₁|` in which
a simplex whose open simplex meets `f σ` lies in `f σ`. Then a finite subdivision `K'` of `K₁`
maps every simplex `s` onto the derived simplex `{b τ₀, …, b τ_k}` of a chain `τ₀ ⊂ ⋯ ⊂ τ_k` of
`K₀₀` (`b` the centroid), and every simplex of `K'` lies in a simplex of `K₁`. -/
theorem exists_isSubdivision_chain_image [DecidableEq F] {K₁ : SimplicialComplex ℝ E}
    (hK₁ : K₁.faces.Finite) {f : E → F} (A : Finset E → E →ᴬ[ℝ] F)
    (hA : ∀ σ ∈ K₁.faces, EqOn f (A σ) (convexHull ℝ (σ : Set E)))
    {K₀₀ : SimplicialComplex ℝ F} (hK₀₀ : K₀₀.faces.Finite) (hsp : K₀₀.space = f '' K₁.space)
    (hadapt : ∀ σ ∈ K₁.faces, ∀ τ ∈ K₀₀.faces,
      ∀ y ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set F)), y ∈ f '' convexHull ℝ (σ : Set E) →
        convexHull ℝ (τ : Set F) ⊆ f '' convexHull ℝ (σ : Set E)) :
    ∃ K' : SimplicialComplex ℝ E, K'.IsSubdivision K₁ ∧ K'.faces.Finite ∧
      ∀ s ∈ K'.faces, (∃ c, IsChainIn hK₀₀.toFinset c ∧
        s.image f = c.image fun t => t.centroid ℝ id) ∧
        ∃ σ ∈ K₁.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (σ : Set E) := by
  classical
  have : Finite K₁.faces := hK₁.to_subtype
  -- the cells `σ ∩ f⁻¹ τ`
  let S : Set (Finset E × Finset F) := {q | q.1 ∈ K₁.faces ∧ q.2 ∈ K₀₀.faces ∧
    ∃ z ∈ intrinsicInterior ℝ (convexHull ℝ (q.1 : Set E)),
      f z ∈ intrinsicInterior ℝ (convexHull ℝ (q.2 : Set F))}
  have : Finite S :=
    ((hK₁.prod hK₀₀).subset fun q (hq : q ∈ S) => ⟨hq.1, hq.2.1⟩).to_subtype
  let P : S → Set E := fun i =>
    convexHull ℝ (i.1.1 : Set E) ∩ f ⁻¹' convexHull ℝ (i.1.2 : Set F)
  have hPeq : ∀ i : S, P i = convexHull ℝ (i.1.1 : Set E) ∩
      (A i.1.1) ⁻¹' convexHull ℝ (i.1.2 : Set F) := fun i => by
    ext x
    simp only [P, mem_inter_iff, mem_preimage]
    exact and_congr_right fun hx => by rw [hA _ i.2.1 hx]
  have hPv : ∀ i, Convex ℝ (P i) := fun i => by
    rw [hPeq]
    exact (convex_convexHull ℝ _).inter ((convex_convexHull ℝ _).affine_preimage
      (A i.1.1).toAffineMap)
  have hPc : ∀ i, IsCompact (P i) := fun i => by
    rw [hPeq]
    exact (i.1.1.finite_toSet.isCompact_convexHull ℝ).inter_right
      ((i.1.2.finite_toSet.isClosed_convexHull ℝ).preimage (A i.1.1).cont)
  have hri' : ∀ (i : S) x, x ∈ intrinsicInterior ℝ (P i) ↔
      x ∈ intrinsicInterior ℝ (convexHull ℝ (i.1.1 : Set E)) ∧
        f x ∈ intrinsicInterior ℝ (convexHull ℝ (i.1.2 : Set F)) := fun i x => by
    obtain ⟨z, hz, hfz⟩ := i.2.2.2
    have key := intrinsicInterior_inter_preimage (A i.1.1).toAffineMap (x := x)
      (convex_convexHull ℝ (i.1.1 : Set E)) (convex_convexHull ℝ (i.1.2 : Set F)) ⟨z, hz, by
        rw [ContinuousAffineMap.coe_toAffineMap, ← hA _ i.2.1 (intrinsicInterior_subset hz)]
        exact hfz⟩
    rw [hPeq]
    refine key.trans (and_congr_right fun hx => ?_)
    rw [ContinuousAffineMap.coe_toAffineMap, ← hA _ i.2.1 (intrinsicInterior_subset hx)]
  -- the prescribed points, over the centroids of the target simplices
  let b : Finset F → F := fun t => t.centroid ℝ id
  have hb : ∀ τ ∈ K₀₀.faces, b τ ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set F)) :=
    fun τ hτ => centroid_mem_intrinsicInterior hτ
  have hp : ∀ i : S, ∃ x ∈ intrinsicInterior ℝ (P i), f x = b i.1.2 := fun i => by
    obtain ⟨z, hz, hfz⟩ := i.2.2.2
    have himg : f '' convexHull ℝ (i.1.1 : Set E) = (A i.1.1) '' convexHull ℝ (i.1.1 : Set E) :=
      (hA _ i.2.1).image_eq
    have hzA : (A i.1.1).toAffineMap z ∈ intrinsicInterior ℝ (convexHull ℝ (i.1.2 : Set F)) := by
      rw [ContinuousAffineMap.coe_toAffineMap, ← hA _ i.2.1 (intrinsicInterior_subset hz)]
      exact hfz
    obtain ⟨x, hx, hxb⟩ := exists_mem_intrinsicInterior_inter_preimage_eq
      (A i.1.1).toAffineMap (convex_convexHull ℝ _) (convex_convexHull ℝ _)
      (by
        rw [ContinuousAffineMap.coe_toAffineMap, ← himg]
        exact hadapt _ i.2.1 _ i.2.2.1 _ hfz (mem_image_of_mem _ (intrinsicInterior_subset hz)))
      ⟨z, hz, hzA⟩ (hb _ i.2.2.1)
    have hx' : x ∈ intrinsicInterior ℝ (P i) := by rw [hPeq]; exact hx
    refine ⟨x, hx', ?_⟩
    rw [hA _ i.2.1 (intrinsicInterior_subset hx').1]
    exact hxb
  choose p hpP hpb using hp
  have hri : Pairwise fun i j => Disjoint (intrinsicInterior ℝ (P i))
      (intrinsicInterior ℝ (P j)) := by
    intro i j hij
    refine disjoint_left.2 fun x hxi hxj => hij ?_
    rw [hri'] at hxi hxj
    exact Subtype.ext (Prod.ext
      (SimplicialComplex.eq_of_mem_intrinsicInterior i.2.1 j.2.1 hxi.1 hxj.1)
      (SimplicialComplex.eq_of_mem_intrinsicInterior i.2.2.1 j.2.2.1 hxi.2 hxj.2))
  have hcar : ∀ i, ∀ x ∈ P i, ∃ j, x ∈ intrinsicInterior ℝ (P j) ∧ P j ⊆ P i := by
    intro i x hx
    obtain ⟨σ', hσ', hσ'σ, hxσ'⟩ :=
      SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior i.2.1 hx.1
    obtain ⟨τ', hτ', hτ'τ, hxτ'⟩ :=
      SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior i.2.2.1 hx.2
    exact ⟨⟨(σ', τ'), hσ', hτ', x, hxσ', hxτ'⟩, (hri' _ x).2 ⟨hxσ', hxτ'⟩,
      inter_subset_inter (convexHull_mono (Finset.coe_subset.2 hσ'σ))
        (preimage_mono (convexHull_mono (Finset.coe_subset.2 hτ'τ)))⟩
  have hfr : ∀ i, intrinsicFrontier ℝ (P i) ⊆ ⋃ (j) (_ : j ≠ i ∧ P j ⊆ P i), P j := fun i =>
    intrinsicFrontier_subset_iUnion_of_exists_mem_intrinsicInterior i (hPc i).isClosed (hcar i)
  obtain ⟨K', hK's, hK'P, hK'f, -⟩ := SimplicialComplex.exists_subdivision P hPc hPv p hpP
    (locallyFinite_of_finite P) hri hfr
  have hcov : ∀ x ∈ K₁.space, ∃ i, x ∈ P i := by
    intro x hx
    obtain ⟨σ, ⟨hσ, hxσ⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hx
    have hfx : f x ∈ K₀₀.space := by rw [hsp]; exact mem_image_of_mem f hx
    obtain ⟨τ, ⟨hτ, hxτ⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hfx
    exact ⟨⟨(σ, τ), hσ, hτ, x, hxσ, hxτ⟩, intrinsicInterior_subset hxσ,
      show f x ∈ _ from intrinsicInterior_subset hxτ⟩
  obtain ⟨hK'K, hK'fin, -⟩ := SimplicialComplex.isSubdivision_of_cells (K := K₁) (M := K')
    (σ := fun i => i.1.1) (fun i => i.2.1) (fun i => inter_subset_left) hPv hcov hK's
    (fun i => (hK'P i).2) (fun s hs => let ⟨i, _, h⟩ := hK'f s hs; ⟨i, h⟩)
  have hFs : ∀ t, t ∈ hK₀₀.toFinset ↔ t ∈ K₀₀.faces := fun t => hK₀₀.mem_toFinset
  refine ⟨K', hK'K, hK'fin, fun s hs => ⟨?_, ?_⟩⟩
  swap
  · obtain ⟨i, -, hi⟩ := hK'f s hs
    exact ⟨i.1.1, i.2.1, (convexHull_min hi (hPv i)).trans inter_subset_left⟩
  -- every vertex of a simplex of `K'` is a prescribed point
  have hvert : ∀ v ∈ s, ∃ i, p i = v := fun v hv => by
    obtain ⟨i, hi, -⟩ := hK'f {v}
      (K'.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v))
    exact ⟨i, Finset.mem_singleton.1 hi⟩
  choose c hc using hvert
  have hpinj : ∀ i j, p i = p j → i = j := fun i j h => by
    by_contra hij
    exact disjoint_left.1 (hri hij) (hpP i) (h ▸ hpP j)
  have hτmem : ∀ v (hv : v ∈ s), f v ∈ intrinsicInterior ℝ
      (convexHull ℝ ((c v hv).1.2 : Set F)) := fun v hv => by
    have := ((hri' _ _).1 (hpP (c v hv))).2
    rwa [hc v hv] at this
  have hcomp : ∀ v (hv : v ∈ s) w (hw : w ∈ s), w ∈ P (c v hv) →
      (c w hw).1.2 ⊆ (c v hv).1.2 := fun v hv w hw hwP =>
    subset_of_mem_intrinsicInterior (c v hv).2.2.1 (c w hw).2.2.1 (hτmem w hw) hwP.2
  -- the target simplices of the vertices form a chain
  let ch : Finset (Finset F) := s.attach.image fun v => (c v.1 v.2).1.2
  have hch : IsChainIn hK₀₀.toFinset ch := by
    refine ⟨(Finset.attach_nonempty_iff.2 (K'.nonempty_of_mem_faces hs)).image _, ?_, ?_⟩
    · intro t ht
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 ht
      exact (hFs _).2 (c v.1 v.2).2.2.1
    · intro t ht u hu
      obtain ⟨⟨v, hv⟩, -, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨⟨w, hw⟩, -, rfl⟩ := Finset.mem_image.1 hu
      have he : ({v, w} : Finset E) ∈ K'.faces := K'.down_closed hs
        (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw)) (Finset.insert_nonempty _ _)
      obtain ⟨j, hj, hjP⟩ := hK'f _ he
      rcases Finset.mem_insert.1 hj with h | h
      · obtain rfl : j = c v hv := hpinj _ _ (h.trans (hc v hv).symm)
        exact Or.inr (hcomp v hv w hw (hjP (by simp)))
      · obtain rfl : j = c w hw := hpinj _ _ ((Finset.mem_singleton.1 h).trans (hc w hw).symm)
        exact Or.inl (hcomp w hw v hv (hjP (by simp)))
  have hfv : ∀ v (hv : v ∈ s), f v = b (c v hv).1.2 := fun v hv => by
    have := hpb (c v hv)
    rwa [hc v hv] at this
  refine ⟨ch, hch, ?_⟩
  ext y
  simp only [ch, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, (hfv v hv).symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, hfv v hv⟩

/-- **A PL map becomes simplicial after subdividing domain and range** (RS 2.14–2.16).
Let `X` be a compact polyhedron, `f` PL on `X`, `P i ⊆ X` and `R j ⊆ f X` finitely many compact
subpolyhedra. Then there are triangulations `K` of `X` and `L` of `f X` in which every `P i`,
respectively every `R j`, is a subcomplex, and such that `f` is simplicial from `K` to `L`: it
maps the vertex set of every simplex of `K` onto the vertex set of a simplex of `L`, and it is
affine on every simplex of `K`. -/
theorem IsCompactPolyhedron.exists_triangulation_simplicial [DecidableEq F] {X : Set E}
    (hX : IsCompactPolyhedron X) {f : E → F} (hf : TauCeti.IsPLOn f X)
    {ι κ : Type*} [Finite ι] [Finite κ]
    {P : ι → Set E} (hP : ∀ i, IsCompactPolyhedron (P i)) (hPX : ∀ i, P i ⊆ X)
    {R : κ → Set F} (hR : ∀ j, IsCompactPolyhedron (R j)) (hRX : ∀ j, R j ⊆ f '' X) :
    ∃ (K : SimplicialComplex ℝ E) (L : SimplicialComplex ℝ F),
      Triangulates K X ∧ Triangulates L (f '' X) ∧
      (∀ i, Triangulates (subcomplexIn K (P i)) (P i)) ∧
      (∀ j, Triangulates (subcomplexIn L (R j)) (R j)) ∧
      ∀ s ∈ K.faces, s.image f ∈ L.faces ∧
        ∃ A : E →ᴬ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E)) := by
  -- the domain: `P i` subcomplexes, `f` affine on every simplex
  obtain ⟨K₁, hK₁, hK₁P, haff⟩ := hX.exists_triangulation hP hPX (M := Unit)
    (f := fun _ => f) (fun _ => hf)
  choose! A hA using fun σ (hσ : σ ∈ K₁.faces) => haff σ hσ ()
  have : Finite K₁.faces := hK₁.1.to_subtype
  -- the range: every `f σ` and every `R j` a subcomplex
  have hfX : f '' X = ⋃ σ : K₁.faces, f '' convexHull ℝ (σ : Set E) := by
    rw [← hK₁.2, SimplicialComplex.space, image_iUnion₂, iUnion_subtype]
  have hY : ∀ σ : K₁.faces, IsCompactPolyhedron (f '' convexHull ℝ (σ : Set E)) := fun σ => by
    rw [(hA _ σ.2).image_eq]
    have h := (A σ).toAffineMap.image_convexHull (σ : Set E)
    simp only [ContinuousAffineMap.coe_toAffineMap] at h
    rw [h, ← Finset.coe_image]
    exact isCompactPolyhedron_convexHull_finset _
  have hfXc : IsCompactPolyhedron (f '' X) := hfX ▸ IsCompactPolyhedron.iUnion hY
  let Y : K₁.faces ⊕ κ → Set F := Sum.elim (fun σ => f '' convexHull ℝ (σ : Set E)) R
  obtain ⟨K₀₀, hK₀₀, hsub, -⟩ := hfXc.exists_triangulation (Y := Y)
    (by rintro (σ | j); exacts [hY σ, hR j])
    (by
      rintro (σ | j)
      · exact image_mono ((SimplicialComplex.convexHull_subset_space σ.2).trans hK₁.2.subset)
      · exact hRX j)
    (M := Empty) (F := ℝ) (f := Empty.elim) (fun m => m.elim)
  have hadapt : ∀ σ ∈ K₁.faces, ∀ τ ∈ K₀₀.faces, ∀ y ∈ intrinsicInterior ℝ (convexHull ℝ
      (τ : Set F)), y ∈ f '' convexHull ℝ (σ : Set E) →
        convexHull ℝ (τ : Set F) ⊆ f '' convexHull ℝ (σ : Set E) := by
    intro σ hσ τ hτ y hyτ hyσ
    have hYσ : (subcomplexIn K₀₀ (f '' convexHull ℝ (σ : Set E))).space =
        f '' convexHull ℝ (σ : Set E) := (hsub (Sum.inl ⟨σ, hσ⟩)).2
    rw [← hYσ] at hyσ
    obtain ⟨t, ⟨ht, htY⟩, hyt⟩ := SimplicialComplex.mem_space_iff.1 hyσ
    exact (convexHull_mono (Finset.coe_subset.2
      (subset_of_mem_intrinsicInterior ht hτ hyτ hyt))).trans htY
  obtain ⟨K', hK'K, hK'fin, hK's⟩ := exists_isSubdivision_chain_image hK₁.1 A hA hK₀₀.1
    (by rw [hK₀₀.2, hK₁.2]) hadapt
  -- the range triangulation: the derived subdivision of `K₀₀` at the centroids
  have hFs : ∀ t, t ∈ hK₀₀.1.toFinset ↔ t ∈ K₀₀.faces := fun t => hK₀₀.1.mem_toFinset
  have hb : ∀ τ ∈ K₀₀.faces, τ.centroid ℝ id ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set F)) :=
    fun τ hτ => centroid_mem_intrinsicInterior hτ
  refine ⟨K', derived hFs hb, ⟨hK'fin, hK'K.space_eq.trans hK₁.2⟩,
    ⟨finite_faces_derived hFs hb, (isSubdivision_derived hFs hb).space_eq.trans hK₀₀.2⟩,
    fun i => ?_, fun j => ?_, fun s hs => ?_⟩
  · have h := TopComb.IsSubdivision.triangulates_subcomplexIn hK'K hK'fin (subcomplexIn_le K₁ (P i))
    rwa [(hK₁P i).2] at h
  · have h := TopComb.IsSubdivision.triangulates_subcomplexIn (isSubdivision_derived hFs hb)
      (finite_faces_derived hFs hb) (subcomplexIn_le K₀₀ (R j))
    have hYj : (subcomplexIn K₀₀ (R j)).space = R j := (hsub (Sum.inr j)).2
    rwa [hYj] at h
  · obtain ⟨⟨c, hc, he⟩, σ, hσ, hsσ⟩ := hK's s hs
    exact ⟨he ▸ image_mem_derived_faces hFs hb hc, A σ, (hA σ hσ).mono hsσ⟩

/-- The projection form ("triangulate so that the projection is simplicial and the sheets are
subcomplexes", as slicing uses it): a continuous affine map `p` is simplicial for
some triangulations of `X` and `p X` in which given subpolyhedra of `X` are subcomplexes. -/
theorem IsCompactPolyhedron.exists_triangulation_simplicial_of_affine [DecidableEq F] {X : Set E}
    (hX : IsCompactPolyhedron X) (p : E →ᴬ[ℝ] F) {ι : Type*} [Finite ι] {P : ι → Set E}
    (hP : ∀ i, IsCompactPolyhedron (P i)) (hPX : ∀ i, P i ⊆ X) :
    ∃ (K : SimplicialComplex ℝ E) (L : SimplicialComplex ℝ F),
      Triangulates K X ∧ Triangulates L (p '' X) ∧
      (∀ i, Triangulates (subcomplexIn K (P i)) (P i)) ∧ ∀ s ∈ K.faces, s.image p ∈ L.faces := by
  obtain ⟨K, L, hK, hL, hKP, -, hs⟩ := hX.exists_triangulation_simplicial
    (isPLOn_continuousAffineMap p X) hP hPX (κ := Empty) (R := Empty.elim) (fun j => j.elim)
    (fun j => j.elim)
  exact ⟨K, L, hK, hL, hKP, fun s h => (hs s h).1⟩

end TopComb
