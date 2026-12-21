module

public import TopComb.HW.SBInjFill
public import TopComb.HW.SBGenPos
public import TopComb.MW.PLB.Support

@[expose] public section

/-!
# The injective filling: relative general position (single-ball proof of Step B)

The first step of the injective filling. A proper PL map
`F : [-1,1]^p → [-1,1]^d`, injective on the boundary sphere `S₀` and meeting the straight disk
`W = wDisk d q` only on `S₀`, is moved rel `S₀` into general position
(`TopComb.HW.exists_injFill_gp`):

* triangulate the cube with `F` affine on the simplices and `S₀`, `A₀ = F⁻¹(W)` full
  (`exists_fillTri`, a derived subdivision);
* move the values at the interior vertices generically and little, relative to the fixed values
  on `S₀` (`exists_relGeneric_vertexGeneric_approx`);
* interior vertex values stay interior, so the map stays proper; the **normal-component
  argument** keeps `F⁻¹(W) = A₀`: on a simplex, the vertices in `A₀` have normal component `0`
  and the opposite face has compact image missing `W`, which persists under a small move;
* the moved map is injective on every simplex (`injOn_convexHull_of_relGeneric`: the fixed
  vertices span a face embedded by `F`, the free ones are generic over it);
* its singular set lies in a compact polyhedron of dimension `≤ 2p - d` (`exists_singSet_cover`,
  from the coincidence bound `relCoincDim` pulled back along the simplices).
-/

noncomputable section

open Set Finset Metric Module Geometry

namespace TopComb.HW

open MW.R2 (Cube CubeBd)

variable {p q d : ℕ}

/-- A point of the convex hull of a finset makes it nonempty. -/
theorem nonempty_of_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Finset E}
    {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) : s.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  simp [h] at hx

/-- A map affine on the simplices of a finite complex is piecewise affine on its space. -/
theorem isPiecewiseAffineOn_of_affOn {s : ℕ} {L : SimplicialComplex ℝ (Fin s → ℝ)}
    (hL : L.faces.Finite) {g : (Fin s → ℝ) → Fin d → ℝ} (hg : AffOn L g) :
    TauCeti.IsPiecewiseAffineOn g L.space := by
  have : Finite L.faces := hL.to_subtype
  choose G hG using fun t : L.faces => hg t t.2
  refine TauCeti.isPiecewiseAffineOn_of_finite (ι := L.faces)
    (C := fun t => convexHull ℝ ((t : Finset (Fin s → ℝ)) : Set (Fin s → ℝ)))
    (A := fun t => ⟨G t, (G t).continuous_of_finiteDimensional⟩)
    (fun t => (L.indep t.2).isConvexPolyhedron_convexHull) (fun x hx => ?_)
    fun t x hx => hG t hx.2
  obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx
  exact mem_iUnion.2 ⟨⟨t, ht⟩, hxt⟩

/-- A simplex of a complex in `ℝ^p` has at most `p + 1` vertices. -/
theorem card_le_of_mem_faces {L : SimplicialComplex ℝ (Fin p → ℝ)} {α : Finset (Fin p → ℝ)}
    (hα : α ∈ L.faces) : #α ≤ p + 1 := by
  have h2 := (L.indep hα).card_le_finrank_succ
  rw [Fintype.card_coe] at h2
  have h3 : finrank ℝ (vectorSpan ℝ (range ((↑) : α → Fin p → ℝ))) ≤ p :=
    (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
  omega

/-! ### The triangulation -/

/-- **A triangulation of the cube** on whose simplices `F` is affine, with the boundary sphere and a
compact subpolyhedron `A₀` full. -/
theorem exists_fillTri {F : (Fin p → ℝ) → Fin d → ℝ}
    (hF : TauCeti.IsPiecewiseAffineOn F (Cube p)) {A₀ : Set (Fin p → ℝ)}
    (hA₀ : IsCompactPolyhedron A₀) (hA₀c : A₀ ⊆ Cube p) :
    ∃ L : SimplicialComplex ℝ (Fin p → ℝ), Triangulates L (Cube p) ∧ AffOn L F ∧
      IsFullSub (CubeBd p) L ∧ IsFullSub A₀ L := by
  classical
  have hcube : IsCompactPolyhedron (Cube p) := (isCell_closedBall p).isCompactPolyhedron
  let Y : Fin 2 → Set (Fin p → ℝ) := ![CubeBd p, A₀]
  obtain ⟨K', hK', hsub, haff⟩ := hcube.exists_triangulation (ι := Fin 2) (Y := Y)
    (fun i => by fin_cases i; exacts [MW.L4.isCompactPolyhedron_sphere p, hA₀])
    (fun i => by fin_cases i; exacts [sphere_subset_closedBall, hA₀c]) (M := Unit)
    (f := fun _ => F) (fun _ => hF.isPLOn)
  obtain ⟨Kd, hKd, hsd, hJ⟩ := exists_derived_full_subdiv hK'.1
    (J' := fun i => subcomplexIn K' (Y i)) fun i => subcomplexIn_le _ _
  have hJs : ∀ i, (subcomplexIn K' (Y i)).space = Y i := fun i => (hsub i).2
  refine ⟨Kd, ⟨hKd.1, hKd.2.trans hK'.2⟩, fun s hs => ?_, ?_, ?_⟩
  · obtain ⟨t, ht, hst⟩ := hsd.exists_convexHull_subset hs
    obtain ⟨A, hA⟩ := haff t ht ()
    exact ⟨A.toAffineMap, hA.mono hst⟩
  · have h := hJ 0
    simp only [hJs] at h
    exact ⟨_, h.1, h.2⟩
  · have h := hJ 1
    simp only [hJs] at h
    exact ⟨_, h.1, h.2⟩

/-! ### Injectivity on the simplices -/

/-- **The moved map is injective on every simplex.** The values on the vertices in the full
subcomplex `S` are those of `f`, which is injective on `S`; the other values are generic relative
to them. -/
theorem injOn_convexHull_of_relGeneric (hpd : p < d) {L : SimplicialComplex ℝ (Fin p → ℝ)}
    {f g : (Fin p → ℝ) → Fin d → ℝ} (hfL : AffOn L f) (hgL : AffOn L g) {S : Set (Fin p → ℝ)}
    (hSfull : IsFullSub S L) (hfi : InjOn f S) (hfix : ∀ v ∈ L.vertices ∩ S, g v = f v)
    (hrel : RelGeneric (L.vertices ∩ S) (L.vertices \ (L.vertices ∩ S)) g)
    {α : Finset (Fin p → ℝ)} (hα : α ∈ L.faces) :
    InjOn g (convexHull ℝ (α : Set (Fin p → ℝ))) := by
  classical
  intro x hx y hy hxy
  obtain ⟨a, ha0, -, ha1, rfl⟩ := exists_weights hx
  obtain ⟨b, hb0, -, hb1, rfl⟩ := exists_weights hy
  set w : (Fin p → ℝ) → ℝ := fun e => a e - b e with hwdef
  set S₀ := α.filter (· ∈ S) with hS₀def
  set S₁ := α.filter (· ∉ S) with hS₁def
  have hU : S₀ ∪ S₁ = α := Finset.filter_union_filter_not_eq (· ∈ S) α
  have hdis : Disjoint S₀ S₁ := Finset.disjoint_filter_filter_not _ _ _
  have hw0 : ∑ e ∈ α, w e = 0 := by simp [w, Finset.sum_sub_distrib, ha1, hb1]
  have hwg : ∑ e ∈ α, w e • g e = 0 := by
    simp only [w, sub_smul, Finset.sum_sub_distrib]
    rw [← eq_sum_of_affOn hgL hα ha0 ha1, ← eq_sum_of_affOn hgL hα hb0 hb1, hxy, sub_self]
  have hcard := card_le_of_mem_faces hα
  have hsplit : #S₀ + #S₁ = #α := by rw [← Finset.card_union_of_disjoint hdis, hU]
  have hrank : finrank ℝ (vectorSpan ℝ (g '' (S₀ : Set (Fin p → ℝ)))) + #S₁ ≤ d := by
    rcases S₀.eq_empty_or_nonempty with h0 | hne
    · rw [h0, Finset.coe_empty, Set.image_empty, vectorSpan_empty, finrank_bot]
      omega
    · obtain ⟨c, hc⟩ : ∃ c, #S₀ = c + 1 := Nat.exists_eq_add_one.2 hne.card_pos
      have := finrank_vectorSpan_image_finset_le ℝ g S₀ hc
      rw [Finset.coe_image] at this
      omega
  have hS₁ := hrel S₀ S₁
    (fun e he => ⟨mem_vertices_of_mem hα (Finset.mem_filter.1 he).1, (Finset.mem_filter.1 he).2⟩)
    (fun e he => ⟨mem_vertices_of_mem hα (Finset.mem_filter.1 he).1,
      fun h => (Finset.mem_filter.1 he).2 h.2⟩) hdis hrank w (by rw [hU]; exact hw0)
    (by rw [hU]; exact hwg)
  have hsum : ∀ (M : Type) [AddCommGroup M] [Module ℝ M] (z : (Fin p → ℝ) → M),
      ∑ e ∈ α, w e • z e = ∑ e ∈ S₀, w e • z e := fun M _ _ z => by
    rw [← hU, Finset.sum_union hdis, Finset.sum_eq_zero (s := S₁) fun e he => by
      rw [hS₁ e he, zero_smul], add_zero]
  have hw0' : ∑ e ∈ S₀, w e = 0 := by
    have := hsum ℝ (fun _ => 1)
    simp only [smul_eq_mul, mul_one] at this
    rw [← this, hw0]
  have hwg' : ∑ e ∈ S₀, w e • f e = 0 := by
    rw [← hwg, hsum]
    exact Finset.sum_congr rfl fun e he => by
      rw [hfix e ⟨mem_vertices_of_mem hα (Finset.mem_filter.1 he).1,
        (Finset.mem_filter.1 he).2⟩]
  -- the fixed part vanishes
  have hv : ∑ e ∈ S₀, w e • e = 0 := by
    rcases S₀.eq_empty_or_nonempty with h0 | ⟨e₀, he₀⟩
    · rw [h0, Finset.sum_empty]
    obtain ⟨A, hA⟩ := hfL α hα
    have hsub : convexHull ℝ (S₀ : Set (Fin p → ℝ)) ⊆ convexHull ℝ (α : Set (Fin p → ℝ)) :=
      convexHull_mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
    have hS : convexHull ℝ (S₀ : Set (Fin p → ℝ)) ⊆ S :=
      hSfull.convexHull_subset hα (Finset.filter_subset _ _) fun e he => (Finset.mem_filter.1 he).2
    have hAinj : InjOn A (convexHull ℝ (S₀ : Set (Fin p → ℝ))) := fun u hu u' hu' h =>
      hfi (hS hu) (hS hu') (by rw [hA (hsub hu), hA (hsub hu'), h])
    have hrw : ∑ e ∈ S₀, w e • e = ∑ e ∈ S₀, w e • (e -ᵥ e₀) := by
      simp only [vsub_eq_sub, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw0',
        zero_smul, sub_zero]
    rw [hrw] at ⊢
    refine eq_zero_of_injOn_convexHull hAinj ?_ ?_
    · exact Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _
        (vsub_mem_vectorSpan ℝ (Finset.mem_coe.2 he) (Finset.mem_coe.2 he₀))
    · rw [map_sum]
      have h1 : ∀ e ∈ S₀, A.linear (w e • (e -ᵥ e₀)) = w e • f e - w e • A e₀ := fun e he => by
        rw [map_smul, AffineMap.linear_apply_vsub, vsub_eq_sub, smul_sub,
          hA (hsub (subset_convexHull ℝ _ (Finset.mem_coe.2 he)))]
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_smul, hw0', zero_smul,
        sub_zero, hwg']
  have : ∑ e ∈ α, a e • e - ∑ e ∈ α, b e • e = 0 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_smul]
    exact (hsum _ id).trans hv
  exact sub_eq_zero.1 this

/-! ### The singular set -/

/-- **The singular set lies in a compact polyhedron of dimension `≤ 2p - d`**, if the values of
the unequal coincidences of every two simplices have dimension `≤ #α + #β - 2 - d` and the map is
injective on every simplex. -/
theorem exists_singSet_cover {L : SimplicialComplex ℝ (Fin p → ℝ)} (hL : Triangulates L (Cube p))
    {g : (Fin p → ℝ) → Fin d → ℝ} (hgL : AffOn L g)
    (hginj : ∀ α ∈ L.faces, InjOn g (convexHull ℝ (α : Set (Fin p → ℝ))))
    (hZ : ∀ α ∈ L.faces, ∀ β ∈ L.faces,
      DimLE {z | ∃ x ∈ convexHull ℝ (α : Set (Fin p → ℝ)), ∃ y ∈ convexHull ℝ (β : Set _),
        x ≠ y ∧ g x = g y ∧ z = g x} ((#α : ℤ) + #β - 2 - d)) :
    ∃ T : Set (Fin p → ℝ), IsCompactPolyhedron T ∧ T ⊆ Cube p ∧
      DimLE T (2 * p - d) ∧ singSet g ⊆ T := by
  classical
  have : Finite L.faces := hL.1.to_subtype
  choose! G hG using hgL
  have hZ' : ∀ ab : L.faces × L.faces, ∃ (n : ℕ) (P : Fin n → AffineSubspace ℝ (Fin d → ℝ)),
      {z | ∃ x ∈ convexHull ℝ ((ab.1 : Finset (Fin p → ℝ)) : Set (Fin p → ℝ)),
        ∃ y ∈ convexHull ℝ ((ab.2 : Finset (Fin p → ℝ)) : Set (Fin p → ℝ)),
          x ≠ y ∧ g x = g y ∧ z = g x} ⊆ ⋃ i, (P i : Set (Fin d → ℝ)) ∧
      ∀ i, (finrank ℝ (P i).direction : ℤ) ≤
        (#(ab.1 : Finset (Fin p → ℝ)) : ℤ) + #(ab.2 : Finset (Fin p → ℝ)) - 2 - d :=
    fun ab => hZ ab.1 ab.1.2 ab.2 ab.2.2
  choose n P hZP hP using hZ'
  let piece : (Σ ab : L.faces × L.faces, Fin (n ab)) → Set (Fin p → ℝ) := fun i =>
    convexHull ℝ ((i.1.1 : Finset (Fin p → ℝ)) : Set (Fin p → ℝ)) ∩ G i.1.1 ⁻¹' (P i.1 i.2)
  have hspace : ∀ x ∈ Cube p, ∃ α ∈ L.faces, x ∈ convexHull ℝ (α : Set (Fin p → ℝ)) :=
    fun x hx => SimplicialComplex.mem_space_iff.1 (hL.2.symm ▸ hx)
  refine ⟨⋃ i, piece i, IsCompactPolyhedron.iUnion fun i => ?_,
    iUnion_subset fun i => inter_subset_left.trans (hL.2 ▸ L.convexHull_subset_space i.1.1.2),
    ?_, ?_⟩
  · have h := (isCell_of_mem_faces i.1.1.2).inter
      (isConvexPolyhedron_affineSubspace ((P i.1 i.2).comap (G i.1.1)))
    rw [AffineSubspace.coe_comap] at h
    exact h.isCompactPolyhedron
  · have hpiece : ∀ i, DimLE (piece i) (2 * p - d) := fun i => by
      have hinj : InjOn (G i.1.1) (convexHull ℝ ((i.1.1 : Finset (Fin p → ℝ)) :
          Set (Fin p → ℝ))) :=
        (hginj _ i.1.1.2).congr (hG _ i.1.1.2)
      refine (dimLE_convexHull_inter_preimage hinj (P i.1 i.2)).mono subset_rfl ?_
      have h1 := hP i.1 i.2
      have h2 := card_le_of_mem_faces i.1.1.2
      have h3 := card_le_of_mem_faces i.1.2.2
      omega
    exact (DimLE.biUnion Set.finite_univ fun i _ => hpiece i).mono (by simp) le_rfl
  · rintro s ⟨hs, s', hs', hne, hgs⟩
    obtain ⟨α, hα, hsα⟩ := hspace s hs
    obtain ⟨β, hβ, hs'β⟩ := hspace s' hs'
    have hz : g s ∈ {z | ∃ x ∈ convexHull ℝ (α : Set (Fin p → ℝ)),
        ∃ y ∈ convexHull ℝ (β : Set (Fin p → ℝ)), x ≠ y ∧ g x = g y ∧ z = g x} :=
      ⟨s, hsα, s', hs'β, Ne.symm hne, hgs.symm, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hZP (⟨α, hα⟩, ⟨β, hβ⟩) hz)
    refine mem_iUnion.2 ⟨⟨(⟨α, hα⟩, ⟨β, hβ⟩), i⟩, hsα, ?_⟩
    show G α s ∈ P (⟨α, hα⟩, ⟨β, hβ⟩) i
    rw [← hG α hα hsα]
    exact hi

/-! ### The perturbation -/

/-- **Relative general position of the filling** (first step). A proper PL map
`F : [-1,1]^p → [-1,1]^d` (`p < d`), injective on the boundary sphere and meeting `W = wDisk d q`
only on it, is moved rel the boundary sphere to a proper PL map `g` meeting `W` in the same
points, affine and injective on the simplices of a triangulation `L` of the cube with the sphere a
subcomplex, whose singular set lies in a compact polyhedron `T` of dimension `≤ 2p - d`. -/
theorem exists_injFill_gp (hpd : p < d) {F : (Fin p → ℝ) → Fin d → ℝ}
    (hF : TauCeti.IsPiecewiseAffineOn F (Cube p)) (hFp : MW.R2.IsProperMap F)
    (hFi : InjOn F (CubeBd p)) (hFW : ∀ u ∈ Cube p, F u ∈ wDisk d q → u ∈ CubeBd p) :
    ∃ (g : (Fin p → ℝ) → Fin d → ℝ) (L : SimplicialComplex ℝ (Fin p → ℝ)),
      Triangulates L (Cube p) ∧ (∃ J ≤ L, Triangulates J (CubeBd p)) ∧
      (∀ α ∈ L.faces, InjOn g (convexHull ℝ (α : Set (Fin p → ℝ))) ∧
        ∃ G : (Fin p → ℝ) →ᵃ[ℝ] (Fin d → ℝ), EqOn g G (convexHull ℝ (α : Set (Fin p → ℝ)))) ∧
      TauCeti.IsPiecewiseAffineOn g (Cube p) ∧ EqOn g F (CubeBd p) ∧ MW.R2.IsProperMap g ∧
      (∀ u ∈ Cube p, g u ∈ wDisk d q ↔ F u ∈ wDisk d q) ∧
      ∃ T : Set (Fin p → ℝ), IsCompactPolyhedron T ∧ T ⊆ Cube p ∧
        DimLE T (2 * p - d) ∧ singSet g ⊆ T := by
  classical
  set A₀ : Set (Fin p → ℝ) := Cube p ∩ F ⁻¹' wDisk d q with hA₀def
  have hA₀ : IsCompactPolyhedron A₀ := (isCell_closedBall p).isCompactPolyhedron.inter_preimage
    hF.isPLOn (isCompactPolyhedron_wDisk d q)
  obtain ⟨L, hL, hfL, hSfull, hAfull⟩ := exists_fillTri hF hA₀ inter_subset_left
  have hLf : L.faces.Finite := hL.1
  have hLsp : L.space = Cube p := hL.2
  have hspace : ∀ x ∈ Cube p, ∃ α ∈ L.faces, x ∈ convexHull ℝ (α : Set (Fin p → ℝ)) :=
    fun x hx => SimplicialComplex.mem_space_iff.1 (hLsp.symm ▸ hx)
  have hvc : ∀ v ∈ L.vertices, v ∈ Cube p := fun v hv => hLsp ▸ L.vertices_subset_space hv
  have hconv : ∀ α ∈ L.faces, convexHull ℝ (α : Set (Fin p → ℝ)) ⊆ Cube p := fun α hα =>
    hLsp ▸ L.convexHull_subset_space hα
  -- the margin at the interior vertices
  set Vi := {v ∈ L.vertices | v ∉ CubeBd p} with hVidef
  have hVi : Vi.Finite := (finite_vertices hLf).subset (sep_subset _ _)
  have hFint : ∀ v ∈ Vi, ‖F v‖ < 1 := fun v hv => by
    have hv1 := mem_closedBall_zero_iff.1 (hFp.2.1 (hvc v hv.1))
    exact lt_of_le_of_ne hv1 fun h =>
      hv.2 ((hFp.2.2 v (hvc v hv.1)).1 (mem_sphere_zero_iff_norm.2 h))
  obtain ⟨δ₁, hδ₁, hδ₁v⟩ : ∃ δ > 0, ∀ v ∈ Vi, δ ≤ 1 - ‖F v‖ := by
    have := hVi.to_subtype
    obtain ⟨δ, hδ, h⟩ := exists_pos_forall_of_finite (ι := Vi) (fun v δ => δ ≤ 1 - ‖F v‖)
      (fun _ _ _ _ h1 h2 => h1.trans h2) fun v => ⟨1 - ‖F v‖, by linarith [hFint v v.2], le_rfl⟩
    exact ⟨δ, hδ, fun v hv => h ⟨v, hv⟩⟩
  -- the margin from `W` on the faces opposite to `A₀`
  have hWcl : IsClosed (coordSub d q) := (isConvexPolyhedron_coordSub d q).isClosed
  obtain ⟨δ₂, hδ₂, hδ₂W⟩ : ∃ δ > 0, ∀ α ∈ L.faces,
      ∀ y ∈ convexHull ℝ ((α.filter (· ∉ A₀) : Finset (Fin p → ℝ)) : Set (Fin p → ℝ)),
        ∀ z : Fin d → ℝ, dist z (F y) < δ → z ∉ coordSub d q := by
    have : Finite L.faces := hLf.to_subtype
    have hone : ∀ α : L.faces, ∃ δ > 0, ∀ y ∈ convexHull ℝ (((α : Finset (Fin p → ℝ)).filter
        (· ∉ A₀) : Finset (Fin p → ℝ)) : Set (Fin p → ℝ)), ∀ z : Fin d → ℝ, dist z (F y) < δ →
          z ∉ coordSub d q := fun α => by
      set j := (α : Finset (Fin p → ℝ)).filter (· ∉ A₀) with hjdef
      have hjc : convexHull ℝ (j : Set (Fin p → ℝ)) ⊆ Cube p :=
        (convexHull_mono (Finset.coe_subset.2 (Finset.filter_subset _ _))).trans (hconv α α.2)
      have hK : IsCompact (F '' convexHull ℝ (j : Set (Fin p → ℝ))) :=
        (Set.Finite.isCompact_convexHull (𝕜 := ℝ) j.finite_toSet).image_of_continuousOn
          (hFp.1.mono hjc)
      have hdisj : F '' convexHull ℝ (j : Set (Fin p → ℝ)) ⊆ (coordSub d q)ᶜ := by
        rintro _ ⟨y, hy, rfl⟩ hyW
        have hyA : y ∈ A₀ := ⟨hjc hy, hFp.2.1 (hjc hy), hyW⟩
        have hjL : j ∈ L.faces := L.down_closed α.2 (Finset.filter_subset _ _)
          (nonempty_of_mem_convexHull hy)
        obtain ⟨τ, hτj, hτA, hyτ⟩ := hAfull.exists_face hjL hy hyA
        obtain ⟨w, hw⟩ := nonempty_of_mem_convexHull hyτ
        exact (Finset.mem_filter.1 (hτj hw)).2 (hτA w hw)
      obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hWcl.isOpen_compl hdisj
      exact ⟨δ, hδ, fun y hy z hz =>
        hsub (mem_thickening_iff.2 ⟨F y, mem_image_of_mem F hy, hz⟩)⟩
    obtain ⟨δ, hδ, h⟩ := exists_pos_forall_of_finite (ι := L.faces)
      (fun α δ => ∀ y ∈ convexHull ℝ (((α : Finset (Fin p → ℝ)).filter (· ∉ A₀) :
        Finset (Fin p → ℝ)) : Set (Fin p → ℝ)), ∀ z : Fin d → ℝ, dist z (F y) < δ →
          z ∉ coordSub d q)
      (fun _ _ _ _ hle hP y hy z hz => hP y hy z (hz.trans_le hle)) hone
    exact ⟨δ, hδ, fun α hα => h ⟨α, hα⟩⟩
  -- the perturbation
  set ε := min δ₁ δ₂ with hεdef
  have hε : 0 < ε := lt_min hδ₁ hδ₂
  set V₀ : Set (Fin p → ℝ) := L.vertices ∩ CubeBd p with hV₀def
  obtain ⟨g, hgL, hfix, hrel, hvg, hvert, hdist⟩ :=
    exists_relGeneric_vertexGeneric_approx hLf hfL (V₀ := V₀) inter_subset_left hε
  -- `g = F` on the sphere
  have hgF : EqOn g F (CubeBd p) := fun x hx => by
    obtain ⟨σ, hσ, hxσ⟩ := hspace x (sphere_subset_closedBall hx)
    obtain ⟨τ, hτσ, hτS, hxτ⟩ := hSfull.exists_face hσ hxσ hx
    have hτ : τ ∈ L.faces := L.down_closed hσ hτσ (nonempty_of_mem_convexHull hxτ)
    obtain ⟨a, ha0, -, ha1, rfl⟩ := exists_weights hxτ
    rw [eq_sum_of_affOn hgL hτ ha0 ha1, eq_sum_of_affOn hfL hτ ha0 ha1]
    exact Finset.sum_congr rfl fun e he => by rw [hfix e ⟨mem_vertices_of_mem hτ he, hτS e he⟩]
  -- vertex values
  have hgv1 : ∀ v ∈ L.vertices, ‖g v‖ ≤ 1 ∧ (v ∉ CubeBd p → ‖g v‖ < 1) := fun v hv => by
    by_cases hvS : v ∈ CubeBd p
    · rw [hfix v ⟨hv, hvS⟩]
      exact ⟨mem_closedBall_zero_iff.1 (hFp.2.1 (hvc v hv)), fun h => absurd hvS h⟩
    · have h1 := hvert v hv
      have h2 := hδ₁v v ⟨hv, hvS⟩
      have h3 : ε ≤ δ₁ := min_le_left _ _
      have h4 : ‖g v‖ ≤ ‖F v‖ + ‖g v - F v‖ := by
        calc ‖g v‖ = ‖F v + (g v - F v)‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      have : ‖g v‖ < 1 := by linarith
      exact ⟨this.le, fun _ => this⟩
  -- the cube goes into the cube, the open cube into the open cube
  have hgmaps : ∀ x ∈ Cube p, ‖g x‖ ≤ 1 ∧ (x ∉ CubeBd p → ‖g x‖ < 1) := fun x hx => by
    obtain ⟨σ, hσ, hxσ⟩ := hspace x hx
    obtain ⟨a, ha0, -, ha1, rfl⟩ := exists_weights hxσ
    rw [eq_sum_of_affOn hgL hσ ha0 ha1]
    refine ⟨mem_closedBall_zero_iff.1 ((convex_closedBall (0 : Fin d → ℝ) 1).sum_mem
      (fun e _ => ha0 e) ha1 fun e he => mem_closedBall_zero_iff.2
        (hgv1 e (mem_vertices_of_mem hσ he)).1), fun hxS => ?_⟩
    by_cases hall : ∀ e ∈ σ, ¬ e ∈ CubeBd p → a e = 0
    · exfalso
      obtain ⟨τ, hτσ, hτS, hxτ⟩ := exists_face_of_weights (p := (· ∈ CubeBd p))
        (fun e _ => ha0 e) ha1 rfl hall
      exact hxS (hSfull.convexHull_subset hσ hτσ hτS hxτ)
    · push Not at hall
      obtain ⟨e, he, heS, hae⟩ := hall
      exact norm_sum_lt_one (fun e _ => ha0 e) ha1
        (fun e he => (hgv1 e (mem_vertices_of_mem hσ he)).1) he
        (lt_of_le_of_ne (ha0 e) (Ne.symm hae)) ((hgv1 e (mem_vertices_of_mem hσ he)).2 heS)
  have hgPL : TauCeti.IsPiecewiseAffineOn g (Cube p) := hLsp ▸ isPiecewiseAffineOn_of_affOn hLf hgL
  have hgp : MW.R2.IsProperMap g := by
    refine ⟨hgPL.continuousOn, fun x hx => mem_closedBall_zero_iff.2 (hgmaps x hx).1,
      fun x hx => ⟨fun h => by_contra fun hxS => ?_, fun h => ?_⟩⟩
    · exact (ne_of_lt ((hgmaps x hx).2 hxS)) (mem_sphere_zero_iff_norm.1 h)
    · rw [hgF h]; exact (hFp.2.2 x hx).2 h
  -- the contact with `W` (the normal-component argument)
  have hgW : ∀ u ∈ Cube p, g u ∈ wDisk d q ↔ F u ∈ wDisk d q := fun u hu => by
    refine ⟨fun hW => ?_, fun hW => by rwa [hgF (hFW u hu hW)]⟩
    by_cases huS : u ∈ CubeBd p
    · rwa [← hgF huS]
    exfalso
    obtain ⟨σ, hσ, huσ⟩ := hspace u hu
    obtain ⟨a, ha0, -, ha1, rfl⟩ := exists_weights huσ
    set j := σ.filter (· ∉ A₀) with hjdef
    set m := ∑ e ∈ j, a e with hmdef
    have hm : 0 < m := by
      rcases (Finset.sum_nonneg (fun e _ => ha0 e) : (0 : ℝ) ≤ m).lt_or_eq with h | h
      · exact h
      exfalso
      have hz : ∀ e ∈ σ, ¬ e ∈ A₀ → a e = 0 := fun e he heA =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => ha0 e)).1 h.symm e
          (Finset.mem_filter.2 ⟨he, heA⟩)
      obtain ⟨τ, hτσ, hτA, hxτ⟩ := exists_face_of_weights (p := (· ∈ A₀))
        (fun e _ => ha0 e) ha1 rfl hz
      have h1 := hAfull.convexHull_subset hσ hτσ hτA hxτ
      exact huS (hFW _ h1.1 h1.2)
    set y := ∑ e ∈ j, (a e / m) • e with hydef
    have hy1 : ∑ e ∈ j, a e / m = 1 := by rw [← Finset.sum_div, div_self hm.ne']
    have hy : y ∈ convexHull ℝ (j : Set (Fin p → ℝ)) :=
      (convex_convexHull ℝ _).sum_mem (fun e _ => div_nonneg (ha0 e) hm.le) hy1
        fun e he => subset_convexHull ℝ _ he
    have hjL : j ∈ L.faces := L.down_closed hσ (Finset.filter_subset _ _)
      (nonempty_of_mem_convexHull hy)
    have hyL : y ∈ L.space := L.convexHull_subset_space hjL hy
    have hgy : g y ∉ coordSub d q :=
      hδ₂W σ hσ y hy (g y) ((hdist y hyL).trans_le (min_le_right _ _))
    have hgy' : ∃ i : Fin d, q ≤ (i : ℕ) ∧ g y i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hgy hcon
    obtain ⟨i, hi, hyi⟩ := hgy'
    apply hyi
    have hA0 : ∀ e ∈ σ, e ∈ A₀ → g e i = 0 := fun e he heA => by
      rw [hfix e ⟨mem_vertices_of_mem hσ he, hFW e heA.1 heA.2⟩]
      exact heA.2.2 i hi
    have h1 : ∑ e ∈ σ, a e * g e i = 0 := by
      have := hW.2 i hi
      rw [eq_sum_of_affOn hgL hσ ha0 ha1, Finset.sum_apply] at this
      simpa using this
    have h2 : ∑ e ∈ σ, a e * g e i = ∑ e ∈ j, a e * g e i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e he => ?_
      by_cases h : e ∈ A₀
      · simp [h, hA0 e he h]
      · simp [h]
    have h3 : g y i = ∑ e ∈ j, (a e / m) * g e i := by
      rw [hydef, eq_sum_of_affOn hgL hjL (fun e => div_nonneg (ha0 e) hm.le) hy1,
        Finset.sum_apply]
      simp
    rw [h3]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, ← h2, h1, zero_div]
  -- injectivity on the simplices
  have hginj : ∀ α ∈ L.faces, InjOn g (convexHull ℝ (α : Set (Fin p → ℝ))) := fun α hα =>
    injOn_convexHull_of_relGeneric hpd hfL hgL hSfull hFi hfix hrel hα
  -- the singular set
  have hinjV : InjOn g (⋃ α ∈ L.faces, ⋃ (_ : (α : Set (Fin p → ℝ)) ⊆ V₀),
      convexHull ℝ (α : Set (Fin p → ℝ))) := by
    have hsub : (⋃ α ∈ L.faces, ⋃ (_ : (α : Set (Fin p → ℝ)) ⊆ V₀),
        convexHull ℝ (α : Set (Fin p → ℝ))) ⊆ CubeBd p := by
      intro x hx
      obtain ⟨α, hα, hx⟩ := mem_iUnion₂.1 hx
      obtain ⟨hαV, hxα⟩ := mem_iUnion.1 hx
      exact hSfull.convexHull_subset hα subset_rfl (fun e he => (hαV he).2) hxα
    exact ((hFi.mono hsub).congr fun x hx => (hgF (hsub hx)).symm)
  have hZ := relCoincDim (Fin p → ℝ) d L g V₀ hLf hgL inter_subset_left hinjV hrel hvg
  obtain ⟨T, hT, hTc, hTdim, hST⟩ := exists_singSet_cover hL hgL hginj hZ
  obtain ⟨J, hJ, hJL⟩ := hSfull
  exact ⟨g, L, hL, ⟨J, hJL.1, hJ⟩, fun α hα => ⟨hginj α hα, hgL α hα⟩, hgPL, hgF, hgp, hgW,
    T, hT, hTc, hTdim, hST⟩

end TopComb.HW
