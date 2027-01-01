module

public import TopComb.HomologicalConnectivity.PartialTransversals
public import TopComb.PolytopeTverberg.Affine.ContactSpaces
public import TopComb.PolytopeTverberg.Affine.SimplicialSpheres

/-!
# Zeros of test maps on deleted joins of simplicial spheres

Let `S` be a finite geometric simplicial complex with affinely independent vertices whose space is a
sphere of dimension `N - 1`, `N ≥ 2`, and let `Φ` be an affine map from the `r`-fold join to a
Euclidean space `V` of dimension `N`, `r ≥ 3`, with `Φ₁(v) + ⋯ + Φ_r(v) = 0` at the vertices.

* `TopComb.PolytopeTverberg.simplexIncidenceSpace`: the pairs `(z, y)` with `z` in a face `G` of the
  deleted join of a simplex `L` and a unit vector `y` that is nonnegative on `Φ(G)`.
* `TopComb.PolytopeTverberg.isIso_pointCohomologyMap_fibre_simplexIncidenceSpace`: **the fibres of
  this space over the unit vectors have the cohomology of a point in the degrees below `N - 1`**, if
  `L` has `N` vertices (Lemma 3.3 of arXiv:2609.12483, simplicial-ball case). The fibre over `y` is
  the join of the `N` discrete sets `W_v(y)` of the copies of the vertices `v` of `L` on which `y`
  is nonnegative.
* `TopComb.PolytopeTverberg.zero_mem_image_deletedJoin_of_sphere`: **`Φ` has a zero on the deleted
  join** of `S` (Theorem 2.1 of arXiv:2609.12483, simplicial-ball case, with `S = ∂P`).

## References

* S. Avvakumov, R. Karasev, *The affine Tverberg theorem revisited*, arXiv:2609.12483, Sections 2–4.
-/

@[expose] public section

open Set Convex Module CategoryTheory TauCeti TopComb.Polytopes TopComb.Cech
open scoped RealInnerProductSpace

namespace TopComb.PolytopeTverberg

section Vertices

variable {ι : Type*} [DecidableEq ι] {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The join of the convex hulls of sets is the convex hull of the copies of the sets. -/
theorem joinHull_convexHull (s : ι → Set E) :
    joinHull (fun i => convexHull ℝ (s i)) = convexHull ℝ (⋃ i, joinIncl i '' s i) := by
  refine (convexHull_min (iUnion_subset fun i => ?_) (convex_convexHull ℝ _)).antisymm
    (convexHull_mono (iUnion_mono fun i => image_mono (subset_convexHull ℝ _)))
  rw [AffineMap.image_convexHull]
  exact convexHull_mono (subset_iUnion (fun i => joinIncl i '' s i) i)

/-- The copies of the points of an affinely independent set in a join are affinely independent. -/
theorem affineIndependent_joinIncl [Fintype ι] {L : Finset E}
    (hL : AffineIndependent ℝ ((↑) : L → E)) :
    AffineIndependent ℝ fun p : ι × L => joinIncl p.1 (p.2 : E) := by
  classical
  rw [affineIndependent_iff_of_fintype]
  intro w hw h0
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at h0
  have h1 : ∀ i, ∑ v : L, w (i, v) • ((1 : ℝ), (v : E)) = 0 := fun i => by
    have h2 := congrFun h0 i
    rw [Fintype.sum_prod_type, Finset.sum_apply, Finset.sum_eq_single i] at h2
    · simpa [Finset.sum_apply] using h2
    · intro j _ hj
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [Pi.smul_apply, joinIncl_apply_of_ne hj.symm, smul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  rintro ⟨i, v⟩
  have h2 := congrArg Prod.fst (h1 i)
  have h3 := congrArg Prod.snd (h1 i)
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
    Prod.fst_zero, Prod.snd_zero] at h2 h3
  exact affineIndependent_iff.1 hL Finset.univ (fun v => w (i, v)) h2 h3 v (Finset.mem_univ v)

end Vertices

section Fibres

universe u

variable {ι E V : Type u} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The faces of a simplex with the vertex set `L`: the convex hulls of its subsets. -/
def simplexFaces (L : Finset E) : Set (Set E) :=
  {F | ∃ s : Finset E, s ⊆ L ∧ F = convexHull ℝ (s : Set E)}

variable (ι) in
/-- **The incidence space of the deleted join of a simplex**: the union of the sets `G × {y | y ≥ 0
on Φ(G)}`, where `G` is a face of the deleted join of the simplex `L` and `y` a unit vector. -/
def simplexIncidenceSpace (L : Finset E) (Φ : JoinSpace ι E → V) : Set (JoinSpace ι E × V) :=
  incidenceSpace (deletedJoinFaces ι (simplexFaces L)) Φ

open Classical in
/-- The copies of the vertices of `L` in the join on which `y` is nonnegative. -/
noncomputable def nonnegVertices (L : Finset E) (Φ : JoinSpace ι E → V) (y : V) :
    Finset (JoinSpace ι E) :=
  ((Finset.univ ×ˢ L).image fun p => joinIncl p.1 p.2).filter fun z => 0 ≤ ⟪y, Φ z⟫

theorem mem_nonnegVertices {L : Finset E} {Φ : JoinSpace ι E → V} {y : V} {z : JoinSpace ι E} :
    z ∈ nonnegVertices L Φ y ↔ (∃ i, ∃ v ∈ L, joinIncl i v = z) ∧ 0 ≤ ⟪y, Φ z⟫ := by
  simp only [nonnegVertices, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, true_and, Prod.exists]

/-- The fibre of the incidence space as a geometric complex: the join of the sets of the copies of
the vertices `v` of `L` on which `y` is nonnegative. -/
theorem exists_space_eq_fibre {L : Finset E} (hL : AffineIndependent ℝ ((↑) : L → E))
    (Φ : JoinSpace ι E →ᵃ[ℝ] V) {y : V} (hy : y ∈ Metric.sphere (0 : V) 1) :
    ∃ Z : Geometry.SimplicialComplex ℝ (JoinSpace ι E), Z.toPreAbstractSimplicialComplex =
        partialTransversals (joinProj ι E) (nonnegVertices L Φ y) ∧
      Z.space = {z | (z, y) ∈ simplexIncidenceSpace ι L Φ} := by
  classical
  have hind : AffineIndependent ℝ ((↑) : (⋃ s ∈ (partialTransversals (joinProj ι E)
      (nonnegVertices L Φ y)).faces, (s : Set (JoinSpace ι E))) → JoinSpace ι E) := by
    refine (affineIndependent_joinIncl (ι := ι) hL).range.mono fun z hz => ?_
    simp only [mem_iUnion, Finset.mem_coe] at hz
    obtain ⟨s, hs, hz⟩ := hz
    obtain ⟨⟨i, v, hv, rfl⟩, -⟩ := mem_nonnegVertices.1 (hs.2.1 hz)
    exact ⟨(i, ⟨v, hv⟩), rfl⟩
  refine ⟨Geometry.SimplicialComplex.ofAffineIndependent _ hind, rfl, ?_⟩
  ext z
  rw [Geometry.SimplicialComplex.mem_space_iff, mem_ofPred_eq, simplexIncidenceSpace,
    mem_incidenceSpace]
  constructor
  · rintro ⟨s, ⟨hne, hsW, hinj⟩, hz⟩
    -- the parts of `s` in the factors
    let t : ι → Finset E := fun i => L.filter fun v => joinIncl i v ∈ s
    have ht : (⋃ i, joinIncl i '' (t i : Set E)) = (s : Set (JoinSpace ι E)) := by
      ext w
      simp only [mem_iUnion, mem_image, Finset.mem_coe, t, Finset.mem_filter]
      constructor
      · rintro ⟨i, v, ⟨-, hv⟩, rfl⟩
        exact hv
      · intro hw
        obtain ⟨⟨i, v, hv, rfl⟩, -⟩ := mem_nonnegVertices.1 (hsW hw)
        exact ⟨i, v, ⟨hv, hw⟩, rfl⟩
    refine ⟨convexHull ℝ (s : Set (JoinSpace ι E)), ⟨fun i => convexHull ℝ (t i : Set E),
      fun i => ⟨t i, Finset.filter_subset _ _, rfl⟩, fun i j hij => ?_, ?_⟩, hz, hy, ?_⟩
    · have h1 : Disjoint (t i) (t j) := Finset.disjoint_left.2 fun v hi hj => by
        have h2 := hinj (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
          (by rw [joinProj_joinIncl, joinProj_joinIncl])
        have h3 := congrArg Prod.fst (congrFun h2 i)
        rw [joinIncl_apply_same, joinIncl_apply_of_ne hij] at h3
        exact one_ne_zero h3
      rw [disjoint_iff_inter_eq_empty, ← AffineIndependent.convexHull_inter (s := L) hL
        (Finset.filter_subset _ _) (Finset.filter_subset _ _), ← Finset.coe_inter,
        Finset.disjoint_iff_inter_eq_empty.1 h1, Finset.coe_empty, convexHull_empty]
    · rw [joinHull_convexHull, ht]
    · have h1 : Convex ℝ {w | 0 ≤ ⟪y, Φ w⟫} :=
        (convex_Ici (𝕜 := ℝ) (0 : ℝ)).affine_preimage (innerFunctional Φ y)
      exact fun w hw => convexHull_min
        (fun w hw => (mem_nonnegVertices.1 (hsW hw)).2) h1 hw
  · rintro ⟨_, ⟨F, hF, hd, rfl⟩, hz, hy'⟩
    choose t htL hFt using hF
    obtain rfl : F = fun i => convexHull ℝ (t i : Set E) := funext hFt
    let s : Finset (JoinSpace ι E) := Finset.univ.biUnion fun i => (t i).image (joinIncl i)
    have hs : (s : Set (JoinSpace ι E)) = ⋃ i, joinIncl i '' (t i : Set E) := by simp [s]
    have hz' : z ∈ convexHull ℝ (s : Set (JoinSpace ι E)) := by
      rw [hs, ← joinHull_convexHull]
      exact hz
    refine ⟨s, ⟨?_, fun w hw => ?_, ?_⟩, hz'⟩
    · exact Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨z, hz'⟩)
    · obtain ⟨i, -, hw⟩ := Finset.mem_biUnion.1 hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
      exact mem_nonnegVertices.2 ⟨⟨i, v, htL i hv, rfl⟩,
        hy'.2 _ (joinIncl_mem_joinHull (F := fun i => convexHull ℝ (t i : Set E))
          (subset_convexHull ℝ _ hv))⟩
    · rw [hs]
      rintro _ hw _ hw' h
      obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.1 hw
      obtain ⟨j, v', hv', rfl⟩ := mem_iUnion.1 hw'
      rw [joinProj_joinIncl, joinProj_joinIncl] at h
      subst h
      by_cases hij : i = j
      · rw [hij]
      · exact absurd (subset_convexHull ℝ _ hv')
          (disjoint_left.1 (hd i j hij) (subset_convexHull ℝ _ hv))

/-- Every vertex of `L` has a copy on which `y` is nonnegative, by the diagonal relation. -/
theorem image_nonnegVertices [Nonempty ι] [DecidableEq E] {L : Finset E}
    {Φ : JoinSpace ι E → V} (hΦ : ∀ v ∈ L, ∑ i, Φ (joinIncl i v) = 0) (y : V) :
    (nonnegVertices L Φ y).image (joinProj ι E) = L := by
  ext v
  rw [Finset.mem_image]
  constructor
  · rintro ⟨_, hw, rfl⟩
    obtain ⟨⟨i, v, hv, rfl⟩, -⟩ := mem_nonnegVertices.1 hw
    rwa [joinProj_joinIncl]
  · intro hv
    obtain ⟨i, hi⟩ : ∃ i, 0 ≤ ⟪y, Φ (joinIncl i v)⟫ := by
      by_contra! h
      have h1 : ∑ i, ⟪y, Φ (joinIncl i v)⟫ < 0 :=
        Finset.sum_neg (fun i _ => h i) Finset.univ_nonempty
      rw [← inner_sum, hΦ v hv, inner_zero_right] at h1
      exact lt_irrefl _ h1
    exact ⟨_, mem_nonnegVertices.2 ⟨⟨i, v, hv, rfl⟩, hi⟩, joinProj_joinIncl i v⟩

end Fibres

/-- **Acyclicity of the fibres** (Lemma 3.3 (II) of arXiv:2609.12483, simplicial-ball case). Let
`L` be a simplex with `N` vertices, and `Φ` an affine map from the join of `r ≥ 1` copies of its
space to a Euclidean space with `Φ₁(v) + ⋯ + Φ_r(v) = 0` at the vertices of `L`. The fibres of the
incidence space over the unit vectors have the Čech cohomology of a point in the degrees below
`N - 1`, with coefficients in a field. -/
theorem isIso_pointCohomologyMap_fibre_simplexIncidenceSpace {k : Type} [Field k]
    {ι E V : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L : Finset E} (hL : AffineIndependent ℝ ((↑) : L → E)) {Φ : JoinSpace ι E →ᵃ[ℝ] V}
    (hΦ : ∀ v ∈ L, ∑ i, Φ (joinIncl i v) = 0) {y : V} (hy : y ∈ Metric.sphere (0 : V) 1) {n : ℕ}
    (hn : n + 1 < L.card) :
    IsIso (pointCohomologyMap ↥{z | (z, y) ∈ simplexIncidenceSpace ι L Φ}
      (Smith.fieldCoeff.{0, 0} k) n) := by
  classical
  obtain ⟨Z, hZ, hZy⟩ := exists_space_eq_fibre hL Φ hy
  have hfin : Z.faces.Finite := by
    have h1 : Z.faces = (partialTransversals (joinProj ι E) (nonnegVertices L Φ y)).faces :=
      congrArg PreAbstractSimplicialComplex.faces hZ
    rw [h1]
    exact ((nonnegVertices L Φ y).powerset.finite_toSet).subset
      fun s hs => Finset.mem_coe.2 (Finset.mem_powerset.2 hs.2.1)
  have hac := isAcyclicBelow_partialTransversals k (joinProj ι E) (nonnegVertices L Φ y)
  rw [← hZ, image_nonnegVertices hΦ, show L.card = (L.card - 1) + 1 by omega] at hac
  exact isIso_pointCohomologyMap_of_space hfin hac (.setCongr hZy) (by omega)

/-- **Zeros of test maps on the deleted join of a simplicial sphere** (Theorem 2.1 of
arXiv:2609.12483, simplicial-ball case, for `S = ∂P`). Let `S` be a finite geometric simplicial
complex with affinely independent vertices whose space is homeomorphic to the unit sphere of `ℝ^N`,
`N ≥ 2`, and let `r ≥ 3`. Let `Φ` be an affine map from the join of `r` copies of the space of `S`
to a Euclidean space of dimension `N` with `Φ₁(v) + ⋯ + Φ_r(v) = 0` at the vertices `v` of `S`. Then
`Φ` has a zero on the deleted join of `S`. -/
theorem zero_mem_image_deletedJoin_of_sphere {ι E V : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {S : Geometry.SimplicialComplex ℝ E}
    (hr : 3 ≤ Fintype.card ι) (hS : S.faces.Finite)
    (hind : AffineIndependent ℝ ((↑) : S.vertices → E)) {N : ℕ} (hN : 2 ≤ N)
    (e : S.space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (hV : finrank ℝ V = N)
    {Φ : JoinSpace ι E →ᵃ[ℝ] V} (hΦ : ∀ v ∈ S.vertices, ∑ i, Φ (joinIncl i v) = 0) :
    0 ∈ Φ '' deletedJoin ι (simplexFamily S) := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have h𝓕 := isFaceFamily_simplexFamily hS
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨L, hL, hLc⟩ : ∃ L ∈ S.faces, L.card = n + 1 := by
    obtain ⟨x, hx⟩ : S.space.Nonempty :=
      ⟨_, (e.symm ⟨EuclideanSpace.single 0 1, by simp⟩).2⟩
    obtain ⟨s, hs, -⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨t, ht, -, htc⟩ := exists_card_eq_of_space_homeomorph_sphere hS e hs
    exact ⟨t, ht, htc⟩
  have hLv : ∀ v ∈ L, v ∈ S.vertices := fun v hv =>
    S.down_closed hL (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  have hsub : simplexFaces L ⊆ simplexFamily S := by
    rintro _ ⟨s, hs, rfl⟩
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact mem_simplexFamily_iff.2 ⟨∅, .inl rfl, rfl⟩
    · exact convexHull_mem_simplexFamily (S.down_closed hL hs hne)
  have hsub' : deletedJoinFaces ι (simplexFaces L) ⊆ deletedJoinFaces ι (simplexFamily S) := by
    rintro _ ⟨F, hF, hd, rfl⟩
    exact ⟨F, fun i => hsub (hF i), hd, rfl⟩
  have hfam := h𝓕.deletedJoinFaces (ι := ι)
  have hD := subsingleton_cohomology_of_isIso_pointCohomologyMap
    (Smith.fieldCoeff.{0, 0} (ZMod 2)) (show 0 < n by omega)
    (isIso_pointCohomologyMap_deletedJoin_of_sphere (k := ZMod 2) hr hS hind (by omega) e
      (Nat.lt_succ_self n))
  refine zero_mem_image_deletedJoin_of_isIso_fibres (k := ZMod 2) h𝓕
    (fun _ _ => ⟨Φ, eqOn_refl _ _⟩) (by omega) hV hD (Y := simplexIncidenceSpace ι L Φ) ?_ ?_
    fun y hy j hj => ?_
  · exact (isCompact_incidenceSpace (hfam.finite.subset hsub')
      fun G hG => (hfam.isPolytope G (hsub' hG)).isCompact).isClosed
  · exact biUnion_subset_biUnion_left hsub'
  · exact isIso_pointCohomologyMap_fibre_simplexIncidenceSpace (S.indep hL)
      (fun v hv => hΦ v (hLv v hv)) hy (by omega)

end TopComb.PolytopeTverberg
