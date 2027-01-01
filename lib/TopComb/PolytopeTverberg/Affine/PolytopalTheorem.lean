module

public import TopComb.HomologicalConnectivity.ShellableGluing
public import TopComb.PolytopeTverberg.Affine.ContactSpaces
public import TopComb.PolytopeTverberg.Affine.FibreMaxSubdivisions
public import TopComb.PolytopeTverberg.Affine.LocalAcyclicity
public import TopComb.PolytopeTverberg.Affine.Reductions

/-!
# The affine Tverberg theorem for polytopes

Let `d ≥ 1`, `r ≥ 2` and `N = (d + 1) (r - 1)`. For every polytope `P` of dimension `N` and every
affine map `φ : P → ℝ^d` there are `r` pairwise disjoint proper faces of `P` whose images under `φ`
have a common point. This was conjectured by I. Bárány, G. Kalai and H. Tverberg. The number `r` is
not assumed to be a prime power.

* `TopComb.PolytopeTverberg.isIso_pointCohomologyMap_fibre_contactSpace`: the fibres of the contact
  space have the Čech cohomology of a point in the degrees below `dim P` (Lemma 3.3 (II) of
  arXiv:2609.12483, polytopal case). The fibre is glued from the sets `D ∩ F_C`, where `C` runs over
  the maximal cells of a regular subdivision of `P`.
* `TopComb.PolytopeTverberg.zero_mem_image_deletedJoin`: **zeros of test maps** (Theorem 2.1 of
  arXiv:2609.12483, polytopal case).
* `TopComb.PolytopeTverberg.exists_disjoint_proper_faces`: **the affine Tverberg theorem for
  polytopes** (Theorem 1.1 of arXiv:2609.12483, polytopal case).

## References

* S. Avvakumov, R. Karasev, *The affine Tverberg theorem revisited*, arXiv:2609.12483.
* I. Bárány, G. Kalai, *Helly-type problems*, Bull. Amer. Math. Soc. 59 (2022), 471–502.
-/

@[expose] public section

open Set Convex Module CategoryTheory TauCeti TopComb.Polytopes TopComb.Cech TopComb.CellShelling
open scoped RealInnerProductSpace

namespace TopComb.PolytopeTverberg

/-! ### Acyclicity of the fibres of the contact space -/

section Fibres

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Set E} {T : Geometry.SimplicialComplex ℝ (JoinSpace ι E)}
  {B : Set (JoinSpace ι E)}

/-- **The fibres of the contact space are triangulated by an acyclic subcomplex.** Let `T` be a
bad-vertex triangulation of the join of a nonempty polytope `P` and `l` an affine function on the
join. The set of the points of the deleted join in which `l` is maximal over their image in `P` is
the space of a subcomplex of `T` whose reduced homology vanishes in the degrees `j ≤ dim P - 1`. -/
theorem IsBadVertexTriangulation.exists_acyclic_space_eq (R : Type*) [CommRing R] [Nonempty ι]
    (hP : IsPolytope P) (hne : P.Nonempty) (hT : IsBadVertexTriangulation {F | IsFace P F} T B)
    (l : JoinSpace ι E →ᵃ[ℝ] ℝ) :
    ∃ X : Geometry.SimplicialComplex ℝ (JoinSpace ι E), X.faces.Finite ∧
      X.space = deletedJoin ι {F | IsFace P F} ∩ fibreMaxSet (joinPower ι P) (joinProj ι E) l ∧
      IsAcyclicBelow R X.toPreAbstractSimplicialComplex (affineDim P + 1) := by
  have h𝓕 := isFaceFamily_faces hP
  have hQ : IsPolytope (joinPower ι P) := isPolytope_joinHull fun _ => hP
  have hπ : joinProj ι E '' joinPower ι P = P := joinProj_image_joinPower hP.convex
  let Γ := fibreMaxComplex hQ (joinProj ι E) l
  let F : Set E → Set (JoinSpace ι E) := maxFace (joinPower ι P) (joinProj ι E) l
  have hF : ∀ C ∈ Γ.cells, F C ∈ joinFaces ι {F | IsFace P F} := fun C hC => by
    rw [joinFaces_faces]
    exact isFace_maxFace hQ hC
  have himg : ∀ C ∈ Γ.cells, joinProj ι E '' F C = C := fun C hC =>
    image_maxFace hQ (subset_of_mem_cells_fibreMaxComplex hQ hC)
  let A : Γ.FacePoset → PreAbstractSimplicialComplex (JoinSpace ι E) := fun C =>
    (goodComplex T B (F C.1)).toPreAbstractSimplicialComplex
  have hA : ∀ C C', A C ⊓ A C' = A (C ⊓ C') := fun C C' => by
    rw [← goodComplex_inter, maxFace_inter]
    rfl
  have hac : ∀ C ∈ (univ : Set Γ.FacePoset), IsAcyclicBelow R (A C) (faceRank C.1) := by
    rintro ⟨C, rfl | hC⟩ -
    · rw [faceRank_empty]
      exact fun o j hj => absurd hj (Nat.not_lt_zero j)
    · have h1 : (F C).Nonempty := by
        rw [← image_nonempty (f := joinProj ι E), himg C hC]
        exact Γ.nonempty hC
      have h2 := hT.isAcyclicBelow_goodComplex (R := R) h𝓕 (hF C hC) h1
      rwa [projDim, himg C hC, ← faceRank_of_nonempty (Γ.nonempty hC)] at h2
  -- maximal elements of the face poset are the maximal cells
  have hcell : Γ.cells.Nonempty := by
    have h1 : (⋃₀ Γ.cells).Nonempty := by
      rw [sUnion_cells_fibreMaxComplex, hπ]
      exact hne
    obtain ⟨x, C, hC, -⟩ := h1
    exact ⟨C, hC⟩
  have hmax : ∀ C : Γ.FacePoset, Maximal (· ∈ univ) C ↔ Maximal (· ∈ Γ.cells) C.1 := by
    intro C
    constructor
    · intro h
      have hC : C.1 ∈ Γ.cells := by
        rcases C.2 with h1 | h1
        · obtain ⟨D, hD⟩ := hcell
          have h2 : D ⊆ C.1 := h.2 (mem_univ (⟨D, .inr hD⟩ : Γ.FacePoset))
            (h1.subset.trans (empty_subset D) : C.1 ⊆ D)
          rw [h1, subset_empty_iff] at h2
          exact absurd h2 (Γ.nonempty hD).ne_empty
        · exact h1
      exact ⟨hC, fun D hD hCD => h.2 (mem_univ (⟨D, .inr hD⟩ : Γ.FacePoset)) hCD⟩
    · intro h
      refine ⟨mem_univ _, fun D _ hCD => ?_⟩
      have hD := GeometricPolyhedralComplex.FacePoset.nonempty_iff.1 ((Γ.nonempty h.1).mono hCD)
      exact h.2 hD hCD
  obtain ⟨C₀, hC₀⟩ : ∃ C, Maximal (· ∈ (univ : Set Γ.FacePoset)) C := by
    obtain ⟨D, hD⟩ := hcell
    obtain ⟨C, -, hC⟩ := (finite_cells_fibreMaxComplex hQ _ l).exists_le_maximal hD
    exact ⟨⟨C, .inr hC.1⟩, (hmax _).2 hC⟩
  have key := (isShellable_fibreMaxComplex hQ (joinProj ι E) l).isAcyclicBelow_iSup hA
    (fun _ _ h => GeometricPolyhedralComplex.FacePoset.faceRank_covBy h) isLowerSet_univ hac
    ⟨C₀, hC₀⟩ (n := affineDim P + 1) fun C hC => by
      have h1 := (hmax C).1 hC
      rw [faceRank_of_nonempty (Γ.nonempty h1.1),
        affineDim_eq_of_maximal_fibreMaxComplex hQ _ l h1, hπ]
  -- the union as a geometric complex
  let X : Geometry.SimplicialComplex ℝ (JoinSpace ι E) :=
    { faces := {s | ∃ C, Maximal (· ∈ Γ.cells) C ∧ s ∈ (goodComplex T B (F C)).faces}
      isRelLowerSet_faces := fun s ⟨C, hC, hs⟩ =>
        ⟨((goodComplex T B (F C)).isRelLowerSet_faces hs).1, fun t hts ht =>
          ⟨C, hC, ((goodComplex T B (F C)).isRelLowerSet_faces hs).2 hts ht⟩⟩
      indep := fun ⟨_, _, hs⟩ => (goodComplex T B _).indep hs
      inter_subset_convexHull := fun ⟨_, _, hs⟩ ⟨_, _, ht⟩ =>
        T.inter_subset_convexHull (mem_faces_goodComplex.1 hs).1 (mem_faces_goodComplex.1 ht).1 }
  have hX : X.toPreAbstractSimplicialComplex =
      ⨆ C, ⨆ (_ : Maximal (· ∈ (univ : Set Γ.FacePoset)) C), A C := by
    refine SetLike.ext fun s => ?_
    simp only [mem_iSup_complex, exists_prop, hmax]
    exact ⟨fun ⟨C, hC, hs⟩ => ⟨⟨C, .inr hC.1⟩, hC, hs⟩, fun ⟨C, hC, hs⟩ => ⟨C.1, hC, hs⟩⟩
  refine ⟨X, hT.finite.subset fun s ⟨_, _, hs⟩ => (mem_faces_goodComplex.1 hs).1, ?_, hX ▸ key⟩
  rw [fibreMaxSet_eq_iUnion_maxFace hQ, inter_iUnion₂]
  ext z
  simp only [Geometry.SimplicialComplex.mem_space_iff, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, ⟨C, hC, hs⟩, hz⟩
    refine ⟨C, hC, ?_⟩
    rw [← hT.space_goodComplex h𝓕 (hF C hC.1)]
    exact Geometry.SimplicialComplex.mem_space_iff.2 ⟨s, hs, hz⟩
  · rintro ⟨C, hC, hz⟩
    have h1 := hT.space_goodComplex h𝓕 (hF C hC.1)
    rw [← h1] at hz
    obtain ⟨s, hs, hz⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hz
    exact ⟨s, ⟨C, hC, hs⟩, hz⟩

end Fibres

/-- **Acyclicity of the fibres of the contact space** (Lemma 3.3 (II) of arXiv:2609.12483, polytopal
case). Let `P` be a nonempty polytope and `Φ` an affine map from the join of finitely many copies of
`P` to a Euclidean space. The fibres of the contact space over the unit vectors have the Čech
cohomology of a point in the degrees below `dim P`, with coefficients in a field. -/
theorem isIso_pointCohomologyMap_fibre_contactSpace {k : Type} [Field k] {ι E V : Type} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : Set E} (hP : IsPolytope P)
    (hne : P.Nonempty) (Φ : JoinSpace ι E →ᵃ[ℝ] V) {y : V} (hy : y ∈ Metric.sphere (0 : V) 1)
    {n : ℕ} (hn : n < affineDim P) :
    IsIso (pointCohomologyMap ↥{z | (z, y) ∈ contactSpace ι P Φ}
      (Smith.fieldCoeff.{0, 0} k) n) := by
  obtain ⟨T, hT⟩ := exists_isBadVertexTriangulation (ι := ι) (isFaceFamily_faces hP)
  obtain ⟨X, hfin, hX, hac⟩ := hT.exists_acyclic_space_eq k hP hne (innerFunctional Φ y)
  exact isIso_pointCohomologyMap_of_space hfin hac
    (.setCongr (hX.trans (fibre_contactSpace hy).symm)) hn

/-! ### Zeros of test maps -/

/-- Theorem 2.1 of arXiv:2609.12483 in the polytopal case for maps to a Euclidean space. The general
form is `TopComb.PolytopeTverberg.zero_mem_image_deletedJoin`. -/
theorem zero_mem_image_deletedJoin_of_innerProductSpace {ι E V : Type} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : Set E}
    (hP : IsPolytope P) (hdim : 2 ≤ affineDim P) (hV : finrank ℝ V = affineDim P)
    {Φ : JoinSpace ι E →ᵃ[ℝ] V} (hΦ : ∀ x ∈ P, ∑ i, Φ (joinIncl i x) = 0) :
    0 ∈ Φ '' deletedJoin ι {F | IsFace P F} := by
  obtain ⟨n, hn⟩ : ∃ n, affineDim P = n + 1 := ⟨affineDim P - 1, by omega⟩
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [affineDim_empty] at hdim
    omega
  refine zero_mem_image_deletedJoin_of_acyclic (k := ZMod 2) hP (n := n) (by omega) hn
    (hV.trans hn) ?_ (fun Φ' _ _ y hy j hj =>
      isIso_pointCohomologyMap_fibre_contactSpace hP hne Φ' hy (by omega)) hΦ
  exact subsingleton_cohomology_of_isIso_pointCohomologyMap _ (by omega)
    (isIso_pointCohomologyMap_deletedJoin hP hne (by omega))

/-- **Zeros of test maps on deleted joins** (Theorem 2.1 of arXiv:2609.12483, polytopal case). Let
`P` be a polytope of dimension at least two, and let `Φ` be an affine map from the join of `r ≥ 2`
copies of `P` to a space `V` with `dim V = dim P`, such that `Φ₁(x) + ⋯ + Φ_r(x) = 0` for all
`x ∈ P`, where `Φ_i` is the restriction of `Φ` to the `i`-th copy. Then `Φ` has a zero on the
deleted join of `P`. -/
theorem zero_mem_image_deletedJoin {ι E V : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {P : Set E} (hP : IsPolytope P) (hdim : 2 ≤ affineDim P)
    (hV : finrank ℝ V = affineDim P) {Φ : JoinSpace ι E →ᵃ[ℝ] V}
    (hΦ : ∀ x ∈ P, ∑ i, Φ (joinIncl i x) = 0) : 0 ∈ Φ '' deletedJoin ι {F | IsFace P F} := by
  let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have : Nontrivial (Fin (Fintype.card ι)) := σ.nontrivial_congr.1 ‹_›
  let e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := (toEuclidean (E := E)).toLinearEquiv
  let T : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ V)) :=
    LinearEquiv.ofFinrankEq _ _ finrank_euclideanSpace_fin.symm
  -- the linear equivalence of the two spaces of joins
  let L : JoinSpace (Fin (Fintype.card ι)) (EuclideanSpace ℝ (Fin (finrank ℝ E))) →ₗ[ℝ]
      JoinSpace ι E := LinearMap.pi fun i =>
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap e.symm.toLinearMap) ∘ₗ LinearMap.proj (σ i)
  have hL : ∀ i x, L (joinIncl i x) = joinIncl (σ.symm i) (e.symm x) := fun i x => by
    funext j
    change ((joinIncl i x (σ j)).1, e.symm (joinIncl i x (σ j)).2) = _
    rcases eq_or_ne j (σ.symm i) with rfl | hj
    · rw [σ.apply_symm_apply, joinIncl_apply_same, joinIncl_apply_same]
    · rw [joinIncl_apply_of_ne hj, joinIncl_apply_of_ne fun h => hj (σ.eq_symm_apply.2 h)]
      simp
  have hP' : IsPolytope (e '' P) := hP.image_linearMap e.toLinearMap
  have hdim' : affineDim (e '' P) = affineDim P := affineDim_image_affineEquiv e.toAffineEquiv P
  obtain ⟨z, hz, h0⟩ := zero_mem_image_deletedJoin_of_innerProductSpace
    (Φ := (T.toLinearMap.toAffineMap.comp Φ).comp L.toAffineMap) hP' (hdim'.symm ▸ hdim)
    (finrank_euclideanSpace_fin.trans (hV.trans hdim'.symm)) (by
      rintro _ ⟨x, hx, rfl⟩
      change ∑ i, T (Φ (L (joinIncl i (e x)))) = 0
      simp only [hL, e.symm_apply_apply]
      rw [← map_sum, σ.symm.sum_comp fun i => Φ (joinIncl i x), hΦ x hx, map_zero])
  refine ⟨L z, ?_, T.injective (h0.trans (map_zero T).symm)⟩
  obtain ⟨F, hF, hd, hzF⟩ := mem_deletedJoin_iff.1 hz
  refine mem_deletedJoin_iff.2 ⟨fun i => e.symm '' F (σ i), fun i => ?_, fun i j hij => ?_, ?_⟩
  · have h2 := (hF (σ i) : IsFace (e '' P) (F (σ i))).image_affineEquiv e.symm.toAffineEquiv
    change IsFace (e.symm '' (e '' P)) (e.symm '' F (σ i)) at h2
    rwa [image_image, show (fun x => e.symm (e x)) = id from funext e.symm_apply_apply,
      image_id] at h2
  · exact (disjoint_image_iff e.symm.injective).2 (hd _ _ fun h => hij (σ.injective h))
  · have h3 : L '' joinHull F ⊆ joinHull fun i => e.symm '' F (σ i) := by
      rw [joinHull, LinearMap.image_convexHull]
      refine convexHull_mono ?_
      rw [image_iUnion]
      refine iUnion_subset fun i => ?_
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [hL]
      exact mem_iUnion.2 ⟨σ.symm i, _, mem_image_of_mem _ (by rwa [σ.apply_symm_apply]), rfl⟩
    exact h3 (mem_image_of_mem L hzF)

/-! ### The affine Tverberg theorem -/

/-- **The affine Tverberg theorem for polytopes** (Theorem 1.1 of arXiv:2609.12483, polytopal case;
the conjecture of I. Bárány, G. Kalai and H. Tverberg). Let `d ≥ 1` and `r ≥ 2`, let `P` be a
polytope of dimension `(d + 1) (r - 1)` and `φ` an affine map to a space of dimension `d`. Then
there are `r` pairwise disjoint faces of `P`, all different from `P`, whose images under `φ` have a
common point. -/
theorem exists_disjoint_proper_faces {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {d r : ℕ}
    (hd : 1 ≤ d) (hr : 2 ≤ r) (hW : finrank ℝ W = d) {P : Set E} (hP : IsPolytope P)
    (hdim : affineDim P = (d + 1) * (r - 1)) (φ : E →ᵃ[ℝ] W) :
    ∃ F : Fin r → Set E, (∀ i, IsFace P (F i) ∧ F i ≠ P) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ ∃ y, ∀ i, y ∈ φ '' F i := by
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 hr
  have h2 : 2 ≤ (d + 1) * (r - 1) := Nat.mul_le_mul (by omega : 2 ≤ d + 1) (by omega : 1 ≤ r - 1)
  exact exists_disjoint_proper_faces_of_zero_mem hr hW (fun P' hP' hdim' Φ hΦ =>
    zero_mem_image_deletedJoin hP' (hdim'.symm ▸ h2) (finrank_euclideanSpace_fin.trans hdim'.symm)
      hΦ) hP hdim φ

end TopComb.PolytopeTverberg
