module

public import TopComb.LocalHomology.BallBoundary
public import TopComb.PolytopeTverberg.Affine.SimplicialFibres
public import TopComb.PolytopeTverberg.Affine.SimplicialRadon
public import TopComb.PolytopeTverberg.Affine.TestMaps

/-!
# The affine Tverberg theorem for simplicial balls

Let `r ≥ 2` and `N = (d + 1) (r - 1)`. A simplicial ball of dimension `N` is a finite geometric
simplicial complex `P` in a normed space whose space is homeomorphic to the unit ball of `ℝ^N`. The
homeomorphism is arbitrary: `P` need not be a combinatorial ball. The boundary `∂P` is the complex
`TopComb.LocalHomology.ballBoundary` of the faces that are mapped to the unit sphere, and it
triangulates the sphere.

* `TopComb.PolytopeTverberg.zero_mem_image_deletedJoin_sphere`,
  `TopComb.PolytopeTverberg.zero_mem_image_deletedJoin_ballBoundary`: **zeros of test maps** on the
  deleted join of a simplicial sphere and of the boundary of a simplicial ball, for `r ≥ 3` (Theorem
  2.1 of arXiv:2609.12483, simplicial-ball case).
* `TopComb.PolytopeTverberg.exists_disjoint_faces_of_sphere`: **the affine Tverberg theorem for
  simplicial spheres** (Remark 1.2 of arXiv:2609.12483).
* `TopComb.PolytopeTverberg.exists_disjoint_boundary_faces`: **the affine Tverberg theorem for
  simplicial balls** (Theorem 1.1 of arXiv:2609.12483, simplicial-ball case). For every map
  `P → ℝ^d` that is affine on every face there are `r` pairwise disjoint faces of `∂P` whose images
  have a common point.
* `TopComb.PolytopeTverberg.exists_two_disjoint_boundary_faces`: the case `r = 2` for all continuous
  maps.

The number `r` is not assumed to be a prime power. The proofs pass to the complex with the same
faces on the vectors of the standard basis of a Euclidean space
(`TopComb.PolytopeTverberg.exists_standard_complex`), where a map that is affine on every face is
the restriction of a linear map.

## References

* S. Avvakumov, R. Karasev, *The affine Tverberg theorem revisited*, arXiv:2609.12483.
-/

@[expose] public section

open Set Convex Module TensorProduct TauCeti TopComb.Polytopes TopComb.LocalHomology

namespace TopComb.PolytopeTverberg

/-! ### Standard complexes -/

/-- The vectors of the standard basis of a Euclidean space, as an embedding. -/
noncomputable def stdVertex (n : ℕ) : Fin n ↪ EuclideanSpace ℝ (Fin n) :=
  ⟨fun j => EuclideanSpace.single j 1, fun i j h => by
    by_contra hij
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) h
    simp [hij] at h1⟩

theorem stdVertex_apply (n : ℕ) (j : Fin n) :
    stdVertex n j = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j := by
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rfl

theorem affineIndependent_range_stdVertex (n : ℕ) :
    AffineIndependent ℝ ((↑) : range (stdVertex n) → EuclideanSpace ℝ (Fin n)) := by
  have h : ⇑(stdVertex n) = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis :=
    funext (stdVertex_apply n)
  rw [h]
  exact (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent.affineIndependent.range

/-- There is a linear map with given values on the vectors of the standard basis. -/
theorem exists_linearMap_stdVertex {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (g : Fin n → W) : ∃ f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] W, ∀ j, f (stdVertex n j) = g j := by
  refine ⟨(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.constr ℝ g, fun j => ?_⟩
  rw [stdVertex_apply, Basis.constr_basis]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Geometry.SimplicialComplex ℝ E}

/-- **Standard complexes.** A finite geometric simplicial complex `S` is the image of a complex `S'`
on vectors of the standard basis of a Euclidean space under a linear map `p`. The map `p` is
injective on the vertices, it maps the faces of `S'` to faces of `S`, and the spaces of the two
complexes are homeomorphic. -/
theorem exists_standard_complex (hS : S.faces.Finite) :
    ∃ (n : ℕ) (S' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
      (p : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E), S'.faces.Finite ∧ S'.vertices ⊆ range (stdVertex n) ∧
        Nonempty (S'.space ≃ₜ S.space) ∧ InjOn p S'.vertices ∧
        ∀ s ∈ S'.faces, ∃ t ∈ S.faces, (t : Set E) = p '' s := by
  classical
  have : Finite {v : E // {v} ∈ S.faces} :=
    (hS.preimage Finset.singleton_injective.injOn).to_subtype
  obtain ⟨n, ⟨q⟩⟩ := Finite.exists_equiv_fin {v : E // {v} ∈ S.faces}
  let b : Fin n ↪ E := q.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hb : ∀ j, {b j} ∈ S.faces := fun j => (q.symm j).2
  obtain ⟨p, hp⟩ := exists_linearMap_stdVertex b
  let A := EquivariantTriangulation.vertexScheme S b hb
  let K : PreAbstractSimplicialComplex (EuclideanSpace ℝ (Fin n)) :=
    { faces := {s | ∃ σ ∈ A, σ.map (stdVertex n) = s}
      isRelLowerSet_faces := by
        rintro _ ⟨σ, hσ, rfl⟩
        refine ⟨(A.isRelLowerSet_faces hσ).1.map, fun t ht hne => ?_⟩
        obtain ⟨τ, hτ, rfl⟩ := Finset.subset_map_iff.1 ht
        exact ⟨τ, (A.isRelLowerSet_faces hσ).2 hτ (Finset.map_nonempty.1 hne), rfl⟩ }
  have hK : ∀ s ∈ K.faces, (s : Set (EuclideanSpace ℝ (Fin n))) ⊆ range (stdVertex n) := by
    rintro _ ⟨σ, -, rfl⟩
    rw [Finset.coe_map]
    exact image_subset_range _ _
  let S' := Geometry.SimplicialComplex.ofAffineIndependent (𝕜 := ℝ) K
    ((affineIndependent_range_stdVertex n).mono (iUnion₂_subset hK))
  have hv : S'.vertices ⊆ range (stdVertex n) := fun x hx => hK {x} hx (by simp)
  have hA : EquivariantTriangulation.vertexScheme S' (stdVertex n)
      (fun j => ⟨{j}, A.singleton_mem j, Finset.map_singleton _ _⟩) = A := by
    refine SetLike.ext fun σ => ?_
    change (∃ τ ∈ A, τ.map (stdVertex n) = σ.map (stdVertex n)) ↔ σ ∈ A
    exact ⟨fun ⟨τ, hτ, h⟩ => Finset.map_injective _ h ▸ hτ, fun hσ => ⟨σ, hσ, rfl⟩⟩
  obtain ⟨e₁, -⟩ := EquivariantTriangulation.exists_realization_homeomorph S' (stdVertex n)
    (fun j => ⟨{j}, A.singleton_mem j, Finset.map_singleton _ _⟩) fun x hx => hv hx
  obtain ⟨e₂, -⟩ := EquivariantTriangulation.exists_realization_homeomorph S b hb
    fun x hx => ⟨q ⟨x, hx⟩, by simp [b]⟩
  rw [hA] at e₁
  refine ⟨n, S', p, ?_, hv, ⟨e₁.symm.trans e₂⟩, fun x hx y hy hxy => ?_, ?_⟩
  · refine ((toFinite (univ : Set (Finset (Fin n)))).image fun σ => σ.map (stdVertex n)).subset ?_
    rintro _ ⟨σ, -, rfl⟩
    exact mem_image_of_mem _ (mem_univ σ)
  · obtain ⟨i, rfl⟩ := hv hx
    obtain ⟨j, rfl⟩ := hv hy
    rw [hp, hp] at hxy
    rw [b.injective hxy]
  · rintro _ ⟨σ, hσ, rfl⟩
    refine ⟨σ.map b, hσ, ?_⟩
    rw [Finset.coe_map, Finset.coe_map, image_image]
    exact image_congr fun j _ => (hp j).symm

/-- The images of disjoint faces of the standard complex are disjoint. -/
theorem disjoint_convexHull_of_image_eq {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {S' : Geometry.SimplicialComplex ℝ E'} {p : E' →ₗ[ℝ] E} (hp : InjOn p S'.vertices)
    {s₁ s₂ : Finset E'} {t₁ t₂ : Finset E} (h₁ : s₁ ∈ S'.faces) (h₂ : s₂ ∈ S'.faces)
    (ht₁ : t₁ ∈ S.faces) (ht₂ : t₂ ∈ S.faces) (h₁' : (t₁ : Set E) = p '' s₁)
    (h₂' : (t₂ : Set E) = p '' s₂)
    (hd : Disjoint (convexHull ℝ (s₁ : Set E')) (convexHull ℝ (s₂ : Set E'))) :
    Disjoint (convexHull ℝ (t₁ : Set E)) (convexHull ℝ (t₂ : Set E)) := by
  have hv : ∀ {s : Finset E'}, s ∈ S'.faces → (s : Set E') ⊆ S'.vertices := fun hs v hv =>
    S'.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  rw [disjoint_iff_inter_eq_empty, S.convexHull_inter_convexHull ht₁ ht₂, h₁', h₂',
    ← hp.image_inter (hv h₁) (hv h₂), (hd.mono (subset_convexHull ℝ _)
      (subset_convexHull ℝ _)).inter_eq, image_empty, convexHull_empty]

/-- Two affine maps that agree on a set agree on its convex hull. -/
theorem eqOn_convexHull {E' W : Type*} [AddCommGroup E'] [Module ℝ E'] [AddCommGroup W]
    [Module ℝ W] {f g : E' →ᵃ[ℝ] W} {s : Set E'} (h : EqOn f g s) : EqOn f g (convexHull ℝ s) := by
  refine fun x hx => convexHull_min (t := {x | f x = g x}) h (fun x hx y hy a b _ _ hab => ?_) hx
  change f (a • x + b • y) = g (a • x + b • y)
  rw [Convex.combo_affine_apply hab, Convex.combo_affine_apply hab, show f x = g x from hx,
    show f y = g y from hy]

/-! ### Zeros of test maps -/

section Zeros

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {N r : ℕ}

/-- **Zeros of test maps on deleted joins of simplicial spheres** (Theorem 2.1 of arXiv:2609.12483,
simplicial-ball case, for `S = ∂P`). Let `S` be a finite geometric simplicial complex whose space is
homeomorphic to the unit sphere of `ℝ^N`, `N ≥ 2`, let `r ≥ 3`, and let `V` be a real vector space
of dimension `N`. Let `Φ` be a map to `V` that is affine on every face of the `r`-fold deleted join
of `S`, with `Φ₁(v) + ⋯ + Φ_r(v) = 0` at the vertices `v` of `S`, where `Φ_i` is the restriction of
`Φ` to the `i`-th copy. Then `Φ` has a zero on the deleted join. -/
theorem zero_mem_image_deletedJoin_sphere (hr : 3 ≤ r) (hN : 2 ≤ N) (hS : S.faces.Finite)
    (e : S.space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (hV : finrank ℝ V = N)
    {Φ : JoinSpace (Fin r) E → V}
    (hΦ : ∀ G ∈ deletedJoinFaces (Fin r) (simplexFamily S),
      ∃ A : JoinSpace (Fin r) E →ᵃ[ℝ] V, EqOn Φ A G)
    (h0 : ∀ v ∈ S.vertices, ∑ i, Φ (joinIncl i v) = 0) :
    0 ∈ Φ '' deletedJoin (Fin r) (simplexFamily S) := by
  classical
  obtain ⟨n, S', p, hS', hv, ⟨e'⟩, hinj, hp⟩ := exists_standard_complex hS
  let T : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    LinearEquiv.ofFinrankEq _ _ (hV.trans finrank_euclideanSpace_fin.symm)
  choose f hf using fun i : Fin r =>
    exists_linearMap_stdVertex fun j => Φ (joinIncl i (p (stdVertex n j)))
  let Ψ : JoinSpace (Fin r) (EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] V := joinMap fun i => (f i).toAffineMap
  have hΨ : ∀ i, ∀ x ∈ S'.vertices, Ψ (joinIncl i x) = Φ (joinIncl i (p x)) := fun i x hx => by
    obtain ⟨j, rfl⟩ := hv hx
    rw [joinMap_joinIncl]
    exact hf i j
  have hpv : ∀ x ∈ S'.vertices, p x ∈ S.vertices := fun x hx => by
    obtain ⟨t, ht, hts⟩ := hp {x} hx
    rw [Finset.coe_singleton, image_singleton, Finset.coe_eq_singleton] at hts
    change {p x} ∈ S.faces
    exact hts ▸ ht
  obtain ⟨z, hz, hz0⟩ := zero_mem_image_deletedJoin_of_sphere (ι := Fin r) (by simpa using hr) hS'
    ((affineIndependent_range_stdVertex n).mono hv) hN (e'.trans e) finrank_euclideanSpace_fin
    (Φ := (T.toLinearMap ∘ₗ Ψ).toAffineMap) fun x hx => by
      change ∑ i, T (Ψ (joinIncl i x)) = 0
      simp only [hΨ _ x hx]
      rw [← map_sum, h0 _ (hpv x hx), map_zero]
  replace hz0 : Ψ z = 0 := T.injective (hz0.trans (map_zero T).symm)
  -- the map of the joins
  let L : JoinSpace (Fin r) (EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] JoinSpace (Fin r) E :=
    LinearMap.pi fun i => ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap p) ∘ₗ LinearMap.proj i
  have hL : ∀ i x, L (joinIncl i x) = joinIncl i (p x) := fun i x => by
    funext j
    change ((joinIncl i x j).1, p (joinIncl i x j).2) = _
    rcases eq_or_ne j i with rfl | hj
    · rw [joinIncl_apply_same, joinIncl_apply_same]
    · rw [joinIncl_apply_of_ne hj, joinIncl_apply_of_ne hj]
      simp
  obtain ⟨F, hF, hd, hzF⟩ := mem_deletedJoin_iff.1 hz
  choose s hs hFs using fun i => mem_simplexFamily_iff.1 (hF i)
  obtain rfl : F = fun i => convexHull ℝ (s i : Set (EuclideanSpace ℝ (Fin n))) := funext hFs
  have ht : ∀ i, ∃ t : Finset E, (t = ∅ ∨ t ∈ S.faces) ∧ (t : Set E) = p '' s i := fun i => by
    rcases hs i with h | h
    · exact ⟨∅, .inl rfl, by simp [h]⟩
    · obtain ⟨t, ht, hts⟩ := hp _ h
      exact ⟨t, .inr ht, hts⟩
  choose t ht hts using ht
  have hG : joinHull (fun i => convexHull ℝ (t i : Set E)) ∈
      deletedJoinFaces (Fin r) (simplexFamily S) := by
    refine ⟨_, fun i => mem_simplexFamily_iff.2 ⟨t i, ht i, rfl⟩, fun i j hij => ?_, rfl⟩
    rcases hs i with hi | hi
    · rw [hts i, hi]
      simp
    rcases hs j with hj | hj
    · rw [hts j, hj]
      simp
    have hne : ∀ i, s i ∈ S'.faces → t i ∈ S.faces := fun i hi => (ht i).resolve_left fun h => by
      have h1 := hts i
      rw [h, Finset.coe_empty, eq_comm, image_eq_empty, Finset.coe_eq_empty] at h1
      exact (S'.nonempty_of_mem_faces hi).ne_empty h1
    exact disjoint_convexHull_of_image_eq hinj hi hj (hne i hi) (hne j hj) (hts i) (hts j)
      (hd i j hij)
  obtain ⟨A, hA⟩ := hΦ _ hG
  rw [joinHull_convexHull] at hzF
  have hLz : L z ∈ joinHull fun i => convexHull ℝ (t i : Set E) := by
    rw [joinHull_convexHull]
    have h1 := mem_image_of_mem L hzF
    rw [LinearMap.image_convexHull, image_iUnion] at h1
    refine convexHull_mono (iUnion_mono fun i => ?_) h1
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [hL, hts]
    exact mem_image_of_mem _ (mem_image_of_mem p hx)
  have key : EqOn (A.comp L.toAffineMap) Ψ.toAffineMap
      (⋃ i, joinIncl i '' (s i : Set (EuclideanSpace ℝ (Fin n)))) := by
    rintro w hw
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hw
    have hx' : x ∈ S'.vertices := by
      rcases hs i with h | h
      · rw [h] at hx
        simp at hx
      · exact S'.down_closed h (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty x)
    change A (L (joinIncl i x)) = Ψ (joinIncl i x)
    rw [hΨ i x hx', hL]
    refine (hA (joinIncl_mem_joinHull (F := fun i => convexHull ℝ (t i : Set E))
      (subset_convexHull ℝ _ ?_))).symm
    rw [hts]
    exact mem_image_of_mem p hx
  exact ⟨L z, ⟨_, hG, hLz⟩, (hA hLz).trans ((eqOn_convexHull key hzF).trans hz0)⟩

/-- **Zeros of test maps for simplicial balls** (Theorem 2.1 of arXiv:2609.12483, simplicial-ball
case). Let `P` be a finite geometric simplicial complex with a homeomorphism `h` from its space to
the unit ball of `ℝ^N`, `N ≥ 2`, and let `r ≥ 3`. Let `Φ` be a map to a real vector space of
dimension `N` that is affine on every face of the `r`-fold deleted join of `∂P`, with
`Φ₁(v) + ⋯ + Φ_r(v) = 0` at the vertices `v` of `∂P`. Then `Φ` has a zero on this deleted join. -/
theorem zero_mem_image_deletedJoin_ballBoundary {P : Geometry.SimplicialComplex ℝ E} (hr : 3 ≤ r)
    (hN : 2 ≤ N) (hP : P.faces.Finite)
    (h : P.space ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) (hV : finrank ℝ V = N)
    {Φ : JoinSpace (Fin r) E → V}
    (hΦ : ∀ G ∈ deletedJoinFaces (Fin r) (simplexFamily (ballBoundary P h)),
      ∃ A : JoinSpace (Fin r) E →ᵃ[ℝ] V, EqOn Φ A G)
    (h0 : ∀ v ∈ (ballBoundary P h).vertices, ∑ i, Φ (joinIncl i v) = 0) :
    0 ∈ Φ '' deletedJoin (Fin r) (simplexFamily (ballBoundary P h)) := by
  obtain ⟨e⟩ := nonempty_space_ballBoundary_homeomorph (h := h) hP
  exact zero_mem_image_deletedJoin_sphere hr hN (finite_faces_ballBoundary hP) e hV hΦ h0

end Zeros

/-! ### The affine Tverberg theorem -/

section Tverberg

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {d r : ℕ}

omit [FiniteDimensional ℝ W] in
/-- The passage from a standard complex to the complex: let `p` be the map of
`TopComb.PolytopeTverberg.exists_standard_complex` and `f` the linear map with the values `φ(p(v))`
at the vertices. If the images under `f` of pairwise disjoint faces of the standard complex have a
common point, this holds for the images under `φ` of the corresponding faces of the complex. -/
theorem exists_disjoint_faces_of_standard {n : ℕ}
    {S' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E} (hv : S'.vertices ⊆ range (stdVertex n))
    (hinj : InjOn p S'.vertices) (hp : ∀ s ∈ S'.faces, ∃ t ∈ S.faces, (t : Set E) = p '' s)
    {φ : E → W} (hφ : ∀ s ∈ S.faces, ∃ A : E →ᵃ[ℝ] W, EqOn φ A (convexHull ℝ (s : Set E)))
    {f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] W} (hf : ∀ j, f (stdVertex n j) = φ (p (stdVertex n j)))
    {s : Fin r → Finset (EuclideanSpace ℝ (Fin n))} (hs : ∀ i, s i ∈ S'.faces)
    (hd : ∀ i j, i ≠ j → Disjoint (convexHull ℝ (s i : Set (EuclideanSpace ℝ (Fin n))))
      (convexHull ℝ (s j : Set (EuclideanSpace ℝ (Fin n)))))
    {y : W} (hy : ∀ i, y ∈ f '' convexHull ℝ (s i : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ t : Fin r → Finset E, (∀ i, t i ∈ S.faces) ∧
      (∀ i j, i ≠ j → Disjoint (convexHull ℝ (t i : Set E)) (convexHull ℝ (t j : Set E))) ∧
      ∃ y, ∀ i, y ∈ φ '' convexHull ℝ (t i : Set E) := by
  choose t ht hts using fun i => hp (s i) (hs i)
  refine ⟨t, ht, fun i j hij => disjoint_convexHull_of_image_eq hinj (hs i) (hs j) (ht i) (ht j)
    (hts i) (hts j) (hd i j hij), y, fun i => ?_⟩
  obtain ⟨x, hx, hxy⟩ := hy i
  obtain ⟨A, hA⟩ := hφ _ (ht i)
  have hpx : p x ∈ convexHull ℝ (t i : Set E) := by
    rw [hts, ← LinearMap.image_convexHull]
    exact mem_image_of_mem p hx
  refine ⟨p x, hpx, ?_⟩
  rw [← hxy, hA hpx]
  refine eqOn_convexHull (f := A.comp p.toAffineMap) (g := f.toAffineMap) (fun v hvs => ?_) hx
  obtain ⟨j, rfl⟩ := hv (S'.down_closed (hs i) (Finset.singleton_subset_iff.2 hvs)
    (Finset.singleton_nonempty v))
  change A (p (stdVertex n j)) = f (stdVertex n j)
  rw [hf, hA (subset_convexHull ℝ _ (by rw [hts]; exact mem_image_of_mem p hvs))]

/-- **The affine Tverberg theorem for simplicial spheres** (Remark 1.2 of arXiv:2609.12483). Let `S`
be a finite geometric simplicial complex whose space is homeomorphic to the sphere of dimension
`(d + 1) (r - 1) - 1`, `r ≥ 2`, and let `φ` be a map to a space of dimension `d` that is affine on
every face of `S`. Then there are `r` pairwise disjoint faces of `S` whose images under `φ` have a
common point.

For `r ≥ 3` this follows from the zeros of test maps, and for `r = 2` from the topological Radon
theorem for simplicial spheres (`TopComb.PolytopeTverberg.exists_two_disjoint_faces_of_sphere`). -/
theorem exists_disjoint_faces_of_sphere (hr : 2 ≤ r) (hW : finrank ℝ W = d) (hS : S.faces.Finite)
    (e : S.space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin ((d + 1) * (r - 1)))) 1) {φ : E → W}
    (hφ : ∀ s ∈ S.faces, ∃ A : E →ᵃ[ℝ] W, EqOn φ A (convexHull ℝ (s : Set E))) :
    ∃ s : Fin r → Finset E, (∀ i, s i ∈ S.faces) ∧
      (∀ i j, i ≠ j → Disjoint (convexHull ℝ (s i : Set E)) (convexHull ℝ (s j : Set E))) ∧
      ∃ y, ∀ i, y ∈ φ '' convexHull ℝ (s i : Set E) := by
  classical
  obtain ⟨n, S', p, hS', hv, ⟨e'⟩, hinj, hp⟩ := exists_standard_complex hS
  obtain ⟨f, hf⟩ := exists_linearMap_stdVertex fun j => φ (p (stdVertex n j))
  rcases hr.eq_or_lt with rfl | hr
  · -- two faces
    rw [show (d + 1) * (2 - 1) = d + 1 by omega] at e
    let T : W ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearEquiv.ofFinrankEq _ _ (hW.trans finrank_euclideanSpace_fin.symm)
    obtain ⟨s, hs, t, ht, hd, _, ⟨x, hx, rfl⟩, ⟨x', hx', hxx'⟩⟩ :=
      exists_two_disjoint_faces_of_sphere (φ := T.toLinearMap ∘ₗ f)
        finrank_euclideanSpace_fin.le hS' (e'.trans e)
        (T.toLinearMap ∘ₗ f).continuous_of_finiteDimensional.continuousOn
    refine exists_disjoint_faces_of_standard hv hinj hp hφ hf (s := ![s, t]) (y := f x)
      (Fin.forall_fin_two.2 ⟨hs, ht⟩) (fun i j hij => ?_)
      (Fin.forall_fin_two.2 ⟨⟨x, hx, rfl⟩, ⟨x', hx', T.injective hxx'⟩⟩)
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel] at e
  obtain ⟨u, hu, hu'⟩ := exists_tensorTestVectors m
  have hfin : finrank ℝ ((W × ℝ) ⊗[ℝ] (Fin m → ℝ)) =
      finrank ℝ (EuclideanSpace ℝ (Fin ((d + 1) * m))) := by
    rw [finrank_tensorProduct, finrank_prod, hW, finrank_self, finrank_fin_fun,
      finrank_euclideanSpace_fin]
  let T := LinearEquiv.ofFinrankEq _ _ hfin
  have hN : 2 ≤ (d + 1) * m := Nat.mul_le_mul (by omega : 1 ≤ d + 1) (by omega : 2 ≤ m)
  obtain ⟨z, hz, hz0⟩ := zero_mem_image_deletedJoin_of_sphere (ι := Fin (m + 1))
    (by rw [Fintype.card_fin]; exact hr) hS'
    ((affineIndependent_range_stdVertex n).mono hv) hN (e'.trans e) finrank_euclideanSpace_fin
    (Φ := (T.toLinearMap ∘ₗ joinMap (tensorTestMap f.toAffineMap u)).toAffineMap) fun x _ => by
      change ∑ i, T (joinMap (tensorTestMap f.toAffineMap u) (joinIncl i x)) = 0
      simp only [joinMap_joinIncl, ← map_sum, sum_tensorTestMap f.toAffineMap hu, map_zero]
  replace hz0 : joinMap (tensorTestMap f.toAffineMap u) z = 0 :=
    T.injective (hz0.trans (map_zero T).symm)
  obtain ⟨F, hF, hd, y, hy⟩ := exists_disjoint_faces_of_zero_mem
    (fun F hF => (isFaceFamily_simplexFamily hS').convex hF) hu' ⟨z, hz, hz0⟩
  have hs : ∀ i, ∃ s ∈ S'.faces, F i = convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin n))) :=
    fun i => by
      obtain ⟨s, rfl | hs, h⟩ := mem_simplexFamily_iff.1 (hF i)
      · obtain ⟨x, hx, -⟩ := hy i
        rw [h, Finset.coe_empty, convexHull_empty] at hx
        exact absurd hx (notMem_empty x)
      · exact ⟨s, hs, h⟩
  choose s hs hFs using hs
  obtain rfl : F = fun i => convexHull ℝ (s i : Set (EuclideanSpace ℝ (Fin n))) := funext hFs
  exact exists_disjoint_faces_of_standard hv hinj hp hφ hf hs hd hy

/-- **The affine Tverberg theorem for simplicial balls** (Theorem 1.1 of arXiv:2609.12483,
simplicial-ball case). Let `P` be a finite geometric simplicial complex with a homeomorphism `h`
from its space to the unit ball of dimension `(d + 1) (r - 1)`, `r ≥ 2`, and let `φ` be a map to a
space of dimension `d` that is affine on every face of `P`. Then there are `r` pairwise disjoint
faces of the boundary `∂P` whose images under `φ` have a common point. -/
theorem exists_disjoint_boundary_faces {P : Geometry.SimplicialComplex ℝ E} (hr : 2 ≤ r)
    (hW : finrank ℝ W = d) (hP : P.faces.Finite)
    (h : P.space ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin ((d + 1) * (r - 1)))) 1)
    {φ : E → W} (hφ : ∀ s ∈ P.faces, ∃ A : E →ᵃ[ℝ] W, EqOn φ A (convexHull ℝ (s : Set E))) :
    ∃ s : Fin r → Finset E, (∀ i, s i ∈ (ballBoundary P h).faces) ∧
      (∀ i j, i ≠ j → Disjoint (convexHull ℝ (s i : Set E)) (convexHull ℝ (s j : Set E))) ∧
      ∃ y, ∀ i, y ∈ φ '' convexHull ℝ (s i : Set E) := by
  obtain ⟨e⟩ := nonempty_space_ballBoundary_homeomorph (h := h) hP
  exact exists_disjoint_faces_of_sphere hr hW (finite_faces_ballBoundary hP) e
    fun s hs => hφ s (mem_faces_ballBoundary.1 hs).1

/-- **The topological Radon theorem for simplicial balls** (the case `r = 2` for continuous maps).
Let `P` be a finite geometric simplicial complex with a homeomorphism `h` from its space to the unit
ball of dimension `d + 1`, and let `φ` be a map to a normed space of dimension at most `d` that is
continuous on the space of `∂P`. Then there are two disjoint faces of `∂P` whose images under `φ`
intersect. -/
theorem exists_two_disjoint_boundary_faces {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {P : Geometry.SimplicialComplex ℝ E} (hW : finrank ℝ W ≤ d)
    (hP : P.faces.Finite)
    (h : P.space ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    {φ : E → W} (hφ : ContinuousOn φ (ballBoundary P h).space) :
    ∃ s ∈ (ballBoundary P h).faces, ∃ t ∈ (ballBoundary P h).faces,
      Disjoint (convexHull ℝ (s : Set E)) (convexHull ℝ (t : Set E)) ∧
      (φ '' convexHull ℝ (s : Set E) ∩ φ '' convexHull ℝ (t : Set E)).Nonempty := by
  obtain ⟨e⟩ := nonempty_space_ballBoundary_homeomorph (h := h) hP
  exact exists_two_disjoint_faces_of_sphere hW (finite_faces_ballBoundary hP) e hφ

end Tverberg

end TopComb.PolytopeTverberg
