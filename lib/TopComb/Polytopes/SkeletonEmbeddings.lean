module

public import TopComb.Planar.TopologicalMinors
public import TopComb.Polytopes.SimplexRefinement
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TopComb.Polytopes.ComplexGraphs
import TopComb.SimplicialTopology.SkeletonEmbedding

/-!
# Skeleta of polytopes: embeddings and complete graphs

* `TopComb.Polytopes.exists_injective_skeleton_euclideanSpace`: for `k < N` the `k`-skeleton of a
  polytope of dimension `N + 1` has a continuous injective map to `ℝ^N`, by a central projection to
  a sphere and a stereographic projection.
* `TopComb.Polytopes.not_injective_skeleton`: **the `n`-skeleton of a polytope of dimension at
  least `2n + 2` has no continuous injective map to the `n`-skeleton of a polytope of dimension
  `2n + 1`**. In particular the two skeleta are not homeomorphic
  (`TopComb.Polytopes.isEmpty_homeomorph_skeleton`).
* `TopComb.Polytopes.isTopologicalMinorOf_graph`: **the graph of a polytope of dimension `d`
  contains a subdivision of the complete graph on `d + 1` vertices**.

The last two results use the coordinates of a simplex on a polytope
(`TopComb.PolytopeTverberg.exists_isSimplexCoordinates`). The first of them follows with the theorem
of van Kampen and Flores; for `n = 0` it compares numbers of vertices.

## References

* B. Grünbaum, *On the facial structure of convex polytopes*, Bull. Amer. Math. Soc. 71 (1965),
  559–560.
-/

@[expose] public section

open Set Convex TopComb.Polytope TopComb.PolytopeTverberg

namespace TopComb.Polytopes

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {P : Set E} {Q : Set E'}

/-- A nonempty polytope has a face of every dimension up to its own dimension. -/
theorem exists_isKFace (hP : IsPolytope P) (hne : P.Nonempty) {k : ℕ} (hk : k ≤ affineDim P) :
    ∃ F, IsKFace P k F := by
  induction k with
  | zero =>
    obtain ⟨v, hv, -⟩ := exists_vertex_max hP hne 0
    exact ⟨{v}, (isFace_singleton_iff hP).2 hv, singleton_nonempty v, affineDim_singleton v⟩
  | succ k ih =>
    obtain ⟨F, hF⟩ := ih (by omega)
    obtain ⟨G, -, hG⟩ := exists_isKFace_succ_of_isKFace hP hF (by omega)
    exact ⟨G, hG⟩

/-- A point outside of the relative interior is the last point of the polytope on its ray from a
point of the relative interior. -/
theorem one_le_of_sub_eq_smul (hP : IsPolytope P) {x₀ x y : E} (h₀ : x₀ ∈ intrinsicInterior ℝ P)
    (hx : x ∈ P) (hxi : x ∉ intrinsicInterior ℝ P) (hy : y ∈ P) {s : ℝ} (hs : 0 < s)
    (h : x - x₀ = s • (y - x₀)) : 1 ≤ s := by
  by_contra! hs1
  have hF := isFace_minimalFace hP hx
  have h1 : x₀ ∈ minimalFace P x := by
    refine hF.mem_left_of_open_combo (intrinsicInterior_subset h₀) hy ⟨hs, hs1⟩ ?_
    have h2 : (1 - s) • x₀ + s • y = x := by
      rw [sub_eq_iff_eq_add.1 h]
      module
    rw [h2]
    exact mem_minimalFace P x
  have h2 := hF.eq_of_mem_intrinsicInterior h1 h₀
  exact hxi ((eq_minimalFace_iff_mem_intrinsicInterior hP (isFace_self P) hx).1 h2.symm)

/-- **Skeleta in Euclidean space**: for `k < N` the `k`-skeleton of a polytope of dimension `N + 1`
has a continuous injective map to `ℝ^N`. -/
theorem exists_injective_skeleton_euclideanSpace (hP : IsPolytope P) {N k : ℕ}
    (hd : affineDim P = N + 1) (hk : k < N) :
    ∃ f : C(Polytope.skeleton P k, EuclideanSpace ℝ (Fin N)), Function.Injective f := by
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hd
  obtain ⟨x₀, h₀⟩ := hne.intrinsicInterior hP.convex
  have h₀P := intrinsicInterior_subset h₀
  -- a linear map that is injective on the directions of `P`
  let e : vectorSpan ℝ P ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [← affineDim_def, hd, finrank_euclideanSpace_fin])
  obtain ⟨T, hT⟩ := LinearMap.exists_extend e.toLinearMap
  have hTe (v : vectorSpan ℝ P) : T v = e v := LinearMap.congr_fun hT v
  have hTinj : ∀ v ∈ vectorSpan ℝ P, T v = 0 → v = 0 := fun v hv h => by
    rw [hTe ⟨v, hv⟩, LinearEquiv.map_eq_zero_iff] at h
    exact congrArg Subtype.val h
  have hTc : Continuous T := T.continuous_of_finiteDimensional
  -- the relative boundary
  let B : Set E := P \ intrinsicInterior ℝ P
  have hT0 (x : B) : T (x - x₀) ≠ 0 := fun h => x.2.2 <| by
    rw [sub_eq_zero.1 (hTinj _ (vsub_mem_vectorSpan ℝ x.2.1 h₀P) h)]
    exact h₀
  let q : B → Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1 := fun x =>
    ⟨‖T (x - x₀)‖⁻¹ • T (x - x₀), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hT0 x))]⟩
  have hqT : Continuous fun x : B => T (x - x₀) :=
    hTc.comp (continuous_subtype_val.sub continuous_const)
  have hqc : Continuous q := Continuous.subtype_mk
    ((hqT.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hT0 x)).smul hqT) _
  have hqi : Function.Injective q := by
    intro x y hxy
    have h1 : ‖T (x - x₀)‖⁻¹ • T (x - x₀) = ‖T (y - x₀)‖⁻¹ • T (y - x₀) := congrArg Subtype.val hxy
    have hx0 := norm_pos_iff.2 (hT0 x)
    have hy0 := norm_pos_iff.2 (hT0 y)
    set s := ‖T (x - x₀)‖ * ‖T (y - x₀)‖⁻¹ with hs
    have hs0 : 0 < s := by positivity
    have h2 : (x : E) - x₀ = s • (y - x₀) := by
      refine sub_eq_zero.1 (hTinj _ (sub_mem (vsub_mem_vectorSpan ℝ x.2.1 h₀P)
        (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ y.2.1 h₀P))) ?_)
      rw [map_sub, map_smul, hs, mul_smul, ← h1, smul_smul, mul_inv_cancel₀ hx0.ne', one_smul,
        sub_self]
    have h3 : (y : E) - x₀ = s⁻¹ • (x - x₀) := by rw [h2, inv_smul_smul₀ hs0.ne']
    have h4 := one_le_of_sub_eq_smul hP h₀ x.2.1 x.2.2 y.2.1 hs0 h2
    have h5 := one_le_of_sub_eq_smul hP h₀ y.2.1 y.2.2 x.2.1 (inv_pos.2 hs0) h3
    have h6 : s = 1 := ((one_le_inv₀ hs0).1 h5).antisymm h4
    rw [h6, one_smul] at h2
    exact Subtype.ext (sub_left_injective h2)
  -- a point of a facet that does not lie in the skeleton
  obtain ⟨F, hF, hFne, hFd⟩ := exists_isKFace hP hne (k := N) (by omega)
  obtain ⟨z, hz⟩ := hFne.intrinsicInterior (hF.convex hP.convex)
  have hzF := intrinsicInterior_subset hz
  have hzP := hF.subset hzF
  have hFz := (eq_minimalFace_iff_mem_intrinsicInterior hP hF hzP).2 hz
  have hzB : z ∈ B := ⟨hzP, fun h => by
    rw [hF.eq_of_mem_intrinsicInterior hzF h] at hFd
    omega⟩
  have hzS : z ∉ Polytope.skeleton P k := fun h => by
    rw [mem_skeleton_iff hP hzP, ← hFz, hFd] at h
    omega
  have hSB : Polytope.skeleton P k ⊆ B := fun x hx => by
    have hxP := skeleton_subset P k hx
    refine ⟨hxP, fun hi => ?_⟩
    rw [mem_skeleton_iff hP hxP,
      ← (eq_minimalFace_iff_mem_intrinsicInterior hP (isFace_self P) hxP).2 hi] at hx
    omega
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (N + 1))) = N + 1) := ⟨by simp⟩
  let σ := stereographic' N (q ⟨z, hzB⟩)
  have hsrc (x : Polytope.skeleton P k) : q (inclusion hSB x) ∈ σ.source := by
    rw [stereographic'_source, mem_compl_iff, mem_singleton_iff]
    intro h
    have h1 : (x : E) = z := congrArg Subtype.val (hqi h)
    exact hzS (h1 ▸ x.2)
  refine ⟨⟨fun x => σ (q (inclusion hSB x)), σ.continuousOn.comp_continuous
    (hqc.comp (continuous_inclusion hSB)) hsrc⟩, fun x y hxy => ?_⟩
  exact inclusion_injective hSB (hqi (σ.injOn (hsrc x) (hsrc y) hxy))

/-- **Skeleta of polytopes of different dimensions** (compare B. Grünbaum, *On the facial structure
of convex polytopes*, Bull. Amer. Math. Soc. 71 (1965), 559–560, Theorem 2): the `n`-skeleton of a
polytope of dimension at least `2n + 2` has no continuous injective map to the `n`-skeleton of a
polytope of dimension `2n + 1`. -/
theorem not_injective_skeleton (hP : IsPolytope P) (hQ : IsPolytope Q) {n : ℕ}
    (hdP : affineDim P = 2 * n + 1) (hdQ : 2 * n + 2 ≤ affineDim Q)
    (f : C(Polytope.skeleton Q n, Polytope.skeleton P n)) : ¬ Function.Injective f := by
  intro hf
  have hQne : Q.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hdQ
  -- a face of dimension `2n + 2` and the coordinates of the simplex on it
  obtain ⟨F, hF, hFne, hFd⟩ := exists_isKFace hQ hQne hdQ
  have hFP := hQ.of_isFace hF
  obtain ⟨h, hh⟩ := exists_isSimplexCoordinates hFP hFne hFd
  obtain ⟨g, hgc, hgb, hhg, -⟩ := hh.exists_inverse hFP.isCompact
  have hgS : ∀ x ∈ Simplex (2 * n + 2), (supp x).card ≤ n + 1 → g x ∈ Polytope.skeleton Q n := by
    intro x hx hxn
    refine skeleton_subset_of_isFace hQ hF ((mem_skeleton_iff hFP (hgb.mapsTo hx)).2 ?_)
    have h1 := hh.affineDim_lt _ (hgb.mapsTo hx)
    rw [hhg x hx] at h1
    omega
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- a segment has two vertices
    have hPne : P.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      simp at hdP
    obtain ⟨a, b, -, rfl⟩ := exists_eq_segment_of_affineDim_eq_one hP hdP
    have hS : Polytope.skeleton (segment ℝ a b) 0 ⊆ {a, b} := fun x hx => by
      rw [← extremePoints_segment_eq, ← affineDim_minimalFace_eq_zero_iff hP
        (skeleton_subset _ _ hx)]
      exact Nat.le_zero.1 ((mem_skeleton_iff hP (skeleton_subset _ _ hx)).1 hx)
    let v (j : Fin 3) : Polytope.skeleton Q 0 :=
      ⟨g (Pi.single j 1), hgS _ (single_mem_simplex j) (by
        simp [supp, Pi.single_apply, Finset.filter_eq'])⟩
    have hv : Function.Injective v := fun i j hij => by
      have h1 := hgb.injOn (single_mem_simplex i) (single_mem_simplex j)
        (congrArg Subtype.val hij)
      by_contra hne
      have h2 := congrFun h1 i
      simp [hne] at h2
    have h1 := Set.ncard_le_ncard (s := range fun j => (f (v j) : E)) (t := {a, b})
      (range_subset_iff.2 fun j => hS (f (v j)).2)
    have hinj : Function.Injective fun j => (f (v j) : E) :=
      Subtype.val_injective.comp (hf.comp hv)
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin] at h1
    have h2 := Set.ncard_insert_le a {b}
    rw [Set.ncard_singleton] at h2
    omega
  · -- the theorem of van Kampen and Flores
    obtain ⟨u, hu⟩ := exists_injective_skeleton_euclideanSpace hP hdP (show n < 2 * n by omega)
    let K := (⊤ : AbstractSimplicialComplex (Fin (2 * n + 2 + 1))).skeleton n
    have hK (x : K.Realization) : (x.1 : Fin (2 * n + 2 + 1) → ℝ) ∈ Simplex (2 * n + 2) ∧
        (supp (x.1 : Fin (2 * n + 2 + 1) → ℝ)).card ≤ n + 1 := by
      obtain ⟨h1, h2, h3⟩ := TauCeti.mem_standardGeometricComplex_space_iff.1 x.2
      rw [Finsupp.sum_fintype _ _ fun _ => rfl] at h2
      refine ⟨⟨h1, h2⟩, ?_⟩
      have h4 : supp (x.1 : Fin (2 * n + 2 + 1) → ℝ) = x.1.support := by
        ext i
        simp [supp]
      rw [h4]
      exact (AbstractSimplicialComplex.mem_skeleton.1 h3).2
    let w : C(K.Realization, Polytope.skeleton Q n) :=
      ⟨fun x => ⟨g x.1, hgS _ (hK x).1 (hK x).2⟩, Continuous.subtype_mk
        (hgc.comp_continuous (AbstractSimplicialComplex.continuous_realization_coe K)
          fun x => (hK x).1) _⟩
    refine SimplicialTopology.not_injective_realization_skeleton (d := n) (by simp)
      (u.comp (f.comp w)) (hu.comp (hf.comp fun x y hxy => ?_))
    exact AbstractSimplicialComplex.injective_realization_coe K
      (hgb.injOn (hK x).1 (hK y).1 (congrArg Subtype.val hxy))

/-- **The `n`-skeleton of a polytope of dimension `2n + 1` is not homeomorphic to the `n`-skeleton
of a polytope of dimension `d ≥ 2n + 2`** (B. Grünbaum, *On the facial structure of convex
polytopes*, Bull. Amer. Math. Soc. 71 (1965), 559–560, Theorem 2). -/
theorem isEmpty_homeomorph_skeleton (hP : IsPolytope P) (hQ : IsPolytope Q) {n : ℕ}
    (hdP : affineDim P = 2 * n + 1) (hdQ : 2 * n + 2 ≤ affineDim Q) :
    IsEmpty (Polytope.skeleton P n ≃ₜ Polytope.skeleton Q n) :=
  ⟨fun φ => not_injective_skeleton hP hQ hdP hdQ ⟨φ.symm, φ.symm.continuous⟩ φ.symm.injective⟩

/-! ### Complete graphs -/

/-- Let `h` be coordinates of the simplex on a polytope `P`. Two vertices of `P` whose images lie in
a face of the simplex are joined by a path in the graph of `P` whose vertices are mapped to this
face. -/
theorem exists_walk_of_supp_subset (hP : IsPolytope P) {d : ℕ} {h : E → Fin (d + 1) → ℝ}
    (hh : IsSimplexCoordinates P d h) (S : Finset (Fin (d + 1))) {u v : P.extremePoints ℝ}
    (hu : supp (h u) ⊆ S) (hv : supp (h v) ⊆ S) :
    ∃ p : (graph P).Walk u v, ∀ w ∈ p.support, supp (h w) ⊆ S := by
  obtain ⟨g, hgc, hgb, hhg, hgh⟩ := hh.exists_inverse hP.isCompact
  let A : Set (Fin (d + 1) → ℝ) := {x | x ∈ Simplex d ∧ supp x ⊆ S}
  let X : Set E := {p ∈ P | supp (h p) ⊆ S}
  let Γ : GeometricPolyhedralComplex E := (faceComplex hP).restrict
    {F | IsFace P F ∧ F.Nonempty ∧ F ⊆ X} (fun F hF => ⟨hF.1, hF.2.1⟩) fun F hF G hG hne =>
      ⟨hF.1.trans hP hG, hne, hG.subset.trans hF.2.2⟩
  have hXA : X = g '' A := by
    ext p
    constructor
    · rintro ⟨hp, hpS⟩
      exact ⟨h p, ⟨hh.bijOn.mapsTo hp, hpS⟩, hgh p hp⟩
    · rintro ⟨x, ⟨hx, hxS⟩, rfl⟩
      exact ⟨hgb.mapsTo hx, by rwa [hhg x hx]⟩
  have hA : Convex ℝ A := by
    have h1 : A = {y | y ∈ Simplex d ∧ ∀ j ∉ S, y j = 0} := by
      ext y
      refine and_congr_right fun _ => ⟨fun hy j hj => ?_, fun hy j hj => ?_⟩
      · by_contra h0
        exact hj (hy (by simpa [supp] using h0))
      · by_contra h0
        exact (by simpa [supp] using hj : y j ≠ 0) (hy j h0)
    rw [h1]
    exact (isFace_simplex_supp_subset S).convex (Polytope.convex_simplex d)
  have hX : IsPreconnected X := by
    rw [hXA]
    exact hA.isPreconnected.image g (hgc.mono fun x hx => hx.1)
  have hXΓ : X ⊆ ⋃₀ Γ.cells := fun p hp => ⟨minimalFace P p, ⟨isFace_minimalFace hP hp.1,
    minimalFace_nonempty P p, fun r hr => ⟨minimalFace_subset_self hp.1 hr,
      (hh.supp_subset p hp.1 r hr).trans hp.2⟩⟩, mem_minimalFace P p⟩
  have hvert (w : P.extremePoints ℝ) (hw : supp (h w) ⊆ S) : (w : E) ∈ Γ.vertices := by
    rw [GeometricPolyhedralComplex.mem_vertices_iff]
    exact ⟨(isFace_singleton_iff hP).2 w.2, singleton_nonempty _,
      singleton_subset_iff.2 ⟨w.2.1, hw⟩⟩
  have hΓv (w : Γ.vertices) : (w : E) ∈ P.extremePoints ℝ ∧ supp (h w) ⊆ S := by
    have h1 := GeometricPolyhedralComplex.mem_vertices_iff.1 w.2
    exact ⟨(isFace_singleton_iff hP).1 h1.1, (h1.2.2 rfl).2⟩
  obtain ⟨p⟩ := GeometricPolyhedralComplex.reachable_of_isPreconnected (Γ := Γ) (A := univ)
    (hP.finite_faces.subset fun F hF => hF.1) hX hXΓ
    (fun C hC _ => by
      obtain ⟨w, hw, -⟩ := exists_vertex_max (Γ.isPolytope hC) (Γ.nonempty hC) 0
      exact ⟨⟨w, GeometricPolyhedralComplex.mem_vertices_of_mem_extremePoints hC hw⟩, mem_univ _,
        hw.1⟩)
    (fun C hC _ a b ha hb => GeometricPolyhedralComplex.reachable_of_mem_cell hC (isFace_empty C)
      (fun _ _ _ => mem_univ _) ha (notMem_empty _) hb (notMem_empty _))
    (u := ⟨⟨u, hvert u hu⟩, mem_univ _⟩) (v := ⟨⟨v, hvert v hv⟩, mem_univ _⟩)
    ⟨u.2.1, hu⟩ ⟨v.2.1, hv⟩
  let φ : Γ.graph.induce univ →g graph P :=
    ⟨fun w => ⟨w.1, (hΓv w.1).1⟩, fun {a b} hab =>
      ⟨fun h' => hab.1 (Subtype.ext (congrArg (fun x : P.extremePoints ℝ => (x : E)) h')), hab.2.1⟩⟩
  refine ⟨p.map φ, fun w hw => ?_⟩
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
  obtain ⟨w', -, rfl⟩ := hw
  exact (hΓv w'.1).2

/-- **The graph of a polytope of dimension `d` contains a subdivision of the complete graph on
`d + 1` vertices** (B. Grünbaum, *On the facial structure of convex polytopes*, Bull. Amer. Math.
Soc. 71 (1965), 559–560, Corollary 1; B. Grünbaum and T. S. Motzkin). -/
theorem isTopologicalMinorOf_graph (hP : IsPolytope P) (hne : P.Nonempty) {d : ℕ}
    (hd : affineDim P = d) : IsTopologicalMinorOf (⊤ : SimpleGraph (Fin (d + 1))) (graph P) := by
  classical
  obtain ⟨h, hh⟩ := exists_isSimplexCoordinates hP hne hd
  obtain ⟨g, hgc, hgb, hhg, hgh⟩ := hh.exists_inverse hP.isCompact
  have hsingle (j : Fin (d + 1)) : supp (Pi.single j 1 : Fin (d + 1) → ℝ) = {j} := by
    ext i
    simp [supp, Pi.single_apply]
  have hsupp (j : Fin (d + 1)) : supp (h (g (Pi.single j 1))) = {j} := by
    rw [hhg _ (single_mem_simplex j), hsingle]
  have hext (j : Fin (d + 1)) : g (Pi.single j 1) ∈ P.extremePoints ℝ := by
    have h1 := hgb.mapsTo (single_mem_simplex j)
    rw [← affineDim_minimalFace_eq_zero_iff hP h1, ← Nat.lt_one_iff]
    have h2 := hh.affineDim_lt _ h1
    rwa [hsupp, Finset.card_singleton] at h2
  let φ (j : Fin (d + 1)) : P.extremePoints ℝ := ⟨g (Pi.single j 1), hext j⟩
  have hφ (j : Fin (d + 1)) : supp (h (φ j)) = {j} := hsupp j
  have hw (a b : Fin (d + 1)) := exists_walk_of_supp_subset hP hh {a, b} (u := φ a) (v := φ b)
    (by simp [hφ]) (by simp [hφ])
  choose p hp using hw
  have hp' (a b : Fin (d + 1)) : ∀ w ∈ (p a b).bypass.support, supp (h w) ⊆ {a, b} :=
    fun w hw => hp a b w ((p a b).support_bypass_subset_support hw)
  refine ⟨φ, fun a b _ => (p a b).bypass, fun a b hab => ?_, fun a b _ => (p a b).bypass_isPath,
    fun a b _ w hw => ?_, fun a b hab c e hce hne v hv hv' => ?_⟩
  · have h1 := hφ a
    rw [hab, hφ b] at h1
    exact (Finset.singleton_injective h1).symm
  · have h1 := hp' a b _ hw
    rw [hφ] at h1
    simpa using h1
  · -- a common vertex of two paths is mapped to a vertex of the simplex
    have h1 := hh.bijOn.mapsTo v.2.1
    obtain ⟨j, hj⟩ := supp_nonempty_of_mem_simplex h1
    have h2 : supp (h v) = {j} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨hj, fun i hi => ?_⟩
      by_contra hij
      have h3 := hp' a b v hv
      have h4 := hp' c e v hv'
      have h5 := h3 hi
      have h6 := h3 hj
      have h7 := h4 hi
      have h8 := h4 hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at h5 h6 h7 h8
      refine hne ?_
      rw [Sym2.eq_iff]
      grind
    refine ⟨j, Subtype.ext ?_⟩
    refine hh.bijOn.injOn (hext j).1 v.2.1 ?_
    rw [hhg _ (single_mem_simplex j)]
    funext i
    have h3 : ∀ i, i ≠ j → h v i = 0 := fun i hi => by
      by_contra h0
      have : i ∈ supp (h v) := by simpa [supp] using h0
      rw [h2] at this
      exact hi (Finset.mem_singleton.1 this)
    by_cases hi : i = j
    · subst hi
      rw [Pi.single_eq_same, ← h1.2]
      exact Finset.sum_eq_single i (fun k _ hk => h3 k hk) (by simp)
    · rw [Pi.single_eq_of_ne hi, h3 i hi]

end TopComb.Polytopes
