module

public import TopComb.TopObstruction.BoundaryCycle
public import TopComb.TopObstruction.Hurewicz
public import TopComb.TopObstruction.Layer
public import TopComb.Connectivity.Skeleton
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere

@[expose] public section

/-!
# Obstruction classes on simplex boundaries

For a simply connected space `Y`, maps from the boundary of a `(q + 1)`-simplex to `Y`, with
`q ≥ 2`, represent elements of `π_q(Y)`. When the maps are restrictions of a single map on the
`q`-skeleton of a `(q + 2)`-simplex, the alternating sum of their classes vanishes. We use the
Hurewicz isomorphism on this skeleton and on the boundaries, all `(q − 1)`-connected.
The homotopy groups of `Y` below degree `q` need only vanish through degree one.
-/

noncomputable section

open AbstractSimplicialComplex TopologicalSpace

namespace TopComb.TopObstruction

/-- The realization of the skeleton, written in barycentric coordinates. -/
def layerHomeomorph (m k : ℕ) [NeZero k] :
    ((⊤ : AbstractSimplicialComplex (Fin k)).skeleton m).Realization ≃ₜ Layer (m + 1) k :=
  let K : AbstractSimplicialComplex (Fin k) := ⊤
  (isClosedEmbedding_realizationMap (K.skeleton_le m)).isEmbedding.toHomeomorph.trans
    (realizationTopHomeomorphStdSimplex.subtype fun x => by
      change x ∈ Set.range (realizationMap (K.skeleton_le m)) ↔
        (realizationTopHomeomorphStdSimplex x).weights.support.card ≤ m + 1
      have he : (realizationTopHomeomorphStdSimplex x).weights = x.1 :=
        Finsupp.ext (realizationTopHomeomorphStdSimplex_apply x)
      rw [range_realizationMap_skeleton, he]
      rfl)

theorem layerHomeomorph_weights (m k : ℕ) [NeZero k]
    (p : ((⊤ : AbstractSimplicialComplex (Fin k)).skeleton m).Realization) :
    (layerHomeomorph m k p).1.weights = p.1 := by
  let h := (⊤ : AbstractSimplicialComplex (Fin k)).skeleton_le m
  change (realizationTopHomeomorphStdSimplex (realizationMap h p)).weights = _
  ext i
  rw [realizationTopHomeomorphStdSimplex_apply, realizationMap_val]

theorem layerHomeomorph_coface {n : ℕ} (i : Fin (n + 5)) (p : obBoundary n) :
    layerHomeomorph (n + 2) (n + 5) (obCoface i p) =
      Layer.push (n + 3) i.succAbove (layerHomeomorph (n + 2) (n + 4) p) := by
  apply Subtype.ext
  apply Convexity.StdSimplex.ext
  change (layerHomeomorph (n + 2) (n + 5) (obCoface i p)).1.weights =
    ((layerHomeomorph (n + 2) (n + 4) p).1.map i.succAbove).weights
  rw [Convexity.StdSimplex.weights_map, layerHomeomorph_weights, layerHomeomorph_weights]
  exact (obCofaceMap i).realizationMap_val p

/-- The `m`-skeleton of a nonempty simplex is `(m − 1)`-connected. -/
theorem isConnBelow_simplex_skeleton (m k : ℕ) [NeZero k] :
    IsConnBelow m ((⊤ : AbstractSimplicialComplex (Fin k)).skeleton m).Realization := by
  rw [← isConnBelow_realization_iff_skeleton]
  have hc : PreAbstractSimplicialComplex.IsCone
      (⊤ : AbstractSimplicialComplex (Fin k)).toPreAbstractSimplicialComplex 0 :=
    ⟨AbstractSimplicialComplex.singleton_mem _ _, fun _ _ =>
      TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.insert_nonempty _ _)⟩
  have := contractibleSpace_realization_of_isCone hc
  exact IsConnBelow.of_contractibleSpace m

/-- The codimension-one skeleton of a simplex is its boundary sphere. -/
theorem nonempty_obBoundary_homeomorph_sphere (n : ℕ) :
    Nonempty (obBoundary n ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) := by
  have he : (⊤ : AbstractSimplicialComplex (Fin (n + 4))).skeleton (n + 2) =
      standardSuccSimplexBoundary (n + 2) := by
    apply SetLike.ext
    intro s
    rw [mem_skeleton, TauCeti.AbstractSimplicialComplex.mem_top_iff,
      mem_standardSuccSimplexBoundary_iff, Finset.ssubset_univ_iff,
      ← Finset.card_lt_iff_ne_univ, Fintype.card_fin]
    exact and_congr_right' (by omega)
  unfold obBoundary
  rw [he]
  exact ⟨realizationStandardSuccSimplexBoundaryHomeomorphSphere (n + 2)⟩

/-- **Boundary classes and their cocycle relation**, for Theorem 6.3 of arXiv:1502.02975.
Every element of `π_{n+2}(Y,y)` is represented by a map of a simplex boundary. The class is
invariant under free homotopy and detects null-homotopy. The alternating sum of the classes of
all facet restrictions vanishes. -/
theorem exists_boundaryClass {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    (y : Y) (n : ℕ) :
    ∃ c : C(Rim (n + 3), Y) → Additive (HomotopyGroup (Fin (n + 2)) Y y),
      Function.Surjective c ∧ (∀ f, c f = 0 ↔ f.Nullhomotopic) ∧
      (∀ f g, f.Homotopic g → c f = c g) ∧
      ∀ F : C(Layer (n + 3) (n + 5), Y), ∑ i : Fin (n + 5), (-1 : ℤ) ^ i.val •
        c (F.comp (Layer.push (n + 3) i.succAbove)) = 0 := by
  obtain ⟨z, hz, hsum⟩ := exists_boundaryCycle n
  obtain ⟨e⟩ := nonempty_obBoundary_homeomorph_sphere n
  let b : obBoundary n ≃ₜ Rim (n + 3) := layerHomeomorph (n + 2) (n + 4)
  let d : obSkeleton n ≃ₜ Layer (n + 3) (n + 5) := layerHomeomorph (n + 2) (n + 5)
  have hb : IsConnBelow (n + 2) (obBoundary n) :=
    isConnBelow_simplex_skeleton (n + 2) (n + 4)
  have hd : IsConnBelow (n + 2) (obSkeleton n) :=
    isConnBelow_simplex_skeleton (n + 2) (n + 5)
  let b' : C(obBoundary n, Rim (n + 3)) := ⟨b, b.continuous⟩
  let bi : C(Rim (n + 3), obBoundary n) := ⟨b.symm, b.symm.continuous⟩
  let d' : C(obSkeleton n, Layer (n + 3) (n + 5)) := ⟨d, d.continuous⟩
  refine ⟨fun f => liftClass hb y (f.comp b') z, ?_, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨g, hg⟩ := surjective_liftClass hb y e hz a
    refine ⟨g.comp bi, ?_⟩
    have h : (g.comp bi).comp b' = g :=
      ContinuousMap.ext fun x => congrArg g (b.symm_apply_apply x)
    dsimp only
    rw [h]
    exact hg
  · intro f
    rw [liftClass_eq_zero_iff hb y e hz]
    refine ⟨fun h => ?_, fun h => h.comp_left _⟩
    have he : (f.comp b').comp bi = f :=
      ContinuousMap.ext fun x => congrArg f (b.apply_symm_apply x)
    exact he ▸ h.comp_left bi
  · intro f g h
    dsimp only
    rw [liftClass_homotopic hb y (h.comp (.refl b'))]
  · intro F
    have h := congrArg (liftClass hd y (F.comp d')) hsum
    rw [map_sum, map_zero] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    have he : (F.comp (Layer.push (n + 3) i.succAbove)).comp b' =
        (F.comp d').comp (obCoface i) :=
      ContinuousMap.ext fun x => congrArg F (layerHomeomorph_coface i x).symm
    dsimp only
    rw [he, liftClass_comp hd hb, map_zsmul]

end TopComb.TopObstruction
