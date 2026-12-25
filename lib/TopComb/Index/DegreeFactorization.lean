module

public import TopComb.Dimension.RelativeExtension
public import TopComb.Dimension.Sphere
public import TopComb.Index.BoundaryDegree
public import TopComb.Index.SphereDegree
public import PaperLib.Topology.Dimension.LocalDimension
public import PaperLib.Topology.Dimension.TotallyNormal

/-!
# The degree of a map which factors through a space of small dimension

A map between closed oriented manifolds has degree `0` if it factors through a space with vanishing
homology in the top dimension, or, for maps to a sphere, through a space of smaller covering
dimension. The two statements are used for the existence of equivariant maps in Kushkuley and
Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, §5.4 (pp. 116–117).

* `TopComb.homotopic_of_hasCoveringDimLE`: two maps from a metrizable space of dimension at most `n`
  to a compact Euclidean neighborhood retract which is connected below `n + 1` are homotopic.
* `TopComb.degree_comp_eq_zero_of_subsingleton_homology`: factorization through a space with
  vanishing homology in dimension `n`.
* `TopComb.degree_comp_eq_zero_of_hasCoveringDimLE`: factorization through a space of smaller
  dimension.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric TauCeti unitInterval

namespace TopComb

/-- Two maps from a metrizable space of covering dimension at most `n` to a compact Euclidean
neighborhood retract which is connected below `n + 1` are homotopic. -/
theorem homotopic_of_hasCoveringDimLE {X Y : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (hr : IsEuclideanNeighborhoodRetract Y) {n : ℕ}
    (hY : IsConnBelow (n + 1) Y) (hd : HasCoveringDimLE X n) (f g : C(X, Y)) :
    f.Homotopic g := by
  classical
  let := metrizableSpaceMetric X
  let B : Set (X × I) := {p | p.2 = 0 ∨ p.2 = 1}
  have h0 : IsClosed {p : X × I | p.2 = 0} := isClosed_singleton.preimage continuous_snd
  have h1 : IsClosed {p : X × I | p.2 = 1} := isClosed_singleton.preimage continuous_snd
  let u (p : X × I) := if p.2 = 0 then f p.1 else g p.1
  have hu : ContinuousOn u B := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ h0 h1
    · exact (f.continuous.comp continuous_fst).continuousOn.congr fun p hp => ite_eq_left hp
    · refine (g.continuous.comp continuous_fst).continuousOn.congr fun p hp => ite_eq_right ?_
      rw [show p.2 = 1 from hp]
      exact one_ne_zero
  obtain ⟨F, hF⟩ := exists_extension_of_hasCoveringDimLE_compl_of_isEuclideanNeighborhoodRetract
    (A := B) (IsEmbedding.subtypeVal.hasCoveringDimLE (hd.prod_Icc_of_paracompact 0 1)) hr hY
    (h0.union h1) ⟨_, hu.domRestrict⟩
  exact ⟨{
    toFun := fun p => F (p.2, p.1)
    continuous_toFun := by fun_prop
    map_zero_left := fun x => (hF ⟨(x, 0), Or.inl rfl⟩).trans (ite_eq_left rfl)
    map_one_left := fun x => (hF ⟨(x, 1), Or.inr rfl⟩).trans (ite_eq_right one_ne_zero) }⟩

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

/-- **Factorization through a space without homology in the top dimension.** If `Hₙ(X; ℤ) = 0`, a
map between closed oriented `n`-manifolds which factors through `X` has degree `0`. -/
theorem degree_comp_eq_zero_of_subsingleton_homology {n : ℕ} (o : HomologicalOrientation M E n)
    (hE : finrank ℝ E = n) {N F : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F N] (o' : HomologicalOrientation N F n) (hF : finrank ℝ F = n)
    {X : Type} [TopologicalSpace X]
    (hX : Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)))
    (g : C(X, N)) (f : C(M, X)) : o.degree o' hE (g.comp f) = 0 := by
  have h := o.mapFundamentalClass_eq_degree_smul o' hE hF (g.comp f)
  rw [o.mapFundamentalClass_comp, Subsingleton.elim (o.mapFundamentalClass hE f) 0,
    _root_.map_zero] at h
  exact (o'.fundamentalClassEquiv hF).injective
    ((o'.fundamentalClassEquiv_apply hF _).trans (h.symm.trans (_root_.map_zero _).symm))

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m : ℕ}
  [Fact (finrank ℝ V = m + 1 + 1)] (o : HomologicalOrientation M E (m + 1))
  (hE : finrank ℝ E = m + 1)
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))

/-- **Factorization through a space of smaller dimension.** A map from a closed oriented
`n`-manifold to the `n`-sphere has degree `0` if it factors through a metrizable space of covering
dimension less than `n`. -/
theorem degree_comp_eq_zero_of_hasCoveringDimLE {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    {n : ℕ} (hX : HasCoveringDimLE X n) (hn : n < m + 1) (g : C(X, sphere (0 : V) 1))
    (f : C(M, X)) : o.degree oS hE (g.comp f) = 0 := by
  have hV : finrank ℝ V = m + 1 + 1 := Fact.out
  have : ConnectedSpace (sphere (0 : V) 1) := BoundaryDegree.connectedSpace_sphere (m := m)
  have : Nontrivial (sphere (0 : V) 1) := by
    have : Nontrivial V := nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨x⟩ : Nonempty (sphere (0 : V) 1) := inferInstance
    refine ⟨x, -x, fun h => ?_⟩
    have h' : (x : V) = -x := congrArg Subtype.val h
    have h0 : (x : V) = 0 := by
      have : (2 : ℝ) • (x : V) = 0 := by rw [two_smul, ← eq_neg_iff_add_eq_zero]; exact h'
      simpa using this
    simpa [h0] using mem_sphere_zero_iff_norm.mp x.2
  obtain ⟨y⟩ : Nonempty (sphere (0 : V) 1) := inferInstance
  have h := homotopic_of_hasCoveringDimLE (isEuclideanNeighborhoodRetract_sphere V (by omega))
    (isConnBelow_sphere_of_finrank (by omega)) hX g (ContinuousMap.const X y)
  exact SphereDegree.degree_eq_zero_of_homotopic_const o oS hE finrank_euclideanSpace_fin (y := y)
    (h.comp (ContinuousMap.Homotopic.refl f))

end TopComb
