module

public import TopComb.Manifold.OrientationCover
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
public import PaperLib.AlgebraicTopology.Sphere.HairyBall
public import PaperLib.AlgebraicTopology.Sphere.HopfClassification

/-!
# The theorems of Brouwer's paper on mappings of manifolds

L. E. J. Brouwer, *Über Abbildung von Mannigfaltigkeiten*, Math. Ann. 71 (1911), 97–115. The paper
introduces the degree of a map of manifolds and proves four theorems. This module states them for
topological manifolds and for the unit sphere of a finite-dimensional real space.

* Satz 1 (p. 106): `TopComb.BrouwerMappings.existsUnique_degree`,
  `TopComb.BrouwerMappings.degree_eq_of_homotopic`,
  `TopComb.BrouwerMappings.degree_eq_sum_localIndex`: a map of closed oriented manifolds of the same
  dimension has a degree, which does not change under homotopies and is the signed number of
  preimages of every point with finite fibre. If the target is not compact or has no orientation,
  then the image of the fundamental class is zero:
  `TopComb.BrouwerMappings.mapFundamentalClass_eq_zero_of_noncompactSpace`,
  `TopComb.BrouwerMappings.mapFundamentalClass_eq_zero_of_isEmpty`.
* Satz 2 (p. 112): `TopComb.BrouwerMappings.exists_eq_zero_of_tangent`, a continuous tangent vector
  field on a sphere of even dimension has a zero.
* Satz 3 (p. 114): `TopComb.BrouwerMappings.sphereDegree_of_forall_ne`, a map of the `n`-sphere to
  itself without fixed point has degree `(-1) ^ (n + 1)`, with the consequences
  `TopComb.BrouwerMappings.exists_fixedPoint_of_not_dense`,
  `TopComb.BrouwerMappings.exists_fixedPoint_of_homotopic_id`,
  `TopComb.BrouwerMappings.exists_fixedPoint_of_homotopic_reflection` (Folgerungen 1–3).
* Satz 4 (p. 115): `TopComb.BrouwerMappings.exists_fixedPoint_of_homeomorph_closedBall`, a map of
  an `n`-dimensional element to itself has a fixed point. It is derived from the first consequence
  by doubling, as in the paper.

The paper works with triangulated manifolds and simplicial approximations and counts the simplices
that cover a point with positive and with negative orientation. Here a manifold is a Hausdorff
space with charts in a normed space, with an orientation given by generators of its local homology
groups, and the degree is that of `TauCeti.HomologicalOrientation.degree`. The degree
`ContinuousMap.sphereDegree` of maps of spheres is vendored from PaperLib; the two agree by
`TopComb.BrouwerMappings.degree_eq_sphereDegree`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Metric Module Set TauCeti TopologicalSpace
open scoped ContinuousMap InnerProductSpace

namespace TopComb.BrouwerMappings

/-! ### Satz 1: the degree -/

section Degree

variable {M N E F : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  {n : ℕ} (o : HomologicalOrientation M E n) (o' : HomologicalOrientation N F n)

/-- **Brouwer's degree theorem**, existence (Brouwer 1911, Satz 1). For a continuous map `f : M → N`
of oriented `n`-manifolds, `M` compact and `N` connected, there is a unique integer `c` such that
`f` covers every point `y` of `N` with multiplicity `c`: the image of the fundamental class of `M`
in the local homology group `Hₙ(N, N ∖ {y})` is `c` times the local orientation of `N` at `y`. -/
theorem existsUnique_degree [ConnectedSpace N] (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)
    (f : C(M, N)) :
    ∃! c : ℤ, ∀ (y : N) (h : IsCompact (f ⁻¹' {y})),
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f (subset_refl _) n
        (o.fundamentalClassOn hE h) = c • (o' y).val := by
  have key : ∀ (y : N) (h : IsCompact (f ⁻¹' {y})) (c : ℤ),
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f (subset_refl _) n
        (o.fundamentalClassOn hE h) = c • (o' y).val ↔ o.degree o' hE f = c := fun y h c => by
    rw [← o.localDegree_eq_iff o' hE hF f h,
      o.localDegree_eq_degree o' hE hF f.continuous.isProperMap]
  obtain ⟨y⟩ := ‹ConnectedSpace N›.toNonempty
  exact ⟨o.degree o' hE f, fun z h => (key z h _).2 rfl, fun c hc =>
    ((key y (f.continuous.isProperMap.isCompact_preimage isCompact_singleton) c).1 (hc y _)).symm⟩

/-- **Brouwer's degree theorem**, homotopy invariance (Brouwer 1911, Satz 1): homotopic maps of
oriented `n`-manifolds with compact source have the same degree. -/
theorem degree_eq_of_homotopic (hE : finrank ℝ E = n) (hF : finrank ℝ F = n) {f g : C(M, N)}
    (h : f.Homotopic g) : o.degree o' hE f = o.degree o' hE g :=
  h.elim fun H => o.degree_eq_of_homotopy o' hE hF H H.continuous.isProperMap

/-- **Brouwer's degree theorem**, covering number (Brouwer 1911, Satz 1): the degree is the sum of
the local indices of `f` at the preimages of any point that has finitely many preimages. At a point
at which `f` is a local homeomorphism the local index is `1` or `-1`
(`TauCeti.HomologicalOrientation.localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn`). -/
theorem degree_eq_sum_localIndex [ConnectedSpace N] (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)
    (f : C(M, N)) {y : N} (hy : (f ⁻¹' {y}).Finite) :
    o.degree o' hE f = ∑ x ∈ hy.toFinset, o.localIndex o' f x :=
  o.degree_eq_sum_localIndex o' hE hF f.continuous.isProperMap hy

/-- A map from a closed oriented manifold whose image is not dense has degree zero (Brouwer 1911,
p. 106). -/
theorem degree_eq_zero_of_not_denseRange [ConnectedSpace N] (hE : finrank ℝ E = n)
    (hF : finrank ℝ F = n) {f : C(M, N)} (hf : ¬ DenseRange f) : o.degree o' hE f = 0 := by
  by_contra h
  exact hf (o.surjective_of_degree_ne_zero o' hE hF f.continuous.isProperMap h).denseRange

/-- **Brouwer's degree theorem**, open target (Brouwer 1911, Satz 1): for a map from a closed
oriented `n`-manifold to a connected `n`-manifold that is not compact, the image of the fundamental
class is zero. -/
theorem mapFundamentalClass_eq_zero_of_noncompactSpace [ConnectedSpace N] [NoncompactSpace N]
    (hE : finrank ℝ E = n) (hF : finrank ℝ F = n) (f : C(M, N)) :
    o.mapFundamentalClass hE f = 0 :=
  (ModuleCat.isZero_iff_subsingleton.1 (isZero_singularHomology_of_noncompactSpace (M := N) (E := F)
    (ModuleCat.of ℤ (ULift.{0} ℤ)) hF le_rfl)).elim _ _

/-- A compact connected `n`-manifold with a nonzero class in its `n`-th integral homology has an
orientation. -/
theorem nonempty_homologicalOrientation_of_ne_zero [CompactSpace N] [ConnectedSpace N]
    (hF : finrank ℝ F = n)
    {μ : ((TopCat.toSSet.obj (TopCat.of N)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) n :
      ModuleCat.{0} ℤ)} (hμ : μ ≠ 0) : Nonempty (HomologicalOrientation N F n) := by
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hbij : ∀ x : N, Function.Bijective (singularHomologyToLocalHomology R x n) := fun x =>
    singularHomologyToLocalHomology_bijective_of_ne_zero (E := F) R ULift.moduleEquiv hF x hμ
  obtain ⟨x₀⟩ := ‹ConnectedSpace N›.toNonempty
  obtain ⟨z₀⟩ := OrientationCover.nonempty_localOrientation (E := F) hF x₀
  obtain ⟨ν, hν⟩ := (hbij x₀).2 z₀.val
  have hgen : ∀ y : N, IsLocalOrientation y n (singularHomologyToLocalHomology R y n ν) := by
    refine fun y => (isLocalOrientation_iff _ _ _).2 fun w => ?_
    obtain ⟨ω, rfl⟩ := (hbij y).2 w
    obtain ⟨c, hc⟩ := (isLocalOrientation_iff _ _ _).1 z₀.property
      (singularHomologyToLocalHomology R x₀ n ω)
    refine ⟨c, ?_⟩
    rw [← hν, ← map_zsmul] at hc
    rw [← (hbij x₀).1 hc, map_zsmul]
  exact ⟨{
    toFun := fun y => ⟨_, hgen y⟩
    localOrientationTransport_toFun' := fun {x y} f => Subtype.ext <| by
      rw [coe_localOrientationTransport]
      simp only [singularHomologyToLocalHomology_apply]
      exact ConcreteCategory.congr_hom
        (localHomologyRestriction_univ_comp_localHomologyTransport R (E := F) n f) _ }⟩

/-- **Brouwer's degree theorem**, one-sided target (Brouwer 1911, Satz 1): for a map from a closed
oriented `n`-manifold to a closed connected `n`-manifold without orientation, the image of the
fundamental class is zero. -/
theorem mapFundamentalClass_eq_zero_of_isEmpty [CompactSpace N] [ConnectedSpace N]
    (hE : finrank ℝ E = n) (hF : finrank ℝ F = n) (hN : IsEmpty (HomologicalOrientation N F n))
    (f : C(M, N)) : o.mapFundamentalClass hE f = 0 := by
  by_contra h
  exact not_nonempty_iff.2 hN (nonempty_homologicalOrientation_of_ne_zero hF h)

end Degree

/-! ### Satz 2 and Satz 3: vector fields and maps of spheres -/

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] {n : ℕ}

/-- **Satz 2** (Brouwer 1911, p. 112): a continuous vector field on the sphere `S^n`, `n` even, that
is tangent to the sphere has a zero. For odd `n` there are fields without zero, by
`TauCeti.exists_isNowhereVanishingSphereTangentField_iff`. -/
theorem exists_eq_zero_of_tangent (hE : finrank ℝ E = n + 1) (hn : Even n)
    {V : sphere (0 : E) 1 → E} (hV : Continuous V)
    (htan : ∀ x : sphere (0 : E) 1, ⟪(x : E), V x⟫_ℝ = 0) :
    ∃ x, V x = 0 :=
  exists_eq_zero_of_isSphereTangentField (hE ▸ hn.add_one)
    (isSphereTangentField_iff.2 ⟨hV, htan⟩)

/-- **Satz 3** (Brouwer 1911, p. 114): a continuous map of the sphere `S^n` to itself without fixed
point has degree `-1` if `n` is even and degree `1` if `n` is odd. -/
theorem sphereDegree_of_forall_ne (hE : finrank ℝ E = n + 1)
    {f : C(sphere (0 : E) 1, sphere (0 : E) 1)} (hf : ∀ x, f x ≠ x) :
    f.sphereDegree = (-1) ^ (n + 1) := by
  rw [f.sphereDegree_eq_of_forall_ne hf, hE]

/-- **Folgerung 1** (Brouwer 1911, p. 114): a continuous map of the sphere to itself whose image is
not dense has a fixed point. -/
theorem exists_fixedPoint_of_not_dense
    {f : C(sphere (0 : E) 1, sphere (0 : E) 1)} (hf : ¬ DenseRange f) : ∃ x, f x = x := by
  refine f.exists_eq_of_sphereDegree_ne fun h => hf (Function.Surjective.denseRange ?_)
  exact f.surjective_of_sphereDegree_ne_zero (h ▸ pow_ne_zero _ (by norm_num))

/-- **Folgerung 2** (Brouwer 1911, p. 114): a map of a sphere of even dimension to itself that is
homotopic to the identity has a fixed point. -/
theorem exists_fixedPoint_of_homotopic_id (hE : finrank ℝ E = n + 1) (hn : Even n)
    {f : C(sphere (0 : E) 1, sphere (0 : E) 1)} (hf : f.Homotopic (.id _)) : ∃ x, f x = x := by
  refine f.exists_eq_of_sphereDegree_ne ?_
  rw [hf.sphereDegree_eq, ContinuousMap.sphereDegree_id, hE, hn.add_one.neg_one_pow]
  norm_num

/-- **Folgerung 3** (Brouwer 1911, p. 114): a map of a sphere of odd dimension to itself that is
homotopic to a reflection has a fixed point. -/
theorem exists_fixedPoint_of_homotopic_reflection (hE : finrank ℝ E = n + 1) (hn : Odd n) {v : E}
    (hv : v ≠ 0) {f : C(sphere (0 : E) 1, sphere (0 : E) 1)}
    (hf : f.Homotopic ⟨(ℝ ∙ v)ᗮ.reflection.toLinearIsometry.unitSphereMap,
      (ℝ ∙ v)ᗮ.reflection.toLinearIsometry.continuous_unitSphereMap⟩) : ∃ x, f x = x := by
  refine f.exists_eq_of_sphereDegree_ne ?_
  rw [hf.sphereDegree_eq, ContinuousMap.sphereDegree_reflection hv, hE, hn.add_one.neg_one_pow]
  norm_num

/-- Every integer is the degree of a map of the sphere `S^n` to itself, `n ≥ 1` (Brouwer 1911,
p. 105). -/
theorem exists_sphereDegree_eq {n : ℕ} (hn : 1 ≤ n) (c : ℤ) :
    ∃ f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1), f.sphereDegree = c :=
  ContinuousMap.surjective_sphereDegree_euclideanSpace hn c

end Sphere

/-- On a sphere of positive dimension, the degree of Satz 1 is the degree of Satz 3. -/
theorem degree_eq_sphereDegree {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [ChartedSpace G (sphere (0 : E) 1)] {m : ℕ}
    (hE : finrank ℝ E = m + 2) (hG : finrank ℝ G = m + 1)
    (o : HomologicalOrientation (sphere (0 : E) 1) G (m + 1))
    (f : C(sphere (0 : E) 1, sphere (0 : E) 1)) : o.degree o hG f = f.sphereDegree := by
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  let F := AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)
  have hrank : 1 < Module.rank ℝ E := by
    rw [← finrank_eq_rank, hE]
    exact_mod_cast (by omega : 1 < m + 2)
  have : ConnectedSpace (sphere (0 : E) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one)
  -- `f` acts on the top homology by the sphere degree
  have hs := (reducedSingularHomologySuccIso R m).hom.naturality (TopCat.ofHom f)
  rw [f.reducedSingularHomologyFunctor_map_eq_sphereDegree_smul (n := m + 1) hE,
    Preadditive.zsmul_comp, Category.id_comp] at hs
  have hmap : (F.obj R).map (TopCat.ofHom f) = f.sphereDegree • 𝟙 _ := by
    rw [← cancel_epi ((reducedSingularHomologySuccIso R m).app
      (TopCat.of (sphere (0 : E) 1))).hom]
    exact hs.symm.trans (by rw [Iso.app_hom, Preadditive.comp_zsmul, Category.comp_id])
  have h := o.singularHomologyMap_eq_degree_smul hG f (o.fundamentalClass hG)
  have h' : ((F.obj R).map (TopCat.ofHom f)).hom (o.fundamentalClass hG) =
      f.sphereDegree • o.fundamentalClass hG := by
    rw [hmap]
    rfl
  obtain ⟨x⟩ := ‹ConnectedSpace (sphere (0 : E) 1)›.toNonempty
  refine o.zsmul_left_injective hG x ?_
  have key := congrArg (singularHomologyToLocalHomology R x (m + 1)) (h.symm.trans h')
  have hL : ∀ c : ℤ, singularHomologyToLocalHomology R x (m + 1) (c • o.fundamentalClass hG) =
      c • (o x).val := fun c => (map_zsmul _ c _).trans
    (congrArg (c • ·) (o.singularHomologyToLocalHomology_fundamentalClass hG x))
  exact (hL _).symm.trans (key.trans (hL _))

/-! ### Satz 4: the fixed point theorem -/

section Ball

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Brouwer's fixed point theorem for the closed unit ball, from the first consequence of Satz 3:
the ball is the upper half of a sphere of the same dimension, and a map of the ball to itself
extends to the sphere by reflection in the equator, with values in the upper half (Brouwer 1911,
p. 115). -/
theorem exists_fixedPoint_closedBall (f : C(closedBall (0 : E) 1, closedBall (0 : E) 1)) :
    ∃ x, f x = x := by
  let W := WithLp 2 (E × ℝ)
  let S := sphere (0 : W) 1
  have hfst : ∀ w : S, (w : W).fst ∈ closedBall (0 : E) 1 := fun w => by
    have h := mem_sphere_zero_iff_norm.1 w.2
    rw [mem_closedBall_zero_iff, ← h]
    exact WithLp.norm_fst_le _ (w : W)
  -- the lift of the ball to the upper half of the sphere
  let up : closedBall (0 : E) 1 → S := fun x =>
    ⟨WithLp.toLp 2 ((x : E), √(1 - ‖(x : E)‖ ^ 2)), by
      have h : ‖(x : E)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 x.2)
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        WithLp.prod_norm_sq_eq_of_L2]
      simp [Real.sq_sqrt (sub_nonneg.2 h)]⟩
  have hup : Continuous up := by
    refine Continuous.subtype_mk ?_ _
    refine (WithLp.prod_continuous_toLp 2 E ℝ).comp ?_
    fun_prop
  let p : S → closedBall (0 : E) 1 := fun w => ⟨(w : W).fst, hfst w⟩
  have hp : Continuous p :=
    ((WithLp.prod_continuous_ofLp 2 E ℝ).comp continuous_subtype_val).fst.subtype_mk _
  let g : C(S, S) := ⟨fun w => up (f (p w)), hup.comp (f.continuous.comp hp)⟩
  -- the south pole is not in the closure of the image
  have hg : ¬ DenseRange g := by
    intro h
    let s : S := ⟨WithLp.toLp 2 ((0 : E), (-1 : ℝ)), by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        WithLp.prod_norm_sq_eq_of_L2]
      simp⟩
    have hclosed : IsClosed {w : S | 0 ≤ (w : W).snd} := isClosed_le continuous_const
      ((WithLp.prod_continuous_ofLp 2 E ℝ).comp continuous_subtype_val).snd
    have hs : s ∈ {w : S | 0 ≤ (w : W).snd} := closure_minimal
      (by rintro _ ⟨w, rfl⟩; exact Real.sqrt_nonneg _) hclosed (h s)
    have : (0 : ℝ) ≤ -1 := hs
    norm_num at this
  obtain ⟨w, hw⟩ := exists_fixedPoint_of_not_dense hg
  exact ⟨p w, Subtype.ext (congrArg (fun w : S => (w : W).fst) hw)⟩

/-- **Satz 4, Brouwer's fixed point theorem** (Brouwer 1911, p. 115): a continuous map of an
`n`-dimensional element, that is, of a space homeomorphic to a closed ball, to itself has a fixed
point. -/
theorem exists_fixedPoint_of_homeomorph_closedBall {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ closedBall (0 : E) 1) (f : C(X, X)) : ∃ x, f x = x := by
  obtain ⟨x, hx⟩ := exists_fixedPoint_closedBall
    ⟨fun y => e (f (e.symm y)), e.continuous.comp (f.continuous.comp e.symm.continuous)⟩
  exact ⟨e.symm x, e.injective (by simpa using hx)⟩

end Ball

end TopComb.BrouwerMappings
