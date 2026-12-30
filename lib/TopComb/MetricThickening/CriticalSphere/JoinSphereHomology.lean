module

public import TopComb.MetricThickening.CriticalSphere.CriticalConnectivity
public import TopComb.MetricThickening.CriticalSphere.TetrahedralQuotient
public import TopComb.Connectivity.Bridge
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.AlgebraicTopology.Singular.ProdThomPair
public import TauCeti.AlgebraicTopology.Singular.ReducedRelative
public import TauCeti.AlgebraicTopology.Singular.Sphere

public section

/-!
# Homology of the critical join in Remark 5.6

The open part of the join away from the sphere end has a chart
`M × ℝⁿ⁺¹`. On that chart the other open set in the join cover corresponds
to the complement of the zero section. Excision and the Thom isomorphism
for a product bundle give the homology shift. In degree four this transfers
the first homology of the tetrahedral space form to the critical thickening
of the two-sphere.

The numbered statements are those of M. Adamaszek, H. Adams, F. Frick, *Metric reconstruction via
optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open CategoryTheory Limits Set Real TauCeti TopComb TopComb.Discontinuity
open TopologicalSpace
open scoped Classical ContinuousMap unitInterval

namespace TopComb.CriticalSphere

open RegularFrame

section Chart

open Topology QuotientJoin

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M]
    [Nonempty (AngSphere E)] [CompactSpace M] [T2Space M]

private theorem param_ballJoinMap (p : CriticalBall E × M) :
    (param (ballJoinMap p) : ℝ) = ‖(p.1 : E)‖ := by
  obtain ⟨q, rfl⟩ := polarToBall_surjective p
  rw [ballJoinMap_polar, param_mk]
  change (q.2.2 : ℝ) = ‖(q.2.2 : ℝ) • (q.1 : E)‖
  rw [norm_smul, Real.norm_of_nonneg q.2.2.2.1, AngSphere.coe_norm, mul_one]

private theorem isQuotientMap_ballJoinMap :
    IsQuotientMap (ballJoinMap (E := E) (M := M)) := by
  let p := polarToBall (E := E) (M := M)
  have h := IsQuotientMap.of_surjective_continuous polarToBall_surjective p.continuous
  refine IsQuotientMap.of_comp_isQuotientMap h ?_
  rw [show ballJoinMap ∘ p = QuotientJoin.mk from funext ballJoinMap_polar]
  exact isQuotientMap_mk

private theorem ballJoinMap_injOn :
    InjOn (ballJoinMap (E := E) (M := M)) (ballJoinMap ⁻¹' nearY) := by
  intro p hp q _ he
  obtain ⟨u, rfl⟩ := polarToBall_surjective p
  obtain ⟨v, rfl⟩ := polarToBall_surjective q
  have h : QuotientJoin.mk u ∈ nearY := by
    simpa only [mem_preimage, ballJoinMap_polar] using hp
  rw [ballJoinMap_polar, ballJoinMap_polar] at he
  rcases mk_eq_mk_iff.mp he with rfl | ⟨hu, hv, hm⟩ | ⟨hu, -, -⟩
  · rfl
  · refine Prod.ext (Subtype.ext ?_) hm
    change (u.2.2 : ℝ) • (u.1 : E) = (v.2.2 : ℝ) • (v.1 : E)
    rw [hu, hv]
    simp
  · exact (ne_one_of_mem_nearY h hu).elim

private def ballJoinRestriction :
    ↥(ballJoinMap (E := E) (M := M) ⁻¹' nearY) ≃ₜ
      ↥(nearY (X := AngSphere E) (Y := M)) := by
  let f := (nearY (X := AngSphere E) (Y := M)).restrictPreimage
    (ballJoinMap (E := E) (M := M))
  have hq : IsQuotientMap f := isQuotientMap_ballJoinMap.restrictPreimage_isOpen isOpen_nearY
  have hi : Function.Injective f := fun p q he =>
    Subtype.ext (ballJoinMap_injOn p.2 q.2 (congrArg Subtype.val he))
  exact ((isHomeomorph_iff_isQuotientMap_injective).mpr ⟨hq, hi⟩).homeomorph f

private def productOpenBallHomeomorph :
    (M × Metric.ball (0 : E) 1) ≃ₜ ↥(ballJoinMap (E := E) (M := M) ⁻¹' nearY) := by
  let f (p : M × Metric.ball (0 : E) 1) : CriticalBall E × M :=
    (⟨p.2, Metric.ball_subset_closedBall p.2.2⟩, p.1)
  have hf (p) : f p ∈ ballJoinMap ⁻¹' nearY := by
    change (param (ballJoinMap (f p)) : ℝ) < 1
    rw [param_ballJoinMap]
    simpa only [f, dist_zero_right] using Metric.mem_ball.mp p.2.2
  have hg (q : ↥(ballJoinMap (E := E) (M := M) ⁻¹' nearY)) :
      ((q.1.1 : CriticalBall E) : E) ∈ Metric.ball (0 : E) 1 := by
    have h : (param (ballJoinMap q.1) : ℝ) < 1 := q.property
    rw [param_ballJoinMap] at h
    simpa only [Metric.mem_ball, dist_zero_right] using h
  exact
    { toFun := fun p => ⟨f p, hf p⟩
      invFun := fun q => (q.1.2, ⟨q.1.1, hg q⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        (((continuous_subtype_val.comp continuous_snd).subtype_mk _).prodMk
          continuous_fst).subtype_mk _
      continuous_invFun :=
        (continuous_snd.comp continuous_subtype_val).prodMk
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _)
    }

private def nearYChart : M × E ≃ₜ ↥(nearY (X := AngSphere E) (Y := M)) :=
  ((Homeomorph.refl M).prodCongr Homeomorph.unitBall).trans
    ((productOpenBallHomeomorph (E := E) (M := M)).trans ballJoinRestriction)

private theorem nearYChart_mem_nearX (p : M × E) :
    p.2 ≠ 0 ↔ ((nearYChart p).val : QuotientJoin (AngSphere E) M) ∈ nearX := by
  let b := productOpenBallHomeomorph (E := E) (p.1, Homeomorph.unitBall p.2)
  suffices p.2 ≠ 0 ↔ 0 < (param (ballJoinMap b.1) : ℝ) from this
  rw [param_ballJoinMap, norm_pos_iff]
  change p.2 ≠ 0 ↔ (Homeomorph.unitBall p.2 : E) ≠ 0
  apply not_congr
  constructor
  · intro h
    simpa only [h] using (Homeomorph.coe_unitBall_apply_zero (E := E))
  · intro h
    exact Homeomorph.unitBall.injective
      (Subtype.ext (h.trans (Homeomorph.coe_unitBall_apply_zero (E := E)).symm))

end Chart

section Homology

open QuotientJoin

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M]

private def nearXHomotopyEquiv (m : M) : ↥(nearX (X := X) (Y := M)) ≃ₕ X := by
  let i : C(X, nearX (X := X) (Y := M)) :=
    ⟨fun x => ⟨inX m x, mk_mem_nearX.mpr zero_lt_one⟩, (inX m).continuous.subtype_mk _⟩
  have h (q : unitInterval × ↥(nearX (X := X) (Y := M))) : homX m q ∈ nearX := by
    obtain ⟨t, z⟩ := q
    induction z using subtypeInd with | h p hp => ?_
    change descendHom nearX
      (fun q : (X × M × unitInterval) × unitInterval =>
        QuotientJoin.mk (q.1.1, q.1.2.1, Set.Icc.convexComb q.1.2.2 1 q.2))
      (⟨QuotientJoin.mk p, hp⟩, t) ∈ nearX
    rw [descendHom_mk homX_respects p hp, mk_mem_nearX]
    exact (mk_mem_nearX.mp hp).trans_le
      (Set.Icc.le_convexComb (show p.2.2 ≤ 1 from p.2.2.2.2) t)
  let H : (ContinuousMap.id _).Homotopy (i.comp toX) :=
    { toFun := fun q => ⟨homX m q, h q⟩
      continuous_toFun := (homX m).continuous.subtype_mk _
      map_zero_left := fun z => Subtype.ext ((homX m).map_zero_left z)
      map_one_left := fun z => Subtype.ext ((homX m).map_one_left z) }
  have hi : toX.comp i = ContinuousMap.id X := by
    ext x
    exact toX_mk (x, m, 1) _
  exact ⟨toX, i, ⟨H.symm⟩, by rw [hi]⟩

end Homology

section Shift

open QuotientJoin

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]

/-- Joining a nonempty compact Hausdorff space with the `n`-sphere shifts each positive
integral homology degree by `n + 1`. -/
def sphereJoinHomologySuccIso (n k : ℕ) (m : M) :
    ((singularChains ℤ).obj (TopCat.of (QuotientJoin (Examples.Sphere n) M))).homology
        ((k + (n + 1)) + 1) ≅ ((singularChains ℤ).obj (TopCat.of M)).homology (k + 1) := by
  letI : Nonempty (AngSphere (SphereAmbient n)) := ⟨referenceSimplexVertex n 0⟩
  let R := ModuleCat.of ℤ ℤ
  let J := TopCat.of (QuotientJoin (AngSphere (SphereAmbient n)) M)
  let U : Set J := nearY
  let V : Set J := nearX
  let P := TopPair.ofSubset V
  let d := k + (n + 1)
  let e₀ := (QuotientJoin.congr (AngSphere.homeomorph (E := SphereAmbient n)).symm
    (Homeomorph.refl M)).toHomotopyEquiv
  let e₁ := (nearXHomotopyEquiv (X := AngSphere (SphereAmbient n)) m).trans
    (AngSphere.homeomorph (E := SphereAmbient n)).toHomotopyEquiv
  have hzero (j : ℕ) (hj : j ≠ n) :
      IsZero ((reducedSingularHomologyFunctor R j).obj P.snd) :=
    (isZero_reducedSingularHomologyFunctor_sphere_of_ne R
      (E := SphereAmbient n) (by simp [SphereAmbient]) hj).of_iso
        (e₁.reducedSingularHomologyIso R j)
  have hπ : IsIso (P.singularHomologyπ R (d + 1)) :=
    TopPair.isIso_singularHomologyπ (P := P) (R := R)
      (hzero (d + 1) (by dsimp [d]; omega)) (hzero d (by dsimp [d]; omega))
  have hcover : interior U ∪ interior V = univ := by
    dsimp [U, V]
    rw [isOpen_nearY.interior_eq, isOpen_nearX.interior_eq]
    exact nearY_union_nearX
  have hexc := TopPair.isIso_singularHomologyMap_excisionMap R U V hcover (d + 1)
  let exc := TopPair.singularHomologyMap (TopPair.excisionMap U V) R (d + 1)
  let e : prodThomPair M (SphereAmbient n) ≅ TopPair.interPair U V :=
    TopPair.ofSubsetIso nearYChart nearYChart_mem_nearX
  exact e₀.singularHomologyIso R (d + 1) ≪≫
    @asIso _ _ _ _ (P.singularHomologyπ R (d + 1)) hπ ≪≫
    (@asIso _ _ _ _ exc hexc).symm ≪≫
    TopPair.singularHomologyMapIso R e.symm (d + 1) ≪≫
    prodThomPairSingularHomologyIso R M (SphereAmbient n) (k + 1) (d + 1)
      (by simp [d, SphereAmbient]; omega)

end Shift

private def simplexRotationJoinHomologySuccIso (n k : ℕ) :
    ((singularChains ℤ).obj (TopCat.of (QuotientJoin (Examples.Sphere n)
      (SimplexRotationQuotient n)))).homology ((k + (n + 1)) + 1) ≅
      ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology (k + 1) := by
  letI := compactSpace_rotation n
  letI : CompactSpace (SimplexRotationQuotient n) :=
    inferInstanceAs (CompactSpace (Quotient (QuotientGroup.leftRel (simplexRotationGroup n))))
  letI := (simplexModuliHomeomorph n).symm.t2Space
  exact sphereJoinHomologySuccIso n k (QuotientGroup.mk (1 : Rotation n))

/-- The homology shift of Remark 5.6 in positive degrees of the rotation quotient, for the
geodesic critical thickening. -/
def criticalGeodesicSphereHomologySuccIso (n k : ℕ) :
    ((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient n))
        (arccos (-1 / ((n : ℝ) + 1))))))).homology ((k + (n + 1)) + 1) ≅
      ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology (k + 1) :=
  (theorem_5_4_geodesic n).singularHomologyIso (ModuleCat.of ℤ ℤ) ((k + (n + 1)) + 1) ≪≫
    simplexRotationJoinHomologySuccIso n k

/-- The homology shift of Remark 5.6 in positive degrees of the rotation quotient, for the
chordal critical thickening. -/
def criticalChordalSphereHomologySuccIso (n k : ℕ) :
    ((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (Examples.Sphere n)
        (√(2 + 2 / ((n : ℝ) + 1))))))).homology ((k + (n + 1)) + 1) ≅
      ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology (k + 1) :=
  (theorem_5_4_chordal n).singularHomologyIso (ModuleCat.of ℤ ℤ) ((k + (n + 1)) + 1) ≪≫
    simplexRotationJoinHomologySuccIso n k

/-- The reduced homology of the critical geodesic thickening vanishes through degree `n + 1`. -/
theorem isZero_criticalGeodesicSphereReducedHomology (n j : ℕ) (hj : j ≤ n + 1) :
    IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) j).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient n))
        (arccos (-1 / ((n : ℝ) + 1))))))) :=
  IsConnBelow.isZero_reducedHomology (isConnBelow_criticalGeodesicThickening n) (by omega)

/-- The reduced homology of the critical chordal thickening vanishes through degree `n + 1`. -/
theorem isZero_criticalChordalSphereReducedHomology (n j : ℕ) (hj : j ≤ n + 1) :
    IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) j).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (Examples.Sphere n)
        (√(2 + 2 / ((n : ℝ) + 1))))))) :=
  (isZero_criticalGeodesicSphereReducedHomology n j hj).of_iso
    (ContinuousMap.HomotopyEquiv.reducedSingularHomologyIso (ModuleCat.of ℤ ℤ)
      ((theorem_5_4_chordal n).trans (theorem_5_4_geodesic n).symm) j)

private theorem isZero_rotationQuotientReducedHomologyZero (n : ℕ) :
    IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 0).obj
      (TopCat.of (SimplexRotationQuotient n))) := by
  have h := QuotientGroup.isQuotientMap_mk (simplexRotationGroup n)
  let : PathConnectedSpace (SimplexRotationQuotient n) :=
    h.surjective.pathConnectedSpace h.continuous
  exact isZero_reducedSingularHomologyFunctor_zero _ _

private def reducedHomologyShiftIso {X Y : TopCat.{0}} {n : ℕ}
    (hX : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (n + 1)).obj X))
    (hY : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 0).obj Y))
    (h : ∀ k, ((singularChains ℤ).obj X).homology ((k + (n + 1)) + 1) ≅
      ((singularChains ℤ).obj Y).homology (k + 1))
    (k : ℕ) :
    (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (k + (n + 1))).obj X ≅
      (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) k).obj Y := by
  cases k with
  | zero =>
    rw [Nat.zero_add]
    exact hX.iso hY
  | succ k =>
    rw [Nat.succ_add]
    exact (reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) (k + (n + 1))).app X ≪≫
      h k ≪≫
      ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) k).app Y).symm

/-- Remark 5.6 for the geodesic metric. The reduced homology of the critical thickening
is the reduced homology of the rotation quotient shifted by `n + 1`. -/
def criticalGeodesicSphereReducedHomologyShiftIso (n k : ℕ) :
    (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (k + (n + 1))).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient n))
        (arccos (-1 / ((n : ℝ) + 1)))))) ≅
      (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) k).obj
        (TopCat.of (SimplexRotationQuotient n)) :=
  reducedHomologyShiftIso (isZero_criticalGeodesicSphereReducedHomology n (n + 1) le_rfl)
    (isZero_rotationQuotientReducedHomologyZero n) (criticalGeodesicSphereHomologySuccIso n) k

/-- Remark 5.6 for the chordal metric. The reduced homology of the critical thickening
is the reduced homology of the rotation quotient shifted by `n + 1`. -/
def criticalChordalSphereReducedHomologyShiftIso (n k : ℕ) :
    (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (k + (n + 1))).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (Examples.Sphere n)
        (√(2 + 2 / ((n : ℝ) + 1)))))) ≅
      (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) k).obj
        (TopCat.of (SimplexRotationQuotient n)) :=
  reducedHomologyShiftIso (isZero_criticalChordalSphereReducedHomology n (n + 1) le_rfl)
    (isZero_rotationQuotientReducedHomologyZero n) (criticalChordalSphereHomologySuccIso n) k

/-- The fourth integral homology of the geodesic critical two-sphere thickening is `ℤ/3`. -/
def criticalGeodesicTwoSphereFourthHomologyAddEquiv :
    ((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient 2))
        (arccos (-1 / 3)))))).homology 4 ≃+ ZMod 3 := by
  have hr : arccos (-1 / ((2 : ℝ) + 1)) = arccos (-1 / 3) := by norm_num
  rw [← hr]
  exact (criticalGeodesicSphereHomologySuccIso 2 0).toLinearEquiv.toAddEquiv.trans
    tetrahedralRotationQuotientFirstHomologyAddEquiv

/-- The fourth integral homology of the chordal critical two-sphere thickening is `ℤ/3`. -/
def criticalChordalTwoSphereFourthHomologyAddEquiv :
    ((singularChains ℤ).obj (TopCat.of
      (ComplexThickening
        (vietorisRipsLe (Examples.Sphere 2) (√(8 / 3)))))).homology 4 ≃+ ZMod 3 := by
  have hr : √(2 + 2 / ((2 : ℝ) + 1)) = √(8 / 3) := by norm_num
  rw [← hr]
  exact (criticalChordalSphereHomologySuccIso 2 0).toLinearEquiv.toAddEquiv.trans
    tetrahedralRotationQuotientFirstHomologyAddEquiv

end TopComb.CriticalSphere
