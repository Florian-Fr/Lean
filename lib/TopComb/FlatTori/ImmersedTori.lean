module

public import TopComb.FlatTori.AbelianSubgroups
public import TopComb.FlatTori.Immersions
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange

/-!
# Immersed flat tori in compact spaces of nonpositive curvature

Let `X` be a compact length space of nonpositive curvature with finite distances.

* `fg_of_isMulCommutative_fundamentalGroup`,
  `nonempty_mulEquiv_of_isMulCommutative_fundamentalGroup`: every abelian subgroup `G` of the
  fundamental group is finitely generated, and it is isomorphic to `ℤᵏ`, where `k` is its rank.
* `exists_immersed_flatTorus`: **abelian subgroups and flat tori**. There are a lattice `L` in `ℝᵏ`
  and a map `φ` from the flat torus `ℝᵏ / L` to `X` that preserves distances on all balls of a
  certain radius `r > 0`, such that the images of the smaller balls are convex in `X`. The map `φ`
  is injective on fundamental groups, and the image is the conjugate of `G` by a path from the base
  point to the image of `0`.
* `exists_immersed_flatTorus_of_commute`: if two commuting elements of the fundamental group do not
  lie in a common cyclic subgroup, then they come from a flat torus of dimension two.

In general `φ` cannot be chosen injective: the fundamental group of a flat Klein bottle contains a
subgroup `ℤ²` of index two, and every subset isometric to a flat torus of dimension two would be the
whole space.

`torusMap` is the map on a quotient `V / L` given by a map on `V` that is periodic with respect to
`L`, and `immersedTorus` is the case of a map from `V` to the universal covering of the target;
`range_fundamentalGroup_map_immersedTorus` and `injective_fundamentalGroup_map_immersedTorus`
describe its homomorphism of fundamental groups.

## References

* H. B. Lawson, S. T. Yau, *Compact manifolds of nonpositive curvature* (1972).
* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Theorem 9.3.5.
* M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature* (1999), Chapter II.7.
-/

@[expose] public section

open Set TauCeti Metric TopComb.LengthSpaces TopComb.HadamardSpaces TopComb.SplittingTheorem
open TopComb.LengthStructures TopComb.FlatStrips TopComb.MetricCoverings
open TopComb.NonpositiveCurvatureGroups Module
open scoped IsMulCommutative

namespace TopComb.FlatTori

/-! ### Maps on quotients of vector spaces -/

section TorusMap

variable {V Z : Type*} [NormedAddCommGroup V] [TopologicalSpace Z] {L : AddSubgroup V}

/-- The map on the quotient `V ⧸ L` given by a map on `V` that is periodic with respect to `L`. -/
def torusMap (h : C(V, Z)) (hL : ∀ v, ∀ l ∈ L, h (v + l) = h v) : C(V ⧸ L, Z) where
  toFun := Quotient.lift h fun a b hab => by
    have h1 := hL a _ (QuotientAddGroup.leftRel_apply.1 hab)
    rw [add_neg_cancel_left] at h1
    exact h1.symm
  continuous_toFun := h.continuous.quotient_lift _

@[simp]
theorem torusMap_mk (h : C(V, Z)) (hL : ∀ v, ∀ l ∈ L, h (v + l) = h v) (v : V) :
    torusMap h hL (v : V ⧸ L) = h v := rfl

end TorusMap

section FundamentalGroup

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  [SemilocallySimplyConnectedSpace X] {x₀ : X}

/-- The end point of a path in the universal covering, in terms of a path with the same values as
the projection. -/
theorem mk_trans_eq_of_forall_proj_eq {e e' : UniversalCover x₀} (Γ : Path e e') {y : X}
    (δ : Path e.proj y) (hy : y = e'.proj) (h : ∀ t, δ t = (Γ t).proj) :
    (⟨y, e.path.trans (.mk δ)⟩ : UniversalCover x₀) = e' := by
  subst hy
  rw [show δ = Γ.map (UniversalCover.continuous_proj x₀) from Path.ext (funext h)]
  exact mk_trans_map_proj Γ

omit [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] in
/-- The action on the universal covering and the change of the base point: let `χ` be a path from
`x₀` to `x` that represents the point `e` over `x`, and let `q` be a class of loops at `x`. Then
`χ ⬝ q` is the point `a e` if and only if `q` is the image of `a⁻¹` under the isomorphism of the
fundamental groups at `x₀` and `x` given by `χ`. -/
theorem mk_trans_eq_smul_iff {e : UniversalCover x₀} {χ : Path x₀ e.proj} (hχ : .mk χ = e.path)
    (q : Path.Homotopic.Quotient e.proj e.proj) (a : FundamentalGroup X x₀) :
    (⟨e.proj, e.path.trans q⟩ : UniversalCover x₀) = a • e ↔
      FundamentalGroup.fromPath q = FundamentalGroup.fundamentalGroupMulEquivOfPath χ a⁻¹ := by
  obtain ⟨x, u⟩ := e
  change Path x₀ x at χ
  change .mk χ = u at hχ
  subst hχ
  rw [UniversalCover.smul_mk, mk_eq_mk_iff, FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
  constructor
  · intro h
    have h1 : q = (Path.Homotopic.Quotient.mk χ).symm.trans (a⁻¹.toPath.trans (.mk χ)) := by
      rw [← h, ← Path.Homotopic.Quotient.trans_assoc]
      simp
    exact congrArg FundamentalGroup.fromPath h1
  · intro h
    have h1 : q = (Path.Homotopic.Quotient.mk χ).symm.trans (a⁻¹.toPath.trans (.mk χ)) :=
      congrArg FundamentalGroup.toPath h
    rw [h1, ← Path.Homotopic.Quotient.trans_assoc]
    simp

variable {V : Type*} [NormedAddCommGroup V] {L : AddSubgroup V}
  (hL : IsDiscrete (L : Set V)) {f : C(V, UniversalCover x₀)}
  {G : Subgroup (FundamentalGroup X x₀)}
  (h1 : ∀ l ∈ L, ∃ a ∈ G, ∀ v, f (v + l) = a • f v) (h2 : ∀ a ∈ G, ∃ l ∈ L, f l = a • f 0)
  (h3 : ∀ l ∈ L, f l = f 0 → l = 0)

/-- The map on the quotient `V ⧸ L` given by a map `f` from `V` to the universal covering of `X`
that takes the translations by the elements of `L` to elements of the fundamental group. -/
def immersedTorus (f : C(V, UniversalCover x₀))
    (h1 : ∀ l ∈ L, ∃ a ∈ G, ∀ v, f (v + l) = a • f v) : C(V ⧸ L, X) :=
  torusMap ⟨fun v => (f v).proj, (UniversalCover.continuous_proj x₀).comp f.continuous⟩
    fun v l hl => by
      obtain ⟨a, -, ha⟩ := h1 l hl
      exact (congrArg UniversalCover.proj (ha v)).trans (UniversalCover.proj_smul a _)

omit [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] in
@[simp]
theorem immersedTorus_mk (v : V) : immersedTorus f h1 (v : V ⧸ L) = (f v).proj := rfl

/-- The image of a loop in `V ⧸ L` that lifts to a path from `0` to `l`. -/
private theorem mk_trans_map_eq {l : V} (hl : l ∈ L) (Γ : Path (0 : V) l)
    (α : Path (0 : V ⧸ L) 0) (hα : ∀ t, α t = (Γ t : V ⧸ L)) :
    (⟨(f 0).proj, (f 0).path.trans (.mk (α.map (immersedTorus f h1).continuous))⟩ :
      UniversalCover x₀) = f l := by
  refine mk_trans_eq_of_forall_proj_eq (Γ.map f.continuous) _ ?_ fun t => ?_
  · obtain ⟨a, -, ha⟩ := h1 l hl
    have h := ha 0
    rw [zero_add] at h
    rw [h]
    rfl
  · change immersedTorus f h1 (α t) = (f (Γ t)).proj
    rw [hα]
    rfl

include hL in
/-- Loops in `V ⧸ L` lift to paths in `V` from `0` to an element of `L`. -/
private theorem exists_lift_loop (α : Path (0 : V ⧸ L) 0) :
    ∃ l ∈ L, ∃ Γ : Path (0 : V) l, ∀ t, α t = (Γ t : V ⧸ L) := by
  have hcov := (L.isAddQuotientCoveringMap_of_comm hL).isCoveringMap
  let Γ := hcov.liftPath α 0 (by simp)
  have hΓ (t) : α t = (Γ t : V ⧸ L) := (congrFun (hcov.liftPath_lifts α 0 (by simp)) t).symm
  refine ⟨Γ 1, (QuotientAddGroup.eq_zero_iff _).1 ((hΓ 1).symm.trans α.target),
    ⟨Γ, hcov.liftPath_zero _ _ _, rfl⟩, hΓ⟩

variable [NormedSpace ℝ V] {χ : Path x₀ (f 0).proj} (hχ : .mk χ = (f 0).path)

include hL h2 hχ in
/-- **The image of the fundamental group of the torus.** Let `f` be a map from `V` to the universal
covering of `X` that corresponds to an isomorphism of the translations by `L` with a group `G` of
deck transformations. Then the image of the fundamental group of `V ⧸ L` in the fundamental group of
`X` is the conjugate of `G` by the path `χ` that belongs to the point `f 0`. -/
theorem range_fundamentalGroup_map_immersedTorus :
    (FundamentalGroup.map (immersedTorus f h1) 0).range =
      G.map (FundamentalGroup.fundamentalGroupMulEquivOfPath χ).toMonoidHom := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    induction hg : g.toPath using Path.Homotopic.Quotient.ind with | mk α => ?_
    obtain ⟨l, hl, Γ, hΓ⟩ := exists_lift_loop hL α
    obtain ⟨a, ha, ha'⟩ := h1 l hl
    have h := mk_trans_map_eq h1 hl Γ α hΓ
    rw [← zero_add l, ha'] at h
    refine ⟨a⁻¹, G.inv_mem ha, ((mk_trans_eq_smul_iff hχ _ a).1 h).symm.trans ?_⟩
    have h5 : g = .fromPath (.mk α) := congrArg FundamentalGroup.fromPath hg
    rw [h5]
    rfl
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨l, hl, hl'⟩ := h2 a⁻¹ (G.inv_mem ha)
    let Γ : Path (0 : V) l := (PathConnectedSpace.somePath 0 l)
    have h0 : (l : V ⧸ L) = 0 := (QuotientAddGroup.eq_zero_iff l).2 hl
    let α : Path (0 : V ⧸ L) 0 :=
      (Γ.map (f := ((↑) : V → V ⧸ L)) continuous_quotient_mk').cast rfl h0.symm
    have h := mk_trans_map_eq h1 hl Γ α fun t => rfl
    rw [hl'] at h
    have h' := (mk_trans_eq_smul_iff hχ _ _).1 h
    rw [inv_inv] at h'
    exact ⟨FundamentalGroup.fromPath (.mk α), h'⟩

include hL h3 in
/-- In the situation of `range_fundamentalGroup_map_immersedTorus` the homomorphism of the
fundamental groups is injective. -/
theorem injective_fundamentalGroup_map_immersedTorus :
    Function.Injective (FundamentalGroup.map (immersedTorus f h1) 0) := by
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  induction hα : g.toPath using Path.Homotopic.Quotient.ind with | mk α => ?_
  obtain ⟨l, hl, Γ, hΓ⟩ := exists_lift_loop hL α
  have h := mk_trans_map_eq h1 hl Γ α hΓ
  have h4 : (Path.Homotopic.Quotient.mk (α.map (immersedTorus f h1).continuous)) =
      .refl (f 0).proj := by
    have h5 := congrArg FundamentalGroup.toPath hg
    change g.toPath.map (immersedTorus f h1) = _ at h5
    rw [hα] at h5
    exact h5
  have h6 := (congrArg (fun q => (⟨(f 0).proj, (f 0).path.trans q⟩ : UniversalCover x₀)) h4).trans
    (congrArg (UniversalCover.mk (f 0).proj) (Path.Homotopic.Quotient.trans_refl _))
  obtain rfl := h3 l hl (h.symm.trans h6)
  have h5 : Γ.Homotopic (.refl 0) := SimplyConnectedSpace.paths_homotopic _ _
  have h6 := h5.map ⟨((↑) : V → V ⧸ L), continuous_quotient_mk'⟩
  have h7 : α = Γ.map (f := ((↑) : V → V ⧸ L)) continuous_quotient_mk' := Path.ext (funext hΓ)
  change g = FundamentalGroup.fromPath (.mk (.refl _))
  have h8 : g = .fromPath (.mk α) := congrArg FundamentalGroup.fromPath hα
  exact h8.trans ((congrArg (fun β => FundamentalGroup.fromPath (.mk β)) h7).trans
    (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 h6)))

end FundamentalGroup

/-! ### Compact spaces -/

section Compact

variable {X : Type*} [MetricSpace X] [IsLengthSpace X] [CompactSpace X] {κ : ℝ} (hκ : κ ≤ 0)
  [CurvatureLE κ X] {x₀ : X} (G : Subgroup (FundamentalGroup X x₀)) [IsMulCommutative G]

include hκ

/-- **Abelian subgroups of the fundamental group of a compact space of nonpositive curvature are
finitely generated.** -/
theorem fg_of_isMulCommutative_fundamentalGroup : G.FG := by
  have := semilocallySimplyConnectedSpace_of_curvatureLE (X := X) κ
  have := properSpace_universalCover x₀
  have := isCATZeroSpace_universalCover hκ x₀
  let x : UniversalCover x₀ := UniversalCover.basepointLift x₀
  exact fg_of_isMulCommutative eq_one_of_smul_eq
    (exists_forall_exists_dist_smul_le_universalCover x₀ x)
    (finite_displacementSet_universalCover x₀ x) G

/-- **Abelian subgroups of the fundamental group of a compact space of nonpositive curvature are
free**: an abelian subgroup of rank `k` is isomorphic to `ℤᵏ`. The rank is finite. -/
theorem nonempty_mulEquiv_of_isMulCommutative_fundamentalGroup :
    Nonempty (G ≃* Multiplicative (Fin (finrank ℤ (Additive G)) → ℤ)) := by
  have := semilocallySimplyConnectedSpace_of_curvatureLE (X := X) κ
  have := properSpace_universalCover x₀
  have := isCATZeroSpace_universalCover hκ x₀
  let x : UniversalCover x₀ := UniversalCover.basepointLift x₀
  exact nonempty_mulEquiv_of_isMulCommutative eq_one_of_smul_eq
    (exists_forall_exists_dist_smul_le_universalCover x₀ x)
    (finite_displacementSet_universalCover x₀ x) G

/-- **Abelian subgroups of the fundamental group and flat tori** (compare H. B. Lawson, S. T. Yau,
1972; D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 9.3.5; M.
Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, 1999, Theorem II.7.1). Let `X` be
a compact length space of nonpositive curvature with finite distances, and let `G` be an abelian
subgroup of rank `k` of its fundamental group. Then there are a lattice `L` in `ℝᵏ`, a map `φ` from
the flat torus `ℝᵏ / L` to `X`, and a number `r > 0` such that

* `φ` preserves the distances in every ball of radius `r`,
* the images of the balls of radius at most `r` are convex in `X`,
* `φ` is injective on fundamental groups,
* the image of the fundamental group of the torus is the conjugate of `G` by a path `χ` from the
  base point to `φ 0`. -/
theorem exists_immersed_flatTorus :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin (finrank ℤ (Additive G)))))
      (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (φ : C(EuclideanSpace ℝ (Fin (finrank ℤ (Additive G))) ⧸ L.toAddSubgroup, X)),
      (∃ r > 0, (∀ t, ∀ a ∈ ball t r, ∀ b ∈ ball t r, dist (φ a) (φ b) = dist a b) ∧
        ∀ t, ∀ s ≤ r, IsGeodConvex (φ '' ball t s)) ∧
      Function.Injective (FundamentalGroup.map φ 0) ∧
      ∃ χ : Path x₀ (φ 0), (FundamentalGroup.map φ 0).range =
        G.map (FundamentalGroup.fundamentalGroupMulEquivOfPath χ).toMonoidHom := by
  have := semilocallySimplyConnectedSpace_of_curvatureLE (X := X) κ
  have : LocallyPathConnectedSpace X := locallyPathConnectedSpace_of_isLengthSpace
  have := properSpace_universalCover x₀
  have := isCATZeroSpace_universalCover hκ x₀
  have : IsCATSpace 0 (UniversalCover x₀) := isCATSpace_zero_iff.2 this
  let x : UniversalCover x₀ := UniversalCover.basepointLift x₀
  have hD := exists_forall_exists_dist_smul_le_universalCover x₀ x
  have hfin := finite_displacementSet_universalCover x₀ x
  obtain ⟨Y, _, _, _, ⟨y₀⟩, F, τ, hF, -, h3, hinj, hdisc, hlat⟩ :=
    exists_flat_of_isMulCommutative eq_one_of_smul_eq hD hfin G
  obtain ⟨ρ, hρ, hρ'⟩ := exists_pos_forall_le_dist_smul eq_one_of_smul_eq hD hfin
  generalize finrank ℤ (Additive G) = k at *
  set L := τ.toIntLinearMap.range
  -- the flat subspace
  have hf : Isometry fun v => F (WithLp.toLp 2 (v, y₀)) := hF.comp (isometry_toLp_mk_right y₀)
  let f : C(EuclideanSpace ℝ (Fin k), UniversalCover x₀) := ⟨_, hf.continuous⟩
  have hf' : Isometry f := hf
  have h1 : ∀ l ∈ L.toAddSubgroup, ∃ a ∈ G, ∀ v, f (v + l) = a • f v := by
    rintro _ ⟨a, rfl⟩
    exact ⟨_, a.toMul.2, fun v => (h3 a.toMul v y₀).symm⟩
  have h2 : ∀ a ∈ G, ∃ l ∈ L.toAddSubgroup, f l = a • f 0 := fun a ha =>
    ⟨τ (.ofMul ⟨a, ha⟩), ⟨_, rfl⟩, by
      have h := h3 ⟨a, ha⟩ 0 y₀
      rw [zero_add] at h
      exact h.symm⟩
  have hL : IsDiscrete (L.toAddSubgroup : Set (EuclideanSpace ℝ (Fin k))) := ⟨hdisc⟩
  -- both projections are isometric on small balls
  have hp := isMetricOrbitMap_proj x₀
  have hq := isMetricOrbitMap_quotientAddGroup_mk L.toAddSubgroup
  have hρL (v : EuclideanSpace ℝ (Fin k)) (g : Multiplicative L.toAddSubgroup) (hg : g ≠ 1) :
      ρ ≤ dist v (g • v) := by
    obtain ⟨a, ha⟩ := g.toAdd.2
    have ha0 : (a.toMul : FundamentalGroup X x₀) ≠ 1 := fun h => hg <| by
      have h0 : a = 0 := Additive.toMul.injective (Subtype.ext h)
      refine Multiplicative.toAdd.injective (Subtype.ext ?_)
      rw [← ha, h0]
      exact map_zero τ
    refine (hρ' (f v) _ ha0).trans_eq ?_
    rw [show (a.toMul : FundamentalGroup X x₀) • f v = f (v + τ a) from h3 a.toMul v y₀,
      hf'.dist_eq]
    congr 1
    change v + τ a = (g.toAdd : EuclideanSpace ℝ (Fin k)) + v
    rw [← ha, add_comm]
    rfl
  let χ : Path x₀ (f 0).proj := (f 0).path.out
  have hχ : .mk χ = (f 0).path := Quotient.out_eq _
  refine ⟨L, hdisc, hlat, immersedTorus f h1, ⟨ρ / 8, by positivity, fun t a ha b hb => ?_,
    fun t s hs => ?_⟩, injective_fundamentalGroup_map_immersedTorus hL h1
      fun l _ hl => hf'.injective hl, χ,
    range_fundamentalGroup_map_immersedTorus hL h1 h2 hχ⟩
  · obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [← image_ball_eq hq] at ha hb
    obtain ⟨v, hv, rfl⟩ := ha
    obtain ⟨w, hw, rfl⟩ := hb
    have hvw : dist v w ≤ ρ / 2 := by
      have h := dist_triangle_right v w u
      linarith [mem_ball.1 hv, mem_ball.1 hw]
    rw [immersedTorus_mk, immersedTorus_mk, dist_eq_of_dist_le hq hρL hvw,
      dist_eq_of_dist_le hp hρ' (by rwa [hf'.dist_eq]), hf'.dist_eq]
  · obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective t
    have h4 : immersedTorus f h1 '' ball (u : _ ⧸ L.toAddSubgroup) s =
        UniversalCover.proj '' (range f ∩ ball (f u) s) := by
      rw [← image_ball_eq hq, ← image_preimage_eq_range_inter, hf'.preimage_ball, image_image,
        image_image]
      rfl
    rw [h4]
    refine isGeodConvex_image hp hρ' ((isGeodConvex_range hf').inter
      (IsCATSpace.isGeodConvex_ball (κ := 0) _ (by
        rw [Real.sqrt_zero, zero_mul]
        positivity))) (x := f u) ?_
    exact inter_subset_right.trans (ball_subset_ball hs)

omit [IsLengthSpace X] [CompactSpace X] hκ in
private theorem isCyclic_of_mulEquiv {A : Type*} [Group A] {k : ℕ} (hk : k < 2)
    (e : A ≃* Multiplicative (Fin k → ℤ)) : IsCyclic A := by
  refine (MulEquiv.isCyclic e).2 ?_
  interval_cases k
  · infer_instance
  · exact (MulEquiv.isCyclic (LinearEquiv.funUnique (Fin 1) ℤ ℤ).toAddEquiv.toMultiplicative).2
      inferInstance

/-- **Commuting elements of the fundamental group and flat tori of dimension two** (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, p. 340). Let `X` be a compact length space
of nonpositive curvature with finite distances, and let `a` and `b` be commuting elements of its
fundamental group that do not lie in a common cyclic subgroup. Then there are a lattice `L` in `ℝ²`
and a map `φ` from the flat torus `ℝ² / L` to `X`, as in `exists_immersed_flatTorus`, such that the
image of the fundamental group is a conjugate of the subgroup generated by `a` and `b`. -/
theorem exists_immersed_flatTorus_of_commute {a b : FundamentalGroup X x₀} (hab : a * b = b * a)
    (hcyc : ¬ ∃ C : Subgroup (FundamentalGroup X x₀), IsCyclic C ∧ a ∈ C ∧ b ∈ C) :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (φ : C(EuclideanSpace ℝ (Fin 2) ⧸ L.toAddSubgroup, X)),
      (∃ r > 0, (∀ t, ∀ a ∈ ball t r, ∀ b ∈ ball t r, dist (φ a) (φ b) = dist a b) ∧
        ∀ t, ∀ s ≤ r, IsGeodConvex (φ '' ball t s)) ∧
      Function.Injective (FundamentalGroup.map φ 0) ∧
      ∃ χ : Path x₀ (φ 0), (FundamentalGroup.map φ 0).range =
        (Subgroup.closure {a, b}).map
          (FundamentalGroup.fundamentalGroupMulEquivOfPath χ).toMonoidHom := by
  have hcomm : IsMulCommutative (Subgroup.closure {a, b}) := by
    refine Subgroup.isMulCommutative_closure ?_
    rintro x (rfl | rfl) y (rfl | rfl) _
    exacts [rfl, hab, hab.symm, rfl]
  have ha : a ∈ Subgroup.closure {a, b} := Subgroup.subset_closure (mem_insert a {b})
  have hb : b ∈ Subgroup.closure {a, b} := Subgroup.subset_closure (mem_insert_of_mem a rfl)
  suffices hk : finrank ℤ (Additive (Subgroup.closure {a, b})) = 2 by
    have h := exists_immersed_flatTorus hκ (Subgroup.closure {a, b})
    rwa [hk] at h
  refine le_antisymm ?_ (not_lt.1 fun hlt => ?_)
  · let v : Fin 2 → Additive (Subgroup.closure {a, b}) := ![.ofMul ⟨a, ha⟩, .ofMul ⟨b, hb⟩]
    have hv : Submodule.span ℤ (range v) = ⊤ := by
      refine Submodule.eq_top_iff'.2 fun x => ?_
      obtain ⟨x, hx⟩ := x
      induction hx using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · exact Submodule.subset_span ⟨0, rfl⟩
        · exact Submodule.subset_span ⟨1, rfl⟩
      | one => exact Submodule.zero_mem _
      | mul x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | inv x _ hx => exact Submodule.neg_mem _ hx
    have h := finrank_range_le_card (R := ℤ) v
    rwa [Set.finrank, hv, finrank_top, Fintype.card_fin] at h
  · obtain ⟨e⟩ := nonempty_mulEquiv_of_isMulCommutative_fundamentalGroup hκ
      (Subgroup.closure {a, b})
    exact hcyc ⟨_, isCyclic_of_mulEquiv hlt e, ha, hb⟩

end Compact

end TopComb.FlatTori
