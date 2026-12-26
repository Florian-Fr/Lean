module

public import TopComb.MetricGluing.MetricQuotient
public import TauCeti.Topology.MetricSpace.OrbitQuotient
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Quotients by groups of isometries

Let a group `G` act by isometries on an extended metric space `X`. The gluing distance for the
relation "`x` and `y` lie in the same orbit" is the distance of the orbits,
`⨅ g, edist x (g • y)` (`gluingEDist_smulRel`). So the metric quotient is the set of orbits
with the distance of orbits, up to the identification of orbits at distance `0`; if the orbits are
closed, it is homeomorphic to the topological orbit space (`smulRelHomeomorph`).

For a pseudometric space, TauCeti's `MulAction.orbitRel.Quotient.instPseudoMetricSpace` is the
distance of orbits as a pseudometric on the orbit space `MulAction.orbitRel.Quotient G X`. Its
extended distance is the gluing distance (`edist_orbitRel_eq_gluingEDist_smulRel`), and the orbit
space is a length space if `X` is one (`instIsLengthSpaceOrbitRelQuotient`).

## Main results

* `gluingEDist_smulRel`: the gluing distance is the distance of the orbits.
* `isOpenQuotientMap_mk_smulRel`, `image_mk_smulRel_eball`: the projection to the quotient is open,
  and maps balls to balls.
* `mk_smulRel_eq_iff`: two points have the same image if and only if one lies in the closure of
  the orbit of the other.
* `isStrictlyIntrinsic_smulRel`: shortest paths in the quotient, if the infimum over the group
  is attained.
* `gluingEDist_smulRel_eq_edist`: the projection is isometric near a point that is moved by at
  least `4 ε` by all elements that do not act trivially.

All results have additive versions.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 3.3.
-/

@[expose] public section

open Set TauCeti Metric TopComb.LengthStructures
open scoped ENNReal Topology

namespace TopComb.MetricGluing

section Relation

variable {G X : Type*} [Group G] [MulAction G X]

variable (G) in
/-- The relation "`x` lies in the orbit of `y`". -/
@[to_additive /-- The relation "`x` lies in the orbit of `y`". -/]
def smulRel (x y : X) : Prop := x ∈ MulAction.orbit G y

@[to_additive]
theorem smulRel_smul (g : G) (x : X) : smulRel G (g • x) x := ⟨g, rfl⟩

@[to_additive]
theorem equivalence_smulRel : Equivalence (smulRel G (X := X)) :=
  (MulAction.orbitRel G X).iseqv

end Relation

section Isometric

variable {G X : Type*} [Group G] [PseudoEMetricSpace X] [MulAction G X] {x y z : X}
  [IsIsometricSMul G X]

@[to_additive]
private theorem iInf_edist_smul_triangle (x y z : X) :
    ⨅ g : G, edist x (g • z) ≤ (⨅ g : G, edist x (g • y)) + ⨅ g : G, edist y (g • z) := by
  simp only [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun h g => iInf_le_of_le (g * h) ?_
  refine (edist_triangle x (g • y) _).trans_eq ?_
  rw [mul_smul, edist_smul_left]

@[to_additive]
private theorem iInf_edist_smul_comm (x y : X) :
    ⨅ g : G, edist x (g • y) = ⨅ g : G, edist y (g • x) := by
  have h (x y : X) : ⨅ g : G, edist x (g • y) ≤ ⨅ g : G, edist y (g • x) := by
    refine le_iInf fun g => iInf_le_of_le g⁻¹ ?_
    rw [← edist_smul_left g, smul_inv_smul, edist_comm]
  exact le_antisymm (h x y) (h y x)

/-- **The quotient distance is the distance of the orbits** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Lemma 3.3.6). -/
@[to_additive /-- **The quotient distance is the distance of the orbits** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Lemma 3.3.6). -/]
theorem gluingEDist_smulRel (x y : X) :
    gluingEDist (smulRel G) x y = ⨅ g : G, edist x (g • y) := by
  refine le_antisymm (le_iInf fun g => ?_) ?_
  · rw [← gluingEDist_congr_right (gluingEDist_eq_zero_of_rel (smulRel_smul g y))]
    exact gluingEDist_le_edist _ _ _
  · refine le_gluingEDist (d := fun x y => ⨅ g : G, edist x (g • y)) (fun x => ?_)
      iInf_edist_smul_comm iInf_edist_smul_triangle (fun x y => ?_) ?_ x y
    · exact nonpos_iff_eq_zero.1 (iInf_le_of_le 1 (by rw [one_smul, edist_self]))
    · exact iInf_le_of_le 1 (by rw [one_smul])
    · rintro _ y ⟨g, rfl⟩
      exact nonpos_iff_eq_zero.1 (iInf_le_of_le g (by simp))

@[to_additive]
theorem gluingEDist_smulRel_le (g : G) (x y : X) :
    gluingEDist (smulRel G) x y ≤ edist x (g • y) :=
  (gluingEDist_smulRel x y).trans_le (iInf_le _ g)

/-- The quotient distance is the distance of `x` from the orbit of `y`. -/
@[to_additive /-- The quotient distance is the distance of `x` from the orbit of `y`. -/]
theorem gluingEDist_smulRel_eq_infEDist (x y : X) :
    gluingEDist (smulRel G) x y = infEDist x (MulAction.orbit G y) := by
  rw [gluingEDist_smulRel, infEDist, MulAction.orbit, iInf_range]

/-- The projection to the quotient by a group of isometries maps balls onto balls. -/
@[to_additive /-- The projection to the quotient by a group of isometries maps balls onto balls. -/]
theorem image_mk_smulRel_eball (x : X) (r : ℝ≥0∞) :
    MetricQuotient.mk (smulRel G) '' eball x r = eball (.mk (smulRel G) x) r := by
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ((gluingEDist_le_edist _ _ _).trans_lt hy)
  · intro hp
    induction p with | _ y => ?_
    rw [mem_eball', MetricQuotient.edist_mk, gluingEDist_smulRel, iInf_lt_iff] at hp
    obtain ⟨g, hg⟩ := hp
    exact ⟨g • y, mem_eball'.2 hg, MetricQuotient.mk_eq_of_rel (smulRel_smul g y)⟩

/-- The projection to the quotient by a group of isometries is an open quotient map. -/
@[to_additive /-- The projection to the quotient by a group of isometries is an open quotient map.
-/]
theorem isOpenQuotientMap_mk_smulRel :
    IsOpenQuotientMap (MetricQuotient.mk (smulRel G (X := X))) := by
  refine ⟨MetricQuotient.mk_surjective, MetricQuotient.continuous_mk _, ?_⟩
  refine IsOpenMap.of_nhds_le fun x s hs => ?_
  obtain ⟨ε, hε, h⟩ := EMetric.mem_nhds_iff.1 (Filter.mem_map.1 hs)
  refine Filter.mem_of_superset (eball_mem_nhds _ hε) ?_
  rw [← image_mk_smulRel_eball]
  exact image_subset_iff.2 h

/-- Two points have the same image in the quotient if and only if one lies in the closure of the
orbit of the other. -/
@[to_additive /-- Two points have the same image in the quotient if and only if one lies in the
closure of the orbit of the other. -/]
theorem mk_smulRel_eq_iff : MetricQuotient.mk (smulRel G) x = .mk _ y ↔
    x ∈ closure (MulAction.orbit G y) := by
  rw [MetricQuotient.mk_eq_mk, gluingEDist_smulRel_eq_infEDist, mem_closure_iff_infEDist_zero]

/-- If the orbits are closed, then two points have the same image in the quotient if and only if
they lie in the same orbit. -/
@[to_additive /-- If the orbits are closed, then two points have the same image in the quotient if
and only if they lie in the same orbit. -/]
theorem mk_smulRel_eq_iff_of_isClosed (h : IsClosed (MulAction.orbit G y)) :
    MetricQuotient.mk (smulRel G) x = .mk _ y ↔ x ∈ MulAction.orbit G y := by
  rw [mk_smulRel_eq_iff, h.closure_eq]

/-- **The topology of the quotient.** If the orbits of a group of isometries are closed, then the
metric quotient is homeomorphic to the topological orbit space. -/
@[to_additive /-- **The topology of the quotient.** If the orbits of a group of isometries are
closed, then the metric quotient is homeomorphic to the topological orbit space. -/]
noncomputable def smulRelHomeomorph (h : ∀ x : X, IsClosed (MulAction.orbit G x)) :
    MulAction.orbitRel.Quotient G X ≃ₜ MetricQuotient (smulRel G (X := X)) :=
  have hπ : IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel G X)) :=
    MulAction.isOpenQuotientMap_quotientMk
  have hinj : Function.Injective (Quotient.lift (s := MulAction.orbitRel G X)
      (MetricQuotient.mk (smulRel G)) fun _ _ h => MetricQuotient.mk_eq_of_rel h) := by
    intro p q hpq
    induction p, q using Quotient.inductionOn₂ with | h x y => ?_
    exact Quotient.sound ((mk_smulRel_eq_iff_of_isClosed (h y)).1 hpq)
  IsHomeomorph.homeomorph _
    ⟨(MetricQuotient.continuous_mk _).quotient_lift _, fun U hU => by
      have h1 := (isOpenQuotientMap_mk_smulRel (G := G) (X := X)).isOpenMap _
        (hU.preimage hπ.continuous)
      convert h1 using 1
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨x, rfl⟩ := hπ.surjective q
        exact ⟨x, hq, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, hx, rfl⟩, hinj, fun p => by
      induction p with | _ x => exact ⟨⟦x⟧, rfl⟩⟩

/-- Let the infimum of the distances `edist x (g • y)` be attained for all `x` and `y`. If `X` is
strictly intrinsic, then so is the quotient. -/
@[to_additive /-- Let the infimum of the distances `edist x (g +ᵥ y)` be attained for all `x` and
`y`. If `X` is strictly intrinsic, then so is the quotient. -/]
theorem isStrictlyIntrinsic_smulRel [IsStrictlyIntrinsic X]
    (h : ∀ x y : X, ∃ g : G, edist x (g • y) = ⨅ g : G, edist x (g • y)) :
    IsStrictlyIntrinsic (MetricQuotient (smulRel G (X := X))) := by
  refine ⟨fun p q hpq => ?_⟩
  induction p with | _ x => ?_
  induction q with | _ y => ?_
  obtain ⟨g, hg⟩ := h x y
  rw [← gluingEDist_smulRel, ← MetricQuotient.edist_mk] at hg
  obtain ⟨γ, hγ, hlen⟩ := IsStrictlyIntrinsic.exists_eVariationOn_eq x (g • y) (hg ▸ hpq)
  have h1 := isCurveJoining_comp (MetricQuotient.continuous_mk (smulRel G)) hγ
  rw [MetricQuotient.mk_eq_of_rel (smulRel_smul g y)] at h1
  refine ⟨_, h1, le_antisymm ?_ h1.edist_le⟩
  rw [← hg, ← hlen]
  exact eVariationOn_comp_le_of_lipschitzWith_one (MetricQuotient.lipschitzWith_mk _) γ _

/-- **The projection is isometric near points with free orbit.** Let each element of `G` either act
trivially or move the point `x` by at least `4 ε`. Then the projection to the quotient preserves the
distances of the points at distance less than `ε` from `x`. -/
@[to_additive /-- **The projection is isometric near points with free orbit.** Let each element of
`G` either act trivially or move the point `x` by at least `4 ε`. Then the projection to the
quotient preserves the distances of the points at distance less than `ε` from `x`. -/]
theorem gluingEDist_smulRel_eq_edist {ε : ℝ≥0∞}
    (h : ∀ g : G, (∀ w : X, g • w = w) ∨ 4 * ε ≤ edist x (g • x)) (hy : edist x y < ε)
    (hz : edist x z < ε) : gluingEDist (smulRel G) y z = edist y z := by
  refine le_antisymm (gluingEDist_le_edist _ _ _) ?_
  rw [gluingEDist_smulRel]
  refine le_iInf fun g => ?_
  rcases h g with hg | hg
  · rw [hg]
  by_contra! hlt
  refine hg.not_gt ?_
  have h1 : edist y (g • z) < ε + ε := hlt.trans_le <|
    (edist_triangle_left y z x).trans (add_le_add hy.le hz.le)
  calc edist x (g • x) ≤ edist x y + edist y (g • z) + edist (g • z) (g • x) :=
        edist_triangle4 _ _ _ _
    _ < ε + (ε + ε) + ε := by
        refine ENNReal.add_lt_add (ENNReal.add_lt_add hy h1) ?_
        rwa [edist_smul_left, edist_comm]
    _ = 4 * ε := by ring

end Isometric

/-! ### The orbit space of a pseudometric space -/

section Finite

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

/-- **The distance of the orbit space.** The extended distance of TauCeti's pseudometric on the
orbit space is the gluing distance. -/
@[to_additive /-- **The distance of the orbit space.** The extended distance of TauCeti's
pseudometric on the orbit space is the gluing distance. -/]
theorem edist_orbitRel_eq_gluingEDist_smulRel (x y : X) :
    edist (⟦x⟧ : MulAction.orbitRel.Quotient G X) ⟦y⟧ =
    gluingEDist (smulRel G) x y := by
  rw [gluingEDist_smulRel_eq_infEDist, edist_dist,
    MulAction.orbitRel.Quotient.dist_mk_mk_eq_infDist, infDist, ENNReal.ofReal_toReal]
  exact infEDist_ne_top (MulAction.nonempty_orbit y)

/-- **The orbit space of a length space is a length space** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Exercise 3.3.7). A nearly shortest curve from `x` to `g • y` is
projected to the orbit space; neither local compactness nor closed orbits are needed. -/
@[to_additive instIsLengthSpaceAddOrbitRelQuotient
/-- **The orbit space of a length space is a length space** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 3.3.7). -/]
instance instIsLengthSpaceOrbitRelQuotient [IsLengthSpace X] :
    IsLengthSpace (MulAction.orbitRel.Quotient G X) := by
  refine IsLengthSpace.of_exists_eVariationOn_lt fun p q c hc => ?_
  induction p, q using Quotient.inductionOn₂ with | h x y => ?_
  rw [edist_orbitRel_eq_gluingEDist_smulRel, gluingEDist_smulRel, iInf_lt_iff] at hc
  obtain ⟨g, hg⟩ := hc
  obtain ⟨γ, hγ, hlen⟩ := IsLengthSpace.exists_eVariationOn_lt hg
  have hLip : LipschitzWith 1 fun x : X => (⟦x⟧ : MulAction.orbitRel.Quotient G X) := fun x y => by
    rw [ENNReal.coe_one, one_mul, edist_orbitRel_eq_gluingEDist_smulRel]
    exact gluingEDist_le_edist _ x y
  have h := isCurveJoining_comp hLip.continuous hγ
  rw [show (⟦g • y⟧ : MulAction.orbitRel.Quotient G X) = ⟦y⟧ from
    Quotient.sound (smulRel_smul g y)] at h
  exact ⟨_, h, (eVariationOn_comp_le_of_lipschitzWith_one hLip γ _).trans_lt hlen⟩

end Finite

end TopComb.MetricGluing
