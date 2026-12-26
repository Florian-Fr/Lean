module

public import TopComb.MetricGluing.Orbits
public import TopComb.MetricGluing.PointwiseLipschitz

/-!
# Orbit spaces by gluing a domain

Let a group `G` act by isometries on a length space `X`, and let `D` be a subset of `X` with the
following property: each point `x` has a neighbourhood such that for `y` in it some element of `G`
moves both `x` and `y` into `D`. For instance, `D` can be a closed fundamental domain, that is, the
translates of `D` form a locally finite closed covering. Glue those points of `D` that lie in the
same orbit. The result is the quotient of `X` by `G`: the gluing distance is the distance of the
orbits in `X` (`gluingEDist_eq_iInf_edist_smul`, `isometryEquivOfDomain`). So the square with
opposite sides identified is the torus `ℝ² / ℤ²`, and the interval `[0, 1]` with `0` and `1`
identified is the circle `ℝ / ℤ`.

The distances in `D` are those of `X`; if `D` is convex, then they are also the intrinsic ones.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Sections 3.1.2, 3.3.
-/

@[expose] public section

open Set Filter TauCeti
open scoped ENNReal Topology

namespace TopComb.MetricGluing

variable {G X : Type*} [Group G] [PseudoEMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  [IsLengthSpace X] {D : Set X} {r : D → D → Prop}

/-- **Gluing a domain of a group of isometries.** Let `G` act by isometries on a length space `X`,
let `D ⊆ X` be such that for every `x` and all `y` near `x` some element of `G` moves `x` and `y`
into `D`, and let `r` be a relation on `D` that identifies the points of `D` in the same orbit. Then
the gluing distance of `r` is the distance of the orbits in `X`. -/
@[to_additive /-- **Gluing a domain of a group of isometries.** Let `G` act by isometries on a
length space `X`, let `D ⊆ X` be such that for every `x` and all `y` near `x` some element of `G`
moves `x` and `y` into `D`, and let `r` be a relation on `D` that identifies the points of `D` in
the same orbit. Then the gluing distance of `r` is the distance of the orbits in `X`. -/]
theorem gluingEDist_eq_iInf_edist_smul
    (hD : ∀ x : X, ∀ᶠ y in 𝓝 x, ∃ g : G, g • x ∈ D ∧ g • y ∈ D)
    (hr : ∀ p q : D, r p q → (p : X) ∈ MulAction.orbit G (q : X))
    (hr' : ∀ p q : D, (p : X) ∈ MulAction.orbit G (q : X) → gluingEDist r p q = 0) (p q : D) :
    gluingEDist r p q = ⨅ g : G, edist (p : X) (g • (q : X)) := by
  refine le_antisymm ?_ ?_
  · -- Move each point of `X` into `D`; this map does not increase distances near each point.
    choose g hg using fun x : X => (hD x).self_of_nhds
    let F : X → MetricQuotient r := fun x => .mk r ⟨g x • x, (hg x).1⟩
    have hF (x : X) (h : G) (hx : h • x ∈ D) : F x = .mk r ⟨h • x, hx⟩ := by
      refine MetricQuotient.mk_eq_mk.2 (hr' _ _ ⟨g x * h⁻¹, ?_⟩)
      simp [mul_smul]
    have hLip : LipschitzWith 1 F := by
      refine lipschitzWith_of_eventually one_ne_zero fun x => ?_
      filter_upwards [hD x] with y hy
      obtain ⟨h, hx, hy⟩ := hy
      rw [hF x h hx, hF y h hy, MetricQuotient.edist_mk, ENNReal.coe_one, one_mul]
      exact (gluingEDist_le_edist r _ _).trans_eq (edist_smul_left h x y)
    refine le_iInf fun h => ?_
    have h1 : F p = .mk r p := by
      rw [hF p 1 (by rw [one_smul]; exact p.2)]
      exact congrArg _ (Subtype.ext (one_smul G _))
    have h2 : F (h • (q : X)) = .mk r q := by
      rw [hF _ h⁻¹ (by rw [inv_smul_smul]; exact q.2)]
      exact congrArg _ (Subtype.ext (inv_smul_smul h _))
    have h3 := hLip p (h • (q : X))
    rwa [h1, h2, MetricQuotient.edist_mk, ENNReal.coe_one, one_mul] at h3
  · rw [← gluingEDist_smulRel, ← MetricQuotient.edist_mk (r := smulRel G)]
    refine edist_le_gluingEDist (f := fun p : D => MetricQuotient.mk (smulRel G) (p : X)) ?_ ?_ p q
    · exact fun p q => by simpa [Subtype.edist_eq] using gluingEDist_le_edist (smulRel G) (p : X) q
    · intro p q h
      rw [MetricQuotient.edist_mk]
      exact gluingEDist_eq_zero_of_rel (hr p q h)

/-- **Gluing a domain gives the quotient by the group**: under the assumptions of
`gluingEDist_eq_iInf_edist_smul` the inclusion of `D` in `X` defines an isometry from the space that
is obtained from `D` by gluing to the quotient of `X`. -/
@[to_additive /-- **Gluing a domain gives the quotient by the group**: under the assumptions of
`gluingEDist_eq_iInf_edist_vadd` the inclusion of `D` in `X` defines an isometry from the space that
is obtained from `D` by gluing to the quotient of `X`. -/]
noncomputable def smulIsometryEquivOfDomain
    (hD : ∀ x : X, ∀ᶠ y in 𝓝 x, ∃ g : G, g • x ∈ D ∧ g • y ∈ D)
    (hr : ∀ p q : D, r p q → (p : X) ∈ MulAction.orbit G (q : X))
    (hr' : ∀ p q : D, (p : X) ∈ MulAction.orbit G (q : X) → gluingEDist r p q = 0) :
    MetricQuotient r ≃ᵢ MetricQuotient (smulRel G (X := X)) :=
  MetricQuotient.isometryEquivOfMap (fun p : D => .mk (smulRel G) (p : X))
    (fun p q => by simpa [Subtype.edist_eq] using gluingEDist_le_edist (smulRel G) (p : X) q)
    (fun p q h => MetricQuotient.mk_eq_of_rel (hr p q h))
    (fun p => by
      induction p with | _ x => ?_
      obtain ⟨g, hg, -⟩ := (hD x).self_of_nhds
      exact ⟨⟨g • x, hg⟩, MetricQuotient.mk_eq_of_rel (smulRel_smul g x)⟩)
    fun p q => by
      rw [gluingEDist_eq_iInf_edist_smul hD hr hr', MetricQuotient.edist_mk, gluingEDist_smulRel]

@[to_additive (attr := simp)]
theorem smulIsometryEquivOfDomain_mk
    (hD : ∀ x : X, ∀ᶠ y in 𝓝 x, ∃ g : G, g • x ∈ D ∧ g • y ∈ D)
    (hr : ∀ p q : D, r p q → (p : X) ∈ MulAction.orbit G (q : X))
    (hr' : ∀ p q : D, (p : X) ∈ MulAction.orbit G (q : X) → gluingEDist r p q = 0) (p : D) :
    smulIsometryEquivOfDomain hD hr hr' (.mk r p) = .mk (smulRel G) (p : X) := rfl

end TopComb.MetricGluing
