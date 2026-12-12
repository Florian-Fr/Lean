module

public import TopComb.Rips.Critical.GeoSphere
public import TopComb.Rips.Critical.Nets
public import GHSpheres.Rips

@[expose] public section

/-! # The uncapped critical scale on the weak Vietoris–Rips realization

At every radius at least π, the midpoint of an antipodal edge gives a fixed point.
Below π the unrestricted complex agrees with the free antipodal flag model.
-/

noncomputable section

open Set Topology TopComb TopComb.Examples AbstractSimplicialComplex
namespace GHSpheres

open TopComb.Rips

attribute [local instance] Classical.decEq

variable {n : ℕ} {V : Type*} (M : Rips.Model n V) {r : ℝ}

/-- The weak angular Vietoris–Rips complex at every nonnegative radius. -/
def angularRips (h0 : 0 ≤ r) : AbstractSimplicialComplex V :=
  relationComplex (fun v w => Rips.θ (M.v v) (M.v w) ≤ r) (fun v => (Rips.self (M.v v)).le.trans h0)

/-- The antipodal action on the weak realization, including its nonfree radii. -/
def angularAction (h0 : 0 ≤ r) : C((angularRips M h0).Realization, (angularRips M h0).Realization) :=
  (relationMap (R := fun v w => Rips.θ (M.v v) (M.v w) ≤ r)
    (S := fun v w => Rips.θ (M.v v) (M.v w) ≤ r)
    (fun v => (Rips.self (M.v v)).le.trans h0) (fun v => (Rips.self (M.v v)).le.trans h0) M.s
    (fun v w h => by simpa only [M.equiv, Rips.neg_both] using h)).realizationMap

theorem angular_coindex_iff (h0 : 0 ≤ r) (hr : r < Real.pi) (k : ℕ) :
    CoindexGE (angularAction M h0) k ↔ CoindexGE (Rips.action M hr h0) k := Iff.rfl

/-- At the angular diameter the antipodal edge has a fixed midpoint. -/
theorem angularAction_has_fixed_point [Nonempty V] (h0 : 0 ≤ r) (hr : Real.pi ≤ r) :
    ∃ x, angularAction M h0 x = x := by
  classical
  obtain ⟨i⟩ := ‹Nonempty V›
  apply has_fixed_point_of_swapped_edge (angularRips M h0) _ i (M.s i) _ rfl (M.ss i)
  exact ⟨Finset.insert_nonempty _ _, fun u _ v _ => (InnerProductGeometry.angle_le_pi _ _).trans hr⟩

theorem angular_coindex_of_pi_le [Nonempty V] (h0 : 0 ≤ r) (hr : Real.pi ≤ r) (k : ℕ) :
    CoindexGE (angularAction M h0) k := by
  obtain ⟨x,hx⟩ := angularAction_has_fixed_point M h0 hr
  exact ⟨ContinuousMap.const _ x, fun _ => hx.symm⟩

/-- Definition 1.1 as the literal infimum over all nonnegative radii. -/
theorem criticalScale_eq_sInf [Nonempty V] (k : ℕ) :
    criticalScale M k = sInf {r : ℝ | ∃ h0 : 0 ≤ r, CoindexGE (angularAction M h0) k} := by
  let A := {r : ℝ | ∃ h0 : 0 ≤ r, CoindexGE (angularAction M h0) k}
  have hπ : Real.pi ∈ A := ⟨Real.pi_pos.le, angular_coindex_of_pi_le M Real.pi_pos.le le_rfl k⟩
  have hb : BddBelow A := ⟨0, fun _ ⟨h0,_⟩ => h0⟩
  apply le_antisymm
  · apply le_csInf ⟨Real.pi,hπ⟩
    rintro r ⟨h0,h⟩
    by_cases hr : r < Real.pi
    · exact criticalScale_le_of_coindex h0 hr ((angular_coindex_iff M h0 hr k).mp h)
    · exact (criticalScale_le_pi M k).trans (le_of_not_gt hr)
  · apply le_criticalScale (csInf_le hb hπ)
    intro r h0 hr hc
    exact csInf_le hb ⟨h0, (angular_coindex_iff M h0 hr k).mpr hc⟩

/-- The paper's defining infimum for spheres equipped with the actual geodesic metric. -/
theorem cnk_eq_sInf (n k : ℕ) :
    cnk n k = sInf {r : ℝ | ∃ h0 : 0 ≤ r, CoindexGE (ripsAction h0 (fun x : GeoSphere n => -x)
      GeoSphere.isometry_neg) k} := by
  let : Nonempty (Rips.S n) := sphere_nonempty n
  exact criticalScale_eq_sInf (Rips.whole n) k

/-- Lemma 4.1 for every nonnegative radius on the weak realization of the finite sample. -/
theorem lemma41_all {k : ℕ} {r : ℝ} (h0 : 0 ≤ r) (T : Finset (Rips.S k))
    (hT : ∀ i ∈ T, -i ∈ T) (cover : ∀ x, ∃ i ∈ T, Rips.θ i x < r/2) :
    CoindexGE (angularAction (Rips.sample T hT) h0) k := by
  by_cases hr : r < Real.pi
  · exact (angular_coindex_iff _ h0 hr k).mpr (coindexGE_sample_of_cover h0 hr T hT cover)
  · obtain ⟨x⟩ := sphere_nonempty k
    obtain ⟨i,hi,_⟩ := cover x
    let : Nonempty ↥T := ⟨⟨i,hi⟩⟩
    exact angular_coindex_of_pi_le _ h0 (le_of_not_gt hr) k

end GHSpheres
