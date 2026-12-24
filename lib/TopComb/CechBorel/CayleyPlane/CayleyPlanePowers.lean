module

public import TopComb.Cech.UnitSpheres
public import TopComb.CechBorel.DualityRanks
public import TopComb.CechBorel.FixedPointExercises.CayleyPlanes
public import TopComb.CechBorel.CayleyPlane.MoufangAction

/-!
# Groups of order three and five on the Cayley projective plane

* The reduced power `P¹ : Ȟ⁸(Cay P²; ℤ₅) → Ȟ¹⁶(Cay P²; ℤ₅)` is not zero
  (`exists_ringPower_cayleyPlane_ne_zero`): this follows from an action of `ℤ₅` with fixed point set
  the disjoint union of a point and `S⁶`. Hence the fixed point set of an action of a group of order
  five on `Cay P²` has at most two components (`card_components_cayleyPlane_le_two`).
* If a group of order three acts on `Cay P²` with fixed point set a point and a sphere `Sʳ`, then
  `r = 0` or `r = 6` (`sphere_degree_eq_zero_or_six`).

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Section VII.4 (p. 390) and
  Exercises VII.1, VII.10 (pp. 428–429).
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TopComb.Cech TopComb.KTheory TopComb.Smith
open Polynomial hiding C

universe u

namespace TopComb.CechBorel

section Five

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [MulAction G X] [ContinuousConstSMul G X]

attribute [local instance] fact_prime_five in
/-- **The reduced power `P¹` from a fixed sphere of dimension six**: let `G` have order `5` and act
on the finitistic space `X ∼₅ P²(8)`. If the fixed point set is not connected and one of its
components is a mod `5` cohomology `6`-sphere, then `P¹ : Ȟ⁸(X; ℤ₅) → Ȟ¹⁶(X; ℤ₅)` is not
zero. -/
theorem exists_ringPower_ne_zero_of_sphere_six (hG : Nat.card G = 5)
    (hX : Finitistic X) (hP : IsCohomologyProjectiveSpace (ZMod 5) X 2 8)
    (C D : ConnectedComponents (MulAction.fixedPoints G X)) (hCD : C ≠ D)
    (hD : IsModCohomologySphere 5 (componentSet D) 6) :
    ∃ x : CohomologyGroup (ZMod 5) X 8,
      Cech.ringPower 1 (DirectSum.of (CohomologyGroup (ZMod 5) X) 8 x) ≠ 0 := by
  classical
  have three : ((1 : ZMod 5) - 4) ≠ 0 := by decide +revert
  have hF : (MulAction.fixedPoints G X).Nonempty := by
    obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe D
    exact ⟨x.1, x.2⟩
  obtain ⟨a, f, v, h', n', ha, hf, -, hPa, hfin, -, hv, hfv, hT, -, hder⟩ :=
    exists_component_equations (p := 5) (by decide) hG hX (by omega) (by decide) hP hF
  have key : 1 ≤ h' D ∧ n' D = 6 := by
    have h0 := hT D
    have h6 := hD 6
    by_cases hh : h' D = 0
    · rw [hh] at h0
      have h1 := (isModCohomologyDisk_of_projective h0) 6
      rw [h1] at h6
      simp at h6
    · obtain ⟨h1, h2, h3, -⟩ := hder D (by omega)
      have h4 := rankENat_of_projective h1 h0 (n' D)
      rw [ite_eq_left ⟨1, by omega, by omega⟩, hD (n' D)] at h4
      refine ⟨by omega, ?_⟩
      by_contra h5
      rw [ite_eq_right h5, ite_eq_right (by omega)] at h4
      simp at h4
  have h1 := (hder D key.1).2.2.2
  rw [key.2] at h1
  refine ⟨a, ?_⟩
  rw [hPa 2 (by omega)]
  have hf2 : f.coeff 2 ≠ 0 := by
    intro h0
    have hfeq : f = Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0) := by
      refine Polynomial.eq_X_add_C_of_natDegree_le_one
        (natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_)
      rcases Nat.lt_or_ge 2 j with h | h
      · exact hf j h
      · obtain rfl : j = 2 := by omega
        exact h0
    have hc := hfv C
    have hd := hfv D
    rw [hfeq] at hc hd h1
    simp at hc hd h1
    have hne : v C - v D ≠ 0 := sub_ne_zero.2 fun h => hCD (hv h)
    have h3 : (f.coeff 1 - 4) * (v C - v D) = 0 := by linear_combination hc - hd
    have h4 := (mul_eq_zero.1 h3).resolve_right hne
    rw [h1] at h4
    exact three h4
  intro h0
  have := (smul_eq_zero.1 h0).resolve_left hf2
  exact generator_pow_ne_zero ha le_rfl this

end Five

/-- A nonempty open and closed connected subset is a component. -/
theorem componentSet_eq_of_isClopen {Y : Type u} [TopologicalSpace Y] {S : Set Y} (hS : IsClopen S)
    (hS' : IsPreconnected S) {y : Y} (hy : y ∈ S) :
    componentSet (ConnectedComponents.mk y) = S := by
  rw [componentSet_mk]
  exact (hS.connectedComponent_subset hy).antisymm (hS'.subset_connectedComponent hy)

section PointSphere

variable {Y : Type u} [TopologicalSpace Y] {r : ℕ}
  (e : Y ≃ₜ PUnit.{1} ⊕ sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1)

theorem isClopen_preimage_range_inr : IsClopen (e ⁻¹' range Sum.inr) :=
  ⟨isClosed_range_inr.preimage e.continuous, isOpen_range_inr.preimage e.continuous⟩

/-- The sphere in a space which is the disjoint union of a point and a sphere. -/
def sphereHomeomorphPreimage :
    sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1 ≃ₜ (e ⁻¹' range Sum.inr : Set Y) :=
  (Topology.IsEmbedding.inr (X := PUnit.{1})).toHomeomorph.trans
    (e.symm.image _ |>.trans (Homeomorph.setCongr (e.symm.image_eq_preimage_symm _)))

/-- The sphere is a component of positive dimension, different from the component of the point. -/
theorem exists_componentSet_eq (hr : 1 ≤ r) : ∃ C D : ConnectedComponents Y, C ≠ D ∧
    componentSet D = e ⁻¹' range Sum.inr := by
  have hconn : IsPreconnected (e ⁻¹' range Sum.inr : Set Y) := by
    have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1) := by
      refine isConnected_iff_connectedSpace.1 (isConnected_sphere ?_ 0 zero_le_one)
      rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin (r + 1)) ℝ).toBasis, Fintype.card_fin]
      exact_mod_cast (by omega : 1 < r + 1)
    have h := isPreconnected_range (continuous_subtype_val.comp
      (sphereHomeomorphPreimage e).continuous)
    rwa [range_comp, (sphereHomeomorphPreimage e).surjective.range_eq, image_univ,
      Subtype.range_coe] at h
  obtain ⟨z, hz⟩ : ∃ z : EuclideanSpace ℝ (Fin (r + 1)), ‖z‖ = 1 := exists_norm_eq _ zero_le_one
  let x := e.symm (Sum.inl PUnit.unit)
  let y := e.symm (Sum.inr ⟨z, mem_sphere_zero_iff_norm.2 hz⟩)
  have hy : y ∈ (e ⁻¹' range Sum.inr : Set Y) := ⟨_, (e.apply_symm_apply _).symm⟩
  have hD := componentSet_eq_of_isClopen (isClopen_preimage_range_inr e) hconn hy
  refine ⟨ConnectedComponents.mk x, ConnectedComponents.mk y, fun h => ?_, hD⟩
  have hx : x ∈ componentSet (ConnectedComponents.mk y) := h
  rw [hD] at hx
  obtain ⟨w, hw⟩ := hx
  exact Sum.inr_ne_inl (hw.trans (e.apply_symm_apply _))

end PointSphere

attribute [local instance] fact_prime_five in
/-- **The reduced power `P¹` on the Cayley projective plane**: the operation
`P¹ : Ȟ⁸(Cay P²; ℤ₅) → Ȟ¹⁶(Cay P²; ℤ₅)` is not zero. -/
theorem exists_ringPower_cayleyPlane_ne_zero :
    ∃ x : CohomologyGroup (ZMod 5) CayleyPlane 8,
      Cech.ringPower 1 (DirectSum.of (CohomologyGroup (ZMod 5) CayleyPlane) 8 x) ≠ 0 := by
  obtain ⟨w, h, hw⟩ := exists_cayleyPow_eq_one (p := 5) (by norm_num)
  let := (moufangAction h).mulAction
  have := (moufangAction h).continuousConstSMul
  obtain ⟨e⟩ := nonempty_homeomorph_fixedPoints_moufangAction_odd (by decide) h hw
  obtain ⟨C, D, hCD, hD⟩ := exists_componentSet_eq e (by norm_num)
  refine exists_ringPower_ne_zero_of_sphere_six (G := Multiplicative (ZMod 5))
    (Nat.card_zmod 5) finitistic_of_compactSpace (isCohomologyProjectiveSpace_cayleyPlane _)
    C D hCD ?_
  rw [hD]
  exact (isModCohomologySphere_sphere 5 finrank_euclideanSpace_fin (by norm_num)).of_homeomorph
    (sphereHomeomorphPreimage e)

/-- **Groups of order five on the Cayley projective plane** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise VII.1, p. 428): the fixed point set of an action of a group of
order `5` on `Cay P²` has at most two components. -/
theorem card_components_cayleyPlane_le_two {G : Type} [Group G] [MulAction G CayleyPlane]
    [ContinuousConstSMul G CayleyPlane] (hG : Nat.card G = 5) :
    Finite (ConnectedComponents (MulAction.fixedPoints G CayleyPlane)) ∧
      Nat.card (ConnectedComponents (MulAction.fixedPoints G CayleyPlane)) ≤ 2 := by
  have := fact_prime_five
  exact card_components_cayleyPlane_five hG finitistic_of_compactSpace
    (isCohomologyProjectiveSpace_cayleyPlane _) exists_ringPower_cayleyPlane_ne_zero

section Three

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]

theorem rankENat_cohomology_eq_add_compl (p : ℕ) [Fact p.Prime] {D : Set Y} (hD : IsClopen D)
    (i : ℕ) :
    rankENat (ZMod p) (Cech.cohomology PUnit.{1} Y ∅ (fieldCoeff.{0, u} (ZMod p)) i) =
      rankENat (ZMod p) (Cech.cohomology PUnit.{1} D ∅ (fieldCoeff.{0, u} (ZMod p)) i) +
        rankENat (ZMod p) (Cech.cohomology PUnit.{1} ↥Dᶜ ∅ (fieldCoeff.{0, u} (ZMod p)) i) := by
  have h := rankENat_cohomology_eq_sum (Finset.univ : Finset Bool)
    (fieldCoeff.{0, u} (ZMod p)) (fun b => cond b D Dᶜ) (A := ∅) isClosed_empty
    (fun b _ => by cases b; exacts [hD.compl.isClosed, hD.isClosed])
    (fun b _ c _ hbc => by
      cases b <;> cases c
      exacts [absurd rfl hbc, disjoint_compl_left, disjoint_compl_right, absurd rfl hbc])
    (eq_univ_of_forall fun y => mem_iUnion₂.2 (by
      by_cases hy : y ∈ D
      exacts [⟨true, Finset.mem_univ _, hy⟩, ⟨false, Finset.mem_univ _, hy⟩])) i
  rw [Fintype.sum_bool] at h
  exact h

/-- **Dimensions of the fixed spheres of `ℤ₃`** (Bredon, *Introduction to Compact Transformation
Groups*, p. 390 and Exercise VII.10, p. 429): let a group of order `3` act on the finitistic space
`X ∼₃ P²(8)`. If the fixed point set is the disjoint union of a point and a sphere `Sʳ`, up to
cohomology mod `3`, then `r = 0` or `r = 6`. -/
theorem sphere_degree_eq_zero_or_six {G : Type} [Group G] {X : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hG : Nat.card G = 3) (hX : Finitistic X) (hP : IsCohomologyProjectiveSpace (ZMod 3) X 2 8)
    {D : Set (MulAction.fixedPoints G X)} (hD : IsClopen D) (hne : D.Nonempty)
    (hne' : Dᶜ.Nonempty) {r : ℕ} (h₁ : IsModCohomologyDisk 3 ↥Dᶜ ∅ 0)
    (h₂ : IsModCohomologySphere 3 D r) : r = 0 ∨ r = 6 := by
  have hF : ¬ PreconnectedSpace (MulAction.fixedPoints G X) := fun h => by
    rcases isClopen_iff.1 hD with h | h
    · exact hne.ne_empty h
    · exact hne'.ne_empty (by rw [h, compl_univ])
  refine or_iff_not_imp_left.2 fun hr => ?_
  have hrank := rankENat_cohomology_eq_add_compl 3 hD r
  rw [h₁ r, h₂ r, ite_eq_right hr, ite_eq_left rfl] at hrank
  rcases fixedPoints_cayleyPlane_three hG hX hP hF with ⟨hcard, h⟩ | ⟨E, hE, h₃, h₄⟩
  · have : Finite (ConnectedComponents (MulAction.fixedPoints G X)) :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
    have := Fintype.ofFinite (ConnectedComponents (MulAction.fixedPoints G X))
    have h5 := rankENat_cohomology_eq_sum
      (Finset.univ : Finset (ConnectedComponents (MulAction.fixedPoints G X)))
      (fieldCoeff.{0, u} (ZMod 3)) (fun C => componentSet C) (A := ∅) isClosed_empty
      (fun C _ => (h C).1.isClosed)
      (fun C _ D _ hCD => (disjoint_singleton.2 hCD).preimage ConnectedComponents.mk)
      (eq_univ_of_forall fun y => mem_iUnion₂.2 ⟨ConnectedComponents.mk y, Finset.mem_univ _, rfl⟩)
      r
    have h6 (C : ConnectedComponents (MulAction.fixedPoints G X)) :
        rankENat (ZMod 3) (Cech.cohomology PUnit.{1} ↥(componentSet C) (Subtype.val ⁻¹' ∅)
          (fieldCoeff.{0, u} (ZMod 3)) r) = 0 := ((h C).2 r).trans (by rw [ite_eq_right hr]; rfl)
    rw [Finset.sum_congr rfl fun C _ => h6 C, Finset.sum_const_zero, hrank] at h5
    simp at h5
  · have h5 := rankENat_cohomology_eq_add_compl 3 hE r
    rw [hrank, h₃ r, h₄ r, ite_eq_right hr] at h5
    by_contra h6
    rw [ite_eq_right h6] at h5
    simp at h5

end Three

end TopComb.CechBorel
