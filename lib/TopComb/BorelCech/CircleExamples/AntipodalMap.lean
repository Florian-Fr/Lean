module

public import TopComb.Cech.OrientationReflection
public import TopComb.Cech.TopDegreeComponents
public import TopComb.BorelCech.CircleExamples.SphereFactors

/-!
# The antipodal map of a sphere in the top degree

Let `Sⁿ` be the unit sphere of `ℝⁿ⁺¹`, `n ≥ 1`, and let `R` be a commutative ring.

* `Cech.groupMap_eq_neg_of_exchange`: a homeomorphism of a connected compact `n`-manifold that
  exchanges two disjoint nonempty open sets and fixes the points outside them acts by `-1` on the
  group `Ȟⁿ( ; R)`.
* `Cech.groupMap_antipode`: the antipodal map of `Sⁿ` acts by `(-1)ⁿ⁺¹` on `Ȟⁿ(Sⁿ; R)`; it is the
  product of the `n + 1` reflections in the coordinate hyperplanes.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Metric Module Topology

namespace TopComb.Cech

/-- **Exchanging two open sets acts by** `-1` **on the top group** of a connected compact manifold:
let `ρ` be a homeomorphism of `X` that exchanges the disjoint nonempty open sets `P` and `N` and
fixes every point outside `P ∪ N`. Then `ρ^* = -1` on `Ȟⁿ(X; R)`. -/
theorem groupMap_eq_neg_of_exchange {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] [PreconnectedSpace X] {n : ℕ} (hX : IsLocallyEuclidean n X)
    {R : Type} [CommRing R] (ρ : X ≃ₜ X) {P N : Set X} (hP : IsOpen P) (hN : IsOpen N)
    (hPN : Disjoint P N) (hPne : P.Nonempty) (hNne : N.Nonempty) (hρP : ρ ⁻¹' P ⊆ N)
    (hρN : ρ ⁻¹' N ⊆ P) (hfix : ∀ x, x ∉ P → x ∉ N → ρ x = x) (y : CohomologyGroup R X n) :
    groupMap ρ.continuous n y = -y := by
  obtain ⟨z, rfl⟩ := (bijective_cohomologyMap_coe_onePoint (X := X) (Smith.fieldCoeff.{0, 0} R)
    n).2 y
  have h := cohomologyMap_onePointCongr_eq_neg (Smith.fieldCoeff.{0, 0} R) hX ρ hP hN hPN hPne hNne
    hρP hρN hfix z
  have hl : Continuous fun x : X => ((ρ x : X) : OnePoint X) :=
    OnePoint.continuous_coe.comp ρ.continuous
  have h₁ := cohomologyMap_comp_eq (k := .rel) (M := Smith.fieldCoeff.{0, 0} R) (n := n)
    OnePoint.continuous_coe (punit_equivariant _) ρ.onePointCongr.continuous (punit_equivariant _)
    hl (fun _ _ => rfl) (fun _ => rfl)
    (empty_subset _ : (∅ : Set X) ⊆ (↑) ⁻¹' ({OnePoint.infty} : Set (OnePoint X)))
    (singleton_infty_subset_preimage_onePointCongr ρ) (empty_subset _)
  have h₂ := cohomologyMap_comp_eq (k := .rel) (M := Smith.fieldCoeff.{0, 0} R) (n := n)
    ρ.continuous (punit_equivariant _) OnePoint.continuous_coe (punit_equivariant _)
    hl (fun _ _ => rfl) (fun _ => rfl) (empty_subset _ : (∅ : Set X) ⊆ ρ ⁻¹' ∅)
    (empty_subset _ : (∅ : Set X) ⊆ (↑) ⁻¹' ({OnePoint.infty} : Set (OnePoint X)))
    (empty_subset _)
  have h₃ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h₂.symm.trans h₁)) z
  refine h₃.trans (Eq.trans ?_ (map_neg (cohomologyMap .rel (Smith.fieldCoeff.{0, 0} R) n
    OnePoint.continuous_coe (punit_equivariant _) (empty_subset _ : (∅ : Set X) ⊆
      (↑) ⁻¹' ({OnePoint.infty} : Set (OnePoint X)))).hom z))
  exact congrArg (cohomologyMap .rel (Smith.fieldCoeff.{0, 0} R) n OnePoint.continuous_coe
    (punit_equivariant _) (empty_subset _ : (∅ : Set X) ⊆
      (↑) ⁻¹' ({OnePoint.infty} : Set (OnePoint X)))).hom h

section Antipode

variable {R : Type} [CommRing R] {n : ℕ}

/-- **The map that changes the sign of the coordinates in a set** `I`, as a homeomorphism of the
unit sphere of `ℝⁿ`. -/
def signSphere (I : Finset (Fin n)) : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  let e := LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin n =>
    if i ∈ I then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  e.toHomeomorph.subtype fun x => by
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
    exact (e.norm_map x).symm ▸ Iff.rfl

theorem signSphere_apply (I : Finset (Fin n)) (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (i : Fin n) : (signSphere I x).1 i = if i ∈ I then -x.1 i else x.1 i := by
  by_cases h : i ∈ I <;> simp [signSphere, h, Homeomorph.subtype]

/-- The reflection in a coordinate hyperplane acts by `-1`. -/
theorem groupMap_signSphere_singleton (hn : n ≠ 0) (i : Fin (n + 1))
    (y : CohomologyGroup R (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) n) :
    groupMap (signSphere {i}).continuous n y = -y := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere (by
      rw [← finrank_eq_rank, Fact.out (p := finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1)]
      exact_mod_cast (by omega : 1 < n + 1)) _ _)
  have hc : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => x.1 i := by
    fun_prop
  have he : ∀ r : ℝ, |r| = 1 → EuclideanSpace.single i r ∈
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun r hr => by
    rw [mem_sphere_zero_iff_norm]
    simpa using hr
  refine groupMap_eq_neg_of_exchange (isLocallyEuclidean_of_chartedSpace)
    (signSphere {i}) (P := {x | 0 < x.1 i}) (N := {x | x.1 i < 0}) (isOpen_lt continuous_const hc)
    (isOpen_lt hc continuous_const) ?_ ⟨⟨EuclideanSpace.single i 1, he 1 (by simp)⟩, by simp⟩
    ⟨⟨EuclideanSpace.single i (-1), he (-1) (by simp)⟩, by simp⟩ ?_ ?_ ?_ y
  · exact Set.disjoint_left.2 fun x (h₁ : 0 < x.1 i) (h₂ : x.1 i < 0) => lt_asymm h₁ h₂
  · intro x (hx : 0 < (signSphere {i} x).1 i)
    rw [signSphere_apply, ite_eq_left (Finset.mem_singleton_self i)] at hx
    exact neg_pos.1 hx
  · intro x (hx : (signSphere {i} x).1 i < 0)
    rw [signSphere_apply, ite_eq_left (Finset.mem_singleton_self i)] at hx
    exact neg_neg_iff_pos.1 hx
  · intro x (h₁ : ¬0 < x.1 i) (h₂ : ¬x.1 i < 0)
    have h0 : x.1 i = 0 := le_antisymm (not_lt.1 h₁) (not_lt.1 h₂)
    refine Subtype.ext (PiLp.ext fun j => ?_)
    rw [signSphere_apply]
    by_cases hj : j = i
    · subst hj
      rw [ite_eq_left (Finset.mem_singleton_self _), h0, neg_zero]
    · rw [ite_eq_right (fun h => hj (Finset.mem_singleton.1 h))]

theorem groupMap_signSphere (hn : n ≠ 0) (I : Finset (Fin (n + 1)))
    (y : CohomologyGroup R (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) n) :
    groupMap (signSphere I).continuous n y = (-1 : R) ^ I.card • y := by
  induction I using Finset.induction_on generalizing y with
  | empty =>
    rw [Finset.card_empty, pow_zero, one_smul]
    exact groupMap_eq_self _ (fun x => Subtype.ext (PiLp.ext fun j => by
      rw [signSphere_apply, ite_eq_right (Finset.notMem_empty _)])) y
  | insert i I hi ih =>
    have h : ∀ x, signSphere I (signSphere {i} x) = signSphere (insert i I) x := fun x =>
      Subtype.ext (PiLp.ext fun j => by
        rw [signSphere_apply, signSphere_apply, signSphere_apply]
        by_cases hj : j = i
        · subst hj
          simp [hi]
        · simp [hj])
    rw [← groupMap_groupMap (signSphere {i}).continuous (signSphere I).continuous _ h, ih, map_smul,
      groupMap_signSphere_singleton hn, Finset.card_insert_of_notMem hi, pow_succ, mul_smul,
      neg_one_smul]

/-- **The antipodal map** of `Sⁿ`, `n ≥ 1`, acts by `(-1)ⁿ⁺¹` on `Ȟⁿ(Sⁿ; R)`. -/
theorem groupMap_antipode (hn : n ≠ 0)
    (y : CohomologyGroup R (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) n) :
    groupMap (continuous_neg (G := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) n y =
      (-1 : R) ^ (n + 1) • y := by
  have h := groupMap_signSphere (R := R) hn Finset.univ y
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [← h]
  exact groupMap_congr _ _ (fun x => Subtype.ext (PiLp.ext fun j => by
    rw [signSphere_apply, ite_eq_left (Finset.mem_univ j)]
    rfl)) y

end Antipode

end TopComb.Cech
