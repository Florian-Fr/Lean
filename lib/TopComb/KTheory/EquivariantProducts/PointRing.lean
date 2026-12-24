module

public import Mathlib.Algebra.Polynomial.Laurent
public import TopComb.EquivariantHomotopy.DegreeCongruences.BottNaturality
public import TopComb.KTheory.EquivariantProducts.BottUnit
public import TopComb.KTheory.EquivariantProducts.CircleBundles

/-!
# The graded ring of equivariant K-theory of a point

For a finite group `G` the graded ring `K_G^*(pt)` is the ring `R(G)[b, b⁻¹]` of Laurent polynomials
over the representation ring, where the Bott class `b` has degree `-2`
(`TopComb.pointLaurentEquiv`). In particular

* `K_G^{-2k}(pt)` is a free `R(G)`-module with basis `b^k`, for all `k ∈ ℤ`
  (`TopComb.exists_unique_smul_bott_zpow`);
* `K_G^m(pt) = 0` for odd `m` (`TopComb.subsingleton_integralK_point`).

The second statement comes from the fact that equivariant bundles on the circle with trivial action
are product bundles, `TopComb.BurnsideRing.eq_zero_of_interval_collapse`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti DirectSum Topology unitInterval
open scoped LaurentPolynomial

universe u

namespace TopComb

open BurnsideRing PointedGSpace GTopPair EquivariantStable

variable {G : Type u} [Group G] [Finite G]

/-! ### Degree zero -/

variable (G) in
/-- **`K_G(pt) = R(G)`**: each class of the point is the class of an element of `R(G)`, which is
unique. -/
theorem bijective_productBundleK_punit :
    Function.Bijective (productBundleK G PUnit.{u + 1}) := by
  refine ⟨EquivariantThom.productBundleK_injective_of_fixed PUnit.unit fun _ ↦ rfl, fun a ↦ ?_⟩
  let f : PUnit.{u + 1} →[G] TrivialGSpace G PUnit.{1} := ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩
  let g : TrivialGSpace G PUnit.{1} →[G] PUnit.{u + 1} := ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩
  obtain ⟨r, hr⟩ :=
    EquivariantThom.exists_productBundleK_punit_eq (pullContinuousK g continuous_const a)
  refine ⟨r, ?_⟩
  have h1 := congrArg (pullContinuousK f continuous_const) hr
  rw [pullContinuousK_productBundleK, ← pullContinuousK_comp f continuous_const g
    continuous_const] at h1
  exact h1.trans (pullContinuousK_id a)

variable [TopologicalSpace G]

variable (G) in
/-- The isomorphism `R(G) ≅ K_G^0(pt)`, `r ↦ r · 1`. -/
def pointZeroEquiv : repRing ℂ G ≃ₗ[repRing ℂ G]
    integralK 0 (ofSpace PUnit.{u + 1} : GTopPair G) :=
  (LinearEquiv.ofBijective (Algebra.linearMap (repRing ℂ G) (ContinuousK G PUnit.{u + 1}))
    (bijective_productBundleK_punit G)).trans (degreeZeroEquiv PUnit.{u + 1}).symm

theorem pointZeroEquiv_apply (r : repRing ℂ G) :
    pointZeroEquiv G r = r • integralKOne G PUnit.{u + 1} := by
  refine (degreeZeroEquiv PUnit.{u + 1}).injective ?_
  refine ((degreeZeroEquiv PUnit.{u + 1}).apply_symm_apply _).trans ?_
  rw [map_smul, degreeZeroEquiv_integralKOne]
  exact Algebra.algebraMap_eq_smul_one r

/-! ### Degree one -/

variable (G) in
/-- The map from the interval onto the circle `S¹ ∧ pt₊`. -/
def intervalToCircle : TrivialGSpace G I →[G]
    (suspension (TrivialRep G 1)).obj (ofSpace PUnit.{u + 1} : GTopPair G).quotSpace :=
  ⟨fun t ↦ Smash.mk (lineCoord G t) (inclQuot PUnit.{u + 1} PUnit.unit), fun g t ↦ by
    refine Eq.trans ?_ (Smash.smul_mk g _ _).symm
    rw [trivialRep_smul, ← map_smul]
    rfl⟩

omit [Finite G] in
variable (G) in
/-- The circle `S¹ ∧ pt₊` is the interval with its end points identified. -/
theorem isCollapse_intervalToCircle : IsCollapse (intervalToCircle G) ({0, 1} : Set I)
    ((suspension (TrivialRep G 1)).obj (ofSpace PUnit.{u + 1} : GTopPair G).quotSpace).pt := by
  have := ((isCompactT2_quotSpace_ofSpace (G := G) PUnit.{u + 1}).suspension 1).t2Space
  have hne : inclQuot (G := G) PUnit.{u + 1} PUnit.unit ≠
      (ofSpace PUnit.{u + 1} : GTopPair G).quotSpace.pt := fun h ↦ Collapse.mk_eq_pt_iff.1 h
  refine isCollapse_of_compact ?_ ?_ ?_ ?_
  · exact Collapse.continuous_mk.comp (continuous_lineCoord.prodMk continuous_const)
  · intro z
    induction z using Smash.mk_induction with
    | h s x =>
      obtain ⟨t, rfl⟩ := (isCollapse_lineCoord G).isQuotientMap.surjective s
      obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ := (isClopenDecomposition_quotSpace (G := G)
        PUnit.{u + 1}).isCompl.codisjoint.top_le (Set.mem_univ x)
      · exact ⟨t, rfl⟩
      · exact ⟨(0 : I), (smash_mk_eq_pt_iff.2 (.inl lineCoord_zero)).trans
          (smash_mk_eq_pt_iff.2 (.inr rfl)).symm⟩
  · rintro t (rfl | rfl)
    exacts [smash_mk_eq_pt_iff.2 (.inl lineCoord_zero), smash_mk_eq_pt_iff.2 (.inl lineCoord_one)]
  · intro t t' h ht
    have h0 : t ≠ (0 : I) := fun h ↦ ht (.inl h)
    have h1 : t ≠ (1 : I) := fun h ↦ ht (.inr h)
    exact lineCoord_inj h0 h1 ((smash_mk_eq_iff (lineCoord_ne_infty h0 h1) hne).1 h).1

omit [Finite G] in
/-- **`K_G^{-1}(pt) = 0`.** -/
theorem subsingleton_degreeK_one_point :
    Subsingleton (degreeK 1 (ofSpace PUnit.{u + 1} : GTopPair G)) :=
  subsingleton_of_forall_eq 0 fun y ↦ Subtype.ext <|
    eq_zero_of_interval_collapse (isCollapse_intervalToCircle G) y.1 (baseMap _) continuous_const
      rfl y.2

/-! ### All degrees -/

/-- **`K_G^m(pt) = 0` for odd `m`.** -/
theorem subsingleton_integralK_point {m : ℤ} (hm : Odd m) :
    Subsingleton (integralK m (ofSpace PUnit.{u + 1} : GTopPair G)) := by
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨e, -⟩ := exists_mul_bott_zpow (G := G) (X := PUnit.{u + 1}) (2 * k + 1) k 1 (by ring)
  have : Subsingleton (integralK 1 (ofSpace PUnit.{u + 1} : GTopPair G)) :=
    subsingleton_degreeK_one_point
  exact e.toEquiv.subsingleton

/-- **`K_G^{-2k}(pt)` is a free `R(G)`-module with basis `b^k`**, `k ∈ ℤ`: there is an
isomorphism `R(G) ≅ K_G^{-2k}(pt)`, `r ↦ r · b^k`. -/
theorem exists_equiv_smul_bott_zpow (k : ℤ) :
    ∃ e : repRing ℂ G ≃ₗ[repRing ℂ G] integralK (-2 * k) (ofSpace PUnit.{u + 1} : GTopPair G),
      ∀ r, r • (gradedKBottUnit G PUnit.{u + 1} ^ k).val =
        of (GradedK (ofSpace PUnit.{u + 1} : GTopPair G)) (-2 * k) (e r) := by
  obtain ⟨e, he⟩ := exists_mul_bott_zpow (G := G) (X := PUnit.{u + 1}) 0 k (-2 * k) (by ring)
  refine ⟨(pointZeroEquiv G).trans e, fun r ↦ (Eq.symm ?_).trans (he (pointZeroEquiv G r))⟩
  have h1 : of (GradedK (ofSpace PUnit.{u + 1} : GTopPair G)) 0 (pointZeroEquiv G r) =
      r • (1 : ⨁ m, GradedK (ofSpace PUnit.{u + 1} : GTopPair G) m) :=
    (congrArg (of _ 0) (pointZeroEquiv_apply r)).trans
      (map_smul (lof (repRing ℂ G) ℤ (GradedK (ofSpace PUnit.{u + 1} : GTopPair G)) 0) r _)
  rw [h1, smul_mul_assoc, one_mul]

/-- Each element of `K_G^{-2k}(pt)` is `r · b^k` for a unique `r ∈ R(G)`. -/
theorem exists_unique_smul_bott_zpow (k : ℤ)
    (x : GradedK (ofSpace PUnit.{u + 1} : GTopPair G) (-2 * k)) :
    ∃! r : repRing ℂ G, r • (gradedKBottUnit G PUnit.{u + 1} ^ k).val = of _ (-2 * k) x := by
  obtain ⟨e, he⟩ := exists_equiv_smul_bott_zpow (G := G) k
  refine ⟨e.symm x, (he _).trans (congrArg (of _ _) (e.apply_symm_apply x)), fun r hr ↦ ?_⟩
  refine (e.eq_symm_apply).2 (of_injective (β := GradedK (ofSpace PUnit.{u + 1} : GTopPair G)) _ ?_)
  exact (he r).symm.trans hr

variable (G) in
/-- The homomorphism `R(G)[T, T⁻¹] → K_G^*(pt)` which maps `T` to the Bott class. -/
def pointLaurentHom : (repRing ℂ G)[T;T⁻¹] →ₐ[repRing ℂ G]
    ⨁ m, GradedK (ofSpace PUnit.{u + 1} : GTopPair G) m :=
  AddMonoidAlgebra.lift _ _ _
    ((Units.coeHom _).comp (zpowersHom _ (gradedKBottUnit G PUnit.{u + 1})))

theorem pointLaurentHom_single (k : ℤ) (r : repRing ℂ G) :
    pointLaurentHom G (.single k r) = r • (gradedKBottUnit G PUnit.{u + 1} ^ k).val :=
  AddMonoidAlgebra.lift_single _ _ _

theorem pointLaurentHom_T : pointLaurentHom G (.T 1) = gradedKBott G PUnit.{u + 1} := by
  refine (pointLaurentHom_single 1 1).trans ?_
  rw [one_smul, zpow_one, val_gradedKBottUnit]

variable (G) in
/-- The homomorphism `R(G)[T, T⁻¹] → K_G^*(pt)` is bijective. -/
theorem bijective_pointLaurentHom : Function.Bijective (pointLaurentHom G) := by
  choose e he using exists_equiv_smul_bott_zpow (G := G)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro p hp
    have key (k : ℤ) (p : (repRing ℂ G)[T;T⁻¹]) :
        pointLaurentHom G p (-2 * k) = e k (p.coeff k) := by
      induction p using AddMonoidAlgebra.induction_linear with
      | zero =>
        rw [map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, map_zero]
        rfl
      | add p q hp hq =>
        rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, ← hp, ← hq]
        rfl
      | single l r =>
        rw [pointLaurentHom_single, he, AddMonoidAlgebra.coeff_single]
        by_cases h : l = k
        · subst h
          rw [Finsupp.single_eq_same]
          exact of_eq_same (β := GradedK (ofSpace PUnit.{u + 1} : GTopPair G)) _ _
        · rw [Finsupp.single_eq_of_ne (Ne.symm h), map_zero]
          exact of_eq_of_ne (β := GradedK (ofSpace PUnit.{u + 1} : GTopPair G)) _ _ _ (by omega)
    refine AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ (e k).injective ((key k p).symm.trans ?_)
    rw [hp, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, map_zero]
    rfl
  · intro z
    induction z using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add z w hz hw =>
      obtain ⟨p, rfl⟩ := hz
      obtain ⟨q, rfl⟩ := hw
      exact ⟨p + q, map_add _ _ _⟩
    | of m x =>
      rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
      · obtain ⟨l, rfl⟩ : ∃ l, k = -l := ⟨-k, (neg_neg k).symm⟩
        obtain ⟨l', hl⟩ : ∃ l', 2 * -l = -2 * l' := ⟨l, by ring⟩
        generalize 2 * -l = m at x hl
        subst hl
        exact ⟨.single l' ((e l').symm x), (pointLaurentHom_single _ _).trans
          ((he _ _).trans (congrArg (of _ _) ((e l').apply_symm_apply x)))⟩
      · have : Subsingleton (GradedK (ofSpace PUnit.{u + 1} : GTopPair G) (2 * k + 1)) :=
          subsingleton_integralK_point ⟨k, rfl⟩
        exact ⟨0, by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩

variable (G) in
/-- **The ring `K_G^*(pt)` is the ring `R(G)[b, b⁻¹]` of Laurent polynomials** in the Bott class `b`
of degree `-2`. -/
def pointLaurentEquiv : (repRing ℂ G)[T;T⁻¹] ≃ₐ[repRing ℂ G]
    ⨁ m, GradedK (ofSpace PUnit.{u + 1} : GTopPair G) m :=
  .ofBijective (pointLaurentHom G) (bijective_pointLaurentHom G)

/-- The isomorphism maps `rT^k` to `r · b^k`, an element of degree `-2k`. -/
theorem pointLaurentEquiv_single (k : ℤ) (r : repRing ℂ G) :
    pointLaurentEquiv G (.single k r) = r • (gradedKBottUnit G PUnit.{u + 1} ^ k).val :=
  pointLaurentHom_single k r

end TopComb
