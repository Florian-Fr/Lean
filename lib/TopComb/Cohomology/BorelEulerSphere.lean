module

public import TopComb.Cohomology.BorelEulerReduced

/-!
# Restriction for a cohomology sphere with a nonempty fixed sphere

Both total Betti numbers are two, including the case of a cohomology zero-sphere. The equality
case of tom Dieck III.(4.16) gives total nonhomology to zero. Thus reduced Borel cohomology
in the top degree maps isomorphically both to the reduced ordinary top group and to the
reduced Borel group of the fixed set. We deduce III.(4.24) and obtain the Thom lift needed
for III.(4.25).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology

namespace TopComb.BorelEuler

open BorelCyclicDegrees
open Volovikov.Periodicity (Cg Fp BG)
open CyclicCohomologyRing (Coh)

variable (p : ℕ) [Fact p.Prime] (X : Type) [TopologicalSpace X] [MulAction (Cg p) X]

/-- The fixed space, with the induced action. -/
abbrev Fixed := ↥(fixedSetSubMulAction (Cg p) X)

/-- Inclusion of the fixed space. -/
abbrev inclusion : EquivariantMap (Cg p) (Fixed p X) X :=
  Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) X)

omit [TopologicalSpace X] in
lemma fixed_trivial : ∀ (g : Cg p) (x : Fixed p X), g • x = x :=
  fun g x => Subtype.ext ((mem_fixedSetSubMulAction _ _).mp x.property g)

/-- The standing hypotheses for nonempty fixed spheres. The finiteness and tautness
conditions are those of cyclic fixed point localization, III.(4.2). -/
structure SphereAction (n r : ℕ) : Prop where
  sphere : IsSphere p X n
  fixed : IsSphere p (Fixed p X) r
  taut : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) X)
  finiteType : ∃ t : Coh p 2, t ≠ 0 ∧
    IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
      (subMulActionCompl (fixedSetSubMulAction (Cg p) X))

lemma rank_reducedBorel (hX : (MulAction.fixedPoints (Cg p) X).Nonempty)
    (i : ℕ) [FiniteDimensional (ZMod p) (H p (Base p X) i)]
    (hd : Module.finrank (ZMod p) (H p (Base p X) i) = 2) :
    Module.finrank (ZMod p) (ReducedBorel p X i) = 1 := by
  have hi : Function.Injective (baseClass p X i) :=
    borelBaseCohomologyPullback_injective hX i
  have he := (LinearMap.range (baseClass p X i)).finrank_quotient_add_finrank
  rw [hd, LinearMap.finrank_range_of_inj hi, CyclicCohomologyRing.finrank_coh p] at he
  exact Nat.add_right_cancel he

variable [ContinuousConstSMul (Cg p) X] [T2Space X]

section SphereAction

variable {p X} {n r : ℕ} (h : SphereAction p X n r)

namespace SphereAction

include h

lemma le : r ≤ n := by
  obtain ⟨t, ht, hf⟩ := h.finiteType
  by_contra! hi
  have : Subsingleton (H p (TopCat.of (Fixed p X)) r) :=
    vanishing_fixed p X h.sphere.vanish ht h.taut hf r hi
  have he := h.fixed.2.1 (by omega)
  rw [Module.finrank_zero_of_subsingleton] at he
  omega

theorem betti_eq : bettiSum p (Fixed p X) n = bettiSum p X n := by
  rw [bettiSum_stable p (Fixed p X) h.fixed.vanish h.le, h.sphere.betti, h.fixed.betti]

theorem fiber_surjective (i : ℕ) : Function.Surjective (fiberRestriction p X i) := by
  obtain ⟨t, ht, hf⟩ := h.finiteType
  exact (betti_eq_iff_surjective p X ht h.sphere.vanish h.sphere.finite h.taut hf).mp h.betti_eq i

omit [T2Space X] in
lemma finiteBorel (i : ℕ) : FiniteDimensional (ZMod p) (H p (Base p X) i) :=
  (dimension_borel p X h.sphere.finite i).1

omit [T2Space X] in
lemma finiteFixedBorel (i : ℕ) : FiniteDimensional (ZMod p) (H p (Base p (Fixed p X)) i) :=
  (dimension_borel p (Fixed p X) h.fixed.finite i).1

lemma rankBorel : Module.finrank (ZMod p) (H p (Base p X) n) = 2 :=
  (dimension_borel_of_surjective p X h.sphere.finite h.fiber_surjective n).trans h.sphere.betti

omit [T2Space X] [ContinuousConstSMul (Cg p) X] in
lemma rankFixedBorel {i : ℕ} (hi : r ≤ i) :
    Module.finrank (ZMod p) (H p (Base p (Fixed p X)) i) = 2 :=
  (finrank_borelCohomology_trivial_zmod p (fixed_trivial p X) i
    (fun j _ => h.fixed.finite j)).trans
      ((bettiSum_stable p (Fixed p X) h.fixed.vanish hi).trans h.fixed.betti)

lemma rankReducedBorel : Module.finrank (ZMod p) (ReducedBorel p X n) = 1 := by
  have := h.finiteBorel n
  let x := h.fixed.nonempty.some
  exact rank_reducedBorel p X ⟨x.val, x.property⟩ n h.rankBorel

omit [T2Space X] in
lemma rankFixedReducedBorel {i : ℕ} (hi : r ≤ i) :
    Module.finrank (ZMod p) (ReducedBorel p (Fixed p X) i) = 1 := by
  have := h.finiteFixedBorel i
  let x := h.fixed.nonempty.some
  exact rank_reducedBorel p (Fixed p X) ⟨x, fun g => fixed_trivial p X g x⟩ i (h.rankFixedBorel hi)

theorem reducedFiber_bijective : Function.Bijective (reducedFiber p X n) := by
  have := h.finiteBorel n
  have := h.sphere.finite n
  have hs : Function.Surjective (reducedFiber p X n) := by
    intro x
    obtain ⟨y, rfl⟩ := (constants p X n).mkQ_surjective x
    obtain ⟨z, rfl⟩ := h.fiber_surjective n y
    exact ⟨reduceB p X n z, rfl⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (h.rankReducedBorel.trans h.sphere.rank_reduced.symm)).mpr hs, hs⟩

/-- In top degree the surjectivity of (4.9) already gives bijectivity, by the equal ranks. -/
theorem restriction_bijective :
    Function.Bijective (borelPull p (inclusion p X) n) := by
  have := h.finiteBorel n
  have := h.finiteFixedBorel n
  obtain ⟨t, ht, hf⟩ := h.finiteType
  have hs : Function.Surjective (borelPull p (inclusion p X) n) :=
    (high_degree_fixed p X h.sphere.vanish ht h.taut hf n).2 le_rfl
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (h.rankBorel.trans (h.rankFixedBorel h.le).symm)).mpr hs, hs⟩

theorem reducedRestriction_bijective :
    Function.Bijective (reducedBorelPull p (inclusion p X) n) := by
  have := h.finiteBorel n
  have := h.finiteFixedBorel n
  have hs : Function.Surjective (reducedBorelPull p (inclusion p X) n) := by
    intro x
    obtain ⟨y, rfl⟩ := (LinearMap.range (baseClass p (Fixed p X) n)).mkQ_surjective x
    obtain ⟨z, rfl⟩ := h.restriction_bijective.2 y
    exact ⟨reduceB p X n z, rfl⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (h.rankReducedBorel.trans (h.rankFixedReducedBorel h.le).symm)).mpr hs, hs⟩

/-- The Thom lift of an ordinary orientation, uniquely defined modulo classes from the base.
In the cone-pair convention it corresponds to a class of degree `n+1`. -/
def thom (h : SphereAction p X n r) : Reduced p X n ≃ₗ[ZMod p] ReducedBorel p X n :=
  (LinearEquiv.ofBijective _ h.reducedFiber_bijective).symm

theorem thom_spec (x : Reduced p X n) : reducedFiber p X n (h.thom x) = x :=
  (LinearEquiv.ofBijective _ h.reducedFiber_bijective).apply_symm_apply x

end SphereAction

end SphereAction

open CartesianMonoidalCategory

omit [T2Space X] [ContinuousConstSMul (Cg p) X] in
lemma fiber_fromFiber (hX : ∀ (g : Cg p) (x : X), g • x = x) (i : ℕ)
    (u : H p (TopCat.of X) i) :
    fiberRestriction p X i (fromFiber p hX i u) = u := by
  let f := (borelTrivialIso hX).hom ≫ snd (BG p) (TopCat.of X)
  have e : TopCat.ofHom (borelFiberIncl (Cg p) X) ≫ f = 𝟙 _ := by
    refine TopCat.ext fun x => ?_
    change (borelTrivialHomeomorph hX (borelFiberIncl (Cg p) X x)).2 = x
    rw [borelFiberIncl_apply, borelTrivialHomeomorph_mk]
  change TopCat.singularCohomologyMap (TopCat.ofHom (borelFiberIncl (Cg p) X)) i
    (TopCat.singularCohomologyMap f i u) = _
  rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, e,
    TopCat.singularCohomologyMap_id]
  rfl

variable {p X} {n r : ℕ}

/-- **tom Dieck III.(4.24)**, including cohomology zero-spheres. If the dimensions agree,
the inclusion of the fixed sphere induces an isomorphism on ordinary cohomology. -/
theorem SphereAction.bijective_inclusion (h : SphereAction p X n n) (i : ℕ) :
    Function.Bijective (ordinaryPull p (inclusion p X) i) := by
  have := h.sphere.finite i
  have := h.fixed.finite i
  have hd : Module.finrank (ZMod p) (H p (TopCat.of X) i) =
      Module.finrank (ZMod p) (H p (TopCat.of (Fixed p X)) i) := by
    by_cases hi : i = 0
    · subst i
      exact h.sphere.1.trans h.fixed.1.symm
    by_cases hin : i = n
    · subst i
      exact (h.sphere.2.1 (by omega)).trans (h.fixed.2.1 (by omega)).symm
    have := h.sphere.2.2 i (by omega) hin
    have := h.fixed.2.2 i (by omega) hin
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]
  suffices hs : Function.Surjective (ordinaryPull p (inclusion p X) i) from
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs, hs⟩
  intro u
  by_cases hin : i = n
  · subst i
    obtain ⟨z, hz⟩ := h.restriction_bijective.2 (fromFiber p (fixed_trivial p X) n u)
    exact ⟨fiberRestriction p X n z, by
      rw [← fiber_borelPull, hz, fiber_fromFiber]⟩
  by_cases hi : i = 0
  · subst i
    have hu : unitClass p (Fixed p X) ≠ 0 := Volovikov.singularCohomologyZeroOne_ne_zero
      (F := ZMod p) (X := TopCat.of (Fixed p X)) h.fixed.nonempty.some
    have hr : Module.finrank (ZMod p) (H p (TopCat.of (Fixed p X)) 0) = 1 :=
      h.fixed.1.trans (ite_eq_right (by omega))
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' _ hu).mp hr u
    exact ⟨c • unitClass p X, by rw [map_smul, ordinaryPull_unit]⟩
  exact ⟨0, (h.fixed.2.2 i (by omega) hin).elim _ _⟩

/-- The defining property of the Thom lift makes it natural for equivariant maps
of cohomology spheres of the same dimension. -/
theorem thom_natural {Y : Type} [TopologicalSpace Y] [MulAction (Cg p) Y]
    [ContinuousConstSMul (Cg p) Y] [T2Space Y] {r' : ℕ}
    (hX : SphereAction p X n r) (hY : SphereAction p Y n r')
    (f : EquivariantMap (Cg p) X Y) (y : Reduced p Y n) :
    reducedBorelPull p f n (hY.thom y) = hX.thom (reducedPull p f n y) := by
  apply hX.reducedFiber_bijective.1
  rw [reducedFiber_natural, hY.thom_spec, hX.thom_spec]

end TopComb.BorelEuler
