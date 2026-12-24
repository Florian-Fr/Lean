module

public import TopComb.AcyclicCat.QuotientBooleanLattice
public import TopComb.AcyclicCat.QuotientRegular
public import TopComb.AcyclicCat.QuotientSmallPosets
public import TopComb.Connectivity.IJoin
public import TopComb.Covering.JoinSphereHomeomorph
public import TopComb.Hocolim.NerveDiagramBase
public import TopComb.Index.Antipodal

/-!
# The antipodal action on the ordinal sum of antichains with two elements

Let `P` be the ordinal sum of `n + 1` copies of the antichain with two elements. The group with two
elements acts on `P` by interchanging the two elements in every level.

* `TopComb.AcyclicCat.levelsNerveHomeomorph`: the realization of the order complex of `P` is
  homeomorphic to the sphere of dimension `n`;
* `TopComb.AcyclicCat.levelsNerveHomeomorph_swap`: under this homeomorphism the nontrivial group
  element acts as the antipodal map;
* `TopComb.AcyclicCat.levelsQuotientHomeomorph`: the realization of the quotient of the order
  complex is homeomorphic to the real projective space of dimension `n`.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Example 14.6.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Simplicial Convexity Topology SSet
open AbstractSimplicialComplex TauCeti.SetLike TauCeti.AbstractSimplicialComplex

namespace TopComb

universe u

open GluingData

/-- The coordinates of the image of a point under the map of realizations that is given by an
automorphism of a poset. -/
theorem posetNerveRealizationHomeomorph_map {P : Type u} [PartialOrder P] (f : P ≃o P)
    (z : SSet.toTop.obj (nerve P)) :
    (posetNerveRealizationHomeomorph P (SSet.toTop.map (nerveMap f.monotone.functor) z)).1 =
      (posetNerveRealizationHomeomorph P z).1.mapDomain f := by
  obtain ⟨n, y, t, -, rfl⟩ := exists_toTopObjMk_nonDegenerate z
  have hy : StrictMono y.1.obj := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).1 y.2
  let y' : (nerve P) _⦋n⦌ := (nerveMap f.monotone.functor).app _ y.1
  have hy' : y' ∈ (nerve P).nonDegenerate n :=
    (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).2 (f.strictMono.comp hy)
  refine (congrArg (fun w => (posetNerveRealizationHomeomorph P w).1)
    (SSet.toTop_map_toTopObjMk _ y.1 t)).trans ?_
  refine (posetNerveRealizationHomeomorph_point (ofNonDegenerate y' hy') t).trans ?_
  refine Eq.trans ?_ (congrArg (Finsupp.mapDomain f)
    (posetNerveRealizationHomeomorph_point (ofNonDegenerate y.1 y.2) t)).symm
  exact Finsupp.mapDomain_comp (v := t.weights) (f := y.1.obj) (g := f)

namespace AcyclicCat

variable {n : ℕ}

/-- The elements of the ordinal sum of `n` copies of the antichain with two elements, as the
vertices of the cross-polytope. -/
def levelVertexEquiv (n : ℕ) : TwoPointLevels n ≃ JoinSphere.Vert 2 n where
  toFun x := ⟨x.val.1, if x.val.2 then 1 else 0⟩
  invFun v := .of (v.1, decide (v.2 = 1))
  left_inv := by
    rintro ⟨i, b⟩
    cases b <;> rfl
  right_inv := by
    rintro ⟨i, t⟩
    have ht : ∀ t : ZMod 2, (if decide (t = 1) then (1 : ZMod 2) else 0) = t := by decide
    exact Sigma.ext rfl (heq_of_eq (ht t))

/-- The chains of the ordinal sum are the simplices of the boundary of the cross-polytope. -/
theorem map_orderComplex_twoPointLevels (n : ℕ) :
    (orderComplex (TwoPointLevels (n + 1))).toPreAbstractSimplicialComplex.map
        (levelVertexEquiv (n + 1)).toEmbedding =
      (JoinSphere.joinSphereCx 2 (n + 1) n).toPreAbstractSimplicialComplex := by
  have hz : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  refine SetLike.ext fun s => (mem_map_equiv_iff _ _).trans ?_
  refine mem_orderComplex_iff.trans (Iff.trans ?_ JoinSphere.mem_joinSphereCx.symm)
  rw [Finset.map_nonempty]
  refine and_congr_right fun _ => ?_
  have hmem (i : Fin (n + 1)) (b : Bool) : (LevelPoset.of (i, b) : TwoPointLevels (n + 1)) ∈
      s.map (levelVertexEquiv (n + 1)).symm.toEmbedding ↔
        (⟨i, if b then 1 else 0⟩ : JoinSphere.Vert 2 (n + 1)) ∈ s := by
    rw [Finset.mem_map_equiv, Equiv.symm_symm]
    rfl
  constructor
  · intro h
    have h₁ : ∀ j, ∃ t, (⟨j, t⟩ : JoinSphere.Vert 2 (n + 1)) ∉ s := by
      intro j
      by_contra! hj
      have h₂ := (hmem j false).2 (hj 0)
      have h₃ := (hmem j true).2 (hj 1)
      rcases h h₂ h₃ (by simp) with h₄ | h₄
      · exact lt_irrefl j (LevelPoset.lt_iff.1 (lt_of_le_of_ne h₄ (by simp)))
      · exact lt_irrefl j (LevelPoset.lt_iff.1 (lt_of_le_of_ne h₄ (by simp)))
    refine ⟨h₁, ?_⟩
    have := JoinSphere.card_le_of_forall_exists_not_mem (p := 2) h₁
    omega
  · rintro ⟨h, -⟩ ⟨i, b⟩ hx ⟨j, c⟩ hy hne
    have hx' := (hmem i b).1 hx
    have hy' := (hmem j c).1 hy
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact Or.inl (LevelPoset.lt_iff.2 hij).le
    · obtain ⟨t, ht⟩ := h i
      rcases hz t with rfl | rfl <;> cases b <;> cases c <;> simp_all
    · exact Or.inr (LevelPoset.lt_iff.2 hij).le

/-- The homeomorphism between the realization of the order complex of the ordinal sum and the
boundary of the cross-polytope. -/
def levelsCrosspolytopeHomeomorph (n : ℕ) :
    SSet.toTop.obj (nerve (TwoPointLevels (n + 1))) ≃ₜ
      (JoinSphere.joinSphereCx 2 (n + 1) n).Realization :=
  (posetNerveRealizationHomeomorph _).trans
    (realizationHomeomorphOfEquiv (levelVertexEquiv (n + 1)) (map_orderComplex_twoPointLevels n))

/-- The coordinates of the image of a point in the realization of the boundary of the
cross-polytope. -/
theorem levelsCrosspolytopeHomeomorph_val
    (z : SSet.toTop.obj (nerve (TwoPointLevels (n + 1)))) :
    (levelsCrosspolytopeHomeomorph n z).1 =
      (posetNerveRealizationHomeomorph _ z).1.mapDomain (levelVertexEquiv (n + 1)) :=
  PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val _ _ _ rfl le_rfl _

/-- **The realization of the order complex of the ordinal sum of `n + 1` copies of the antichain
with two elements is the sphere of dimension `n`.** -/
def levelsNerveHomeomorph (n : ℕ) :
    SSet.toTop.obj (nerve (TwoPointLevels (n + 1))) ≃ₜ Examples.Sphere n :=
  (levelsCrosspolytopeHomeomorph n).trans (JoinSphere.realizationHomeomorphSphere n)

/-- The nontrivial element of the group with two elements. -/
abbrev boolSwap : Equiv.Perm Bool := Equiv.swap false true

/-- **The action on the sphere is antipodal**: the nontrivial group element, which interchanges the
two elements in every level, acts as the antipodal map. -/
theorem levelsNerveHomeomorph_swap (z : SSet.toTop.obj (nerve (TwoPointLevels (n + 1)))) :
    levelsNerveHomeomorph n
        (SSet.toTop.map (nerveAction (diagonalAction (n + 1)) boolSwap).asHom z) =
      -levelsNerveHomeomorph n z := by
  let := (JoinSphere.joinSphereCx 2 (n + 1) n).realizationMulAction (JoinSphere.Cyc 2)
  have h : levelsCrosspolytopeHomeomorph n
      (SSet.toTop.map (nerveAction (diagonalAction (n + 1)) boolSwap).asHom z) =
        Multiplicative.ofAdd (1 : ZMod 2) • levelsCrosspolytopeHomeomorph n z := by
    refine Subtype.ext ?_
    refine Eq.trans ?_ (realizationMulAction_smul_val _ _ _).symm
    rw [levelsCrosspolytopeHomeomorph_val, levelsCrosspolytopeHomeomorph_val]
    refine (congrArg (Finsupp.mapDomain _) (posetNerveRealizationHomeomorph_map
      (levelSwap (n + 1) fun _ => boolSwap) z)).trans ?_
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    refine congrArg (Finsupp.mapDomain · _) (funext ?_)
    rintro ⟨i, b⟩
    have hb : ∀ b : Bool, (if boolSwap b then (1 : ZMod 2) else 0) = 1 + if b then 1 else 0 := by
      decide
    exact Sigma.ext rfl (heq_of_eq (hb b))
  refine (congrArg (JoinSphere.realizationHomeomorphSphere n) h).trans ?_
  exact JoinSphere.realizationHomeomorphSphere_smul _

/-- **The quotient of the order complex by the antipodal action is the real projective space.** The
homeomorphism maps the orbit of `z` to the class of the point of the sphere that corresponds to
`z`. -/
theorem exists_levelsOrbitHomeomorph (n : ℕ) :
    ∃ e : RealizationOrbits (nerveAction (diagonalAction (n + 1))) ≃ₜ TauCeti.RealProjectiveSpace n,
      ∀ z, e (Quotient.mk _ z) = TauCeti.RealProjectiveSpace.mk n (levelsNerveHomeomorph n z) := by
  have : CompactSpace (SSet.toTop.obj (nerve (TwoPointLevels (n + 1)))) :=
    (levelsNerveHomeomorph n).symm.compactSpace
  have hcases : ∀ g : Equiv.Perm Bool, g = 1 ∨ g = boolSwap := by decide
  have hone (z : SSet.toTop.obj (nerve (TwoPointLevels (n + 1)))) :
      (realizationAction (nerveAction (diagonalAction (n + 1))) 1).asHom z = z := by
    rw [map_one]
    rfl
  let f (z : SSet.toTop.obj (nerve (TwoPointLevels (n + 1)))) : TauCeti.RealProjectiveSpace n :=
    TauCeti.RealProjectiveSpace.mk n (levelsNerveHomeomorph n z)
  have hf : Continuous f := (TauCeti.RealProjectiveSpace.isCoveringMap_mk n).continuous.comp
    (levelsNerveHomeomorph n).continuous
  let F : RealizationOrbits (nerveAction (diagonalAction (n + 1))) →
      TauCeti.RealProjectiveSpace n := Quotient.lift f (by
    rintro _ z ⟨g, rfl⟩
    rcases hcases g with rfl | rfl
    · rw [hone]
    · exact (congrArg _ (levelsNerveHomeomorph_swap z)).trans
        (TauCeti.RealProjectiveSpace.mk_neg n _))
  have hF : Continuous F := hf.quotient_lift _
  have hb : Function.Bijective F := by
    constructor
    · intro a b hab
      obtain ⟨z, rfl⟩ := Quotient.exists_rep a
      obtain ⟨w, rfl⟩ := Quotient.exists_rep b
      rcases (TauCeti.RealProjectiveSpace.mk_eq_mk_iff n _ _).1 hab with h | h
      · exact congrArg _ ((levelsNerveHomeomorph n).injective h)
      · refine Quotient.sound ⟨boolSwap, (levelsNerveHomeomorph n).injective ?_⟩
        exact (levelsNerveHomeomorph_swap w).trans h.symm
    · intro p
      obtain ⟨x, rfl⟩ := TauCeti.RealProjectiveSpace.mk_surjective n p
      obtain ⟨z, rfl⟩ := (levelsNerveHomeomorph n).surjective x
      exact ⟨Quotient.mk _ z, rfl⟩
  exact ⟨hF.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hb), fun _ => rfl⟩

/-- The realization of the quotient of the order complex by the antipodal action is homeomorphic to
the real projective space. -/
def levelsQuotientHomeomorph (n : ℕ) :
    SSet.toTop.obj (orbitSSet (nerveAction (diagonalAction (n + 1)))) ≃ₜ
      TauCeti.RealProjectiveSpace n :=
  (orbitsRealizationHomeomorph _).symm.trans (exists_levelsOrbitHomeomorph n).choose

/-- The homeomorphism maps the image of `z` in the quotient to the class of the point of the sphere
that corresponds to `z`. -/
theorem levelsQuotientHomeomorph_mk (z : SSet.toTop.obj (nerve (TwoPointLevels (n + 1)))) :
    levelsQuotientHomeomorph n (SSet.toTop.map (Y := orbitSSet _)
      (orbitsπ (nerveAction (diagonalAction (n + 1)))) z) =
        TauCeti.RealProjectiveSpace.mk n (levelsNerveHomeomorph n z) := by
  refine Eq.trans ?_ ((exists_levelsOrbitHomeomorph n).choose_spec z)
  refine congrArg (exists_levelsOrbitHomeomorph n).choose ?_
  exact ((orbitsRealizationHomeomorph _).symm_apply_eq).2 (orbitsRealizationHomeomorph_mk _ z).symm

end AcyclicCat

end TopComb
