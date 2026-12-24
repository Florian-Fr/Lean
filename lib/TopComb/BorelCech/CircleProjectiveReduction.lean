module

public import TopComb.BorelCech.CircleProjectiveRing
public import TopComb.BorelCech.FiniteGroups

/-!
# From the equivariant cohomology of the circle to the cyclic subgroups

Let `G` be a finite group and `X` a paracompact Hausdorff `G`-space. The comparison of the Borel
construction with the cohomology of invariant coverings is an isomorphism of rings
(`BorelCech.comparisonRingEquiv`). Followed by the reduction modulo a prime `p` it gives the ring
homomorphism `BorelCech.toBorelRing`, from the ring `Ȟ_G^*(X; ℤ)` of the Borel construction to
`Ȟ_G^*(X; ℤ_p)`. For a circle action the restriction to the subgroup `C_p ⊂ S¹` gives
`BorelCech.circleToBorel : Ȟ_{S¹}^*(X; ℤ) → Ȟ_{C_p}^*(X; ℤ_p)`, a natural homomorphism of rings that
covers the reduction `Ȟ^*(X; ℤ) → Ȟ^*(X; ℤ_p)` of the fibre. This is the homomorphism used in the
proof of Proposition VII.5.3 of Bredon, *Introduction to Compact Transformation Groups*, p. 395.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.CechBorel TopComb.JoinStages
  DirectSum

namespace TopComb.BorelCech

/-- The reduction modulo `q` of the cohomology rings is natural. -/
theorem reduceRingHom_cohomologyRingMap (q : ℕ) [Fact q.Prime] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) (y : Cech.CohomologyRing ℤ Y) :
    reduceRingHom q X (Cech.cohomologyRingMap hf y) =
      Cech.cohomologyRingMap hf (reduceRingHom q Y y) := by
  refine DFinsupp.ext fun n => ?_
  rw [reduceRingHom_apply, Cech.cohomologyRingMap_apply, Cech.cohomologyRingMap_apply,
    reduceRingHom_apply]
  exact reduceHom_groupMap q hf n (y n)

section Comparison

variable (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [Finite G] (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [T2Space X]
  [ParacompactSpace X]

/-- The comparison in the degree `n`, with values in the cohomology of the space `EG ×_G X`. -/
def comparisonEquiv (n : ℕ) : BorelGroup p G X n ≃ₗ[ZMod p]
    Cech.CohomologyGroup (ZMod p) (AssocSpace G (MilnorJoin G) X) n :=
  (comparison isClosed_empty invariant_empty (Smith.fieldCoeff.{0, 0} (ZMod p)) n).trans
    (groupEquiv G X (ZMod p) n)

/-- The comparison on classes of degree `n`, with values in the cohomology ring. -/
def comparisonRingAux (n : ℕ) : BorelGroup p G X n →ₗ[ZMod p] EquivariantRing (ZMod p) G X :=
  DirectSum.lof (ZMod p) ℕ (Cech.CohomologyGroup (ZMod p) _) n ∘ₗ
    (comparisonEquiv p G X n).toLinearMap

/-- **The comparison of the cohomology rings** as a homomorphism of algebras. -/
def comparisonRingHom : BorelRing p G X →ₐ[ZMod p] EquivariantRing (ZMod p) G X :=
  DirectSum.toAlgebra (ZMod p) (BorelGroup p G X)
    (comparisonRingAux p G X)
    (congrArg (of (Cech.CohomologyGroup (ZMod p) _) 0)
      ((congrArg (groupEquiv G X (ZMod p) 0) (comparison_eq_one borelOne fun y =>
        borelCup_one_left (zero_add 0) y)).trans groupEquiv_one))
    fun {a b} x y => (congrArg (of (Cech.CohomologyGroup (ZMod p) _) (a + b))
      ((congrArg (groupEquiv G X (ZMod p) (a + b)) (comparison_cup (hA := isClosed_empty)
        (hG := invariant_empty) isClosed_empty invariant_empty isClosed_empty invariant_empty
          (Smith.smulPairing (ZMod p) _) (empty_subset (∅ ∪ ∅)) rfl x y)).trans
            (groupEquiv_cup rfl _ _))).trans (Cech.of_mul_of_eq rfl _ _).symm

variable {p G X}

/-- The comparison on a class of degree `n`. -/
theorem comparisonRingHom_of (n : ℕ) (x : BorelGroup p G X n) :
    comparisonRingHom p G X (of (BorelGroup p G X) n x) =
      of (Cech.CohomologyGroup (ZMod p) _) n (comparisonEquiv p G X n x) :=
  DirectSum.toModule_lof (ZMod p) n x

/-- The components of the image under the comparison. -/
theorem comparisonRingHom_apply (x : BorelRing p G X) (n : ℕ) :
    comparisonRingHom p G X x n = comparisonEquiv p G X n (x n) := by
  classical
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | of m a =>
    rw [comparisonRingHom_of]
    by_cases h : n = m
    · subst h
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ h, DirectSum.of_eq_of_ne _ _ _ h, map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hx, hy]

theorem bijective_comparisonRingHom : Function.Bijective (comparisonRingHom p G X) := by
  constructor
  · intro x y h
    refine DFinsupp.ext fun n => (comparisonEquiv p G X n).injective ?_
    rw [← comparisonRingHom_apply, ← comparisonRingHom_apply, h]
  · intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | of n a => exact ⟨of _ n ((comparisonEquiv p G X n).symm a), by
        rw [comparisonRingHom_of, LinearEquiv.apply_symm_apply]⟩
    | add x y hx hy =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      exact ⟨x' + y', map_add _ _ _⟩

variable (p G X) in
/-- **The comparison isomorphism of rings**: for a finite group the equivariant cohomology rings of
invariant coverings and of the Borel construction agree. -/
def comparisonRingEquiv : BorelRing p G X ≃ₐ[ZMod p] EquivariantRing (ZMod p) G X :=
  AlgEquiv.ofBijective (comparisonRingHom p G X) bijective_comparisonRingHom

/-- The comparison is compatible with the restrictions to the fibre. -/
theorem fibreRestriction_comparisonRingHom (x : BorelRing p G X) :
    fibreRestriction (ZMod p) G X (comparisonRingHom p G X x) = fibreRingMap p G X x := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of n x =>
    rw [comparisonRingHom_of, fibreRingMap_of]
    exact (fibreRestriction_of _).trans (congrArg _ (fibreMap_comparison isClosed_empty
      invariant_empty x))
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

variable {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y] [T2Space Y]
  [ParacompactSpace Y]

/-- The comparison is natural for equivariant maps. -/
theorem equivariantRingMap_comparisonRingHom (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (y : BorelRing p G Y) :
    equivariantRingMap (ZMod p) (ContinuousMonoidHom.id G) f hf (comparisonRingHom p G Y y) =
      comparisonRingHom p G X (borelRingMap f.continuous hf y) := by
  induction y using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of n y =>
    rw [comparisonRingHom_of, borelRingMap_of, comparisonRingHom_of]
    refine (equivariantRingMap_of _ f hf _).trans (congrArg _ (congrArg _ ?_))
    exact (comparison_naturality isClosed_empty invariant_empty isClosed_empty invariant_empty
      (ContinuousMonoidHom.id G) f hf (empty_subset _) y).symm
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

variable (p G X) in
/-- **The reduction modulo** `p` `Ȟ_G^*(X; ℤ) → Ȟ_G^*(X; ℤ_p)`, from the ring of the Borel
construction to the ring of invariant coverings, for a finite group `G`. -/
def toBorelRing : EquivariantRing ℤ G X →+* BorelRing p G X :=
  ((comparisonRingEquiv p G X).symm : EquivariantRing (ZMod p) G X →+* BorelRing p G X).comp
    (reduceRingHom p _)

theorem comparisonRingHom_toBorelRing (x : EquivariantRing ℤ G X) :
    comparisonRingHom p G X (toBorelRing p G X x) = reduceRingHom p _ x :=
  (comparisonRingEquiv p G X).apply_symm_apply _

/-- The reduction preserves degrees. -/
theorem exists_toBorelRing_of {n : ℕ} (x : Cech.CohomologyGroup ℤ (AssocSpace G _ X) n) :
    ∃ y, toBorelRing p G X (of (Cech.CohomologyGroup ℤ _) n x) = of (BorelGroup p G X) n y := by
  refine ⟨(comparisonEquiv p G X n).symm (reduceHom p ∅ n x), ?_⟩
  refine bijective_comparisonRingHom.1 ?_
  rw [comparisonRingHom_toBorelRing, comparisonRingHom_of, LinearEquiv.apply_symm_apply,
    reduceRingHom_of]

/-- The reduction covers the reduction of the fibre. -/
theorem fibreRingMap_toBorelRing (x : EquivariantRing ℤ G X) :
    fibreRingMap p G X (toBorelRing p G X x) = reduceRingHom p X (fibreRestriction ℤ G X x) := by
  rw [← fibreRestriction_comparisonRingHom, comparisonRingHom_toBorelRing]
  exact (reduceRingHom_cohomologyRingMap p _ x).symm

/-- The reduction is natural for equivariant maps. -/
theorem toBorelRing_equivariantRingMap (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (y : EquivariantRing ℤ G Y) :
    toBorelRing p G X (equivariantRingMap ℤ (ContinuousMonoidHom.id G) f hf y) =
      borelRingMap f.continuous hf (toBorelRing p G Y y) := by
  refine bijective_comparisonRingHom.1 ?_
  rw [comparisonRingHom_toBorelRing, ← equivariantRingMap_comparisonRingHom,
    comparisonRingHom_toBorelRing]
  exact reduceRingHom_cohomologyRingMap p _ y

end Comparison

/-! ### Circle actions -/

section Circle

instance finite_circleRoots_of_neZero (m : ℕ) [NeZero m] : Finite (Cech.circleRoots m) :=
  finite_circleRoots (Nat.pos_of_neZero m)

/-- The inclusion of a subgroup as a continuous homomorphism. -/
def subgroupHom {G : Type} [Group G] [TopologicalSpace G] (S : Subgroup G) : S →ₜ* G :=
  ⟨S.subtype, continuous_subtype_val⟩

variable (p : ℕ) [Fact p.Prime] (X : Type) [TopologicalSpace X] [MulAction Circle X]
  [ContinuousConstSMul Circle X] [T2Space X] [ParacompactSpace X]

/-- **The restriction of a circle action to the subgroup** `C_p` with reduction modulo `p`:
the homomorphism of rings `Ȟ_{S¹}^*(X; ℤ) → Ȟ_{C_p}^*(X; ℤ_p)`. -/
def circleToBorel : EquivariantRing ℤ Circle X →+* BorelRing p (Cech.circleRoots p) X :=
  (toBorelRing p (Cech.circleRoots p) X).comp
    (equivariantRingMap ℤ (subgroupHom (Cech.circleRoots p)) (ContinuousMap.id X) fun _ _ => rfl :
      EquivariantRing ℤ Circle X →+* EquivariantRing ℤ (Cech.circleRoots p) X)

variable {X}

/-- The restriction to `C_p` preserves degrees. -/
theorem exists_circleToBorel_of {n : ℕ}
    (x : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) X) n) :
    ∃ y, circleToBorel p X (of (Cech.CohomologyGroup ℤ _) n x) =
      of (BorelGroup p (Cech.circleRoots p) X) n y := by
  obtain ⟨y, hy⟩ := exists_toBorelRing_of (p := p) (G := Cech.circleRoots p) (groupMap (R := ℤ)
    (assocHom (subgroupHom (Cech.circleRoots p)) (ContinuousMap.id X) fun _ _ => rfl).continuous
      n x)
  exact ⟨y, (congrArg _ (Cech.cohomologyRingMap_of _ n x)).trans hy⟩

/-- The restriction to `C_p` covers the reduction of the fibre. -/
theorem fibreRingMap_circleToBorel (x : EquivariantRing ℤ Circle X) :
    fibreRingMap p (Cech.circleRoots p) X (circleToBorel p X x) =
      reduceRingHom p X (fibreRestriction ℤ Circle X x) := by
  refine (fibreRingMap_toBorelRing _).trans (congrArg _ ?_)
  refine (fibreRestriction_equivariantRingMap ℤ _ _ _ x).trans ?_
  exact cohomologyRingMap_eq_self _ (fun _ => rfl) _

variable {Y : Type} [TopologicalSpace Y] [MulAction Circle Y] [ContinuousConstSMul Circle Y]
  [T2Space Y] [ParacompactSpace Y]

/-- The restriction to `C_p` is natural. -/
theorem circleToBorel_equivariantRingMap (f : C(X, Y))
    (hf : ∀ (g : Circle) x, f (g • x) = g • f x) (y : EquivariantRing ℤ Circle Y) :
    circleToBorel p X (equivariantRingMap ℤ (ContinuousMonoidHom.id Circle) f hf y) =
      borelRingMap f.continuous (fun (g : Cech.circleRoots p) x => hf g x)
          (circleToBorel p Y y) := by
  refine Eq.trans ?_ (toBorelRing_equivariantRingMap f (fun (g : Cech.circleRoots p) x => hf g x) _)
  refine congrArg (toBorelRing p (Cech.circleRoots p) X) ?_
  exact (equivariantRingMap_comp ℤ (χ := subgroupHom (Cech.circleRoots p)) (l := f) _ _
    (fun g x => hf g x) (fun _ => rfl) (fun _ => rfl) y).trans
      (equivariantRingMap_comp ℤ _ _ _ (fun _ => rfl) (fun _ => rfl) y).symm

end Circle

end TopComb.BorelCech
