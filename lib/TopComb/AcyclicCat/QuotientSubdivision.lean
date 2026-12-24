module

public import TopComb.AcyclicCat.QuotientConditions
public import TopComb.Trisp.NerveLink

/-!
# Quotients of barycentric subdivisions

Let a group `G` act on a simplicial set `X`. Then `G` acts by order automorphisms on the poset `X.N`
of the nondegenerate simplices of `X` (`TopComb.AcyclicCat.simplexPosetAction`). For the nerve of an
acyclic category `C` this is the action on the barycentric subdivision `Bd C`
(`TopComb.AcyclicCat.bdAction`).

## Main statements

* `TopComb.AcyclicCat.strongConditionSt_simplexPosetAction`: the action on `X.N` satisfies the
  strong Condition (St), for the arrows `x ⟶ y` with `x ≤ y`. Hence the canonical map
  `Δ(X.N)/G ⟶ Δ((X.N)/G)` is an isomorphism (`conditionC2_simplexPosetAction`).
* `TopComb.AcyclicCat.conditionSRP_simplexPosetAction`: let `X` be nonsingular, for example the
  nerve of an acyclic category. If every group element `g` fixes the common vertices of `g x` and
  `x` for all simplices `x`, then two faces of a simplex that lie in the same orbit are equal. Hence
  `(X.N)/G` is a partially ordered set.
* `TopComb.AcyclicCat.conditionSRP_bdAction`: the condition on common vertices holds for `Bd C` if
  the orbits of the objects of `C` are antichains, for example if `C` or `G` is finite.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Proposition 14.22.
-/

@[expose] public section

open CategoryTheory Opposite SSet

open scoped Simplicial

universe w v u

namespace TopComb.AcyclicCat

variable {G : Type w} [Group G]

/-! ### The strong Condition (St) for partially ordered sets -/

section Poset

variable {P : Type u} [PartialOrder P] {φ : G →* (P ≃o P)}

/-- For an action on a partially ordered set, with arrows `x ⟶ y` for `x ≤ y`, the strong Condition
(St) says that an element that fixes `y` also fixes all `x ≤ y`. -/
theorem strongConditionSt_orderAction_iff : StrongConditionSt (orderAction φ) ↔
    ∀ (g : G) ⦃x y : P⦄, x ≤ y → φ g y = y → φ g x = x := by
  rw [strongConditionSt_iff]
  constructor
  · intro h g x y hxy hy
    have h₁ := h (Arrow.mk (homOfLE hxy)) (mem_arrowStabilizer_id_iff.2 hy)
    exact congrArg (fun a : Arrow P => a.left) (mem_arrowStabilizer_iff.1 h₁)
  · intro h m g hg
    have h₁ : φ g m.right = m.right := mem_arrowStabilizer_id_iff.1 hg
    exact Arrow.ext (h g (leOfHom m.hom) h₁) h₁ (Subsingleton.elim _ _)

/-- The orbits of an action on a partially ordered set are antichains if `x ≤ g x` implies
`g x = x`. -/
theorem hasAntichainOrbits_orderAction_iff : HasAntichainOrbits (orderAction φ) ↔
    ∀ (g : G) (x : P), x ≤ φ g x → φ g x = x :=
  ⟨fun h g x hx => h (homOfLE hx : x ⟶ φ g x), fun h g x f => h g x (leOfHom f)⟩

end Poset

/-! ### The action on the poset of nondegenerate simplices -/

section SSet

variable {X : SSet.{u}} (ρ : G →* End X)

/-- The automorphism by which a group element acts. -/
@[simps]
def actionIso (g : G) : X ≅ X where
  hom := (ρ g).asHom
  inv := (ρ g⁻¹).asHom
  hom_inv_id := by
    have h := congrArg End.asHom (ρ.map_mul g⁻¹ g)
    rw [inv_mul_cancel, map_one] at h
    exact h.symm
  inv_hom_id := by
    have h := congrArg End.asHom (ρ.map_mul g g⁻¹)
    rw [mul_inv_cancel, map_one] at h
    exact h.symm

/-- Simplices of the same dimension that are equal give equal elements of the poset of
nondegenerate simplices. -/
theorem N_mk_congr {n : ℕ} {x y : X _⦋n⦌} (h : x = y) (hx : x ∈ X.nonDegenerate n) :
    N.mk x hx = N.mk y (h ▸ hx) := by
  subst h
  rfl

/-- **The action on the poset of the nondegenerate simplices** of a simplicial set. -/
def simplexPosetAction : G →* (X.N ≃o X.N) where
  toFun g := N.orderIsoOfIso (actionIso ρ g)
  map_one' := by
    ext x
    obtain ⟨n, ⟨x, hx⟩, rfl⟩ := x.mk_surjective
    exact N_mk_congr (by rw [actionIso_hom, map_one]; rfl) _
  map_mul' g h := by
    ext x
    obtain ⟨n, ⟨x, hx⟩, rfl⟩ := x.mk_surjective
    exact N_mk_congr (by rw [actionIso_hom, map_mul]; rfl) _

variable {ρ}

/-- The image of a nondegenerate simplex under a group element. -/
theorem simplexPosetAction_mk (g : G) {n : ℕ} (x : X _⦋n⦌) (hx : x ∈ X.nonDegenerate n) :
    simplexPosetAction ρ g (N.mk x hx) = N.mk ((ρ g).asHom.app _ x)
      ((nonDegenerate_iff_of_isIso (actionIso ρ g).hom x).2 hx) := rfl

/-- The action preserves the dimension. -/
@[simp]
theorem dim_simplexPosetAction (g : G) (x : X.N) : (simplexPosetAction ρ g x).dim = x.dim := rfl

/-- A group element that fixes a simplex also fixes all faces of the simplex. -/
theorem simplexPosetAction_eq_of_le {g : G} {x y : X.N} (h : x ≤ y)
    (hy : simplexPosetAction ρ g y = y) : simplexPosetAction ρ g x = x := by
  obtain ⟨m, ⟨x, hx⟩, rfl⟩ := x.mk_surjective
  obtain ⟨n, ⟨y, hy'⟩, rfl⟩ := y.mk_surjective
  obtain ⟨f, _, hf⟩ : ∃ (f : ⦋m⦌ ⟶ ⦋n⦌) (_ : Mono f), X.map f.op y = x :=
    N.le_iff_exists_mono.1 h
  have h₁ : (ρ g).asHom.app _ y = y := N_mk_injective _ _ hy
  refine N_mk_congr (y := x) ?_ _
  change (ρ g).asHom.app _ x = x
  rw [← hf]
  exact (NatTrans.naturality_apply (ρ g).asHom f.op y).trans (congrArg (X.map f.op) h₁)

variable (ρ) in
/-- **The action on the poset of the nondegenerate simplices satisfies the strong Condition (St)**,
for the arrows `x ⟶ y` with `x ≤ y`. -/
theorem strongConditionSt_simplexPosetAction :
    StrongConditionSt (orderAction (simplexPosetAction ρ)) :=
  strongConditionSt_orderAction_iff.2 fun _ _ _ h hy => simplexPosetAction_eq_of_le h hy

variable (ρ) in
/-- The canonical map from the quotient of the order complex of the poset of nondegenerate simplices
to the nerve of the quotient of this poset is an isomorphism. -/
theorem conditionC2_simplexPosetAction : ConditionC2 (orderAction (simplexPosetAction ρ)) :=
  (strongConditionSt_simplexPosetAction ρ).conditionSt.conditionC2

/-- A nondegenerate simplex is not a proper face of a simplex of its orbit. -/
theorem hasAntichainOrbits_simplexPosetAction :
    HasAntichainOrbits (orderAction (simplexPosetAction ρ)) := by
  refine hasAntichainOrbits_orderAction_iff.2 fun g x h => ?_
  by_contra hne
  have := N.dim_lt_of_lt (lt_of_le_of_ne h (Ne.symm hne))
  rw [dim_simplexPosetAction] at this
  exact lt_irrefl _ this

instance : IsAcyclicCat (QuotientCat (orderAction (simplexPosetAction ρ))) :=
  isAcyclicCat_quotientCat_iff.2 hasAntichainOrbits_simplexPosetAction

/-- **Two faces of a simplex that lie in the same orbit are equal**, if every group element `g`
fixes the common vertices of `g x` and `x` for all simplices `x`. -/
theorem eq_of_le_of_simplexPosetAction_eq [X.Nonsingular]
    (hρ : ∀ (g : G) (n : ℕ) (x : X _⦋n⦌) (i j : Fin (n + 1)),
      (ρ g).asHom.app _ (vertexAt x i) = vertexAt x j →
        (ρ g).asHom.app _ (vertexAt x j) = vertexAt x j)
    {g : G} {x y z : X.N} (hy : y ≤ x) (hz : z ≤ x) (h : simplexPosetAction ρ g y = z) :
    y = z := by
  subst h
  obtain ⟨m, ⟨y, hy'⟩, rfl⟩ := y.mk_surjective
  obtain ⟨n, ⟨x, hx⟩, rfl⟩ := x.mk_surjective
  obtain ⟨f, _, hf⟩ : ∃ (f : ⦋m⦌ ⟶ ⦋n⦌) (_ : Mono f), X.map f.op x = y :=
    N.le_iff_exists_mono.1 hy
  obtain ⟨k, _, hk⟩ : ∃ (k : ⦋m⦌ ⟶ ⦋n⦌) (_ : Mono k), X.map k.op x = (ρ g).asHom.app _ y :=
    N.le_iff_exists_mono.1 hz
  have hfk : f = k := by
    ext i : 3
    have h₁ : (ρ g).asHom.app _ (vertexAt x (f.toOrderHom i)) = vertexAt x (k.toOrderHom i) := by
      rw [← vertexAt_map, ← vertexAt_map, hk, hf]
      exact (vertexAt_app _ y i).symm
    exact injective_vertexAt hx (asHom_app_injective ρ g _
      (h₁.trans (hρ g n x _ _ h₁).symm))
  subst hfk
  exact N_mk_congr (hf.symm.trans hk) _

/-- **Condition (SRP) for the poset of nondegenerate simplices**, if every group element `g` fixes
the common vertices of `g x` and `x` for all simplices `x`. -/
theorem conditionSRP_simplexPosetAction [X.Nonsingular]
    (hρ : ∀ (g : G) (n : ℕ) (x : X _⦋n⦌) (i j : Fin (n + 1)),
      (ρ g).asHom.app _ (vertexAt x i) = vertexAt x j →
        (ρ g).asHom.app _ (vertexAt x j) = vertexAt x j) :
    ConditionSRP (simplexPosetAction ρ) := by
  rintro a b c hb hc ⟨g, hg⟩
  obtain rfl := eq_of_le_of_simplexPosetAction_eq hρ hb hc hg
  exact ⟨1, by simp, by simp⟩

end SSet

/-! ### The barycentric subdivision of an acyclic category -/

section Bd

variable {C : Type u} [Category.{v} C] (ρ : G →* End (Cat.of C))

/-- **The action on the barycentric subdivision** `Bd C` that is induced by an action on `C`. -/
def bdAction : G →* (Bd C ≃o Bd C) := simplexPosetAction (nerveAction ρ)

/-- The action on the barycentric subdivision maps the chain `s` to its image under the functor
by which the group element acts. -/
theorem simplex_bdAction (g : G) (s : Bd C) :
    (bdAction ρ g s).simplex = (s.simplex ⋙ act ρ g : ComposableArrows C s.dim) := rfl

variable {ρ}

/-- If the orbits of the objects of a category are antichains, then a group element that
maps an object of a chain to an object of the same chain fixes this object. -/
theorem HasAntichainOrbits.vertexAt_nerve (hρ : HasAntichainOrbits ρ) (g : G)
    (n : ℕ) (x : (nerve C) _⦋n⦌) (i j : Fin (n + 1))
    (h : (nerveAction ρ g).asHom.app _ (vertexAt x i) = vertexAt x j) :
    (nerveAction ρ g).asHom.app _ (vertexAt x j) = vertexAt x j := by
  have h₁ : (act ρ g).obj (x.obj i) = x.obj j :=
    congrArg (fun s : ComposableArrows C 0 => s.obj 0) h
  have h₂ : x.obj i = x.obj j := by
    rcases le_total i j with hij | hij
    · exact hρ.eq ⟨g, h₁⟩ (x.map (homOfLE hij))
    · exact (hρ.eq (SameObjOrbit.symm ⟨g, h₁⟩) (x.map (homOfLE hij))).symm
  refine ComposableArrows.ext₀ ?_
  change (act ρ g).obj (x.obj j) = x.obj j
  rw [← h₂, h₁, h₂]

/-- **Condition (SRP) for the barycentric subdivision** of an acyclic category, if the orbits of the
objects are antichains. -/
theorem conditionSRP_bdAction [IsAcyclicCat C] (hρ : HasAntichainOrbits ρ) :
    ConditionSRP (bdAction ρ) :=
  conditionSRP_simplexPosetAction hρ.vertexAt_nerve

/-- **The quotient of the barycentric subdivision is a partially ordered set**: there is at most one
arrow between any two objects of `(Bd C)/G`. -/
theorem isThin_quotientCat_bdAction [IsAcyclicCat C] (hρ : HasAntichainOrbits ρ) :
    Quiver.IsThin (QuotientCat (orderAction (bdAction ρ))) :=
  ((conditionSR_iff _).1 (conditionSR_orderAction_iff.2 (conditionSRP_bdAction hρ))).2

instance : IsAcyclicCat (QuotientCat (orderAction (bdAction ρ))) :=
  isAcyclicCat_quotientCat_iff.2 hasAntichainOrbits_simplexPosetAction

variable (ρ) in
/-- **The canonical isomorphism** `Δ(Bd C)/G ≅ Δ((Bd C)/G)`. -/
noncomputable def bdQuotientNerveIso : orbitSSet (nerveAction (orderAction (bdAction ρ))) ≅
    nerve (QuotientCat (orderAction (bdAction ρ))) :=
  quotientNerveIso (conditionC2_simplexPosetAction (nerveAction ρ))

end Bd

end TopComb.AcyclicCat
