module

public import TopComb.PosetFibers.Complementation
public import TopComb.PosetHomology.GroupAction
public import TopComb.SubgroupComplexes.PSubgroups

/-!
# The equivariant homotopy complementation formula

Let `L` be a finite lattice on which a group `G` acts by order automorphisms, and let `z` be an
element different from `0` and `1` that is fixed by `G`. The group acts on the set `Co(z)` of the
complements of `z` and on the proper part `L̄ = L ∖ {0, 1}`.

* `TopComb.isEquivariantlyContractible_not_isCompl`: the poset `L̄ ∖ Co(z)` is equivariantly
  contractible.
* `TopComb.isEquivariantlyContractible_properPart`: if `z` has no complement, then `L̄` is
  equivariantly contractible, that is, `Δ(L̄)` is `G`-homotopy equivalent to a point.
* `TopComb.nonempty_homotopyEquiv_fixedPoints_wedge_isCompl`: if no two different complements of `z`
  that are fixed by a subgroup `H` are comparable, then the fixed point set `Δ(L̄)^H` is homotopy
  equivalent to the wedge, over the complements `y` of `z` that are fixed by `H`, of the suspensions
  of the joins `Δ(0, y)^H * Δ(y, 1)^H`.
* `TopComb.contractibleSpace_fixedPoints_of_forall_not_isCompl`: if no complement of `z` is fixed by
  `H`, then `Δ(L̄)^H` is contractible.
* `TopComb.SubgroupComplexes.contractibleSpace_fixedPoints_subgroupLattice` and
  `TopComb.SubgroupComplexes.isEquivariantlyContractible_subgroupLattice`: if a normal subgroup
  `N` of a finite group `G`, different from `1` and `G`, has no complement, then the poset of the
  subgroups different from `1` and `G` is equivariantly contractible for the action by conjugation.

## References

* A. Björner, J. W. Walker, *A homotopy complementation formula for partially ordered sets*,
  European J. Combin. 4 (1983), 11–19.
* V. Welker, *Equivariant homotopy of posets and some applications to subgroup lattices*,
  J. Combin. Theory Ser. A 69 (1995), 61–86.
-/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  TauCeti.AbstractSimplicialComplex TopComb.Nerve MulAction
open scoped Pointwise
open scoped ContinuousMap

universe u v

namespace TopComb

section Lattice

variable {L : Type u} [Lattice L] [BoundedOrder L] {G : Type v} [Group G] [MulAction G L]
  [CovariantClass G L (· • ·) (· ≤ ·)]

omit [BoundedOrder L] in
theorem smul_sup_of_covariant (g : G) (a b : L) : g • (a ⊔ b) = g • a ⊔ g • b := by
  refine le_antisymm ?_ (sup_le (smul_le_smul_of_covariant g le_sup_left)
    (smul_le_smul_of_covariant g le_sup_right))
  rw [← smul_inv_smul g (g • a ⊔ g • b)]
  refine smul_le_smul_of_covariant g (sup_le ?_ ?_)
  · rw [← inv_smul_smul g a]
    exact smul_le_smul_of_covariant g⁻¹ (by rw [smul_inv_smul]; exact le_sup_left)
  · rw [← inv_smul_smul g b]
    exact smul_le_smul_of_covariant g⁻¹ (by rw [smul_inv_smul]; exact le_sup_right)

omit [BoundedOrder L] in
theorem smul_inf_of_covariant (g : G) (a b : L) : g • (a ⊓ b) = g • a ⊓ g • b := by
  refine le_antisymm (le_inf (smul_le_smul_of_covariant g inf_le_left)
    (smul_le_smul_of_covariant g inf_le_right)) ?_
  rw [← smul_inv_smul g (g • a ⊓ g • b)]
  refine smul_le_smul_of_covariant g (le_inf ?_ ?_)
  · rw [← inv_smul_smul g a]
    exact smul_le_smul_of_covariant g⁻¹ (by rw [smul_inv_smul]; exact inf_le_left)
  · rw [← inv_smul_smul g b]
    exact smul_le_smul_of_covariant g⁻¹ (by rw [smul_inv_smul]; exact inf_le_right)

theorem isCompl_smul_iff {z : L} (hz : ∀ g : G, g • z = z) (g : G) {y : L} :
    IsCompl z (g • y) ↔ IsCompl z y := by
  have key (g : G) (y : L) (h : IsCompl z y) : IsCompl z (g • y) := by
    refine IsCompl.of_eq ?_ ?_
    · rw [← hz g, ← smul_inf_of_covariant, h.inf_eq_bot, smul_bot_eq_bot]
    · rw [← hz g, ← smul_sup_of_covariant, h.sup_eq_top, smul_top_eq_top]
  exact ⟨fun h => inv_smul_smul g y ▸ key g⁻¹ _ h, key g y⟩

variable (L) in
/-- The elements of a lattice that are fixed by a group of automorphisms form a lattice. -/
@[instance_reducible]
def fixedPointsLattice (H : Subgroup G) : Lattice (fixedPoints H L) :=
  Subtype.lattice (fun {a b} ha hb h => (smul_sup_of_covariant h.1 a b).trans
      (congrArg₂ (· ⊔ ·) (ha h) (hb h)))
    fun {a b} ha hb h => (smul_inf_of_covariant h.1 a b).trans (congrArg₂ (· ⊓ ·) (ha h) (hb h))

variable (L) in
/-- The least and the greatest element are fixed. -/
@[instance_reducible]
def fixedPointsBoundedOrder (H : Subgroup G) : BoundedOrder (fixedPoints H L) where
  bot := ⟨⊥, fun g => smul_bot_eq_bot g.1⟩
  bot_le _ := bot_le (α := L)
  top := ⟨⊤, fun g => smul_top_eq_top g.1⟩
  le_top _ := le_top (α := L)

attribute [local instance] fixedPointsLattice fixedPointsBoundedOrder properPartMulAction

theorem isCompl_fixedPoints_iff {H : Subgroup G} {z y : fixedPoints H L} :
    IsCompl z y ↔ IsCompl z.1 y.1 := by
  rw [isCompl_iff, isCompl_iff, disjoint_iff, disjoint_iff, codisjoint_iff, codisjoint_iff]
  exact and_congr Subtype.ext_iff Subtype.ext_iff

variable (G) in
/-- The group acts on the elements of the proper part that are no complements of a fixed element. -/
@[instance_reducible]
def notIsComplMulAction {z : L} (hz : ∀ g : G, g • z = z) :
    MulAction G {y : L // (y ≠ ⊥ ∧ y ≠ ⊤) ∧ ¬ IsCompl z y} where
  smul g x := ⟨g • x.1, (g • (⟨x.1, x.2.1⟩ : {y : L // y ≠ ⊥ ∧ y ≠ ⊤})).2,
    fun h => x.2.2 ((isCompl_smul_iff hz g).1 h)⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)

omit [BoundedOrder L] [CovariantClass G L (· • ·) (· ≤ ·)] in
/-- The order complex of the set of the elements of a subposet that are fixed. -/
theorem nonempty_homeomorph_fixedPoints_fullSub (H : Subgroup G) (p : L → Prop)
    [MulAction G {x : L // p x}] (hact : ∀ (g : G) (x : {x : L // p x}),
      ((g • x : {x : L // p x}) : L) = g • (x : L)) (S : Set (fixedPoints H L))
    (hS : ∀ x, x ∈ S ↔ p x.1) :
    Nonempty ((orderComplex (fixedPoints H {x : L // p x})).Realization ≃ₜ
      Poly (fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
        (orderComplex (fixedPoints H L))) S)) := by
  let e : fixedPoints H {x : L // p x} ↪o fixedPoints H L :=
    { toFun := fun x => ⟨x.1.1, fun g => (hact g.1 x.1).symm.trans (congrArg Subtype.val (x.2 g))⟩
      inj' := fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z => (z : fixedPoints H L).1) h))
      map_rel_iff' := Iff.rfl }
  have he : Set.range e = S := by
    ext x
    refine ⟨?_, fun hx => ⟨⟨⟨x.1, (hS x).1 hx⟩, fun g => Subtype.ext ((hact g.1 _).trans (x.2 g))⟩,
      rfl⟩⟩
    rintro ⟨y, rfl⟩
    exact (hS _).2 y.1.2
  classical
  exact ⟨he ▸ Nerve.orderComplexHomeomorph e⟩

theorem fixedPoints_ne_bot_iff {H : Subgroup G} {x : fixedPoints H L} : x ≠ ⊥ ↔ x.1 ≠ ⊥ :=
  not_congr Subtype.ext_iff

theorem fixedPoints_ne_top_iff {H : Subgroup G} {x : fixedPoints H L} : x ≠ ⊤ ↔ x.1 ≠ ⊤ :=
  not_congr Subtype.ext_iff

/-- The order complex of the poset of the elements of the proper part that are fixed by `H`. -/
theorem nonempty_homeomorph_fixedPoints_properPart (H : Subgroup G) :
    Nonempty ((orderComplex (fixedPoints H {x : L // x ≠ ⊥ ∧ x ≠ ⊤})).Realization ≃ₜ
      Poly (fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
        (orderComplex (fixedPoints H L))) {y | y ≠ ⊥ ∧ y ≠ ⊤})) :=
  nonempty_homeomorph_fixedPoints_fullSub H _ (fun _ _ => rfl) _ fun _ =>
    and_congr fixedPoints_ne_bot_iff fixedPoints_ne_top_iff

variable [Finite L] {z : L}

/-- **The poset without the complements is equivariantly contractible.** Let a group `G` act on a
finite lattice, and let `z` be a fixed element different from `0` and `1`. The poset of the elements
that are different from `0` and `1` and are no complements of `z` is equivariantly contractible. -/
theorem isEquivariantlyContractible_not_isCompl (hbot : z ≠ ⊥) (htop : z ≠ ⊤)
    (hz : ∀ g : G, g • z = z) :
    letI := notIsComplMulAction G hz
    IsEquivariantlyContractible G {y : L // (y ≠ ⊥ ∧ y ≠ ⊤) ∧ ¬ IsCompl z y} := by
  let _ := notIsComplMulAction G hz
  intro H
  let z' : fixedPoints H L := ⟨z, fun g => hz g.1⟩
  obtain ⟨e⟩ := nonempty_homeomorph_fixedPoints_fullSub H
    (fun y : L => (y ≠ ⊥ ∧ y ≠ ⊤) ∧ ¬ IsCompl z y) (fun _ _ => rfl)
    ({y | y ≠ ⊥ ∧ y ≠ ⊤} \ {y | IsCompl z' y}) fun x =>
      and_congr (and_congr fixedPoints_ne_bot_iff fixedPoints_ne_top_iff)
        (not_congr isCompl_fixedPoints_iff)
  have := contractibleSpace_fullSub_diff_isCompl (z := z') (fixedPoints_ne_bot_iff.2 hbot)
    (fixedPoints_ne_top_iff.2 htop)
  exact e.contractibleSpace

/-- **Subgroups without fixed complements.** If no complement of `z` is fixed by the subgroup `H`,
then the poset of the elements of the proper part that are fixed by `H` is contractible. -/
theorem contractibleSpace_fixedPoints_of_forall_not_isCompl (hbot : z ≠ ⊥) (htop : z ≠ ⊤)
    (H : Subgroup G) (hz : ∀ g ∈ H, g • z = z)
    (h : ∀ y : L, (∀ g ∈ H, g • y = y) → ¬ IsCompl z y) :
    ContractibleSpace (orderComplex (fixedPoints H {x : L // x ≠ ⊥ ∧ x ≠ ⊤})).Realization := by
  let z' : fixedPoints H L := ⟨z, fun g => hz g.1 g.2⟩
  obtain ⟨e⟩ := nonempty_homeomorph_fixedPoints_properPart (L := L) H
  have := contractibleSpace_fullSub_of_forall_not_isCompl (z := z')
    (fixedPoints_ne_bot_iff.2 hbot) (fixedPoints_ne_top_iff.2 htop) fun y hy =>
      h y.1 (fun g hg => y.2 ⟨g, hg⟩) (isCompl_fixedPoints_iff.1 hy)
  exact e.contractibleSpace

/-- **Lattices with a fixed element without complements.** If a fixed element of a finite lattice,
different from `0` and `1`, has no complement, then the proper part of the lattice is equivariantly
contractible. -/
theorem isEquivariantlyContractible_properPart (hbot : z ≠ ⊥) (htop : z ≠ ⊤)
    (hz : ∀ g : G, g • z = z) (h : ∀ y, ¬ IsCompl z y) :
    IsEquivariantlyContractible G {x : L // x ≠ ⊥ ∧ x ≠ ⊤} := fun H =>
  contractibleSpace_fixedPoints_of_forall_not_isCompl hbot htop H (fun g _ => hz g) fun y _ => h y

/-- **The homotopy complementation formula for fixed points** (compare V. Welker, *Equivariant
homotopy of posets and some applications to subgroup lattices*, 1995). Let a group act on a finite
lattice, let `H` be a subgroup and let `z` be an element different from `0` and `1` that is fixed by
`H`, such that the complements of `z` that are fixed by `H` form an antichain. The poset of the
elements of the proper part that are fixed by `H` is homotopy equivalent to the wedge, over all
complements `y` of `z` that are fixed by `H`, of the suspensions of the joins of the order complexes
of the elements of the open intervals `(0, y)` and `(y, 1)` that are fixed by `H`. -/
theorem nonempty_homotopyEquiv_fixedPoints_wedge_isCompl (H : Subgroup G)
    [DecidableEq (fixedPoints H L)] {z : fixedPoints H L} (hbot : z.1 ≠ ⊥) (htop : z.1 ≠ ⊤)
    (hanti : IsAntichain (· ≤ ·) {y : fixedPoints H L | IsCompl z.1 y.1}) :
    Nonempty ((orderComplex (fixedPoints H {x : L // x ≠ ⊥ ∧ x ≠ ⊤})).Realization ≃ₕ
      Poly (onePointWedge.{u} (fun y : {y : fixedPoints H L | IsCompl z.1 y.1} => suspension
        ((fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
          (orderComplex (fixedPoints H L))) (Set.Ioo ⊥ y.1)).join
        (fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
          (orderComplex (fixedPoints H L))) (Set.Ioo y.1 ⊤)))) fun _ => Sum.inr true)) := by
  obtain ⟨e⟩ := nonempty_homeomorph_fixedPoints_properPart (L := L) H
  have h : {y : fixedPoints H L | IsCompl z.1 y.1} = {y | IsCompl z y} :=
    Set.ext fun y => isCompl_fixedPoints_iff.symm
  rw [h] at hanti ⊢
  obtain ⟨e'⟩ := nonempty_homotopyEquiv_wedge_isCompl (fixedPoints_ne_bot_iff.2 hbot)
    (fixedPoints_ne_top_iff.2 htop) hanti
  exact ⟨e.toHomotopyEquiv.trans e'⟩

end Lattice

namespace SubgroupComplexes

variable {G : Type u} [Group G]

/-- The conjugates of a subgroup different from `1` and `G` have this property. -/
instance isConjInvariant_ne_bot_ne_top :
    IsConjInvariant (fun K : Subgroup G => K ≠ ⊥ ∧ K ≠ ⊤) where
  smul_mem g K h := ⟨fun h' => h.1 (by
    rw [← inv_smul_smul (MulAut.conj g) K, h', Subgroup.smul_bot]), fun h' => h.2 (by
      rw [← inv_smul_smul (MulAut.conj g) K, h']
      exact smul_top_eq_top (L := Subgroup G) (MulAut.conj g)⁻¹)⟩

/-- **Subgroups that are normalized by `H`.** Let `N` be a normal subgroup of a finite group `G`,
different from `1` and `G`, and let `H` be a subgroup that normalizes no complement of `N`. Then the
poset of the subgroups different from `1` and `G` that are normalized by `H` is contractible. -/
theorem contractibleSpace_fixedPoints_subgroupLattice [Finite G] (N : Subgroup G) [N.Normal]
    (hbot : N ≠ ⊥) (htop : N ≠ ⊤) (H : Subgroup G)
    (h : ∀ K : Subgroup G, H ≤ Subgroup.normalizer (K : Set G) → ¬ IsCompl N K) :
    ContractibleSpace (orderComplex
      (fixedPoints H {K : Subgroup G // K ≠ ⊥ ∧ K ≠ ⊤})).Realization := by
  let _ : MulAction G (Subgroup G) := MulAction.compHom _ (MulAut.conj : G →* MulAut G)
  have : CovariantClass G (Subgroup G) (· • ·) (· ≤ ·) :=
    ⟨fun _ _ _ h => Subgroup.pointwise_smul_le_pointwise_smul_iff.2 h⟩
  exact contractibleSpace_fixedPoints_of_forall_not_isCompl hbot htop H
    (fun g _ => conj_smul_eq_self_of_normal g N) fun K hK =>
      h K fun g hg => conj_smul_eq_self_iff.1 (hK g hg)

/-- **Normal subgroups without complements.** Let `N` be a normal subgroup of a finite group `G`,
different from `1` and `G`. If `N` has no complement, then the poset of the subgroups different from
`1` and `G` is equivariantly contractible for the action of `G` by conjugation. -/
theorem isEquivariantlyContractible_subgroupLattice [Finite G] (N : Subgroup G) [N.Normal]
    (hbot : N ≠ ⊥) (htop : N ≠ ⊤) (h : ∀ K : Subgroup G, ¬ IsCompl N K) :
    IsEquivariantlyContractible G {K : Subgroup G // K ≠ ⊥ ∧ K ≠ ⊤} := fun H =>
  contractibleSpace_fixedPoints_subgroupLattice N hbot htop H fun K _ => h K

end SubgroupComplexes

end TopComb
