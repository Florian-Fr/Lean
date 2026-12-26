module

public import PaperLib.AlgebraicTopology.Sphere.BouquetCohomology
public import TopComb.Arrangement.BettiNumbers
public import TopComb.Arrangement.Poincare.HyperplaneLattice
public import TopComb.CohenMacaulay.GeometricLattice
public import TopComb.Trisp.OfComplex

/-!
# The homology of the lower intervals of a geometric lattice

Let `L` be a finite geometric lattice and `x ∈ L` an element of height `n > 0`. The order complex of
the open interval `(⊥, x)` is homotopy equivalent to a wedge of `|μ(⊥, x)|` spheres of dimension
`n - 2`. This module states the consequence for the reduced homology of the nerve of the interval,
with the conventions of the Goresky–MacPherson formula, where the empty set has reduced homology in
degree `-1`.

## Main results

* `isAtomistic_Iic`, `isUpperModularLattice_Iic`: the lower intervals of a geometric lattice are
  geometric lattices.
* `finrank_augCellHomology_Ioo`: **the reduced Betti number of the open interval `(⊥, x)` in degree
  `d` is `|μ(⊥, x)|` for `d = n - 2`, and zero otherwise.**

## References

* J. Folkman, *The homology groups of a lattice*, J. Math. Mech. 15 (1966), 631–636.
* A. Björner, *Shellable and Cohen–Macaulay partially ordered sets*, Trans. Amer. Math. Soc. 260
  (1980), 159–183.
-/

@[expose] public section

open CategoryTheory Module IncidenceAlgebra TauCeti
open TauCeti.AbstractSimplicialComplex
open scoped Simplicial ContinuousMap

namespace TopComb

section Order

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- The lower intervals of an atomistic lattice are atomistic. -/
theorem isAtomistic_Iic [IsAtomistic L] (x : L) : IsAtomistic (Set.Iic x) where
  isLUB_atoms y := by
    refine ⟨{a | IsAtom a ∧ a ≤ y}, ⟨fun a ha => ha.2, fun z hz => ?_⟩, fun a ha => ha.1⟩
    change y.1 ≤ z.1
    refine (isLUB_atoms_le y.1).2 fun a ha => ?_
    have ha' : a ≤ x := ha.2.trans y.2
    refine hz (a := ⟨a, ha'⟩) ⟨⟨fun h => ha.1.1 (congrArg Subtype.val h), fun b hb => ?_⟩, ha.2⟩
    exact Subtype.ext (ha.1.2 b.1 hb)

omit [BoundedOrder L] in
/-- The lower intervals of an upper semimodular lattice are upper semimodular. -/
theorem isUpperModularLattice_Iic [IsUpperModularLattice L] (x : L) :
    IsUpperModularLattice (Set.Iic x) where
  covBy_sup_of_inf_covBy {a b} h := by
    have key : ∀ c d : Set.Iic x, c.1 ⋖ d.1 ↔ c ⋖ d := fun c d =>
      Set.OrdConnected.apply_covBy_apply_iff (OrderEmbedding.subtype (· ∈ Set.Iic x)) (by
        rw [OrderEmbedding.coe_subtype, Subtype.range_coe_subtype]
        exact Set.ordConnected_Iic)
    rw [← key] at h ⊢
    exact covBy_sup_of_inf_covBy_left h

/-- The elements of the lower interval of `x` other than its bounds form the open interval. -/
def properIicOrderIso (x : L) :
    {y : Set.Iic x // y ≠ ⊥ ∧ y ≠ ⊤} ≃o Set.Ioo ⊥ x where
  toFun y := ⟨y.1.1, bot_lt_iff_ne_bot.2 fun h => y.2.1 (Subtype.ext h),
    lt_of_le_of_ne y.1.2 fun h => y.2.2 (Subtype.ext h)⟩
  invFun y := ⟨⟨y.1, y.2.2.le⟩, fun h => y.2.1.ne' (congrArg Subtype.val h),
    fun h => y.2.2.ne (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

omit [BoundedOrder L] in
theorem height_top_Iic (x : L) : Order.height (⊤ : Set.Iic x) = Order.height x := by
  have h := Order.height_eq_krullDim_Iic x
  rw [← Order.height_top_eq_krullDim] at h
  exact (WithBot.coe_injective h).symm

theorem mu_bot_top_Iic [LocallyFiniteOrder L] [DecidableEq L] (x : L)
    [LocallyFiniteOrder (Set.Iic x)] [DecidableEq (Set.Iic x)] :
    mu ℤ (⊥ : Set.Iic x) ⊤ = mu ℤ ⊥ x :=
  (mu_eq_mu_of_orderEmbedding (OrderEmbedding.subtype (· ∈ Set.Iic x))
    (a := (⊥ : Set.Iic x)) (b := ⊤) fun q hq => ⟨⟨q, hq.2⟩, rfl⟩).symm

end Order

/-- The Betti numbers of a wedge of `m` spheres of dimension `d`. -/
theorem bettiNumber_sphereWedge (F : Type) [Field F] {J : Type} [Fintype J] (d q : ℕ) :
    bettiNumber F (TopCat.sphereWedge.{0} fun _ : J => d) q =
      (if d = q then Fintype.card J else 0) + if q = 0 then 1 else 0 := by
  rw [bettiNumber_def]
  refine (ModuleCat.finrank_singularHomology_eq_finrank_reducedSingularHomology_add
    (ModuleCat.of F F) (X := TopCat.sphereWedge.{0} fun _ : J => d) q).trans ?_
  rw [TopCat.finrank_reducedSingularHomology_sphereWedge, finrank_self]
  congr 1
  split_ifs with h <;> simp [h, Finset.card_univ]

variable {L : Type} [Lattice L] [BoundedOrder L] [Finite L] [IsAtomistic L]
  [IsUpperModularLattice L] [LocallyFiniteOrder L] [DecidableEq L]

/-- **The homology of the lower intervals of a geometric lattice.** For an element `x ≠ ⊥` of height
`n` in a finite geometric lattice, the reduced homology of the open interval `(⊥, x)` with
coefficients in a field is concentrated in degree `n - 2`, where its dimension is `|μ(⊥, x)|`. -/
theorem finrank_augCellHomology_Ioo (F : Type) [Field F] {x : L} (hx : x ≠ ⊥) {n : ℕ}
    (hn : Order.height x = n) (d : ℤ) :
    finrank F (augCellHomology F F (nerve (Set.Ioo ⊥ x)) d) =
      if d = n - 2 then (mu ℤ ⊥ x).natAbs else 0 := by
  classical
  have h0 : ∀ {M : Type} [AddCommGroup M] [Module F M], Subsingleton M → finrank F M = 0 :=
    fun _ => finrank_zero_of_subsingleton
  rcases isEmpty_or_nonempty (Set.Ioo ⊥ x) with hE | hE
  · -- The interval is empty, and `x` is an atom.
    have hcov : ⊥ ⋖ x := ⟨bot_lt_iff_ne_bot.2 hx, fun y hy hyx => hE.elim ⟨y, hy, hyx⟩⟩
    have hn1 : n = 1 := by
      have h1 : Order.height x = ((0 : ℕ) : ℕ∞) + 1 := by
        have h2 : ∀ y < x, y = ⊥ := fun y hy => by
          by_contra h
          exact hE.elim ⟨y, bot_lt_iff_ne_bot.2 h, hy⟩
        refine Order.height_eq_coe_add_one_iff.2 ⟨?_, ⟨⊥, hcov.lt, by simp⟩, fun y hy => ?_⟩
        · rw [hn]
          exact ENat.natCast_lt_top n
        · rw [h2 y hy, Order.height_bot]
          exact bot_le
      rw [hn] at h1
      exact_mod_cast h1
    have : IsEmpty ((nerve (Set.Ioo ⊥ x)) _⦋0⦌) := ⟨fun s => hE.elim (s.obj 0)⟩
    have hmu : mu ℤ ⊥ x = -1 := by
      have h1 : Finset.Ico ⊥ x = {⊥} := by
        rw [← Finset.coe_inj, Finset.coe_Ico, hcov.Ico_eq, Finset.coe_singleton]
      rw [mu_eq_neg_sum_Ico_of_ne hcov.ne, h1, Finset.sum_singleton, mu_self]
    subst hn1
    rw [hmu]
    by_cases hd : d = -1
    · subst hd
      obtain ⟨e⟩ := nonempty_augCellHomology_neg_one_equiv F F (nerve (Set.Ioo ⊥ x))
      rw [e.finrank_eq, finrank_self]
      rfl
    · rw [h0 (subsingleton_augCellHomology_of_isEmpty F F _ hd), ite_eq_right (by push_cast; omega)]
  · let _ : LocallyFiniteOrder (Set.Iic x) := inferInstance
    have := isAtomistic_Iic x
    have := isUpperModularLattice_Iic x
    have : Nonempty {y : Set.Iic x // y ≠ ⊥ ∧ y ≠ ⊤} :=
      (properIicOrderIso x).toEquiv.nonempty_congr.2 hE
    obtain ⟨e⟩ := nonempty_homotopyEquiv_sphereWedge_geometricLattice (L := Set.Iic x)
      ((height_top_Iic x).trans hn)
    rw [mu_bot_top_Iic] at e
    let X := nerve (Set.Ioo ⊥ x)
    have hX : Nonempty (X _⦋0⦌) := ⟨nerveEquiv.symm hE.some⟩
    have e' : SSet.toTop.obj X ≃ₕ TopCat.sphereWedge.{0} fun _ : ULift.{0}
        (Fin (mu ℤ ⊥ x).natAbs) => n - 2 :=
      ((posetNerveRealizationHomeomorph (Set.Ioo ⊥ x)).trans
        ((Nerve.orderComplexHomeomorphOfOrderIso (properIicOrderIso x)).symm.trans
          (Nerve.realizationHomeomorph _))).toHomotopyEquiv.trans e
    have hb : ∀ q, bettiNumber F (SSet.toTop.obj X) q =
        (if n - 2 = q then (mu ℤ ⊥ x).natAbs else 0) + if q = 0 then 1 else 0 := fun q => by
      rw [e'.bettiNumber_eq F q, bettiNumber_sphereWedge]
      simp
    have hn2 : 2 ≤ n := by
      obtain ⟨y, hy, hyx⟩ := hE
      have h1 := Order.height_pos_of_bot_lt hy
      have h2 := Order.height_add_one_le hyx
      rw [hn] at h2
      have h3 : (1 : ℕ∞) + 1 ≤ n := (add_le_add_left (Order.one_le_iff_pos.2 h1) 1).trans h2
      exact_mod_cast h3
    by_cases hd : d < -1
    · rw [h0 (subsingleton_augCellHomology_of_lt F F X hd), ite_eq_right (by omega)]
    by_cases hd1 : d = -1
    · subst hd1
      rw [h0 (subsingleton_augCellHomology_neg_one F F X), ite_eq_right (by omega)]
    obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (a := d) (by omega)
    have h2 : finrank F (augCellHomology F F X (q : ℤ)) =
        if n - 2 = q then (mu ℤ ⊥ x).natAbs else 0 := by
      cases q with
      | zero =>
        obtain ⟨f⟩ := nonempty_augCellHomology_zero_equiv F F X
        have h3 := hb 0
        have : X.Finite := finite_nerve_of_isAcyclicCat (Set.Ioo ⊥ x)
        have hfin : Module.Finite F (augCellHomology F F X 0) := finite_augCellHomology F X 0
        rw [bettiNumber_def, ite_eq_left rfl] at h3
        have h4 := f.finrank_eq
        rw [finrank_prod, finrank_self] at h4
        exact Nat.add_right_cancel (h4.symm.trans h3)
      | succ q =>
        obtain ⟨f⟩ := nonempty_augCellHomology_succ_equiv F F X q
        have h3 := hb (q + 1)
        rw [ite_eq_right (Nat.succ_ne_zero q), add_zero, bettiNumber_def] at h3
        exact f.finrank_eq.trans h3
    rw [h2]
    congr 1
    exact propext ⟨fun h => by omega, fun h => by omega⟩

end TopComb
