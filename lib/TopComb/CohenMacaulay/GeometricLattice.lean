module

public import TopComb.CohenMacaulay.SemimodularLattice
public import TopComb.Shelling.LexPoset

/-!
# Geometric lattices are lexicographically shellable

Let `L` be a finite geometric lattice, that is, a finite lattice that is atomistic (`IsAtomistic`)
and semimodular (`IsUpperModularLattice`). Fix an order of the atoms, given by an injective function
`e : L → ℕ`. Label a covering relation `x ⋖ y` by the first atom that lies below `y` and not below
`x`.

* `TopComb.isELLabeling_firstAtom`: **this is an EL-labeling** (Björner).
* `TopComb.isNonpureShellable_orderComplex_geometricLattice`: the order complex of the proper part
  `{x // x ≠ ⊥ ∧ x ≠ ⊤}` is shellable.
* `TopComb.nonempty_homotopyEquiv_sphereWedge_geometricLattice`: **the proper part of a geometric
  lattice of height `n` is homotopy equivalent to a wedge of `|μ ⊥ ⊤|` spheres of dimension
  `n - 2`** (Folkman, Björner).

The homology of the proper part of a geometric lattice was computed by Folkman; the shelling is due
to Björner.

## References

* J. Folkman, *The homology groups of a lattice*, J. Math. Mech. 15 (1966), 631–636.
* A. Björner, *Shellable and Cohen–Macaulay partially ordered sets*, Trans. Amer. Math. Soc. 260
  (1980), 159–183.
* M. L. Wachs, *Poset topology: tools and applications*, arXiv:math/0602226.
-/

@[expose] public section

open TauCeti.AbstractSimplicialComplex CategoryTheory
open scoped ContinuousMap

universe u

namespace TopComb

open AcyclicCat ArrowChain

variable {L : Type u} [Lattice L]

section Label

variable [OrderBot L]

/-- The label of the pair `x`, `y`: the first atom that lies below `y` and not below `x`, for the
order of the atoms that is given by `e : L → ℕ`. -/
noncomputable def firstAtom (e : L → ℕ) (x y : L) : ℕ :=
  sInf (e '' {a | IsAtom a ∧ a ≤ y ∧ ¬ a ≤ x})

theorem firstAtom_le (e : L → ℕ) {a x y : L} (ha : IsAtom a) (hy : a ≤ y) (hx : ¬ a ≤ x) :
    firstAtom e x y ≤ e a :=
  Nat.sInf_le ⟨a, ⟨ha, hy, hx⟩, rfl⟩

theorem exists_firstAtom_eq [IsAtomistic L] (e : L → ℕ) {x y : L} (h : ¬ y ≤ x) :
    ∃ a, IsAtom a ∧ a ≤ y ∧ ¬ a ≤ x ∧ firstAtom e x y = e a := by
  obtain ⟨a, ha⟩ := exists_isAtom_le_not_le h
  obtain ⟨b, ⟨hb, hby, hbx⟩, h⟩ :=
    Nat.sInf_mem (Set.Nonempty.image e (s := {a | IsAtom a ∧ a ≤ y ∧ ¬ a ≤ x}) ⟨a, ha⟩)
  exact ⟨b, hb, hby, hbx, h.symm⟩

/-- Along a maximal chain from `b` to `z`, every atom below `z` and not below `b` bounds some
label. -/
theorem exists_label_le (e : L → ℕ) {a b z : L} (ha : IsAtom a) (hz : a ≤ z) (hb : ¬ a ≤ b)
    (d : ArrowChain b z) : ∃ l ∈ d.labels (edgeLabeling (firstAtom e)), l ≤ e a := by
  induction d with
  | nil => exact (hb hz).elim
  | @cons b c z f hf d ih =>
    rw [labels_cons]
    by_cases hc : a ≤ c
    · exact ⟨_, List.mem_cons_self, firstAtom_le e ha hc hb⟩
    · obtain ⟨l, hl, hl'⟩ := ih hz hc
      exact ⟨l, List.mem_cons_of_mem _ hl, hl'⟩

/-- **Geometric lattices are EL-shellable.** In a finite geometric lattice, the labeling of the
covering relations `x ⋖ y` by the first atom that lies below `y` and not below `x` is an
EL-labeling. -/
theorem isELLabeling_firstAtom [Finite L] [IsAtomistic L] [IsUpperModularLattice L] {e : L → ℕ}
    (he : Function.Injective e) : IsELLabeling (edgeLabeling (firstAtom e)) := by
  refine isELLabeling_of_first_step fun x z hxz => ?_
  obtain ⟨p, hp, hpz, hpx, hl⟩ := exists_firstAtom_eq e hxz.not_ge
  have hxa : firstAtom e x (x ⊔ p) = e p := by
    refine le_antisymm (firstAtom_le e hp le_sup_right hpx) ?_
    obtain ⟨q, hq, hqy, hqx, h⟩ := exists_firstAtom_eq e (covBy_sup_of_isAtom hp hpx).lt.not_ge
    rw [h, ← hl]
    exact firstAtom_le e hq (hqy.trans (sup_le hxz.le hpz)) hqx
  have key : ∀ {q : L}, IsAtom q → q ≤ z → ¬ q ≤ x → q ≠ p → e p < e q := fun hq hqz hqx hne =>
    lt_of_le_of_ne (hl ▸ firstAtom_le e hq hqz hqx) fun h => hne (he h).symm
  refine ⟨x ⊔ p, covBy_sup_of_isAtom hp hpx, sup_le hxz.le hpz, fun b hb hbz => ?_,
    fun b hb hbz hne => ?_⟩
  · obtain ⟨q, hq, hqb, hqa, h⟩ := exists_firstAtom_eq e hb.lt.not_ge
    rw [hxa, h]
    refine key hq (hqb.trans hbz) (fun h => hqa (h.trans le_sup_left)) ?_
    rintro rfl
    exact hqa le_sup_right
  · have hpb : ¬ p ≤ b := fun h =>
      hne ((hb.eq_or_eq le_sup_left (sup_le hb.le h)).resolve_left
        (covBy_sup_of_isAtom hp hpx).ne').symm
    obtain ⟨q, hq, hqb, hqx, h⟩ := exists_firstAtom_eq e hb.lt.not_ge
    have hlt : e p < e q := key hq (hqb.trans hbz) hqx (by rintro rfl; exact hpb hqb)
    rw [hxa, h]
    refine ⟨hlt, fun d _ => ?_⟩
    obtain ⟨l, hl, hl'⟩ := exists_label_le e hp hpz hpb d
    exact ⟨l, hl, fun h => absurd (h.trans_le hl') hlt.not_gt⟩

end Label

variable [BoundedOrder L] [Finite L] [IsAtomistic L] [IsUpperModularLattice L]

variable (L) in
/-- **The proper part of a finite geometric lattice is shellable.** -/
theorem isNonpureShellable_orderComplex_geometricLattice [Nonempty {x : L // x ≠ ⊥ ∧ x ≠ ⊤}] :
    IsNonpureShellable (orderComplex {x : L // x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin L
  exact isNonpureShellable_orderComplex_of_hasImprovements exists_eq_subtype_iff
    (isELLabeling_firstAtom (Fin.val_injective.comp e.injective)).hasImprovements

/-- **The homotopy type of a geometric lattice** (Folkman, Björner). Let `L` be a finite geometric
lattice whose top element has height `n`, and let `L` have elements different from `⊥` and `⊤`. The
order complex of the poset of these elements is homotopy equivalent to a wedge of `|μ ⊥ ⊤|` spheres
of dimension `n - 2`. -/
theorem nonempty_homotopyEquiv_sphereWedge_geometricLattice [LocallyFiniteOrder L] [DecidableEq L]
    [Nonempty {x : L // x ≠ ⊥ ∧ x ≠ ⊤}] {n : ℕ} (hn : Order.height (⊤ : L) = n) :
    Nonempty (Nerve.Poly (orderComplex {x : L // x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex ≃ₕ
      TopCat.sphereWedge.{u} fun _ : ULift.{u} (Fin (IncidenceAlgebra.mu ℤ (⊥ : L) ⊤).natAbs) =>
        n - 2) := by
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin L
  have h := (isELLabeling_firstAtom (Fin.val_injective.comp e.injective)).hasImprovements
  have hlen : ∀ c : SaturatedChain (⊥ : L) ⊤, c.1.length = n := fun c => by
    have := height_eq_length c.2
    rw [hn] at this
    exact_mod_cast this.symm
  have hf : Finite (SaturatedChain (⊥ : L) ⊤) := by
    obtain ⟨m, e, -⟩ := exists_equiv_fin_lexPrec fun c : SaturatedChain (⊥ : L) ⊤ =>
      c.1.labels (edgeLabeling (firstAtom fun x => (e x : ℕ)))
    exact .of_equiv _ e
  have hmu := mu_bot_top_eq_finsum_mediocre
    (let ⟨x⟩ := ‹Nonempty {x : L // x ≠ ⊥ ∧ x ≠ ⊤}›; ⟨x.1, x.2⟩) h
  have := Fintype.ofFinite
    {c : SaturatedChain (⊥ : L) ⊤ // IsMediocre (edgeLabeling (firstAtom fun x => (e x : ℕ))) c.1}
  simp only [Function.comp_def, hlen, finsum_eq_sum_of_fintype, Finset.sum_const, nsmul_eq_mul]
    at hmu
  have hφ := nonempty_homotopyEquiv_sphereWedge_orderComplex exists_eq_subtype_iff h
  rw [show (fun c : {c : SaturatedChain (⊥ : L) ⊤ // IsMediocre _ c.1} => c.1.1.length - 2) =
    fun _ => n - 2 from funext fun c => congrArg (· - 2) (hlen c.1)] at hφ
  obtain ⟨φ⟩ := hφ
  have hcard : (IncidenceAlgebra.mu ℤ (⊥ : L) ⊤).natAbs = Fintype.card {c : SaturatedChain (⊥ : L) ⊤
      // IsMediocre (edgeLabeling (firstAtom fun x => (e x : ℕ))) c.1} := by
    rw [hmu, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, mul_one,
      Finset.card_univ, Int.natAbs_natCast]
  rw [hcard]
  let E := (Equiv.ulift.{u} (α := Fin (Fintype.card {c : SaturatedChain (⊥ : L) ⊤
    // IsMediocre (edgeLabeling (firstAtom fun x => (e x : ℕ))) c.1}))).trans
    (Fintype.equivFin _).symm
  obtain ⟨ψ⟩ := nonempty_sphereWedge_homeomorph E fun _ => n - 2
  exact ⟨φ.trans ψ.symm.toHomotopyEquiv⟩

end TopComb
