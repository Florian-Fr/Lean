module

public import TopComb.CohenMacaulay.GeometricLatticeProperPart
public import TopComb.LexShelling.Products

/-!
# Semimodular lattices are shellable and Cohen–Macaulay

Let `L` be a finite upper semimodular lattice. If the rank of `L` is `d + 2`, the order complex of
the elements different from `⊥` and `⊤` is shellable of dimension `d`, and it is homotopy
Cohen–Macaulay. The lattice is not required to be atomistic; for geometric lattices see
`TopComb.CohenMacaulay.GeometricLatticeProperPart`.

* `TopComb.ComplexClasses.isShellable_orderComplex_of_isUpperModularLattice`: shellability;
* `TopComb.ComplexClasses.isHomotopyCohenMacaulay_orderComplex_of_isUpperModularLattice`,
  `TopComb.ComplexClasses.isCohenMacaulay_orderComplex_of_isUpperModularLattice`: the
  Cohen–Macaulay properties.

## References

* A. Björner, *Shellable and Cohen–Macaulay partially ordered sets*, Trans. Amer. Math. Soc. 260
  (1980), 159–183.
* A. Björner, *Topological methods*, Handbook of Combinatorics (1995), 11.10 (iv).
-/

@[expose] public section

open TauCeti TauCeti.AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb.LexShelling

namespace TopComb.ComplexClasses

universe u

variable (L : Type u) [Lattice L] [IsUpperModularLattice L] [BoundedOrder L] [Finite L] {d : ℕ}

/-- **Finite semimodular lattices are shellable**: if the rank is `d + 2`, the order complex of the
proper part is shellable of dimension `d`. -/
theorem isShellable_orderComplex_of_isUpperModularLattice
    (hd : Order.height (⊤ : L) = (d + 2 : ℕ)) :
    (orderComplex {x : L // x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex.IsShellable d := by
  have hne : Nonempty {x : L // x ≠ ⊥ ∧ x ≠ ⊤} := by
    obtain ⟨x, -, hx⟩ := Order.coe_lt_height_iff (x := (⊤ : L)) (n := 1)
      (by rw [hd]; exact ENat.natCast_lt_top _) |>.1 (by rw [hd]; norm_cast; omega)
    refine ⟨x, ?_, ?_⟩
    · rintro rfl
      simp at hx
    · rintro rfl
      rw [hd] at hx
      norm_cast at hx
      omega
  obtain ⟨l₁, l₂, hl, -⟩ := exists_isAtomList (⊥ : L) fun _ => True
  refine isShellable_iff_isNonpureShellable.2
    ⟨((isTotallySemimodular_of_isUpperModularLattice L).isRecursiveAtomOrder
      hl).isNonpureShellable_orderComplex (ι := OrderEmbedding.subtype _) fun x => ?_,
      isPure_orderComplex_of_isUpperModularLattice L hd⟩
  exact ⟨fun ⟨p, hp⟩ => hp ▸ p.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

/-- **Finite semimodular lattices are homotopy Cohen–Macaulay**: this holds for the order complex of
the proper part. -/
theorem isHomotopyCohenMacaulay_orderComplex_of_isUpperModularLattice [DecidableEq L]
    (hd : Order.height (⊤ : L) = (d + 2 : ℕ)) : IsHomotopyCohenMacaulay
      (orderComplex {x : L // x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex :=
  isHomotopyCohenMacaulay_of_isShellable (isShellable_orderComplex_of_isUpperModularLattice L hd)

/-- **Finite semimodular lattices are Cohen–Macaulay** over every ring: this holds for the order
complex of the proper part. -/
theorem isCohenMacaulay_orderComplex_of_isUpperModularLattice [DecidableEq L] {R : Type*}
    [CommRing R] (hd : Order.height (⊤ : L) = (d + 2 : ℕ)) : IsCohenMacaulay R
      (orderComplex {x : L // x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex :=
  isCohenMacaulay_of_isShellable (isShellable_orderComplex_of_isUpperModularLattice L hd)

end TopComb.ComplexClasses
