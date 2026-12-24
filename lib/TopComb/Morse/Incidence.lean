module

public import TopComb.Morse.AlgebraicPoset
public import TopComb.Morse.IncidenceChains
public import TopComb.Morse.RegularComplex
public import TauCeti.AlgebraicTopology.Cellular.Comparison

@[expose] public section

/-!
# Discrete Morse theory: the incidence numbers of the Morse complex

Let `M` be an acyclic matching on the cells of a finite CW complex `C` such that all matched pairs
are regular; for a finite regular CW complex this holds for every acyclic matching. The main theorem
of discrete Morse theory gives a CW complex `W` that is homotopy equivalent to `C` and whose cells
correspond to the critical cells of `M`. This module computes the cellular boundary of `W`: the
incidence number `[t : s]` of two critical cells in `W` is

  `∑ w(c)`, over the alternating paths `c = (s ≻ a₁ ≺ M.up a₁ ≻ a₂ ≺ ⋯ ≺ M.up aₙ ≻ t)`,

where `w(c)` is `(-1)ⁿ` times the product of the incidence numbers of the descending edges, divided
by the product of the incidence numbers of the matched pairs. The path with `n = 0` is included if
`t` is a face of `s`. The orientations of the cells of `W` are given by the homotopy equivalence
`h : C ≃ₕ W`, which carries characteristic maps of critical cells to characteristic maps.

## Main results

* `TopComb.PosetMatching.IsAcyclic.exists_isMorseMap`: the existence of `W` and `h`.
* `TopComb.IsMorseMap.incidence_eq`: the path sum, over every commutative ring.
* `TopComb.IsMorseMap.incidence_eq_finsum_sigma`: the path sum for paths in the covering relation of
  the poset of cells, given by sequences `a₁, …, aₙ`.
* `TopComb.IsMorseMap.incidence_eq_finsum_of_mul_self`: the same without inverses, for rings such
  that the incidence numbers of the matched pairs have square one.
* `TopComb.CellPoset.IsRegularPair.incidence_mul_self`: this holds for rings in which all units have
  square one, such as the integers.
* `TopComb.IsMorseMap.isoMorseComplex`: the cellular chain complex of `W` is the Morse complex of
  the cellular chain complex of `C` (`TopComb.PosetMatching.IsMorse.morseComplex`).
* `TopComb.CellPoset.singularHomologyIsoMorseComplex`: the singular homology of `C` is the homology
  of the Morse complex.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Theorem 11.13, p. 189.
* R. Forman, *Morse theory for cell complexes*, Adv. Math. 134 (1998), 90–145, Section 8.
-/

noncomputable section

open Set Metric Topology Topology.RelCWComplex TauCeti CategoryTheory Finsupp
open scoped ContinuousMap

namespace TopComb

open AlgebraicMorse CellPoset

universe u v

/-! ### Alternating paths -/

namespace PosetMatching

variable {P : Type u} [PartialOrder P] {M : PosetMatching P} {R : Type v} [CommRing R]
  {w : P → P → R}

/-- An element with square one is its own inverse. -/
theorem ringInverse_eq_self {r : R} (h : r * r = 1) : Ring.inverse r = r :=
  ((mul_one _).symm.trans (congrArg _ h.symm)).trans
    (Ring.inverse_mul_cancel_left _ r (.of_mul_eq_one _ h))

/-- If the weights of the matched pairs have square one, then the weight of an alternating path is
the product of the weights of all its edges with the sign `(-1)ⁿ`; no inverses are needed. -/
theorem pathWeight_eq_of_mul_self (hw : ∀ a ∈ M.lower, w (M.up a) a * w (M.up a) a = 1) {s t : P}
    {l : List P} (hl : ∀ a ∈ l, a ∈ M.lower) : M.pathWeight w s l t =
      (-1) ^ l.length * (List.zipWith w (s :: l.map M.up) (l ++ [t])).prod *
        (l.map fun a => w (M.up a) a).prod := by
  have h : (l.map fun a => w (M.up a) a).prod * (l.map fun a => w (M.up a) a).prod = 1 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, mul_mul_mul_comm, hw a (hl a List.mem_cons_self), one_mul]
      exact ih fun a ha => hl a (List.mem_cons_of_mem _ ha)
  rw [pathWeight, ringInverse_eq_self h]

/-- **Paths in the covering relation.** Suppose that `w x y ≠ 0` only if `x` covers `y`. Then the
sum over the alternating paths for the weights `w` is the sum over all sequences `a₁, …, aₙ` of
distinct lower elements such that `s ≻ a₁`, `M.up aᵢ ≻ aᵢ₊₁` and `M.up aₙ ≻ t` in the covering
relation: the other sequences have weight zero. -/
theorem finsum_isAlternatingPath_eq_finsum_covBy (hw : ∀ x y, w x y ≠ 0 → y ⋖ x) (s t : P) :
    ∑ᶠ l ∈ {l | M.IsAlternatingPath w s l t}, M.pathWeight w s l t =
      ∑ᶠ l ∈ {l : List P | (∀ a ∈ l, a ∈ M.lower) ∧ l.Nodup ∧
        List.Forall₂ (fun x y => y ⋖ x) (s :: l.map M.up) (l ++ [t])}, M.pathWeight w s l t := by
  rw [← finsum_mem_inter_support, ← finsum_mem_inter_support _ {l : List P | _ ∧ _}]
  refine congrArg (fun S : Set (List P) => ∑ᶠ l ∈ S, M.pathWeight w s l t) (Set.ext fun l => ?_)
  refine and_congr_left fun hl => ⟨fun h => ⟨h.1, h.2.1, h.2.2.imp hw⟩, fun h => ⟨h.1, h.2.1, ?_⟩⟩
  have hprod : (List.zipWith w (s :: l.map M.up) (l ++ [t])).prod ≠ 0 := fun h0 =>
    hl (show M.pathWeight w s l t = 0 by rw [pathWeight, h0, mul_zero, zero_mul])
  have key : ∀ {l₁ l₂ : List P}, List.Forall₂ (fun x y => y ⋖ x) l₁ l₂ →
      (List.zipWith w l₁ l₂).prod ≠ 0 → List.Forall₂ (fun x y => w x y ≠ 0) l₁ l₂ := by
    intro l₁ l₂ h
    induction h with
    | nil => exact fun _ => .nil
    | cons h _ ih =>
      intro h0
      rw [List.zipWith_cons_cons, List.prod_cons] at h0
      exact .cons (left_ne_zero_of_mul h0) (ih (right_ne_zero_of_mul h0))
  exact key h.2.2 hprod

open Classical in
/-- **Paths as sequences.** Suppose that `w x y ≠ 0` only if `x` covers `y`. Then the sum over the
alternating paths for the weights `w` is the sum over all `n` and all injective sequences
`a : Fin n → P` of lower elements such that `s ≻ a 0`, `M.up (a i) ≻ a (i + 1)` and
`M.up (a (n - 1)) ≻ t` in the covering relation. -/
theorem finsum_isAlternatingPath_eq_finsum_sigma (hw : ∀ x y, w x y ≠ 0 → y ⋖ x) (s t : P) :
    ∑ᶠ l ∈ {l | M.IsAlternatingPath w s l t}, M.pathWeight w s l t =
      ∑ᶠ p ∈ {p : Σ n, Fin n → P | (∀ i, p.2 i ∈ M.lower) ∧ Function.Injective p.2 ∧
        ∀ i : Fin (p.1 + 1), (Fin.snoc p.2 t : Fin (p.1 + 1) → P) i ⋖
          (Fin.cons s fun k => M.up (p.2 k) : Fin (p.1 + 1) → P) i},
        M.pathWeight w s (List.ofFn p.2) t := by
  rw [finsum_isAlternatingPath_eq_finsum_covBy hw]
  refine (finsum_mem_eq_of_bijOn (fun p : Σ n, Fin n → P => List.ofFn p.2) ?_ fun _ _ => rfl).symm
  let v : P → P → ℤ := fun x y => if y ⋖ x then 1 else 0
  have hv : (fun x y => v x y ≠ 0) = fun x y : P => y ⋖ x := by
    funext x y
    by_cases h : y ⋖ x <;> simp [v, h]
  have hv' : ∀ x y, v x y ≠ 0 ↔ y ⋖ x := fun x y => iff_of_eq (congrFun (congrFun hv x) y)
  have key : ∀ p : Σ n, Fin n → P, ((∀ a ∈ List.ofFn p.2, a ∈ M.lower) ∧ (List.ofFn p.2).Nodup ∧
      List.Forall₂ (fun x y => y ⋖ x) (s :: (List.ofFn p.2).map M.up) (List.ofFn p.2 ++ [t])) ↔
      (∀ i, p.2 i ∈ M.lower) ∧ Function.Injective p.2 ∧
        ∀ i : Fin (p.1 + 1), (Fin.snoc p.2 t : Fin (p.1 + 1) → P) i ⋖
          (Fin.cons s fun k => M.up (p.2 k) : Fin (p.1 + 1) → P) i := fun p => by
    have h := isAlternatingPath_ofFn (M := M) (w := v) (s := s) (t := t) (a := p.2)
    simp only [hv'] at h
    rw [IsAlternatingPath, hv] at h
    exact h
  refine ⟨fun p hp => (key p).mpr hp, List.equivSigmaTuple.symm.injective.injOn, fun l hl => ?_⟩
  obtain ⟨p, rfl⟩ := List.equivSigmaTuple.symm.surjective l
  exact ⟨p, (key p).mp hl, rfl⟩

end PosetMatching

/-! ### The main theorem -/

section Main

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
  {M : PosetMatching (CellPoset C)}

/-- If all units of the ring have square one, for instance for the integers, then the incidence
number of a regular pair has square one. -/
theorem CellPoset.IsRegularPair.incidence_mul_self {R : Type u} [CommRing R]
    (hR : ∀ r : Rˣ, r * r = 1) {a b : CellPoset C} (h : IsRegularPair a b) (hab : a ⋖ b) :
    incidence R a b * incidence R a b = 1 := by
  obtain ⟨r, hr⟩ := h.isUnit_incidence (R := R) hab
  rw [← hr, ← Units.val_mul, hR, Units.val_one]

/-- An acyclic matching with regular pairs on the cells of a finite CW complex satisfies the
conditions of algebraic Morse theory for the cellular boundary, over every commutative ring. -/
theorem PosetMatching.IsAcyclic.isMorse_boundary [RelCWComplex.Finite C] (hM : M.IsAcyclic)
    (hreg : ∀ a ∈ M.lower, IsRegularPair a (M.up a)) (R : Type u) [CommRing R] :
    M.IsMorse (boundary C R) :=
  .of_finite hM (fun x y h => lt_of_incidence_ne_zero (R := R) (weight_boundary R x y ▸ h))
    (fun a ha => weight_boundary R (M.up a) a ▸ (hreg a ha).isUnit_incidence (M.covBy_up ha))
    (toFinite _)

namespace IsMorseMap

variable {W : Type u} [TopologicalSpace W] [T2Space W] [CWComplex (univ : Set W)] {h : C(C, W)}
  {j : ∀ c ∈ M.critical, RelCWComplex.cell (univ : Set W) c.dim} (hh : IsMorseMap M h j)
  {R : Type u} [CommRing R]
include hh

/-- **Incidence numbers in the target of a Morse map.** Let `s` and `t` be critical cells. The
incidence number of the corresponding cells of `W` is the sum of the weights of the alternating
paths from `s` to `t`. -/
theorem incidence_eq (hM : M.IsMorse (boundary C R)) (s t : M.critical) :
    incidence R (hh.cellPosetEquiv t) (hh.cellPosetEquiv s) =
      ∑ᶠ l ∈ {l | M.IsAlternatingPath (fun x y => incidence R y x) (s : CellPoset C) l t},
        M.pathWeight (fun x y => incidence R y x) s l t := by
  have hw : weight (boundary C R) = fun x y => incidence R y x := by
    funext x y
    exact weight_boundary R x y
  rw [← hh.weight_totalDifferential_criticalBasis R, hh.totalDifferential_eq_morseDifferential R hM,
    hM.morseDifferential_apply, hw]

/-- **Incidence numbers in the target of a Morse map, with paths in the covering relation.** The sum
is over all `n` and all sequences `a` of `n` distinct lower elements of matched pairs, such that
`s ≻ a 0`, `M.up (a i) ≻ a (i + 1)` and `M.up (a (n - 1)) ≻ t` in the poset of cells. -/
theorem incidence_eq_finsum_sigma (hM : M.IsMorse (boundary C R)) (s t : M.critical) :
    incidence R (hh.cellPosetEquiv t) (hh.cellPosetEquiv s) =
      ∑ᶠ p ∈ {p : Σ n, Fin n → CellPoset C | (∀ i, p.2 i ∈ M.lower) ∧ Function.Injective p.2 ∧
        ∀ i : Fin (p.1 + 1), (Fin.snoc p.2 (t : CellPoset C) : Fin (p.1 + 1) → CellPoset C) i ⋖
          (Fin.cons (s : CellPoset C) fun k => M.up (p.2 k) : Fin (p.1 + 1) → CellPoset C) i},
        (-1) ^ p.1 * (∏ i : Fin (p.1 + 1),
          incidence R ((Fin.snoc p.2 (t : CellPoset C) : Fin (p.1 + 1) → CellPoset C) i)
            ((Fin.cons (s : CellPoset C) fun k => M.up (p.2 k) : Fin (p.1 + 1) → CellPoset C) i)) *
          Ring.inverse (∏ i, incidence R (p.2 i) (M.up (p.2 i))) := by
  rw [hh.incidence_eq hM, PosetMatching.finsum_isAlternatingPath_eq_finsum_sigma
    fun x y h => covBy_of_incidence_ne_zero h]
  simp only [PosetMatching.pathWeight_ofFn]

/-- **Incidence numbers in the target of a Morse map, without inverses.** If the incidence numbers
of the matched pairs have square one, then the weight of a path is the product of the incidence
numbers of all its edges, with the sign `(-1)ⁿ`. -/
theorem incidence_eq_finsum_of_mul_self (hM : M.IsMorse (boundary C R))
    (hR : ∀ a ∈ M.lower, incidence R a (M.up a) * incidence R a (M.up a) = 1) (s t : M.critical) :
    incidence R (hh.cellPosetEquiv t) (hh.cellPosetEquiv s) =
      ∑ᶠ p ∈ {p : Σ n, Fin n → CellPoset C | (∀ i, p.2 i ∈ M.lower) ∧ Function.Injective p.2 ∧
        ∀ i : Fin (p.1 + 1), (Fin.snoc p.2 (t : CellPoset C) : Fin (p.1 + 1) → CellPoset C) i ⋖
          (Fin.cons (s : CellPoset C) fun k => M.up (p.2 k) : Fin (p.1 + 1) → CellPoset C) i},
        (-1) ^ p.1 * (∏ i : Fin (p.1 + 1),
          incidence R ((Fin.snoc p.2 (t : CellPoset C) : Fin (p.1 + 1) → CellPoset C) i)
            ((Fin.cons (s : CellPoset C) fun k => M.up (p.2 k) : Fin (p.1 + 1) → CellPoset C) i)) *
          ∏ i, incidence R (p.2 i) (M.up (p.2 i)) := by
  rw [hh.incidence_eq_finsum_sigma hM]
  refine finsum_mem_congr rfl fun p hp => ?_
  have h : (∏ i, incidence R (p.2 i) (M.up (p.2 i))) *
      ∏ i, incidence R (p.2 i) (M.up (p.2 i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hR _ (hp.1 i)
  rw [PosetMatching.ringInverse_eq_self h]

/-- **The cellular chain complex of the target of a Morse map is the Morse complex.** The basis
elements of the cells correspond to the critical cells. -/
def isoMorseComplex (hM : M.IsMorse (boundary C R)) :
    cellularChainComplex (univ : Set W) (ModuleCat.of R R) ≅
      hM.morseComplex (isDifferential_boundary R) :=
  isoFreeComplex _ (hh.criticalBasis R) ≪≫ eqToIso (by
    unfold PosetMatching.IsMorse.morseComplex
    congr 1
    exact hh.totalDifferential_eq_morseDifferential R hM)

end IsMorseMap

/-- **The main theorem of discrete Morse theory, with incidence numbers.** Let `C` be a finite CW
complex and let `M` be an acyclic matching on its cells such that all matched pairs are regular.
There are a finite CW complex `W` and a cellular homotopy equivalence `h : C ≃ₕ W` that is a Morse
map: the cells of `W` correspond to the critical cells of `M`, such that `h` carries characteristic
maps to characteristic maps. By `TopComb.IsMorseMap.incidence_eq` the incidence numbers of `W` are
sums over alternating paths. -/
theorem PosetMatching.IsAcyclic.exists_isMorseMap [RelCWComplex.Finite C] (hM : M.IsAcyclic)
    (hreg : ∀ a ∈ M.lower, IsRegularPair a (M.up a)) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W))
      (h : C ≃ₕ W) (j : ∀ c ∈ M.critical, RelCWComplex.cell (univ : Set W) c.dim),
      RelCWComplex.Finite (univ : Set W) ∧ IsMorseMap M h.toFun j := by
  have key := hM.hasMorseModel (E := ⊤) (fun _ _ => iff_of_true trivial trivial) (toFinite _) hreg
  have hc : cells (⊤ : CWComplex.Subcomplex C) ∩ M.critical = M.critical :=
    inter_eq_right.mpr fun _ _ => trivial
  rw [hc, Topology.RelCWComplex.Subcomplex.coe_top] at key
  obtain ⟨W, _, _, _, h, j, hh⟩ := key
  refine ⟨W, inferInstance, inferInstance, inferInstance, h, j, ?_, hh⟩
  exact RelCWComplex.finite_of_finite_cells
    (.of_equiv _ ((Equiv.ofBijective _ hh.bijective).trans sigmaEquiv))

/-- **The singular homology of a CW complex is the homology of the Morse complex** of its cellular
chain complex, for every matching that satisfies the conditions of algebraic Morse theory. -/
def CellPoset.singularHomologyIsoMorseComplex {R : Type u} [CommRing R]
    (hM : M.IsMorse (boundary C R)) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} R) n).obj
      (ModuleCat.of R R)).obj (TopCat.of C) ≅
        (hM.morseComplex (isDifferential_boundary R)).homology n :=
  (cellularSingularHomologyIsoOfCWComplex C (ModuleCat.of R R) n).symm ≪≫
    PosetMatching.IsMorse.homologyIsoOfBasis _ (chainBasis C R) hM n

end Main

end TopComb
