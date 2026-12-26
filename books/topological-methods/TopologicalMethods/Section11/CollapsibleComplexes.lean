module

public import TauCeti.AlgebraicTopology.SimplicialComplex.DunceHat
public import TopComb.Carriers.OrderHomotopy
public import TopComb.ComplexClasses.Strictness
public import TopComb.Evasive.DecisionTree
public import TopComb.FaceNumbers.SimplicialSphere
public import TopComb.FiniteSpaces.WeakPoints

/-!
# Section 11: collapsible and nonevasive complexes

A. Björner, *Topological methods*, item 11.1, pp. 1853–1854.

A complex `K` is `R`-acyclic if `IsAcyclicBelow R K m` holds for all `m`: the reduced simplicial
homology of `K` with coefficients in `R` vanishes in all degrees.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TopComb TopComb.Nerve
  TopologicalSpace
open scoped ContinuousMap

namespace TopologicalMethods

variable {ι : Type*} {K L : PreAbstractSimplicialComplex ι}

/-! ### Elementary collapses -/

/-- **11.1** (p. 1853), elementary collapses: `L` arises from `K` by an elementary collapse if and
only if there are faces `σ ⊂ τ` of `K` such that `σ` is a proper face of no other face of `K`, and
`L = K ∖ {σ, τ}`. -/
theorem item_11_1_elementaryCollapse : ElementaryCollapsesTo K L ↔
    ∃ σ ∈ K, ∃ τ ∈ K, σ ⊂ τ ∧ (∀ ρ ∈ K, σ ⊂ ρ → ρ = τ) ∧ L.faces = K.faces \ {σ, τ} := by
  constructor
  · intro h
    obtain ⟨σ, τ, hf, -, hL⟩ := h.exists_pair
    refine ⟨σ, hf.lower_mem, τ, hf.upper_mem, hf.lower_ssubset_upper, fun ρ hρ hσρ =>
      (hf.eq_lower_or_eq_upper hρ hσρ.subset).resolve_left hσρ.ne', Set.ext fun ω => ?_⟩
    change ω ∈ L ↔ ω ∈ K ∧ ¬ (ω = σ ∨ ω = τ)
    rw [hL, not_or]
  · rintro ⟨σ, hσ, τ, hτ, hστ, h, hL⟩
    have hf : IsFreePair K σ τ := ⟨hσ, hτ, hστ, fun ρ hρ hσρ =>
      hσρ.eq_or_ssubset.imp Eq.symm (h ρ hρ)⟩
    refine .of_isFreePair hf (SetLike.ext fun ω => ?_)
    rw [mem_deletion, mem_deletion_of_isFreePair _ hf, ← not_or]
    change ω ∈ L.faces ↔ _
    rw [hL]
    rfl

/-- **11.1** (p. 1853): an elementary collapse does not change the homotopy type. -/
theorem item_11_1_elementaryCollapse_homotopyEquiv (h : ElementaryCollapsesTo K L) :
    Nonempty (Poly L ≃ₕ Poly K) :=
  (nonempty_homotopyEquiv_of_collapsesTo (.single h)).map (·.symm)

/-- **11.1** (p. 1853), collapsible complexes: `K` can be reduced to a point by a finite sequence of
elementary collapses. -/
theorem item_11_1_collapsible :
    Collapsible K ↔ ∃ v, Relation.ReflTransGen ElementaryCollapsesTo K (point v) := by
  refine collapsible_iff.trans (exists_congr fun v => ⟨fun h => ?_, fun h => ?_⟩)
  · exact h.trans_induction_on (fun _ => .refl) (fun h => .single h) fun _ _ h h' => h.trans h'
  · generalize point v = L at h
    induction h with
    | refl => exact .refl K
    | tail _ h ih => exact ih.tail h

/-! ### Nonevasive complexes -/

/-- **11.1** (p. 1853), nonevasive complexes: `K` is nonevasive if and only if it is a single
vertex, or if the link and the deletion of some vertex `x` are nonevasive. The class `IsNonevasive`
is the least one with this property. -/
theorem item_11_1_nonevasive [DecidableEq ι] : IsNonevasive K ↔ (∃ v, K = point v) ∨
    ∃ x, {x} ∈ K ∧ IsNonevasive (link K {x}) ∧ IsNonevasive (deletion K {x}) :=
  isNonevasive_iff.trans (or_congr_right (exists_congr fun _ => and_congr_right fun _ => and_comm))

/-- **11.1** (p. 1853), the least class: a property of complexes that holds for single vertices, and
that passes from the link and the deletion of a vertex to the complex, holds for all nonevasive
complexes. -/
theorem item_11_1_nonevasive_induction [DecidableEq ι] {P : PreAbstractSimplicialComplex ι → Prop}
    (h₁ : ∀ v, P (point v))
    (h₂ : ∀ K x, {x} ∈ K → P (link K {x}) → P (deletion K {x}) → P K) (h : IsNonevasive K) :
    P K :=
  h.induction h₁ fun K v _ hlink hd hl => h₂ K v hlink.singleton_mem hl hd

/-- **11.1** (p. 1853), nonevasive complexes and decision trees: let the vertices of `K` lie in a
finite nonempty set `ι`. Then `K` is nonevasive if and only if some strategy decides, for all
`F ⊆ ι`, with less than `card ι` questions of the type "is `x ∈ F`?" whether `F` is a face of `K`.
The empty set counts as a face. -/
theorem item_11_1_nonevasive_iff_decisionTree [DecidableEq ι] [Finite ι] [Nonempty ι] :
    IsNonevasive K ↔ ∃ T : DecisionTree ι Bool,
      (∀ F : Finset ι, T.run (F : Set ι) = true ↔ F = ∅ ∨ F ∈ K) ∧
        ∀ F : Finset ι, T.queries (F : Set ι) < Nat.card ι := by
  rw [isNonevasive_iff_decidedWithin]
  have hpos : 0 < Nat.card ι := Nat.card_pos
  exact exists_congr fun T => and_congr Iff.rfl (forall_congr' fun F =>
    (Nat.le_sub_one_iff_lt hpos))

/-! ### The implications -/

/-- **11.1** (p. 1853): a finite cone is nonevasive. -/
theorem item_11_1_cone_nonevasive [DecidableEq ι] {c : ι} (h : IsCone K c) (hK : K.faces.Finite) :
    IsNonevasive K :=
  .of_isCone h hK

/-- **11.1** (p. 1853), the converse is false: the path with four vertices is nonevasive, but not a
cone. -/
theorem item_11_1_nonevasive_not_cone :
    IsNonevasive ComplexClasses.pathFour ∧ ∀ v, ¬ IsCone ComplexClasses.pathFour v :=
  ⟨ComplexClasses.isNonevasive_pathFour, ComplexClasses.not_isCone_pathFour⟩

/-- **11.1** (p. 1853): nonevasive complexes are collapsible. -/
theorem item_11_1_nonevasive_collapsible (h : IsNonevasive K) : Collapsible K := by
  classical
  exact h.collapsible

/-- **11.1** (p. 1853): collapsible complexes are contractible. -/
theorem item_11_1_collapsible_contractible (h : Collapsible K) : ContractibleSpace (Poly K) :=
  contractibleSpace_poly_of_collapsible h

/-- **11.1** (p. 1853), the converse is false: the dunce hat is contractible, but not collapsible.
-/
theorem item_11_1_contractible_not_collapsible :
    ContractibleSpace (Poly dunceHat.toPreAbstractSimplicialComplex) ∧
      ¬ Collapsible dunceHat.toPreAbstractSimplicialComplex :=
  ⟨Carriers.contractibleSpace_poly_self_iff.2 contractibleSpace_realization_dunceHat,
    not_collapsible_dunceHat⟩

/-- **11.1** (p. 1853): contractible complexes are `ℤ`-acyclic. -/
theorem item_11_1_contractible_acyclic [Small.{0} ι] (h : ContractibleSpace (Poly K)) (m : ℕ) :
    IsAcyclicBelow ℤ K m :=
  (isAcyclicBelow_of_isConnBelow (IsConnBelow.of_contractibleSpace m)).mono (Nat.le_succ m)

/-- **11.1** (p. 1853): a `ℤ`-acyclic complex is `k`-acyclic for every field `k`; this holds for
every commutative ring. -/
theorem item_11_1_acyclic_of_int {k : Type*} [CommRing k] (h : ∀ m, IsAcyclicBelow ℤ K m) (m : ℕ) :
    IsAcyclicBelow k K m :=
  (h m).of_int

/-- **11.1** (p. 1853): a finite complex that is `k`-acyclic for some field `k` is `ℚ`-acyclic. -/
theorem item_11_1_acyclic_rat_of_field (hK : K.faces.Finite) {k : Type*} [Field k]
    (h : ∀ m, IsAcyclicBelow k K m) (m : ℕ) : IsAcyclicBelow ℚ K m :=
  (h m).of_field hK ℚ

/-- **11.1** (p. 1853): the reduced Euler characteristic of a finite `ℚ`-acyclic complex is `0`. -/
theorem item_11_1_reducedEulerChar (hK : K.faces.Finite) (h : ∀ m, IsAcyclicBelow ℚ K m) :
    K.reducedEulerChar = 0 := by
  have := FaceNumbers.one_sub_eulerChar_eq_zero hK h
  rw [reducedEulerChar_def]
  omega

/-- **11.1** (p. 1853): a finite complex is `ℤ`-acyclic if and only if it is `ℤ_p`-acyclic for all
prime numbers `p`. -/
theorem item_11_1_acyclic_int_iff (hK : K.faces.Finite) : (∀ m, IsAcyclicBelow ℤ K m) ↔
    ∀ p : ℕ, p.Prime → ∀ m, IsAcyclicBelow (ZMod p) K m :=
  ⟨fun h p hp m => (Coefficients.isAcyclicBelow_int_iff hK).1 (h m) p hp,
    fun h m => (Coefficients.isAcyclicBelow_int_iff hK).2 fun p hp => h p hp m⟩

/-- **11.1** (p. 1853), dependence on the coefficients: the
projective plane with six vertices is `k`-acyclic exactly for the fields `k` of characteristic
different from `2`. In particular it is `ℚ`-acyclic and `ℤ_3`-acyclic, but not `ℤ`-acyclic and not
`ℤ_2`-acyclic. -/
theorem item_11_1_acyclic_projectivePlane :
    (∀ (k : Type) [Field k], (∀ m, IsAcyclicBelow k MonomialIdeals.projectivePlaneSix m) ↔
      (2 : k) ≠ 0) ∧ ¬ ∀ m, IsAcyclicBelow ℤ MonomialIdeals.projectivePlaneSix m := by
  refine ⟨fun k _ => ?_, fun h => ?_⟩
  · rw [ComplexClasses.forall_isAcyclicBelow_projectivePlaneSix_iff, isUnit_iff_ne_zero]
  · have := ComplexClasses.forall_isAcyclicBelow_projectivePlaneSix_iff.1 h
    rw [Int.isUnit_iff] at this
    omega

/-- **11.1** (p. 1853), the easy direction of the theorem of Whitehead: complexes that can be
transformed into each other by elementary collapses and anticollapses are homotopy equivalent. -/
theorem item_11_1_whitehead_homotopyEquiv (h : FormalDeformation K L) :
    Nonempty (Poly K ≃ₕ Poly L) :=
  h.nonempty_homotopyEquiv

/-! ### Dismantlable and directed posets -/

section Posets

variable {P : Type*} [PartialOrder P]

/-- **11.1** (p. 1854), irreducible elements: `x` is irreducible in the poset `P` if `P_{>x}` has a
least element or `P_{<x}` has a greatest element. -/
theorem item_11_1_irreducible (x : P) : FiniteSpaces.IsBeatPoint (Set.univ : Set P) x ↔
    (∃ a, IsLeast (Set.Ioi x) a) ∨ ∃ a, IsGreatest (Set.Iio x) a := by
  simp only [FiniteSpaces.IsBeatPoint, FiniteSpaces.IsDownBeatPoint, FiniteSpaces.IsUpBeatPoint,
    Set.mem_univ, true_and]
  exact or_comm

/-- **11.1** (p. 1854), dismantlable posets: `P` is dismantlable if successive removal of
irreducible elements leads to a poset with one element. The elements that are irreducible in the
subposet `A` are the beat points of `A`. -/
theorem item_11_1_dismantlable : FiniteSpaces.IsDismantlable (Set.univ : Set P) ↔ ∃ x : P,
    Relation.ReflTransGen (fun A B : Set P => ∃ y, FiniteSpaces.IsBeatPoint A y ∧ B = A \ {y})
      Set.univ {x} :=
  Iff.rfl

/-- **11.1** (p. 1854): the order complex of a finite dismantlable poset is nonevasive. -/
theorem item_11_1_dismantlable_nonevasive [Finite P]
    (h : FiniteSpaces.IsDismantlable (Set.univ : Set P)) :
    IsNonevasive (AbstractSimplicialComplex.orderComplex P).toPreAbstractSimplicialComplex := by
  classical
  have := h.isNonevasive Set.finite_univ
  rwa [fullSub_univ] at this

/-- **11.1** (p. 1854): a nonempty directed poset is contractible. The poset need not be finite. -/
theorem item_11_1_directed_contractible [Nonempty P] (h : ∀ x y : P, ∃ z, x ≤ z ∧ y ≤ z) :
    ContractibleSpace (AbstractSimplicialComplex.orderComplex P).Realization :=
  have : IsDirectedOrder P := ⟨h⟩
  Carriers.contractibleSpace_orderComplex_of_isDirected

end Posets

end TopologicalMethods
