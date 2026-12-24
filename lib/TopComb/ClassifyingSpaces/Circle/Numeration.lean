module

public import TopComb.TransformationGroups.TwistedBundleNumerable
public import TopComb.TransformationGroups.BorelComparisonNatural
public import Mathlib.Analysis.Complex.Circle

/-!
# Numerations of free circle spaces

A numeration of a circle space `P` is a countable invariant partition of unity on `P` with an
equivariant coordinate `P_n → S¹` on each positive set. It exists as soon as there is an
equivariant map from `P` to Milnor's join. This file descends the partition to the orbit space
`P/S¹` and records the change of coordinates.

* `TopComb.CircleNumeration`, `TopComb.CircleNumeration.nonempty`;
* `TopComb.CircleNumeration.partition`: the partition of unity on the orbit space;
* `TopComb.CircleNumeration.change`: the change of coordinates, with its cocycle rule;
* `TopComb.CircleNumeration.isOpenMap_chart`: the chart `P_n → P/S¹ × S¹` is open.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti

namespace TopComb

variable (P : Type*) [TopologicalSpace P] [MulAction Circle P]

/-- A **numeration** of a circle space: a countable invariant partition of unity, together with an
equivariant circle coordinate on the positive set of each of its members. -/
structure CircleNumeration where
  /-- The partition of unity on the total space. -/
  rho : PartitionOfUnity ℕ P
  rho_smul : ∀ n (g : Circle) x, rho n (g • x) = rho n x
  /-- The equivariant coordinate on the positive set of the `n`-th function. -/
  coord : ∀ n, C({x : P // 0 < rho n x}, Circle)
  coord_smul : ∀ n (g : Circle) x (hx : 0 < rho n (g • x.val)),
    coord n ⟨g • x.val, hx⟩ = g * coord n x

namespace CircleNumeration

variable {P}

/-- A numerable principal circle space has a numeration. -/
theorem nonempty (h : MilnorJoin.IsNumerablePrincipal Circle P) :
    Nonempty (CircleNumeration P) := by
  obtain ⟨π, hi, hs⟩ := MilnorJoin.isNumerablePrincipal_iff.1 h
  choose s he using hs
  exact ⟨⟨π, hi, s, he⟩⟩

/-- A numeration of the product of Milnor's join with a circle space. -/
def ofJoin (X : Type*) [TopologicalSpace X] [MulAction Circle X] :
    CircleNumeration (MilnorJoin Circle × X) :=
  (nonempty BorelComparison.prod_principal).some

variable (N : CircleNumeration P)

/-- The orbit projection. -/
abbrev proj (x : P) : orbitRel.Quotient Circle P := Quotient.mk (orbitRel Circle P) x

/-- The `n`-th coordinate as a function on the total space, with value `1` outside of its domain. -/
def c (n : ℕ) (x : P) : Circle := by
  classical exact if h : 0 < N.rho n x then N.coord n ⟨x, h⟩ else 1

/-- On the positive set the extended coordinate is the coordinate. -/
theorem c_of_pos {n : ℕ} {x : P} (h : 0 < N.rho n x) : N.c n x = N.coord n ⟨x, h⟩ := by
  simp only [c, dite_eq_left h]

/-- The coordinates are equivariant on their domain. -/
theorem c_smul {n : ℕ} {x : P} (h : 0 < N.rho n x) (g : Circle) : N.c n (g • x) = g * N.c n x := by
  have h' : 0 < N.rho n (g • x) := by rwa [N.rho_smul]
  rw [N.c_of_pos h, N.c_of_pos h']
  exact N.coord_smul n g ⟨x, h⟩ h'

/-- The coordinate is continuous on the positive set. -/
theorem continuousOn_c (n : ℕ) : ContinuousOn (N.c n) {x | 0 < N.rho n x} := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (N.coord n).continuous.congr fun x ↦ (N.c_of_pos x.2).symm

/-- The positive sets are open. -/
theorem isOpen_pos (n : ℕ) : IsOpen {x | 0 < N.rho n x} :=
  isOpen_lt continuous_const (N.rho n).continuous

/-- Every point lies in a positive set. -/
theorem exists_pos (x : P) : ∃ n, 0 < N.rho n x := by
  by_contra! h
  have := N.rho.sum_eq_one (mem_univ x)
  rw [finsum_eq_zero_of_forall_eq_zero fun n ↦ le_antisymm (h n) (N.rho.nonneg n x)] at this
  exact zero_ne_one this

include N in
/-- The action of a space with a numeration is free. -/
theorem eq_one_of_smul_eq {g : Circle} {x : P} (h : g • x = x) : g = 1 := by
  obtain ⟨n, hn⟩ := N.exists_pos x
  have := N.c_smul hn g
  rw [h] at this
  exact (mul_eq_right.1 this.symm)

/-- The `n`-th function on the orbit space. -/
def weight (n : ℕ) : C(orbitRel.Quotient Circle P, ℝ) where
  toFun := Quotient.lift (N.rho n) fun _ y ⟨g, hg⟩ ↦ by rw [← hg]; exact N.rho_smul n g y
  continuous_toFun := (N.rho n).continuous.quotient_lift _

/-- The function on the orbit space at the orbit of `x`. -/
@[simp] theorem weight_proj (n : ℕ) (x : P) : N.weight n (proj x) = N.rho n x := rfl

/-- The coordinate domain on the orbit space. -/
def base (n : ℕ) : Set (orbitRel.Quotient Circle P) := {b | 0 < N.weight n b}

/-- The orbit of `x` lies in the `n`-th chart if and only if the
`n`-th function is positive at `x`. -/
@[simp] theorem proj_mem_base {n : ℕ} {x : P} : proj x ∈ N.base n ↔ 0 < N.rho n x := Iff.rfl

/-- The charts of the orbit space are open. -/
theorem isOpen_base (n : ℕ) : IsOpen (N.base n) :=
  isOpen_lt continuous_const (N.weight n).continuous

/-- The charts cover the orbit space. -/
theorem exists_mem_base (b : orbitRel.Quotient Circle P) : ∃ n, b ∈ N.base n :=
  Quotient.inductionOn b N.exists_pos

section Partition

variable [ContinuousConstSMul Circle P]

/-- The orbit projection is an open quotient map. -/
theorem isOpenQuotientMap_proj : IsOpenQuotientMap (proj : P → orbitRel.Quotient Circle P) :=
  MulAction.isOpenQuotientMap_quotientMk

/-- The partition of unity on the orbit space. -/
def partition : PartitionOfUnity ℕ (orbitRel.Quotient Circle P) where
  toFun := N.weight
  locallyFinite' b := by
    induction b using Quotient.inductionOn with | _ x
    obtain ⟨U, hU, hfin⟩ := N.rho.locallyFinite x
    refine ⟨proj '' U, isOpenQuotientMap_proj.isOpenMap.image_mem_nhds hU, hfin.subset ?_⟩
    rintro n ⟨_, hb, y, hy, rfl⟩
    exact ⟨y, hb, hy⟩
  nonneg' n b := Quotient.inductionOn b fun x ↦ N.rho.nonneg n x
  sum_eq_one' b _ := Quotient.inductionOn b fun x ↦ N.rho.sum_eq_one (mem_univ x)
  sum_le_one' b := Quotient.inductionOn b fun x ↦ N.rho.sum_le_one x

/-- The functions of the partition of unity on the orbit space. -/
@[simp] theorem partition_apply (n : ℕ) (b) : N.partition n b = N.weight n b := rfl

/-- The chart `x ↦ ([x], c_n(x))` on a coordinate domain is an open map: open subsets of the
domain have open image in `P/S¹ × S¹`. -/
theorem isOpen_image_chart [ContinuousSMul Circle P] (n : ℕ) {W : Set P} (hW : IsOpen W)
    (hn : ∀ x ∈ W, 0 < N.rho n x) : IsOpen ((fun x ↦ (proj x, N.c n x)) '' W) := by
  let D : Set P := {x | 0 < N.rho n x}
  let a : D × Circle → P := fun z ↦ (z.2 / N.c n z.1) • z.1.1
  have ha : Continuous a :=
    (continuous_snd.div' ((continuousOn_iff_continuous_domRestrict.1 (N.continuousOn_c n)).comp
      continuous_fst)).smul (continuous_subtype_val.comp continuous_fst)
  have ho : IsOpenMap (Prod.map (fun x : D ↦ proj x.1) (id : Circle → Circle)) :=
    (isOpenQuotientMap_proj.isOpenMap.comp (N.isOpen_pos n).isOpenMap_subtype_val).prodMap .id
  convert ho _ (hW.preimage ha) using 1
  ext ⟨b, z⟩
  constructor
  · rintro ⟨x, hx, hxz⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hxz
    exact ⟨(⟨x, hn x hx⟩, N.c n x), show (_ / _) • x ∈ W by rwa [div_self', one_smul], rfl⟩
  · rintro ⟨⟨⟨x, hxD⟩, w⟩, hw, hxz⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hxz
    refine ⟨_, hw, Prod.ext (Quotient.sound ⟨_, rfl⟩) ?_⟩
    exact (N.c_smul hxD _).trans (div_mul_cancel _ _)

end Partition

/-- The change of coordinates `c_j / c_i` on the orbit space. -/
def change (i j : ℕ) (b : orbitRel.Quotient Circle P) : Circle := N.c j b.out / N.c i b.out

/-- The change of coordinates can be computed at every point of the orbit. -/
theorem change_proj {i j : ℕ} {x : P} (hi : 0 < N.rho i x) (hj : 0 < N.rho j x) :
    N.change i j (proj x) = N.c j x / N.c i x := by
  obtain ⟨g, hg⟩ : ∃ g : Circle, g • x = (proj x).out := Quotient.mk_out (s := orbitRel Circle P) x
  rw [change, ← hg, N.c_smul hi, N.c_smul hj, mul_div_mul_left_eq_div]

/-- The transition function from a chart to itself is `1`. -/
@[simp] theorem change_self (i : ℕ) (b) : N.change i i b = 1 := div_self' _

/-- The cocycle identity of the transition functions. -/
theorem change_mul_change (i j k : ℕ) (b) : N.change j k b * N.change i j b = N.change i k b :=
  div_mul_div_cancel _ _ _

/-- The changes of coordinates are continuous. -/
theorem continuousOn_change (i j : ℕ) : ContinuousOn (N.change i j) (N.base i ∩ N.base j) := by
  refine (isQuotientMap_quotient_mk'.continuousOn_isOpen_iff
    ((N.isOpen_base i).inter (N.isOpen_base j))).2 ?_
  have h : ContinuousOn (fun x ↦ N.c j x / N.c i x)
      ({x | 0 < N.rho i x} ∩ {x | 0 < N.rho j x}) :=
    ((N.continuousOn_c j).mono inter_subset_right).div'
      ((N.continuousOn_c i).mono inter_subset_left)
  exact h.congr fun x hx ↦ N.change_proj hx.1 hx.2

end CircleNumeration

end TopComb
