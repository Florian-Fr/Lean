module

public import Mathlib.Data.Fintype.Powerset
public import TopComb.PersistentVolume.QuotientBasis
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex

/-!
# Simplexwise filtrations and homology intervals

A simplexwise filtration is a linear ordering of the faces of a finite complex extending
inclusion. At a given time its chains are the chains of the ambient complex supported on the
faces present by that time. The boundary is TauCeti's signed simplicial boundary.

The intervals are indexed by positive simplices, the leading simplices of cycles.
A finite endpoint is given by the pairing of the boundary matrix. At each time the intervals
present correspond exactly to the leading simplices of cycles outside those of boundaries.
-/

@[expose] public section

noncomputable section

open Finsupp Module Set Submodule TauCeti TauCeti.OrderedSimplicialChain

namespace TopComb.PersistentVolume

variable {V P : Type*} [LinearOrder V] [LinearOrder P] {K : AbstractSimplicialComplex V}

/-- Condition 1 of arXiv:1712.05103. Each face has its own index and precedes every
proper coface. The index type may contain times at which the complex does not change. -/
structure Filtration (K : AbstractSimplicialComplex V) (P : Type*) [LinearOrder P] where
  /-- The time assigned to each nonempty face. -/
  index : TauCeti.SetLike.Face K → P
  inj : Function.Injective index
  mono : Monotone index

/-- Ordinary simplicial cycles. In degree zero every chain is a cycle. -/
def cycleSpace (K : AbstractSimplicialComplex V) (F : Type*) [Field F] :
    (q : ℕ) → Submodule F (OrderedSimplicialChain K F q)
  | 0 => ⊤
  | q + 1 => LinearMap.ker (boundary F q)

theorem range_boundary_le (K : AbstractSimplicialComplex V) (F : Type*) [Field F] (q : ℕ) :
    LinearMap.range (boundary (K := K) F q) ≤ cycleSpace K F q := by
  cases q with
  | zero => exact le_top
  | succ q =>
    rw [cycleSpace, LinearMap.range_le_ker_iff]
    exact boundary_boundary F q

namespace Filtration

variable (X : Filtration K P) (F : Type*) [Field F] {q : ℕ}

/-- The time of a simplex of a specified dimension. -/
def time (c : K.RealizationCell q) : P := X.index c.1

omit [LinearOrder V] in
theorem time_injective (q : ℕ) : Function.Injective (X.time (q := q)) :=
  fun _ _ h ↦ Subtype.ext (X.inj h)

omit [LinearOrder V] in
theorem time_lt_of_subset {b : K.RealizationCell q} {d : K.RealizationCell (q + 1)}
    (h : b.1.1 ⊆ d.1.1) : X.time b < X.time d := by
  refine lt_of_le_of_ne (X.mono (show b.1 ≤ d.1 from h)) fun he ↦ ?_
  have hc : b.1.1.card = d.1.1.card := congrArg (fun s ↦ s.val.card) (X.inj he)
  rw [b.2, d.2] at hc
  omega

/-- Cycles of the subcomplex at time `t`, in ambient coordinates. -/
def cycles (q : ℕ) (t : P) : Submodule F (OrderedSimplicialChain K F q) :=
  cycleSpace K F q ⊓ supported F F {b | X.time b ≤ t}

/-- Boundaries of the subcomplex at time `t`, in ambient coordinates. -/
def boundaries (q : ℕ) (t : P) : Submodule F (OrderedSimplicialChain K F q) :=
  segmentImage (boundary F q) {d | X.time d ≤ t}

/-- Homology at time `t`, cycles modulo boundaries. -/
abbrev Homology (q : ℕ) (t : P) :=
  Subquotient (X.cycles F q t) (X.boundaries F q t)

/-- Each boundary in the subcomplex is supported strictly before `t`. -/
theorem boundaries_le_supported (q : ℕ) (t : P) :
    X.boundaries F q t ≤ supported F F {b | X.time b < t} := by
  rw [boundaries, segmentImage, supported_eq_span_single, Submodule.map_span, span_le]
  rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
  rw [boundary_single_one, SetLike.mem_coe, mem_supported]
  intro b hb
  have hbd := (boundaryCell_apply_ne_zero_iff F d b).1 (mem_support_iff.1 hb)
  exact lt_of_lt_of_le (X.time_lt_of_subset hbd) hd

theorem boundaries_le_cycles (q : ℕ) (t : P) : X.boundaries F q t ≤ X.cycles F q t := by
  refine le_inf ?_ ((X.boundaries_le_supported F q t).trans (supported_mono ?_))
  · rintro _ ⟨z, _, rfl⟩
    exact range_boundary_le K F q ⟨z, rfl⟩
  · exact fun b h ↦ le_of_lt h

/-- Birth simplices, one for each interval. -/
abbrev Birth (q : ℕ) :=
  {b : K.RealizationCell q // IsLeading X.time (cycleSpace K F q) b}

/-- The finite intervals of the filtration, by pairs of simplices. -/
def Paired (b : K.RealizationCell q) (d : K.RealizationCell (q + 1)) : Prop :=
  IsPaired (boundary F q) X.time X.time b d

variable {X F} {b : K.RealizationCell q} {d : K.RealizationCell (q + 1)}

theorem Paired.positive (h : X.Paired F b d) : IsLeading X.time (cycleSpace K F q) b :=
  h.1.mono ((X.boundaries_le_cycles F q (X.time d)).trans inf_le_left)

theorem Paired.lt (h : X.Paired F b d) : X.time b < X.time d := by
  obtain ⟨c, hc, htop⟩ := h.1
  exact (mem_supported F c).1 (X.boundaries_le_supported F q _ hc)
    (mem_support_iff.2 htop.1)

theorem Paired.unique {d' : K.RealizationCell (q + 1)}
    (h : X.Paired F b d) (h' : X.Paired F b d') : d = d' :=
  IsPaired.unique_right (X.time_injective _) h h'

variable (X F)

/-- The interval of a positive simplex, with no upper endpoint if it is unpaired. -/
def bar (b : X.Birth F q) : Set P :=
  {t | X.time b.val ≤ t ∧ ∀ d, X.Paired F b.val d → t < X.time d}

theorem bar_eq_Ico {b : X.Birth F q} (h : X.Paired F b.val d) :
    X.bar F b = Ico (X.time b.val) (X.time d) := by
  ext t
  exact and_congr_right fun _ ↦ ⟨fun h' ↦ h' _ h, fun h' _ hd ↦ h.unique hd ▸ h'⟩

theorem bar_eq_Ici {b : X.Birth F q} (h : ∀ d, ¬ X.Paired F b.val d) :
    X.bar F b = Ici (X.time b.val) := by
  ext t
  exact ⟨fun ht ↦ ht.1, fun ht ↦ ⟨ht, fun d hd ↦ (h d hd).elim⟩⟩

/-- The intervals present at a given time. -/
abbrev Active (q : ℕ) (t : P) := {b : X.Birth F q // t ∈ X.bar F b}

omit [LinearOrder V] in
theorem isTop_supported {x : OrderedSimplicialChain K F q} (hx : IsTop X.time x b)
    {t : P} (ht : X.time b ≤ t) : x ∈ supported F F {c | X.time c ≤ t} :=
  (mem_supported' F _).2 fun c hc ↦ hx.2 c (lt_of_le_of_lt ht (not_le.1 hc))

theorem isLeading_cycles_iff (t : P) :
    IsLeading X.time (X.cycles F q t) b ↔
      IsLeading X.time (cycleSpace K F q) b ∧ X.time b ≤ t := by
  constructor
  · rintro ⟨x, ⟨hx, hs⟩, ht⟩
    exact ⟨⟨x, hx, ht⟩, (mem_supported F x).1 hs (mem_support_iff.2 ht.1)⟩
  · rintro ⟨⟨x, hx, ht⟩, hb⟩
    exact ⟨x, ⟨hx, X.isTop_supported F ht hb⟩, ht⟩

variable [Finite V]

theorem isLeading_boundaries_iff (t : P) :
    IsLeading X.time (X.boundaries F q t) b ↔
      ∃ d, X.time d ≤ t ∧ X.Paired F b d :=
  let := Fintype.ofFinite V
  isLeading_segmentImage_iff (q := X.time) fun _ ha _ hb ↦ le_trans hb ha

/-- The leading indices for the quotient of cycles by boundaries are the births of precisely
the intervals present at `t`. -/
theorem range_active (q : ℕ) (t : P) :
    range (fun j : X.Active F q t ↦ j.val.val) =
      {b | IsLeading X.time (X.cycles F q t) b} \
      {b | IsLeading X.time (X.boundaries F q t) b} := by
  ext b
  simp only [mem_sdiff, mem_ofPred, X.isLeading_cycles_iff, X.isLeading_boundaries_iff]
  constructor
  · rintro ⟨⟨⟨b, hb⟩, h⟩, rfl⟩
    exact ⟨⟨hb, h.1⟩, fun ⟨d, hd, hp⟩ ↦ (h.2 d hp).not_ge hd⟩
  · rintro ⟨⟨hb, ht⟩, h⟩
    exact ⟨⟨⟨b, hb⟩, ht, fun d hp ↦ not_le.1 fun hd ↦ h ⟨d, hd, hp⟩⟩, rfl⟩

end Filtration

end TopComb.PersistentVolume
