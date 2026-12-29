module

public import TopComb.PersistentVolume.Filtration

/-!
# Persistence cycles

A cycle for an interval has the prescribed birth simplex as its leading simplex and bounds at
the prescribed finite death, if any. The pairing implies that the cycle cannot bound earlier.
At each time the classes of the cycles for the intervals present form a homology basis.
-/

@[expose] public section

noncomputable section

open Finsupp Module Set Submodule TauCeti TauCeti.OrderedSimplicialChain

namespace TopComb.PersistentVolume.Filtration

variable {V P : Type*} [LinearOrder V] [LinearOrder P] {K : AbstractSimplicialComplex V}
  {X : Filtration K P} {F : Type*} [Field F] {q : ℕ}
  {b : X.Birth F q} {d : K.RealizationCell (q + 1)}
  {x : OrderedSimplicialChain K F q}

/-- A cycle born at `b` that bounds at the finite death of the interval, if any. -/
structure IsPersistenceCycle (b : X.Birth F q) (x : OrderedSimplicialChain K F q) : Prop where
  cycle : x ∈ cycleSpace K F q
  top : IsTop X.time x b.val
  bounds : ∀ d, X.Paired F b.val d → x ∈ X.boundaries F q (X.time d)

theorem IsPersistenceCycle.mem_cycles (h : IsPersistenceCycle b x) {t : P}
    (ht : X.time b.val ≤ t) : x ∈ X.cycles F q t :=
  ⟨h.cycle, X.isTop_supported F h.top ht⟩

theorem IsPersistenceCycle.notMem_cycles (h : IsPersistenceCycle b x) {t : P}
    (ht : t < X.time b.val) : x ∉ X.cycles F q t :=
  fun hx ↦ ht.not_ge ((mem_supported F x).1 hx.2 (mem_support_iff.2 h.top.1))

/-- Equations (5) and (6) of arXiv:1712.05103. A cycle bounds exactly at and after death. -/
theorem IsPersistenceCycle.mem_boundaries_iff [Finite V] (h : IsPersistenceCycle b x)
    (t : P) : x ∈ X.boundaries F q t ↔ ∃ d, X.time d ≤ t ∧ X.Paired F b.val d := by
  constructor
  · intro hx
    exact (X.isLeading_boundaries_iff F t).1 ⟨x, hx, h.top⟩
  · rintro ⟨d, hd, hp⟩
    exact segmentImage_mono (fun _ ha ↦ le_trans ha hd) (h.bounds d hp)

/-- Cycles for all intervals satisfying the basis condition (7) of arXiv:1712.05103. -/
structure IsPersistenceBasis (x : X.Birth F q → OrderedSimplicialChain K F q) : Prop where
  rep : ∀ b, IsPersistenceCycle b (x b)
  basis : ∀ t, ∃ e : Basis (X.Active F q t) F (X.Homology F q t), ∀ j,
    e j = project _ _ ⟨x j.val, (rep j.val).mem_cycles j.property.1⟩

/-- The basis condition follows from the conditions on individual cycles in Section 2.1
of arXiv:1712.05103. -/
theorem isPersistenceBasis_of_forall [Finite V]
    {x : X.Birth F q → OrderedSimplicialChain K F q}
    (h : ∀ b, IsPersistenceCycle b (x b)) : IsPersistenceBasis x := by
  let := Fintype.ofFinite V
  refine ⟨h, fun t ↦ ?_⟩
  let v : X.Active F q t → X.cycles F q t :=
    fun j ↦ ⟨x j.val, (h j.val).mem_cycles j.property.1⟩
  exact exists_basis_mkQ_of_isTop (X.time_injective q) (X.boundaries_le_cycles F q t)
    (fun _ _ he ↦ Subtype.ext (Subtype.ext he)) (X.range_active F q t) v fun j ↦ (h j.val).top

/-- The pairing and the leading simplices of cycles supply representatives for every interval,
including the infinite ones. -/
theorem exists_persistenceCycle (b : X.Birth F q) :
    ∃ x, IsPersistenceCycle b x := by
  by_cases h : ∃ d, X.Paired F b.val d
  · obtain ⟨d, hd⟩ := h
    obtain ⟨x, hx, ht⟩ := hd.1
    refine ⟨x, (X.boundaries_le_cycles F q _ hx).1, ht, fun d' hd' ↦ ?_⟩
    rwa [← hd.unique hd']
  · obtain ⟨x, hx, ht⟩ := b.property
    exact ⟨x, hx, ht, fun d hd ↦ (h ⟨d, hd⟩).elim⟩

/-- Existence of the persistence cycles (3)–(7) of arXiv:1712.05103 for a simplexwise
filtration over an arbitrary field. -/
theorem exists_persistenceBasis [Finite V] (X : Filtration K P) (F : Type*) [Field F] (q : ℕ) :
    ∃ x : X.Birth F q → OrderedSimplicialChain K F q, IsPersistenceBasis x := by
  choose x hx using exists_persistenceCycle (X := X) (F := F) (q := q)
  exact ⟨x, isPersistenceBasis_of_forall hx⟩

/-- Cycles strictly before time `t`. -/
def earlierCycles (X : Filtration K P) (F : Type*) [Field F] (q : ℕ) (t : P) :
    Submodule F (OrderedSimplicialChain K F q) :=
  cycleSpace K F q ⊓ supported F F {b | X.time b < t}

/-- The direct sum at birth in (4) of arXiv:1712.05103, with the cycle having leading
simplex `b` as generator. -/
theorem IsPersistenceCycle.birth_decomposition (h : IsPersistenceCycle b x) :
    X.cycles F q (X.time b.val) =
      X.earlierCycles F q (X.time b.val) ⊔ span F {x} ∧
    Disjoint (X.earlierCycles F q (X.time b.val)) (span F {x}) := by
  refine ⟨le_antisymm ?_ ?_, disjoint_span_singleton_of_notMem fun hx ↦ ?_⟩
  · intro y hy
    let a := y b.val / x b.val
    have hsub : y - a • x ∈ X.earlierCycles F q (X.time b.val) := by
      refine ⟨sub_mem hy.1 (smul_mem _ a h.cycle), (mem_supported' F _).2 ?_⟩
      intro c hc
      rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      rcases (not_lt.1 (show ¬ X.time c < X.time b.val from hc)).eq_or_lt with he | hl
      · rw [← X.time_injective _ he, sub_eq_zero]
        exact (div_mul_cancel₀ _ h.top.1).symm
      · rw [(mem_supported' F y).1 hy.2 c hl.not_ge, h.top.2 c hl, mul_zero, sub_self]
    exact mem_sup.2 ⟨_, hsub, _, smul_mem _ a (mem_span_singleton_self x), sub_add_cancel _ _⟩
  · refine sup_le ?_ ((span_singleton_le_iff_mem _ _).2 (h.mem_cycles le_rfl))
    exact inf_le_inf_left _ (supported_mono fun _ hc ↦ le_of_lt hc)
  · exact lt_irrefl _ ((mem_supported F x).1 hx.2 (mem_support_iff.2 h.top.1))

/-- The direct sum at death in (6) of arXiv:1712.05103. -/
theorem Paired.death_decomposition [Finite V] (h : X.Paired F b.val d) :
    let B := segmentImage (boundary (K := K) F q) {a | X.time a < X.time d}
    let D := span F {boundary F q (single d 1)}
    X.boundaries F q (X.time d) = B ⊔ D ∧ Disjoint B D := by
  let := Fintype.ofFinite V
  refine ⟨le_antisymm (segmentImage_le_sup (X.time_injective _) d)
    (sup_le (segmentImage_lt_le d) ((span_singleton_le_iff_mem _ _).2 ?_)),
    disjoint_span_singleton_of_notMem ?_⟩
  · exact map_single_mem_segmentImage (show X.time d ≤ X.time d from le_rfl)
  · exact (exists_isPaired_iff (X.time_injective q) (X.time_injective _) d).1 ⟨_, h⟩

end TopComb.PersistentVolume.Filtration
