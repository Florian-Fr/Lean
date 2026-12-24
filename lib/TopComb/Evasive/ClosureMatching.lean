module

public import TopComb.Morse.Simplicial
public import TopComb.Nerve.ClosureCollapse
public import Mathlib.Order.Prod.Lex.Basic

/-!
# The acyclic matching of a closure operator

D. N. Kozlov, *Combinatorial Algebraic Topology*, Remark 13.13, p. 234.

Let `φ` be a descending closure operator on a poset `P`, and let `σ` be a chain that is not
contained in the image of `φ`. Let `m` be the smallest element of `σ` outside the image
(`TopComb.Nerve.leastMoved`). Then `φ m` is comparable to all elements of `σ`, and no element of `σ`
lies strictly between `φ m` and `m`.

* `TopComb.Nerve.closureMatching`: the matching of the chains that pairs `σ` with `σ ∪ {φ m}` for
  all `σ` with `φ m ∉ σ`.
* `TopComb.Nerve.critical_closureMatching`: the critical chains are those in the image of `φ`.
* `TopComb.Nerve.isAcyclic_closureMatching`: the matching is acyclic. Along a step either `m`
  becomes larger, or it stays the same and the number of elements becomes smaller.
* `TopComb.Nerve.collapsesTo_range_of_closureMatching`: the resulting collapse of `Δ(P)` to the
  chains in the image, if there are only finitely many other chains.

The poset may be infinite except in the last statement.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TauCeti.SetLike

namespace TopComb.Nerve

variable {P : Type*} [PartialOrder P] {φ : P →o P}

/-- The chains of `P`, the faces of the order complex. -/
local notation "Ch" => Face (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
  (orderComplex P))

/-- A finite chain that is not contained in the image of `φ` has a smallest element outside the
image. -/
theorem exists_leastMoved (φ : P →o P) (σ : Ch) (h : ¬ (σ.1 : Set P) ⊆ Set.range φ) :
    ∃ m ∈ σ.1, m ∉ Set.range φ ∧ ∀ y ∈ σ.1, y ∉ Set.range φ → m ≤ y := by
  classical
  obtain ⟨x, hx, hxφ⟩ := Set.not_subset.1 h
  obtain ⟨m, hm, hmin⟩ := (σ.1.filter (· ∉ Set.range φ)).exists_minimal
    ⟨x, Finset.mem_filter.2 ⟨hx, hxφ⟩⟩
  rw [Finset.mem_filter] at hm
  refine ⟨m, hm.1, hm.2, fun y hy hyφ => ?_⟩
  rcases le_or_le_of_mem_orderComplex σ.2 hm.1 hy with h | h
  · exact h
  · exact hmin (Finset.mem_filter.2 ⟨hy, hyφ⟩) h

open Classical in
/-- The smallest element of the chain `σ` outside the image of `φ`; an arbitrary element of `σ` if
`σ` is contained in the image. -/
noncomputable def leastMoved (φ : P →o P) (σ : Ch) : P :=
  if h : ¬ (σ.1 : Set P) ⊆ Set.range φ then (exists_leastMoved φ σ h).choose else
    ((orderComplex P).isRelLowerSet_faces σ.2).1.choose

/-- The element `leastMoved φ σ` is the least element of `σ` outside the image of `φ`. -/
theorem leastMoved_spec {σ : Ch} (h : ¬ (σ.1 : Set P) ⊆ Set.range φ) :
    leastMoved φ σ ∈ σ.1 ∧ leastMoved φ σ ∉ Set.range φ ∧
      ∀ y ∈ σ.1, y ∉ Set.range φ → leastMoved φ σ ≤ y := by
  rw [leastMoved, dite_eq_left h]
  exact (exists_leastMoved φ σ h).choose_spec

/-- The characterization of the smallest element outside the image. -/
theorem leastMoved_eq {σ : Ch} {m : P} (hm : m ∈ σ.1) (hmφ : m ∉ Set.range φ)
    (hmin : ∀ y ∈ σ.1, y ∉ Set.range φ → m ≤ y) : leastMoved φ σ = m := by
  have h := leastMoved_spec (φ := φ) (σ := σ) fun h => hmφ (h hm)
  exact le_antisymm (h.2.2 m hm hmφ) (hmin _ h.1 h.2.1)

section

variable (hidem : ∀ x, φ (φ x) = φ x) (hle : ∀ x, φ x ≤ x)

include hidem

/-- Elements of the chain below the smallest element `m` outside the image lie below `φ m`. -/
theorem le_map_leastMoved {σ : Ch} (h : ¬ (σ.1 : Set P) ⊆ Set.range φ) {y : P} (hy : y ∈ σ.1) :
    y ≤ φ (leastMoved φ σ) ∨ leastMoved φ σ ≤ y := by
  obtain ⟨hm, -, hmin⟩ := leastMoved_spec h
  by_cases hyφ : y ∈ Set.range φ
  · refine (le_or_le_of_mem_orderComplex σ.2 hy hm).imp_left fun hle => ?_
    obtain ⟨x, rfl⟩ := hyφ
    exact (hidem x).ge.trans (φ.monotone hle)
  · exact Or.inr (hmin y hy hyφ)

omit hidem in
include hle in
/-- The map `φ` moves `leastMoved φ σ` strictly down. -/
theorem map_leastMoved_lt {σ : Ch} (h : ¬ (σ.1 : Set P) ⊆ Set.range φ) :
    φ (leastMoved φ σ) < leastMoved φ σ :=
  lt_of_le_of_ne (hle _) fun e => (leastMoved_spec h).2.1 ⟨_, e⟩

include hle in
/-- The chain `σ ∪ {φ m}`. -/
theorem insert_map_leastMoved_mem [DecidableEq P] {σ : Ch}
    (h : ¬ (σ.1 : Set P) ⊆ Set.range φ) :
    insert (φ (leastMoved φ σ)) σ.1 ∈ (orderComplex P).toPreAbstractSimplicialComplex := by
  have hcomp : ∀ y ∈ σ.1, y ≤ φ (leastMoved φ σ) ∨ φ (leastMoved φ σ) ≤ y := fun y hy =>
    (le_map_leastMoved hidem h hy).imp_right ((hle _).trans ·)
  refine mem_orderComplex_iff'.2 ⟨Finset.insert_nonempty _ _, fun x hx y hy => ?_⟩
  rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
  · exact Or.inl le_rfl
  · exact (hcomp y hy).symm
  · exact hcomp x hx
  · exact le_or_le_of_mem_orderComplex σ.2 hx hy

end

/-- A chain that contains `m`, and whose other elements outside the image of `φ` lie above `m`. -/
private theorem leastMoved_congr {σ τ : Ch} (h : ¬ (σ.1 : Set P) ⊆ Set.range φ)
    (hm : leastMoved φ σ ∈ τ.1) (hsub : ∀ y ∈ τ.1, y ∈ σ.1 ∨ y ∈ Set.range φ) :
    leastMoved φ τ = leastMoved φ σ :=
  leastMoved_eq hm (leastMoved_spec h).2.1 fun y hy hyφ =>
    (leastMoved_spec h).2.2 y ((hsub y hy).resolve_right hyφ) hyφ

/-- The lower chains of the matching: those with an element outside the image such that `φ m` is not
in the chain, where `m` is the smallest element outside the image. -/
def closureMatchingLower (φ : P →o P) : Set Ch :=
  {σ | ¬ (σ.1 : Set P) ⊆ Set.range φ ∧ φ (leastMoved φ σ) ∉ σ.1}

/-- Membership in `closureMatchingLower`. -/
theorem mem_closureMatchingLower {σ : Ch} : σ ∈ closureMatchingLower φ ↔
    ¬ (σ.1 : Set P) ⊆ Set.range φ ∧ φ (leastMoved φ σ) ∉ σ.1 := Iff.rfl

open Classical in
/-- The partner `σ ∪ {φ m}` of a lower chain `σ`; for other chains it is `σ`. -/
noncomputable def closureMatchingUp (φ : P →o P) (hidem : ∀ x, φ (φ x) = φ x) (hle : ∀ x, φ x ≤ x)
    (σ : Ch) : Ch :=
  if h : ¬ (σ.1 : Set P) ⊆ Set.range φ ∧ φ (leastMoved φ σ) ∉ σ.1 then
    ⟨insert (φ (leastMoved φ σ)) σ.1, insert_map_leastMoved_mem hidem hle h.1⟩ else σ

variable (hidem : ∀ x, φ (φ x) = φ x) (hle : ∀ x, φ x ≤ x)

private theorem coe_closureMatchingUp [DecidableEq P] {σ : Ch} (hσ : σ ∈ closureMatchingLower φ) :
    (closureMatchingUp φ hidem hle σ).1 = insert (φ (leastMoved φ σ)) σ.1 := by
  rw [closureMatchingUp, dite_eq_left (mem_closureMatchingLower.1 hσ)]
  dsimp only
  congr!

private theorem leastMoved_closureMatchingUp {σ : Ch} (hσ : σ ∈ closureMatchingLower φ) :
    leastMoved φ (closureMatchingUp φ hidem hle σ) = leastMoved φ σ := by
  classical
  have h := mem_closureMatchingLower.1 hσ
  refine leastMoved_congr h.1 ?_ fun y hy => ?_
  · rw [coe_closureMatchingUp hidem hle hσ]
    exact Finset.mem_insert_of_mem (leastMoved_spec h.1).1
  · rw [coe_closureMatchingUp hidem hle hσ] at hy
    exact (Finset.mem_insert.1 hy).symm.imp_right fun e => ⟨_, e.symm⟩

/-- **The matching of a descending closure operator.** A chain `σ` that is not contained in the
image of `φ` is paired with `σ ∪ {φ m}` if `φ m ∉ σ`, where `m` is the smallest element of `σ`
outside the image. -/
noncomputable def closureMatching (φ : P →o P) (hidem : ∀ x, φ (φ x) = φ x) (hle : ∀ x, φ x ≤ x) :
    PosetMatching Ch where
  lower := closureMatchingLower φ
  up := closureMatchingUp φ hidem hle
  covBy_up σ hσ := by
    classical
    have h := (mem_closureMatchingLower.1 hσ).2
    have e := coe_closureMatchingUp hidem hle hσ
    refine ⟨show σ.1 ⊂ _ from e ▸ Finset.ssubset_insert h, fun τ h₁ h₂ => ?_⟩
    exact (Finset.covBy_insert h).2 (c := τ.1) h₁ (e ▸ h₂)
  up_notMem σ hσ h := by
    classical
    refine (mem_closureMatchingLower.1 h).2 ?_
    rw [leastMoved_closureMatchingUp hidem hle hσ, coe_closureMatchingUp hidem hle hσ]
    exact Finset.mem_insert_self _ _
  injOn_up σ hσ τ hτ h := by
    classical
    have hm : leastMoved φ σ = leastMoved φ τ := by
      rw [← leastMoved_closureMatchingUp hidem hle hσ, h, leastMoved_closureMatchingUp hidem hle hτ]
    have h' := congrArg (Finset.erase · (φ (leastMoved φ σ))) (congrArg Subtype.val h)
    rw [coe_closureMatchingUp hidem hle hσ, coe_closureMatchingUp hidem hle hτ,
      Finset.erase_insert (mem_closureMatchingLower.1 hσ).2, hm,
      Finset.erase_insert (mem_closureMatchingLower.1 hτ).2] at h'
    exact Subtype.ext h'
  up_of_notMem σ hσ := dite_eq_right (mt mem_closureMatchingLower.2 hσ)

omit hidem hle

variable {hidem : ∀ x, φ (φ x) = φ x} {hle : ∀ x, φ x ≤ x}

/-- The lower elements of the matching. -/
theorem mem_lower_closureMatching {σ : Ch} : σ ∈ (closureMatching φ hidem hle).lower ↔
    ¬ (σ.1 : Set P) ⊆ Set.range φ ∧ φ (leastMoved φ σ) ∉ σ.1 := Iff.rfl

/-- The matching adds the image of the least element outside the image of `φ`. -/
theorem up_closureMatching [DecidableEq P] {σ : Ch}
    (hσ : σ ∈ (closureMatching φ hidem hle).lower) :
    ((closureMatching φ hidem hle).up σ).1 = insert (φ (leastMoved φ σ)) σ.1 :=
  coe_closureMatchingUp hidem hle hσ

/-- If `φ m ∈ σ`, then `(σ ∖ {φ m}, σ)` is a pair of the matching. -/
theorem erase_mem_pairs_closureMatching [DecidableEq P] {σ : Ch}
    (h : ¬ (σ.1 : Set P) ⊆ Set.range φ) (hσ : φ (leastMoved φ σ) ∈ σ.1) :
    ∃ hmem : σ.1.erase (φ (leastMoved φ σ)) ∈ (orderComplex P).toPreAbstractSimplicialComplex,
      (⟨_, hmem⟩, σ) ∈ (closureMatching φ hidem hle).pairs := by
  have hm : leastMoved φ σ ∈ σ.1.erase (φ (leastMoved φ σ)) :=
    Finset.mem_erase.2 ⟨(map_leastMoved_lt hle h).ne', (leastMoved_spec h).1⟩
  have hmem : σ.1.erase (φ (leastMoved φ σ)) ∈ (orderComplex P).toPreAbstractSimplicialComplex :=
    ((orderComplex P).isRelLowerSet_faces σ.2).2 (Finset.erase_subset _ _) ⟨_, hm⟩
  have heq : leastMoved φ ⟨_, hmem⟩ = leastMoved φ σ :=
    leastMoved_congr h hm fun y hy => Or.inl (Finset.mem_of_mem_erase hy)
  have hlow : (⟨_, hmem⟩ : Ch) ∈ (closureMatching φ hidem hle).lower :=
    ⟨fun h' => (leastMoved_spec h).2.1 (h' hm), by rw [heq]; exact Finset.notMem_erase _ _⟩
  refine ⟨hmem, hlow, Subtype.ext ?_⟩
  rw [up_closureMatching hlow, heq]
  exact Finset.insert_erase hσ

/-- **The critical chains** of the matching are those contained in the image of `φ`. -/
theorem critical_closureMatching {σ : Ch} :
    σ ∈ (closureMatching φ hidem hle).critical ↔ (σ.1 : Set P) ⊆ Set.range φ := by
  classical
  constructor
  · intro hσ
    by_contra h
    by_cases h' : φ (leastMoved φ σ) ∈ σ.1
    · obtain ⟨hmem, hlow, hup⟩ := erase_mem_pairs_closureMatching (hidem := hidem) (hle := hle) h h'
      exact hσ.2 ⟨_, hlow, hup⟩
    · exact hσ.1 ⟨h, h'⟩
  · refine fun h => ⟨fun h' => h'.1 h, ?_⟩
    rintro ⟨τ, hτ, rfl⟩
    refine (leastMoved_spec hτ.1).2.1 (h ?_)
    rw [up_closureMatching hτ]
    exact Finset.mem_insert_of_mem (leastMoved_spec hτ.1).1

/-- **The matching of a descending closure operator is acyclic.** -/
theorem isAcyclic_closureMatching : (closureMatching φ hidem hle).IsAcyclic := by
  classical
  refine PosetMatching.isAcyclic_of_strictMono_step
    (fun σ => toLex (OrderDual.toDual (leastMoved φ σ), σ.1.card)) fun τ σ ⟨hτ, hσ, hne, hlt⟩ => ?_
  have hlt' : τ.1 ⊂ insert (φ (leastMoved φ σ)) σ.1 := by
    rw [← up_closureMatching hσ]
    exact hlt
  obtain ⟨hmσ, hmφ, hmin⟩ := leastMoved_spec hσ.1
  have hsub : ∀ y ∈ τ.1, y ∈ σ.1 ∨ y ∈ Set.range φ := fun y hy =>
    (Finset.mem_insert.1 (hlt'.subset hy)).symm.imp_right fun e => ⟨_, e.symm⟩
  rw [Prod.Lex.toLex_lt_toLex]
  by_cases hm : leastMoved φ σ ∈ τ.1
  · have heq := leastMoved_congr hσ.1 hm hsub
    refine Or.inr ⟨congrArg OrderDual.toDual heq, Finset.card_lt_card
      ⟨fun y hy => ?_, fun h => hne ?_⟩⟩
    · refine (Finset.mem_insert.1 (hlt'.subset hy)).resolve_left fun e => hτ.2 ?_
      rw [heq, ← e]
      exact hy
    · have h₁ : τ.1 ⊆ σ.1 := fun y hy =>
        (Finset.mem_insert.1 (hlt'.subset hy)).resolve_left fun e => hτ.2 (by rwa [heq, ← e])
      exact Subtype.ext (Finset.Subset.antisymm h₁ h)
  · obtain ⟨h₁, h₂, -⟩ := leastMoved_spec hτ.1
    refine Or.inl (lt_of_le_of_ne (hmin _ ((hsub _ h₁).resolve_right h₂) h₂) fun e => hm ?_)
    exact (OrderDual.toDual_inj.1 e) ▸ h₁

/-- **The collapse from the matching.** If only finitely many chains are not contained in the image
of the descending closure operator `φ`, then `Δ(P)` collapses to the chains in the image. -/
theorem collapsesTo_range_of_closureMatching (φ : P →o P) (hidem : ∀ x, φ (φ x) = φ x)
    (hle : ∀ x, φ x ≤ x)
    (hfin : {σ : Finset P | σ ∈ orderComplex P ∧ ¬ (σ : Set P) ⊆ Set.range φ}.Finite) :
    CollapsesTo (orderComplex P).toPreAbstractSimplicialComplex
      (fullSub (orderComplex P).toPreAbstractSimplicialComplex (Set.range φ)) :=
  PosetMatching.collapsesTo_of_isAcyclic (isAcyclic_closureMatching (hidem := hidem) (hle := hle))
    (fullSub_le _ _) (fun σ hσ => ⟨σ.2, critical_closureMatching.1 hσ⟩)
    (fun _ hσ h => (hσ.1 h.2).elim)
    (hfin.subset fun _ hσ => ⟨hσ.1, fun h => hσ.2 ⟨hσ.1, h⟩⟩)

end TopComb.Nerve
