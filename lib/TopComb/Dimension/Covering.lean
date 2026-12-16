module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Order
public import Mathlib.Data.Fintype.Option

/-!
# Covering dimension

`TopComb.CoveringDimLE X n` is the Čech–Lebesgue covering dimension bound `dim X ≤ n`: every
finite open cover of `X` has a finite open refinement of order at most `n + 1`, that is, every
point lies in at most `n + 1` members. This is the definition of J. Matoušek, *Using the
Borsuk–Ulam Theorem*, p. 96, footnote 2, and of R. Engelking, *General Topology*, 1989,
Section 7.1.

* `CoveringDimLE.exists_refinement`: the definition for finite index types in any universe.
* `CoveringDimLE.exists_shrinking_on`: for a closed set `C` and an open cover of the space of which
  only finitely many members meet `C`, there are open sets `W i ⊆ U i` covering `C` such that every
  point of `C` lies in at most `n + 1` of them. This is the step of the sum theorem for closed sets
  (Engelking, Section 7.2) in the form used for free actions of finite groups.
-/

@[expose] public section

noncomputable section

open Set

namespace TopComb

/-- **Covering dimension at most `n`** (Čech–Lebesgue): every finite open cover of `X` has a finite
open refinement in which every point lies in at most `n + 1` members. -/
def CoveringDimLE (X : Type*) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ (ι : Type) [Finite ι] (U : ι → Set X), (∀ i, IsOpen (U i)) → ⋃ i, U i = univ →
    ∃ (κ : Type) (_ : Finite κ) (V : κ → Set X), (∀ j, IsOpen (V j)) ∧ ⋃ j, V j = univ ∧
      (∀ j, ∃ i, V j ⊆ U i) ∧ ∀ x, {j | x ∈ V j}.encard ≤ n + 1

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- The covering dimension bound for finite index types in any universe. -/
theorem CoveringDimLE.exists_refinement (h : CoveringDimLE X n) {ι : Type*} [Finite ι]
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    ∃ (κ : Type) (_ : Finite κ) (V : κ → Set X), (∀ j, IsOpen (V j)) ∧ ⋃ j, V j = univ ∧
      (∀ j, ∃ i, V j ⊆ U i) ∧ ∀ x, {j | x ∈ V j}.encard ≤ n + 1 := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨κ, hκ, V, hVo, hVc, hVr, hVord⟩ := h (Fin m) (U ∘ e.symm) (fun i => hU _) (by
    rw [← hcov]
    ext x
    simp only [mem_iUnion, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩, fun ⟨i, hi⟩ => ⟨e i, by simpa using hi⟩⟩)
  refine ⟨κ, hκ, V, hVo, hVc, fun j => ?_, hVord⟩
  obtain ⟨i, hi⟩ := hVr j
  exact ⟨e.symm i, hi⟩

/-- The covering dimension bound is monotone in `n`. -/
theorem CoveringDimLE.mono {m : ℕ} (h : CoveringDimLE X m) (hmn : m ≤ n) : CoveringDimLE X n :=
  fun ι _ U hU hcov => by
    obtain ⟨κ, hκ, V, hVo, hVc, hVr, hVord⟩ := h ι U hU hcov
    exact ⟨κ, hκ, V, hVo, hVc, hVr, fun x =>
      (hVord x).trans (by exact_mod_cast Nat.succ_le_succ hmn)⟩

/-- A discrete space has covering dimension `0`: send every point to one member containing it. -/
theorem coveringDimLE_zero_of_discreteTopology [DiscreteTopology X] : CoveringDimLE X 0 := by
  intro ι _ U _ hcov
  have hx : ∀ x, ∃ i, x ∈ U i := fun x => mem_iUnion.1 (hcov ▸ mem_univ x)
  choose c hc using hx
  refine ⟨ι, inferInstance, fun i => {x | c x = i}, fun _ => isOpen_discrete _,
    eq_univ_of_forall fun x => mem_iUnion.2 ⟨c x, rfl⟩, fun i => ⟨i, fun x hx => hx ▸ hc x⟩,
    fun x => ?_⟩
  have : {j | x ∈ {y | c y = j}} = {c x} := by
    ext j
    simp [eq_comm]
  rw [this, encard_singleton]
  simp

/-- **The relative shrinking step.** Let `dim X ≤ n` and let `C` be closed. For an open cover `U`
of `X` of which only finitely many members meet `C`, there are open sets `W i ⊆ U i` covering `C`
such that every point of `C` lies in at most `n + 1` of them. -/
theorem CoveringDimLE.exists_shrinking_on (h : CoveringDimLE X n) {C : Set X} (hC : IsClosed C)
    {ι : Type*} (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)
    (hfin : {i | (U i ∩ C).Nonempty}.Finite) :
    ∃ W : ι → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, W i ⊆ U i) ∧ C ⊆ ⋃ i, W i ∧
      ∀ c ∈ C, {i | c ∈ W i}.encard ≤ n + 1 := by
  classical
  let ι' := {i // (U i ∩ C).Nonempty}
  have : Finite ι' := hfin.to_subtype
  let U' : Option ι' → Set X := fun o => o.elim Cᶜ fun i => U i.1
  have hU'o : ∀ o, IsOpen (U' o) := fun o => by
    cases o with
    | none => exact hC.isOpen_compl
    | some i => exact hU i.1
  have hU'c : ⋃ o, U' o = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ C
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ▸ mem_univ x)
      exact mem_iUnion.2 ⟨some ⟨i, x, hi, hx⟩, hi⟩
    · exact mem_iUnion.2 ⟨none, hx⟩
  obtain ⟨κ, hκ, V, hVo, hVc, hVr, hVord⟩ := h.exists_refinement U' hU'o hU'c
  choose φ hφ using hVr
  let W : ι → Set X := fun i => ⋃ (j : κ) (_ : ∃ h, φ j = some ⟨i, h⟩), V j
  refine ⟨W, fun i => isOpen_iUnion fun j => isOpen_iUnion fun _ => hVo j, fun i => ?_,
    fun c hc => ?_, fun c hc => ?_⟩
  · refine iUnion₂_subset fun j hj => ?_
    obtain ⟨h, hj⟩ := hj
    have := hφ j
    rw [hj] at this
    exact this
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hVc ▸ mem_univ c)
    cases hφj : φ j with
    | none =>
      have := hφ j hj
      rw [hφj] at this
      exact absurd hc this
    | some i =>
      exact mem_iUnion.2 ⟨i.1, mem_iUnion₂.2 ⟨j, ⟨i.2, hφj⟩, hj⟩⟩
  · -- every index `i` with `c ∈ W i` is witnessed by a member `V j`, `φ j = some i`
    have hw : ∀ i ∈ {i | c ∈ W i}, ∃ j, (∃ h, φ j = some ⟨i, h⟩) ∧ c ∈ V j := fun i hi => by
      obtain ⟨j, hj, hcj⟩ := mem_iUnion₂.1 hi
      exact ⟨j, hj, hcj⟩
    have : Nonempty κ := ⟨(mem_iUnion.1 (hVc ▸ mem_univ c)).choose⟩
    choose! ψ hψ using hw
    refine (encard_le_encard_of_injOn (f := ψ) (t := {j | c ∈ V j}) (fun i hi => (hψ i hi).2)
      fun i hi i' hi' hii' => ?_).trans (hVord c)
    obtain ⟨h, hi⟩ := (hψ i hi).1
    obtain ⟨h', hi'⟩ := (hψ i' hi').1
    rw [hii', hi'] at hi
    exact congrArg Subtype.val (Option.some_injective _ hi).symm

end TopComb
