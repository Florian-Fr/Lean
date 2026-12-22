module

public import Mathlib.Analysis.Convex.Radon
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Basic.Real.Basic

/-!
# Strict separation of two finite point sets

Kirchberger's theorem, with the Helly argument of Rademacher and Schoenberg
(1950), p. 246. We keep the labels, so a point appearing in both classes
gives two distinct, incompatible constraints.
-/

@[expose] public section

open Set Module

namespace TopComb

variable {E ι κ : Type*} [AddCommGroup E] [Module ℝ E]

/-- Local feasibility of the strict inequalities on a set of labels.
For a single color the functional may be constant. -/
def StrictlySeparableOn (x : ι → E) (y : κ → E) (s : Finset (ι ⊕ κ)) : Prop :=
  ∃ (a : Module.Dual ℝ E) (b : ℝ), (∀ i, Sum.inl i ∈ s → 0 < a (x i) + b) ∧
    ∀ j, Sum.inr j ∈ s → a (y j) + b < 0

private def atPoint (z : E) : (Module.Dual ℝ E × ℝ) →ₗ[ℝ] ℝ where
  toFun p := p.1 z + p.2
  map_add' p q := by simp [add_add_add_comm]
  map_smul' c p := by simp [mul_add]

variable [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]

/-- Kirchberger's strict separation criterion for labeled points in a
finite-dimensional real vector space. -/
theorem strict_kirchberger (x : ι → E) (y : κ → E) :
    (∃ (a : Module.Dual ℝ E) (b : ℝ), a ≠ 0 ∧ (∀ i, 0 < a (x i) + b) ∧
      ∀ j, a (y j) + b < 0) ↔
    ∀ s : Finset (ι ⊕ κ), s.card ≤ finrank ℝ E + 2 → StrictlySeparableOn x y s := by
  constructor
  · rintro ⟨a, b, _, hp, hn⟩ s _
    exact ⟨a, b, fun i _ => hp i, fun j _ => hn j⟩
  intro h
  let F : ι ⊕ κ → Set (Module.Dual ℝ E × ℝ) :=
    Sum.elim (fun i => atPoint (x i) ⁻¹' Ioi 0) (fun j => atPoint (y j) ⁻¹' Iio 0)
  have hc : ∀ i ∈ Finset.univ, Convex ℝ (F i) := by
    rintro (i | j) _
    · exact (convex_Ioi _).linear_preimage (atPoint (x i))
    · exact (convex_Iio _).linear_preimage (atPoint (y j))
  have hi : (⋂ i ∈ Finset.univ, F i).Nonempty := by
    apply Convex.helly_theorem' hc
    intro s _ hcard
    rw [finrank_prod, Subspace.dual_finrank_eq, finrank_self] at hcard
    obtain ⟨a, b, hp, hn⟩ := h s hcard
    refine ⟨(a, b), mem_iInter₂.mpr ?_⟩
    rintro (i | j) hij
    · exact hp i hij
    · exact hn j hij
  obtain ⟨⟨a, b⟩, hab⟩ := hi
  have hp : ∀ i, 0 < a (x i) + b := fun i => mem_iInter₂.mp hab (.inl i) (Finset.mem_univ _)
  have hn : ∀ j, a (y j) + b < 0 := fun j => mem_iInter₂.mp hab (.inr j) (Finset.mem_univ _)
  refine ⟨a, b, ?_, hp, hn⟩
  rintro rfl
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨j⟩ := ‹Nonempty κ›
  exact (lt_asymm (hp i) (hn j))

/-- The exact-size criterion when at least d + 2 labels are available. -/
theorem strict_kirchberger_exact (x : ι → E) (y : κ → E)
    (hcard : finrank ℝ E + 2 ≤ Fintype.card (ι ⊕ κ)) :
    (∃ (a : Module.Dual ℝ E) (b : ℝ), a ≠ 0 ∧ (∀ i, 0 < a (x i) + b) ∧
      ∀ j, a (y j) + b < 0) ↔
    ∀ s : Finset (ι ⊕ κ), s.card = finrank ℝ E + 2 → StrictlySeparableOn x y s := by
  classical
  rw [strict_kirchberger]
  refine ⟨fun h s hs => h s hs.le, ?_⟩
  intro h s hs
  obtain ⟨t, hst, ht⟩ := Finset.exists_superset_card_eq hs hcard
  obtain ⟨a, b, hp, hn⟩ := h t ht
  exact ⟨a, b, fun i hi => hp i (hst hi), fun j hj => hn j (hst hj)⟩

end TopComb
