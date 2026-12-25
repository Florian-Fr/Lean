module

public import TopComb.TransformationGroups.SemifreeDisks.OrbitRemoval
public import Mathlib.Analysis.Complex.Circle

/-!
# Invariant subsets of circle spaces

* `freeSub X`: the points of a circle space that are not fixed, an open invariant subset;
* `valueSub ψ hψ A`: the points where the invariant function `ψ` takes values in `A`;
* `exists_orbitHomeo_of_isEmbedding`: an equivariant embedding identifies the orbit space of its
  source with a subspace of the orbit space of its target.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb.SemifreeDisks

/-- The points of a circle space that are not fixed. -/
def freeSub (X : Type) [MulAction Circle X] : SubMulAction Circle X where
  carrier := {x | ∃ g : Circle, g • x ≠ x}
  smul_mem' c x hx := by
    obtain ⟨g, hg⟩ := hx
    refine ⟨g, fun h ↦ hg ?_⟩
    rw [← smul_left_cancel_iff c, ← mul_smul, mul_comm, mul_smul, h]

theorem mem_freeSub {X : Type} [MulAction Circle X] {x : X} :
    x ∈ freeSub X ↔ ∃ g : Circle, g • x ≠ x := Iff.rfl

theorem isOpen_freeSub (X : Type) [TopologicalSpace X] [T2Space X] [MulAction Circle X]
    [ContinuousConstSMul Circle X] : IsOpen (freeSub X : Set X) := by
  have : (freeSub X : Set X) = ⋃ g : Circle, {x | g • x ≠ x} := by
    ext x
    simp only [mem_iUnion]
    rfl
  rw [this]
  exact isOpen_iUnion fun g ↦ isOpen_ne_fun (continuous_const_smul g) continuous_id

/-- The invariant set of the points with values of `ψ` in `A`. -/
def valueSub {X : Type} [MulAction Circle X] (ψ : X → ℝ) (hψ : ∀ (g : Circle) x, ψ (g • x) = ψ x)
    (A : Set ℝ) : SubMulAction Circle X where
  carrier := ψ ⁻¹' A
  smul_mem' g x hx := by
    change ψ (g • x) ∈ A
    rwa [hψ]

theorem mem_valueSub {X : Type} [MulAction Circle X] {ψ : X → ℝ}
    {hψ : ∀ (g : Circle) x, ψ (g • x) = ψ x} {A : Set ℝ} {x : X} :
    x ∈ valueSub ψ hψ A ↔ ψ x ∈ A := Iff.rfl

/-- An equivariant embedding identifies the orbit space of its source with a subset of the orbit
space of its target. -/
theorem exists_orbitHomeo_of_isEmbedding {G R X : Type} [Group G] [TopologicalSpace R]
    [MulAction G R] [ContinuousConstSMul G R] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (i : C(R, X)) (hi : ∀ (g : G) x, i (g • x) = g • i x)
    (he : IsEmbedding i) (A : Set (orbitRel.Quotient G X))
    (hA : ∀ x, Quotient.mk (orbitRel G X) x ∈ A ↔ x ∈ range i) :
    ∃ e : orbitRel.Quotient G R ≃ₜ A, ∀ r,
      (e (Quotient.mk _ r) : orbitRel.Quotient G X) = Quotient.mk _ (i r) := by
  refine ⟨(OrbitPairs.isEmbedding_onOrbits i hi he).toHomeomorph.trans (Homeomorph.setCongr ?_),
    fun r ↦ rfl⟩
  ext q
  induction q using Quotient.inductionOn with | _ x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨r, hr⟩
    induction r using Quotient.inductionOn with | _ r
    rw [← hr]
    exact (hA (i r)).2 ⟨r, rfl⟩
  · obtain ⟨r, rfl⟩ := (hA x).1 hx
    exact ⟨Quotient.mk _ r, rfl⟩

end TopComb.SemifreeDisks
