module

public import TopComb.HSpaceComplexity.Motion
public import TopComb.HSpaceComplexity.Slices

@[expose] public section

/-!
# The shear estimate and the lower bound from category

Theorem 2 follows from the slice estimate with the shear map. The
contraction point in the category is explicit, so the first version
applies to arbitrary spaces. In the other direction the inclusion
obtained by fixing the first point pulls local sections of the diagonal
back to contractions.
-/

noncomputable section

universe u v

namespace TopComb.HSpaceComplexity

open Set Topology ContinuousMap TauCeti
open scoped unitInterval ENat

open TopologicalSpace

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The shear map on one initial point and `n` acting parameters. -/
def shear (A : C(X × Y, X)) (n : ℕ) :
    C(X × (Fin n → Y), X × (Fin n → X)) :=
  ⟨fun b => (b.1, fun i => A (b.1, b.2 i)), by fun_prop⟩

/-- The constant tuple at the chosen unit. -/
def units (e : Y) (n : ℕ) : Fin n → Y := fun _ => e

/-- Theorem 2 with based category and a unit up to homotopy. -/
theorem action_bound_based (A : C(X × Y, X)) (e : Y)
    (h : (A.comp ((ContinuousMap.id X).prodMk (const X e))).Homotopic (ContinuousMap.id X))
    (n : ℕ) :
    complexity X n ≤ (sectionalCategory (shear A n) + 1) * (basedCategory (units e n) + 1) - 1 := by
  rw [complexity_eq]
  apply slice_bound
  obtain ⟨H⟩ := h
  exact ⟨{
    toFun q := (q.2, fun _ => H q)
    continuous_toFun := continuous_snd.prodMk (continuous_pi fun _ => H.continuous)
    map_zero_left z := Prod.ext rfl (funext fun _ => H.apply_zero z)
    map_one_left z := Prod.ext rfl (funext fun _ => H.apply_one z) }⟩

/-- Theorem 2 for ordinary category and a strict right unit. -/
theorem action_bound [PathConnectedSpace Y] (A : C(X × Y, X)) (e : Y)
    (h : ∀ x, A (x, e) = x) (n : ℕ) :
    complexity X n ≤
      (sectionalCategory (shear A n) + 1) * (normalizedLSCategory (Fin n → Y) + 1) - 1 := by
  have eq : A.comp ((ContinuousMap.id X).prodMk (const X e)) = ContinuousMap.id X :=
    ContinuousMap.ext h
  rw [← basedCategory_eq (units e n)]
  exact action_bound_based A e (by rw [eq]) n

/-- Fixing the first point of a tuple. -/
def initial (x : X) (n : ℕ) : C((Fin n → X), X × (Fin n → X)) :=
  (const _ x).prodMk (ContinuousMap.id _)

/-- The map repeating a point at all later positions. -/
def replicate (X : Type*) [TopologicalSpace X] (n : ℕ) : C(X, Fin n → X) :=
  ⟨fun z => units z n, by unfold units; fun_prop⟩

/-- Lemma 2.1 in its based form. -/
theorem based_le_complexity (x : X) (n : ℕ) : basedCategory (units x n) ≤ complexity X n := by
  rw [complexity_eq, basedCategory, sectionalCategory_def, sectionalCategory_def]
  apply tsub_le_tsub_right
  refine le_iInf₂ fun _ ⟨c⟩ => SectionalCover.sectionalCategoryCount_le
    { opens := fun i => Opens.comap (initial x n) (c.opens i)
      subset_iUnion := fun z _ => by simpa using c.subset_iUnion (mem_univ (initial x n z))
      hasHomotopySection := fun i => ?_ }
  obtain ⟨s, h⟩ := c.hasHomotopySection i
  let U := (initial x n) ⁻¹' (c.opens i : Set (X × (Fin n → X)))
  let b : C(U, c.opens i) := ⟨fun z => ⟨initial x n z, z.2⟩, by fun_prop⟩
  let f := s.comp b
  have hom := h.comp (Homotopic.refl b)
  have left : f.Homotopic (const U x) := (Homotopic.refl ContinuousMap.fst).comp hom
  have right : ((replicate X n).comp f).Homotopic (subtypeVal U) :=
    (Homotopic.refl ContinuousMap.snd).comp hom
  exact ⟨const U (), ((Homotopic.refl (replicate X n)).comp left.symm).trans right⟩

/-- Lemma 2.1. -/
theorem category_le_complexity (x : X) (n : ℕ) :
    normalizedLSCategory (Fin n → X) ≤ complexity X n :=
  (normalizedLSCategory_le_sectionalCategory (const Unit (units x n))).trans
    (based_le_complexity x n)

end TopComb.HSpaceComplexity
