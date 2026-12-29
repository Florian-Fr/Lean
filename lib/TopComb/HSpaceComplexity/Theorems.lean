module

public import TopComb.HSpaceComplexity.Action
public import TopComb.HSpaceComplexity.Difference

@[expose] public section

/-!
# Topological complexity of H-spaces

Theorems 1 and 2 of Lupton and Scherer, *Topological Complexity of
H-Spaces*, arXiv:1106.3399. The number of intervals is one less than
the number of sample points. A single interval gives the ordinary
topological complexity.
-/

noncomputable section

universe u v

namespace TopComb.HSpaceComplexity

open Set Topology ContinuousMap TauCeti
open scoped unitInterval ENat

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homotopy difference gives sections of all higher shear maps up to homotopy. -/
theorem shear_zero (A : C(X × Y, X)) (D : C(X × X, Y))
    (h : (A.comp (ContinuousMap.fst.prodMk D)).Homotopic ContinuousMap.snd) (n : ℕ) :
    sectionalCategory (shear A n) = 0 := by
  obtain ⟨H⟩ := h
  let d : C(X × (Fin n → X), X × (Fin n → Y)) :=
    ⟨fun z => (z.1, fun i => D (z.1, z.2 i)), by fun_prop⟩
  refine sectionalCategory_eq_zero_iff.mpr ⟨d, ⟨?_⟩⟩
  exact {
    toFun q := (q.2.1, fun i => H (q.1, q.2.1, q.2.2 i))
    continuous_toFun := by fun_prop
    map_zero_left z := Prod.ext rfl (funext fun i => H.apply_zero (z.1, z.2 i))
    map_one_left z := Prod.ext rfl (funext fun i => H.apply_one (z.1, z.2 i)) }

/-- Theorem 1 for a multiplication with both unit laws up to free homotopy. -/
theorem complexity_eq_category [T2Space X] [CWComplex (univ : Set X)] [ConnectedSpace X]
    (m : C(X × X, X)) (e : X)
    (L : (m.comp ((const X e).prodMk (ContinuousMap.id X))).Homotopic (ContinuousMap.id X))
    (R : (m.comp ((ContinuousMap.id X).prodMk (const X e))).Homotopic (ContinuousMap.id X))
    (n : ℕ) : complexity X n = normalizedLSCategory (Fin n → X) := by
  have : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨D, h⟩ := difference m e L
  have bound := action_bound_based m e R n
  rw [shear_zero m D h, basedCategory_eq, zero_add, one_mul] at bound
  exact le_antisymm (bound.trans (tsub_le_iff_right.mpr le_rfl)) (category_le_complexity e n)

/-- Theorem 1 for connected CW H-spaces, with no associativity requirement. -/
theorem hSpace_complexity (X : Type u) [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] [ConnectedSpace X] [HSpace X] (n : ℕ) :
    complexity X n = normalizedLSCategory (Fin n → X) :=
  complexity_eq_category HSpace.hmul HSpace.e ⟨HSpace.eHmul.toHomotopy⟩
    ⟨HSpace.hmulE.toHomotopy⟩ n

/-- Identify the one-interval sampling space with the usual product. -/
def single (X : Type*) [TopologicalSpace X] (Y : Type*) [TopologicalSpace Y] :
    X × (Fin 1 → Y) ≃ₜ X × Y :=
  (Homeomorph.refl X).prodCongr (Homeomorph.funUnique (Fin 1) Y)

/-- Topological complexity in order two is ordinary topological complexity. -/
theorem complexity_one (X : Type*) [TopologicalSpace X] :
    complexity X 1 = topologicalComplexity X := by
  have eq : (single X X).toHomotopyEquiv.toFun.comp (sample X 1) = freePathEndpoints X := by
    have t : time (default : Fin 1) = 1 := by
      apply Subtype.ext
      norm_num [time, show (default : Fin 1).val = 0 from rfl]
    ext γ
    · rfl
    · change γ (time (default : Fin 1)) = γ 1
      rw [t]
  exact sectionalCategory_eq_of_homotopyEquiv (ContinuousMap.HomotopyEquiv.refl _)
    (single X X).toHomotopyEquiv (by rw [eq]; exact Homotopic.refl _)

/-- The ordinary shear map. -/
def ordinaryShear (A : C(X × Y, X)) : C(X × Y, X × X) := ContinuousMap.fst.prodMk A

lemma shear_one (A : C(X × Y, X)) :
    sectionalCategory (shear A 1) = sectionalCategory (ordinaryShear A) :=
  sectionalCategory_eq_of_homotopyEquiv (single X Y).toHomotopyEquiv
    (single X X).toHomotopyEquiv (Homotopic.refl _)

/-- The one-interval case of Theorem 1. -/
theorem hSpace_ordinary (X : Type u) [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] [ConnectedSpace X] [HSpace X] :
    topologicalComplexity X = normalizedLSCategory X := by
  rw [← complexity_one, hSpace_complexity]
  exact (Homeomorph.funUnique _ X).normalizedLSCategory_eq

/-- The one-interval case of Theorem 2 with based category. -/
theorem action_ordinary_based (A : C(X × Y, X)) (e : Y) (h : ∀ x, A (x, e) = x) :
    topologicalComplexity X ≤
      (sectionalCategory (ordinaryShear A) + 1) * (basedCategory e + 1) - 1 := by
  have eq : A.comp ((ContinuousMap.id X).prodMk (const X e)) = ContinuousMap.id X :=
    ContinuousMap.ext h
  have cat : basedCategory (units e 1) = basedCategory e :=
    sectionalCategory_eq_of_homotopyEquiv (ContinuousMap.HomotopyEquiv.refl Unit)
      (Homeomorph.funUnique (Fin 1) Y).toHomotopyEquiv (Homotopic.refl _)
  rw [← complexity_one, ← shear_one, ← cat]
  exact action_bound_based A e (by rw [eq]) 1

/-- The one-interval case of Theorem 2 with ordinary category. -/
theorem action_ordinary [PathConnectedSpace Y] (A : C(X × Y, X)) (e : Y)
    (h : ∀ x, A (x, e) = x) :
    topologicalComplexity X ≤
      (sectionalCategory (ordinaryShear A) + 1) * (normalizedLSCategory Y + 1) - 1 := by
  rw [← basedCategory_eq e]
  exact action_ordinary_based A e h

end TopComb.HSpaceComplexity
