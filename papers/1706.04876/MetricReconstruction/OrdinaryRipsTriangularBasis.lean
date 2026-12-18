module

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.PrincipalIdealDomain

public section

/-!
# A finite triangular spanning criterion

Successive differences turn an upper triangular matrix of ones into the
identity. When the ambient free abelian group has the expected rank, the
coordinate map is injective as well as surjective.
-/

namespace MetricReconstruction

/-- A family spans a finite free abelian group of rank at most its size if there
are integral linear coordinate functionals whose values on it form the upper
triangular matrix of ones. -/
theorem span_eq_top_of_triangular_coordinates {V : Type*} [AddCommGroup V] [Module ℤ V]
    [Module.Free ℤ V] [Module.Finite ℤ V] {d : ℕ} (hd : Module.finrank ℤ V ≤ d)
    (v : Fin d → V) (p : Fin d → V →ₗ[ℤ] ℤ)
    (hpair : ∀ i j, p i (v j) = if i ≤ j then 1 else 0) :
    Submodule.span ℤ (Set.range v) = ⊤ := by
  let prev (j : Fin d) : Fin d := ⟨j.val - 1, (Nat.sub_le _ _).trans_lt j.isLt⟩
  let w (j : Fin d) : V := if 0 < j.val then v j - v (prev j) else v j
  have hprev (i j : Fin d) (hj : 0 < j.val) : i ≤ prev j ↔ i < j := by
    rw [Fin.le_iff_val_le_val, Fin.lt_def]
    change i.val ≤ j.val - 1 ↔ i.val < j.val
    omega
  have hpw (i j : Fin d) : p i (w j) = if i = j then 1 else 0 := by
    by_cases hj : 0 < j.val
    · simp only [w, ite_eq_left hj, map_sub, hpair, hprev i j hj]
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, hij.le, hij.ne]
      · simp
      · simp [hji.not_ge, hji.not_gt, hji.ne']
    · simp only [w, ite_eq_right hj, hpair]
      have he : i ≤ j ↔ i = j := by
        constructor
        · intro hij
          apply Fin.ext
          have hi := Fin.le_iff_val_le_val.mp hij
          omega
        · rintro rfl
          exact le_rfl
      by_cases hij : i = j
      · subst i
        simp
      · have hn : ¬ i ≤ j := fun hle => hij (he.mp hle)
        rw [ite_eq_right hn, ite_eq_right hij]
  let f := LinearMap.pi p
  have hcomb (a : Fin d → ℤ) : f (∑ j, a j • w j) = a := by
    funext i
    change p i (∑ j, a j • w j) = a i
    simp [map_sum, hpw, mul_ite]
  have hrank : Module.finrank ℤ (Fin d → ℤ) = d := Module.finrank_fin_fun ℤ
  have hinj : Function.Injective f :=
    (OrzechProperty.bijective_of_surjective_of_finrank_le f
      (fun a => ⟨∑ j, a j • w j, hcomb a⟩)
      (by change Module.finrank ℤ V ≤ Module.finrank ℤ (Fin d → ℤ); rwa [hrank])).1
  have hvmem (i : Fin d) : v i ∈ Submodule.span ℤ (Set.range v) :=
    Submodule.subset_span (Set.mem_range_self i)
  have hwmem (j : Fin d) : w j ∈ Submodule.span ℤ (Set.range v) := by
    by_cases hj : 0 < j.val
    · simpa only [w, ite_eq_left hj] using
        Submodule.sub_mem (Submodule.span ℤ (Set.range v)) (hvmem j) (hvmem (prev j))
    · simpa only [w, ite_eq_right hj] using hvmem j
  apply top_unique
  intro x _
  have hx : ∑ j, f x j • w j = x := hinj (hcomb (f x))
  rw [← hx]
  refine Submodule.sum_mem _ fun j _ => ?_
  exact (Submodule.span ℤ (Set.range v)).toAddSubgroup.zsmul_mem (hwmem j) (f x j)

end MetricReconstruction
