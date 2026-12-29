module

public import TopComb.Elser.Decomposition
public import TopComb.Elser.Strict
public import TopComb.Elser.Euler

/-! # Elser numbers, arXiv:1905.11330 -/

@[expose] public section
noncomputable section
namespace TopComb.Elser
open Finset
open scoped Classical

variable {V E : Type}

variable {G : Graph V E} {D : Finset E} {A U W : Finset V} {x y : V} {e : E}

/-- Proposition 6.4 in the introduction's sign convention. -/
theorem chi_signs (hg : G.Conn) (hn : 2 ≤ #G.v) :
    ((-1:ℤ)^(#G.e + #G.v) * G.chi ∅ ≤ 0) ∧
      (∀ v ∈ G.v, G.chi {v} = 0) ∧
      ∀ U ⊆ G.v, U.Nonempty → 0 ≤ (-1:ℤ)^(#G.e + #G.v) * G.chi U := by
  refine ⟨?_,?_,?_⟩
  · rw [← beta_chi,← els_zero]
    exact (signs hg hn).1
  · intro x hx
    have h := beta_single hx (has_edge hg hn)
    rw [beta_chi] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by decide))
  · intro U hu h
    rw [← beta_chi]
    exact beta_nonneg hg h hu

/-- The excluded one-vertex case of Theorem 1.2. -/
theorem singleton_value (hl : G.Loopless) (hv : G.v = {x}) (k : ℕ) : G.els k = 1 := by
  have he : G.e = ∅ := eq_empty_of_forall_notMem fun a h => by
    have hm := G.ends a h
    simp only [hv,mem_singleton] at hm
    exact hl _ h (hm.1.trans hm.2.symm)
  have hm : G.Nucleus {x} ∅ := ⟨by simp,by
    intro u hu v hv
    rw [mem_singleton] at hu hv
    rw [hu,hv]
    exact link_refl _ _ _,by simp,by simp [he]⟩
  have hn : ¬ G.Nucleus ∅ ∅ := fun h => not_nonempty_empty h.1
  unfold Graph.els
  rw [hv,show ({x} : Finset V) = insert x ∅ from rfl,sum_powerset_insert (notMem_empty _)]
  simp [Graph.weight,he,hm,hn]

end TopComb.Elser
