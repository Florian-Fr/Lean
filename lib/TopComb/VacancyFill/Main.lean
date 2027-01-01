module

public import TopComb.VacancyFill.Apart
public import Mathlib.Tactic.Abel

/-!
# Surjectivity of the one-hole vacancy coordinates

Remove the lower endpoint and shift the upper endpoint within
their common edge. Subtracting the sum of the occupied centers
from the sum of all grid sites gives the prescribed point.
-/

@[expose] public section

noncomputable section

open TopComb.SquareBraids TopComb.SquareSnap TopComb.GridWire Finset
open scoped Classical

namespace TopComb.VacancyFill

variable {p q n : ℕ} {u v w : Site p q} {x y : Pt}

theorem shifted_sum (u v : Site p q) (x : Pt) :
    (∑ w, shift u v x w) = (∑ w : Site p q, xy w) + (xy u - x) := by
  simp [shift,sum_add_distrib]

/-- The labels for occupied sites enumerate every site except u. -/
def labels (h : n+1 = (p+1)*(q+1)) (u : Site p q) : Fin n ≃ ↥(univ.erase u) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe,card_erase_of_mem (mem_univ u),card_univ,sites,← h]
    omega)).symm

theorem remaining_sum (e : Fin n ≃ ↥(univ.erase u)) (f : Site p q → Pt) :
    (∑ i, f (e i).val) + f u = ∑ w, f w := by
  have he := e.sum_comp (fun w => f w.val)
  rw [he]
  rw [← (univ.erase u).sum_subtype (p := fun z => z ∈ univ.erase u) (fun _ => Iff.rfl) f]
  exact sum_erase_add _ _ (mem_univ _)

theorem vacancy (e : Fin n ≃ ↥(univ.erase u)) (hx : Inside u v x) :
    (∑ w : Site p q, xy w) - (∑ i, shift u v x (e i).val) = x := by
  have hh := remaining_sum e (shift u v x)
  rw [shift_base hx,shifted_sum] at hh
  apply sub_eq_iff_eq_add.mpr
  calc
    _ = (∑ w : Site p q, xy w) + (xy u - x) + (x - xy u) := by abel
    _ = _ := by rw [← hh]; abel

theorem onto (h : n + 1 = (p+1)*(q+1)) (x : Pt) (hx : x ∈ Wire p q) :
    ∃ t : Discrete n p q, (∑ v : Site p q, xy v) - (∑ i, t.val i) = x := by
  obtain ⟨u,v,hs,hi⟩ := interval x hx
  let e := labels h u
  have he (i : Fin n) : (e i).val ≠ u := (mem_erase.mp (e i).property).1
  refine ⟨⟨fun i => shift u v x (e i).val,fun _ => shift_box hi _,?_⟩,vacancy e hi⟩
  intro i j hij
  exact shift_apart hs hi (he i) (he j)
    (fun h' => hij (e.injective (Subtype.ext h')))

end TopComb.VacancyFill
