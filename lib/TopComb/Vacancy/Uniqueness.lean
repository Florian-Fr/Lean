module

public import TopComb.Vacancy.Recover
public import TopComb.VacancyFill.Main

/-!
# The one-vacancy map is a continuous bijection

Labeling both placements by their lower sites identifies them whenever
their traces agree.
-/

@[expose] public section

noncomputable section

open TopComb.SquareBraids TopComb.SquareSnap TopComb.GridWire
open scoped Classical

namespace TopComb.Vacancy

variable {p q n : ℕ}

variable (t : Discrete n p q) (h : n+1 = (p+1)*(q+1))

variable (s : Discrete n p q)

theorem same_hole (he : trace t = trace s) : hole h t = hole h s :=
  high_unique (upper t h) (by rw [he]; exact upper s h)

include h in
theorem same_sites (he : trace t = trace s) : Set.range (base t) = Set.range (base s) := by
  ext v
  simp only [Set.mem_range,← not_iff_not,← missing t h,← missing s h,same_hole t h s he]

include h in
theorem same_tile (he : trace t = trace s) {i j : Fin n} (hb : base t i = base s j) :
    t.val i = s.val j := by
  have hu : Moving t i ↔ Moving s j := by
    rw [moving_iff t h,moving_iff s h,he,hb]
  by_cases hi : Moving t i
  · have H := he
    rw [moving_trace t h hi,moving_trace s h (hu.mp hi),hb,same_hole t h s he] at H
    exact sub_right_inj.mp H
  have hx : xy (base t i) = t.val i := not_not.mp hi
  have hy : xy (base s j) = s.val j := not_not.mp (mt hu.mpr hi)
  rw [← hx,← hy,hb]

include h in
theorem relabel (he : trace t = trace s) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, t.val i = s.val (e i) := by
  let f := Equiv.ofInjective (base t) (injective t)
  let g := Equiv.ofInjective (base s) (injective s)
  let k : Set.range (base t) ≃ Set.range (base s) :=
    Equiv.subtypeEquivRight fun v => Set.ext_iff.mp (same_sites t h s he) v
  refine ⟨f.trans (k.trans g.symm),fun i => same_tile t h s he ?_⟩
  exact congrArg Subtype.val (g.apply_symm_apply (k (f i))).symm

/-- The vacancy as a point of the wireframe. -/
def vacancy (h : n+1 = (p+1)*(q+1)) : UX n p q → ↥(Wire p q) :=
  Quotient.lift (fun x : Discrete n p q => ⟨trace x,wire x h⟩) (by
    rintro x y ⟨e,he⟩
    apply Subtype.ext
    change trace x = trace y
    rw [trace,trace,Finset.sum_congr rfl (fun i _ => he i),Equiv.sum_comp e y.val])

theorem bijective : Function.Bijective (vacancy h) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y (fun a b he => Quotient.sound ?_)
    exact relabel a h b (congrArg Subtype.val he)
  rintro ⟨x,hx⟩
  obtain ⟨a,ha⟩ := VacancyFill.onto h x hx
  exact ⟨Quotient.mk _ a,Subtype.ext ha⟩

theorem continuous : Continuous (vacancy h) := by
  apply continuous_quot_lift
  apply Continuous.subtype_mk
  unfold trace
  fun_prop

end TopComb.Vacancy
