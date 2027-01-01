module

public import TopComb.Vacancy.Trace

/-!
# Recovering the occupied sites from a vacancy

The ceiling of the vacancy identifies the unused vertex. Its floor
identifies the only possible nonstationary tile.
-/

@[expose] public section

noncomputable section

open TopComb.SquareBraids TopComb.SquareSnap TopComb.GridWire
open scoped Classical

namespace TopComb.Vacancy

variable {p q n : ℕ}

theorem box_site (u : Site p q) : Box p q (xy u) := by
  obtain ⟨⟨i,j⟩,rfl⟩ := toLex.surjective u
  have h := i.isLt
  have g := j.isLt
  simp only [Box,xy,ofLex_toLex]
  exact ⟨⟨by positivity,by exact_mod_cast Nat.le_of_lt_succ h⟩,
    by positivity,by exact_mod_cast Nat.le_of_lt_succ g⟩

theorem small {i j : ℕ} (h : (i:ℝ) < j + 1) (g : (j:ℝ) < i + 1) :
    (i:ℝ) = j := by
  have h₁ : i < j+1 := by exact_mod_cast h
  have h₂ : j < i+1 := by exact_mod_cast g
  rw [show i = j by omega]

theorem low_unique {x : Pt} {a b : Site p q} (ha : low x (xy a)) (hb : low x (xy b)) :
    a = b :=
  xy_inj (Prod.ext (small (ha.1.1.trans_lt hb.1.2) (hb.1.1.trans_lt ha.1.2))
    (small (ha.2.1.trans_lt hb.2.2) (hb.2.1.trans_lt ha.2.2)))

theorem high_unique {x : Pt} {a b : Site p q} (ha : high x (xy a)) (hb : high x (xy b)) :
    a = b :=
  xy_inj (Prod.ext (small (ha.1.2.trans_le (by gcongr; exact hb.1.1))
    (hb.1.2.trans_le (by gcongr; exact ha.1.1)))
    (small (ha.2.2.trans_le (by gcongr; exact hb.2.1))
      (hb.2.2.trans_le (by gcongr; exact ha.2.1))))

variable (t : Discrete n p q) (h : n+1 = (p+1)*(q+1))

include h in
theorem wire : trace t ∈ Wire p q := by
  by_cases he : ∃ i, Moving t i
  · obtain ⟨i,hi⟩ := he
    obtain ⟨hl,hu,hc⟩ := bounds t h hi
    have ha := box_site (base t i)
    have hb := box_site (hole h t)
    refine ⟨⟨⟨ha.1.1.trans hl.1.1,hu.1.1.trans hb.1.2⟩,
      ha.2.1.trans hl.2.1,hu.2.1.trans hb.2.2⟩,?_⟩
    exact hc.imp (fun e => ⟨(ofLex (base t i)).1.val,e⟩) (fun e => ⟨(ofLex (base t i)).2.val,e⟩)
  rw [fixed t h he]
  exact ⟨box_site _,Or.inl ⟨(ofLex (hole h t)).1.val,rfl⟩⟩

include h in
theorem moving_iff (i : Fin n) : Moving t i ↔ low (trace t) (xy (base t i)) := by
  refine ⟨fun hi => (bounds t h hi).1,fun hl => ?_⟩
  by_cases he : ∃ j, Moving t j
  · obtain ⟨j,hj⟩ := he
    rw [injective t (low_unique hl (bounds t h hj).1)]
    exact hj
  rw [fixed t h he] at hl
  have hh : low (xy (hole h t)) (xy (hole h t)) := by simp [low]
  exact ((missing t h _).mp (low_unique hl hh) ⟨i,rfl⟩).elim

end TopComb.Vacancy
