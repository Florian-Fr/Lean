module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-! # Counting distinct zeros in successive sign-changing intervals -/

namespace TopComb.Rips

private theorem zero_between {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hc : Continuous f)
    (sign : f a * f b < 0) : ∃ x ∈ Set.Ioo a b, f x = 0 := by
  rcases mul_neg_iff.mp sign with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact intermediate_value_Ioo' hab.le hc.continuousOn ⟨hb,ha⟩
  · exact intermediate_value_Ioo hab.le hc.continuousOn ⟨ha,hb⟩

/-- There is a distinct interior zero for every strict sign change on an ordered finite grid. -/
theorem exists_ordered_zeros {N : ℕ} (t : Fin (N+1) → ℝ) (mono : StrictMono t) (f : ℝ → ℝ)
    (hc : Continuous f) (sign : ∀ i : Fin N, f (t i.castSucc) * f (t i.succ) < 0) :
    ∃ C : Finset ℝ, C.card = N ∧ ∀ x ∈ C, x ∈ Set.Ioo (t 0) (t (Fin.last N)) ∧ f x = 0 := by
  classical
  choose z hz he using fun i : Fin N => zero_between (mono i.castSucc_lt_succ) hc (sign i)
  have strict : StrictMono z := fun i j hij =>
    (hz i).2.trans ((mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (hz j).1)
  refine ⟨Finset.univ.image z, by simp [Finset.card_image_of_injective _ strict.injective], ?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨⟨(mono.monotone (Fin.zero_le _)).trans_lt (hz i).1,
    (hz i).2.trans_le (mono.monotone (Fin.le_last _))⟩, he i⟩

/-- Three sign changes in the first grid interval and one in each other interval give N+2 distinct zeros. -/
theorem exists_extra_crossings {N : ℕ} (t : Fin (N+1) → ℝ) (mono : StrictMono t) (f : ℝ → ℝ)
    (hc : Continuous f) (sign : ∀ i : Fin N, f (t i.castSucc) * f (t i.succ) < 0)
    (hN : 0 < N) {u v : ℝ} (hu : t 0 < u) (hv : u < v) (h1 : v < t ⟨1,by omega⟩)
    (hfu : f (t 0) * f u < 0) (hfuv : f u * f v < 0) (hfv : f v * f (t ⟨1,by omega⟩) < 0) :
    ∃ C : Finset ℝ, C.card = N+2 ∧ ∀ x ∈ C, x ∈ Set.Ioo (t 0) (t (Fin.last N)) ∧ f x = 0 := by
  classical
  let grid (i : Fin (N+1)) := if i = 0 then v else t i
  have inc : StrictMono grid := by
    intro i j hij
    have hj : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i) hij).ne'
    simp only [grid, ite_eq_right hj]
    split_ifs with hi
    · have hjpos : 0 < j.val := Nat.pos_of_ne_zero fun e => hj (Fin.ext e)
      exact h1.trans_le (mono.monotone (show (1:ℕ) ≤ j.val from hjpos))
    · exact mono hij
  have cross (i : Fin N) : f (grid i.castSucc) * f (grid i.succ) < 0 := by
    simp only [grid, ite_eq_right i.succ_ne_zero]
    split_ifs with hi
    · have ez : i.val = 0 := congrArg Fin.val hi
      have e : i.succ = (⟨1,by omega⟩ : Fin (N+1)) := Fin.ext (by simpa using congrArg Nat.succ ez)
      simpa only [e] using hfv
    · exact sign i
  obtain ⟨C,card,roots⟩ := exists_ordered_zeros grid inc f hc cross
  have last_ne : Fin.last N ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this; omega
  simp only [grid, ite_eq_left rfl, ite_eq_right last_ne] at roots
  obtain ⟨a,ha,fa⟩ := zero_between hu hc hfu
  obtain ⟨b,hb,fb⟩ := zero_between hv hc hfuv
  have a_lt : a < v := ha.2.trans hv
  have b_lt : b < v := hb.2
  have ab : a ≠ b := (ha.2.trans hb.1).ne
  have an : a ∉ C := fun h => a_lt.asymm (roots a h).1.1
  have bn : b ∉ C := fun h => b_lt.asymm (roots b h).1.1
  have v_lt : v < t (Fin.last N) := h1.trans_le (mono.monotone (Fin.le_last _))
  refine ⟨insert a (insert b C), by simp [ab,an,bn,card], ?_⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact ⟨⟨ha.1,a_lt.trans v_lt⟩,fa⟩
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact ⟨⟨hu.trans hb.1,b_lt.trans v_lt⟩,fb⟩
  obtain ⟨h,fx⟩ := roots x hx
  exact ⟨⟨hu.trans (hv.trans h.1),h.2⟩,fx⟩

end TopComb.Rips
