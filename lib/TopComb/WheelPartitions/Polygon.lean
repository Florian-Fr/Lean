module

public import TopComb.WheelPartitions.Rays

/-!
# Convex hull and sides of the central polygon

Each vertical section is the interval between one of the lower chords
and the horizontal upper chord. All vertices are strictly exposed.
-/

@[expose] public section

noncomputable section

open Set

namespace TopComb.WheelPartitions.Frame

variable {m : ℕ} {F : Frame m} {p : Plane}

namespace Valid

variable (h : F.Valid)
include h

theorem bracket (hp : p ∈ F.cell none) :
    ∃ i : Fin m, F.r * F.t i ≤ p 0 ∧ p 0 ≤ F.r * F.t (i.val+1) := by
  obtain ⟨ha, hb⟩ := h.horiz (central_iff.mp hp)
  have hb' : ∃ j : ℕ, j < m ∧ p 0 ≤ F.r * F.t (j+1) := by
    have hm := h.size
    exact ⟨m-1, by omega, by rw [show m-1+1=m by omega, h.finish]; exact hb⟩
  classical
  obtain ⟨hj, hj'⟩ := Nat.find_spec hb'
  refine ⟨⟨_, hj⟩, ?_, hj'⟩
  let k := Nat.find hb'
  change F.r * F.t k ≤ p 0
  by_cases h0 : k = 0
  · rw [h0, h.start]; exact ha
  have hk := Nat.find_min hb' (show k - 1 < k by omega)
  rw [show k - 1 + 1 = k by omega] at hk
  exact (lt_of_not_ge (fun ht => hk ⟨((Nat.sub_le k 1).trans_lt hj), ht⟩)).le

theorem polygon : F.cell none = convexHull ℝ (range F.vertex) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (F.convex_cell _))
  · intro p hp
    obtain ⟨i, hlo, hhi⟩ := h.bracket hp
    have hs := central_iff.mp hp
    have hx := h.horiz hs
    let a := F.onLine (some i) F.r (p 0)
    let b := F.onLine none F.r (p 0)
    have ha : a 1 ≤ p 1 := by
      change F.b + (F.t i + F.t (i.val+1))*p 0 - F.r*(F.H + F.t i * F.t (i.val+1)) ≤ p 1
      linarith [h.bottom hs i.isLt]
    have hb : p 1 ≤ b 1 := by
      change p 1 ≤ F.b + (-F.w+F.w)*p 0 - F.r*(F.H + -F.w * F.w)
      linarith [h.top hs]
    have hm : p 1 ∈ segment ℝ (a 1) (b 1) := by
      rw [segment_eq_Icc (ha.trans hb)]
      exact ⟨ha, hb⟩
    obtain ⟨s, t, hs', ht, hst, he⟩ := hm
    have eq : s • a + t • b = p := by
      ext j
      fin_cases j
      · change s * p 0 + t * p 0 = p 0
        rw [← add_mul, hst, one_mul]
      · exact he
    rw [← eq]
    exact convex_convexHull ℝ (range F.vertex)
      (h.onLine_mem (some i) hlo hhi) (h.onLine_mem none hx.1 hx.2) hs' ht hst
  · rintro _ ⟨i, rfl⟩
    exact central_iff.mpr (h.side_bound (Nat.le_of_lt_succ i.isLt))

theorem distinct : Function.Injective F.vertex := by
  intro i j he
  have ex : F.r * F.t i = F.r * F.t j := congrArg (fun p : Plane => p 0) he
  have et := mul_left_cancel₀ h.pos.ne' ex
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact ((h.inc _ _ hlt (by omega)).ne et).elim
  · exact heq
  · exact ((h.inc _ _ hgt (by omega)).ne et.symm).elim

/-- The tangent line at each parameter separates that vertex from the
convex hull of all other vertices. -/
theorem exposed (i : Fin (m+1)) :
    F.vertex i ∉ convexHull ℝ (F.vertex '' {j | j ≠ i}) := by
  let G (p : Plane) := 2 * F.t i * p 0 - p 1
  let S := {p | G p < G (F.vertex i)}
  have hc : Convex ℝ S := by
    intro p hp q hq s t hs ht hst
    have eq : G (s • p + t • q) = s * G p + t * G q := by simp [G]; ring
    change G (s • p + t • q) < _
    rw [eq]
    have h₁ : G p < G (F.vertex i) := hp
    have h₂ : G q < G (F.vertex i) := hq
    have h₃ : G (F.vertex i) = (s+t) * G (F.vertex i) := by rw [hst, one_mul]
    rcases hs.eq_or_lt with rfl | hpos
    · simp only [zero_add] at hst
      simpa [hst] using h₂
    · nlinarith [mul_lt_mul_of_pos_left h₁ hpos, mul_le_mul_of_nonneg_left h₂.le ht]
  suffices F.vertex '' {j | j ≠ i} ⊆ S from
    fun hm => (lt_irrefl (G (F.vertex i))) (convexHull_min this hc hm)
  rintro _ ⟨j, hj, rfl⟩
  have hn : F.t j ≠ F.t i := fun he =>
    hj (h.distinct (show F.vertex j = F.vertex i by rw [vertex, vertex, he]))
  change 2 * F.t i * (F.r * F.t j) - (F.b + F.r * (F.t j ^ 2 - F.H)) <
    2 * F.t i * (F.r * F.t i) - (F.b + F.r * (F.t i ^ 2 - F.H))
  linarith [mul_pos h.pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))]

end Valid
end TopComb.WheelPartitions.Frame
