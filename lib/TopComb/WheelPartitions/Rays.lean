module

public import TopComb.WheelPartitions.Contacts

/-!
# The polygon and the exterior cells

The maximality domains of the side functions have explicit parametric
descriptions in terms of each chord and the two rays at its endpoints.
-/

@[expose] public section

noncomputable section

open Set

namespace TopComb.WheelPartitions

/-- The region beyond a chord between the outward rays from a common point. -/
def exterior (b u v : Plane) : Set Plane :=
  {p | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ 1 ≤ s+t ∧ p = b + s • (u - b) + t • (v - b)}

namespace Frame

variable {m : ℕ} {F : Frame m} {x l : ℝ}

/-- The point on the extended chord at abscissa `x` after dilation by `l`. -/
def onLine (F : Frame m) (i : Edge m) (l x : ℝ) : Plane :=
  !₂[x, F.b + (F.lo i + F.hi i) * x - l * (F.H + F.lo i * F.hi i)]

theorem onLine_eq (F : Frame m) (i : Edge m) (s t : ℝ) :
    F.onLine i ((s+t)*F.r) ((s*F.lo i + t*F.hi i)*F.r) =
      F.hub + s • (F.pt (F.lo i) - F.hub) + t • (F.pt (F.hi i) - F.hub) := by
  ext j
  fin_cases j <;> simp [onLine, pt, hub] <;> ring

namespace Valid

variable (h : F.Valid)
include h

theorem coordinates (i : Edge m) (ha : l * F.lo i ≤ x) (hb : x ≤ l * F.hi i) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ (s+t)*F.r = l ∧
      F.onLine i l x =
      F.hub + s • (F.pt (F.lo i) - F.hub) + t • (F.pt (F.hi i) - F.hub) := by
  let D := (F.hi i - F.lo i) * F.r
  let s := (l * F.hi i - x) / D
  let t := (x - l * F.lo i) / D
  have hd : 0 < D := mul_pos (sub_pos.mpr (h.span i)) h.pos
  have hl : (s+t)*F.r = l := by
    dsimp [s, t]
    rw [← add_div, div_mul_eq_mul_div, div_eq_iff hd.ne']
    dsimp [D]; ring
  have hx : (s*F.lo i + t*F.hi i)*F.r = x := by
    dsimp [s, t]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_mul_eq_mul_div,
      div_eq_iff hd.ne']
    dsimp [D]; ring
  refine ⟨s, t, div_nonneg (sub_nonneg.mpr hb) hd.le,
    div_nonneg (sub_nonneg.mpr ha) hd.le, hl, ?_⟩
  rw [← F.onLine_eq, hl, hx]

theorem exterior_eq (i : Edge m) :
    F.cell (some i) = exterior F.hub (F.pt (F.lo i)) (F.pt (F.hi i)) := by
  ext p
  rw [outer_iff]
  constructor
  · rintro ⟨hl, hp⟩
    have hx := h.contact hp rfl
    obtain ⟨s, t, hs, ht, he, hst⟩ := h.coordinates i hx.1 hx.2
    refine ⟨s, t, hs, ht, le_of_mul_le_mul_right (by rw [he, one_mul]; exact hl) h.pos, ?_⟩
    rw [← hst]
    ext j
    fin_cases j
    · rfl
    · exact h.ordinate (i := i) rfl
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    have hpeak₁ := h.peak i (u := F.lo i) (.inl rfl)
    have hpeak₂ := h.peak i (u := F.hi i) (.inr rfl)
    rw [gauge_combo, hpeak₁, hpeak₂]
    constructor
    · rw [← add_mul]
      exact le_mul_of_one_le_left h.pos.le hst
    · intro j
      rw [gauge_combo]
      obtain ⟨⟨a, ha, ea⟩, b, hb, eb⟩ := h.ends i
      rw [ea, eb]
      exact add_le_add (mul_le_mul_of_nonneg_left (h.side_bound ha j) hs)
        (mul_le_mul_of_nonneg_left (h.side_bound hb j) ht)

theorem onLine_mem (i : Edge m) (ha : F.r * F.lo i ≤ x) (hb : x ≤ F.r * F.hi i) :
    F.onLine i F.r x ∈ convexHull ℝ (range F.vertex) := by
  obtain ⟨s, t, hs, ht, he, hst⟩ := h.coordinates i ha hb
  have hsum : s+t=1 := mul_right_cancel₀ h.pos.ne' (by rw [he,one_mul])
  obtain ⟨⟨a, h₁, ea⟩, b, h₂, eb⟩ := h.ends i
  rw [hst, ea, eb, smul_sub, smul_sub]
  have e : s • F.hub + t • F.hub = F.hub := by rw [← add_smul, hsum, one_smul]
  have hr : s • F.pt (F.t a) + t • F.pt (F.t b) ∈ convexHull ℝ (range F.vertex) :=
    convex_convexHull ℝ (range F.vertex)
      (subset_convexHull ℝ (range F.vertex) ⟨⟨a, Nat.lt_succ_of_le h₁⟩, rfl⟩)
      (subset_convexHull ℝ (range F.vertex) ⟨⟨b, Nat.lt_succ_of_le h₂⟩, rfl⟩) hs ht hsum
  convert hr using 1
  calc
    _ = s • F.pt (F.t a) + t • F.pt (F.t b) + F.hub - (s • F.hub + t • F.hub) := by abel
    _ = _ := by rw [e]; abel

end Valid
end Frame
end TopComb.WheelPartitions
