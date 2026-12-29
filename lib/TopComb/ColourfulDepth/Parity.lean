module

public import TopComb.ColourfulDepth.Cones
public import TopComb.ColourfulDepth.Systems

/-!
# The octahedron lemma by counting endpoints

Intersect the fibre of a generic direction with the nonnegative orthant.
A positive dependence gives a half-line. In the other case the intersection
is empty or a bounded interval with two endpoints. Counting its endpoints
modulo two gives the sum of umbrellas used in §2 of arXiv:1402.3413.
-/

@[expose] public section
noncomputable section
namespace TopComb.ColourfulDepth
open Finset Function
open scoped Classical

variable {d : ℕ} {u t : Idx d → ℝ} {i j : Idx d}

private theorem lower_end (h : Accept u t i) (hj : 0 < u j) : t j ≤ t i :=
  sub_nonneg.mp (nonneg_of_mul_nonneg_left (h j) hj)

private theorem upper_end (h : Accept u t i) (hj : u j < 0) : t i ≤ t j :=
  sub_nonpos.mp (nonpos_of_mul_nonneg_left (h j) hj)

private theorem ends (hu : ∀ i, u i ≠ 0) (hi : 0 < u i) (hj : u j < 0)
    (he : t i ≤ t j) (hl : ∀ l, 0 < u l → t l ≤ t i)
    (hr : ∀ l, u l < 0 → t j ≤ t l) (ht : Injective t) :
    (univ.filter (Accept u t)) = {i, j} := by
  ext k
  have ha : Accept u t k ↔ t i ≤ t k ∧ t k ≤ t j := by
    refine ⟨fun h => ⟨lower_end h hi, upper_end h hj⟩, fun h l => ?_⟩
    rcases lt_or_gt_of_ne (hu l) with hu'|hu'
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h.2.trans (hr l hu'))) hu'.le
    exact mul_nonneg (sub_nonneg.mpr ((hl l hu').trans h.1)) hu'.le
  simp only [mem_filter, mem_univ, true_and, ha, mem_insert, mem_singleton]
  refine ⟨fun h => ?_, ?_⟩
  · rcases lt_or_gt_of_ne (hu k) with hn|hp
    · exact Or.inr (ht (h.2.antisymm (hr k hn)))
    · exact Or.inl (ht ((hl k hp).antisymm h.1))
  rintro (rfl|rfl)
  · exact ⟨le_rfl, he⟩
  exact ⟨he, le_rfl⟩

theorem sum_accept (hu : ∀ i, u i ≠ 0) (hp : 0 < u 0) (ht : Injective t) :
    (∑ i, if Accept u t i then (1 : ZMod 2) else 0) = if ∀ i, 0 < u i then 1 else 0 := by
  rw [sum_boole]
  split_ifs with h
  · obtain ⟨i, _, hi⟩ := exists_max_image univ t univ_nonempty
    have he : (univ.filter (Accept u t)) = {i} := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun hk => ht ((hi k (mem_univ _)).antisymm (lower_end hk (h i))), ?_⟩
      rintro rfl l
      exact mul_nonneg (sub_nonneg.mpr (hi _ (mem_univ _))) (h l).le
    simp [he]
  push Not at h
  obtain ⟨j, hj⟩ := h
  by_cases hn : (univ.filter (Accept u t)).Nonempty
  · obtain ⟨k, hk⟩ := hn
    have ha := (mem_filter.mp hk).2
    obtain ⟨l, hl, hle⟩ := exists_max_image (univ.filter fun i => 0 < u i) t
      ⟨0, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
    obtain ⟨r, hr, hre⟩ := exists_min_image (univ.filter fun i => u i < 0) t
      ⟨j, mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne hj (hu j)⟩⟩
    have hl' := (mem_filter.mp hl).2
    have hr' := (mem_filter.mp hr).2
    have hne : l ≠ r := by rintro rfl; linarith
    rw [ends hu hl' hr' ((lower_end ha hl').trans (upper_end ha hr'))
      (fun i hi => hle i (mem_filter.mpr ⟨mem_univ _, hi⟩))
      (fun i hi => hre i (mem_filter.mpr ⟨mem_univ _, hi⟩)) ht,
      card_pair hne]
    decide
  simp [not_nonempty_iff_eq_empty.mp hn]

/-- A labelled configuration of `d+1` colour classes in dimension `d`. -/
abbrev Points (d : ℕ) := Idx d → Row d

/-- The tuple selected by one vertex index for each colour. -/
def rainbow (F : Points d) (x : Tuple (d+1)) : Row d := fun i => F i (x i)
/-- Indicator of the full choices containing the origin, modulo two. -/
def system (F : Points d) : System (d+1) := fun x =>
  if Hit (rainbow F x) then 1 else 0

theorem octahedron {F : Points d} (w : Point d) (hf : ∀ x, Frame (rainbow F x))
    (hg : ∀ x j, Frame (update (rainbow F x) j w)) : Oct univ (system F) := by
  let g (i : Idx d) (x : Tuple (d+1)) : ZMod 2 := if Cone w (rainbow F x) i then 1 else 0
  have he : system F = ∑ i, g i := by
    funext x
    obtain ⟨u, hu⟩ := (hf x).direction
    obtain ⟨t, ht, hc⟩ := exists_parameters (hf x) (hg x) hu
    simp only [system, g, hc, hu.hit_iff (hf x), Finset.sum_apply]
    exact (sum_accept hu.ne (by rw [hu.first]; exact zero_lt_one) ht).symm
  rw [he]
  apply Oct.sum
  intro i hi
  refine Oct.part hi fun x y h => ?_
  have hh : Cone w (rainbow F x) i ↔ Cone w (rainbow F y) i :=
    cone_congr fun k hk => congrArg (F k) (h _ hk)
  simp only [g, hh]

end TopComb.ColourfulDepth
