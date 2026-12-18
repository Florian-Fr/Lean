module

public import GeodesicComplexity.OctaWalk
public import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section

/-! # Continuous crossings of a folded path

In a list of distinct reflections, every coordinate at which a reflection remains to be
applied can only increase. After each reflection the two coordinates away from its mirror
are nonnegative. Thus the segment towards an unfolded point crosses the prescribed first
side within the face, continuously in both endpoints whenever the target coordinate is
positive.
-/

noncomputable section

namespace GeodesicComplexity.Octahedron

@[fun_prop] lemma continuous_unfoldList (l : List (Fin 3)) : Continuous (unfoldList l) := by
  induction l with
  | nil => exact continuous_id
  | cons i l ih =>
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => ?_)
    have h (k : Fin 3) : Continuous (fun y => unfoldList l y k) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).comp ih
    change Continuous (fun y => if j = i then -unfoldList l y i else
      unfoldList l y j + unfoldList l y i)
    by_cases hj : j = i
    · simpa [hj] using (h i).neg
    · simp only [hj, ↓reduceIte]; exact (h j).add (h i)

/-- A coordinate that has not been reflected increases weakly through the unfolding.
Adding that coordinate to any other gives a nonnegative number. -/
private theorem unfold_coords {y : Vec} (hy : ∀ j, 0 ≤ y j)
    {l : List (Fin 3)} (hl : l.Nodup) (i : Fin 3) (hi : i ∉ l) :
    y i ≤ unfoldList l y i ∧ ∀ j, 0 ≤ unfoldList l y j + unfoldList l y i := by
  induction l generalizing i with
  | nil => exact ⟨le_rfl, fun j => add_nonneg (hy j) (hy i)⟩
  | cons k l ih =>
    obtain ⟨hk, hnd⟩ := List.nodup_cons.mp hl
    obtain ⟨hik, hi⟩ := not_or.mp (mt List.mem_cons.mpr hi)
    obtain ⟨h₁, h₂⟩ := ih hnd i hi
    have h₃ := (hy k).trans (ih hnd k hk).1
    change y i ≤ bounce k (unfoldList l y) i ∧
      ∀ j, 0 ≤ bounce k (unfoldList l y) j + bounce k (unfoldList l y) i
    simp only [bounce_apply, hik, ↓reduceIte]
    refine ⟨h₁.trans (le_add_of_nonneg_right h₃), fun j => ?_⟩
    split
    · linarith [hy i]
    · linarith [h₂ j]

/-- The point where the straight unfolded segment first meets side `i`. -/
def firstCross (i : Fin 3) (l : List (Fin 3)) (x y : Vec) : Vec :=
  let v := unfoldList l y
  (v i / (v i + x i)) • x + (x i / (v i + x i)) • bounce i v

private lemma crossing_denom {i : Fin 3} {l : List (Fin 3)} {x y : Vec}
    (hl : (i :: l).Nodup) (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    (hy' : ∀ j ∈ i :: l, 0 < y j) : 0 < unfoldList l y i + x i := by
  obtain ⟨hi, hnd⟩ := List.nodup_cons.mp hl
  exact add_pos_of_pos_of_nonneg
    ((hy' i (List.mem_cons_self ..)).trans_le (unfold_coords hy hnd i hi).1) (hx i)

/-- The first crossing of an unfolded path in Section 3.3 of arXiv:2508.19362 splits the
straight length into the length of a face segment and that of the shorter unfolding. -/
theorem firstCross_spec {i : Fin 3} {l : List (Fin 3)} {x y : Vec}
    (hl : (i :: l).Nodup) (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    (hy' : ∀ j ∈ i :: l, 0 < y j) (hs : (∑ j, x j) = ∑ j, y j) :
    (∀ j, 0 ≤ firstCross i l x y j) ∧ (∑ j, firstCross i l x y j) = (∑ j, x j) ∧
    firstCross i l x y i = 0 ∧
    dist x (firstCross i l x y) + dist (firstCross i l x y) (unfoldList l y) =
      dist x (unfoldList (i :: l) y) := by
  have hd := crossing_denom hl hx hy hy'
  obtain ⟨hi, hnd⟩ := List.nodup_cons.mp hl
  obtain ⟨hv, hv'⟩ := unfold_coords hy hnd i hi
  let v := unfoldList l y
  let a := v i / (v i + x i)
  let b := x i / (v i + x i)
  have ha : 0 ≤ a := div_nonneg ((hy i).trans hv) hd.le
  have hb : 0 ≤ b := div_nonneg (hx i) hd.le
  have hab : a + b = 1 := by unfold a b; rw [← add_div, div_self hd.ne']
  let u := firstCross i l x y
  have he : u i = 0 := by
    change a * x i + b * bounce i v i = 0
    rw [bounce_apply, ite_eq_left rfl]
    unfold a b
    ring
  have hu : (∑ j, u j) = ∑ j, x j := by
    change (∑ j, (a * x j + b * bounce i v j)) = ∑ j, x j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_bounce]
    unfold v
    rw [sum_unfoldList, ← hs, ← add_mul, hab, one_mul]
  refine ⟨fun j => ?_, hu, he, ?_⟩
  · by_cases hj : j = i
    · exact hj.symm ▸ le_of_eq he.symm
    have hp : 0 ≤ bounce i v j := by rw [bounce_apply, ite_eq_right hj]; exact hv' j
    exact add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb hp)
  · have hm : u ∈ segment ℝ x (bounce i v) := ⟨a, b, ha, hb, hab, rfl⟩
    have hdv : dist u (bounce i v) = dist u v := by
      have hd₁ := dist_bounce i (hu.trans (hs.trans (sum_unfoldList l y).symm))
      rw [bounce_fixed he] at hd₁
      exact hd₁
    change dist x u + dist u v = dist x (bounce i v)
    rw [← hdv]
    exact dist_add_dist_of_mem_segment hm

/-- Continuity of the first crossing in both endpoints for the unfoldings of Section 3.3
of arXiv:2508.19362. -/
theorem continuousAt_firstCross {i : Fin 3} {l : List (Fin 3)} {x y : Vec}
    (hl : (i :: l).Nodup) (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    (hy' : ∀ j ∈ i :: l, 0 < y j) :
    ContinuousAt (fun z : Vec × Vec => firstCross i l z.1 z.2) (x, y) := by
  have hf := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i)
  have h₁ : ContinuousAt (fun z : Vec × Vec => unfoldList l z.2 i) (x, y) :=
    (hf.comp ((continuous_unfoldList l).comp continuous_snd)).continuousAt
  have h₂ : ContinuousAt (fun z : Vec × Vec => z.1 i) (x, y) :=
    (hf.comp continuous_fst).continuousAt
  have hd := (crossing_denom hl hx hy hy').ne'
  exact ((h₁.div (h₁.add h₂) hd).smul continuousAt_fst).add
    ((h₂.div (h₁.add h₂) hd).smul
      ((continuous_unfoldList (i :: l)).comp continuous_snd).continuousAt)

end GeodesicComplexity.Octahedron
