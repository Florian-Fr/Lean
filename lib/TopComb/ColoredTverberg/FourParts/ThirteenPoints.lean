module

public import TopComb.ColoredTverberg.FourParts.Certificate
public import TopComb.Convex.Kirchberger
public import TopComb.Tverberg.AffineColored

/-!
# Thirteen points in three-space without a colored Tverberg partition into four parts

Section 3.1 of arXiv:2609.37876 (P. Soberón, *The topological Bárány–Larman conjecture for prime
numbers*) gives thirteen points in `ℝ³` with colors of sizes `3, 3, 3, 3, 1` that have no colored
Tverberg partition into four parts. The points are `thirteenPoints`, with the colors
`fourPartsColor 3`.

* `exists_labeling_of_rainbow`: if every color class has at most `r` points, then `r` pairwise
  disjoint sets with at most one point of each color are contained in the parts of a partition of
  all points into `r` sets with at most one point of each color.
* `not_isTverbergTuple_thirteenPoints`: the convex hulls of four pairwise disjoint sets of the
  points with at most one point of each color have no common point. The sets need not contain all
  points.

By the first result it is enough to treat partitions of all points. For these, the certificate
`FourParts.exists_quadruple` gives four affine functions with sum zero, the `j`-th of them positive
on the `j`-th part. At a common point of the convex hulls all four functions would be positive.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

/-! ### Enlarging the parts to a partition of all points -/

/-- If every color class has at most `r` elements, then `r` pairwise disjoint sets with at most one
element of each color can be enlarged to a partition of the whole set into `r` such sets. The
partition is given by the labels `c v` of its elements. -/
theorem exists_labeling_of_rainbow {α κ : Type*} [Fintype α] [DecidableEq α] [DecidableEq κ]
    (col : α → κ) {r : ℕ} (hcard : ∀ k, #{v | col v = k} ≤ r) (S : Fin r → Finset α)
    (hinj : ∀ j, Set.InjOn col (S j : Set α)) (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    ∃ c : α → Fin r, (∀ j, ∀ v ∈ S j, c v = j) ∧
      ∀ v w, v ≠ w → col v = col w → c v ≠ c w := by
  have key : ∀ k, ∃ f : {v // col v = k} → Fin r, Function.Injective f ∧
      ∀ j v, v.1 ∈ S j → f v = j := by
    intro k
    rcases isEmpty_or_nonempty {v // col v = k} with h | ⟨⟨v₀, hv₀⟩⟩
    · exact ⟨h.elim, fun v => h.elim v, fun _ v => h.elim v⟩
    have hr : 0 < r := (card_pos.2 ⟨v₀, by simpa using hv₀⟩).trans_le (hcard k)
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    let U : Finset {v // col v = k} := {v | ∃ j, v.1 ∈ S j}
    have hex : ∀ v ∈ U, ∃ j, v.1 ∈ S j := fun v hv => (mem_filter.1 hv).2
    choose! g hg using hex
    have hgS : ∀ j v, v.1 ∈ S j → g v = j := by
      intro j v hv
      by_contra hne
      exact disjoint_left.1 (hdisj _ _ hne) (hg v (mem_filter.2 ⟨mem_univ _, j, hv⟩)) hv
    obtain ⟨f, hf, -, hfg⟩ := exists_injective_extend_of_card_le U g
      (fun v hv w hw h => Subtype.ext
        (hinj (g v) (hg v hv) (mem_coe.2 (h ▸ hg w hw)) (v.2.trans w.2.symm)))
      univ (fun _ _ => mem_univ _) (by simpa [Fintype.card_subtype] using hcard k)
    exact ⟨f, hf, fun j v hv =>
      (hfg v (mem_filter.2 ⟨mem_univ _, j, hv⟩)).trans (hgS j v hv)⟩
  choose f hf hfS using key
  refine ⟨fun v => f (col v) ⟨v, rfl⟩, fun j v hv => hfS _ j _ hv, fun v w hne hvw h => hne ?_⟩
  have hw (k : κ) (hk : col w = k) : f (col w) ⟨w, rfl⟩ = f k ⟨w, hk⟩ := by
    subst hk
    rfl
  exact congrArg Subtype.val (hf (col v) (h.trans (hw _ hvw.symm)))

/-! ### The thirteen points -/

/-- The colors of `3 d + 4` points: `d + 1` colors with three consecutive points each, and one more
color with the last point. -/
def fourPartsColor (d : ℕ) (v : Fin (3 * d + 4)) : Fin (d + 2) :=
  ⟨v.val / 3, by omega⟩

/-- Every color of `fourPartsColor` except the last one has three points. -/
theorem card_fourPartsColor_castSucc (d : ℕ) (k : Fin (d + 1)) :
    #{v | fourPartsColor d v = k.castSucc} = 3 := by
  have h : ({v | fourPartsColor d v = k.castSucc} : Finset _) =
      univ.image fun i : Fin 3 => (⟨3 * k.val + i.val, by omega⟩ : Fin (3 * d + 4)) := by
    ext v
    simp only [fourPartsColor, Fin.ext_iff, Fin.val_castSucc, mem_filter, mem_univ, true_and,
      mem_image]
    constructor
    · intro h
      exact ⟨⟨v.val % 3, Nat.mod_lt _ (by simp)⟩, by dsimp only; omega⟩
    · rintro ⟨i, hi⟩
      omega
  rw [h, card_image_of_injective _ fun i j hij => ?_, card_univ, Fintype.card_fin]
  have := Fin.ext_iff.1 hij
  dsimp only at this
  omega

/-- The last color of `fourPartsColor` has a single point. -/
theorem card_fourPartsColor_last (d : ℕ) :
    #{v | fourPartsColor d v = Fin.last (d + 1)} = 1 := by
  rw [card_eq_one]
  refine ⟨Fin.last _, ?_⟩
  ext v
  simp only [fourPartsColor, Fin.ext_iff, Fin.val_last, mem_filter, mem_univ, true_and,
    mem_singleton]
  omega

/-- Every color of `fourPartsColor` has at most three points. -/
theorem card_fourPartsColor_le (d : ℕ) (k : Fin (d + 2)) :
    #{v | fourPartsColor d v = k} ≤ 3 := by
  induction k using Fin.lastCases with
  | last => rw [card_fourPartsColor_last]; omega
  | cast k => rw [card_fourPartsColor_castSucc]

/-- The thirteen points of Table 1 of arXiv:2609.37876 as points of `ℝ³`. -/
def thirteenPoints (v : Fin 13) : Fin 3 → ℝ :=
  ![((FourParts.point v).1 : ℝ), ((FourParts.point v).2.1 : ℝ), ((FourParts.point v).2.2 : ℝ)]

namespace FourParts

/-- The value of an affine function at a point of `ℝ³`. -/
def AffineForm.realEval (f : AffineForm) (y : Fin 3 → ℝ) : ℝ :=
  f.a * y 0 + f.b * y 1 + f.c * y 2 + f.e

/-- The value of the `j`-th function of a quadruple at a point of `ℝ³`. -/
def Quadruple.realEval (q : Quadruple) (j : Fin 4) (y : Fin 3 → ℝ) : ℝ :=
  ![q.f₀.realEval y, q.f₁.realEval y, q.f₂.realEval y,
    -(q.f₀.realEval y + q.f₁.realEval y + q.f₂.realEval y)] j

theorem Quadruple.sum_realEval (q : Quadruple) (y : Fin 3 → ℝ) : ∑ j, q.realEval j y = 0 := by
  simp [Fin.sum_univ_four, realEval]

theorem AffineForm.realEval_thirteenPoints (f : AffineForm) (v : Fin 13) :
    f.realEval (thirteenPoints v) = f.eval (point v) := by
  simp [realEval, eval, thirteenPoints]

theorem Quadruple.realEval_thirteenPoints (q : Quadruple) (j : Fin 4) (v : Fin 13) :
    q.realEval j (thirteenPoints v) = q.eval j (point v) := by
  fin_cases j <;> simp [realEval, eval, AffineForm.realEval_thirteenPoints]

theorem AffineForm.realEval_combo (f : AffineForm) (y z : Fin 3 → ℝ) {a b : ℝ} (hab : a + b = 1) :
    f.realEval (a • y + b • z) = a * f.realEval y + b * f.realEval z := by
  simp only [realEval, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (f.e : ℝ) * (-hab)

theorem Quadruple.realEval_combo (q : Quadruple) (j : Fin 4) (y z : Fin 3 → ℝ) {a b : ℝ}
    (hab : a + b = 1) :
    q.realEval j (a • y + b • z) = a * q.realEval j y + b * q.realEval j z := by
  fin_cases j <;> simp [realEval, AffineForm.realEval_combo _ _ _ hab]
  ring

/-- If the `j`-th function of a quadruple is positive on a set, then it is positive on the convex
hull. -/
theorem Quadruple.realEval_pos_of_mem_convexHull (q : Quadruple) (j : Fin 4)
    {A : Set (Fin 3 → ℝ)} (hA : ∀ y ∈ A, 0 < q.realEval j y) {y : Fin 3 → ℝ}
    (hy : y ∈ convexHull ℝ A) : 0 < q.realEval j y := by
  refine convexHull_min (t := {y | 0 < q.realEval j y}) hA ?_ hy
  intro y hy z hz a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hy hz ⊢
  rw [q.realEval_combo j y z hab]
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at hab
    simpa [hab] using hz
  · exact add_pos_of_pos_of_nonneg (mul_pos ha hy) (mul_nonneg hb hz.le)

end FourParts

/-- **Thirteen points in `ℝ³` without a colored Tverberg partition into four parts** (Section 3.1
of arXiv:2609.37876). The points have five colors, of sizes `3, 3, 3, 3, 1`
(`card_fourPartsColor_castSucc`, `card_fourPartsColor_last`). If four pairwise disjoint sets of the
points have at most one point of each color, then their convex hulls have no common point. -/
theorem not_isTverbergTuple_thirteenPoints (S : Fin 4 → Finset (Fin 13))
    (hS : ∀ j, Set.InjOn (fourPartsColor 3) (S j : Set (Fin 13))) :
    ¬ IsTverbergTuple thirteenPoints S := by
  rintro ⟨hdisj, y, hy⟩
  rw [Set.mem_iInter] at hy
  obtain ⟨c, hcS, hc⟩ := exists_labeling_of_rainbow (fourPartsColor 3)
    (fun k => (card_fourPartsColor_le 3 k).trans (by simp)) S hS hdisj
  have hc' : ∀ v w : Fin 13, v ≠ w → v.val / 3 = w.val / 3 → c v ≠ c w :=
    fun v w hne h => hc v w hne (Fin.ext h)
  -- a permutation of the parts that puts the points of the fourth color into the first parts
  obtain ⟨g, hg, -, hgc⟩ := exists_injective_extend_of_card_le ({0, 1, 2} : Finset (Fin 4))
    ![c 9, c 10, c 11, c 11] (by
      have h₁ := hc' 9 10 (by decide) (by decide)
      have h₂ := hc' 9 11 (by decide) (by decide)
      have h₃ := hc' 10 11 (by decide) (by decide)
      intro i hi j hj h
      fin_cases i <;> fin_cases j <;> simp_all)
    univ (fun _ _ => mem_univ _) (by simp)
  let σ : Equiv.Perm (Fin 4) := (Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg)).symm
  have hσ (j : Fin 4) : σ (g j) = j := (Equiv.ofBijective g _).symm_apply_apply j
  obtain ⟨q, hq⟩ := FourParts.exists_quadruple (fun v => σ (c v))
    (fun v w hne h => σ.injective.ne (hc' v w hne h))
    (by rw [← hσ 0, hgc 0 (by simp)]; rfl) (by rw [← hσ 1, hgc 1 (by simp)]; rfl)
    (by rw [← hσ 2, hgc 2 (by simp)]; rfl)
  have hpos (j : Fin 4) : 0 < q.realEval (σ j) y := by
    refine q.realEval_pos_of_mem_convexHull (σ j) ?_ (hy j)
    rintro _ ⟨v, hv, rfl⟩
    rw [q.realEval_thirteenPoints]
    have := hq v
    rw [hcS j v hv] at this
    exact_mod_cast this
  have hsum : 0 < ∑ j, q.realEval (σ j) y := sum_pos (fun j _ => hpos j) univ_nonempty
  rw [Equiv.sum_comp σ fun j => q.realEval j y, q.sum_realEval] at hsum
  exact hsum.false

end TopComb
