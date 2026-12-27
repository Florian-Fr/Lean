module

public import TopComb.ColoredTverberg.FourParts.ThirteenPoints
public import TopComb.ColoredTverberg.Rainbow
public import TopComb.Prescribable.Exact

/-!
# The optimal colored Tverberg theorem does not extend to four parts

For a prime `r`, the optimal colored Tverberg theorem of Blagojević, Matschke and Ziegler
(`optimal_colored_tverberg`) gives a colored Tverberg partition into `r` parts for every map from
the simplex with `(r - 1) (d + 1) + 1` vertices to `ℝ^d`, if every color class has at most `r - 1`
vertices. Section 3 of arXiv:2609.37876 (P. Soberón, *The topological Bárány–Larman conjecture for
prime numbers*) shows that this does not hold for `r = 4` and `d ≥ 3`, even for affine maps.

* `fourPartsPoints d`: `3 d + 4` points in `ℝ^d` with the colors `fourPartsColor d`, that is,
  `d + 1` colors with three points each and one color with a single point.
* `not_isTverbergTuple_fourPartsPoints`: for `d ≥ 3`, the convex hulls of four pairwise disjoint
  sets of these points with at most one point of each color have no common point.
* `exists_points_forall_not_isTverbergTuple_four`: Lemma 3 of arXiv:2609.37876, the existence of
  such points.
* `exists_affMap_forall_not_imagesMeet_four`: the form for affine maps of a simplex.
* `not_optimal_colored_tverberg_four`: the statement of `optimal_colored_tverberg` for `r = 4` does
  not hold for any `d ≥ 3`.

The first twelve points and the last point are the points of `thirteenPoints`, in the
three-dimensional subspace of the first three coordinates. The points of color `k ≥ 4` have the
coordinate `k - 1` equal to one, and it is zero for all points of other colors. One of four disjoint
sets has no point of color `k`, so that this coordinate of a common point of the convex hulls is
zero, and the points of color `k` have weight zero in every convex combination that gives the common
point. Without these colors the thirteen points of `ℝ³` remain. In the paper the colors `k ≥ 4` are
added one by one, by induction on `d`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

/-- The points of Lemma 3 of arXiv:2609.37876: `3 d + 4` points in `ℝ^d`, with the colors
`fourPartsColor d`. The points `0, …, 11` and the last point are the points `thirteenPoints` in the
subspace of the first three coordinates. The three points `v` of a color `k = v / 3` with
`4 ≤ k ≤ d` have the coordinate `k - 1` equal to `1` and the coordinate `0` equal to `v % 3`; their
other coordinates are zero. -/
def fourPartsPoints (d : ℕ) (v : Fin (3 * d + 4)) (m : Fin d) : ℝ :=
  if h : v.val < 12 then if hm : m.val < 3 then thirteenPoints ⟨v, by omega⟩ ⟨m, hm⟩ else 0
  else if v.val = 3 * d + 3 then if hm : m.val < 3 then thirteenPoints 12 ⟨m, hm⟩ else 0
  else if m.val + 1 = v.val / 3 then 1 else if m.val = 0 then ((v.val % 3 : ℕ) : ℝ) else 0

namespace FourParts

variable {d : ℕ}

/-- The indices of the thirteen points among the points `fourPartsPoints d`. -/
def baseIndex (hd : 3 ≤ d) (i : Fin 13) : Fin (3 * d + 4) :=
  ⟨if i.val < 12 then i.val else 3 * d + 3, by split_ifs <;> omega⟩

theorem baseIndex_injective (hd : 3 ≤ d) : Function.Injective (baseIndex hd) := by
  intro i j h
  have h := Fin.ext_iff.1 h
  simp only [baseIndex] at h
  ext
  split_ifs at h <;> omega

theorem fourPartsColor_baseIndex (hd : 3 ≤ d) {i j : Fin 13}
    (h : fourPartsColor 3 i = fourPartsColor 3 j) :
    fourPartsColor d (baseIndex hd i) = fourPartsColor d (baseIndex hd j) := by
  simp only [fourPartsColor, baseIndex, Fin.ext_iff] at h ⊢
  split_ifs <;> omega

theorem fourPartsPoints_baseIndex (hd : 3 ≤ d) (i : Fin 13) (m : Fin 3) :
    fourPartsPoints d (baseIndex hd i) (m.castLE hd) = thirteenPoints i m := by
  by_cases hi : i.val < 12
  · simp [fourPartsPoints, baseIndex, hi]
  · obtain rfl : i = 12 := Fin.ext (by have := i.isLt; change i.val = 12; omega)
    have : ¬ 3 * d + 3 < 12 := by omega
    simp [fourPartsPoints, baseIndex, this]

/-- An index that is not one of the thirteen indices has a color `k` with `4 ≤ k ≤ d`. -/
theorem color_of_notMem_range (hd : 3 ≤ d) {v : Fin (3 * d + 4)}
    (hv : v ∉ Set.range (baseIndex hd)) : 4 ≤ v.val / 3 ∧ v.val / 3 ≤ d := by
  have h₁ : ¬ v.val < 12 := fun h => hv ⟨⟨v, by omega⟩, by simp [baseIndex, h]⟩
  have h₂ : v.val ≠ 3 * d + 3 := fun h => hv ⟨12, by simp [baseIndex, Fin.ext_iff, h]⟩
  omega

/-- The coordinate `m ≥ 3` is one for the points of the color `m + 1` and zero for the others. -/
theorem fourPartsPoints_apply_of_le {m : Fin d} (hm : 3 ≤ m.val) (v : Fin (3 * d + 4)) :
    fourPartsPoints d v m = if v.val / 3 = m.val + 1 then 1 else 0 := by
  have h₀ : ¬ m.val < 3 := by omega
  have h₁ : m.val ≠ 0 := by omega
  have := m.isLt
  unfold fourPartsPoints
  split_ifs <;> first | rfl | omega

end FourParts

open FourParts in
/-- The points `fourPartsPoints d` are different from each other. -/
theorem fourPartsPoints_injective {d : ℕ} (hd : 3 ≤ d) :
    Function.Injective (fourPartsPoints d) := by
  have hbase : Function.Injective thirteenPoints := by
    intro i j h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    have h₂ := congrFun h 2
    simp only [thirteenPoints, Matrix.cons_val, Int.cast_inj] at h₀ h₁ h₂
    have key : ∀ i j : Fin 13, point i = point j → i = j := by decide +kernel
    exact key i j (Prod.ext h₀ (Prod.ext h₁ h₂))
  -- the color of a point with a color `k ≥ 4` is determined by the coordinate `k - 1`
  have hcol : ∀ v w, fourPartsPoints d v = fourPartsPoints d w →
      v ∉ Set.range (baseIndex hd) → w.val / 3 = v.val / 3 := by
    intro v w h hv
    obtain ⟨h₁, h₂⟩ := color_of_notMem_range hd hv
    have h := congrFun h ⟨v.val / 3 - 1, by omega⟩
    rw [fourPartsPoints_apply_of_le (by dsimp only; omega),
      fourPartsPoints_apply_of_le (by dsimp only; omega)] at h
    have hk : v.val / 3 - 1 + 1 = v.val / 3 := by omega
    simp only [hk, ite_true] at h
    by_contra hne
    simp [hne] at h
  intro v w h
  by_cases hv : v ∈ Set.range (baseIndex hd)
  · by_cases hw : w ∈ Set.range (baseIndex hd)
    · obtain ⟨i, rfl⟩ := hv
      obtain ⟨j, rfl⟩ := hw
      refine congrArg _ (hbase (funext fun m => ?_))
      rw [← fourPartsPoints_baseIndex hd, h, fourPartsPoints_baseIndex]
    · have h₁ := hcol w v h.symm hw
      have h₂ := color_of_notMem_range hd hw
      obtain ⟨i, rfl⟩ := hv
      simp only [baseIndex] at h₁
      split_ifs at h₁ <;> omega
  · have h₁ := hcol v w h hv
    have h₂ := color_of_notMem_range hd hv
    have h₃ := congrFun h ⟨0, by omega⟩
    have a₁ : ¬ v.val < 12 := by omega
    have a₂ : ¬ w.val < 12 := by omega
    have a₃ : v.val ≠ 3 * d + 3 := by omega
    have a₄ : w.val ≠ 3 * d + 3 := by omega
    have a₅ : 0 + 1 ≠ v.val / 3 := by omega
    simp only [fourPartsPoints, a₁, a₂, a₃, a₄, h₁, a₅, dite_false, ite_false, ite_true,
      Nat.cast_inj] at h₃
    ext
    omega

open FourParts in
/-- **Points in `ℝ^d` without a colored Tverberg partition into four parts** (Lemma 3 of
arXiv:2609.37876, for the points `fourPartsPoints d`). Let `d ≥ 3`. If four pairwise disjoint sets
of the `3 d + 4` points have at most one point of each color, then their convex hulls have no
common point. -/
theorem not_isTverbergTuple_fourPartsPoints {d : ℕ} (hd : 3 ≤ d)
    (S : Fin 4 → Finset (Fin (3 * d + 4)))
    (hS : ∀ j, Set.InjOn (fourPartsColor d) (S j : Set (Fin (3 * d + 4)))) :
    ¬ IsTverbergTuple (fourPartsPoints d) S := by
  rintro ⟨hdisj, y, hy⟩
  rw [Set.mem_iInter] at hy
  choose w hw₀ hw₁ hwy using fun j => Kirchberger.exists_weights _ (S j) (hy j)
  have hcoord (j : Fin 4) (m : Fin d) : ∑ v ∈ S j, w j v * fourPartsPoints d v m = y m := by
    rw [← hwy j, Finset.sum_apply]
    rfl
  -- the points of the colors `k ≥ 4` have weight zero
  have hzero : ∀ j, ∀ v ∈ S j, v ∉ Set.range (baseIndex hd) → w j v = 0 := by
    intro j v hv hvr
    obtain ⟨h₁, h₂⟩ := color_of_notMem_range hd hvr
    let m : Fin d := ⟨v.val / 3 - 1, by omega⟩
    have hm : m.val + 1 = v.val / 3 := by dsimp only [m]; omega
    have hx (u : Fin (3 * d + 4)) :
        fourPartsPoints d u m = if u.val / 3 = v.val / 3 then 1 else 0 := by
      rw [fourPartsPoints_apply_of_le (by dsimp only [m]; omega), hm]
    obtain ⟨i, hi⟩ := exists_row_missing_color (fourPartsColor d) (c := fourPartsColor d v)
      ((card_fourPartsColor_le d _).trans_lt (by omega)) S hdisj
    have hym : y m = 0 := by
      rw [← hcoord i m]
      refine sum_eq_zero fun u hu => ?_
      have hne : u.val / 3 ≠ v.val / 3 := fun h => hi u hu (Fin.ext h)
      rw [hx, ite_eq_right hne, mul_zero]
    have hterm := (sum_eq_zero_iff_of_nonneg fun u _ => mul_nonneg (hw₀ j u)
      (by rw [hx]; split_ifs <;> simp)).1 ((hcoord j m).trans hym) v hv
    simpa [hx] using hterm
  -- the thirteen points
  let T : Fin 4 → Finset (Fin 13) := fun j => {i | baseIndex hd i ∈ S j}
  have hsum (j : Fin 4) (F : Fin (3 * d + 4) → ℝ) :
      ∑ i ∈ T j, w j (baseIndex hd i) * F (baseIndex hd i) = ∑ v ∈ S j, w j v * F v := by
    rw [← sum_image (f := fun v => w j v * F v) (g := baseIndex hd)
      fun a _ b _ h => baseIndex_injective hd h]
    refine sum_subset (fun v hv => ?_) fun v hv hvT => ?_
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
      exact (mem_filter.1 hi).2
    · rw [hzero j v hv, zero_mul]
      rintro ⟨i, rfl⟩
      exact hvT (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hv⟩))
  refine not_isTverbergTuple_thirteenPoints T (fun j a ha b hb hab => ?_) ⟨fun i j hij => ?_,
    fun m => y (m.castLE hd), Set.mem_iInter.2 fun j => ?_⟩
  · exact baseIndex_injective hd (hS j (mem_filter.1 ha).2 (mem_filter.1 hb).2
      (fourPartsColor_baseIndex hd hab))
  · exact disjoint_left.2 fun a ha hb =>
      disjoint_left.1 (hdisj i j hij) (mem_filter.1 ha).2 (mem_filter.1 hb).2
  · have hy' : (fun m : Fin 3 => y (m.castLE hd)) =
        ∑ i ∈ T j, w j (baseIndex hd i) • thirteenPoints i := by
      ext m
      rw [← hcoord j, ← hsum j, Finset.sum_apply]
      simp only [fourPartsPoints_baseIndex, Pi.smul_apply, smul_eq_mul]
    rw [hy']
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => hw₀ j _) ?_ fun i hi =>
      subset_convexHull ℝ _ (Set.mem_image_of_mem _ (mem_coe.2 hi))
    simpa [hw₁ j] using hsum j fun _ => 1

/-- **Lemma 3 of arXiv:2609.37876** (P. Soberón, *The topological Bárány–Larman conjecture for prime
numbers*). For every `d ≥ 3` there are `3 d + 4` different points in `ℝ^d`, in `d + 1` colors with
three points each and one color with a single point, without a colored Tverberg partition into four
parts: the convex hulls of four pairwise disjoint sets of the points with at most one point of each
color have no common point. -/
theorem exists_points_forall_not_isTverbergTuple_four {d : ℕ} (hd : 3 ≤ d) :
    ∃ (x : Fin (3 * d + 4) → Fin d → ℝ) (col : Fin (3 * d + 4) → Fin (d + 2)),
      Function.Injective x ∧ (∀ k : Fin (d + 1), #{v | col v = k.castSucc} = 3) ∧
      #{v | col v = Fin.last (d + 1)} = 1 ∧
      ∀ S : Fin 4 → Finset (Fin (3 * d + 4)),
        (∀ j, Set.InjOn col (S j : Set (Fin (3 * d + 4)))) → ¬ IsTverbergTuple x S :=
  ⟨fourPartsPoints d, fourPartsColor d, fourPartsPoints_injective hd,
    card_fourPartsColor_castSucc d, card_fourPartsColor_last d,
    not_isTverbergTuple_fourPartsPoints hd⟩

/-- **The optimal colored Tverberg theorem does not extend to four parts, even for affine maps**
(Section 3 of arXiv:2609.37876). For every `d ≥ 3` there are a coloring of the `(4 - 1) (d + 1) + 1`
vertices of a simplex with at most `4 - 1` vertices of each color and an affine map of the simplex
to `ℝ^d` such that the images of four pairwise disjoint rainbow faces never have a common point. -/
theorem exists_affMap_forall_not_imagesMeet_four {d : ℕ} (hd : 3 ≤ d) :
    ∃ (col : Fin ((4 - 1) * (d + 1) + 1) → Fin (d + 2))
      (p : Fin ((4 - 1) * (d + 1) + 1) → Fin d → ℝ),
      (∀ c, #{v | col v = c} ≤ 4 - 1) ∧
      ∀ σ : Fin 4 → Finset (Fin ((4 - 1) * (d + 1) + 1)),
        (∀ i, σ i ∈ (Cx.rainbow col).faces) → (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) →
        ¬ ImagesMeet (affMap p) σ := by
  refine ⟨fourPartsColor d, fourPartsPoints d, card_fourPartsColor_le d, fun σ hσ hdisj => ?_⟩
  rintro ⟨y, hy⟩
  refine not_isTverbergTuple_fourPartsPoints hd σ (fun i => (hσ i).2)
    ⟨hdisj, y, Set.mem_iInter.2 fun i => ?_⟩
  have h := hy i
  rwa [affMap_image_face] at h

universe u in
/-- **The statement of the optimal colored Tverberg theorem does not hold for four parts** in any
dimension `d ≥ 3` (Section 3 of arXiv:2609.37876). The negated statement is that of
`optimal_colored_tverberg` for `r = 4`, where the hypothesis that `r` is a prime is left out. -/
theorem not_optimal_colored_tverberg_four {d : ℕ} (hd : 3 ≤ d) :
    ¬ ∀ {N : ℕ}, (4 - 1) * (d + 1) ≤ N → ∀ {ι : Type u} [DecidableEq ι]
      (col : Fin (N + 1) → ι), (∀ c, (univ.filter fun v => col v = c).card ≤ 4 - 1) →
      ∀ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (Cx.rainbow col).space →
      ∃ σ : Fin 4 → Finset (Fin (N + 1)),
        (∀ i, σ i ∈ (Cx.rainbow col).faces) ∧
        (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ := by
  intro H
  obtain ⟨col, p, hcol, hp⟩ := exists_affMap_forall_not_imagesMeet_four hd
  obtain ⟨σ, hσ, hdisj, hmeet⟩ := H le_rfl (fun v => ULift.up.{u} (col v))
    (fun c => by simpa only [ULift.ext_iff] using hcol c.down) (affMap p)
    (continuous_affMap p).continuousOn
  exact hp σ (fun i => ⟨(hσ i).1, fun v hv w hw h => (hσ i).2 hv hw (congrArg ULift.up h)⟩)
    hdisj hmeet

end TopComb
