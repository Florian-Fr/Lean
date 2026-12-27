module

public import TopComb.Tverberg.Constraints.RainbowComplex
public import TopComb.Prescribable.Complex

@[expose] public section

/-!
# A map from a complex with one doubled color to the rainbow complex

Let vertices be colored with `d + 1` colors, let `a c` be a vertex of each color `c`, and let `c₀`
be one of the colors. The complex `Cx.doubledColor col a c₀` consists of the sets that avoid the
vertices `a c`, `c ≠ c₀`, and that are rainbow after the removal of `a c₀`. A face of this complex
can have two vertices of the color `c₀`, one of which is `a c₀`.

`exists_map_doubledColor_skel` (Lemma 2 of arXiv:2609.37876) gives a continuous map from the
`d`-skeleton of this complex to the rainbow complex that fixes the rainbow faces and maps every
face `σ` to the rainbow sets contained in `σ ∪ {a c | c ≠ c₀}`.

The paper extends the map over the faces by induction on the dimension. Here the map is given by a
formula. Let `m` be the smaller one of the coordinate of `a c₀` and the total mass of the other
vertices of color `c₀`. The number `m` is subtracted from all coordinates, negative values are
replaced by `0`, and for `c ≠ c₀` the vertex `a c` obtains the coordinate `m - s_c` if the mass
`s_c` of the color `c` is less than `m`. The result is divided by the sum of its coordinates. In the
`d`-skeleton a face with two vertices of color `c₀` misses a color, so this sum is positive.
-/

noncomputable section

open Finset

namespace TopComb

variable {N d : ℕ}

/-- The complex of the sets that avoid the vertices `a c` for `c ≠ c₀` and that are rainbow after
the removal of `a c₀`. If `A_c` is the set of vertices of color `c`, this is the join of the sets
`A_c \ {a c}` and of the single vertex `a c₀`. -/
def Cx.doubledColor (col : Fin (N + 1) → Fin (d + 1)) (a : Fin (d + 1) → Fin (N + 1))
    (c₀ : Fin (d + 1)) : Cx N where
  faces := {σ | σ.Nonempty ∧ (∀ c, c ≠ c₀ → a c ∉ σ) ∧
    Set.InjOn col (σ.erase (a c₀) : Set (Fin (N + 1)))}
  nonempty_of_mem _ h := h.1
  down_closed _ h _ hsub hne := ⟨hne, fun c hc hm => h.2.1 c hc (hsub hm),
    h.2.2.mono (by exact_mod_cast erase_subset_erase _ hsub)⟩

@[simp]
theorem Cx.mem_doubledColor_faces {col : Fin (N + 1) → Fin (d + 1)}
    {a : Fin (d + 1) → Fin (N + 1)} {c₀ : Fin (d + 1)} {σ : Finset (Fin (N + 1))} :
    σ ∈ (Cx.doubledColor col a c₀).faces ↔ σ.Nonempty ∧ (∀ c, c ≠ c₀ → a c ∉ σ) ∧
      Set.InjOn col (σ.erase (a c₀) : Set (Fin (N + 1))) :=
  Iff.rfl

namespace DoubledColor

variable (col : Fin (N + 1) → Fin (d + 1)) (a : Fin (d + 1) → Fin (N + 1)) (c₀ : Fin (d + 1))

/-- The smaller one of the coordinate of `a c₀` and the mass of the other vertices of color `c₀`. -/
def excess (x : Fin (N + 1) → ℝ) : ℝ :=
  min (x (a c₀)) (∑ v with col v = c₀ ∧ v ≠ a c₀, x v)

/-- The coordinates of the image before the division by their sum. -/
def weight (x : Fin (N + 1) → ℝ) (v : Fin (N + 1)) : ℝ :=
  if v = a (col v) ∧ col v ≠ c₀ then max 0 (excess col a c₀ x - ∑ u with col u = col v, x u)
  else max 0 (x v - excess col a c₀ x)

/-- The map from the complex with a doubled color to the rainbow complex. -/
def foldMap (x : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  (∑ v, weight col a c₀ x v)⁻¹ • weight col a c₀ x

theorem continuous_excess : Continuous (excess col a c₀) :=
  (continuous_apply _).min (continuous_finsetSum _ fun v _ => continuous_apply v)

theorem continuous_weight : Continuous (weight col a c₀) := by
  refine continuous_pi fun v => ?_
  unfold weight
  split_ifs
  · exact continuous_const.max ((continuous_excess col a c₀).sub
      (continuous_finsetSum _ fun v _ => continuous_apply v))
  · exact continuous_const.max ((continuous_apply v).sub (continuous_excess col a c₀))

theorem weight_nonneg (x : Fin (N + 1) → ℝ) (v : Fin (N + 1)) : 0 ≤ weight col a c₀ x v := by
  unfold weight
  split_ifs <;> exact le_max_left _ _

variable {col a c₀}

theorem excess_nonneg {x : Fin (N + 1) → ℝ} (hx : ∀ v, 0 ≤ x v) : 0 ≤ excess col a c₀ x :=
  le_min (hx _) (sum_nonneg fun v _ => hx v)

/-- Positive excess: the support contains `a c₀` and another vertex of color `c₀`. -/
theorem exists_of_excess_pos {x : Fin (N + 1) → ℝ} (h : 0 < excess col a c₀ x) :
    a c₀ ∈ supp x ∧ ∃ b ∈ supp x, col b = c₀ ∧ b ≠ a c₀ := by
  obtain ⟨h1, h2⟩ := lt_min_iff.1 h
  obtain ⟨b, hb, hxb⟩ := exists_ne_zero_of_sum_ne_zero h2.ne'
  exact ⟨mem_supp.2 h1.ne', b, mem_supp.2 hxb, (mem_filter.1 hb).2⟩

/-- Without excess the weights are the coordinates. -/
theorem weight_eq_self {x : Fin (N + 1) → ℝ} (hx : ∀ v, 0 ≤ x v)
    (hsupp : ∀ c, c ≠ c₀ → a c ∉ supp x) (h : excess col a c₀ x = 0) :
    weight col a c₀ x = x := by
  funext v
  unfold weight
  rw [h]
  split_ifs with hv
  · have h0 : x v = 0 := notMem_supp.1 (hv.1 ▸ hsupp _ hv.2)
    rw [h0, zero_sub]
    exact max_eq_left (neg_nonpos.2 (sum_nonneg fun u _ => hx u))
  · rw [sub_zero, max_eq_right (hx v)]

/-- In the `d`-skeleton the sum of the weights is positive. -/
theorem sum_weight_pos (ha : ∀ c, col (a c) = c) {x : Fin (N + 1) → ℝ}
    (hx : x ∈ ((Cx.doubledColor col a c₀).skel d).space) : 0 < ∑ v, weight col a c₀ x v := by
  obtain ⟨hx0, hx1, ⟨-, hsupp, hinj⟩, hcard⟩ := hx
  rcases (excess_nonneg (col := col) (a := a) (c₀ := c₀) hx0).eq_or_lt with h | h
  · rw [weight_eq_self hx0 hsupp h.symm, hx1]
    exact one_pos
  obtain ⟨haσ, b, hb, hbc, hba⟩ := exists_of_excess_pos h
  obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card
    (s := ((supp x).erase (a c₀)).image col) (t := univ) (by
      rw [card_image_of_injOn hinj, card_erase_of_mem haσ, card_univ, Fintype.card_fin]
      omega)
  have hcc : c ≠ c₀ := by
    rintro rfl
    exact hc (mem_image.2 ⟨b, mem_erase.2 ⟨hba, hb⟩, hbc⟩)
  have hzero : ∑ u with col u = c, x u = 0 := sum_eq_zero fun u hu => by
    have huc := (mem_filter.1 hu).2
    by_contra h0
    refine hc (mem_image.2 ⟨u, mem_erase.2 ⟨?_, mem_supp.2 h0⟩, huc⟩)
    rintro rfl
    exact hcc (huc.symm.trans (ha c₀))
  refine sum_pos' (fun v _ => weight_nonneg col a c₀ x v) ⟨a c, mem_univ _, ?_⟩
  have hw : weight col a c₀ x (a c) = max 0 (excess col a c₀ x) := by
    unfold weight
    rw [ite_eq_left (by rw [ha c]; exact ⟨rfl, hcc⟩), ha c, hzero, sub_zero]
  rw [hw]
  exact lt_max_of_lt_right h

/-- The weights are supported on the support of `x` and the vertices `a c` with `c ≠ c₀`. -/
theorem supp_weight_subset {x : Fin (N + 1) → ℝ} (hx : ∀ v, 0 ≤ x v) :
    supp (weight col a c₀ x) ⊆ supp x ∪ (univ.erase c₀).image a := by
  intro v hv
  rw [mem_supp] at hv
  by_cases h : v = a (col v) ∧ col v ≠ c₀
  · exact mem_union_right _ (mem_image.2 ⟨col v, mem_erase.2 ⟨h.2, mem_univ _⟩, h.1.symm⟩)
  · refine mem_union_left _ (mem_supp.2 fun h0 => hv ?_)
    unfold weight
    rw [ite_eq_right h, h0, zero_sub]
    exact max_eq_left (neg_nonpos.2 (excess_nonneg hx))

/-- The support of the weights is a rainbow set. -/
theorem injOn_supp_weight (ha : ∀ c, col (a c) = c) {x : Fin (N + 1) → ℝ} (hx : ∀ v, 0 ≤ x v)
    (hinj : Set.InjOn col ((supp x).erase (a c₀) : Set (Fin (N + 1)))) :
    Set.InjOn col (supp (weight col a c₀ x) : Set (Fin (N + 1))) := by
  have hm := excess_nonneg (col := col) (a := a) (c₀ := c₀) hx
  -- a vertex of the support that is not one of the vertices `a c` has a coordinate above `m`
  have hord {v} (hv : v ∈ supp (weight col a c₀ x)) (h : ¬ (v = a (col v) ∧ col v ≠ c₀)) :
      excess col a c₀ x < x v := by
    rw [mem_supp] at hv
    unfold weight at hv
    rw [ite_eq_right h] at hv
    by_contra hle
    exact hv (max_eq_left (by linarith))
  have hapex {v} (hv : v ∈ supp (weight col a c₀ x)) (h : v = a (col v) ∧ col v ≠ c₀) :
      ∑ u with col u = col v, x u < excess col a c₀ x := by
    rw [mem_supp] at hv
    unfold weight at hv
    rw [ite_eq_left h] at hv
    by_contra hle
    exact hv (max_eq_left (by linarith))
  -- two different vertices of the same color, the first of which is `a c`
  have key {u v} (hu : u ∈ supp (weight col a c₀ x)) (hv : v ∈ supp (weight col a c₀ x))
      (huv : col u = col v) (hua : u = a (col u)) (hne : v ≠ u) : False := by
    have hva : v ≠ a (col v) := fun h => hne (by rw [h, ← huv, ← hua])
    have h1 := hord hv fun h => hva h.1
    by_cases hc : col u = c₀
    · have hu0 : u = a c₀ := hc ▸ hua
      have h2 := hord hu fun h => h.2 hc
      have h3 : x v ≤ ∑ w with col w = c₀ ∧ w ≠ a c₀, x w :=
        single_le_sum (fun w _ => hx w)
          (mem_filter.2 ⟨mem_univ _, huv.symm.trans hc, hu0 ▸ hne⟩)
      have : excess col a c₀ x < excess col a c₀ x :=
        lt_min (hu0 ▸ h2) (h1.trans_le h3)
      exact lt_irrefl _ this
    · have h2 := hapex hu ⟨hua, hc⟩
      have h3 : x v ≤ ∑ w with col w = col u, x w :=
        single_le_sum (fun w _ => hx w) (mem_filter.2 ⟨mem_univ _, huv.symm⟩)
      linarith
  intro u hu v hv huv
  by_contra hne
  by_cases hua : u = a (col u)
  · exact key hu hv huv hua (Ne.symm hne)
  by_cases hva : v = a (col v)
  · exact key hv hu huv.symm hva hne
  have hmem {w} (hw : w ∈ supp (weight col a c₀ x)) (hwa : w ≠ a (col w)) :
      w ∈ ((supp x).erase (a c₀) : Set (Fin (N + 1))) := by
    refine mem_coe.2 (mem_erase.2 ⟨?_, mem_supp.2 (hm.trans_lt (hord hw fun h => hwa h.1)).ne'⟩)
    rintro rfl
    exact hwa (by rw [ha])
  exact hne (hinj (hmem hu hua) (hmem hv hva) huv)

end DoubledColor

open DoubledColor in
/-- **The map from the complex with a doubled color** (Lemma 2 of arXiv:2609.37876). Let vertices be
colored with `d + 1` colors and let `a c` be a vertex of each color `c`. There is a map `g` that is
continuous on the `d`-skeleton `L` of the join of the sets `A_c \ {a c}` and of the vertex `a c₀`,
that is the identity on the rainbow faces, and that maps every face `σ` of `L` to the rainbow
complex on the vertices `σ ∪ {a c | c ≠ c₀}`. In the paper `c₀` is the last color. -/
theorem exists_map_doubledColor_skel (col : Fin (N + 1) → Fin (d + 1))
    (a : Fin (d + 1) → Fin (N + 1)) (ha : ∀ c, col (a c) = c) (c₀ : Fin (d + 1)) :
    ∃ g : (Fin (N + 1) → ℝ) → Fin (N + 1) → ℝ,
      ContinuousOn g ((Cx.doubledColor col a c₀).skel d).space ∧
      (∀ x ∈ (Cx.rainbow col).space ∩ ((Cx.doubledColor col a c₀).skel d).space, g x = x) ∧
      ∀ σ ∈ ((Cx.doubledColor col a c₀).skel d).faces, ∀ x ∈ face σ,
        g x ∈ (Cx.rainbow col).space ∧ g x ∈ face (σ ∪ (univ.erase c₀).image a) := by
  refine ⟨foldMap col a c₀, ?_, ?_, ?_⟩
  · have hw := continuous_weight col a c₀
    exact ((continuous_finsetSum _ fun v _ => (continuous_apply v).comp hw).continuousOn.inv₀
      fun x hx => (sum_weight_pos ha hx).ne').smul hw.continuousOn
  · rintro x ⟨hxK, hx⟩
    have h0 : excess col a c₀ x = 0 := by
      by_contra hne
      obtain ⟨h1, b, hb, hbc, hba⟩ := exists_of_excess_pos
        ((excess_nonneg (col := col) (a := a) (c₀ := c₀) hx.1).lt_of_ne' hne)
      exact hba (hxK.2.2.2 hb h1 (by rw [hbc, ha]))
    rw [foldMap, weight_eq_self hx.1 hx.2.2.1.2.1 h0, hx.2.1, inv_one, one_smul]
  · intro σ hσ x hxσ
    have hx := Cx.face_subset_space _ hσ hxσ
    have hpos := sum_weight_pos ha hx
    have hsupp : supp (foldMap col a c₀ x) = supp (weight col a c₀ x) := by
      ext v
      simp [mem_supp, foldMap, hpos.ne']
    have hmem : foldMap col a c₀ x ∈ Simplex N := by
      refine ⟨fun v => mul_nonneg (inv_nonneg.2 hpos.le) (weight_nonneg col a c₀ x v), ?_⟩
      simp only [foldMap, Pi.smul_apply, smul_eq_mul, ← mul_sum]
      exact inv_mul_cancel₀ hpos.ne'
    refine ⟨⟨hmem.1, hmem.2, supp_nonempty_of_mem_Simplex hmem, ?_⟩, hmem, ?_⟩
    · rw [hsupp]
      exact injOn_supp_weight ha hx.1 hx.2.2.1.2.2
    · rw [hsupp]
      exact (supp_weight_subset hx.1).trans (union_subset_union_left hxσ.2)

end TopComb
