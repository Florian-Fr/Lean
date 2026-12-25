module

public import TopComb.LinAlg.PositiveContinuation

@[expose] public section

/-!
# Points with separated coordinates

Let `p : ι → ℝ^d` be points with positive coordinates such that any two points of a set `U` differ
in direction `l` at least by a factor `R_l`, and let the coordinates in direction `l` be at most
`B_l`, where `R_{l'}`, `l' > l`, is large in comparison with `B_l` (`Separated`). We determine the
maps `c : ι → Fin r` whose classes in a set `S` of `T = (r - 1)(d + 1) + 1` of the points have
convex hulls with a common point. They are the *layered* maps (`Layered`): the `r` points of `S`
that are highest in the last direction are in different classes, and after removing the highest `r -
1` points the condition holds again for the other `d - 1` directions.

* `Separated.card_ge_and_layered`: if the classes have a common point (with small additional weights
  outside `S`), then `S` has at least `T` points, and if it has `T` points, then `c` is layered.
* `Layered.exists_common_point`: for layered `c` the classes have a common point.

This is the main step in the proof of Theorem 4.15 of B. Bukh, P.-S. Loh and G. Nivasch,
*Classifying unavoidable Tverberg partitions* (2017), arXiv:1611.01078, where it is deduced from a
comparison of convex hulls and stair-convex hulls. The proof here does not use stair-convexity.
-/

noncomputable section

open Finset

namespace TopComb

variable {ι : Type*} [DecidableEq ι] {r : ℕ}

/-- The points `p j`, `j ∈ U`, have positive coordinates, at most `B l` in direction `l`; two
coordinates in direction `l` differ at least by the factor `R l`, and the numbers `R l'`, `l' > l`,
are large in comparison with `B l`. The number `W` bounds additional weights. -/
structure Separated {d : ℕ} (U : Finset ι) (p : ι → Fin d → ℝ) (R B : Fin d → ℝ) (W : ℝ) :
    Prop where
  pos : ∀ j ∈ U, ∀ l, 0 < p j l
  le : ∀ j ∈ U, ∀ l, p j l ≤ B l
  one_lt : ∀ l, 1 < R l
  ratio : ∀ j ∈ U, ∀ k ∈ U, j ≠ k → ∀ l, R l * p j l ≤ p k l ∨ R l * p k l ≤ p j l
  budget : ∀ l, ∀ j ∈ U, (W + ∑ l', if l < l' then 2 / R l' else 0) * B l ≤ p j l
  budget_lt : W + ∑ l, 2 / R l < 1

/-- The map `c` is *layered* on `S`: for `d = 0` it is injective on `S`; for `d + 1` the set `S` is
the union of a set `A` of `r - 1` points and a set `S'`, where the points of `A` are higher in the
last direction than those of `S'`, the map `c` is injective on `A` and the highest point `q` of
`S'`, and `c` is layered on `S'` for the first `d` directions. -/
def Layered : (d : ℕ) → (ι → Fin d → ℝ) → Finset ι → (ι → Fin r) → Prop
  | 0, _, S, c => Set.InjOn c S
  | d + 1, p, S, c => ∃ A ⊆ S, ∃ q ∈ S \ A, #A = r - 1 ∧
      (∀ a ∈ A, ∀ j ∈ S \ A, p j (Fin.last d) < p a (Fin.last d)) ∧
      (∀ j ∈ S \ A, p j (Fin.last d) ≤ p q (Fin.last d)) ∧
      Set.InjOn c (insert q A : Finset ι) ∧
      Layered d (fun j => Fin.init (p j)) (S \ A) c

namespace Separated

variable {d : ℕ} {U : Finset ι}

omit [DecidableEq ι] in
theorem mono {V : Finset ι} {p : ι → Fin d → ℝ} {R B : Fin d → ℝ} {W : ℝ} (h : Separated U p R B W)
    (hV : V ⊆ U) : Separated V p R B W :=
  ⟨fun j hj => h.pos j (hV hj), fun j hj => h.le j (hV hj), h.one_lt,
    fun j hj k hk => h.ratio j (hV hj) k (hV hk), fun l j hj => h.budget l j (hV hj), h.budget_lt⟩

omit [DecidableEq ι] in
/-- Removing the last direction. -/
theorem init {p : ι → Fin (d + 1) → ℝ} {R B : Fin (d + 1) → ℝ} {W : ℝ} (h : Separated U p R B W) :
    Separated U (fun j => Fin.init (p j)) (Fin.init R) (Fin.init B) (W + 2 / R (Fin.last d)) where
  pos j hj l := h.pos j hj _
  le j hj l := h.le j hj _
  one_lt l := h.one_lt _
  ratio j hj k hk hjk l := h.ratio j hj k hk hjk _
  budget l j hj := by
    refine le_of_eq_of_le ?_ (h.budget l.castSucc j hj)
    simp only [Fin.init, Fin.sum_univ_castSucc, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last,
      ite_true]
    ring
  budget_lt := by
    have := h.budget_lt
    rw [Fin.sum_univ_castSucc] at this
    simp only [Fin.init]
    linarith

omit [DecidableEq ι] in
theorem one_lt_ratio {p : ι → Fin d → ℝ} {R B : Fin d → ℝ} {W : ℝ} (h : Separated U p R B W)
    {j k : ι} (hj : j ∈ U) (hk : k ∈ U) {l : Fin d} (hlt : p j l < p k l) :
    R l * p j l ≤ p k l := by
  refine (h.ratio j hj k hk (fun h' => by simp [h'] at hlt) l).resolve_right fun h1 => ?_
  nlinarith [h.one_lt l, h.pos k hk l]

omit [DecidableEq ι] in
theorem injOn {p : ι → Fin d → ℝ} {R B : Fin d → ℝ} {W : ℝ} (h : Separated U p R B W)
    (l : Fin d) : Set.InjOn (fun j => p j l) U := by
  intro j hj k hk hjk
  by_contra hne
  have h1 := h.one_lt l
  have h2 := h.pos k hk l
  simp only at hjk
  rcases h.ratio j hj k hk hne l with h3 | h3 <;> rw [hjk] at h3 <;> nlinarith

/-- A class with total weight `1` has a point in `S` if the weight outside `S` is at most `W`. -/
theorem exists_mem_class {p : ι → Fin d → ℝ} {R B : Fin d → ℝ} {W : ℝ} (h : Separated U p R B W)
    {S : Finset ι} {c : ι → Fin r} {w : ι → ℝ}
    (h1 : ∀ i, ∑ j ∈ U with c j = i, w j = 1) (hout : ∀ i, ∑ j ∈ U \ S with c j = i, w j ≤ W)
    (i : Fin r) : ∃ j ∈ S, c j = i := by
  by_contra! hne
  have h2 : U.filter (c · = i) = (U \ S).filter (c · = i) := by
    ext j
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun h3 => ⟨⟨h3.1, fun h4 => hne j h4 h3.2⟩, h3.2⟩, fun h3 => ⟨h3.1.1, h3.2⟩⟩
  have h3 := h1 i
  rw [h2] at h3
  have h4 : 0 ≤ ∑ l, 2 / R l := sum_nonneg fun l _ => by
    have := h.one_lt l
    positivity
  linarith [hout i, h.budget_lt]

/-- **Classes with a common point.** Suppose that the classes of `c` on `U` have convex combinations
with the same value `x`, such that the weight outside `S ⊆ U` in each class is at most `W`. Then `S`
has at least `r + d (r - 1)` points, and in the case of equality `c` is layered on `S`. -/
theorem card_ge_and_layered (hr : 0 < r) : ∀ {d : ℕ} {p : ι → Fin d → ℝ} {R B : Fin d → ℝ} {W : ℝ}
    (_ : Separated U p R B W) (_ : 0 ≤ W) {S : Finset ι} (_ : S ⊆ U) {c : ι → Fin r} {w : ι → ℝ}
    (_ : ∀ j, 0 ≤ w j) {x : Fin d → ℝ} (_ : ∀ i, ∑ j ∈ U with c j = i, w j = 1)
    (_ : ∀ i l, ∑ j ∈ U with c j = i, w j * p j l = x l)
    (_ : ∀ i, ∑ j ∈ U \ S with c j = i, w j ≤ W),
    r + d * (r - 1) ≤ #S ∧ (#S = r + d * (r - 1) → Layered d p S c) := by
  intro d
  induction d with
  | zero =>
    intro p R B W h _ S _ c w _ x h1 _ hout
    have hex : ∀ i, ∃ j ∈ S, c j = i := exists_mem_class h h1 hout
    choose g hgS hgc using hex
    have hg : Function.Injective g := fun i i' hi => by rw [← hgc i, hi, hgc]
    have hsub : univ.image g ⊆ S := image_subset_iff.2 fun i _ => hgS i
    have hcard : #(univ.image g) = r := by rw [card_image_of_injective _ hg, card_univ,
      Fintype.card_fin]
    refine ⟨by simpa [hcard] using card_le_card hsub, fun hS' => ?_⟩
    have hSg : univ.image g = S := eq_of_subset_of_card_le hsub (by rw [hS', hcard]; simp)
    intro j hj j' hj' hjj
    rw [← hSg, mem_coe, mem_image] at hj hj'
    obtain ⟨i, -, rfl⟩ := hj
    obtain ⟨i', -, rfl⟩ := hj'
    rw [hgc, hgc] at hjj
    rw [hjj]
  | succ d ih =>
    intro p R B W h hW S hS c w hw x h1 hx hout
    set z : ι → ℝ := fun j => p j (Fin.last d) with hz
    have hRpos : 0 < R (Fin.last d) := one_pos.trans (h.one_lt _)
    -- the highest point of every class, and the lowest of these
    have hex : ∀ i, ∃ g ∈ S, c g = i ∧ ∀ j ∈ S, c j = i → z j ≤ z g := fun i => by
      obtain ⟨j, hj, hji⟩ := exists_mem_class h h1 hout i
      obtain ⟨g, hg, hmax⟩ := exists_max_image (S.filter (c · = i)) z ⟨j, mem_filter.2 ⟨hj, hji⟩⟩
      rw [mem_filter] at hg
      exact ⟨g, hg.1, hg.2, fun j hj hji => hmax j (mem_filter.2 ⟨hj, hji⟩)⟩
    choose g hgS hgc hgmax using hex
    have hg : Function.Injective g := fun i i' hi => by rw [← hgc i, hi, hgc]
    obtain ⟨k, -, hk⟩ := exists_min_image univ (fun i => z (g i)) ⟨⟨0, hr⟩, mem_univ _⟩
    set M := z (g k) with hM
    have hMpos : 0 < M := h.pos _ (hS (hgS k)) _
    have hsplit : ∀ (f : ι → ℝ) (V : Finset ι) (_ : V ⊆ U) (i : Fin r),
        ∑ j ∈ U with c j = i, f j =
          ∑ j ∈ V with c j = i, f j + ∑ j ∈ U \ V with c j = i, f j := fun f V hV i => by
      rw [← sum_union (disjoint_filter_filter disjoint_sdiff), ← filter_union,
        union_sdiff_of_subset hV]
    have hxM : x (Fin.last d) ≤ 2 * M := by
      rw [← hx k, hsplit _ S hS]
      have h2 : ∑ j ∈ S with c j = k, w j * z j ≤ M := by
        calc ∑ j ∈ S with c j = k, w j * z j ≤ ∑ j ∈ S with c j = k, w j * M :=
              sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
                (hgmax k j (mem_filter.1 hj).1 (mem_filter.1 hj).2) (hw j)
          _ = (∑ j ∈ S with c j = k, w j) * M := (sum_mul _ _ _).symm
          _ ≤ 1 * M := by
              refine mul_le_mul_of_nonneg_right ?_ hMpos.le
              rw [← h1 k, hsplit _ S hS]
              exact le_add_of_nonneg_right (sum_nonneg fun j _ => hw j)
          _ = M := one_mul M
      have h3 : ∑ j ∈ U \ S with c j = k, w j * z j ≤ M := by
        calc ∑ j ∈ U \ S with c j = k, w j * z j
            ≤ ∑ j ∈ U \ S with c j = k, w j * B (Fin.last d) :=
              sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
                (h.le j (mem_sdiff.1 (mem_filter.1 hj).1).1 _) (hw j)
          _ = (∑ j ∈ U \ S with c j = k, w j) * B (Fin.last d) := (sum_mul _ _ _).symm
          _ ≤ W * B (Fin.last d) := mul_le_mul_of_nonneg_right (hout k)
              ((h.pos _ (hS (hgS k)) _).le.trans (h.le _ (hS (hgS k)) _))
          _ ≤ M := by
              have h4 := h.budget (Fin.last d) (g k) (hS (hgS k))
              have h5 : ∀ l' : Fin (d + 1), ¬ Fin.last d < l' := fun l' => not_lt.2 (Fin.le_last l')
              simpa [h5] using h4
      linarith
    set A := S.filter (M < z ·) with hA
    have hAS : A ⊆ S := filter_subset _ _
    have hwA : ∀ i, ∑ j ∈ A with c j = i, w j ≤ 2 / R (Fin.last d) := fun i => by
      have h2 : (∑ j ∈ A with c j = i, w j) * (R (Fin.last d) * M) ≤ 2 * M := by
        calc (∑ j ∈ A with c j = i, w j) * (R (Fin.last d) * M)
            = ∑ j ∈ A with c j = i, w j * (R (Fin.last d) * M) := sum_mul _ _ _
          _ ≤ ∑ j ∈ A with c j = i, w j * z j := sum_le_sum fun j hj => by
              have hj' := (mem_filter.1 (mem_filter.1 hj).1)
              exact mul_le_mul_of_nonneg_left
                (h.one_lt_ratio (hS (hgS k)) (hS hj'.1) hj'.2) (hw j)
          _ ≤ ∑ j ∈ U with c j = i, w j * z j := by
              refine sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (hAS.trans hS)) ?_
              intro j hj _
              exact mul_nonneg (hw j) (h.pos j (mem_filter.1 hj).1 _).le
          _ ≤ 2 * M := (hx i (Fin.last d)).le.trans hxM
      rw [le_div_iff₀ hRpos]
      nlinarith
    have hS'U : S \ A ⊆ U := sdiff_subset.trans hS
    have hUS : U \ (S \ A) = U \ S ∪ A := by
      ext j
      simp only [mem_sdiff, mem_union, not_and, not_not]
      constructor
      · rintro ⟨h2, h3⟩
        by_cases hj : j ∈ S
        · exact Or.inr (h3 hj)
        · exact Or.inl ⟨h2, hj⟩
      · rintro (⟨h2, h3⟩ | h2)
        · exact ⟨h2, fun h4 => absurd h4 h3⟩
        · exact ⟨hS (hAS h2), fun _ => h2⟩
    obtain ⟨ih1, ih2⟩ := ih h.init (by positivity) hS'U hw (x := fun l => x l.castSucc) h1
      (fun i l => hx i l.castSucc) fun i => by
        rw [hUS, filter_union, sum_union (disjoint_filter_filter
          (disjoint_of_subset_right hAS sdiff_disjoint))]
        exact add_le_add (hout i) (hwA i)
    have hgA : (univ.erase k).image g ⊆ A := image_subset_iff.2 fun i hi => by
      refine mem_filter.2 ⟨hgS i, lt_of_le_of_ne (hk i (mem_univ _)) fun h2 => ?_⟩
      exact (mem_erase.1 hi).1 (hg (h.injOn (Fin.last d) (hS (hgS k)) (hS (hgS i)) h2)).symm
    have hgcard : #((univ.erase k).image g) = r - 1 := by
      rw [card_image_of_injective _ hg, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have hAcard : r - 1 ≤ #A := hgcard ▸ card_le_card hgA
    have hSA : #(S \ A) + #A = #S := card_sdiff_add_card_eq_card hAS
    have harith : r + (d + 1) * (r - 1) = r + d * (r - 1) + (r - 1) := by ring
    refine ⟨by omega, fun hS1 => ?_⟩
    have hA1 : #A = r - 1 := by omega
    have hAg : (univ.erase k).image g = A := eq_of_subset_of_card_le hgA (by rw [hA1, hgcard])
    have hle : ∀ j ∈ S \ A, z j ≤ M := fun j hj => by
      rw [mem_sdiff, hA, mem_filter, not_and, not_lt] at hj
      exact hj.2 hj.1
    refine ⟨A, hAS, g k, mem_sdiff.2 ⟨hgS k, by simp [hA, hM]⟩, hA1, fun a ha j hj =>
      (hle j hj).trans_lt (mem_filter.1 ha).2, hle, ?_, ih2 (by omega)⟩
    rw [← hAg, ← image_insert, insert_erase (mem_univ k)]
    intro j hj j' hj' hjj
    rw [mem_coe, mem_image] at hj hj'
    obtain ⟨i, -, rfl⟩ := hj
    obtain ⟨i', -, rfl⟩ := hj'
    rw [hgc, hgc] at hjj
    rw [hjj]

omit [DecidableEq ι] in
theorem weight_zero {p : ι → Fin d → ℝ} {R B : Fin d → ℝ} {W : ℝ} (h : Separated U p R B W)
    (hW : 0 ≤ W) : Separated U p R B 0 where
  pos := h.pos
  le := h.le
  one_lt := h.one_lt
  ratio := h.ratio
  budget l j hj := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ((h.pos j hj l).le.trans (h.le j hj l)))
      (h.budget l j hj)
    linarith
  budget_lt := by linarith [h.budget_lt]

/-- For `T` points the weights of a common point of all classes are positive. -/
theorem weight_pos (hr : 0 < r) {p : ι → Fin d → ℝ} {R B : Fin d → ℝ} {S : Finset ι}
    (h : Separated S p R B 0) (hS : #S = r + d * (r - 1)) {c : ι → Fin r} {w : ι → ℝ}
    (hw : ∀ j, 0 ≤ w j) {x : Fin d → ℝ} (h1 : ∀ i, ∑ j ∈ S with c j = i, w j = 1)
    (hx : ∀ i l, ∑ j ∈ S with c j = i, w j * p j l = x l) {j : ι} (hj : j ∈ S) : 0 < w j := by
  refine (hw j).lt_of_ne fun h0 => ?_
  have h2 := (card_ge_and_layered hr h le_rfl (erase_subset j S) hw h1 hx fun i => by
    refine (sum_eq_zero fun k hk => ?_).le
    have hk' := (mem_filter.1 hk).1
    rw [mem_sdiff, mem_erase, not_and] at hk'
    by_cases hkj : k = j
    · rw [hkj, ← h0]
    · exact absurd hk'.1 (hk'.2 hkj)).1
  rw [card_erase_of_mem hj] at h2
  omega

end Separated

namespace Layered

/-- **Layered classes have a common point.** Let `S` be a set of `r + d (r - 1)` points with
separated coordinates and let `c` be layered on `S`. Then the classes of `c` have a common convex
combination. -/
theorem exists_common_point (hr : 0 < r) : ∀ {d : ℕ} {p : ι → Fin d → ℝ} {R B : Fin d → ℝ}
    {S : Finset ι} (_ : Separated S p R B 0) (_ : #S = r + d * (r - 1)) {c : ι → Fin r}
    (_ : Layered d p S c), ∃ (w : ι → ℝ) (x : Fin d → ℝ), (∀ j, 0 ≤ w j) ∧
      (∀ i, ∑ j ∈ S with c j = i, w j = 1) ∧ ∀ i l, ∑ j ∈ S with c j = i, w j * p j l = x l := by
  intro d
  induction d with
  | zero =>
    intro p R B S _ hS c hc
    refine ⟨fun _ => 1, fun _ => 0, fun _ => zero_le_one, fun i => ?_, fun _ l => l.elim0⟩
    have h1 : #(S.image c) = r := by rw [card_image_of_injOn hc, hS]; simp
    have h2 : S.image c = univ := eq_univ_of_card _ (by rw [h1, Fintype.card_fin])
    obtain ⟨j, hj, hji⟩ := mem_image.1 (h2 ▸ mem_univ i)
    have h3 : S.filter (c · = i) = {j} := by
      ext j'
      rw [mem_filter, mem_singleton]
      exact ⟨fun h => hc h.1 hj (h.2.trans hji.symm), fun h => h ▸ ⟨hj, hji⟩⟩
    rw [h3, sum_singleton]
  | succ d ih =>
    rintro p R B S h hS c ⟨A, hAS, q, hq, hA, hAlt, hqmax, hinj, hc⟩
    set z : ι → ℝ := fun j => p j (Fin.last d) with hz
    have hqS : q ∈ S := (mem_sdiff.1 hq).1
    have hqA : q ∉ A := (mem_sdiff.1 hq).2
    have hSA : #(S \ A) + #A = #S := card_sdiff_add_card_eq_card hAS
    have harith : r + (d + 1) * (r - 1) = r + d * (r - 1) + (r - 1) := by ring
    have hS' : #(S \ A) = r + d * (r - 1) := by omega
    have hz0 : ∀ j ∈ S, 0 < z j := fun j hj => h.pos j hj _
    have h2R : 0 ≤ 2 / R (Fin.last d) := by
      have := h.one_lt (Fin.last d)
      positivity
    have hsep' : Separated (S \ A) (fun j => Fin.init (p j)) (Fin.init R) (Fin.init B) 0 :=
      (h.init.weight_zero (by positivity)).mono sdiff_subset
    -- the highest point of every class
    have hex : ∀ i, ∃ e, (i = c q → e = q) ∧ (i ≠ c q → e ∈ A) ∧ c e = i := by
      have h1 : #((insert q A).image c) = r := by
        rw [card_image_of_injOn hinj, card_insert_of_notMem hqA, hA]; omega
      have h2 : (insert q A).image c = univ := eq_univ_of_card _ (by rw [h1, Fintype.card_fin])
      intro i
      obtain ⟨e, he, hei⟩ := mem_image.1 (h2 ▸ mem_univ i)
      refine ⟨e, fun hi => hinj he (mem_insert_self _ _) (hei.trans hi), fun hi => ?_, hei⟩
      refine (mem_insert.1 he).resolve_left fun h3 => hi ?_
      rw [← hei, h3]
    choose e heq heA hec using hex
    have heS : ∀ i, e i ∈ S := fun i => by
      by_cases hi : i = c q
      · rw [heq i hi]; exact hqS
      · exact hAS (heA i hi)
    have hAe : ∀ a ∈ A, a = e (c a) := fun a ha => by
      have h1 : c a ≠ c q := fun h2 =>
        hqA (hinj (mem_insert_of_mem ha) (mem_insert_self _ _) h2 ▸ ha)
      exact hinj (mem_insert_of_mem ha) (mem_insert_of_mem (heA _ h1)) (hec _).symm
    have hsplit : ∀ (f : ι → ℝ) (i : Fin r), ∑ j ∈ S with c j = i, f j =
        ∑ j ∈ S \ A with c j = i, f j + if i = c q then 0 else f (e i) := fun f i => by
      have h1 : ∑ j ∈ A with c j = i, f j = if i = c q then 0 else f (e i) := by
        split_ifs with hi
        · refine sum_eq_zero fun j hj => ?_
          obtain ⟨hjA, hji⟩ := mem_filter.1 hj
          exact absurd (hinj (mem_insert_of_mem hjA) (mem_insert_self _ _) (hji.trans hi))
            fun h2 => hqA (h2 ▸ hjA)
        · have h3 : A.filter (c · = i) = {e i} := by
            ext j
            rw [mem_filter, mem_singleton]
            exact ⟨fun h2 => h2.2 ▸ hAe j h2.1, fun h2 => h2 ▸ ⟨heA i hi, hec i⟩⟩
          rw [h3, sum_singleton]
      rw [← h1, ← sum_union (disjoint_filter_filter sdiff_disjoint), ← filter_union,
        sdiff_union_of_subset hAS]
    -- the coefficients of the family of linear systems
    let a : ℝ → ι → ℝ := fun s j => if j ∈ A then s else 1
    let H : ℝ → ι → ℝ := fun s j => if j ∈ A ∨ j = q then z j else s * z j
    let G : ℝ → ι → Option (Fin (d + 1)) → ℝ := fun s j o =>
      o.elim (a s j) (Fin.lastCases (H s j) fun l => a s j * p j l.castSucc)
    let L₀ : ℝ → ((S → ℝ) × (Fin (d + 1) → ℝ)) →ₗ[ℝ] (Fin r → Option (Fin (d + 1)) → ℝ) := fun s =>
      { toFun := fun u i o => ∑ j : S, (if c j = i then u.1 j * G s j o else 0) - o.elim 0 u.2
        map_add' := fun u u' => by
          funext i o
          have h1 : ∀ j : S, (if c j = i then (u + u').1 j * G s j o else 0) =
              (if c j = i then u.1 j * G s j o else 0) + if c j = i then u'.1 j * G s j o else 0 :=
            fun j => by split_ifs <;> simp [add_mul]
          have h2 : o.elim 0 (u + u').2 = o.elim 0 u.2 + o.elim 0 u'.2 := by cases o <;> simp
          simp only [Pi.add_apply, h1, h2, sum_add_distrib]
          ring
        map_smul' := fun t u => by
          funext i o
          have h1 : ∀ j : S, (if c j = i then (t • u).1 j * G s j o else 0) =
              t * if c j = i then u.1 j * G s j o else 0 :=
            fun j => by split_ifs <;> simp [mul_assoc]
          have h2 : o.elim 0 (t • u).2 = t * o.elim 0 u.2 := by cases o <;> simp
          simp only [Pi.smul_apply, h1, h2, ← mul_sum, RingHom.id_apply, smul_eq_mul]
          ring }
    let L : ℝ → ((S → ℝ) × (Fin (d + 1) → ℝ)) →L[ℝ] (Fin r → Option (Fin (d + 1)) → ℝ) :=
      fun s => LinearMap.toContinuousLinearMap (L₀ s)
    let b : Fin r → Option (Fin (d + 1)) → ℝ := fun _ o => o.elim 1 0
    have hLb : ∀ s (w : ι → ℝ) (x : Fin (d + 1) → ℝ), L s (fun j => w j, x) = b ↔
        (∀ i, ∑ j ∈ S with c j = i, w j * a s j = 1) ∧
        (∀ i, ∀ l : Fin d, ∑ j ∈ S with c j = i, w j * (a s j * p j l.castSucc) = x l.castSucc) ∧
        ∀ i, ∑ j ∈ S with c j = i, w j * H s j = x (Fin.last d) := fun s w x => by
      have h1 : ∀ i o, L s (fun j => w j, x) i o =
          ∑ j ∈ S with c j = i, w j * G s j o - o.elim 0 x := fun i o => by
        rw [sum_filter, ← sum_coe_sort S]
        rfl
      constructor
      · intro h2
        have h3 : ∀ i o, ∑ j ∈ S with c j = i, w j * G s j o - o.elim 0 x = o.elim 1 0 :=
          fun i o => by rw [← h1, h2]
        refine ⟨fun i => ?_, fun i l => ?_, fun i => ?_⟩
        · simpa [G] using h3 i none
        · simpa [G, sub_eq_zero] using h3 i (some l.castSucc)
        · simpa [G, sub_eq_zero] using h3 i (some (Fin.last d))
      · rintro ⟨h2, h3, h4⟩
        funext i o
        rw [h1]
        rcases o with _ | l
        · simpa [G, b] using h2 i
        · induction l using Fin.lastCases with
          | last => simpa [G, b, sub_eq_zero] using h4 i
          | cast l => simpa [G, b, sub_eq_zero] using h3 i l
    have hheight : ∀ s (w : ι → ℝ) i, ∑ j ∈ S with c j = i, w j * H s j =
        w (e i) * z (e i) + s * ∑ j ∈ (S \ A).erase q with c j = i, w j * z j := fun s w i => by
      have h1 : ∑ j ∈ (S \ A).erase q with c j = i, w j * H s j =
          s * ∑ j ∈ (S \ A).erase q with c j = i, w j * z j := by
        rw [mul_sum]
        refine sum_congr rfl fun j hj => ?_
        obtain ⟨h2, h3⟩ := mem_erase.1 (mem_filter.1 hj).1
        have h4 : ¬ (j ∈ A ∨ j = q) := not_or.2 ⟨(mem_sdiff.1 h3).2, h2⟩
        simp only [H, ite_eq_right h4]
        ring
      rw [hsplit, ← h1]
      by_cases hi : i = c q
      · have h2 : (S \ A).filter (c · = i) = insert q (((S \ A).erase q).filter (c · = i)) := by
          conv_lhs => rw [← insert_erase hq, filter_insert, ite_eq_left hi.symm]
        rw [h2, sum_insert (by simp), ite_eq_left hi, add_zero, heq i hi]
        simp [H]
      · have h2 : (S \ A).filter (c · = i) = ((S \ A).erase q).filter (c · = i) := by
          rw [filter_erase, erase_eq_of_notMem]
          exact fun h3 => hi (mem_filter.1 h3).2.symm
        rw [h2, ite_eq_right hi, add_comm]
        simp [H, heA i hi]
    have hac : ∀ j, Continuous fun s => a s j := fun j => by
      by_cases hj : j ∈ A <;> simp only [a, hj, ite_true, ite_false] <;> fun_prop
    have hHc : ∀ j, Continuous fun s => H s j := fun j => by
      by_cases hj : j ∈ A ∨ j = q <;> simp only [H, hj, ite_true, ite_false] <;> fun_prop
    have hLc : Continuous L := by
      refine continuous_clm_apply.2 fun u => continuous_pi fun i => continuous_pi fun o => ?_
      change Continuous fun s => ∑ j : S, (if c j = i then u.1 j * G s j o else 0) - o.elim 0 u.2
      refine (continuous_finsetSum _ fun j _ => ?_).sub continuous_const
      by_cases hj : c j = i
      · simp only [hj, ite_true]
        refine continuous_const.mul ?_
        rcases o with _ | l
        · exact hac j
        · induction l using Fin.lastCases with
          | last => simpa [G] using hHc j
          | cast l =>
            simp only [G, Option.elim, Fin.lastCases_castSucc]
            exact (hac j).mul continuous_const
      · simp only [hj, ite_false]
        exact continuous_const
    have hdim : Module.finrank ℝ ((S → ℝ) × (Fin (d + 1) → ℝ)) =
        Module.finrank ℝ (Fin r → Option (Fin (d + 1)) → ℝ) := by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_pi, Module.finrank_pi_fintype]
      simp only [Module.finrank_pi, Fintype.card_coe, Fintype.card_option, Fintype.card_fin,
        sum_const, card_univ, smul_eq_mul]
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [hS, Nat.add_sub_cancel]
      ring
    -- a solution on `S` as a function on `ι`
    have hext : ∀ u : (S → ℝ) × (Fin (d + 1) → ℝ), 0 ≤ u.1 →
        ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ u = (fun j : S => w j, u.2) := fun u hu =>
      ⟨fun j => if hj : j ∈ S then u.1 ⟨j, hj⟩ else 0, fun j => by
        dsimp only
        split_ifs with hj
        · exact hu _
        · exact le_rfl, Prod.ext (funext fun j => by simp) rfl⟩
    have hpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u, 0 ≤ u.1 → L s u = b → ∀ j, 0 < u.1 j := by
      rintro s ⟨hs0, hs1⟩ u hu hub
      obtain ⟨w, hw, hwu⟩ := hext u hu
      rw [hwu] at hub ⊢
      obtain ⟨h1, h2, h3⟩ := (hLb s w u.2).1 hub
      rintro ⟨j, hj⟩
      change 0 < w j
      rcases hs0.eq_or_lt with rfl | hs0
      · -- the points of `S \ A` have a common point for the first `d` directions
        have hS'pos : ∀ j ∈ S \ A, 0 < w j := fun j hj => by
          refine hsep'.weight_pos hr hS' hw (c := c) (x := fun l => u.2 l.castSucc) (fun i => ?_)
            (fun i l => ?_) hj
          · rw [← h1 i, hsplit]
            have h4 : ∑ j ∈ S \ A with c j = i, w j * a 0 j = ∑ j ∈ S \ A with c j = i, w j :=
              sum_congr rfl fun j hj => by
                simp [a, (mem_sdiff.1 (mem_filter.1 hj).1).2]
            rw [h4]
            split_ifs with hi
            · rw [add_zero]
            · simp [a, heA i hi]
          · rw [← h2 i, hsplit]
            have h4 : ∑ j ∈ S \ A with c j = i, w j * (a 0 j * p j l.castSucc) =
                ∑ j ∈ S \ A with c j = i, w j * p j l.castSucc :=
              sum_congr rfl fun j hj => by
                simp [a, (mem_sdiff.1 (mem_filter.1 hj).1).2]
            rw [h4]
            split_ifs with hi
            · rw [add_zero]; rfl
            · simp [a, heA i hi, Fin.init]
        by_cases hjA : j ∈ A
        · have h4 := (h3 (c j)).trans (h3 (c q)).symm
          rw [hheight, hheight, zero_mul, zero_mul, add_zero, add_zero, ← hAe j hjA,
            heq _ rfl] at h4
          have h5 : 0 < w j * z j := h4 ▸ mul_pos (hS'pos q hq) (hz0 q hqS)
          exact pos_of_mul_pos_left h5 (hz0 j hj).le
        · exact hS'pos j (mem_sdiff.2 ⟨hj, hjA⟩)
      · -- a common point for the points with the last coordinates rescaled
        let t : ι → ℝ := fun j => if j ∈ A then 1 else if j = q then s else s ^ 2
        have ht0 : ∀ j, 0 < t j := fun j => by
          simp only [t]; split_ifs <;> positivity
        have hs2 : s ^ 2 ≤ s := by nlinarith
        have ht1 : ∀ j, t j ≤ 1 := fun j => by
          simp only [t]; split_ifs <;> linarith
        have htmono : ∀ j ∈ S, ∀ k ∈ S, z j < z k → t j ≤ t k := fun j hj k hk hjk => by
          by_cases hkA : k ∈ A
          · simpa [t, hkA] using ht1 j
          · have hkS : k ∈ S \ A := mem_sdiff.2 ⟨hk, hkA⟩
            have hjA : j ∉ A := fun hjA => lt_asymm hjk (hAlt j hjA k hkS)
            have hjq : j ≠ q := fun hjq => (hqmax k hkS).not_gt (hjq ▸ hjk)
            by_cases hkq : k = q
            · simpa [t, hjA, hjq, hkq, hqA] using hs2
            · simp [t, hjA, hjq, hkA, hkq]
        let p' : ι → Fin (d + 1) → ℝ := fun j => Fin.lastCases (t j * z j) fun l => p j l.castSucc
        have hsep : Separated S p' R B 0 := by
          refine ⟨fun j hj l => ?_, fun j hj l => ?_, h.one_lt, fun j hj k hk hjk l => ?_,
            fun l j hj => ?_, h.budget_lt⟩ <;> induction l using Fin.lastCases with
            | last => ?_
            | cast l => ?_
          · simpa [p'] using mul_pos (ht0 j) (hz0 j hj)
          · simpa [p'] using h.pos j hj _
          · simpa [p'] using (mul_le_of_le_one_left (hz0 j hj).le (ht1 j)).trans (h.le j hj _)
          · simpa [p'] using h.le j hj _
          · have hR := h.one_lt (Fin.last d)
            have key : ∀ j ∈ S, ∀ k ∈ S, R (Fin.last d) * z j ≤ z k →
                R (Fin.last d) * (t j * z j) ≤ t k * z k := fun j hj k hk h4 => by
              have h5 : z j < z k := by nlinarith [hz0 j hj]
              calc R (Fin.last d) * (t j * z j) = t j * (R (Fin.last d) * z j) := by ring
                _ ≤ t j * z k := mul_le_mul_of_nonneg_left h4 (ht0 j).le
                _ ≤ t k * z k := mul_le_mul_of_nonneg_right (htmono j hj k hk h5) (hz0 k hk).le
            simp only [p', Fin.lastCases_last]
            exact (h.ratio j hj k hk hjk (Fin.last d)).imp (key j hj k hk) (key k hk j hj)
          · simpa [p'] using h.ratio j hj k hk hjk l.castSucc
          · have h5 : ∀ l' : Fin (d + 1), ¬ Fin.last d < l' := fun l' => not_lt.2 (Fin.le_last l')
            simpa [p', h5] using (mul_pos (ht0 j) (hz0 j hj)).le
          · simpa [p'] using h.budget l.castSucc j hj
        have ha0 : ∀ j, 0 ≤ a s j := fun j => by simp only [a]; split_ifs <;> linarith
        have hat : ∀ j, a s j * (t j * z j) = s * H s j := fun j => by
          by_cases hjA : j ∈ A
          · simp [a, t, H, hjA]
          · by_cases hjq : j = q
            · simp [a, t, H, hjq, hqA]
            · simp [a, t, H, hjA, hjq]; ring
        have h4 := hsep.weight_pos hr hS (c := c) (w := fun j => w j * a s j)
          (fun j => mul_nonneg (hw j) (ha0 j))
          (x := Fin.snoc (fun l => u.2 l.castSucc) (s * u.2 (Fin.last d))) h1 (fun i l => ?_) hj
        · exact pos_of_mul_pos_left h4 (ha0 j)
        · induction l using Fin.lastCases with
          | last =>
            simp only [p', Fin.lastCases_last, Fin.snoc_last]
            rw [← h3 i, mul_sum]
            exact sum_congr rfl fun j _ => by rw [mul_assoc, hat]; ring
          | cast l =>
            simp only [p', Fin.lastCases_castSucc, Fin.snoc_castSucc]
            rw [← h2 i l]
            exact sum_congr rfl fun j _ => by rw [mul_assoc]
    have hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u, 0 ≤ u.1 → L s u = b →
        ‖u‖ ≤ 1 + ∑ l, B l + ∑ j ∈ S, B (Fin.last d) / z j := by
      rintro s ⟨hs0, hs1⟩ u hu hub
      obtain ⟨w, hw, hwu⟩ := hext u hu
      rw [hwu] at hub ⊢
      obtain ⟨h1, h2, h3⟩ := (hLb s w u.2).1 hub
      have hB : ∀ l, 0 ≤ B l := fun l => (h.pos q hqS l).le.trans (h.le q hqS l)
      have hBsum : ∀ l, B l ≤ ∑ l, B l := fun l => single_le_sum (fun l _ => hB l) (mem_univ l)
      have hC1 : 0 ≤ ∑ l, B l := sum_nonneg fun l _ => hB l
      have hC2 : 0 ≤ ∑ j ∈ S, B (Fin.last d) / z j :=
        sum_nonneg fun j hj => div_nonneg (hB _) (hz0 j hj).le
      have ha0 : ∀ j, 0 ≤ a s j := fun j => by simp only [a]; split_ifs <;> linarith
      have ha1 : ∀ j ∈ (S \ A), a s j = 1 := fun j hj => by simp [a, (mem_sdiff.1 hj).2]
      -- the class of `q` lies in `S \ A`
      have hcq : S.filter (c · = c q) = (S \ A).filter (c · = c q) := by
        ext j
        simp only [mem_filter, mem_sdiff]
        refine ⟨fun h4 => ⟨⟨h4.1, fun hjA => ?_⟩, h4.2⟩, fun h4 => ⟨h4.1.1, h4.2⟩⟩
        exact hqA (hinj (mem_insert_of_mem hjA) (mem_insert_self _ _) h4.2 ▸ hjA)
      have hsum1 : ∑ j ∈ S \ A with c j = c q, w j = 1 := by
        rw [← h1 (c q), hcq]
        exact sum_congr rfl fun j hj => by rw [ha1 j (mem_filter.1 hj).1, mul_one]
      have hle : ∀ f : ι → ℝ, ∀ C, (∀ j ∈ S, f j ≤ C) →
          ∑ j ∈ S \ A with c j = c q, w j * f j ≤ C := fun f C hf => by
        calc ∑ j ∈ S \ A with c j = c q, w j * f j ≤ ∑ j ∈ S \ A with c j = c q, w j * C :=
              sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
                (hf j (mem_sdiff.1 (mem_filter.1 hj).1).1) (hw j)
          _ = C := by rw [← sum_mul, hsum1, one_mul]
      have hH0 : ∀ j ∈ S, 0 ≤ H s j ∧ H s j ≤ z j := fun j hj => by
        simp only [H]
        split_ifs
        · exact ⟨(hz0 j hj).le, le_rfl⟩
        · exact ⟨mul_nonneg hs0 (hz0 j hj).le, mul_le_of_le_one_left (hz0 j hj).le hs1⟩
      have hx : ∀ l, 0 ≤ u.2 l ∧ u.2 l ≤ B l := fun l => by
        induction l using Fin.lastCases with
        | last =>
          rw [← h3 (c q)]
          refine ⟨sum_nonneg fun j hj => mul_nonneg (hw j) (hH0 j (mem_filter.1 hj).1).1, ?_⟩
          rw [hcq]
          exact hle _ _ fun j hj => (hH0 j hj).2.trans (h.le j hj _)
        | cast l =>
          rw [← h2 (c q)]
          refine ⟨sum_nonneg fun j hj => mul_nonneg (hw j)
            (mul_nonneg (ha0 j) (h.pos j (mem_filter.1 hj).1 _).le), ?_⟩
          rw [hcq]
          refine hle _ _ fun j hj => ?_
          refine (mul_le_of_le_one_left (h.pos j hj _).le ?_).trans (h.le j hj _)
          simp only [a]; split_ifs <;> linarith
      rw [Prod.norm_def, max_le_iff]
      refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_,
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_⟩
      · change ‖w j‖ ≤ _
        rw [Real.norm_of_nonneg (hw j)]
        by_cases hjA : (j : ι) ∈ A
        · have h4 := h3 (c j)
          rw [hheight, ← hAe j hjA] at h4
          have h5 : 0 ≤ s * ∑ k ∈ (S \ A).erase q with c k = c j, w k * z k :=
            mul_nonneg hs0 (sum_nonneg fun k hk => mul_nonneg (hw k)
              (hz0 k (mem_sdiff.1 (mem_erase.1 (mem_filter.1 hk).1).2).1).le)
          have h6 : w j ≤ B (Fin.last d) / z j := by
            rw [le_div_iff₀ (hz0 j j.2)]
            linarith [(hx (Fin.last d)).2]
          have h7 := single_le_sum (f := fun j => B (Fin.last d) / z j)
            (fun j hj => div_nonneg (hB _) (hz0 j hj).le) j.2
          linarith
        · have h4 : w j * a s j ≤ 1 := by
            rw [← h1 (c j)]
            exact single_le_sum (f := fun j => w j * a s j)
              (fun j _ => mul_nonneg (hw j) (ha0 j)) (mem_filter.2 ⟨j.2, rfl⟩)
          rw [ha1 j (mem_sdiff.2 ⟨j.2, hjA⟩), mul_one] at h4
          linarith
      · change ‖u.2 l‖ ≤ _
        rw [Real.norm_of_nonneg (hx l).1]
        linarith [(hx l).2, hBsum l]
    have h0 : ∃ u, 0 ≤ u.1 ∧ L 0 u = b := by
      obtain ⟨w, x, hw, h1, h2⟩ := ih hsep' hS' hc
      let w' : ι → ℝ := fun j => if j ∈ A then w q * z q / z j else w j
      have hw'S : ∀ j ∈ S \ A, w' j = w j := fun j hj => ite_eq_right (mem_sdiff.1 hj).2
      have hw'0 : ∀ j ∈ S, 0 ≤ w' j := fun j hj => by
        simp only [w']
        split_ifs
        · exact div_nonneg (mul_nonneg (hw q) (hz0 q hqS).le) (hz0 j hj).le
        · exact hw j
      refine ⟨(fun j => w' j, Fin.snoc x (w q * z q)), fun j => hw'0 j j.2,
        (hLb 0 w' _).2 ⟨fun i => ?_, fun i l => ?_, fun i => ?_⟩⟩
      · rw [← h1 i, hsplit]
        have h4 : (if i = c q then 0 else w' (e i) * a 0 (e i)) = 0 := by
          split_ifs with hi
          · rfl
          · simp [a, heA i hi]
        rw [h4, add_zero]
        refine sum_congr rfl fun j hj => ?_
        have hj' := (mem_filter.1 hj).1
        simp [hw'S j hj', a, (mem_sdiff.1 hj').2]
      · rw [Fin.snoc_castSucc, ← h2 i, hsplit]
        have h4 : (if i = c q then 0 else w' (e i) * (a 0 (e i) * p (e i) l.castSucc)) = 0 := by
          split_ifs with hi
          · rfl
          · simp [a, heA i hi]
        rw [h4, add_zero]
        refine sum_congr rfl fun j hj => ?_
        have hj' := (mem_filter.1 hj).1
        simp [hw'S j hj', a, (mem_sdiff.1 hj').2, Fin.init]
      · rw [hheight, zero_mul, add_zero, Fin.snoc_last]
        by_cases hi : i = c q
        · rw [heq i hi, hw'S q hq]
        · simp only [w', heA i hi, ite_true]
          exact div_mul_cancel₀ _ (hz0 _ (heS i)).ne'
    obtain ⟨u, hu, hub⟩ := exists_nonneg_solution_of_path hdim hLc hpos hbd h0
    obtain ⟨w, hw, hwu⟩ := hext u hu
    rw [hwu] at hub
    obtain ⟨h1, h2, h3⟩ := (hLb 1 w u.2).1 hub
    have ha1 : ∀ j, a 1 j = 1 := fun j => ite_self _
    have hH1 : ∀ j, H 1 j = z j := fun j => by simp [H]
    refine ⟨w, u.2, hw, fun i => ?_, fun i l => ?_⟩
    · simpa [ha1] using h1 i
    · induction l using Fin.lastCases with
      | last => simpa [hH1] using h3 i
      | cast l => simpa [ha1] using h2 i l

end Layered

end TopComb
