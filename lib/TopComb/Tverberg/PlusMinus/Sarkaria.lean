module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Data.Fintype.Sum
public import TopComb.Convex.VeryColorfulCaratheodory
public import TopComb.Tverberg.PlusMinus.Transfer

/-!
# Partitions with prescribed signs by Sarkaria's method

Let `b i`, `i ∈ ι`, be at least `(r - 1) D + 1` vectors in a real vector space of dimension `D`.
Sarkaria's method gives a partition into `r` classes and nonnegative coefficients, not all zero,
such that the combinations of the `r` classes are equal
(`TopComb.PlusMinus.exists_coloring_sum_eq`). The coefficients can be chosen such that the vectors
with a positive coefficient have, up to multiples, only this one dependence.

For points `a i` in a space of dimension `d` and a set `M` of indices the method is applied to the
vectors `(a i, 1)` for `i ∉ M` and `-(a i, 1)` for `i ∈ M`.

* `TopComb.PlusMinus.exists_signed_partition`: **if the convex hulls of the points with index in
  `M` and of the other points are disjoint, then `(r - 1)(d + 1) + 1` points can be partitioned
  into `r` nonempty classes of at most `d + 1` points such that some combinations of the classes
  with coefficients `≤ 0` on `M` and `≥ 0` off `M`, not all zero, agree and have the same
  sum of coefficients.** No general position is assumed.

## References

* I. Bárány, P. Soberón, *Tverberg plus minus*, Discrete Comput. Geom. 60 (2018), 588–598,
  arXiv:1612.05630.
* K. S. Sarkaria, *Tverberg's theorem via number fields*, Israel J. Math. 79 (1992), 317–320.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace TopComb.PlusMinus

/-- Sarkaria's lift of a vector `b` for the class `j` of `m + 1` classes: the tuple with entry `b`
at `k` if `j = k + 1`, with entries `-b` if `j = 0`, and with entries `0` otherwise. -/
def classLift {W : Type*} [AddCommGroup W] [Module ℝ W] {m : ℕ} (b : W) (j : Fin (m + 1)) :
    Fin m → W := fun k => ((if j = k.succ then 1 else 0) - (if j = 0 then 1 else 0) : ℝ) • b

section Vectors

variable {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W]

/-- A combination of the lifts vanishes if and only if the combinations of the classes agree. -/
theorem sum_smul_classLift_eq_zero_iff {m : ℕ} (b : ι → W) (c : ι → Fin (m + 1)) (δ : ι → ℝ) :
    ∑ i, δ i • classLift (m := m) (b i) (c i) = 0 ↔
      ∀ j, ∑ i with c i = j, δ i • b i = ∑ i with c i = 0, δ i • b i := by
  have h1 : ∀ k : Fin m, (∑ i, δ i • classLift (m := m) (b i) (c i)) k =
      ∑ i with c i = k.succ, δ i • b i - ∑ i with c i = 0, δ i • b i := by
    intro k
    rw [Finset.sum_apply, sum_filter, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, classLift, sub_smul, smul_sub, ite_smul, one_smul, zero_smul,
      smul_ite, smul_zero]
  rw [funext_iff]
  simp only [h1, Pi.zero_apply, sub_eq_zero]
  exact ⟨fun h => Fin.cases rfl h, fun h k => h _⟩

theorem zero_mem_convexHull_range_classLift {m : ℕ} (b : W) :
    (0 : Fin m → W) ∈ convexHull ℝ (Set.range (classLift (m := m) b)) := by
  have h1 : ∑ j : Fin (m + 1), ((m + 1 : ℝ)⁻¹) • classLift (m := m) b j = 0 := by
    rw [← smul_sum]
    have h2 : ∑ j : Fin (m + 1), classLift (m := m) b j = 0 := by
      funext k
      rw [Finset.sum_apply]
      simp only [classLift]
      rw [← sum_smul, sum_sub_distrib]
      simp
    rw [h2, smul_zero]
  rw [← h1]
  refine (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) ?_ fun j _ =>
    subset_convexHull ℝ _ ⟨j, rfl⟩
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

/-- **Sarkaria's method for vectors.** Let `b i` be at least `m D + 1` vectors in a real vector
space of dimension `D`. There are a partition into `m + 1` classes and nonnegative coefficients
`β i`, not all zero, such that all classes have the same combination. All dependences of this kind
between the vectors with `β i ≠ 0` are multiples of `β`. -/
theorem exists_coloring_sum_eq [FiniteDimensional ℝ W] {m : ℕ}
    (hι : m * finrank ℝ W + 1 ≤ Fintype.card ι) (b : ι → W) :
    ∃ (c : ι → Fin (m + 1)) (β : ι → ℝ), (∀ i, 0 ≤ β i) ∧ (∃ i, β i ≠ 0) ∧
      (∀ j, ∑ i with c i = j, β i • b i = ∑ i with c i = 0, β i • b i) ∧
      ∀ δ : ι → ℝ, (∀ i, β i = 0 → δ i = 0) →
        (∀ j, ∑ i with c i = j, δ i • b i = ∑ i with c i = 0, δ i • b i) →
          ∃ t, ∀ i, δ i = t * β i := by
  classical
  have hdim : finrank ℝ (Fin m → W) = m * finrank ℝ W := by simp [finrank_pi_fintype]
  obtain ⟨z, hz, h0⟩ := exists_mem_convexHull_range_of_pairwise (V := Fin m → W) (x := 0)
    (by rwa [hdim]) (fun i => Set.range (classLift (m := m) (b i))) (fun i => ⟨_, 0, rfl⟩)
      fun i j _ => convexHull_mono Set.subset_union_left (zero_mem_convexHull_range_classLift (b i))
  choose c hc using hz
  obtain ⟨κ, _, s, w, hs, hind, hw, hw1, hws⟩ := eq_pos_convex_span_of_mem_convexHull h0
  choose f hf using fun k => hs ⟨k, rfl⟩
  have hfinj : Function.Injective f := fun k l h => hind.injective (by rw [← hf, ← hf, h])
  -- sums over the affinely independent part
  have hsum : ∀ δ : ι → ℝ, (∀ i, i ∉ Set.range f → δ i = 0) →
      ∑ i, δ i • classLift (m := m) (b i) (c i) = ∑ k, δ (f k) • s k := by
    intro δ hδ
    rw [← sum_subset (subset_univ (univ.image f)) fun i _ hi => by
      rw [hδ i fun ⟨k, hk⟩ => hi (mem_image.2 ⟨k, mem_univ k, hk⟩), zero_smul],
      sum_image fun k _ l _ h => hfinj h]
    exact sum_congr rfl fun k _ => by rw [hc, hf]
  let β : ι → ℝ := Function.extend f w fun _ => 0
  have hβ : ∀ k, β (f k) = w k := fun k => hfinj.extend_apply w _ k
  have hβ0 : ∀ i, i ∉ Set.range f → β i = 0 := fun i hi =>
    Function.extend_apply' w _ i fun ⟨k, hk⟩ => hi ⟨k, hk⟩
  refine ⟨c, β, fun i => ?_, ?_, (sum_smul_classLift_eq_zero_iff b c β).1 ?_, fun δ hδ hδ' => ?_⟩
  · by_cases hi : i ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hi
      exact (hβ k).symm ▸ (hw k).le
    · exact (hβ0 i hi).ge
  · obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero (hw1.trans_ne one_ne_zero)
    exact ⟨f k, (hβ k).trans_ne hk⟩
  · rw [hsum β hβ0]
    simpa only [hβ] using hws
  · have hδ0 : ∀ i, i ∉ Set.range f → δ i = 0 := fun i hi => hδ i (hβ0 i hi)
    have h1 := (sum_smul_classLift_eq_zero_iff b c δ).2 hδ'
    rw [hsum δ hδ0] at h1
    refine ⟨∑ k, δ (f k), fun i => ?_⟩
    have h2 := affineIndependent_iff.1 hind univ (fun k => δ (f k) - (∑ l, δ (f l)) * w k)
      (by rw [sum_sub_distrib, ← mul_sum, hw1, mul_one, sub_self]) (by
        simp only [sub_smul, mul_smul]
        rw [sum_sub_distrib, h1, ← smul_sum, hws, smul_zero, sub_zero])
    by_cases hi : i ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hi
      rw [hβ]
      exact sub_eq_zero.1 (h2 k (mem_univ k))
    · rw [hδ0 i hi, hβ0 i hi, mul_zero]

omit [Fintype ι] [AddCommGroup W] [Module ℝ W] in
/-- A partial coloring with classes of at most `D + 1` elements extends to a coloring with this
property if there are at most `(m + 1) (D + 1)` elements. -/
theorem exists_extend_coloring [Fintype ι] {m D : ℕ}
    (hι : Fintype.card ι ≤ (m + 1) * (D + 1)) (F : Finset ι) (c : ι → Fin (m + 1))
    (hc : ∀ j, #{i ∈ F | c i = j} ≤ D + 1) :
    ∃ c' : ι → Fin (m + 1), (∀ i ∈ F, c' i = c i) ∧ ∀ j, #{i | c' i = j} ≤ D + 1 := by
  have h1 : ∀ j, ∃ e : ι → Fin (D + 1), Set.InjOn e ({i ∈ F | c i = j} : Finset ι) := by
    intro j
    obtain ⟨e, -, he⟩ := (finite_toSet {i ∈ F | c i = j}).exists_injOn_of_encard_le
      (t := ((univ : Finset (Fin (D + 1))) : Set (Fin (D + 1)))) (by
        rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard]
        exact Nat.cast_le.2 ((hc j).trans (by simp)))
    exact ⟨e, he⟩
  choose e he using h1
  let f : ι → Fin (m + 1) × Fin (D + 1) := fun i => (c i, e (c i) i)
  have hf : Set.InjOn f F := by
    intro i hi j hj hij
    have h2 : c i = c j := congrArg Prod.fst hij
    have h3 : e (c i) i = e (c j) j := congrArg Prod.snd hij
    rw [h2] at h3
    exact he (c j) (mem_coe.2 (mem_filter.2 ⟨hi, h2⟩)) (mem_coe.2 (mem_filter.2 ⟨hj, rfl⟩)) h3
  obtain ⟨t, ht, ht'⟩ := exists_subsuperset_card_eq (subset_univ (F.image f))
    (n := Fintype.card ι) (by rw [card_image_of_injOn hf]; exact card_le_univ F) (by simpa using hι)
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq ht'.2.symm ht hf
  refine ⟨fun i => (g i : Fin (m + 1) × Fin (D + 1)).1, fun i hi =>
    congrArg Prod.fst (hg i hi), fun j => ?_⟩
  calc #{i | (g i : Fin (m + 1) × Fin (D + 1)).1 = j} ≤ #(univ : Finset (Fin (D + 1))) := by
        refine card_le_card_of_injOn (fun i => (g i : Fin (m + 1) × Fin (D + 1)).2)
          (fun _ _ => mem_coe.2 (mem_univ _)) fun i hi k hk hik => ?_
        refine g.injective (Subtype.ext (Prod.ext ?_ hik))
        exact (mem_filter.1 hi).2.trans (mem_filter.1 hk).2.symm
    _ = D + 1 := by simp

/-- **Sarkaria's method with classes of bounded size.** Let `b i` be vectors in a real vector space
of dimension `D + 1`, let `m ≥ 1`, and let the number of the vectors be at least `m (D + 1) + 1` and
at most `(m + 1) (D + 1)`. If the sums below cannot vanish, there are a partition into `m + 1`
nonempty classes of at most `D + 1` vectors and nonnegative coefficients, not all zero, such that
all classes have the same combination. -/
theorem exists_proper_coloring_sum_eq [FiniteDimensional ℝ W] {m D : ℕ}
    (hm : 1 ≤ m) (hD : finrank ℝ W = D + 1) (hι : m * (D + 1) + 1 ≤ Fintype.card ι)
    (hι' : Fintype.card ι ≤ (m + 1) * (D + 1)) (b : ι → W)
    (hb : ∀ (F : Finset ι) (β : ι → ℝ), (∀ i, 0 ≤ β i) → ∑ i ∈ F, β i • b i = 0 →
      ∀ i ∈ F, β i = 0) :
    ∃ (c : ι → Fin (m + 1)) (β : ι → ℝ) (z : W), (∀ i, 0 ≤ β i) ∧ z ≠ 0 ∧
      (∀ j, ∑ i with c i = j, β i • b i = z) ∧
        ∀ j, 1 ≤ #{i | c i = j} ∧ #{i | c i = j} ≤ D + 1 := by
  classical
  obtain ⟨c, β, hβ, ⟨i₀, hi₀⟩, hsum, huniq⟩ := exists_coloring_sum_eq (by rwa [hD]) b
  set z := ∑ i with c i = 0, β i • b i with hz
  have hz0 : z ≠ 0 := fun h => hi₀ (hb {i | c i = c i₀} β hβ ((hsum _).trans h) i₀
    (mem_filter.2 ⟨mem_univ _, rfl⟩))
  -- a class has at most `D + 1` vectors with nonzero coefficient
  have hcard : ∀ j, #{i ∈ ({i | β i ≠ 0} : Finset ι) | c i = j} ≤ D + 1 := by
    intro j
    by_contra hlt
    push Not at hlt
    have h1 : ¬ LinearIndependent ℝ
        fun i : ({i ∈ ({i | β i ≠ 0} : Finset ι) | c i = j} : Finset ι) => b i := fun h => by
      have := h.fintype_card_le_finrank
      rw [Fintype.card_coe, hD] at this
      omega
    obtain ⟨g, hg, ⟨i₁, hi₁⟩, hg1⟩ := Fintype.not_linearIndependent_iff.1 h1
    let δ : ι → ℝ := fun i =>
      if h : i ∈ ({i ∈ ({i | β i ≠ 0} : Finset ι) | c i = j} : Finset ι) then g ⟨i, h⟩ else 0
    have hδ0 : ∀ i, i ∉ ({i ∈ ({i | β i ≠ 0} : Finset ι) | c i = j} : Finset ι) → δ i = 0 :=
      fun i hi => dite_eq_right hi
    have hδsum : ∑ i with c i = j, δ i • b i = 0 := by
      rw [← hg, ← sum_subset (filter_subset_filter (fun i => c i = j) (subset_univ {i | β i ≠ 0}))
        fun i _ hi => by rw [hδ0 i hi, zero_smul], ← sum_coe_sort]
      exact sum_congr rfl fun i _ => by simp only [δ, i.2, dite_true]
    have hδne : ∀ k, k ≠ j → ∀ i, c i = k → δ i = 0 := fun k hk i hi =>
      hδ0 i fun h => hk (hi.symm.trans (mem_filter.1 h).2)
    have hδall : ∀ k, ∑ i with c i = k, δ i • b i = 0 := by
      intro k
      by_cases hk : k = j
      · rw [hk, hδsum]
      · exact sum_eq_zero fun i hi => by rw [hδne k hk i (mem_filter.1 hi).2, zero_smul]
    obtain ⟨t, ht⟩ := huniq δ (fun i hi => hδ0 i fun h =>
      (mem_filter.1 (mem_filter.1 h).1).2 hi) fun k => by rw [hδall, hδall]
    have ht0 : t ≠ 0 := by
      rintro rfl
      have h2 := ht i₁
      rw [zero_mul] at h2
      simp only [δ, hi₁, dite_true] at h2
      exact hg1 h2
    have : Nontrivial (Fin (m + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨k, hk⟩ := exists_ne j
    refine hz0 ((hsum k).symm.trans (sum_eq_zero fun i hi => ?_))
    have h2 := (ht i).symm.trans (hδne k hk i (mem_filter.1 hi).2)
    rw [(mul_eq_zero.1 h2).resolve_left ht0, zero_smul]
  obtain ⟨c', hc', hc'D⟩ := exists_extend_coloring hι' {i | β i ≠ 0} c hcard
  have hsum' : ∀ j, ∑ i with c' i = j, β i • b i = z := by
    intro j
    rw [← hsum j, sum_filter, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : β i = 0
    · simp [hi]
    · rw [hc' i (mem_filter.2 ⟨mem_univ i, hi⟩)]
  refine ⟨c', β, z, hβ, hz0, hsum', fun j => ⟨card_pos.2 ?_, hc'D j⟩⟩
  exact nonempty_of_sum_ne_zero ((hsum' j).trans_ne hz0)

end Vectors

/-! ### Points with prescribed signs -/

section Points

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]

omit [Fintype ι] in
/-- If an affine function is negative at the points `a i` with `i ∈ M` and positive at the other
points, then a combination of the vectors `(a i, 1)` with coefficients `≤ 0` for `i ∈ M` and `≥ 0`
for `i ∉ M` vanishes only if all coefficients vanish. -/
theorem eq_zero_of_sum_eq_zero {a : ι → E} {M : Finset ι} {h : E →ᵃ[ℝ] ℝ}
    (hneg : ∀ i ∈ M, h (a i) < 0) (hpos : ∀ i ∉ M, 0 < h (a i)) {F : Finset ι} {α : ι → ℝ}
    (hα : ∀ i ∈ M, α i ≤ 0) (hα' : ∀ i ∉ M, 0 ≤ α i) (h0 : ∑ i ∈ F, α i = 0)
    (h1 : ∑ i ∈ F, α i • a i = 0) : ∀ i ∈ F, α i = 0 := by
  have h2 : ∀ i, 0 ≤ α i * h (a i) := fun i => by
    by_cases hi : i ∈ M
    · exact mul_nonneg_of_nonpos_of_nonpos (hα i hi) (hneg i hi).le
    · exact mul_nonneg (hα' i hi) (hpos i hi).le
  have h3 : ∑ i ∈ F, α i * h (a i) = 0 := by
    have h4 : ∀ x, h x = h.linear x + h 0 := fun x => by
      have := h.map_vadd 0 x
      simpa using this
    calc ∑ i ∈ F, α i * h (a i) = h.linear (∑ i ∈ F, α i • a i) + (∑ i ∈ F, α i) * h 0 := by
          rw [map_sum, sum_mul, ← sum_add_distrib]
          exact sum_congr rfl fun i _ => by rw [h4, map_smul, smul_eq_mul, mul_add]
      _ = 0 := by rw [h0, h1, map_zero, zero_mul, add_zero]
  intro i hi
  have h4 := (sum_eq_zero_iff_of_nonneg fun i _ => h2 i).1 h3 i hi
  refine (mul_eq_zero.1 h4).resolve_right ?_
  by_cases hiM : i ∈ M
  exacts [(hneg i hiM).ne, (hpos i hiM).ne']

/-- **Partitions with prescribed signs.** Let `a i` be `m (d + 1) + 1` points in a real vector space
of dimension `d ≥ 0`, where `m ≥ 1`, and let `M` be a set of indices such that the convex hulls of
the points with index in `M` and of the other points are disjoint. There are a partition into `m +
1` nonempty classes of at most `d + 1` points and coefficients `α i`, with `α i ≤ 0` for `i ∈ M` and
`α i ≥ 0` for `i ∉ M`, such that the sum `γ` of the coefficients and the combination `z` of the
points are the same for all classes, and `(z, γ) ≠ 0`. This is the main part of the proof of Theorem
1.3 of I. Bárány, P. Soberón, *Tverberg plus minus*, arXiv:1612.05630. -/
theorem exists_signed_partition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m)
    (hι : Fintype.card ι = m * (finrank ℝ E + 1) + 1) (a : ι → E) (M : Finset ι)
    (hM : Disjoint (convexHull ℝ (a '' (M : Set ι))) (convexHull ℝ (a '' ((Mᶜ : Finset ι) :
      Set ι)))) :
    ∃ (c : ι → Fin (m + 1)) (α : ι → ℝ) (z : E) (γ : ℝ),
      (∀ j, 1 ≤ #{i | c i = j} ∧ #{i | c i = j} ≤ finrank ℝ E + 1) ∧ (z, γ) ≠ 0 ∧
      (∀ j, ∑ i with c i = j, α i = γ) ∧ (∀ j, ∑ i with c i = j, α i • a i = z) ∧
      (∀ i ∈ M, α i ≤ 0) ∧ ∀ i ∉ M, 0 ≤ α i := by
  obtain ⟨h, hneg, hpos⟩ := exists_affineMap_neg_pos a M hM
  let ε : ι → ℝ := fun i => if i ∈ M then -1 else 1
  have hε : ∀ β : ι → ℝ, (∀ i, 0 ≤ β i) → (∀ i ∈ M, β i * ε i ≤ 0) ∧ ∀ i ∉ M, 0 ≤ β i * ε i :=
    fun β hβ => ⟨fun i hi => by simpa [ε, hi] using hβ i, fun i hi => by simpa [ε, hi] using hβ i⟩
  have hfst : ∀ (F : Finset ι) (β : ι → ℝ), ∑ i ∈ F, β i • ε i • (a i, (1 : ℝ)) =
      (∑ i ∈ F, (β i * ε i) • a i, ∑ i ∈ F, β i * ε i) := by
    intro F β
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum, mul_smul]
    · simp [Prod.snd_sum]
  obtain ⟨c, β, z, hβ, hz, hsum, hcard⟩ := exists_proper_coloring_sum_eq (W := E × ℝ)
    (D := finrank ℝ E) hm (by simp) hι.ge (by
      rw [hι, add_mul, one_mul]
      exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _)
      (fun i => ε i • (a i, (1 : ℝ)))
      fun F β hβ h0 i hi => by
    rw [hfst F β] at h0
    have h1 := eq_zero_of_sum_eq_zero hneg hpos (hε β hβ).1 (hε β hβ).2 (congrArg Prod.snd h0)
      (congrArg Prod.fst h0) i hi
    refine (mul_eq_zero.1 h1).resolve_right ?_
    simp only [ε]
    split_ifs <;> norm_num
  simp only [hfst] at hsum
  exact ⟨c, fun i => β i * ε i, z.1, z.2, hcard, hz, fun j => congrArg Prod.snd (hsum j),
    fun j => congrArg Prod.fst (hsum j), (hε β hβ).1, (hε β hβ).2⟩

end Points

end TopComb.PlusMinus
