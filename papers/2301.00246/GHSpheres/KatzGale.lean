module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The order of five lines in general position

A dependence of five vectors in three dimensions can be chosen to vanish at
any given index. Take two such dependences with distinct vanishing indices.
After changing signs so that a generic combination has positive coordinates,
the ratios of the coordinates of the two dependences give a linear order.
Deleting one index gives a dependence which changes sign exactly at that index.
-/

noncomputable section
namespace GHSpheres.Katz

open Finset

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable (v : Fin 5 → E)

/-- A dependence with a prescribed zero coordinate. -/
private theorem relation_away (i : Fin 5) :
    ∃ f : Fin 5 → ℝ, ∑ j, f j • v j = 0 ∧ f ≠ 0 ∧ f i = 0 := by
  let u : Fin 5 → E × ℝ := fun j => (v j, if j = i then 1 else 0)
  have hu : ¬ LinearIndependent ℝ u := by
    intro h
    have e := h.fintype_card_le_finrank
    norm_num [Module.finrank_prod, finrank_euclideanSpace] at e
  obtain ⟨f, h, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hu
  refine ⟨f, ?_, fun he => hj (congrFun he j), ?_⟩
  · simpa [Prod.fst_sum, u] using congrArg Prod.fst h
  · simpa [Prod.snd_sum, u] using congrArg Prod.snd h

variable (h : ∀ w : Fin 5 → ℝ, ∑ j, w j • v j = 0 → w ≠ 0 →
  ∀ i j, w i = 0 → w j = 0 → i = j)

include h in
private theorem ordered_relations :
    ∃ (u r : Fin 5 → ℝ), (∀ i, u i ≠ 0) ∧ Function.Injective r ∧
      ∀ x, ∑ j, ((r j - x) * u j) • v j = 0 := by
  obtain ⟨f, hf, hnf, hf₀⟩ := relation_away v 0
  obtain ⟨g, hg, hng, hg₁⟩ := relation_away v 1
  obtain ⟨t, ht⟩ := (univ.image fun i => f i / g i).exists_notMem
  let u := fun i => f i - t * g i
  have hu (i : Fin 5) : u i ≠ 0 := by
    intro he
    have e := sub_eq_zero.mp he
    by_cases hi : g i = 0
    · have hfi : f i = 0 := by rw [e, hi, mul_zero]
      have h01 := (h f hf hnf 0 i hf₀ hfi).trans (h g hg hng i 1 hi hg₁)
      exact absurd h01 (by decide)
    exact ht (mem_image.mpr ⟨i, mem_univ _, (div_eq_iff hi).mpr e⟩)
  have hsum : ∑ j, u j • v j = 0 := by
    simp only [u, sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hg, hf, smul_zero, sub_zero]
  let r := fun i => g i / u i
  have hz (x : ℝ) : ∑ j, ((r j - x) * u j) • v j = 0 := by
    simp only [r, sub_mul, div_mul_cancel₀ _ (hu _), sub_smul, mul_smul, sum_sub_distrib,
      ← smul_sum, hsum, hg, smul_zero, sub_zero]
  refine ⟨u, r, hu, ?_, hz⟩
  intro i j hij
  refine h (fun k => (r k - r i) * u k) (hz _) ?_ i j (by simp) (by simp [hij])
  intro he
  have hi : r i = 0 := by
    have h₁ : (r 1 - r i) * u 1 = 0 := congrFun he 1
    have hr₁ : r 1 = 0 := by simp [r, hg₁]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right (hu 1))).symm.trans hr₁
  apply hng
  funext k
  have hk : (r k - r i) * u k = 0 := congrFun he k
  rwa [hi, sub_zero, show r k = g k / u k from rfl, div_mul_cancel₀ _ (hu k)] at hk

include h in
/-- Signed Gale order for five vectors in general position in three dimensions.
Each of the five possible omissions gives positive weights on the two sides of
the omitted position, with the same weighted sum of the reoriented vectors. -/
theorem gale_sort :
    ∃ (e : Equiv.Perm (Fin 5)) (b : Fin 5 → E),
      (∀ i, b i = v (e i) ∨ b i = -v (e i)) ∧
      ∀ i : Fin 5, ∃ w : Fin 5 → ℝ, (∀ j, 0 < w j) ∧
        ∑ j, (if i < j then w j • b j else if j < i then -(w j • b j) else 0) = 0 := by
  obtain ⟨u, r, hu, hr, hz⟩ := ordered_relations v h
  let e := Tuple.sort r
  have hs : StrictMono (r ∘ e) :=
    (Tuple.monotone_sort r).strictMono_of_injective (hr.comp e.injective)
  let b := fun j => if 0 < u (e j) then v (e j) else -v (e j)
  have hb (j) : |u (e j)| • b j = u (e j) • v (e j) := by
    dsimp only [b]
    split
    · rename_i he
      rw [abs_of_pos he]
    · rename_i he
      rw [abs_of_nonpos (le_of_not_gt he), neg_smul, smul_neg, neg_neg]
  refine ⟨e, b, fun i => ?_, fun i => ?_⟩
  · unfold b
    split <;> simp
  let w := fun j => if j = i then 1 else |r (e j) - r (e i)| * |u (e j)|
  refine ⟨w, fun j => ?_, ?_⟩
  · dsimp only [w]
    split
    · exact zero_lt_one
    · rename_i hji
      exact mul_pos (abs_pos.mpr (sub_ne_zero.mpr (fun h => hji (hs.injective h))))
        (abs_pos.mpr (hu _))
  refine Eq.trans ?_ ((Equiv.sum_comp e (fun j => ((r j - r (e i)) * u j) • v j)).trans (hz _))
  refine sum_congr rfl fun j _ => ?_
  dsimp only [w]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hr : r (e i) < r (e j) := hs hlt
    rw [ite_eq_left hlt, ite_eq_right hlt.ne', abs_of_pos (sub_pos.mpr hr),
      mul_smul, hb, mul_smul]
  · simp
  · have hr : r (e j) < r (e i) := hs hgt
    rw [ite_eq_right hgt.not_gt, ite_eq_left hgt, ite_eq_right hgt.ne,
      abs_of_neg (sub_neg.mpr hr), mul_smul, hb, neg_smul, neg_neg, mul_smul]

/-- Under the angle bound, no three of the vectors support a nonzero dependence. -/
theorem relation_unique_zero (hu : ∀ i, ‖v i‖ = 1)
    (hp : ∀ i j, i ≠ j → |inner ℝ (v i) (v j)| < 1 / Real.sqrt 5)
    (w : Fin 5 → ℝ) (hz : ∑ j, w j • v j = 0) (hn : w ≠ 0)
    (i j : Fin 5) (hi : w i = 0) (hj : w j = 0) : i = j := by
  by_contra hne
  obtain ⟨k, _, hm⟩ := exists_max_image univ (fun l => |w l|) univ_nonempty
  have hk : 0 < |w k| := by
    by_contra! hc
    apply hn
    funext l
    exact abs_eq_zero.mp (le_antisymm ((hm l (mem_univ _)).trans hc) (abs_nonneg _))
  have hj' : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm hne, mem_univ _⟩
  have hk' : k ∈ (univ.erase i).erase j := mem_erase.mpr
    ⟨fun e => abs_pos.mp hk (e.symm ▸ hj),
      mem_erase.mpr ⟨fun e => abs_pos.mp hk (e.symm ▸ hi), mem_univ _⟩⟩
  let T := ((univ.erase i).erase j).erase k
  have ht : T.card = 2 := by
    unfold T
    rw [card_erase_of_mem hk', card_erase_of_mem hj',
      card_erase_of_mem (mem_univ i)]
    decide
  have he := congrArg (fun x : E => inner ℝ (v k) x) hz
  simp only [inner_sum, real_inner_smul_right, inner_zero_right] at he
  rw [← add_sum_erase _ _ (mem_univ i), hi, zero_mul, zero_add,
    ← add_sum_erase _ _ hj', hj, zero_mul, zero_add, ← add_sum_erase _ _ hk',
    real_inner_self_eq_norm_sq, hu k, one_pow, mul_one] at he
  have hb : 1 / Real.sqrt 5 < 1 / 2 := by
    have hs : (1 / Real.sqrt 5) ^ 2 = 1 / 5 :=
      by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    nlinarith
  refine (lt_irrefl |w k|) ?_
  calc
    |w k| = |∑ l ∈ T, w l * inner ℝ (v k) (v l)| := by
      exact (congrArg abs (eq_neg_of_add_eq_zero_left he)).trans (abs_neg _)
    _ ≤ ∑ l ∈ T, |w l * inner ℝ (v k) (v l)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ T, |w k| * (1 / Real.sqrt 5) := by
      apply sum_le_sum
      intro l hl
      rw [abs_mul]
      exact mul_le_mul (hm l (mem_univ _)) (hp k l (mem_erase.mp hl).1.symm).le
        (abs_nonneg _) hk.le
    _ < |w k| := by
      rw [sum_const, ht, two_smul]
      linarith only [mul_lt_mul_of_pos_left hb hk]

end GHSpheres.Katz
