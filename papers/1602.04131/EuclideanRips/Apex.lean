module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Apexes of a triangle and a segment

Section 3 of arXiv:1602.04131. An apex of a configuration is a point of it at distance less than
`1` from all its points (Definition 3.3, `IsApex`). If a triangle and a segment with sides of
length less than `1` intersect, their five vertices have an apex: for every metric on a real
vector space for which the sets `{x | |xS| < |xT|}` are convex (Remark 3.4,
`proposition_3_2_of_convex`), in particular in every real inner product space (Proposition 3.2,
`proposition_3_2`; Proposition 3.1, `proposition_3_1`, is the case of two segments). Remark 3.5
(`remark_3_5`): the conclusion fails for the metric `|x₁ − x₂| + ‖y₁ − y₂‖₂` on `ℝ × ℝ²`.
-/

@[expose] public section

noncomputable section

open Set

namespace EuclideanRips

/-- Definition 3.3 of arXiv:1602.04131: `Z` is an apex of the configuration `S` if it belongs to
`S` and is at distance less than `1` from every point of `S`. -/
def IsApex {M : Type*} [PseudoMetricSpace M] (S : Set M) (Z : M) : Prop :=
  Z ∈ S ∧ ∀ W ∈ S, dist Z W < 1

section Metric

/-! The proof of Proposition 3.2 uses only the convexity of the sets `{x | |xS| < |xT|}`
(Remark 3.4), so this section works with any metric on a real vector space. -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [PseudoMetricSpace E]

/-- The claim in the proof of Proposition 3.2 of arXiv:1602.04131, for a vertex `A` of the
triangle: if every other vertex of the triangle is far from `P`, then `Q` is close to `A`. -/
private theorem claim (hconv : ∀ S T : E, S ≠ T → Convex ℝ {x | dist x S < dist x T})
    {A P Q : E} {T : Set E} (hAP : 0 < dist A P)
    (hT : ∀ W ∈ T, W = A ∨ (dist W A < 1 ∧ 1 ≤ dist P W))
    (hPQ : dist P Q < 1) (hmeet : (convexHull ℝ {P, Q} ∩ convexHull ℝ T).Nonempty) :
    dist Q A < 1 := by
  by_contra hQA'
  have hQA : 1 ≤ dist Q A := not_lt.1 hQA'
  have hPA : P ≠ A := by
    rintro rfl
    simp at hAP
  have hU : convexHull ℝ T ⊆ {x | dist x A < dist x P} := by
    refine convexHull_min ?_ (hconv A P hPA.symm)
    intro W hW
    rcases hT W hW with rfl | ⟨h1, h2⟩
    · simpa using hAP
    · show dist W A < dist W P
      rw [dist_comm W P]
      linarith
  have hV : convexHull ℝ {P, Q} ⊆ {x | dist x P < dist x A} := by
    refine convexHull_min ?_ (hconv P A hPA)
    intro W hW
    rcases hW with rfl | rfl
    · simpa [dist_comm] using hAP
    · show dist W P < dist W A
      rw [dist_comm W P]
      linarith
  obtain ⟨x, hx1, hx2⟩ := hmeet
  have h1 := hU hx2
  have h2 := hV hx1
  simp only [mem_ofPred_eq] at h1 h2
  linarith

omit [AddCommGroup E] [Module ℝ E] in
private theorem isApex_five {A B C P Q Z : E} (hZ : Z ∈ ({A, B, C, P, Q} : Set E))
    (hA : dist Z A < 1) (hB : dist Z B < 1) (hC : dist Z C < 1) (hP : dist Z P < 1)
    (hQ : dist Z Q < 1) : IsApex {A, B, C, P, Q} Z := by
  refine ⟨hZ, ?_⟩
  rintro W (rfl | rfl | rfl | rfl | rfl) <;> assumption

/-- The pigeonhole argument at the end of the proof of Proposition 3.2 of arXiv:1602.04131. -/
private theorem apex_logic {pa pb pc qa qb qc G : Prop} (k1 : ¬pb → ¬pc → qa)
    (k2 : ¬pa → ¬pc → qb) (k3 : ¬pa → ¬pb → qc) (l1 : ¬qb → ¬qc → pa) (l2 : ¬qa → ¬qc → pb)
    (l3 : ¬qa → ¬qb → pc) (hA : pa → qa → G) (hB : pb → qb → G) (hC : pc → qc → G)
    (hP : pa → pb → pc → G) (hQ : qa → qb → qc → G) : G := by
  by_contra hG
  by_cases a : pa <;> by_cases b : pb <;> by_cases c : pc <;> by_cases a' : qa <;>
    by_cases b' : qb <;> by_cases c' : qc <;> simp_all

/-- Proposition 3.2 of arXiv:1602.04131 under the hypothesis of Remark 3.4: for a metric on a real
vector space in which `{x | |xS| < |xT|}` is convex for all distinct `S`, `T`, if a triangle
`ABC` and a segment `PQ` with sides of length less than `1` intersect, then one of
`A, B, C, P, Q` is an apex of the configuration. -/
theorem proposition_3_2_of_convex
    (hconv : ∀ S T : E, S ≠ T → Convex ℝ {x | dist x S < dist x T})
    {A B C P Q : E} (hAB : dist A B < 1) (hBC : dist B C < 1) (hCA : dist C A < 1)
    (hPQ : dist P Q < 1) (hmeet : (convexHull ℝ {P, Q} ∩ convexHull ℝ {A, B, C}).Nonempty) :
    ∃ Z, IsApex {A, B, C, P, Q} Z := by
  have hQP : dist Q P < 1 := by rwa [dist_comm]
  have hmeet' : (convexHull ℝ {Q, P} ∩ convexHull ℝ {A, B, C}).Nonempty := by
    rwa [Set.pair_comm]
  -- the claim for each vertex of the triangle and each end of the segment
  have key : ∀ {X Y : E}, dist X Y < 1 → (convexHull ℝ {X, Y} ∩ convexHull ℝ {A, B, C}).Nonempty →
      ((1 ≤ dist X B → 1 ≤ dist X C → dist Y A < 1) ∧
        (1 ≤ dist X A → 1 ≤ dist X C → dist Y B < 1) ∧
        (1 ≤ dist X A → 1 ≤ dist X B → dist Y C < 1)) := by
    intro X Y hXY hm
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
    · refine claim hconv (A := A) (T := {A, B, C}) ?_ ?_ hXY hm
      · linarith [dist_triangle X A B, dist_comm X A]
      · rintro W (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨by rwa [dist_comm], h1⟩
        · exact Or.inr ⟨hCA, h2⟩
    · refine claim hconv (A := B) (T := {A, B, C}) ?_ ?_ hXY hm
      · linarith [dist_triangle X B A, dist_comm X B, dist_comm A B]
      · rintro W (rfl | rfl | rfl)
        · exact Or.inr ⟨hAB, h1⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨by rwa [dist_comm], h2⟩
    · refine claim hconv (A := C) (T := {A, B, C}) ?_ ?_ hXY hm
      · linarith [dist_triangle X C A, dist_comm X C]
      · rintro W (rfl | rfl | rfl)
        · exact Or.inr ⟨by rwa [dist_comm], h1⟩
        · exact Or.inr ⟨hBC, h2⟩
        · exact Or.inl rfl
  obtain ⟨kP1, kP2, kP3⟩ := key hPQ hmeet
  obtain ⟨kQ1, kQ2, kQ3⟩ := key hQP hmeet'
  have hAA : dist A A < 1 := by simp
  have hBB : dist B B < 1 := by simp
  have hCC : dist C C < 1 := by simp
  have hPP : dist P P < 1 := by simp
  have hQQ : dist Q Q < 1 := by simp
  have apA : dist P A < 1 → dist Q A < 1 → ∃ Z, IsApex {A, B, C, P, Q} Z := fun a a' =>
    ⟨A, isApex_five (by simp) hAA hAB (by rwa [dist_comm]) (by rwa [dist_comm])
      (by rwa [dist_comm])⟩
  have apB : dist P B < 1 → dist Q B < 1 → ∃ Z, IsApex {A, B, C, P, Q} Z := fun b b' =>
    ⟨B, isApex_five (by simp) (by rwa [dist_comm]) hBB hBC (by rwa [dist_comm])
      (by rwa [dist_comm])⟩
  have apC : dist P C < 1 → dist Q C < 1 → ∃ Z, IsApex {A, B, C, P, Q} Z := fun c c' =>
    ⟨C, isApex_five (by simp) hCA (by rwa [dist_comm]) hCC (by rwa [dist_comm])
      (by rwa [dist_comm])⟩
  have apP : dist P A < 1 → dist P B < 1 → dist P C < 1 → ∃ Z, IsApex {A, B, C, P, Q} Z :=
    fun a b c => ⟨P, isApex_five (by simp) a b c hPP hPQ⟩
  have apQ : dist Q A < 1 → dist Q B < 1 → dist Q C < 1 → ∃ Z, IsApex {A, B, C, P, Q} Z :=
    fun a b c => ⟨Q, isApex_five (by simp) a b c hQP hQQ⟩
  simp only [← not_lt] at kP1 kP2 kP3 kQ1 kQ2 kQ3
  exact apex_logic kP1 kP2 kP3 kQ1 kQ2 kQ3 apA apB apC apP apQ

end Metric

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Remark 3.4 of arXiv:1602.04131: in a real inner product space the points closer to `S` than
to `T` form an open half-space, a convex set. -/
theorem convex_dist_lt_dist (S T : E) : Convex ℝ {x | dist x S < dist x T} := by
  have h : {x | dist x S < dist x T} =
      {x | (2 : ℝ) * inner ℝ x (T - S) < ‖T‖ ^ 2 - ‖S‖ ^ 2} := by
    ext x
    simp only [mem_ofPred_eq, dist_eq_norm]
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real,
      inner_sub_right]
    constructor <;> intro h <;> linarith
  rw [h]
  refine convex_halfSpace_lt ⟨fun x y => ?_, fun c x => ?_⟩ _
  · simp only [inner_add_left]
    ring
  · simp only [inner_smul_left, smul_eq_mul, RCLike.conj_to_real]
    ring

/-- Proposition 3.2 of arXiv:1602.04131: if a triangle `ABC` and a segment `PQ` with sides of
length less than `1` intersect, then one of `A, B, C, P, Q` is at distance less than `1` from all
the others. Stated in every real inner product space, in particular in `ℝ³`. -/
theorem proposition_3_2 {A B C P Q : E} (hAB : dist A B < 1) (hBC : dist B C < 1)
    (hCA : dist C A < 1) (hPQ : dist P Q < 1)
    (hmeet : (convexHull ℝ {P, Q} ∩ convexHull ℝ {A, B, C}).Nonempty) :
    ∃ Z, IsApex {A, B, C, P, Q} Z :=
  proposition_3_2_of_convex (fun S T _ => convex_dist_lt_dist S T) hAB hBC hCA hPQ hmeet

/-- Proposition 3.1 of arXiv:1602.04131 (Chambers, de Silva, Erickson and Ghrist, cited): if two
segments `AB` and `PQ` of length less than `1` intersect, then one of `A, B, P, Q` is at distance
less than `1` from all the others. Stated in every real inner product space, in particular in
`ℝ²`; it is the case `C = B` of Proposition 3.2. -/
theorem proposition_3_1 {A B P Q : E} (hAB : dist A B < 1) (hPQ : dist P Q < 1)
    (hmeet : (convexHull ℝ {A, B} ∩ convexHull ℝ {P, Q}).Nonempty) :
    ∃ Z, IsApex {A, B, P, Q} Z := by
  have hset : ({A, B, B, P, Q} : Set E) = {A, B, P, Q} := by
    rw [Set.insert_idem]
  have hpair : ({A, B, B} : Set E) = {A, B} := by
    rw [Set.pair_eq_singleton]
  have h := proposition_3_2 (C := B) hAB (by simp) (by rwa [dist_comm]) hPQ
    (by rwa [hpair, Set.inter_comm])
  rwa [hset] at h

end Inner

section Remark35

/-- The space `ℝ × ℝ²` with the metric `|x₁ − x₂| + ‖y₁ − y₂‖₂` of Remark 3.5. -/
abbrev L1Space : Type := WithLp 1 (ℝ × EuclideanSpace ℝ (Fin 2))

private theorem dist_L1 (x x' : ℝ) (y y' : EuclideanSpace ℝ (Fin 2)) :
    dist (WithLp.toLp 1 (x, y) : L1Space) (WithLp.toLp 1 (x', y')) = |x - x'| + dist y y' := by
  rw [WithLp.prod_dist_eq_add (by norm_num)]
  simp [Real.dist_eq]

private theorem dist_vec (a b c d : ℝ) :
    dist (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- Remark 3.5 of arXiv:1602.04131: Proposition 3.2 fails for the metric
`|x₁ − x₂| + ‖y₁ − y₂‖₂` on `ℝ × ℝ²`. An equilateral triangle `ABC` of side `19/20` in the plane
`x = 0` and an orthogonal segment `PQ` of length `19/20` with the same barycenter satisfy the
hypotheses, all distances between `{A, B, C}` and `{P, Q}` exceed `1`, and there is no apex. -/
theorem remark_3_5 : ∃ A B C P Q : L1Space,
    dist A B < 1 ∧ dist B C < 1 ∧ dist C A < 1 ∧ dist P Q < 1 ∧
      (convexHull ℝ {P, Q} ∩ convexHull ℝ {A, B, C}).Nonempty ∧
      (∀ X ∈ ({A, B, C} : Set L1Space), ∀ Y ∈ ({P, Q} : Set L1Space), 1 < dist X Y) ∧
      ¬ ∃ Z, IsApex {A, B, C, P, Q} Z := by
  set h : ℝ := 19 / 40
  set ρ : ℝ := √(1083 / 3600)
  have hρ : ρ ^ 2 = 1083 / 3600 := Real.sq_sqrt (by norm_num)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  let A : L1Space := WithLp.toLp 1 (0, !₂[ρ, 0])
  let B : L1Space := WithLp.toLp 1 (0, !₂[-ρ / 2, h])
  let C : L1Space := WithLp.toLp 1 (0, !₂[-ρ / 2, -h])
  let P : L1Space := WithLp.toLp 1 (h, !₂[0, 0])
  let Q : L1Space := WithLp.toLp 1 (-h, !₂[0, 0])
  have hlt : ∀ u : ℝ, u < 1 → √u < 1 := fun u hu => by
    rw [Real.sqrt_lt' one_pos]
    linarith
  have hgt : ∀ u : ℝ, (21 / 40) ^ 2 < u → 21 / 40 < √u := fun u hu =>
    (Real.lt_sqrt (by norm_num)).2 hu
  have hAB : dist A B < 1 := by
    simp only [A, B, dist_L1, dist_vec, sub_self, abs_zero, zero_add]
    exact hlt _ (by nlinarith)
  have hBC : dist B C < 1 := by
    simp only [B, C, dist_L1, dist_vec, sub_self, abs_zero, zero_add]
    exact hlt _ (by norm_num [h])
  have hCA : dist C A < 1 := by
    simp only [C, A, dist_L1, dist_vec, sub_self, abs_zero, zero_add]
    exact hlt _ (by nlinarith)
  have hPQ : dist P Q < 1 := by
    simp only [P, Q, dist_L1, dist_vec, sub_self]
    norm_num [h]
  have hcross : ∀ X ∈ ({A, B, C} : Set L1Space), ∀ Y ∈ ({P, Q} : Set L1Space), 1 < dist X Y := by
    rintro X (rfl | rfl | rfl) Y (rfl | rfl)
    all_goals
      simp only [A, B, C, P, Q, dist_L1, dist_vec]
      have : 21 / 40 < √((ρ - 0) ^ 2 + (0 - 0) ^ 2) := hgt _ (by nlinarith)
      have : 21 / 40 < √((-ρ / 2 - 0) ^ 2 + (h - 0) ^ 2) := hgt _ (by nlinarith)
      have : 21 / 40 < √((-ρ / 2 - 0) ^ 2 + (-h - 0) ^ 2) := hgt _ (by nlinarith)
      norm_num [h, abs_of_pos] at *
      linarith
  let O : L1Space := WithLp.toLp 1 (0, !₂[0, 0])
  have hO1 : O ∈ convexHull ℝ {P, Q} := by
    rw [convexHull_pair]
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    apply WithLp.ofLp_injective
    ext i
    · simp [P, Q, O]
    · fin_cases i <;> simp [P, Q, O]
  have hO2 : O ∈ convexHull ℝ {A, B, C} := by
    have hB : B ∈ convexHull ℝ {A, B, C} := subset_convexHull ℝ _ (by simp)
    have hC : C ∈ convexHull ℝ {A, B, C} := subset_convexHull ℝ _ (by simp)
    have hA : A ∈ convexHull ℝ {A, B, C} := subset_convexHull ℝ _ (by simp)
    have hm := convex_convexHull ℝ _ hB hC (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num)
    have h3 := convex_convexHull ℝ _ hA hm (a := 1 / 3) (b := 2 / 3) (by norm_num) (by norm_num)
      (by norm_num)
    convert h3 using 1
    apply WithLp.ofLp_injective
    ext i
    · simp [A, B, C, O]
    · fin_cases i
      · simp [A, B, C, O]
        ring
      · simp [A, B, C, O]
  refine ⟨A, B, C, P, Q, hAB, hBC, hCA, hPQ, ⟨O, hO1, hO2⟩, hcross, ?_⟩
  rintro ⟨Z, hZ, hZW⟩
  rcases hZ with rfl | rfl | rfl | rfl | rfl
  · exact (hcross A (by simp) P (by simp)).not_gt (hZW P (by simp))
  · exact (hcross B (by simp) P (by simp)).not_gt (hZW P (by simp))
  · exact (hcross C (by simp) P (by simp)).not_gt (hZW P (by simp))
  · exact (hcross A (by simp) P (by simp)).not_gt (by rw [dist_comm]; exact hZW A (by simp))
  · exact (hcross A (by simp) Q (by simp)).not_gt (by rw [dist_comm]; exact hZW A (by simp))

end Remark35

end EuclideanRips
