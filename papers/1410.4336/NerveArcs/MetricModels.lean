module

public import NerveArcs.Models
public import TopComb.Circle.Arcs

/-!
# Closed metric models on the circle

Equations (2) and (3) of arXiv:1410.4336 use the quotient metric on `ℝ/ℤ` and closed
balls. The definitions here keep the vertices indexed, so the equally spaced point
family identifies the metric models with complexes on `Fin n`, including radius zero.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex
open TopComb.Nerve TopComb.Nerve.Circular
open scoped Fin.CommRing Fin.NatCast

namespace NerveArcs

/-- The closed Čech complex of an indexed family, using balls in the ambient metric space. -/
def closedCechComplex {ι X : Type*} [PseudoMetricSpace X]
    (p : ι → X) (r : ℝ) (hr : 0 ≤ r) : AbstractSimplicialComplex ι :=
  nerve (fun i => Metric.closedBall (p i) r) fun i =>
    ⟨p i, Metric.mem_closedBall_self hr⟩

/-- The closed Vietoris–Rips complex of an indexed family; its distance condition is `≤ r`. -/
def closedRipsComplex {ι X : Type*} [PseudoMetricSpace X]
    (p : ι → X) (r : ℝ) (hr : 0 ≤ r) : AbstractSimplicialComplex ι where
  faces := {σ | σ.Nonempty ∧ ∀ i ∈ σ, ∀ j ∈ σ, dist (p i) (p j) ≤ r}
  isRelLowerSet_faces := fun {_} ⟨hne, hσ⟩ =>
    ⟨hne, fun _ hτσ hτ => ⟨hτ, fun i hi j hj => hσ i (hτσ hi) j (hτσ hj)⟩⟩
  singleton_mem i := by simpa using hr

/-- The equally spaced points `i/n` in the circle of circumference one. -/
def evenPoint (n : ℕ) [NeZero n] : Fin n →+ UnitAddCircle :=
  (ZMod.toAddCircle (N := n)).comp (ZMod.finEquiv n).toAddMonoidHom

theorem evenPoint_apply {n : ℕ} [NeZero n] (i : Fin n) :
    evenPoint n i = ((i.val / n : ℝ) : UnitAddCircle) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact ZMod.toAddCircle_apply (N := n + 1) i

theorem evenPoint_injective (n : ℕ) [NeZero n] : Function.Injective (evenPoint n) :=
  (ZMod.toAddCircle_injective n).comp (ZMod.finEquiv n).injective

private theorem real_n_pos (n : ℕ) [NeZero n] : (0 : ℝ) < n :=
  Nat.cast_pos.mpr (NeZero.pos n)

/-- Circle distance between two evenly spaced points, measured in steps around the cycle. -/
theorem dist_evenPoint {n : ℕ} [NeZero n] (i j : Fin n) :
    dist (evenPoint n i) (evenPoint n j) =
      (min (i - j).val (n - (i - j).val) : ℕ) / (n : ℝ) := by
  rw [dist_eq_norm, ← map_sub, evenPoint_apply]
  simpa [Nat.mod_eq_of_lt (i - j).isLt] using
    (AddCircle.norm_div_natCast (p := (1 : ℝ)) (m := (i - j).val) (n := n))

theorem dist_evenPoint_le {n k : ℕ} [NeZero n] (i j : Fin n) :
    dist (evenPoint n i) (evenPoint n j) ≤ (k : ℝ) / n ↔
      (j - i).val ≤ k ∨ (i - j).val ≤ k := by
  rw [dist_evenPoint, div_le_div_iff_of_pos_right (real_n_pos n), Nat.cast_le,
    min_le_iff]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · have hv : i - j ≠ 0 := sub_ne_zero.mpr hij
    have he : (j - i).val = n - (i - j).val := by
      rw [show j - i = -(i - j) by abel, Fin.val_neg]
      simp [hv]
    rw [← he, or_comm]

/-- Equation (3) of arXiv:1410.4336, the closed metric Vietoris–Rips identification. -/
theorem equation_3_rips (n k : ℕ) [NeZero n] :
    closedRipsComplex (evenPoint n) ((k : ℝ) / n) (by positivity) = cliqueComplex n k := by
  apply AbstractSimplicialComplex.ext
  ext σ
  change (σ.Nonempty ∧ ∀ i ∈ σ, ∀ j ∈ σ,
    dist (evenPoint n i) (evenPoint n j) ≤ (k : ℝ) / n) ↔ σ ∈ cliquePre n k
  simp only [mem_cliqueComplex, dist_evenPoint_le]

/-- The simplex regime after Equation (3) of arXiv:1410.4336. -/
theorem cliqueModel_simplex {n k : ℕ} [NeZero n] (h : n / 2 ≤ k) :
    cliquePre n k = simplex Finset.univ := by
  apply SetLike.ext
  intro σ
  rw [mem_cliqueComplex, mem_simplex]
  simp only [Finset.subset_univ, and_true]
  refine ⟨And.left, fun hσ => ⟨hσ, fun i _ j _ => ?_⟩⟩
  rw [val_sub_eq, val_sub_eq]
  split_ifs <;> omega

/-- The first inclusion of Remark 8.6 of arXiv:1410.4336. -/
theorem nerveModel_le_cliqueModel (n k : ℕ) [NeZero n] :
    nervePre n k ≤ cliquePre n k := by
  intro σ hσ
  change σ ∈ nervePre n k at hσ
  change σ ∈ cliquePre n k
  rw [nervePre_eq, mem_generated] at hσ
  obtain ⟨hne, _, ⟨a, rfl⟩, hσ⟩ := hσ
  refine mem_cliqueComplex.mpr ⟨hne, fun i hi j hj => ?_⟩
  have hi' := mem_cyclicInterval_iff_val_sub.mp (hσ hi)
  have hj' := mem_cyclicInterval_iff_val_sub.mp (hσ hj)
  rcases le_total (i - a).val (j - a).val with h | h
  · left
    rw [show j - i = (j - a) - (i - a) by abel, Fin.sub_val_of_le h]
    omega
  · right
    rw [show i - j = (i - a) - (j - a) by abel, Fin.sub_val_of_le h]
    omega

/-- The second inclusion of Remark 8.6 of arXiv:1410.4336. -/
theorem cliqueModel_le_nerveModel (n k : ℕ) [NeZero n] :
    cliquePre n k ≤ nervePre n (2 * k) := by
  intro σ hσ
  change σ ∈ cliquePre n k at hσ
  change σ ∈ nervePre n (2 * k)
  obtain ⟨hne, hcl⟩ := mem_cliqueComplex.mp hσ
  by_cases hk : k < n
  · obtain ⟨t, ht⟩ := hne
    rw [nervePre_eq, mem_generated]
    refine ⟨⟨t, ht⟩, _, ⟨t - (k : Fin n), rfl⟩, fun x hx => ?_⟩
    rw [mem_cyclicInterval_iff_val_sub]
    have hv : (k : Fin n).val = k := by rw [Fin.val_natCast, Nat.mod_eq_of_lt hk]
    rcases hcl t ht x hx with h | h
    · rw [show x - (t - (k : Fin n)) = (x - t) + (k : Fin n) by abel,
        Fin.val_add, hv]
      exact (Nat.mod_le _ _).trans (by omega)
    · rw [show x - (t - (k : Fin n)) = (k : Fin n) - (t - x) by abel,
        Fin.sub_val_of_le (by simpa only [Fin.le_def, hv] using h), hv]
      omega
  · rw [nervePre_eq_simplex (by omega), mem_simplex]
    exact ⟨hne, Finset.subset_univ _⟩

/-- Remark 8.6 of arXiv:1410.4336: `N(n,k) ≤ N̄(n,k) ≤ N(n,2k)`. -/
theorem remark_8_6 (n k : ℕ) [NeZero n] :
    nervePre n k ≤ cliquePre n k ∧ cliquePre n k ≤ nervePre n (2 * k) :=
  ⟨nerveModel_le_cliqueModel n k, cliqueModel_le_nerveModel n k⟩

/-- Closed balls in `ℝ/ℤ` are images of real closed intervals, including radius zero. -/
theorem closedBall_eq_image_Icc (c r : ℝ) :
    Metric.closedBall (c : UnitAddCircle) r =
      (fun t : ℝ => (t : UnitAddCircle)) '' Set.Icc (c - r) (c + r) := by
  ext y
  constructor
  · intro hy
    obtain ⟨a, ha, hdist⟩ := TopComb.AddCircle.exists_coe_eq_sub y (c : UnitAddCircle)
    have habs : |a| ≤ r := hdist.trans_le hy
    refine ⟨c + a, ⟨?_, ?_⟩, ?_⟩
    · linarith [(abs_le.mp habs).1]
    · linarith [(abs_le.mp habs).2]
    · dsimp only
      rw [AddCircle.coe_add, ha, add_sub_cancel]
  · rintro ⟨t, ht, rfl⟩
    change dist (t : UnitAddCircle) (c : UnitAddCircle) ≤ r
    rw [TopComb.AddCircle.dist_coe_coe]
    refine (TopComb.AddCircle.norm_coe_le_abs _).trans ?_
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]

/-- The evenly spaced closed arc `[i/n,(i+k)/n]` in Equations (2) and (3). -/
def evenArc (n k : ℕ) [NeZero n] (i : Fin n) : Set UnitAddCircle :=
  (fun t : ℝ => (t : UnitAddCircle)) ''
    Set.Icc ((i.val : ℝ) / n) (((i.val : ℝ) + k) / n)

theorem evenArc_eq_closedBall {n k : ℕ} [NeZero n] (i : Fin n) :
    evenArc n k i = Metric.closedBall
      (evenPoint n i + ((k / (2 * n) : ℝ) : UnitAddCircle)) (k / (2 * n) : ℝ) := by
  rw [evenArc, evenPoint_apply, ← AddCircle.coe_add, closedBall_eq_image_Icc,
    add_sub_cancel_right]
  congr 2
  ring

theorem evenArc_nonempty {n k : ℕ} [NeZero n] (i : Fin n) :
    (evenArc n k i).Nonempty := by
  rw [evenArc_eq_closedBall]
  exact ⟨_, Metric.mem_closedBall_self (by positivity)⟩

/-- A uniform rotation identifies the arc nerve with the closed-ball nerve in Equation (2). -/
theorem nerve_evenArc_eq_closedCech (n k : ℕ) [NeZero n] :
    nerve (evenArc n k) evenArc_nonempty =
      closedCechComplex (evenPoint n) (k / (2 * n) : ℝ) (by positivity) := by
  apply AbstractSimplicialComplex.ext
  ext σ
  change (σ.Nonempty ∧ (⋂ i ∈ σ, evenArc n k i).Nonempty) ↔
    σ.Nonempty ∧ (⋂ i ∈ σ, Metric.closedBall (evenPoint n i) (k / (2 * n) : ℝ)).Nonempty
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    refine ⟨y - ((k / (2 * n) : ℝ) : UnitAddCircle), Set.mem_iInter₂.mpr fun i hi => ?_⟩
    have h := Set.mem_iInter₂.mp hy i hi
    rw [evenArc_eq_closedBall] at h
    rw [Metric.mem_closedBall, dist_eq_norm] at h ⊢
    convert h using 1
    congr 1
    abel
  · rintro ⟨y, hy⟩
    refine ⟨y + ((k / (2 * n) : ℝ) : UnitAddCircle), Set.mem_iInter₂.mpr fun i hi => ?_⟩
    rw [evenArc_eq_closedBall]
    have h := Set.mem_iInter₂.mp hy i hi
    rw [Metric.mem_closedBall, dist_eq_norm] at h ⊢
    convert h using 1
    congr 1
    abel

/-- Equation (2) of arXiv:1410.4336: the closed Čech complex at radius `k/(2n)`
on `n` equally spaced points is `N(n,k)`. -/
theorem equation_2_cech {n k : ℕ} [NeZero n] (hk : k < n) :
    closedCechComplex (evenPoint n) (k / (2 * n) : ℝ) (by positivity) = nerveComplex n k := by
  apply AbstractSimplicialComplex.ext
  ext σ
  change (σ.Nonempty ∧
    (⋂ i ∈ σ, Metric.closedBall (evenPoint n i) (k / (2 * n) : ℝ)).Nonempty) ↔
    σ ∈ nervePre n k
  rw [nervePre_eq, mem_generated]
  have hn := real_n_pos n
  have hkn : (k : ℝ) / n < 1 := (div_lt_one hn).mpr (by exact_mod_cast hk)
  have htwo : 2 * (k / (2 * n) : ℝ) = (k : ℝ) / n := by ring
  constructor
  · rintro ⟨hne, y, hy⟩
    choose a ha using fun i : Fin n => TopComb.AddCircle.exists_coe_eq_sub (evenPoint n i) y
    obtain ⟨t, ht, hmin⟩ := σ.exists_min_image a hne
    have habs (i : Fin n) (hi : i ∈ σ) : |a i| ≤ (k / (2 * n) : ℝ) := by
      rw [(ha i).2, dist_comm]
      exact Set.mem_iInter₂.mp hy i hi
    refine ⟨hne, _, ⟨t, rfl⟩, fun i hi => ?_⟩
    have hdiff₀ : 0 ≤ a i - a t := sub_nonneg.mpr (hmin i hi)
    have hdiff : a i - a t ≤ (k : ℝ) / n := by
      have h₁ := (abs_le.mp (habs i hi)).2
      have h₂ := (abs_le.mp (habs t ht)).1
      linarith [htwo]
    have hval : ((i - t).val : ℝ) / n < 1 :=
      (div_lt_one hn).mpr (by exact_mod_cast (i - t).isLt)
    have he : a i - a t = ((i - t).val : ℝ) / n := by
      apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ))
        (a := 0) ⟨hdiff₀, by simpa using hdiff.trans_lt hkn⟩
        ⟨by positivity, by simpa using hval⟩).mp
      rw [AddCircle.coe_sub, (ha i).1, (ha t).1, ← evenPoint_apply, map_sub]
      abel
    rw [mem_cyclicInterval_iff_val_sub]
    rw [he, div_le_div_iff_of_pos_right hn] at hdiff
    exact_mod_cast hdiff
  · rintro ⟨hne, _, ⟨a, rfl⟩, hσ⟩
    refine ⟨hne, evenPoint n a + ((k / (2 * n) : ℝ) : UnitAddCircle),
      Set.mem_iInter₂.mpr fun i hi => ?_⟩
    have hi' := mem_cyclicInterval_iff_val_sub.mp (hσ hi)
    have hv : ((i - a).val : ℝ) / n ≤ (k : ℝ) / n :=
      (div_le_div_iff_of_pos_right hn).mpr (by exact_mod_cast hi')
    have hpoint : evenPoint n i = evenPoint n a +
        ((((i - a).val : ℝ) / (n : ℝ)) : UnitAddCircle) := by
      rw [← evenPoint_apply, map_sub]
      abel
    rw [Metric.mem_closedBall, dist_eq_norm]
    rw [hpoint, show evenPoint n a + ((k / (2 * n) : ℝ) : UnitAddCircle) -
        (evenPoint n a + ((((i - a).val : ℝ) / (n : ℝ)) : UnitAddCircle)) =
        ((k / (2 * n) - (i - a).val / n : ℝ) : UnitAddCircle) by
      rw [AddCircle.coe_sub]
      abel]
    refine (TopComb.AddCircle.norm_coe_le_abs _).trans ?_
    rw [abs_le]
    constructor
    · linarith [htwo]
    · have hnonneg : (0 : ℝ) ≤ (i - a).val / n := by positivity
      linarith

/-- Equation (2) of arXiv:1410.4336, the equally spaced arc nerve identification. -/
theorem equation_2_arcs {n k : ℕ} [NeZero n] (hk : k < n) :
    nerve (evenArc n k) evenArc_nonempty = nerveComplex n k := by
  rw [nerve_evenArc_eq_closedCech, equation_2_cech hk]

/-- The graph of the standard nerve is the distance power of the cycle. -/
theorem nerveModel_oneSkeleton (n k : ℕ) [NeZero n] :
    (nerveComplex n k).oneSkeleton = cyclePower n k := by
  ext i j
  rw [AbstractSimplicialComplex.oneSkeleton_adj, cyclePower_adj_iff]
  rfl

/-- Equation (3) of arXiv:1410.4336, the equally spaced arc clique identification. -/
theorem equation_3_arcs {n k : ℕ} [NeZero n] (hk : k < n) :
    (nerve (evenArc n k) evenArc_nonempty).flagClosure = cliqueComplex n k := by
  rw [AbstractSimplicialComplex.flagClosure_def, equation_2_arcs hk, nerveModel_oneSkeleton]
  rfl

end NerveArcs
