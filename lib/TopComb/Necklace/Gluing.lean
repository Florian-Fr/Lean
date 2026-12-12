module

public import TopComb.Necklace.Clamp
public import TopComb.Necklace.Refinement

/-!
# Multiplication of necklace splittings

The composite step in Theorem 2.2 of arXiv:1806.02484. Clamped cumulative increments allow a
splitting into `a` classes to be refined into `a * b` classes with the prescribed cut bound.
-/

@[expose] public section

noncomputable section
open Set Finset
namespace TopComb.Necklace

set_option maxHeartbeats 1000000 in
/-- The composite step in Theorem 2.2 of arXiv:1806.02484. Clamped cumulative increments
allow both partitions to be refined on the unit interval. -/
theorem Splits.mul {a b : ℕ} (ha0 : 1 ≤ a) (hb0 : 1 ≤ b)
    (ha : Splits a) (hb : Splits b) : Splits (a * b) := by
  classical
  intro m f hf
  obtain ⟨t, ht, T, hT⟩ := ha m f hf
  let G (i : Fin a) (k : Fin m) := classPrimitive (f k) t T i
  have hG (i : Fin a) (k : Fin m) : ContinuousOn (G i k) (Icc 0 1) :=
    (continuous_classPrimitive ht (hf k) T i).continuousOn
  have hs (i : Fin a) := hb m (G i) (hG i)
  choose s hs Q hQ using hs
  let counts : Option (Fin a) → ℕ
    | none => (a - 1) * m
    | some _ => (b - 1) * m
  let cuts (z : Option (Fin a)) : Fin (counts z + 2) → ℝ :=
    match z with
    | none => t
    | some i => s i
  have hcuts (z : Option (Fin a)) : IsCutSeq (cuts z) := by
    cases z with
    | none => exact ht
    | some i => exact hs i
  obtain ⟨N, hN, u, hu, hsu, hc⟩ := exists_common_refinement counts cuts hcuts
  have hab0 : 1 ≤ a * b := Nat.mul_pos (by omega) (by omega)
  have hbudget : N ≤ (a * b - 1) * m := by
    have hN' : N ≤ (a - 1) * m + a * ((b - 1) * m) := by
      simpa [counts, Fintype.sum_option, Finset.sum_const, nsmul_eq_mul] using hN
    have hcoef : (a - 1) + a * (b - 1) = a * b - 1 := by
      have ha' := Nat.sub_add_cancel ha0
      have hab' := Nat.sub_add_cancel hab0
      have hm := congrArg (fun q : ℕ ↦ a * q) (Nat.sub_add_cancel hb0)
      simp only [Nat.mul_add, Nat.mul_one] at hm
      omega
    have heq : (a - 1) * m + a * ((b - 1) * m) = (a * b - 1) * m := by
      rw [← hcoef]
      ring
    exact hN'.trans_eq heq
  let J (e : Fin (N + 1)) : Fin ((a - 1) * m + 1) := (hc none e).choose
  let K (i : Fin a) (e : Fin (N + 1)) : Fin ((b - 1) * m + 1) :=
    (hc (some i) e).choose
  have hJ (e : Fin (N + 1)) :
      t (J e).castSucc ≤ u e.castSucc ∧ u e.succ ≤ t (J e).succ :=
    (hc none e).choose_spec
  have hK (i : Fin a) (e : Fin (N + 1)) :
      s i (K i e).castSucc ≤ u e.castSucc ∧ u e.succ ≤ s i (K i e).succ :=
    (hc (some i) e).choose_spec
  let U (e : Fin (N + 1)) : Fin (a * b) :=
    finProdFinEquiv (T (J e), Q (T (J e)) (K (T (J e)) e))
  have hlabel (e : Fin (N + 1)) (i : Fin a) (l : Fin b) :
      U e = finProdFinEquiv (i, l) ↔ T (J e) = i ∧ Q i (K i e) = l := by
    simp only [U, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨h, by simpa [h] using h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨h, by simpa [h] using h'⟩
  have hrefine (k : Fin m) (i : Fin a) (l : Fin b) :
      classIncr (f k) u U (finProdFinEquiv (i, l)) =
        classIncr (G i k) (s i) (Q i) l := by
    let H := classPrimitive (G i k) (s i) (Q i) l
    have hstep (e : Fin (N + 1)) :
        H (u e.succ) - H (u e.castSucc) =
          if U e = finProdFinEquiv (i, l) then
            f k (u e.succ) - f k (u e.castSucc) else 0 := by
      have he : u e.castSucc ≤ u e.succ := hu.1 (Fin.castSucc_le_succ e)
      change classPrimitive (G i k) (s i) (Q i) l (u e.succ) -
        classPrimitive (G i k) (s i) (Q i) l (u e.castSucc) = _
      rw [classPrimitive_sub_of_cell (G i k) (hs i) (Q i) l (K i e) he
        (hK i e).1 (hK i e).2]
      have hGstep := classPrimitive_sub_of_cell (f k) ht T i (J e) he (hJ e).1 (hJ e).2
      change G i k (u e.succ) - G i k (u e.castSucc) = _ at hGstep
      rw [hGstep]
      simp only [hlabel e i l]
      by_cases hi : T (J e) = i <;> by_cases hl : Q i (K i e) = l <;> simp [hi, hl]
    calc
      classIncr (f k) u U (finProdFinEquiv (i, l)) =
          ∑ e : Fin (N + 1), (H (u e.succ) - H (u e.castSucc)) := by
            simp only [classIncr, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro e he
            exact (hstep e).symm
      _ = H 1 - H 0 := @sum_increments N H u hu
      _ = classIncr (G i k) (s i) (Q i) l := by
        simp only [H, classPrimitive_one _ (hs i), classPrimitive_zero _ (hs i), sub_zero]
  have hfair (k : Fin m) (p : Fin (a * b)) :
      classIncr (f k) u U p = ((f k 1 - f k 0) / a) / b := by
    obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective p
    rw [hrefine, classIncr_eq_div hb0 (G i k) (s i) (hs i) (Q i) (hQ i k) l]
    simp only [G, classPrimitive_one _ ht, classPrimitive_zero _ ht, sub_zero]
    rw [classIncr_eq_div ha0 (f k) t ht T (hT k) i]
  obtain ⟨v, hv, V, hV⟩ := exists_pad hbudget u hu U ⟨0, by omega⟩
  refine ⟨v, hv, V, ?_⟩
  intro k p q
  rw [hV, hV, hfair, hfair]

end TopComb.Necklace
