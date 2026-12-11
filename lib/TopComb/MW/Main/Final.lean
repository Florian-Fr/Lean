module

public import TopComb.MW.Main.R3Open
public import TopComb.MW.GenPos.Main
public import TopComb.Unknot.BallComplement
public import TopComb.Unknot.Annulus
public import TopComb.MW.Main.Lemma23
public import TopComb.Unknot.PairNbhdCollar
public import TopComb.MW.PLB.ConeImage
public import TopComb.MW.Main.Unknotting
public import TopComb.MW.Main.R3LML

/-!
# `MWPosInput r d` for all `r`, `d`, from the surgery steps and from LML

This file states the project's target, Skopenkov's Theorem 4.1 for `w > 0` in the form
`TopComb.MWPosInput r d`, for **all** `r` and `d`, conditionally. **For `r = 2` there are no
hypotheses**: `TopComb.MW.mwPosInput_two` (`TopComb.MW.Main.Unknotting`) is unconditional. For
`r ≥ 3`, `mwPosInput_all_of_lml` uses one geometric hypothesis, `∀ k, LMLInput k`, the relative
surgery chart with both collar clauses. The push-off theorem for every `k` and the bridge to each
cone-building step are proved. LML is proved for every `k` (`TopComb.MW.lmlInput`,
`TopComb.MW.Main.LMLAll`), so the target holds unconditionally: `TopComb.mwPosInput`
(`TopComb.MW.Main.LMLFinal`). The conditional forms here record which statements the target
depends on.

Used here: cone-building from the surgery steps (`L4.coneBuildStmt_of`) and the collapse of cone
images onto their apex (`L4.coneImageCollapsesStmt`), cut-down (`L4.cutDownStmt`: RS 3.27 in a PL
manifold, and Lemma X) and general position of proper PL families rel `∂` (`L4.genPosFamStmt`), and
the fourth unknotting input, the complement of a ball in a sphere (`UKCollar.ballComplementStmt`, RS
Cor. 3.13), and the PL annulus theorem (`UKCollar.annulusStmt`), and Zeeman's Lemma 23
(`lemma23Stmt`: blisters, stage, start lemma).

The cases `r < 2` and `d < 2r` are vacuous (`mwPosInput_of_lt`: the dimension constraints of
`MWPosInput` force `4r + 1 ≤ d`).

With 2612.02152's C1 proved (`surgeryCone`), the same hypotheses give `MWInput r d` for all `r`,
`d` (`mwInput_all_of_open`, through `AdmissiblePrescribable.Final.mwInput_of_mwPosInput`), and with
it the endpoints of 2612.02152 that took `MWPosInput` (`AdmissiblePrescribable.Final.theorem_4_3`,
`theorem_1_6_a`, `theorem_1_4_a`, `theorem_1_2_ii_a`), which are unconditional.
-/

@[expose] public section

namespace TopComb.MW

open TopComb

/-- **`MWPosInput r d` is vacuous for `d < 2r`**: `(r + 1) dᵢ + 3 ≤ r d` and `(r - 1) d < Σ dᵢ`
force `4r + 1 ≤ d`. -/
theorem mwPosInput_of_lt {r d : ℕ} (hd : d < 2 * r) : MWPosInput r d := by
  intro dd hr _ hdd hw N K _
  exfalso
  have h1 : ∑ i, ((r + 1) * dd i + 3) ≤ ∑ _i : Fin r, r * d :=
    Finset.sum_le_sum fun i _ => (hdd i).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at h1
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  have hw' : (s + 1) * d + 1 ≤ ∑ i, dd i := by
    have : s + 2 - 1 = s + 1 := by omega
    rw [this] at hw
    exact hw
  have h3 : (s + 3) * ((s + 1) * d + 1) ≤ (s + 3) * ∑ i, dd i := Nat.mul_le_mul_left _ hw'
  nlinarith

/-- **The target from the surgery steps.** `MWPosInput r d` for all `r`, `d`, from the surgery
steps of the cone-building (used for `r ≥ 3` only; `r = 2` is `mwPosInput_two`). -/
theorem mwPosInput_all_of_open (hS : ∀ k, L4.SurgStepStmt k)
    (r d : ℕ) : MWPosInput r d := by
  rcases Nat.lt_or_ge r 2 with hr | hr
  · exact fun _ h2 => absurd h2 (by omega)
  rcases Nat.eq_or_lt_of_le hr with rfl | hr3
  · exact mwPosInput_two d
  rcases Nat.lt_or_ge d (2 * r) with hd | hd
  · exact mwPosInput_of_lt hd
  · exact L4.mwPosInput_of_unknotInputs_surg hr3 hd lemma23Stmt baseStepColumnStmt
      (fun n hPn hSn _ => pairNbhdStmt_all n hPn hSn) UKCollar.ballComplementStmt hS
      L4.coneImageCollapsesStmt UKCollar.annulusStmt L4.genPosFamStmt

/-- **The target from its one cited statement.** `MWPosInput r d` for all `r`, `d`, from LML
(`LMLInput k`, all `k`). The push-off is proved for all `k`. The surgery step is the bridge from
LML (`surgStepStmt_all`). -/
theorem mwPosInput_all_of_lml (hL : ∀ k, LMLInput k) (r d : ℕ) : MWPosInput r d :=
  mwPosInput_all_of_open (surgStepStmt_all hL) r d

end TopComb.MW
