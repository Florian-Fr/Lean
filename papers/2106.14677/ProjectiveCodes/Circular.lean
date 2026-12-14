module

public import TopComb.Index.CircularColoring
public import TopComb.Index.SimonyiTardos
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

@[expose] public section

/-!
# Topological bounds for the circular chromatic number

Section 5 of arXiv:2106.14677. Circular colorings, the circular chromatic number, the cone `CG`
and the box complex `B₀(G)` are in the library (`TopComb/Index/CircularColoring.lean`,
`TopComb/Index/BoxCone.lean`, `TopComb/Index/BoxComplex.lean`).

* Theorem 7 (`theorem_7`), of Simonyi and Tardos: an odd map `S^{2k−1} → B₀(G)` gives
  `χ_c(G) ≥ 2k`. The proof is in the library (`TopComb.le_circularChromaticNumber_of_coindexGE`);
  it uses the topological Radon theorem for box complexes with the vertices placed on the moment
  curve at the parameters of their colors, in place of the paper's derivation through Theorem 8
  and Lemmas 5.3 and 5.4.
* Theorem 8 (`theorem_8`): an odd map `S^{2k} → B₀(CG)` gives `χ_c(CG) ≥ 2k + 1`. The proof uses
  a different argument from the paper's, which passes through the metric thickening `S¹_δ` and
  Lemma 2.2: in an `r`-circular coloring of `CG` the apex is adjacent to every other vertex, which
  gives a proper coloring of `CG` with `⌊r⌋` colors, and `χ(CG) ≥ coind B₀(CG) + 1`.
* Lemma 5.4 (`lemma_5_4`): `coind B₀(CG) ≥ coind B₀(G) + 1`.
* Lemma 5.3 states `χ_c(G) ≥ χ_c(CG) − 1` for every finite graph. The inequality holds when
  `χ_c(G) = χ(G)` (`lemma_5_3_of_eq`). It does not hold for the 5-cycle: `χ_c(C₅) ≤ 5/2`, while
  `χ_c(CG) = χ(G) + 1` gives `χ_c(CC₅) = 4` (`lemma_5_3_cycleGraph_five`).
-/

noncomputable section
open Real SimpleGraph TopComb

namespace ProjectiveCodes

/-- **Theorem 7 of arXiv:2106.14677** (Simonyi–Tardos). For a finite graph `G`, if there is a
continuous odd map `S^{2k−1} → B₀(G)`, then `χ_c(G) ≥ 2k`. -/
theorem theorem_7 {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : CoindexGE (BoxComplex.involution G) (2 * k - 1)) :
    (2 * k : ℝ) ≤ circularChromaticNumber G :=
  le_circularChromaticNumber_of_coindexGE h

/-- **Theorem 8 of arXiv:2106.14677.** If there is a continuous odd map `S^{2k} → B₀(CG)`, then
`χ_c(CG) ≥ 2k + 1`. For `k = 0`, `G` is assumed to have a vertex. -/
theorem theorem_8 {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hV : Nonempty V ∨ 1 ≤ k) (h : CoindexGE (BoxComplex.involution (coneGraph G)) (2 * k)) :
    (2 * k + 1 : ℝ) ≤ circularChromaticNumber (coneGraph G) := by
  have := le_circularChromaticNumber_cone (hV.imp id fun hk => by omega) h
  push_cast at this
  exact this

/-- **Lemma 5.4 of arXiv:2106.14677.** `coind B₀(CG) ≥ coind B₀(G) + 1`. -/
theorem lemma_5_4 {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (h : CoindexGE (BoxComplex.involution G) n) :
    CoindexGE (BoxComplex.involution (coneGraph G)) (n + 1) :=
  BoxComplex.coindexGE_cone h

/-- Lemma 5.3 of arXiv:2106.14677 for graphs with `χ_c(G) = χ(G)`: if `G` has a coloring with
`k` colors and `χ_c(G) = k`, then `χ_c(G) ≥ χ_c(CG) − 1`. -/
theorem lemma_5_3_of_eq {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : G.Colorable k)
    (h : circularChromaticNumber G = k) :
    circularChromaticNumber (coneGraph G) - 1 ≤ circularChromaticNumber G := by
  have := circularChromaticNumber_le_of_colorable (colorable_cone hk) (Nat.succ_pos k)
  rw [h]
  push_cast at this
  linarith

/-! ### The 5-cycle -/

theorem cycleGraph_five_adj {i j : Fin 5} (h : (cycleGraph 5).Adj i j) :
    (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i ∨ ((i : ℕ) = 0 ∧ (j : ℕ) = 4) ∨
      ((i : ℕ) = 4 ∧ (j : ℕ) = 0) := by
  rw [cycleGraph_adj'] at h
  have hi := i.isLt
  have hj := j.isLt
  simp only [Fin.sub_def] at h
  omega

/-- The 5-cycle has no proper coloring with two colors. -/
theorem not_colorable_cycleGraph_five : ¬ (cycleGraph 5).Colorable 2 := by
  rintro ⟨c⟩
  have hadj (i j : Fin 5) (h : (i : ℕ) + 1 = j ∨ ((i : ℕ) = 4 ∧ (j : ℕ) = 0)) :
      c i ≠ c j := by
    refine c.valid ?_
    rw [cycleGraph_adj']
    simp only [Fin.sub_def]
    have := i.isLt
    have := j.isLt
    omega
  have h01 := hadj 0 1 (by decide)
  have h12 := hadj 1 2 (by decide)
  have h23 := hadj 2 3 (by decide)
  have h34 := hadj 3 4 (by decide)
  have h40 := hadj 4 0 (by decide)
  generalize c 0 = a at *
  generalize c 1 = b at *
  generalize c 2 = d at *
  generalize c 3 = e at *
  generalize c 4 = g at *
  revert a b d e g
  decide

/-- The 5-cycle has a proper coloring with three colors. -/
theorem colorable_cycleGraph_five : (cycleGraph 5).Colorable 3 := by
  refine ⟨Coloring.mk
    (fun i : Fin 5 => if (i : ℕ) = 4 then (2 : Fin 3) else ⟨(i : ℕ) % 2, by omega⟩)
    fun {i j} h => ?_⟩
  have hi := i.isLt
  have hj := j.isLt
  rcases cycleGraph_five_adj h with h | h | h | h <;>
  · intro e
    have := congrArg Fin.val e
    split_ifs at this <;> simp at this <;> omega

/-- `χ_c(C₅) ≤ 5/2`: vertex `i` of the 5-cycle goes to `2iπ/5`. -/
theorem circularChromaticNumber_cycleGraph_five_le :
    circularChromaticNumber (cycleGraph 5) ≤ 5 / 2 := by
  refine csInf_le ⟨0, fun _ hr => hr.1.le⟩ ⟨by norm_num,
    fun i => ((((2 * (i : ℕ) : ℕ) : ℤ) : ℝ) * (π / (5 : ℕ)) : ℝ), fun i j h => ?_⟩
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  have e : ((((2 * (i : ℕ) : ℕ) : ℤ) : ℝ) * (π / (5 : ℕ))) -
      ((((2 * (j : ℕ) : ℕ) : ℤ) : ℝ) * (π / (5 : ℕ))) =
      (((((2 * (i : ℕ) : ℕ) : ℤ) - ((2 * (j : ℕ) : ℕ) : ℤ) : ℤ) : ℝ) * (π / (5 : ℕ))) := by
    push_cast; ring
  rw [e]
  have hb := CircularColoring.le_norm_coe_int_mul
    (a := ((2 * (i : ℕ) : ℕ) : ℤ) - ((2 * (j : ℕ) : ℕ) : ℤ)) (N := 5) (m := 2) (by norm_num)
    (fun t => by
      have := cycleGraph_five_adj h
      have := i.isLt
      have := j.isLt
      omega)
  refine le_of_eq_of_le ?_ hb
  push_cast
  ring

/-- `χ_c` of the cone over `C₅` (the wheel `W₅`) is `4 = χ(C₅) + 1`. -/
theorem circularChromaticNumber_cone_cycleGraph_five :
    circularChromaticNumber (coneGraph (cycleGraph 5)) = 4 := by
  have := circularChromaticNumber_cone_eq (k := 2) colorable_cycleGraph_five
    not_colorable_cycleGraph_five
  rw [this]
  norm_num

/-- Lemma 5.3 of arXiv:2106.14677 does not hold for the 5-cycle: `χ_c(C₅) < χ_c(CC₅) − 1`. -/
theorem lemma_5_3_cycleGraph_five :
    circularChromaticNumber (cycleGraph 5) <
      circularChromaticNumber (coneGraph (cycleGraph 5)) - 1 := by
  rw [circularChromaticNumber_cone_cycleGraph_five]
  linarith [circularChromaticNumber_cycleGraph_five_le]

end ProjectiveCodes
