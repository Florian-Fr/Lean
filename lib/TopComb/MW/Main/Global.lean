module

public import TopComb.MW.Global.Induction
public import TopComb.MW.Main.Target

@[expose] public section

/-!
# `MWPosInput` from the interface statements of the globalization

`mwPosInput_of_local`: `MWPosInput r d` (the program's target) from the interface statements of
`TopComb.MW.Global` (`LocalInputs`: local disjunction, local realization, the Ball Lemma; low
connectivity is proved, `TopComb.lowConnStmt`). The proof applies the globalization
(`exists_fr_mem_Ydel`) to the skeleton `sk_k K`, `k = max dᵢ`, and extends the map to `|K|`.
In the range of `MWPosInput` every `dᵢ ≤ d - 4` (`add_four_le`), which covers the
codimension-`≥ 3` hypothesis of local realization.

`mwPosInput_two_of_local` is the instance `r = 2`. `mwInput_of_local` gives `MWInput r d` when its
range lies in codimension `≥ 3` (`MWCodim3`).

The endpoints of 2612.02152 from these interfaces (`theorem_*_of_local*`, `mwInput_of_local_C`)
are in `papers/2612.02152`, `AdmissiblePrescribable.MWPos.Global`.
-/

namespace TopComb.MW

open Set Metric
open Finset (card)

variable {r d : ℕ}

/-- **The interface statements of the globalization** for `r` and `d`, with a regularity class
`Reg` of local disjunction's output. -/
structure LocalInputs (r d : ℕ) (Reg : FamilyClass r d) : Prop where
  hasPL : Reg.HasPL
  ld : LocalDisjunctionStmt r d Reg
  lr : LocalRealizationStmt r d Reg
  ball : ∀ k, BallLemmaStmt r d k

/-- In the range `(r+1)a + 3 ≤ rd`, `a ≤ d` (as 2612.02152's `le_of_mwRange`). -/
private theorem le_of_range {a : ℕ} (h : (r + 1) * a + 3 ≤ r * d) : a ≤ d := by
  nlinarith

/-- In the range of `MWPosInput` every `dᵢ` has codimension `≥ 4`. -/
theorem add_four_le {dd : Fin r → ℕ} (hdd : ∀ i, (r + 1) * dd i + 3 ≤ r * d)
    (hw : (r - 1) * d < ∑ i, dd i) (i : Fin r) : dd i + 4 ≤ d := by
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; simp at hw
    · exact h
  have hle : ∀ j, dd j ≤ d := fun j => le_of_range (hdd j)
  -- in `ℤ`, with `eⱼ = d - dⱼ`
  have hz : ∀ j, ((r : ℤ) + 1) * ((d : ℤ) - dd j) ≥ (d : ℤ) + 3 := by
    intro j; have := hdd j
    have h' : ((r : ℤ) + 1) * (dd j : ℤ) + 3 ≤ (r : ℤ) * d := by exact_mod_cast this
    nlinarith
  have hsum : ∑ j, ((d : ℤ) - dd j) < d := by
    have h1 : ((r - 1 : ℕ) : ℤ) * d < ∑ j, (dd j : ℤ) := by exact_mod_cast hw
    have h2 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
    rw [h2] at h1
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith
  have hsum2 : ∑ j : Fin r, (((r : ℤ) + 1) * ((d : ℤ) - dd j)) ≥ ∑ _j : Fin r, ((d : ℤ) + 3) :=
    Finset.sum_le_sum fun j _ => hz j
  rw [← Finset.mul_sum] at hsum2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum2
  have hd : (4 : ℤ) * r + 1 ≤ d := by
    have hS : ∑ j, ((d : ℤ) - dd j) ≤ d - 1 := by linarith
    have hr' : (1 : ℤ) ≤ r := by exact_mod_cast hr
    nlinarith
  have hi := hz i
  have hr' : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have : (4 : ℤ) ≤ (d : ℤ) - dd i := by
    by_contra h
    push Not at h
    have : ((r : ℤ) + 1) * ((d : ℤ) - dd i) ≤ ((r : ℤ) + 1) * 3 := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have := hle i
  omega

/-- **The globalization for a complex**: `MWPosInput`-type conclusion for tuples of codimension
`≥ 3`. -/
theorem exists_noCoincidence_of_local {Reg : FamilyClass r d} (h : LocalInputs r d Reg)
    (hr : 2 ≤ r) {dd : Fin r → ℕ} (hdd : ∀ i, (r + 1) * dd i + 3 ≤ r * d)
    (hcod : ∀ i, dd i + 3 ≤ d) {N : ℕ} (K : Cx N)
    (hg : ∃ g : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct (PiK K dd) (SW r d) g) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧ NoCoincidence K dd f := by
  classical
  obtain ⟨g, hg⟩ := hg
  set k := Finset.univ.sup dd
  have hddk : ∀ i, dd i ≤ k := fun i => Finset.le_sup (Finset.mem_univ i)
  have hr0 : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup _ hr0 dd
  have hk : (r + 1) * k + 3 ≤ r * d := by rw [show k = dd i₀ from hi₀]; exact hdd i₀
  have hkd : k + 3 ≤ d := by rw [show k = dd i₀ from hi₀]; exact hcod i₀
  set K' := TopComb.Cx.skel K k
  have hsub : PiK K' dd ⊆ PiK K dd := fun x hx => ⟨hx.1, fun i => (hx.2 i).1⟩
  have hg' : IsSrMap tupAct tupAct (PiK K' dd) (SW r d) g :=
    ⟨hg.1.mono hsub, hg.2.1.mono_left hsub, fun π x hx => hg.2.2 π x (hsub hx)⟩
  obtain ⟨f, hf, hfr⟩ := exists_fr_mem_Ydel h.hasPL h.ld h.lr (h.ball k) hr hk hkd
    (fun τ hτ => (show τ ∈ K.faces ∧ card τ ≤ k + 1 from hτ).2) (fun i => le_of_range (hdd i))
    hg'
  obtain ⟨F, hFc, hFf⟩ := TopComb.exists_continuous_extension (TopComb.Cx.isClosed_space K') hf
  refine ⟨F, hFc.continuousOn, fun σ hσ hK hm => ?_⟩
  have hK' : ∀ i, σ i ∈ K'.faces := fun i =>
    ⟨hK i, (hσ.1 i).2.trans (Nat.add_le_add_right (hddk i) 1)⟩
  obtain ⟨y, hy⟩ := hm
  choose x hx hxy using hy
  obtain ⟨i, j, hij⟩ := hfr σ (hσ.isPiCell hK') (show x ∈ cellSet σ from hx)
  apply hij
  simp only [fr]
  rw [← hFf (TopComb.Cx.face_subset_space K' (hK' i) (hx i)),
    ← hFf (TopComb.Cx.face_subset_space K' (hK' j) (hx j)), hxy i, hxy j]

/-- **`MWPosInput` from the interfaces.** -/
theorem mwPosInput_of_local {Reg : FamilyClass r d} (h : LocalInputs r d Reg) :
    MWPosInput r d := by
  intro dd hr _ hdd hw N K hg
  exact exists_noCoincidence_of_local h hr (fun i => (hdd i).2)
    (fun i => by have := add_four_le (fun j => (hdd j).2) hw i; omega) K hg

/-- The target `TopComb.MW.Target r d` from the interfaces. -/
theorem target_of_local {Reg : FamilyClass r d} (h : LocalInputs r d Reg) : Target r d :=
  mwPosInput_of_local h

/-- The range of `MWInput r d` lies in codimension `≥ 3`. True for `r = 2` (`mwCodim3_two`),
false in general (e.g. `r = 10`, `d = 10`, `dᵢ = 8`). -/
def MWCodim3 (r d : ℕ) : Prop := ∀ a, 2 ≤ a → (r + 1) * a + 3 ≤ r * d → a + 3 ≤ d

theorem mwCodim3_two (d : ℕ) : MWCodim3 2 d := fun a ha h => by omega

/-- **`MWInput` from the interfaces**, when its range lies in codimension `≥ 3` (local realization
assumes codimension `≥ 3`). -/
theorem mwInput_of_local {Reg : FamilyClass r d} (h : LocalInputs r d Reg) (hc : MWCodim3 r d) :
    MWInput r d := fun _ hr _ hdd _ K hg =>
  exists_noCoincidence_of_local h hr (fun i => (hdd i).2) (fun i => hc _ (hdd i).1 (hdd i).2) K hg

/-! ### The case `r = 2` -/

/-- `MWInput 2 d` from the interfaces. -/
theorem mwInput_two_of_local {Reg : FamilyClass 2 d} (h : LocalInputs 2 d Reg) : MWInput 2 d :=
  mwInput_of_local h (mwCodim3_two d)

/-- `MWPosInput 2 d` from the interfaces. -/
theorem mwPosInput_two_of_local {Reg : FamilyClass 2 d} (h : LocalInputs 2 d Reg) :
    MWPosInput 2 d :=
  mwPosInput_of_local h

/-- **`MWInput 2 d` in the P-fix pairing**: from local disjunction and local
realization for two disks, in which the smaller disk (component `0`) is a fixed PL embedding,
and the Ball Lemma. Low connectivity is proved (`lowConnProd`). -/
theorem mwInput_two_pfix (ld : LocalDisjunctionStmt 2 d (FamilyClass.pfix 2 d))
    (lr : LocalRealizationStmt 2 d (FamilyClass.pfix 2 d)) (ball : ∀ k, BallLemmaStmt 2 d k) :
    MWInput 2 d :=
  mwInput_two_of_local ⟨FamilyClass.hasPL_pfix 2 d, ld, lr, ball⟩

/-- **The `r = 2` target in the P-fix pairing.** -/
theorem mwPosInput_two_pfix (ld : LocalDisjunctionStmt 2 d (FamilyClass.pfix 2 d))
    (lr : LocalRealizationStmt 2 d (FamilyClass.pfix 2 d)) (ball : ∀ k, BallLemmaStmt 2 d k) :
    MWPosInput 2 d :=
  (mwInput_two_pfix ld lr ball).mwPosInput

end TopComb.MW
