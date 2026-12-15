module

public import NeuralCodes.Connected
public import NeuralCodes.Decide
public import NeuralCodes.Examples
public import NeuralCodes.Graphs
public import NeuralCodes.Mandatory

/-!
# Chamber realizations: Propositions 3.9 and 3.10

Section 3 of the paper builds a realization of a code `C` from chambers: `R_σ` is a
full-dimensional convex region attached to the face `σ`, `W_i` is the union of the `R_σ` with
`i ∈ σ ∈ C`, and `U_i = int(W_i)`. Here `R_σ` is the region of `ℝ^n` whose positive coordinates
are exactly those in `σ`, `NeuralCodes.chamber σ`. These chambers partition `ℝ^n`; the paper's
chambers live on the hyperplane `∑ λ_i = 1`, and the assignment of boundary points to chambers
plays no role in the statements below.

* Proposition 3.9 (`NeuralCodes.proposition_3_9`): `{W_i}` realizes `C ∖ {∅}`, with stimulus
  space `⋃ W_i`.
* Proposition 3.10(1) (`NeuralCodes.proposition_3_10`): if `∅ ∈ C`, then `{int W_i}` realizes
  `C`, with stimulus space `ℝ^n`. A point `x` lies in `int W_i` exactly when `i` is a positive
  coordinate of `x` and every set between the positive coordinates `P` and `P` together with the
  zero coordinates is a codeword (`NeuralCodes.mem_interior_chamberField`). For every `C`, the
  sets `int W_i` realize `C ∖ {∅}` with stimulus space `⋃ int W_i`
  (`NeuralCodes.proposition_3_10_erase`).
* For the locally good code `{123, 1, ∅}` the set `int W_1` is not connected
  (`NeuralCodes.proposition_3_10_two_code310`): `{int W_i}` is not a good cover of this code, so
  Proposition 3.10(2) does not hold for this code. Theorem 3.13 is proved with another
  realization (`NeuralCodes.theorem_3_13`).
* Examples 3.5 and 3.6: `{123, 12, 23, 1, 2, ∅}` is locally good and `{13, 23, 1, ∅}` is not
  (`NeuralCodes.example_3_5`, `NeuralCodes.example_3_6`), by the decision procedure of
  Proposition 4.4.
* The remark after Question 3.12: for the locally good code `{1, 12, 13}`, the closures of the
  sets `int W_i` have the common point `(1, 0, 0)`, so they realize a code with the additional
  codeword `123` (`NeuralCodes.closure_code312`).
-/

@[expose] public section

open Set Filter Topology

namespace NeuralCodes

variable {n : ℕ}

open Classical in
/-- The positive coordinates of a point. -/
noncomputable def posSet (x : E n) : Finset (Fin n) :=
  Finset.univ.filter fun j => 0 < x j

open Classical in
/-- The zero coordinates of a point. -/
noncomputable def zeroSet (x : E n) : Finset (Fin n) :=
  Finset.univ.filter fun j => x j = 0

theorem mem_posSet {x : E n} {j : Fin n} : j ∈ posSet x ↔ 0 < x j := by
  simp [posSet]

theorem mem_zeroSet {x : E n} {j : Fin n} : j ∈ zeroSet x ↔ x j = 0 := by
  simp [zeroSet]

/-- The chamber `R_σ`: the points whose positive coordinates are exactly those in `σ`. -/
def chamber (σ : Finset (Fin n)) : Set (E n) :=
  {x | posSet x = σ}

/-- `W_i`: the union of the chambers `R_σ` with `i ∈ σ ∈ C`. -/
def chamberField (C : Code n) (i : Fin n) : Set (E n) :=
  ⋃ σ ∈ C, ⋃ (_ : i ∈ σ), chamber σ

theorem mem_chamberField {C : Code n} {i : Fin n} {x : E n} :
    x ∈ chamberField C i ↔ posSet x ∈ C ∧ i ∈ posSet x := by
  simp [chamberField, chamber, and_comm]

/-- The point with coordinate `1` on `σ` and `-1` elsewhere. -/
noncomputable def signVec (σ : Finset (Fin n)) : E n :=
  WithLp.toLp 2 fun j => if j ∈ σ then 1 else -1

theorem posSet_signVec (σ : Finset (Fin n)) : posSet (signVec σ) = σ := by
  ext j
  rw [mem_posSet]
  by_cases h : j ∈ σ <;> simp [signVec, h]

theorem zeroSet_signVec (σ : Finset (Fin n)) : zeroSet (signVec σ) = ∅ := by
  ext j
  rw [mem_zeroSet]
  by_cases h : j ∈ σ <;> simp [signVec, h]

/-- The realization of Proposition 3.9. -/
noncomputable def chamberRealization (C : Code n) : Realization (C.erase ∅) n where
  X := ⋃ i, chamberField C i
  U := chamberField C
  subset i := subset_iUnion _ i
  code σ := by
    have hcode : ∀ x : E n, {i | x ∈ chamberField C i} =
        if posSet x ∈ C then (posSet x : Set (Fin n)) else ∅ := by
      intro x
      ext i
      by_cases h : posSet x ∈ C <;> simp [mem_chamberField, h]
    constructor
    · intro hσ
      obtain ⟨hne, hσC⟩ := Finset.mem_erase.mp hσ
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      refine ⟨signVec σ, mem_iUnion.mpr ⟨i, ?_⟩, ?_⟩
      · rw [mem_chamberField, posSet_signVec]
        exact ⟨hσC, hi⟩
      · rw [hcode, posSet_signVec]
        simp [hσC]
    · rintro ⟨x, hx, hxσ⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨hC, hiP⟩ := mem_chamberField.mp hi
      simp only [hcode, hC, ite_true, Finset.coe_inj] at hxσ
      subst hxσ
      exact Finset.mem_erase.mpr ⟨Finset.ne_empty_of_mem hiP, hC⟩

/-- **Proposition 3.9.** The sets `W_i` realize `C ∖ {∅}`, with stimulus space `⋃ W_i`. -/
theorem proposition_3_9 (C : Code n) :
    ∃ R : Realization (C.erase ∅) n, R.X = ⋃ i, chamberField C i ∧ R.U = chamberField C :=
  ⟨chamberRealization C, rfl, rfl⟩

/-- Every set between the positive coordinates of `x` and its positive and zero coordinates is
a codeword. -/
def IntervalIn (C : Code n) (x : E n) : Prop :=
  ∀ ρ : Finset (Fin n), posSet x ⊆ ρ → ρ ⊆ posSet x ∪ zeroSet x → ρ ∈ C

/-- The direction that moves the zero coordinates of `x` into the chamber `R_ρ`. -/
noncomputable def pushVec (x : E n) (ρ : Finset (Fin n)) : E n :=
  WithLp.toLp 2 fun j => if x j = 0 then (if j ∈ ρ then 1 else -1) else 0

theorem posSet_add_smul_pushVec {x : E n} {ρ : Finset (Fin n)} (h1 : posSet x ⊆ ρ)
    (h2 : ρ ⊆ posSet x ∪ zeroSet x) {t : ℝ} (ht : 0 < t) :
    posSet (x + t • pushVec x ρ) = ρ := by
  ext j
  rw [mem_posSet]
  simp only [pushVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hz : x j = 0
  · by_cases hj : j ∈ ρ
    · simp [hz, hj, ht]
    · simp [hz, hj, ht.le]
  · simp only [hz, ite_false, mul_zero, add_zero]
    constructor
    · intro hpos
      exact h1 (mem_posSet.mpr hpos)
    · intro hj
      rcases Finset.mem_union.mp (h2 hj) with h | h
      · exact mem_posSet.mp h
      · exact absurd (mem_zeroSet.mp h) hz

/-- The interior of `W_i`. -/
theorem mem_interior_chamberField {C : Code n} {i : Fin n} {x : E n} :
    x ∈ interior (chamberField C i) ↔ i ∈ posSet x ∧ IntervalIn C x := by
  constructor
  · intro hx
    have key : ∀ ρ, posSet x ⊆ ρ → ρ ⊆ posSet x ∪ zeroSet x → ρ ∈ C ∧ i ∈ ρ := by
      intro ρ h1 h2
      have hcont : Continuous fun t : ℝ => x + t • pushVec x ρ := by fun_prop
      have hlim : Tendsto (fun t : ℝ => x + t • pushVec x ρ) (𝓝[>] 0) (𝓝 x) := by
        have := hcont.tendsto 0
        simp only [zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          x + t • pushVec x ρ ∈ interior (chamberField C i) ∧ 0 < t :=
        (hlim.eventually (isOpen_interior.mem_nhds hx)).and self_mem_nhdsWithin
      obtain ⟨t, ht, htpos⟩ := hev.exists
      have hW := mem_chamberField.mp (interior_subset ht)
      rw [posSet_add_smul_pushVec h1 h2 htpos] at hW
      exact hW
    refine ⟨(key _ subset_rfl Finset.subset_union_left).2, fun ρ h1 h2 => (key ρ h1 h2).1⟩
  · rintro ⟨hi, hI⟩
    let O : Set (E n) := ⋂ j, ({y | 0 < x j → 0 < y j} ∩ {y | x j < 0 → y j < 0})
    have hO : IsOpen O := by
      refine isOpen_iInter_of_finite fun j => IsOpen.inter ?_ ?_
      · by_cases h : 0 < x j
        · simpa [h] using isOpen_lt continuous_const (by fun_prop : Continuous fun y : E n => y j)
        · simp [h]
      · by_cases h : x j < 0
        · simpa [h] using isOpen_lt (by fun_prop : Continuous fun y : E n => y j) continuous_const
        · simp [h]
    have hxO : x ∈ O := by
      simp [O]
    refine interior_maximal (fun y hy => ?_) hO hxO
    simp only [O, mem_iInter, mem_inter_iff, mem_ofPred_eq] at hy
    have h1 : posSet x ⊆ posSet y := fun j hj =>
      mem_posSet.mpr ((hy j).1 (mem_posSet.mp hj))
    have h2 : posSet y ⊆ posSet x ∪ zeroSet x := by
      intro j hj
      have hyj := mem_posSet.mp hj
      rcases lt_trichotomy (x j) 0 with h | h | h
      · exact absurd ((hy j).2 h) (not_lt.mpr hyj.le)
      · exact Finset.mem_union_right _ (mem_zeroSet.mpr h)
      · exact Finset.mem_union_left _ (mem_posSet.mpr h)
    exact mem_chamberField.mpr ⟨hI _ h1 h2, h1 hi⟩

open Classical in
/-- The codeword of a point in the realization `{int W_i}`. -/
noncomputable def interiorCode (C : Code n) (x : E n) : Finset (Fin n) :=
  if IntervalIn C x then posSet x else ∅

/-- The realization of Proposition 3.10(1). -/
noncomputable def interiorRealization (C : Code n) (hC : ∅ ∈ C) : Realization C n :=
  Realization.ofCodeFun C (fun i => interior (chamberField C i)) (interiorCode C)
    (fun x i => by
      rw [mem_interior_chamberField, interiorCode]
      split_ifs with h <;> simp [h])
    (fun σ => by
      constructor
      · intro hσ
        refine ⟨signVec σ, ?_⟩
        have hI : IntervalIn C (signVec σ) := by
          intro ρ h1 h2
          rw [zeroSet_signVec, Finset.union_empty] at h2
          rw [Finset.Subset.antisymm h2 h1, posSet_signVec]
          exact hσ
        simp only [interiorCode, hI, ite_true, posSet_signVec]
      · rintro ⟨x, rfl⟩
        rw [interiorCode]
        split_ifs with h
        · exact h _ subset_rfl Finset.subset_union_left
        · exact hC)

/-- **Proposition 3.10(1).** If `∅ ∈ C`, the open sets `int W_i` realize `C`, with stimulus space
`ℝ^n`. -/
theorem proposition_3_10 (C : Code n) (hC : ∅ ∈ C) :
    ∃ R : Realization C n, R.X = univ ∧ R.U = (fun i => interior (chamberField C i)) ∧
      ∀ i, IsOpen (R.U i) :=
  ⟨interiorRealization C hC, rfl, rfl, fun _ => isOpen_interior⟩

/-- The realization of `C ∖ {∅}` by the sets `int W_i`, with stimulus space `⋃ int W_i`. -/
noncomputable def interiorRealizationErase (C : Code n) : Realization (C.erase ∅) n where
  X := ⋃ i, interior (chamberField C i)
  U i := interior (chamberField C i)
  subset i := subset_iUnion (fun j => interior (chamberField C j)) i
  code σ := by
    constructor
    · intro hσ
      obtain ⟨hne, hσC⟩ := Finset.mem_erase.mp hσ
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hI : IntervalIn C (signVec σ) := by
        intro ρ h1 h2
        rw [zeroSet_signVec, Finset.union_empty] at h2
        rw [Finset.Subset.antisymm h2 h1, posSet_signVec]
        exact hσC
      refine ⟨signVec σ, mem_iUnion.mpr ⟨i, mem_interior_chamberField.mpr ⟨?_, hI⟩⟩, ?_⟩
      · rw [posSet_signVec]
        exact hi
      · ext j
        simp only [mem_ofPred_eq, mem_interior_chamberField, posSet_signVec, Finset.mem_coe]
        exact ⟨fun h => h.1, fun h => ⟨h, hI⟩⟩
    · rintro ⟨x, hx, hxσ⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨hiP, hI⟩ := mem_interior_chamberField.mp hi
      have hcode : {j | x ∈ interior (chamberField C j)} = (posSet x : Set (Fin n)) := by
        ext j
        simp only [mem_ofPred_eq, mem_interior_chamberField, Finset.mem_coe]
        exact ⟨fun h => h.1, fun h => ⟨h, hI⟩⟩
      rw [hcode, Finset.coe_inj] at hxσ
      subst hxσ
      exact Finset.mem_erase.mpr
        ⟨Finset.ne_empty_of_mem hiP, hI _ subset_rfl Finset.subset_union_left⟩

/-- **Proposition 3.10(1) for every code.** The open sets `int W_i` realize `C ∖ {∅}`, with
stimulus space `⋃ int W_i`. -/
theorem proposition_3_10_erase (C : Code n) :
    ∃ R : Realization (C.erase ∅) n, R.X = ⋃ i, interior (chamberField C i) ∧
      R.U = (fun i => interior (chamberField C i)) ∧ ∀ i, IsOpen (R.U i) :=
  ⟨interiorRealizationErase C, rfl, rfl, fun _ => isOpen_interior⟩

/-! ### The code `{123, 1, ∅}` -/

/-- The code `{123, 1, ∅}`, with the neurons `1, 2, 3` written `0, 1, 2`. -/
def code310 : Code 3 :=
  {{0, 1, 2}, {0}, ∅}

theorem locallyGood_code310 : code310.LocallyGood := by
  rw [proposition_2_18]
  exact Code.LocallyGreat.containsMandatory
    ((locallyGreatDecide_eq_true_iff _).mp (by decide +kernel))

/-- **Proposition 3.10(2) for `{123, 1, ∅}`.** The code is locally good, but
`U_1 = int W_1` is nonempty and not connected: it is the union of the disjoint open sets where
the signs of the coordinates are `(+, -, -)` and `(+, +, +)`. In particular `U_1` is not
contractible, so `{U_i}` is not a good cover. -/
theorem proposition_3_10_two_code310 :
    code310.LocallyGood ∧ (interior (chamberField code310 0)).Nonempty ∧
      ¬ IsPreconnected (interior (chamberField code310 0)) ∧
        ¬ ContractibleSpace (interior (chamberField code310 0)) := by
  set S := interior (chamberField code310 0)
  let A : Set (E 3) := {x | 0 < x 0 ∧ x 1 < 0 ∧ x 2 < 0}
  let B : Set (E 3) := {x | 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2}
  have hc : ∀ j : Fin 3, Continuous fun x : E 3 => x j := fun j => by fun_prop
  have hA : IsOpen A :=
    (isOpen_lt continuous_const (hc 0)).inter
      ((isOpen_lt (hc 1) continuous_const).inter (isOpen_lt (hc 2) continuous_const))
  have hB : IsOpen B :=
    (isOpen_lt continuous_const (hc 0)).inter
      ((isOpen_lt continuous_const (hc 1)).inter (isOpen_lt continuous_const (hc 2)))
  have hpos : ∀ x : E 3, posSet x = Finset.univ.filter fun j => 0 < x j := fun _ => rfl
  have hAS : A ⊆ S := by
    refine interior_maximal (fun x hx => ?_) hA
    obtain ⟨h0, h1, h2⟩ := hx
    have : posSet x = {0} := by
      ext j
      rw [mem_posSet]
      fin_cases j <;> simp [h0, h1.le, h2.le, not_lt.mpr]
    rw [mem_chamberField, this]
    decide
  have hBS : B ⊆ S := by
    refine interior_maximal (fun x hx => ?_) hB
    obtain ⟨h0, h1, h2⟩ := hx
    have : posSet x = {0, 1, 2} := by
      ext j
      rw [mem_posSet]
      fin_cases j <;> simp [h0, h1, h2]
    rw [mem_chamberField, this]
    decide
  have hSAB : S ⊆ A ∪ B := by
    intro x hx
    obtain ⟨hi, hI⟩ := mem_interior_chamberField.mp hx
    have hP := hI _ subset_rfl Finset.subset_union_left
    have hP' : posSet x = {0, 1, 2} ∨ posSet x = {0} := by
      simp only [code310, Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rw [h] at hi
        simp at hi
    rcases hP' with h | h
    · right
      have h' : ∀ j, 0 < x j := fun j => mem_posSet.mp (h ▸ (by fin_cases j <;> simp))
      exact ⟨h' 0, h' 1, h' 2⟩
    · left
      have hneg : ∀ j : Fin 3, j ≠ 0 → x j < 0 := by
        intro j hj
        have hjP : j ∉ posSet x := by rw [h]; simpa using hj
        rcases lt_trichotomy (x j) 0 with hl | hl | hl
        · exact hl
        · exfalso
          have hρ := hI (insert j (posSet x)) (Finset.subset_insert _ _)
            (Finset.insert_subset (Finset.mem_union_right _ (mem_zeroSet.mpr hl))
              Finset.subset_union_left)
          rw [h] at hρ
          fin_cases j
          · exact hj rfl
          · revert hρ
            decide
          · revert hρ
            decide
        · exact absurd (mem_posSet.mpr hl) hjP
      exact ⟨mem_posSet.mp (h ▸ Finset.mem_singleton_self 0), hneg 1 (by decide),
        hneg 2 (by decide)⟩
  have hAne : (S ∩ A).Nonempty := by
    refine ⟨signVec {0}, hAS ?_, ?_⟩ <;>
      exact ⟨by simp [signVec], by simp [signVec], by simp [signVec]⟩
  have hBne : (S ∩ B).Nonempty := by
    refine ⟨signVec Finset.univ, hBS ?_, ?_⟩ <;>
      exact ⟨by simp [signVec], by simp [signVec], by simp [signVec]⟩
  have hdisj : ¬ (S ∩ (A ∩ B)).Nonempty := by
    rintro ⟨x, -, ⟨-, h1, -⟩, ⟨-, h1', -⟩⟩
    linarith
  have hnc : ¬ IsPreconnected S := fun h => hdisj (h A B hA hB hSAB hAne hBne)
  refine ⟨locallyGood_code310, hAne.mono inter_subset_left, hnc, fun hc => hnc ?_⟩
  exact isPreconnected_iff_preconnectedSpace.mpr inferInstance

/-! ### Examples 3.5 and 3.6 and the remark after Question 3.12 -/

/-- Every code on three neurons is `3`-sparse. -/
theorem isSparse_three (C : Code 3) : C.IsSparse 3 :=
  fun σ _ => (Finset.card_le_univ σ).trans (by simp)

/-- The code `{123, 12, 23, 1, 2, ∅}` of Example 3.5, with the neurons written `0, 1, 2`. -/
def example35 : Code 3 :=
  {{0, 1, 2}, {0, 1}, {1, 2}, {0}, {1}, ∅}

/-- **Example 3.5.** The code `{123, 12, 23, 1, 2, ∅}` is locally good. -/
theorem example_3_5 : example35.LocallyGood :=
  (locallyGreatDecide_eq_true_iff_locallyGood (isSparse_three _)).mp (by decide +kernel)

/-- The code `{13, 23, 1, ∅}` of Example 3.6, with the neurons written `0, 1, 2`. -/
def example36 : Code 3 :=
  {{0, 2}, {1, 2}, {0}, ∅}

/-- **Example 3.6.** The code `{13, 23, 1, ∅}` is not locally good. -/
theorem example_3_6 : ¬ example36.LocallyGood := fun h =>
  absurd ((locallyGreatDecide_eq_true_iff_locallyGood (isSparse_three _)).mpr h)
    (by decide +kernel)

/-- The code `{1, 12, 13}` of the remark after Question 3.12, with the neurons written `0, 1, 2`. -/
def code312 : Code 3 :=
  {{0}, {0, 1}, {0, 2}}

theorem locallyGood_code312 : code312.LocallyGood :=
  (locallyGreatDecide_eq_true_iff_locallyGood (isSparse_three _)).mp (by decide +kernel)

/-- The point `(1, 0, 0)` lies in the closure of every set `int W_i` for the code `{1, 12, 13}`:
it is the limit of the points `(1, 0, 0) + t • s_σ`, `t → 0⁺`, where `s_σ` has the sign pattern
of a codeword `σ` containing `1` and `i`. -/
theorem single_mem_closure_code312 (i : Fin 3) :
    EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ closure (interior (chamberField code312 i)) := by
  obtain ⟨σ, hσ, h0, hi⟩ : ∃ σ ∈ code312, (0 : Fin 3) ∈ σ ∧ i ∈ σ := by
    fin_cases i
    · exact ⟨{0}, by decide, by decide, by decide⟩
    · exact ⟨{0, 1}, by decide, by decide, by decide⟩
    · exact ⟨{0, 2}, by decide, by decide, by decide⟩
  set p : E 3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hcoord : ∀ (t : ℝ) (j : Fin 3), (p + t • signVec σ) j =
      (if j = 0 then 1 else 0) + t * (if j ∈ σ then 1 else -1) := by
    intro t j
    simp [p, signVec, PiLp.single_apply]
  have hpos : ∀ t : ℝ, 0 < t → posSet (p + t • signVec σ) = σ := by
    intro t ht
    ext j
    rw [mem_posSet, hcoord]
    by_cases hj0 : j = 0
    · subst hj0
      rw [ite_eq_left rfl, ite_eq_left h0]
      exact iff_of_true (by linarith) h0
    · rw [ite_eq_right hj0, zero_add]
      by_cases hjσ : j ∈ σ
      · rw [ite_eq_left hjσ, mul_one]
        exact iff_of_true ht hjσ
      · rw [ite_eq_right hjσ]
        exact iff_of_false (fun h => by linarith) hjσ
  have hzero : ∀ t : ℝ, 0 < t → zeroSet (p + t • signVec σ) = ∅ := by
    intro t ht
    ext j
    rw [mem_zeroSet, hcoord]
    refine iff_of_false (fun h => ?_) (Finset.notMem_empty j)
    by_cases hj0 : j = 0
    · subst hj0
      rw [ite_eq_left rfl, ite_eq_left h0] at h
      linarith
    · rw [ite_eq_right hj0] at h
      by_cases hjσ : j ∈ σ
      · rw [ite_eq_left hjσ] at h
        linarith
      · rw [ite_eq_right hjσ] at h
        linarith
  have hmem : ∀ t : ℝ, 0 < t → p + t • signVec σ ∈ interior (chamberField code312 i) := by
    intro t ht
    rw [mem_interior_chamberField, hpos t ht]
    refine ⟨hi, fun ρ h1 h2 => ?_⟩
    rw [hpos t ht] at h1
    rw [hpos t ht, hzero t ht, Finset.union_empty] at h2
    rw [Finset.Subset.antisymm h2 h1]
    exact hσ
  have hlim : Tendsto (fun t : ℝ => p + t • signVec σ) (𝓝[>] 0) (𝓝 p) := by
    have hc : Continuous fun t : ℝ => p + t • signVec σ := by fun_prop
    have := hc.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => hmem t ht)

/-- **The remark after Question 3.12.** The code `{1, 12, 13}` is locally good, and the closures
of the open sets `int W_i` that realize it (`proposition_3_10_erase`) have a common point. So the
closures realize a code with the codeword `123`, which is not in `{1, 12, 13}`. -/
theorem closure_code312 :
    code312.LocallyGood ∧ code312.erase ∅ = code312 ∧ Finset.univ ∉ code312 ∧
      ∃ x : E 3, ∀ i, x ∈ closure (interior (chamberField code312 i)) :=
  ⟨locallyGood_code312, by decide, by decide, _, single_mem_closure_code312⟩

end NeuralCodes
