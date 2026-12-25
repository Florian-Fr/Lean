module

public import TopComb.NeuralIdeal.Basic

/-!
# Receptive field relations and neural ideals

Let `C` be the code of receptive fields `U_i` in a stimulus space `X`. Membership of a polynomial
in the neural ideal `J_C` or in the ideal `I(C)` of all polynomials that vanish on `C` expresses a
relation between the receptive fields. The relations of types 1 to 3 are due to C. Curto,
V. Itskov, A. Veliz-Cuba and N. Youngs, those of types 4 to 6 to R. Garcia, L. García Puente and
coauthors. The equivalences for types 4 to 6 and the codes for which the implications of type 4 to
6 cannot be reversed are from A. Morvant, *Strengthening relationships between neural ideals and
receptive fields* (2018, arXiv:1803.03204).

All statements are instances of `TopComb.NeuralIdeal.mem_neuralIdeal_iff`: the polynomials have
degree at most one in every variable, hence lie in `J_C` if and only if they vanish on `C`.

## Main results

* `TopComb.NeuralIdeal.prod_mem_neuralIdeal_iff`,
  `TopComb.NeuralIdeal.pseudomonomial_mem_neuralIdeal_iff_subset`,
  `TopComb.NeuralIdeal.prod_one_sub_mem_neuralIdeal_iff`: types 1, 2 and 3.
* `TopComb.NeuralIdeal.add_mem_neuralIdeal_iff`, `TopComb.NeuralIdeal.sum_mem_neuralIdeal_iff`,
  `TopComb.NeuralIdeal.sum_add_one_mem_neuralIdeal_iff`: the equivalences of types 4, 5 and 6.
* `TopComb.NeuralIdeal.exists_type_four_converse_fails` and its analogues for types 5 and 6.
-/

@[expose] public section

open MvPolynomial Finset

namespace TopComb.NeuralIdeal

variable {ι E : Type*}

/-- The points of the stimulus space `X` that lie in `U_i` for all `i ∈ σ` and in no `U_j` with
`j ∈ τ`. -/
def fieldRegion (X : Set E) (U : ι → Set E) (σ τ : Finset ι) : Set E :=
  {x | x ∈ X ∧ (∀ i ∈ σ, x ∈ U i) ∧ ∀ j ∈ τ, x ∉ U j}

theorem mem_fieldRegion {X : Set E} {U : ι → Set E} {σ τ : Finset ι} {x : E} :
    x ∈ fieldRegion X U σ τ ↔ x ∈ X ∧ (∀ i ∈ σ, x ∈ U i) ∧ ∀ j ∈ τ, x ∉ U j := Iff.rfl

variable [Fintype ι] {X : Set E} {U : ι → Set E}

open Classical in
/-- The word of the point `x`: the set of all `i` with `x ∈ U_i`. -/
noncomputable def wordAt (U : ι → Set E) (x : E) : Finset ι :=
  Finset.univ.filter fun i => x ∈ U i

theorem mem_wordAt {x : E} {i : ι} : i ∈ wordAt U x ↔ x ∈ U i := by
  simp [wordAt]

theorem forall_mem_fieldCode {P : Finset ι → Prop} :
    (∀ c ∈ fieldCode X U, P c) ↔ ∀ x ∈ X, P (wordAt U x) := by
  refine ⟨fun h x hx => h _ ⟨x, hx, fun _ => mem_wordAt⟩, ?_⟩
  rintro h c ⟨x, hx, hc⟩
  have : c = wordAt U x := Finset.ext fun i => (hc i).trans mem_wordAt.symm
  exact this ▸ h x hx

theorem mem_vanishingIdeal_fieldCode {f : MvPolynomial ι (ZMod 2)} :
    f ∈ vanishingIdeal (fieldCode X U) ↔ ∀ x ∈ X, evalWord (wordAt U x) f = 0 :=
  mem_vanishingIdeal.trans forall_mem_fieldCode

theorem evalWord_wordAt_pseudomonomial {x : E} (hx : x ∈ X) {σ τ : Finset ι} :
    evalWord (wordAt U x) (pseudomonomial σ τ) = 1 ↔ x ∈ fieldRegion X U σ τ := by
  rw [evalWord_pseudomonomial_eq_one, mem_fieldRegion, Finset.disjoint_left]
  simp [Finset.subset_iff, mem_wordAt, hx]

/-! ### Types 1 to 3 -/

/-- A product `∏_{i ∈ σ} x_i ∏_{j ∈ τ} (1 - x_j)` vanishes on the code if and only if the
corresponding region is empty. -/
theorem pseudomonomial_mem_vanishingIdeal_fieldCode_iff {σ τ : Finset ι} :
    pseudomonomial σ τ ∈ vanishingIdeal (fieldCode X U) ↔ fieldRegion X U σ τ = ∅ := by
  rw [mem_vanishingIdeal_fieldCode, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · have h1 := (evalWord_wordAt_pseudomonomial hx.1).mpr hx
    rw [h x hx.1] at h1
    exact zero_ne_one h1
  · by_contra h0
    exact h x ((evalWord_wordAt_pseudomonomial hx).mp (ne_zero_iff_eq_one.mp h0))

variable [DecidableEq ι]

theorem pseudomonomial_mem_neuralIdeal_fieldCode_iff {σ τ : Finset ι} (h : Disjoint σ τ) :
    pseudomonomial σ τ ∈ neuralIdeal (fieldCode X U) ↔ fieldRegion X U σ τ = ∅ :=
  (mem_neuralIdeal_iff_mem_vanishingIdeal (pseudomonomial_mem_multilinear h)).trans
    pseudomonomial_mem_vanishingIdeal_fieldCode_iff

/-- **Type 1**, Proposition 2.5 of arXiv:1803.03204: `∏_{i ∈ σ} x_i ∈ J_C` if and only if the
receptive fields `U_i`, `i ∈ σ`, have no common point in `X`. -/
theorem prod_mem_neuralIdeal_iff {σ : Finset ι} :
    ∏ i ∈ σ, MvPolynomial.X i ∈ neuralIdeal (fieldCode X U) ↔ X ∩ ⋂ i ∈ σ, U i = ∅ := by
  have := pseudomonomial_mem_neuralIdeal_fieldCode_iff (X := X) (U := U)
    (disjoint_empty_right σ)
  rw [pseudomonomial, Finset.prod_empty, mul_one] at this
  rw [this]
  congr! 1
  ext x
  simp [mem_fieldRegion]

/-- **Type 2**, Proposition 2.5 of arXiv:1803.03204: `∏_{i ∈ σ} x_i ∏_{j ∈ τ} (1 - x_j) ∈ J_C` if
and only if the intersection of the `U_i`, `i ∈ σ`, is contained in the union of the `U_j`,
`j ∈ τ`. The printed statement does not mention that `σ` and `τ` are disjoint, which is part of
the definition of a pseudomonomial. -/
theorem pseudomonomial_mem_neuralIdeal_iff_subset {σ τ : Finset ι} (h : Disjoint σ τ) :
    pseudomonomial σ τ ∈ neuralIdeal (fieldCode X U) ↔ X ∩ ⋂ i ∈ σ, U i ⊆ ⋃ j ∈ τ, U j := by
  rw [pseudomonomial_mem_neuralIdeal_fieldCode_iff h, Set.eq_empty_iff_forall_notMem]
  simp only [mem_fieldRegion, Set.subset_def, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
  refine forall_congr' fun x => ⟨fun h h' => ?_, ?_⟩
  · by_contra! hcon
    exact h ⟨h'.1, h'.2, hcon⟩
  · rintro h ⟨h1, h2, h3⟩
    obtain ⟨j, hj, hx⟩ := h ⟨h1, h2⟩
    exact h3 j hj hx

/-- **Type 3**, Proposition 2.5 of arXiv:1803.03204: `∏_{j ∈ τ} (1 - x_j) ∈ J_C` if and only if the
receptive fields `U_j`, `j ∈ τ`, cover `X`. -/
theorem prod_one_sub_mem_neuralIdeal_iff {τ : Finset ι} :
    ∏ j ∈ τ, (1 - MvPolynomial.X j) ∈ neuralIdeal (fieldCode X U) ↔ X ⊆ ⋃ j ∈ τ, U j := by
  have := pseudomonomial_mem_neuralIdeal_iff_subset (X := X) (U := U) (disjoint_empty_left τ)
  rw [pseudomonomial, Finset.prod_empty, one_mul] at this
  rw [this]
  simp

/-! ### Type 4 -/

omit [DecidableEq ι] in
/-- **Type 4 for `I(C)`**, Corollary 4.4 of arXiv:1803.03204: for arbitrary index sets the sum of
two products `∏ x_i ∏ (1 - x_j)` vanishes on the code if and only if the two regions agree. -/
theorem add_mem_vanishingIdeal_iff {σ₁ τ₁ σ₂ τ₂ : Finset ι} :
    pseudomonomial σ₁ τ₁ + pseudomonomial σ₂ τ₂ ∈ vanishingIdeal (fieldCode X U) ↔
      fieldRegion X U σ₁ τ₁ = fieldRegion X U σ₂ τ₂ := by
  have key : ∀ a b : ZMod 2, a + b = 0 ↔ (a = 1 ↔ b = 1) := by decide
  rw [mem_vanishingIdeal_fieldCode, Set.ext_iff]
  refine ⟨fun h x => ?_, fun h x hx => ?_⟩
  · by_cases hx : x ∈ X
    · have := h x hx
      rwa [map_add, key, evalWord_wordAt_pseudomonomial hx,
        evalWord_wordAt_pseudomonomial hx] at this
    · exact ⟨fun h => absurd h.1 hx, fun h => absurd h.1 hx⟩
  · rw [map_add, key, evalWord_wordAt_pseudomonomial hx, evalWord_wordAt_pseudomonomial hx]
    exact h x

/-- **Type 4 for `J_C`**, after Theorem 4.1 of arXiv:1803.03204: the sum of two pseudomonomials lies
in `J_C` if and only if the two regions agree. In the source `σ₁ ∪ σ₂` and `τ₁ ∪ τ₂` are
disjoint; here `σ₁`, `τ₁` are disjoint and `σ₂`, `τ₂` are disjoint. -/
theorem add_mem_neuralIdeal_iff {σ₁ τ₁ σ₂ τ₂ : Finset ι} (h₁ : Disjoint σ₁ τ₁)
    (h₂ : Disjoint σ₂ τ₂) :
    pseudomonomial σ₁ τ₁ + pseudomonomial σ₂ τ₂ ∈ neuralIdeal (fieldCode X U) ↔
      fieldRegion X U σ₁ τ₁ = fieldRegion X U σ₂ τ₂ :=
  (mem_neuralIdeal_iff_mem_vanishingIdeal (Submodule.add_mem _ (pseudomonomial_mem_multilinear h₁)
    (pseudomonomial_mem_multilinear h₂))).trans add_mem_vanishingIdeal_iff

/-- The implication of type 4, Proposition 2.6 of arXiv:1803.03204, for arbitrary index sets. -/
theorem fieldRegion_eq_of_add_mem_neuralIdeal {σ₁ τ₁ σ₂ τ₂ : Finset ι}
    (h : pseudomonomial σ₁ τ₁ + pseudomonomial σ₂ τ₂ ∈ neuralIdeal (fieldCode X U)) :
    fieldRegion X U σ₁ τ₁ = fieldRegion X U σ₂ τ₂ :=
  add_mem_vanishingIdeal_iff.mp (neuralIdeal_le_vanishingIdeal _ h)

/-! ### Type 5 -/

omit [Fintype ι] in
theorem evalWord_sum (c s : Finset ι) :
    evalWord c (∑ i ∈ s, MvPolynomial.X i) = ((s ∩ c).card : ZMod 2) := by
  simp only [map_sum, evalWord_X, Finset.sum_boole, Finset.filter_mem_eq_inter]

omit [Fintype ι] in
theorem evalWord_sum_eq_zero {c s : Finset ι} :
    evalWord c (∑ i ∈ s, MvPolynomial.X i) = 0 ↔ Even (s ∩ c).card := by
  rw [evalWord_sum, ZMod.natCast_eq_zero_iff_even]

omit [Fintype ι] [DecidableEq ι] in
theorem sum_mem_multilinear (s : Finset ι) :
    ∑ i ∈ s, (MvPolynomial.X i : MvPolynomial ι (ZMod 2)) ∈ multilinear ι :=
  Submodule.sum_mem _ fun i _ => X_mem_multilinear i

/-- **Type 5 for `I(C)`**, Theorem 4.2 of arXiv:1803.03204: `∑_{i ∈ s} x_i` vanishes on the code if
and only if, for every subset `σ ⊆ s` with an odd number of elements, the intersection of the
`U_i`, `i ∈ σ`, is contained in the union of the `U_j`, `j ∈ s \ σ`. -/
theorem sum_mem_vanishingIdeal_iff {s : Finset ι} :
    ∑ i ∈ s, MvPolynomial.X i ∈ vanishingIdeal (fieldCode X U) ↔
      ∀ σ ⊆ s, Odd σ.card → X ∩ ⋂ i ∈ σ, U i ⊆ ⋃ j ∈ s \ σ, U j := by
  simp only [mem_vanishingIdeal_fieldCode, evalWord_sum_eq_zero]
  constructor
  · rintro h σ hσ hodd x ⟨hx, hxσ⟩
    have hsub : σ ⊆ s ∩ wordAt U x := fun i hi =>
      Finset.mem_inter.mpr ⟨hσ hi, mem_wordAt.mpr (Set.mem_iInter₂.mp hxσ i hi)⟩
    obtain ⟨j, hj, hjσ⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,
      fun he => Nat.not_even_iff_odd.mpr hodd (he ▸ h x hx)⟩)
    obtain ⟨hjs, hjx⟩ := Finset.mem_inter.mp hj
    exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_sdiff.mpr ⟨hjs, hjσ⟩, mem_wordAt.mp hjx⟩
  · intro h x hx
    by_contra hodd
    obtain ⟨j, hj, hjx⟩ := Set.mem_iUnion₂.mp (h (s ∩ wordAt U x) Finset.inter_subset_left
      (Nat.not_even_iff_odd.mp hodd) ⟨hx, Set.mem_iInter₂.mpr fun i hi =>
        mem_wordAt.mp (Finset.mem_inter.mp hi).2⟩)
    obtain ⟨hjs, hjn⟩ := Finset.mem_sdiff.mp hj
    exact hjn (Finset.mem_inter.mpr ⟨hjs, mem_wordAt.mpr hjx⟩)

/-- **Type 5 for `J_C`**, Theorem 4.1 of arXiv:1803.03204: `∑_{i ∈ s} x_i ∈ J_C` if and only if, for
every subset `σ ⊆ s` with an odd number of elements, the intersection of the `U_i`, `i ∈ σ`, is
contained in the union of the `U_j`, `j ∈ s \ σ`. -/
theorem sum_mem_neuralIdeal_iff {s : Finset ι} :
    ∑ i ∈ s, MvPolynomial.X i ∈ neuralIdeal (fieldCode X U) ↔
      ∀ σ ⊆ s, Odd σ.card → X ∩ ⋂ i ∈ σ, U i ⊆ ⋃ j ∈ s \ σ, U j :=
  (mem_neuralIdeal_iff_mem_vanishingIdeal (sum_mem_multilinear s)).trans
    sum_mem_vanishingIdeal_iff

/-- The implication of type 5, Proposition 2.6 of arXiv:1803.03204. -/
theorem subset_of_sum_mem_neuralIdeal {s : Finset ι}
    (h : ∑ i ∈ s, MvPolynomial.X i ∈ neuralIdeal (fieldCode X U)) :
    (∀ k ∈ s, X ∩ U k ⊆ ⋃ j ∈ s.erase k, U j) ∧ (Odd s.card → X ∩ ⋂ i ∈ s, U i = ∅) := by
  rw [sum_mem_neuralIdeal_iff] at h
  constructor
  · intro k hk
    simpa [Finset.sdiff_singleton_eq_erase] using h {k} (Finset.singleton_subset_iff.mpr hk)
      (by simp)
  · intro hodd
    simpa using h s subset_rfl hodd

/-- **Theorem 3.3 of arXiv:1803.03204, type 5.** For at most three summands the implication of type
5 can be reversed. -/
theorem sum_mem_neuralIdeal_iff_of_card_le_three {s : Finset ι} (hs : s.card ≤ 3) :
    ∑ i ∈ s, MvPolynomial.X i ∈ neuralIdeal (fieldCode X U) ↔
      (∀ k ∈ s, X ∩ U k ⊆ ⋃ j ∈ s.erase k, U j) ∧
        (Odd s.card → X ∩ ⋂ i ∈ s, U i = ∅) := by
  refine ⟨subset_of_sum_mem_neuralIdeal, fun ⟨h1, h2⟩ => sum_mem_neuralIdeal_iff.mpr
    fun σ hσ hodd => ?_⟩
  have hle := Finset.card_le_card hσ
  have : σ.card = 1 ∨ σ.card = 3 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  rcases this with h | h
  · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp h
    simpa [Finset.sdiff_singleton_eq_erase] using h1 k (hσ (Finset.mem_singleton_self k))
  · have he : σ = s := Finset.eq_of_subset_of_card_le hσ (by omega)
    subst he
    rw [h2 hodd]
    exact Set.empty_subset _

/-! ### Type 6 -/

omit [DecidableEq ι] in
/-- The implication of type 6 for `I(C)`: if `∑_{i ∈ s} x_i + 1` vanishes on the code, then the
receptive fields `U_i`, `i ∈ s`, cover `X`. -/
theorem subset_iUnion_of_sum_add_one_mem {s : Finset ι}
    (h : ∑ i ∈ s, MvPolynomial.X i + 1 ∈ vanishingIdeal (fieldCode X U)) :
    X ⊆ ⋃ i ∈ s, U i := by
  classical
  intro x hx
  have h1 := mem_vanishingIdeal_fieldCode.mp h x hx
  by_contra hcon
  have h0 : s ∩ wordAt U x = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
    obtain ⟨his, hix⟩ := Finset.mem_inter.mp hi
    exact hcon (Set.mem_iUnion₂.mpr ⟨i, his, mem_wordAt.mp hix⟩)
  rw [map_add, evalWord_sum, h0, map_one] at h1
  simp at h1

omit [DecidableEq ι] in
/-- **Type 6 for `I(C)`**, Theorem 4.2 of arXiv:1803.03204: if the receptive fields `U_i`, `i ∈ s`,
are pairwise disjoint in `X`, then `∑_{i ∈ s} x_i + 1` vanishes on the code if and only if they
cover `X`. -/
theorem sum_add_one_mem_vanishingIdeal_iff {s : Finset ι}
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → X ∩ (U i ∩ U j) = ∅) :
    ∑ i ∈ s, MvPolynomial.X i + 1 ∈ vanishingIdeal (fieldCode X U) ↔ X ⊆ ⋃ i ∈ s, U i := by
  classical
  refine ⟨subset_iUnion_of_sum_add_one_mem, fun h => ?_⟩
  refine mem_vanishingIdeal_fieldCode.mpr fun x hx => ?_
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (h hx)
  have h1 : s ∩ wordAt U x = {i} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_inter.mpr ⟨hi, mem_wordAt.mpr hxi⟩, fun j hj => ?_⟩
    obtain ⟨hjs, hjx⟩ := Finset.mem_inter.mp hj
    by_contra hne
    exact Set.eq_empty_iff_forall_notMem.mp (hdisj j hjs i hi hne) x ⟨hx, mem_wordAt.mp hjx, hxi⟩
  rw [map_add, evalWord_sum, h1, map_one, Finset.card_singleton]
  decide

/-- **Type 6 for `J_C`**, Theorem 4.1 of arXiv:1803.03204: if the receptive fields `U_i`, `i ∈ s`,
are pairwise disjoint in `X`, then `∑_{i ∈ s} x_i + 1 ∈ J_C` if and only if they cover `X`. -/
theorem sum_add_one_mem_neuralIdeal_iff {s : Finset ι}
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → X ∩ (U i ∩ U j) = ∅) :
    ∑ i ∈ s, MvPolynomial.X i + 1 ∈ neuralIdeal (fieldCode X U) ↔ X ⊆ ⋃ i ∈ s, U i :=
  (mem_neuralIdeal_iff_mem_vanishingIdeal (Submodule.add_mem _ (sum_mem_multilinear s)
    isPseudomonomial_one.mem_multilinear)).trans (sum_add_one_mem_vanishingIdeal_iff hdisj)

/-- The implication of type 6, Proposition 2.6 of arXiv:1803.03204. -/
theorem subset_iUnion_of_sum_add_one_mem_neuralIdeal {s : Finset ι}
    (h : ∑ i ∈ s, MvPolynomial.X i + 1 ∈ neuralIdeal (fieldCode X U)) : X ⊆ ⋃ i ∈ s, U i :=
  subset_iUnion_of_sum_add_one_mem (neuralIdeal_le_vanishingIdeal _ h)

/-! ### The implications of types 4 to 6 cannot be reversed -/

omit [Fintype ι] [DecidableEq ι] in
/-- Every code is the code of receptive fields: its stimulus space is the code itself, and `U_i`
consists of the codewords that contain `i`. -/
theorem fieldCode_words (C : Set (Finset ι)) : fieldCode C (fun i => {c | i ∈ c}) = C := by
  ext c
  constructor
  · rintro ⟨d, hd, h⟩
    exact Finset.ext h ▸ hd
  · exact fun hc => ⟨c, hc, fun _ => Iff.rfl⟩

omit [DecidableEq ι] in
theorem wordAt_words (c : Finset ι) : wordAt (fun i => {c | i ∈ c}) c = c :=
  Finset.ext fun _ => mem_wordAt

/-- **Theorem 3.2 of arXiv:1803.03204, type 4.** For the code of all words on two neurons and
`σ₁ = τ₁ = {0}`, `σ₂ = τ₂ = {1}`, both regions are empty, but the polynomial
`x₀(1 - x₀) + x₁(1 - x₁)` does not lie in `J_C = 0`. -/
theorem exists_type_four_converse_fails :
    ∃ (X : Set (Finset (Fin 2))) (U : Fin 2 → Set (Finset (Fin 2))) (σ₁ τ₁ σ₂ τ₂ : Finset (Fin 2)),
      fieldRegion X U σ₁ τ₁ = fieldRegion X U σ₂ τ₂ ∧
        pseudomonomial σ₁ τ₁ + pseudomonomial σ₂ τ₂ ∉ neuralIdeal (fieldCode X U) := by
  refine ⟨Set.univ, fun i => {c | i ∈ c}, {0}, {0}, {1}, {1}, ?_, ?_⟩
  · ext c
    simp [mem_fieldRegion]
  · rw [fieldCode_words, neuralIdeal_univ, Ideal.mem_bot]
    intro h
    -- substitute zero for `x₁`
    have := congrArg (aeval fun i : Fin 2 => if i = 0 then
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)) else 0) h
    simp only [pseudomonomial, Finset.prod_singleton, map_add, map_mul, map_sub, map_one, aeval_X,
      ite_true, one_ne_zero, ite_false, zero_mul, add_zero, map_zero] at this
    exact mul_ne_zero (X_ne_zero 0) (prime_one_sub_X 0).ne_zero this

/-- **Lemma 3.1 of arXiv:1803.03204, type 5 with an even number of summands.** The code
`{∅, 12, 13, 14, 123}` with `s = {1, 2, 3, 4}`, where the neurons are numbered from zero. The
polynomial does not lie in the larger ideal `I(C)`, hence not in `J_C`. -/
theorem exists_type_five_converse_fails_even :
    ∃ (X : Set (Finset (Fin 4))) (U : Fin 4 → Set (Finset (Fin 4))) (s : Finset (Fin 4)),
      Even s.card ∧ (∀ k ∈ s, X ∩ U k ⊆ ⋃ j ∈ s.erase k, U j) ∧
        ∑ i ∈ s, MvPolynomial.X i ∉ vanishingIdeal (fieldCode X U) := by
  refine ⟨(({∅, {0, 1}, {0, 2}, {0, 3}, {0, 1, 2}} : Finset (Finset (Fin 4))) : Set _),
    fun i => {c | i ∈ c}, Finset.univ, by decide, ?_, ?_⟩
  · intro k _ x ⟨hx, hk⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hk ⊢
    rw [Finset.mem_coe] at hx
    revert k x
    decide
  · intro h
    have := mem_vanishingIdeal_fieldCode.mp h {0, 1, 2} (by simp)
    rw [wordAt_words, evalWord_sum_eq_zero] at this
    revert this
    decide

/-- **Lemma 3.1 of arXiv:1803.03204, type 5 with an odd number of summands.** The code
`{∅, 12, 13, 14, 123, 145}` with `s = {1, 2, 3, 4, 5}`, where the neurons are numbered from
zero. -/
theorem exists_type_five_converse_fails_odd :
    ∃ (X : Set (Finset (Fin 5))) (U : Fin 5 → Set (Finset (Fin 5))) (s : Finset (Fin 5)),
      Odd s.card ∧ (∀ k ∈ s, X ∩ U k ⊆ ⋃ j ∈ s.erase k, U j) ∧ X ∩ ⋂ i ∈ s, U i = ∅ ∧
        ∑ i ∈ s, MvPolynomial.X i ∉ vanishingIdeal (fieldCode X U) := by
  refine ⟨(({∅, {0, 1}, {0, 2}, {0, 3}, {0, 1, 2}, {0, 3, 4}} : Finset (Finset (Fin 5))) : Set _),
    fun i => {c | i ∈ c}, Finset.univ, by decide, ?_, ?_, ?_⟩
  · intro k _ x ⟨hx, hk⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hk ⊢
    rw [Finset.mem_coe] at hx
    revert k x
    decide
  · refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro x ⟨hx, hk⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hk
    rw [Finset.mem_coe] at hx
    revert x
    decide
  · intro h
    have := mem_vanishingIdeal_fieldCode.mp h {0, 1, 2} (by simp)
    rw [wordAt_words, evalWord_sum_eq_zero] at this
    revert this
    decide

/-- **Lemma 3.1 of arXiv:1803.03204, type 6.** The code `{1, 2, 12}` with `s = {1, 2}`, where the
neurons are numbered from zero. -/
theorem exists_type_six_converse_fails :
    ∃ (X : Set (Finset (Fin 2))) (U : Fin 2 → Set (Finset (Fin 2))) (s : Finset (Fin 2)),
      s.card = 2 ∧ X ⊆ ⋃ i ∈ s, U i ∧
        ∑ i ∈ s, MvPolynomial.X i + 1 ∉ vanishingIdeal (fieldCode X U) := by
  refine ⟨(({{0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) : Set _),
    fun i => {c | i ∈ c}, Finset.univ, by decide, ?_, ?_⟩
  · intro x hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    rw [Finset.mem_coe] at hx
    revert x
    decide
  · intro h
    have := mem_vanishingIdeal_fieldCode.mp h {0, 1} (by simp)
    rw [wordAt_words, map_add, map_one, evalWord_sum] at this
    revert this
    decide

omit [Fintype ι] [DecidableEq ι] in
/-- **Theorem 3.3 of arXiv:1803.03204, type 4.** For one neuron the implication of type 4 can be
reversed, for arbitrary index sets. -/
theorem add_mem_neuralIdeal_iff_of_unique {X : Set E} {U : Fin 1 → Set E}
    {σ₁ τ₁ σ₂ τ₂ : Finset (Fin 1)} :
    pseudomonomial σ₁ τ₁ + pseudomonomial σ₂ τ₂ ∈ neuralIdeal (fieldCode X U) ↔
      fieldRegion X U σ₁ τ₁ = fieldRegion X U σ₂ τ₂ := by
  refine ⟨fieldRegion_eq_of_add_mem_neuralIdeal, fun h => ?_⟩
  -- if the index sets of one product meet, then its region is empty
  have hempty : ∀ σ τ : Finset (Fin 1), ¬ Disjoint σ τ → fieldRegion X U σ τ = ∅ := by
    intro σ τ hd
    obtain ⟨i, hi, hj⟩ := Finset.not_disjoint_iff.mp hd
    exact Set.eq_empty_of_forall_notMem fun x hx => hx.2.2 i hj (hx.2.1 i hi)
  have hmeet : ∀ σ τ σ' τ' : Finset (Fin 1), ¬ Disjoint σ τ → σ' ⊆ σ ∧ τ' ⊆ τ := by decide
  -- a pseudomonomial with empty region divides the product
  have key : ∀ σ τ σ' τ' : Finset (Fin 1), ¬ Disjoint σ τ → Disjoint σ' τ' →
      fieldRegion X U σ τ = fieldRegion X U σ' τ' →
        pseudomonomial σ τ + pseudomonomial σ' τ' ∈ neuralIdeal (fieldCode X U) := by
    intro σ τ σ' τ' hd hd' he
    have hmem : pseudomonomial σ' τ' ∈ neuralIdeal (fieldCode X U) :=
      (pseudomonomial_mem_neuralIdeal_fieldCode_iff hd').mpr (he ▸ hempty σ τ hd)
    obtain ⟨h1, h2⟩ := hmeet σ τ σ' τ' hd
    exact Ideal.add_mem _ (Ideal.mem_of_dvd _ (mul_dvd_mul (Finset.prod_dvd_prod_of_subset _ _ _ h1)
      (Finset.prod_dvd_prod_of_subset _ _ _ h2)) hmem) hmem
  by_cases h₁ : Disjoint σ₁ τ₁ <;> by_cases h₂ : Disjoint σ₂ τ₂
  · exact (add_mem_neuralIdeal_iff h₁ h₂).mpr h
  · rw [add_comm]
    exact key _ _ _ _ h₂ h₁ h.symm
  · exact key _ _ _ _ h₁ h₂ h
  · have h1 := hmeet σ₁ τ₁ σ₂ τ₂ h₁
    have h2 := hmeet σ₂ τ₂ σ₁ τ₁ h₂
    rw [h1.1.antisymm h2.1, h1.2.antisymm h2.2, CharTwo.add_self_eq_zero]
    exact Ideal.zero_mem _

end TopComb.NeuralIdeal
