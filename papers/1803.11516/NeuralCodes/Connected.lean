module

public import NeuralCodes.GoodRealization
public import NeuralCodes.Collapse

/-!
# Connected codes and explicit realizations

Definition 2.3(3) calls a code connected if it has a realization by connected open sets. Here a
connected set is a preconnected one (`IsPreconnected`), so that an empty receptive field counts as
connected. Proposition 2.19 says that every good-cover code is connected
(`NeuralCodes.Code.IsGoodCover.isConnected`) and that the code `{124, 134, 234, 14, 24, 34, ∅}` is
connected but not a good-cover code (`NeuralCodes.proposition_2_19`).

The realization of `{124, 134, 234, 14, 24, 34, ∅}` here uses three open half-planes of `ℝ²`
that meet pairwise but not all three, as the fields of `1, 2, 3`, and their union as the field
of `4`. The paper takes interiors of unions of closed regions of a planar figure instead; any
realization by connected open sets suffices.

The section on Examples 2.4 and 2.10 gives realizations by open boxes: the codes of
Example 2.4 (`NeuralCodes.example_2_4`) and Example 2.10 (`NeuralCodes.example_2_10`) are convex.

## Main statements

* `NeuralCodes.Code.IsConnected`: Definition 2.3(3).
* `NeuralCodes.proposition_2_19`: Proposition 2.19.
* `NeuralCodes.example_2_4`, `NeuralCodes.example_2_10`: Examples 2.4 and 2.10.
-/

@[expose] public section

open Set PreAbstractSimplicialComplex

namespace NeuralCodes

/-- **Definition 2.3(3).** A code is connected if it has a realization by connected open sets;
the empty set counts as connected. -/
def Code.IsConnected {n : ℕ} (C : Code n) : Prop :=
  ∃ (d : ℕ) (R : Realization C d), ∀ i, IsOpen (R.U i) ∧ IsPreconnected (R.U i)

/-- **Proposition 2.19, first part.** Every good-cover code is connected: a nonempty receptive
field of a good cover is contractible, hence connected. -/
theorem Code.IsGoodCover.isConnected {n : ℕ} {C : Code n} (h : C.IsGoodCover) :
    C.IsConnected := by
  obtain ⟨d, R, hopen, hgood⟩ := h
  refine ⟨d, R, fun i => ⟨hopen i, ?_⟩⟩
  rcases (R.U i).eq_empty_or_nonempty with he | hne
  · rw [he]
    exact isPreconnected_empty
  · have hi : ⋂ j ∈ ({i} : Finset (Fin n)), R.U j = R.U i := by simp
    have hc := hgood {i} (Finset.singleton_nonempty i) (hi ▸ hne)
    rw [hi] at hc
    exact isPreconnected_iff_preconnectedSpace.mpr inferInstance

/-- A realization with stimulus space `ℝ^d`, from receptive fields given by a function `f` that
lists the fields containing each point. -/
def Realization.ofCodeFun {n d : ℕ} (C : Code n) (U : Fin n → Set (E d))
    (f : E d → Finset (Fin n)) (hf : ∀ x i, x ∈ U i ↔ i ∈ f x)
    (hC : ∀ σ, σ ∈ C ↔ ∃ x, f x = σ) : Realization C d where
  X := univ
  U := U
  subset _ := subset_univ _
  code σ := by
    rw [hC]
    simp only [mem_univ, true_and]
    refine exists_congr fun x => ?_
    rw [← Finset.coe_inj]
    have : {i | x ∈ U i} = (f x : Set (Fin n)) := by
      ext i
      simp [hf]
    rw [this]

/-! ### The code `{124, 134, 234, 14, 24, 34, ∅}` -/

/-- The code `{124, 134, 234, 14, 24, 34, ∅}` of Proposition 2.19, with the neurons
`1, 2, 3, 4` written `0, 1, 2, 3`. -/
def example219 : Code 4 :=
  {{0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 3}, {1, 3}, {2, 3}, ∅}

open Classical in
/-- The fields containing a point of `ℝ²` in the realization of `example219`: the half-planes
`x₀ < 0`, `x₁ < 0` and `x₀ + x₁ > 1` for `1, 2, 3`, and their union for `4`. -/
noncomputable def code219 (x : E 2) : Finset (Fin 4) :=
  (if x 0 < 0 then {0, 3} else ∅) ∪ (if x 1 < 0 then {1, 3} else ∅) ∪
    (if 1 < x 0 + x 1 then {2, 3} else ∅)

/-- The receptive fields of the realization of `example219`. -/
def field219 (i : Fin 4) : Set (E 2) :=
  {x | i ∈ code219 x}

theorem field219_zero : field219 0 = {x | x 0 < 0} := by
  ext x
  by_cases h1 : x 0 < 0 <;> by_cases h2 : x 1 < 0 <;> by_cases h3 : 1 < x 0 + x 1 <;>
    simp [field219, code219, h1, h2, h3]

theorem field219_one : field219 1 = {x | x 1 < 0} := by
  ext x
  by_cases h1 : x 0 < 0 <;> by_cases h2 : x 1 < 0 <;> by_cases h3 : 1 < x 0 + x 1 <;>
    simp [field219, code219, h1, h2, h3]

theorem field219_two : field219 2 = {x | 1 < x 0 + x 1} := by
  ext x
  by_cases h1 : x 0 < 0 <;> by_cases h2 : x 1 < 0 <;> by_cases h3 : 1 < x 0 + x 1 <;>
    simp [field219, code219, h1, h2, h3]

theorem field219_three : field219 3 = field219 0 ∪ field219 1 ∪ field219 2 := by
  rw [field219_zero, field219_one, field219_two]
  ext x
  by_cases h1 : x 0 < 0 <;> by_cases h2 : x 1 < 0 <;> by_cases h3 : 1 < x 0 + x 1 <;>
    simp [field219, code219, h1, h2, h3]

theorem isOpen_field219_of_ne {i : Fin 4} (hi : i ≠ 3) :
    IsOpen (field219 i) ∧ Convex ℝ (field219 i) := by
  fin_cases i
  · change IsOpen (field219 0) ∧ Convex ℝ (field219 0)
    rw [field219_zero]
    exact ⟨isOpen_lt (by fun_prop) continuous_const,
      convex_halfSpace_lt (f := fun x : E 2 => x 0) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0⟩
  · change IsOpen (field219 1) ∧ Convex ℝ (field219 1)
    rw [field219_one]
    exact ⟨isOpen_lt (by fun_prop) continuous_const,
      convex_halfSpace_lt (f := fun x : E 2 => x 1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0⟩
  · change IsOpen (field219 2) ∧ Convex ℝ (field219 2)
    rw [field219_two]
    refine ⟨isOpen_lt continuous_const (by fun_prop), ?_⟩
    exact convex_halfSpace_gt (f := fun x : E 2 => x 0 + x 1)
      ⟨fun x y => by simp only [PiLp.add_apply]; ring, fun c x => by
        simp only [PiLp.smul_apply, smul_eq_mul]; ring⟩ 1
  · exact absurd rfl hi

/-- The point `(a, b)` of `ℝ²`. -/
noncomputable def pt (a b : ℝ) : E 2 :=
  WithLp.toLp 2 ![a, b]

@[simp] theorem pt_zero (a b : ℝ) : pt a b 0 = a := rfl

@[simp] theorem pt_one (a b : ℝ) : pt a b 1 = b := rfl

theorem isOpen_isPreconnected_field219 (i : Fin 4) :
    IsOpen (field219 i) ∧ IsPreconnected (field219 i) := by
  by_cases hi : i = 3
  · subst hi
    have h0 := isOpen_field219_of_ne (i := 0) (by decide)
    have h1 := isOpen_field219_of_ne (i := 1) (by decide)
    have h2 := isOpen_field219_of_ne (i := 2) (by decide)
    rw [field219_three]
    refine ⟨(h0.1.union h1.1).union h2.1, ?_⟩
    refine IsPreconnected.union (pt (-1) 3) ?_ ?_ ?_ h2.2.isPreconnected
    · refine Or.inl ?_
      rw [field219_zero]
      norm_num
    · rw [field219_two]
      norm_num
    · refine IsPreconnected.union (pt (-1) (-1)) ?_ ?_ h0.2.isPreconnected h1.2.isPreconnected
      · rw [field219_zero]
        norm_num
      · rw [field219_one]
        norm_num
  · exact ⟨(isOpen_field219_of_ne hi).1, (isOpen_field219_of_ne hi).2.isPreconnected⟩

theorem code219_mem (x : E 2) : code219 x ∈ example219 := by
  by_cases h1 : x 0 < 0 <;> by_cases h2 : x 1 < 0 <;> by_cases h3 : 1 < x 0 + x 1
  · exfalso
    linarith
  all_goals simp only [code219, h1, h2, h3, ite_true, ite_false]; decide

theorem exists_code219_eq {σ : Finset (Fin 4)} (hσ : σ ∈ example219) :
    ∃ x, code219 x = σ := by
  simp only [example219, Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨pt (-1) (-1), by norm_num [code219]; decide⟩
  · exact ⟨pt (-1) 3, by norm_num [code219]; decide⟩
  · exact ⟨pt 3 (-1), by norm_num [code219]; decide⟩
  · exact ⟨pt (-1) 0, by norm_num [code219]⟩
  · exact ⟨pt 0 (-1), by norm_num [code219]⟩
  · exact ⟨pt 1 1, by norm_num [code219]⟩
  · exact ⟨pt 0 0, by norm_num [code219]⟩

/-- A realization of `example219` by connected open sets in `ℝ²`. -/
noncomputable def realization219 : Realization example219 2 :=
  Realization.ofCodeFun example219 field219 code219 (fun _ _ => Iff.rfl) fun _ =>
    ⟨exists_code219_eq, fun ⟨x, hx⟩ => hx ▸ code219_mem x⟩

theorem example219_isConnected : example219.IsConnected :=
  ⟨2, realization219, isOpen_isPreconnected_field219⟩

/-- The link of `4` in `Δ(example219)` is the boundary of the triangle `123`. -/
theorem link_example219 :
    link example219.complex {3} = simplexBoundary ({0, 1, 2} : Finset (Fin 4)) := by
  refine SetLike.ext fun ρ => ?_
  rw [mem_link, mem_simplexBoundary, Code.mem_complex]
  revert ρ
  decide

/-- `4` is a mandatory face of `Δ(example219)` that is not a codeword, so `example219` is not
locally good. -/
theorem not_locallyGood_example219 : ¬ example219.LocallyGood := by
  rw [proposition_2_18]
  intro h
  have hm : ({3} : Finset (Fin 4)) ∈ mandatory example219.complex := by
    refine ⟨Code.mem_complex.mpr (by decide), ?_⟩
    rw [link_example219]
    exact (isCombinatorialSphere_simplexBoundary (n := 1) rfl).not_contractibleSpace
      (A := ⊤) (le_top _)
  exact absurd (h hm) (by decide)

/-- **Proposition 2.19.** Every good-cover code is connected, and
`{124, 134, 234, 14, 24, 34, ∅}` is a connected code that is not a good-cover code. -/
theorem proposition_2_19 :
    (∀ {n : ℕ} (C : Code n), C.IsGoodCover → C.IsConnected) ∧
      example219.IsConnected ∧ ¬ example219.IsGoodCover :=
  ⟨fun _ h => h.isConnected, example219_isConnected,
    fun h => not_locallyGood_example219 (theorem_3_13.mpr h)⟩

/-! ### Realizations by open boxes: Examples 2.4 and 2.10 -/

section Boxes

variable {n d : ℕ}

open Classical in
/-- The neurons whose interval `(lo i, hi i)` contains `t`. -/
noncomputable def ivCode (lo hi : Fin n → ℝ) (t : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => lo i < t ∧ t < hi i

theorem mem_ivCode {lo hi : Fin n → ℝ} {t : ℝ} {i : Fin n} :
    i ∈ ivCode lo hi t ↔ lo i < t ∧ t < hi i := by
  simp [ivCode]

/-- The open box `∏_k (lo k i, hi k i)` in `ℝ^d`. -/
def box (lo hi : Fin d → Fin n → ℝ) (i : Fin n) : Set (E d) :=
  {x | ∀ k, lo k i < x k ∧ x k < hi k i}

theorem box_eq_iInter (lo hi : Fin d → Fin n → ℝ) (i : Fin n) :
    box lo hi i = ⋂ k, ({x : E d | lo k i < x k} ∩ {x | x k < hi k i}) := by
  ext x
  simp [box]

theorem isOpen_box (lo hi : Fin d → Fin n → ℝ) (i : Fin n) : IsOpen (box lo hi i) := by
  rw [box_eq_iInter]
  exact isOpen_iInter_of_finite fun k =>
    (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)

theorem convex_box (lo hi : Fin d → Fin n → ℝ) (i : Fin n) : Convex ℝ (box lo hi i) := by
  rw [box_eq_iInter]
  refine convex_iInter fun k => ?_
  have hk : IsLinearMap ℝ fun x : E d => x k := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact (convex_halfSpace_gt hk _).inter (convex_halfSpace_lt hk _)

open Classical in
/-- The boxes containing a point. -/
noncomputable def boxCode (lo hi : Fin d → Fin n → ℝ) (x : E d) : Finset (Fin n) :=
  Finset.univ.filter fun i => x ∈ box lo hi i

theorem boxCode_one (lo hi : Fin 1 → Fin n → ℝ) (x : E 1) :
    boxCode lo hi x = ivCode (lo 0) (hi 0) (x 0) := by
  ext i
  simp [boxCode, box, mem_ivCode, Fin.forall_fin_one]

theorem boxCode_two (lo hi : Fin 2 → Fin n → ℝ) (x : E 2) :
    boxCode lo hi x = ivCode (lo 0) (hi 0) (x 0) ∩ ivCode (lo 1) (hi 1) (x 1) := by
  ext i
  simp [boxCode, box, mem_ivCode, Fin.forall_fin_two]

/-- A code whose codewords are exactly the sets of boxes containing a point of `ℝ^d` is
convex. -/
theorem isConvex_of_boxCode {C : Code n} (lo hi : Fin d → Fin n → ℝ)
    (hC : ∀ σ, σ ∈ C ↔ ∃ x, boxCode lo hi x = σ) : C.IsConvex :=
  ⟨d, Realization.ofCodeFun C (box lo hi) (boxCode lo hi) (fun _ _ => by simp [boxCode]) hC,
    fun i => ⟨isOpen_box lo hi i, convex_box lo hi i⟩⟩

end Boxes

/-- The point `t` of `ℝ¹`. -/
noncomputable def pt1 (t : ℝ) : E 1 :=
  WithLp.toLp 2 ![t]

@[simp] theorem pt1_zero (t : ℝ) : pt1 t 0 = t := rfl

/-- The code `{12, 23, 1, 2, 3, ∅}` of Example 2.10, with the neurons `1, 2, 3` written
`0, 1, 2`. -/
def example210 : Code 3 :=
  {{0, 1}, {1, 2}, {0}, {1}, {2}, ∅}

set_option linter.unusedSimpArgs false in
theorem ivCode_mem_example210 (t : ℝ) : ivCode ![0, 1, 3] ![2, 4, 5] t ∈ example210 := by
  have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  by_cases h1 : 0 < t <;> by_cases h2 : 1 < t <;> by_cases h3 : 3 < t <;>
    by_cases h4 : t < 2 <;> by_cases h5 : t < 4 <;> by_cases h6 : t < 5 <;>
    first
    | (exfalso; linarith)
    | (simp only [ivCode, hu, Finset.filter_insert, Finset.filter_singleton, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        h1, h2, h3, h4, h5, h6, and_true, and_false, ite_true, ite_false]; decide)

/-- **Example 2.10.** The code `{12, 23, 1, 2, 3, ∅}` is convex: it is realized by the open
intervals `(0, 2)`, `(1, 4)`, `(3, 5)`. -/
theorem example_2_10 : example210.IsConvex := by
  refine isConvex_of_boxCode (d := 1) (fun _ => ![0, 1, 3]) (fun _ => ![2, 4, 5]) fun σ => ?_
  simp only [boxCode_one]
  refine ⟨fun hσ => ?_, fun ⟨x, hx⟩ => hx ▸ ivCode_mem_example210 _⟩
  simp only [example210, Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨pt1 (3 / 2), by ext i; fin_cases i <;> norm_num [mem_ivCode]⟩
  · exact ⟨pt1 (7 / 2), by ext i; fin_cases i <;> norm_num [mem_ivCode]⟩
  · exact ⟨pt1 (1 / 2), by ext i; fin_cases i <;> norm_num [mem_ivCode]⟩
  · exact ⟨pt1 (5 / 2), by ext i; fin_cases i <;> norm_num [mem_ivCode]⟩
  · exact ⟨pt1 (9 / 2), by ext i; fin_cases i <;> norm_num [mem_ivCode]⟩
  · exact ⟨pt1 6, by ext i; fin_cases i <;> norm_num [mem_ivCode]⟩

/-- The code `{123, 234, 12, 23, 13, 24, 34, 1, 2, 3, 4, ∅}` of Example 2.4, with the neurons
`1, 2, 3, 4` written `0, 1, 2, 3`. -/
def example24 : Code 4 :=
  {{0, 1, 2}, {1, 2, 3}, {0, 1}, {1, 2}, {0, 2}, {1, 3}, {2, 3}, {0}, {1}, {2}, {3}, ∅}

set_option linter.unusedSimpArgs false in
/-- The codes of the first coordinate in the realization of `example24`. -/
theorem ivCode_example24_fst (t : ℝ) : ivCode ![0, 1, 1, 4] ![3, 6, 6, 7] t ∈
    ({{0}, {0, 1, 2}, {1, 2}, {1, 2, 3}, {3}, ∅} : Finset (Finset (Fin 4))) := by
  have hu : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  by_cases h1 : 0 < t <;> by_cases h2 : 1 < t <;> by_cases h3 : 4 < t <;>
    by_cases h4 : t < 3 <;> by_cases h5 : t < 6 <;> by_cases h6 : t < 7 <;>
    first
    | (exfalso; linarith)
    | (simp only [ivCode, hu, Finset.filter_insert, Finset.filter_singleton, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, h1, h2, h3, h4, h5, h6, and_true, and_false, ite_true, ite_false]; decide)

set_option linter.unusedSimpArgs false in
/-- The codes of the second coordinate in the realization of `example24`. -/
theorem ivCode_example24_snd (t : ℝ) : ivCode ![0, 0, 1, 0] ![3, 2, 3, 3] t ∈
    ({{0, 1, 3}, {0, 1, 2, 3}, {0, 2, 3}, ∅} : Finset (Finset (Fin 4))) := by
  have hu : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  by_cases h1 : 0 < t <;> by_cases h2 : 1 < t <;> by_cases h3 : t < 2 <;> by_cases h4 : t < 3 <;>
    first
    | (exfalso; linarith)
    | (simp only [ivCode, hu, Finset.filter_insert, Finset.filter_singleton, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, h1, h2, h3, h4, and_true, and_false, ite_true, ite_false]; decide)

/-- **Example 2.4.** The code `{123, 234, 12, 23, 13, 24, 34, 1, 2, 3, 4, ∅}` is convex: it is
realized by the open boxes `(0, 3) × (0, 3)`, `(1, 6) × (0, 2)`, `(1, 6) × (1, 3)` and
`(4, 7) × (0, 3)` in `ℝ²`. -/
theorem example_2_4 : example24.IsConvex := by
  refine isConvex_of_boxCode (d := 2) ![![0, 1, 1, 4], ![0, 0, 1, 0]]
    ![![3, 6, 6, 7], ![3, 2, 3, 3]] fun σ => ?_
  simp only [boxCode_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun hσ => ?_, fun ⟨x, hx⟩ => hx ▸ ?_⟩
  · simp only [example24, Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨pt 2 (3 / 2), by ext i; fin_cases i <;> norm_num [mem_ivCode]⟩
    · exact ⟨pt 5 (3 / 2), by ext i; fin_cases i <;> norm_num [mem_ivCode]⟩
    · exact ⟨pt 2 (1 / 2), by ext i; fin_cases i <;> norm_num [mem_ivCode]⟩
    · exact ⟨pt (7 / 2) (3 / 2), by ext i; fin_cases i <;> norm_num [mem_ivCode]⟩
    · exact ⟨pt 2 (5 / 2), by ext i; fin_cases i <;> norm_num [mem_ivCode]⟩
    · exact ⟨pt 5 (1 / 2), by ext i; fin_cases i <;> norm_num [mem_ivCode]⟩
    · exact ⟨pt 5 (5 / 2), by ext i; fin_cases i <;> norm_num [mem_ivCode]⟩
    · exact ⟨pt (1 / 2) (1 / 2), by ext i; fin_cases i <;> norm_num [mem_ivCode]⟩
    · exact ⟨pt (7 / 2) (1 / 2), by ext i; fin_cases i <;> norm_num [mem_ivCode]⟩
    · exact ⟨pt (7 / 2) (5 / 2), by ext i; fin_cases i <;> norm_num [mem_ivCode]⟩
    · exact ⟨pt (13 / 2) (3 / 2), by ext i; fin_cases i <;> norm_num [mem_ivCode]⟩
    · exact ⟨pt 10 0, by ext i; fin_cases i <;> norm_num [mem_ivCode]⟩
  · have key : ∀ p ∈ ({{0}, {0, 1, 2}, {1, 2}, {1, 2, 3}, {3}, ∅} : Finset (Finset (Fin 4))),
        ∀ q ∈ ({{0, 1, 3}, {0, 1, 2, 3}, {0, 2, 3}, ∅} : Finset (Finset (Fin 4))),
          p ∩ q ∈ example24 := by decide
    exact key _ (ivCode_example24_fst _) _ (ivCode_example24_snd _)

end NeuralCodes
