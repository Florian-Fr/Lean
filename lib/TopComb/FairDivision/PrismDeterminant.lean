module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.GroupTheory.Perm.Fin

/-!
# The prism operator for functions of tuples, and determinants

Let `c` be a function of tuples `(v₀, …, vₖ)`, given as lists. Its boundary is the function
`(dc)(v₀, …, vₖ) = ∑ᵢ (-1)ⁱ c(v₀, …, v̂ᵢ, …, vₖ)` (`listBoundary`, `listBoundary_ofFn`). For two
maps `x` and `y` on the vertices, the prism operator is `(Pc)(v₀, …, vₖ) = ∑ᵢ (-1)ⁱ c(x(v₀), …,
x(vᵢ), y(vᵢ), …, y(vₖ))` (`listPrism`), and `P(dc) + d(Pc) = c ∘ y - c ∘ x`
(`listPrism_listBoundary_add`).

The determinant of `n` vectors in `Rⁿ` with coordinate sum `1` is a cocycle
(`listBoundary_listDet_eq_zero`): the alternating sum of the determinants of the `n`-subtuples of
`n + 1` such vectors is `0`. Hence the difference of the determinants of `y(v₀), …` and `x(v₀), …`
is a boundary (`det_sub_det_eq_sum`). This replaces a triangulation of the prism in the proofs of
statements of Sperner type with vector labels.
-/

@[expose] public section

noncomputable section

open Matrix

namespace TopComb.FairDivision.SymmetricSperner

section Lists

variable {E V M : Type*} [AddCommGroup M]

/-- The boundary of a function of tuples: the alternating sum of its values on the tuples with one
entry omitted. -/
def listBoundary : (List V → M) → List V → M
  | _, [] => 0
  | c, a :: l => c l - listBoundary (fun l' => c (a :: l')) l

/-- The prism operator for the maps `x` and `y`: the alternating sum of the values on the tuples
`x(v₀), …, x(vᵢ), y(vᵢ), …, y(vₖ)`. -/
def listPrism (x y : E → V) : (List V → M) → List E → M
  | _, [] => 0
  | c, v :: l => c (x v :: y v :: l.map y) - listPrism x y (fun l' => c (x v :: l')) l

theorem listBoundary_sub (c c' : List V → M) (l : List V) :
    listBoundary (fun l' => c l' - c' l') l = listBoundary c l - listBoundary c' l := by
  induction l generalizing c c' with
  | nil => simp [listBoundary]
  | cons a l ih =>
    simp only [listBoundary, ih]
    abel

theorem listBoundary_map (y : E → V) (c : List V → M) (l : List E) :
    listBoundary (fun l' => c (l'.map y)) l = listBoundary c (l.map y) := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih => simp only [listBoundary, List.map_cons, ← ih]

theorem listPrism_sub (x y : E → V) (c c' : List V → M) (l : List E) :
    listPrism x y (fun l' => c l' - c' l') l = listPrism x y c l - listPrism x y c' l := by
  induction l generalizing c c' with
  | nil => simp [listPrism]
  | cons a l ih =>
    simp only [listPrism, ih]
    abel

/-- **The prism identity** `P(dc) + d(Pc) = c ∘ y - c ∘ x`. -/
theorem listPrism_listBoundary_add (x y : E → V) (c : List V → M) (l : List E) :
    listPrism x y (listBoundary c) l + listBoundary (listPrism x y c) l =
      c (l.map y) - c (l.map x) := by
  induction l generalizing c with
  | nil => simp [listPrism, listBoundary]
  | cons v l ih =>
    have h := ih fun l' => c (x v :: l')
    simp only [listPrism, listBoundary, listPrism_sub, listBoundary_sub, List.map_cons]
    rw [listBoundary_map y (fun l' => c (x v :: y v :: l'))]
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel

/-- The value of the prism operator belongs to every subgroup that contains the values of `c` on the
tuples `x(v₀), …, x(vᵢ), y(vᵢ), …, y(vₖ)`. -/
theorem listPrism_mem (x y : E → V) (G : AddSubgroup M) (c : List V → M) (l : List E)
    (h : ∀ l₁ v l₂, l = l₁ ++ v :: l₂ → c (l₁.map x ++ x v :: y v :: l₂.map y) ∈ G) :
    listPrism x y c l ∈ G := by
  induction l generalizing c with
  | nil => exact G.zero_mem
  | cons v l ih =>
    refine G.sub_mem (h [] v l rfl) (ih _ fun l₁ w l₂ hl => ?_)
    exact h (v :: l₁) w l₂ (by rw [hl]; rfl)

/-- The prism operator is compatible with maps of the vertices and of the labels. -/
theorem listPrism_map (x y : E → V) (r : E → E) (R : V → V) (c : List V → M) (l : List E)
    (hx : ∀ v ∈ l, x (r v) = R (x v)) (hy : ∀ v ∈ l, y (r v) = R (y v)) :
    listPrism x y c (l.map r) = listPrism x y (fun l' => c (l'.map R)) l := by
  induction l generalizing c with
  | nil => rfl
  | cons v l ih =>
    simp only [List.forall_mem_cons] at hx hy
    have h : (l.map r).map y = (l.map y).map R := by
      simp only [List.map_map]
      exact List.map_congr_left hy.2
    simp only [List.map_cons, listPrism, hx.1, hy.1, h]
    rw [ih _ hx.2 hy.2]

end Lists

section Determinant

variable {R : Type*} [CommRing R]

/-- For tuples indexed by `Fin (k + 1)` the boundary is the alternating sum over the omitted
index. -/
theorem listBoundary_ofFn {V : Type*} {k : ℕ} (c : List V → R) (z : Fin (k + 1) → V) :
    listBoundary c (List.ofFn z) =
      ∑ i : Fin (k + 1), (-1 : R) ^ (i : ℕ) * c (List.ofFn (z ∘ i.succAbove)) := by
  induction k generalizing c with
  | zero => simp [listBoundary, List.ofFn_succ]
  | succ k ih =>
    rw [List.ofFn_succ, listBoundary, ih, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    · simp [Function.comp_def]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.ofFn_succ (f := z ∘ i.succ.succAbove)]
      simp only [Function.comp_def, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, Fin.val_succ]
      ring

variable {n : ℕ}

/-- The determinant of the first `n` entries of a list of vectors in `Rⁿ`. -/
def listDet (l : List (Fin n → R)) : R := (Matrix.of fun i : Fin n => l.getD i 0).det

theorem listDet_ofFn (z : Fin n → Fin n → R) : listDet (List.ofFn z) = (Matrix.of z).det := by
  unfold listDet
  congr 1
  ext i j
  simp [List.getD_eq_getElem?_getD]

/-- A permutation of the coordinates multiplies the determinant by its sign. -/
theorem listDet_map_comp (σ : Equiv.Perm (Fin n)) (l : List (Fin n → R)) :
    listDet (l.map (· ∘ σ)) = (Equiv.Perm.sign σ : R) * listDet l := by
  unfold listDet
  rw [← Matrix.det_permute']
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.submatrix_apply, id, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases l[(i : ℕ)]? <;> rfl

/-- **The determinant is a cocycle** on vectors with coordinate sum `1`: for `n + 1` vectors in `Rⁿ`
the alternating sum of the determinants of the subfamilies of `n` vectors is `0`. -/
theorem sum_neg_one_pow_mul_det_eq_zero (z : Fin (n + 1) → Fin n → R) (hz : ∀ i, ∑ j, z i j = 1) :
    ∑ i : Fin (n + 1), (-1 : R) ^ (i : ℕ) * (Matrix.of (z ∘ i.succAbove)).det = 0 := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i => Fin.cons 1 (z i)
  have h1 : M.det = ∑ i : Fin (n + 1), (-1 : R) ^ (i : ℕ) * (Matrix.of (z ∘ i.succAbove)).det := by
    rw [Matrix.det_succ_column_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : M i 0 = 1 := rfl
    rw [h, mul_one]
    rfl
  rw [← h1]
  have h2 : M *ᵥ (Fin.cons 1 fun _ => -1) = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, M, Matrix.of_apply, Fin.cons_zero,
      Fin.cons_succ, mul_neg, mul_one, Finset.sum_neg_distrib, hz, Pi.zero_apply, add_neg_cancel]
  have h3 := congrArg (M.adjugate *ᵥ ·) h2
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec,
    Matrix.one_mulVec] at h3
  simpa using congrFun h3 0

theorem listBoundary_listDet_eq_zero {l : List (Fin n → R)} (hl : l.length = n + 1)
    (h : ∀ z ∈ l, ∑ j, z j = 1) : listBoundary listDet l = 0 := by
  obtain ⟨z, rfl⟩ : ∃ z : Fin (n + 1) → Fin n → R, l = List.ofFn z :=
    ⟨fun i => l.get (i.cast hl.symm), by
      refine List.ext_getElem (by simp only [List.length_ofFn, hl]) fun i h1 h2 => ?_
      simp only [List.getElem_ofFn, List.get_eq_getElem, Fin.val_cast]⟩
  rw [listBoundary_ofFn]
  simp only [listDet_ofFn]
  exact sum_neg_one_pow_mul_det_eq_zero z fun i => h _ (List.mem_ofFn.2 ⟨i, rfl⟩)

/-- For vectors with coordinate sum `1` the difference of two determinants is a boundary. -/
theorem det_sub_det_eq_sum {E : Type*} (x y : E → Fin (n + 1) → R) (w : Fin (n + 1) → E)
    (hx : ∀ k, ∑ j, x (w k) j = 1) (hy : ∀ k, ∑ j, y (w k) j = 1) :
    (Matrix.of fun k => y (w k)).det - (Matrix.of fun k => x (w k)).det =
      ∑ i : Fin (n + 1), (-1 : R) ^ (i : ℕ) *
        listPrism x y listDet (List.ofFn (w ∘ i.succAbove)) := by
  have h := listPrism_listBoundary_add x y (listDet (R := R) (n := n + 1)) (List.ofFn w)
  have h0 : listPrism x y (listBoundary (listDet (R := R) (n := n + 1))) (List.ofFn w) = 0 := by
    refine (AddSubgroup.mem_bot (G := R)).1 (listPrism_mem x y ⊥ _ _ fun l₁ v l₂ hl => ?_)
    have hmem : ∀ u ∈ l₁ ++ v :: l₂, ∃ k, w k = u := fun u hu => List.mem_ofFn.1 (hl ▸ hu)
    have hlen := congrArg List.length hl
    simp only [List.length_ofFn, List.length_append, List.length_cons] at hlen
    refine AddSubgroup.mem_bot.2 (listBoundary_listDet_eq_zero ?_ fun z hz => ?_)
    · simp only [List.length_append, List.length_cons, List.length_map]
      omega
    · simp only [List.mem_append, List.mem_cons, List.mem_map] at hz hmem
      rcases hz with ⟨u, hu, rfl⟩ | rfl | rfl | ⟨u, hu, rfl⟩
      · obtain ⟨k, rfl⟩ := hmem u (.inl hu)
        exact hx k
      · obtain ⟨k, rfl⟩ := hmem v (.inr (.inl rfl))
        exact hx k
      · obtain ⟨k, rfl⟩ := hmem v (.inr (.inl rfl))
        exact hy k
      · obtain ⟨k, rfl⟩ := hmem u (.inr (.inr hu))
        exact hy k
  rw [h0, zero_add, listBoundary_ofFn, List.map_ofFn, List.map_ofFn, listDet_ofFn,
    listDet_ofFn] at h
  exact h.symm

end Determinant

end TopComb.FairDivision.SymmetricSperner
