module

public import TopComb.BorsukUlam
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
public import Mathlib.Data.Finset.Sum

@[expose] public section

/-!
# Labeling complexes and colorful faces

For a simplicial complex `K` on `V` and a labeling `f : V → [n]`, the labeling complex
`Λ(K, f)` (Section 4.1 of arXiv:2509.07247) is the complex on `V × {±1}` (here `V ⊕ V`, with
`inl v` for `(v, +1)` and `inr v` for `(v, −1)`) whose faces `σ × {+1} ∪ τ × {−1}` have `σ` and
`τ` empty or faces of `K` with `f(σ) ∩ f(τ) = ∅` (`LabelingComplex.labelingComplex`).

`LabelingComplex.exists_image_eq_univ_of_map`: if there is a map `S^{n−1} → |Λ(K, f)|` that is
equivariant for the exchange `(v, +1) ↔ (v, −1)`, then some face of `K` carries all `n` labels.
This is Corollary 4.6(iii) of arXiv:2509.07247, with `Λ(K, f)`. The proof applies the
Borsuk–Ulam theorem to the odd map `S^{n−1} → ℝ^{n−1}` of consecutive differences of the label
weights `a_j = ∑_{f v = j} (p(v, +1) − p(v, −1))`: at a zero all `a_j` are equal, and since every
label occurs on one side of a face of `Λ(K, f)` only, the common value is nonzero and one side
carries all labels.
-/

noncomputable section

open Set Finset TopComb.Examples

namespace TopComb.LabelingComplex

@[simp] theorem toLeft_singleton_inl {V : Type*} (v : V) :
    ({Sum.inl v} : Finset (V ⊕ V)).toLeft = {v} := by
  ext w
  simp

@[simp] theorem toRight_singleton_inl {V : Type*} (v : V) :
    ({Sum.inl v} : Finset (V ⊕ V)).toRight = ∅ := by
  ext w
  simp

@[simp] theorem toLeft_singleton_inr {V : Type*} (v : V) :
    ({Sum.inr v} : Finset (V ⊕ V)).toLeft = ∅ := by
  ext w
  simp

@[simp] theorem toRight_singleton_inr {V : Type*} (v : V) :
    ({Sum.inr v} : Finset (V ⊕ V)).toRight = {v} := by
  ext w
  simp

/-- A subset of a face, or of the empty set, is empty or a face. -/
theorem empty_or_face_of_subset {V : Type*} (K : AbstractSimplicialComplex V)
    {σ τ : Finset V} (hστ : σ ⊆ τ) (hτ : τ = ∅ ∨ τ ∈ K) : σ = ∅ ∨ σ ∈ K := by
  rcases σ.eq_empty_or_nonempty with hσ | hσ
  · exact Or.inl hσ
  · refine Or.inr ((K.isRelLowerSet_faces ?_).2 hστ hσ)
    rcases hτ with rfl | hτ
    · exact (hσ.ne_empty (Finset.subset_empty.mp hστ)).elim
    · exact hτ

/-- The labeling complex `Λ(K, f)` of Section 4.1 of arXiv:2509.07247 on `V ⊕ V`: its two signed
halves are faces of `K` or empty, and their sets of labels are disjoint. -/
def labelingComplex {V : Type*} {m : ℕ} (K : AbstractSimplicialComplex V)
    (f : V → Fin m) : AbstractSimplicialComplex (V ⊕ V) where
  faces := {s | s.Nonempty ∧ (s.toLeft = ∅ ∨ s.toLeft ∈ K) ∧
    (s.toRight = ∅ ∨ s.toRight ∈ K) ∧ Disjoint (s.toLeft.image f) (s.toRight.image f)}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hl, hr, hd⟩
    refine ⟨hs, fun t hts ht => ⟨ht, ?_, ?_, ?_⟩⟩
    · exact empty_or_face_of_subset K (Finset.toLeft_subset_toLeft hts) hl
    · exact empty_or_face_of_subset K (Finset.toRight_subset_toRight hts) hr
    · exact hd.mono (Finset.image_subset_image (Finset.toLeft_subset_toLeft hts))
        (Finset.image_subset_image (Finset.toRight_subset_toRight hts))
  singleton_mem v := by
    cases v <;> simp <;> exact K.singleton_mem _

@[simp] theorem mem_labelingComplex {V : Type*} {m : ℕ} {K : AbstractSimplicialComplex V}
    {f : V → Fin m} {s : Finset (V ⊕ V)} :
    s ∈ labelingComplex K f ↔ s.Nonempty ∧ (s.toLeft = ∅ ∨ s.toLeft ∈ K) ∧
      (s.toRight = ∅ ∨ s.toRight ∈ K) ∧ Disjoint (s.toLeft.image f) (s.toRight.image f) :=
  Iff.rfl

/-- Exchanging the two signs preserves the faces of `Λ(K, f)`. -/
theorem image_swap_mem_labelingComplex_iff {V : Type*} [DecidableEq V] {m : ℕ}
    {K : AbstractSimplicialComplex V} {f : V → Fin m} {s : Finset (V ⊕ V)} :
    s.image Sum.swap ∈ labelingComplex K f ↔ s ∈ labelingComplex K f := by
  simp only [mem_labelingComplex, Finset.image_nonempty, Finset.toLeft_image_swap,
    Finset.toRight_image_swap]
  exact ⟨fun h => ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.symm⟩,
    fun h => ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩

theorem image_swap_mem_labelingComplex {V : Type*} [DecidableEq V] {m : ℕ}
    {K : AbstractSimplicialComplex V} {f : V → Fin m} {s : Finset (V ⊕ V)}
    (hs : s ∈ labelingComplex K f) : s.image Sum.swap ∈ labelingComplex K f :=
  image_swap_mem_labelingComplex_iff.2 hs

/-- The total signed weight of the label `j`: `∑_{f v = j} (p(v, +1) − p(v, −1))`. -/
def labelWeight {V : Type*} [Fintype V] {m : ℕ} (f : V → Fin m) (p : V ⊕ V → ℝ) (j : Fin m) :
    ℝ :=
  ∑ v ∈ univ.filter (f · = j), (p (.inl v) - p (.inr v))

/-- If all weights of the label `j` sit on the `+1` side, the weight of `j` is the sum of those
weights; it is positive when one of them is. -/
theorem labelWeight_pos {V : Type*} [Fintype V] {m : ℕ} {f : V → Fin m} {p : V ⊕ V → ℝ}
    (hnn : ∀ l, 0 ≤ p l) {j : Fin m} (hr : ∀ v, f v = j → p (.inr v) = 0) {v : V}
    (hv : f v = j) (hpv : p (.inl v) ≠ 0) : 0 < labelWeight f p j := by
  rw [labelWeight]
  refine Finset.sum_pos' (fun w hw => ?_) ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, ?_⟩
  · rw [hr w (Finset.mem_filter.1 hw).2, sub_zero]; exact hnn _
  · rw [hr v hv, sub_zero]; exact lt_of_le_of_ne (hnn _) (Ne.symm hpv)

/-- If no vertex of label `j` has weight on the `+1` side, the weight of `j` is at most `0`. -/
theorem labelWeight_nonpos {V : Type*} [Fintype V] {m : ℕ} {f : V → Fin m} {p : V ⊕ V → ℝ}
    (hnn : ∀ l, 0 ≤ p l) {j : Fin m} (hl : ∀ v, f v = j → p (.inl v) = 0) :
    labelWeight f p j ≤ 0 := by
  rw [labelWeight]
  refine Finset.sum_nonpos fun w hw => ?_
  rw [hl w (Finset.mem_filter.1 hw).2, zero_sub, neg_nonpos]
  exact hnn _

/-- **A colorful face from an equivariant map** (Corollary 4.6(iii) of arXiv:2509.07247, with
the labeling complex `Λ(K, f)`). Let `f : V → [e + 1]` label the vertices of `K`, and let
`g : Sᵉ → |Λ(K, f)|` be continuous and equivariant for the exchange `(v, +1) ↔ (v, −1)`, in
barycentric coordinates. Then some face `σ` of `K` has `f(σ) = [e + 1]`. -/
theorem exists_image_eq_univ_of_map {V : Type*} [Fintype V] {e : ℕ}
    (K : AbstractSimplicialComplex V) (f : V → Fin (e + 1))
    (g : C(Sphere e, (labelingComplex K f).Realization))
    (hg : ∀ y l, (g (-y)).1 l = (g y).1 l.swap) :
    ∃ σ ∈ K, σ.image f = Finset.univ := by
  classical
  set a : Sphere e → Fin (e + 1) → ℝ := fun y => labelWeight f (fun l => (g y).1 l) with ha
  have hcont : ∀ j, Continuous fun y => a y j := fun j => by
    have hc := (AbstractSimplicialComplex.continuous_realization_coe _).comp g.continuous
    have hc' : ∀ l, Continuous fun y => (g y).1 l := fun l => (continuous_apply l).comp hc
    simp only [ha, labelWeight]
    fun_prop
  have hodd : ∀ y j, a (-y) j = -a y j := fun y j => by
    simp only [ha, labelWeight, hg, Sum.swap_inl, Sum.swap_inr, ← Finset.sum_neg_distrib,
      neg_sub]
  -- the odd map of consecutive differences
  let H : Sphere e → Fin e → ℝ := fun y j => a y j.castSucc - a y j.succ
  have hH : Continuous H := continuous_pi fun j => (hcont _).sub (hcont _)
  have hHodd : ∀ y, H (-y) = -H y := fun y => by
    funext j
    simp only [H, hodd, Pi.neg_apply]
    ring
  obtain ⟨y, hy⟩ := BorsukUlam.exists_zero_of_odd le_rfl hH hHodd
  have hconst : ∀ j, a y j = a y 0 := by
    intro j
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => rw [← ih]; exact (sub_eq_zero.1 (congrFun hy j)).symm
  set p := (g y).1 with hp
  have hnn : ∀ l, 0 ≤ p l := fun l => AbstractSimplicialComplex.Realization.nonneg _ _ l
  obtain ⟨-, hl, hr, hd⟩ := mem_labelingComplex.1 (AbstractSimplicialComplex.support_mem _ (g y))
  -- a label used on the `+1` side is not used on the `−1` side
  have hsideL : ∀ v w, f v = f w → p (.inl v) ≠ 0 → p (.inr w) = 0 := by
    intro v w hvw hv
    by_contra hw
    refine Finset.disjoint_left.1 hd (Finset.mem_image_of_mem f
      (Finset.mem_toLeft.2 (Finsupp.mem_support_iff.2 hv))) ?_
    rw [hvw]
    exact Finset.mem_image_of_mem f (Finset.mem_toRight.2 (Finsupp.mem_support_iff.2 hw))
  have hsideR : ∀ v w, f v = f w → p (.inr v) ≠ 0 → p (.inl w) = 0 := fun v w hvw hv => by
    by_contra hw
    exact hv (hsideL w v hvw.symm hw)
  -- the weight of `j` is positive if `j` occurs on the `+1` side, negative if on the `−1` side
  have hpos : ∀ v, p (.inl v) ≠ 0 → 0 < a y (f v) := fun v hv =>
    labelWeight_pos hnn (fun w hw => hsideL v w hw.symm hv) rfl hv
  have hneg : ∀ v, p (.inr v) ≠ 0 → a y (f v) < 0 := fun v hv => by
    have h := labelWeight_pos (f := f) (p := fun l => p l.swap) (fun l => hnn _)
      (fun w hw => hsideR v w hw.symm hv) rfl (by simpa using hv)
    have heq : labelWeight f (fun l => p l.swap) (f v) = -a y (f v) := by
      simp only [ha, labelWeight, Sum.swap_inl, Sum.swap_inr, ← Finset.sum_neg_distrib, neg_sub,
        hp]
    linarith
  -- some vertex carries weight
  obtain ⟨l, hl0⟩ : ∃ l, p l ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := AbstractSimplicialComplex.Realization.sum_eq_one _ (g y)
    rw [Finsupp.sum, Finset.sum_eq_zero fun l _ => h l] at h1
    exact zero_ne_one h1
  -- the side of a label that does not occur at all
  have hfull_pos : 0 < a y 0 → ∀ j, ∃ v, f v = j ∧ p (.inl v) ≠ 0 := fun h0 j => by
    by_contra hj
    push Not at hj
    have := labelWeight_nonpos hnn hj
    rw [show labelWeight f (fun l => p l) j = a y j from rfl, hconst j] at this
    linarith
  have hfull_neg : a y 0 < 0 → ∀ j, ∃ v, f v = j ∧ p (.inr v) ≠ 0 := fun h0 j => by
    by_contra hj
    push Not at hj
    have := labelWeight_nonpos (f := f) (p := fun l => p l.swap) (fun l => hnn _)
      (by simpa using hj)
    have heq : labelWeight f (fun l => p l.swap) j = -a y j := by
      simp only [ha, labelWeight, Sum.swap_inl, Sum.swap_inr, ← Finset.sum_neg_distrib, neg_sub,
        hp]
    rw [heq, hconst j] at this
    linarith
  have hne : a y 0 ≠ 0 := by
    rcases l with v | v
    · rw [← hconst (f v)]; exact (hpos v hl0).ne'
    · rw [← hconst (f v)]; exact (hneg v hl0).ne
  rcases hne.lt_or_gt with h0 | h0
  · obtain ⟨v₀, -, hv₀⟩ := hfull_neg h0 0
    have hR : p.support.toRight.Nonempty :=
      ⟨v₀, Finset.mem_toRight.2 (Finsupp.mem_support_iff.2 hv₀)⟩
    refine ⟨_, hr.resolve_left hR.ne_empty, Finset.eq_univ_of_forall fun j => ?_⟩
    obtain ⟨v, rfl, hv⟩ := hfull_neg h0 j
    exact Finset.mem_image_of_mem f (Finset.mem_toRight.2 (Finsupp.mem_support_iff.2 hv))
  · obtain ⟨v₀, -, hv₀⟩ := hfull_pos h0 0
    have hL : p.support.toLeft.Nonempty :=
      ⟨v₀, Finset.mem_toLeft.2 (Finsupp.mem_support_iff.2 hv₀)⟩
    refine ⟨_, hl.resolve_left hL.ne_empty, Finset.eq_univ_of_forall fun j => ?_⟩
    obtain ⟨v, rfl, hv⟩ := hfull_pos h0 j
    exact Finset.mem_image_of_mem f (Finset.mem_toLeft.2 (Finsupp.mem_support_iff.2 hv))

end TopComb.LabelingComplex
