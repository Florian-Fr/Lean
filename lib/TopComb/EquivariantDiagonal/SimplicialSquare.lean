module

public import TopComb.EquivariantDiagonal.GradedComplex
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# The chain complexes of a simplicial complex and of its deleted product

Let `K` be a simplicial complex. All coefficients are in the field with two elements.

* `simplicialChains K` is the complex of simplicial chains of `K`, with the basis `cell K s` for the
  faces `s` of `K`.
* `deletedProduct K` is the cellular chain complex of the deleted product `K_Δ`, whose cells are the
  products `s × t` of disjoint nonempty faces, with the exchange of the factors. The basis is
  `pairCell K s t`.
* `deletedInclusion K` is the inclusion of the deleted product in the product, as an equivariant
  chain map from `deletedProduct K` to the tensor square of `simplicialChains K`.
* `deletedAug K` is the augmentation of the deleted product. The class
  `InvolutiveComplex.tPow (isAugmentation_deletedAug K) n` is the class `tⁿ` in
  `H_G^n(K_Δ) = Hⁿ(K_Δ/G)`, where `t` is the class of the double cover `K_Δ → K_Δ/G`. For a complex
  of dimension `k` and `n = 2k` it is the van Kampen obstruction of `K` modulo two.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Finset

namespace TopComb.EquivariantDiagonal

set_option backward.isDefEq.respectTransparency false

/-! ### Complexes with a basis of cells -/

section Cells

variable {I : Type*} {B : Type*} [AddCommGroup B] [Module 𝔽₂ B] (deg : I → ℕ)

/-- The space spanned by the cells of dimension `q`. -/
def degPart (q : ℕ) : Submodule 𝔽₂ (I →₀ 𝔽₂) :=
  Submodule.span 𝔽₂ ((fun i ↦ Finsupp.single i 1) '' {i | deg i = q})

variable {deg}

theorem single_mem_degPart {i : I} {q : ℕ} (h : deg i = q) :
    Finsupp.single i (1 : 𝔽₂) ∈ degPart deg q := Submodule.subset_span ⟨i, h, rfl⟩

theorem degPart_le {q : ℕ} {f : (I →₀ 𝔽₂) →ₗ[𝔽₂] B} {N : Submodule 𝔽₂ B}
    (h : ∀ i, deg i = q → f (Finsupp.single i 1) ∈ N) : ∀ x ∈ degPart deg q, f x ∈ N := by
  have h1 : degPart deg q ≤ N.comap f := Submodule.span_le.2 (by
    rintro _ ⟨i, hi, rfl⟩
    exact h i hi)
  exact fun x hx ↦ h1 hx

theorem cells_ext {f g : (I →₀ 𝔽₂) →ₗ[𝔽₂] B}
    (h : ∀ i, f (Finsupp.single i 1) = g (Finsupp.single i 1)) (x : I →₀ 𝔽₂) : f x = g x :=
  LinearMap.congr_fun (Finsupp.lhom_ext' fun i ↦ LinearMap.ext_ring (h i)) x

/-- The linear map with given values on the cells. -/
abbrev onCells (f : I → B) : (I →₀ 𝔽₂) →ₗ[𝔽₂] B := Finsupp.linearCombination 𝔽₂ f

theorem onCells_single (f : I → B) (i : I) : onCells f (Finsupp.single i 1) = f i := by
  rw [onCells, Finsupp.linearCombination_single, one_smul]

theorem isInternal_degPart : DirectSum.IsInternal (degPart deg) := by
  classical
  refine isInternal_of_prj
    (fun q ↦ onCells fun i ↦ if deg i = q then Finsupp.single i 1 else 0)
    (fun q x hx ↦ ?_) (fun p q hpq x hx ↦ ?_) ?_
  · refine add_eq_zero_iff.1 ((Submodule.mem_bot 𝔽₂).1 (degPart_le
      (f := (onCells fun i ↦ if deg i = q then Finsupp.single i 1 else 0) + LinearMap.id)
      (fun i hi ↦ ?_) x hx))
    rw [Submodule.mem_bot, LinearMap.add_apply, onCells_single, ite_eq_left hi]
    exact add_self_zero _
  · refine (Submodule.mem_bot 𝔽₂).1 (degPart_le (fun i hi ↦ ?_) x hx)
    rw [Submodule.mem_bot, onCells_single, ite_eq_right (by omega)]
  · refine eq_top_iff.2 fun x _ ↦ ?_
    induction x using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ (hx trivial) (hy trivial)
    | single i a =>
      rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single]
      exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem _ (single_mem_degPart rfl))

end Cells

variable {V : Type*} [DecidableEq V] {A : Type*} [AddCommGroup A] [Module 𝔽₂ A]

/-- The sum over all ways to remove two elements one after the other is zero modulo two. -/
theorem sum_erase_erase (s : Finset V) (g : Finset V → A) :
    ∑ x ∈ s, ∑ y ∈ s.erase x, g ((s.erase x).erase y) = 0 := by
  rw [sum_sigma']
  refine sum_involution (fun p _ ↦ ⟨p.2, p.1⟩) (fun p _ ↦ ?_) (fun p hp _ h ↦ ?_) (fun p hp ↦ ?_)
    fun _ _ ↦ rfl
  · change g _ + g ((s.erase p.2).erase p.1) = 0
    rw [erase_right_comm, add_self_zero]
  · obtain ⟨-, h2⟩ := mem_sigma.1 hp
    exact (mem_erase.1 h2).1 (congrArg Sigma.fst h)
  · obtain ⟨h1, h2⟩ := mem_sigma.1 hp
    obtain ⟨h3, h4⟩ := mem_erase.1 h2
    exact mem_sigma.2 ⟨h4, mem_erase.2 ⟨h3.symm, h1⟩⟩

variable (K : PreAbstractSimplicialComplex V)

omit [DecidableEq V] in
variable {K} in
theorem face_nonempty {s : Finset V} (h : s ∈ K.faces) : s.Nonempty := (K.isRelLowerSet_faces h).1

omit [DecidableEq V] in
variable {K} in
theorem face_card_pos {s : Finset V} (h : s ∈ K.faces) : 0 < s.card := card_pos.2 (face_nonempty h)

variable {K} in
theorem erase_mem_or {s : Finset V} (h : s ∈ K.faces ∨ s = ∅) (x : V) :
    s.erase x ∈ K.faces ∨ s.erase x = ∅ := by
  rcases h with h | rfl
  · rcases (s.erase x).eq_empty_or_nonempty with h1 | h1
    · exact Or.inr h1
    · exact Or.inl ((K.isRelLowerSet_faces h).2 (erase_subset x s) h1)
  · exact Or.inr (erase_empty x)

/-! ### Simplicial chains -/

open scoped Classical in
/-- The chain that consists of one face `s`. It is zero if `s` is not a face of `K`. -/
def cell (s : Finset V) : K.faces →₀ 𝔽₂ :=
  if h : s ∈ K.faces then Finsupp.single ⟨s, h⟩ 1 else 0

omit [DecidableEq V] in
theorem cell_coe (s : K.faces) : cell K s.1 = Finsupp.single s 1 := dite_eq_left s.2

omit [DecidableEq V] in
variable {K} in
theorem cell_of_notMem {s : Finset V} (h : s ∉ K.faces) : cell K s = 0 := dite_eq_right h

omit [DecidableEq V] in
theorem cell_empty : cell K ∅ = 0 := cell_of_notMem fun h ↦ not_nonempty_empty (face_nonempty h)

/-- The boundary of simplicial chains. -/
def simplicialD : (K.faces →₀ 𝔽₂) →ₗ[𝔽₂] (K.faces →₀ 𝔽₂) :=
  onCells fun s ↦ ∑ x ∈ s.1, cell K (s.1.erase x)

variable {K} in
theorem simplicialD_cell {s : Finset V} (h : s ∈ K.faces ∨ s = ∅) :
    simplicialD K (cell K s) = ∑ x ∈ s, cell K (s.erase x) := by
  rcases h with h | rfl
  · rw [cell_coe K ⟨s, h⟩, simplicialD, onCells_single]
  · rw [cell_empty, map_zero, sum_empty]

omit [DecidableEq V] in
theorem cell_mem_degPart {s : Finset V} {q : ℕ} (h : s ∈ K.faces → s.card = q + 1) :
    cell K s ∈ degPart (fun s : K.faces ↦ s.1.card - 1) q := by
  by_cases hs : s ∈ K.faces
  · rw [cell_coe K ⟨s, hs⟩]
    exact single_mem_degPart (by change s.card - 1 = q; have := h hs; omega)
  · rw [cell_of_notMem hs]
    exact Submodule.zero_mem _

/-- The complex of simplicial chains of `K` modulo two. -/
def simplicialChains : GradedComplex (K.faces →₀ 𝔽₂) where
  gr := degPart fun s ↦ s.1.card - 1
  d := simplicialD K
  internal := isInternal_degPart
  d_mem q := degPart_le fun s hs ↦ by
    rw [simplicialD, onCells_single]
    refine Submodule.sum_mem _ fun x hx ↦ cell_mem_degPart K fun _ ↦ ?_
    rw [card_erase_of_mem hx]
    omega
  d_zero x hx := (Submodule.mem_bot 𝔽₂).1 (degPart_le (fun s hs ↦ by
    rw [Submodule.mem_bot, simplicialD, onCells_single]
    refine sum_eq_zero fun x hx ↦ ?_
    rw [card_eq_zero.1 (by rw [card_erase_of_mem hx]; exact hs : (s.1.erase x).card = 0),
      cell_empty]) x hx)
  d_d := cells_ext (f := simplicialD K ∘ₗ simplicialD K) (g := 0) fun s ↦ by
    rw [LinearMap.comp_apply, ← cell_coe, simplicialD_cell (Or.inl s.2), map_sum]
    refine (sum_congr rfl fun x _ ↦ simplicialD_cell (erase_mem_or (Or.inl s.2) x)).trans ?_
    exact sum_erase_erase s.1 (cell K)

omit [DecidableEq V] in
/-- The augmentation of the simplicial chains: the sum of the coefficients of the vertices. -/
def simplicialAug : (K.faces →₀ 𝔽₂) →ₗ[𝔽₂] 𝔽₂ := onCells fun s ↦ if s.1.card = 1 then 1 else 0

omit [DecidableEq V] in
variable {K} in
theorem simplicialAug_cell {s : Finset V} (h : s ∈ K.faces) :
    simplicialAug K (cell K s) = if s.card = 1 then 1 else 0 := by
  rw [cell_coe K ⟨s, h⟩, simplicialAug, onCells_single]

theorem simplicialAug_pos {q : ℕ} (hq : 0 < q) :
    ∀ x ∈ (simplicialChains K).gr q, simplicialAug K x = 0 := fun x hx ↦
  (Submodule.mem_bot 𝔽₂).1 (degPart_le (fun s hs ↦ by
    rw [Submodule.mem_bot, simplicialAug, onCells_single, ite_eq_right (by omega)]) x hx)

theorem sum_ite_card_erase (s : Finset V) :
    ∑ x ∈ s, (if (s.erase x).card = 1 then (1 : 𝔽₂) else 0) = 0 := by
  rw [sum_congr rfl fun x hx ↦ by rw [card_erase_of_mem hx], sum_const]
  split_ifs with h
  · rw [show s.card = 2 by omega]
    rfl
  · exact smul_zero _

theorem simplicialAug_d (x : K.faces →₀ 𝔽₂) : simplicialAug K ((simplicialChains K).d x) = 0 := by
  refine cells_ext (f := simplicialAug K ∘ₗ simplicialD K) (g := 0) (fun s ↦ ?_) x
  rw [LinearMap.comp_apply, ← cell_coe, simplicialD_cell (Or.inl s.2), map_sum]
  refine (sum_congr rfl fun x _ ↦ ?_).trans (sum_ite_card_erase s.1)
  rcases erase_mem_or (Or.inl s.2) x with h | h
  · exact simplicialAug_cell h
  · rw [h, cell_empty, map_zero]
    rfl

/-! ### The deleted product -/

/-- The cells of the deleted product: the pairs of disjoint nonempty faces. -/
abbrev DeletedCells : Type _ :=
  {p : Finset V × Finset V // p.1 ∈ K.faces ∧ p.2 ∈ K.faces ∧ Disjoint p.1 p.2}

open scoped Classical in
/-- The chain that consists of the cell `s × t`. It is zero if `s` and `t` are not disjoint faces of
`K`. -/
def pairCell (s t : Finset V) : DeletedCells K →₀ 𝔽₂ :=
  if h : s ∈ K.faces ∧ t ∈ K.faces ∧ Disjoint s t then Finsupp.single ⟨(s, t), h⟩ 1 else 0

theorem pairCell_coe (p : DeletedCells K) : pairCell K p.1.1 p.1.2 = Finsupp.single p 1 :=
  dite_eq_left p.2

theorem pairCell_empty_left (t : Finset V) : pairCell K ∅ t = 0 :=
  dite_eq_right fun h ↦ not_nonempty_empty (face_nonempty h.1)

theorem pairCell_empty_right (s : Finset V) : pairCell K s ∅ = 0 :=
  dite_eq_right fun h ↦ not_nonempty_empty (face_nonempty h.2.1)

/-- The boundary of the chains of the deleted product. -/
def deletedD : (DeletedCells K →₀ 𝔽₂) →ₗ[𝔽₂] (DeletedCells K →₀ 𝔽₂) :=
  onCells fun p ↦ ∑ x ∈ p.1.1, pairCell K (p.1.1.erase x) p.1.2 +
    ∑ y ∈ p.1.2, pairCell K p.1.1 (p.1.2.erase y)

variable {K} in
theorem deletedD_pairCell {s t : Finset V} (hs : s ∈ K.faces ∨ s = ∅) (ht : t ∈ K.faces ∨ t = ∅)
    (h : Disjoint s t) : deletedD K (pairCell K s t) =
      ∑ x ∈ s, pairCell K (s.erase x) t + ∑ y ∈ t, pairCell K s (t.erase y) := by
  rcases hs with hs | rfl
  · rcases ht with ht | rfl
    · rw [pairCell_coe K ⟨(s, t), hs, ht, h⟩, deletedD, onCells_single]
    · simp only [pairCell_empty_right, map_zero, sum_const_zero, sum_empty, add_zero]
  · simp only [pairCell_empty_left, map_zero, sum_const_zero, sum_empty, add_zero]

/-- The exchange of the factors on the chains of the deleted product. -/
def deletedSwap : (DeletedCells K →₀ 𝔽₂) →ₗ[𝔽₂] (DeletedCells K →₀ 𝔽₂) :=
  onCells fun p ↦ pairCell K p.1.2 p.1.1

theorem deletedSwap_pairCell (s t : Finset V) :
    deletedSwap K (pairCell K s t) = pairCell K t s := by
  by_cases h : s ∈ K.faces ∧ t ∈ K.faces ∧ Disjoint s t
  · rw [pairCell_coe K ⟨(s, t), h⟩, deletedSwap, onCells_single]
  · rw [pairCell, dite_eq_right h, map_zero, pairCell,
      dite_eq_right fun h1 ↦ h ⟨h1.2.1, h1.1, h1.2.2.symm⟩]

theorem pairCell_mem_degPart {s t : Finset V} {q : ℕ}
    (h : s ∈ K.faces → t ∈ K.faces → s.card + t.card = q + 2) :
    pairCell K s t ∈ degPart (fun p : DeletedCells K ↦ p.1.1.card + p.1.2.card - 2) q := by
  by_cases hs : s ∈ K.faces ∧ t ∈ K.faces ∧ Disjoint s t
  · rw [pairCell_coe K ⟨(s, t), hs⟩]
    exact single_mem_degPart (by
      change s.card + t.card - 2 = q
      have := h hs.1 hs.2.1
      omega)
  · rw [pairCell, dite_eq_right hs]
    exact Submodule.zero_mem _

/-- **The chain complex of the deleted product** `K_Δ` modulo two, with the exchange of the
factors. -/
def deletedProduct : InvolutiveComplex (DeletedCells K →₀ 𝔽₂) where
  gr := degPart fun p ↦ p.1.1.card + p.1.2.card - 2
  d := deletedD K
  swap := deletedSwap K
  internal := isInternal_degPart
  d_mem q := degPart_le fun p hp ↦ by
    rw [deletedD, onCells_single]
    refine Submodule.add_mem _ (Submodule.sum_mem _ ?_) (Submodule.sum_mem _ ?_)
    · intro x hx
      have h1 := card_pos.2 ⟨x, hx⟩
      have h2 := card_erase_of_mem hx
      exact pairCell_mem_degPart K fun _ _ ↦ by omega
    · intro x hx
      have h1 := card_pos.2 ⟨x, hx⟩
      have h2 := card_erase_of_mem hx
      exact pairCell_mem_degPart K fun _ _ ↦ by omega
  d_zero x hx := (Submodule.mem_bot 𝔽₂).1 (degPart_le (fun p hp ↦ by
    have h1 := face_card_pos p.2.1
    have h2 := face_card_pos p.2.2.1
    rw [Submodule.mem_bot, deletedD, onCells_single]
    refine (congrArg₂ (· + ·) (sum_eq_zero fun x hx ↦ ?_) (sum_eq_zero fun x hx ↦ ?_)).trans
      (add_zero _)
    · rw [card_eq_zero.1 (by rw [card_erase_of_mem hx]; omega : (p.1.1.erase x).card = 0),
        pairCell_empty_left]
    · rw [card_eq_zero.1 (by rw [card_erase_of_mem hx]; omega : (p.1.2.erase x).card = 0),
        pairCell_empty_right]) x hx)
  d_d := cells_ext (f := deletedD K ∘ₗ deletedD K) (g := 0) fun p ↦ by
    obtain ⟨⟨s, t⟩, hs, ht, h⟩ := p
    rw [LinearMap.comp_apply, ← pairCell_coe, deletedD_pairCell (Or.inl hs) (Or.inl ht) h, map_add,
      map_sum, map_sum,
      sum_congr rfl fun x _ ↦ deletedD_pairCell (erase_mem_or (Or.inl hs) x) (Or.inl ht)
        (h.mono_left (erase_subset x s)),
      sum_congr rfl fun y _ ↦ deletedD_pairCell (Or.inl hs) (erase_mem_or (Or.inl ht) y)
        (h.mono_right (erase_subset y t)), sum_add_distrib, sum_add_distrib,
      sum_erase_erase s fun s' ↦ pairCell K s' t, sum_erase_erase t fun t' ↦ pairCell K s t',
      zero_add, add_zero, sum_comm, add_self_zero]
    rfl
  swap_mem q := degPart_le fun p hp ↦ by
    have h1 := face_card_pos p.2.1
    rw [deletedSwap, onCells_single]
    exact pairCell_mem_degPart K fun h2 _ ↦ by
      have := face_card_pos h2
      omega
  swap_swap := cells_ext (f := deletedSwap K ∘ₗ deletedSwap K) (g := LinearMap.id) fun p ↦ by
    rw [LinearMap.comp_apply, ← pairCell_coe, deletedSwap_pairCell, deletedSwap_pairCell]
    rfl
  swap_d := cells_ext (f := deletedSwap K ∘ₗ deletedD K) (g := deletedD K ∘ₗ deletedSwap K)
    fun p ↦ by
      obtain ⟨⟨s, t⟩, hs, ht, h⟩ := p
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← pairCell_coe, deletedSwap_pairCell,
        deletedD_pairCell (Or.inl hs) (Or.inl ht) h,
        deletedD_pairCell (Or.inl ht) (Or.inl hs) h.symm,
        map_add, map_sum, map_sum, add_comm]
      simp only [deletedSwap_pairCell]

theorem deletedProduct_d_pairCell {s t : Finset V} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (h : Disjoint s t) : (deletedProduct K).d (pairCell K s t) =
      ∑ x ∈ s, pairCell K (s.erase x) t + ∑ y ∈ t, pairCell K s (t.erase y) :=
  deletedD_pairCell (Or.inl hs) (Or.inl ht) h

/-- The tensor square of the space of simplicial chains. -/
abbrev SquareSpace : Type _ := (K.faces →₀ 𝔽₂) ⊗[𝔽₂] (K.faces →₀ 𝔽₂)

/-- The linear map from the chains of the deleted product to the tensor square. -/
def deletedToSquare : (DeletedCells K →₀ 𝔽₂) →ₗ[𝔽₂] SquareSpace K :=
  onCells fun p ↦ cell K p.1.1 ⊗ₜ cell K p.1.2

theorem deletedToSquare_pairCell {s t : Finset V} (h : Disjoint s t) :
    deletedToSquare K (pairCell K s t) = cell K s ⊗ₜ cell K t := by
  by_cases hs : s ∈ K.faces
  · by_cases ht : t ∈ K.faces
    · rw [pairCell_coe K ⟨(s, t), hs, ht, h⟩, deletedToSquare, onCells_single]
    · rw [pairCell, dite_eq_right fun h ↦ ht h.2.1, cell_of_notMem ht, TensorProduct.tmul_zero,
        map_zero]
  · rw [pairCell, dite_eq_right fun h ↦ hs h.1, cell_of_notMem hs, TensorProduct.zero_tmul,
      map_zero]

theorem deletedToSquare_d (p : DeletedCells K) :
    deletedToSquare K (deletedD K (Finsupp.single p 1)) =
      (simplicialChains K).squareD (deletedToSquare K (Finsupp.single p 1)) := by
  obtain ⟨⟨s, t⟩, hs, ht, h⟩ := p
  rw [← pairCell_coe]
  change deletedToSquare K (deletedD K (pairCell K s t)) =
    (simplicialChains K).squareD (deletedToSquare K (pairCell K s t))
  rw [deletedD_pairCell (Or.inl hs) (Or.inl ht) h, deletedToSquare_pairCell K h, map_add, map_sum,
    map_sum, GradedComplex.squareD_tmul]
  change _ = simplicialD K (cell K s) ⊗ₜ cell K t + cell K s ⊗ₜ simplicialD K (cell K t)
  rw [simplicialD_cell (Or.inl hs), simplicialD_cell (Or.inl ht), TensorProduct.sum_tmul,
    TensorProduct.tmul_sum]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun x _ ↦ deletedToSquare_pairCell K (h.mono_left (erase_subset x s)))
    (sum_congr rfl fun x _ ↦ deletedToSquare_pairCell K (h.mono_right (erase_subset x t)))

theorem deletedToSquare_swap (p : DeletedCells K) :
    deletedToSquare K (deletedSwap K (Finsupp.single p 1)) =
      (simplicialChains K).square.swap (deletedToSquare K (Finsupp.single p 1)) := by
  rw [← pairCell_coe, deletedSwap_pairCell, deletedToSquare_pairCell K p.2.2.2,
    deletedToSquare_pairCell K p.2.2.2.symm, GradedComplex.square_swap_tmul]

theorem deletedToSquare_mem (q : ℕ) :
    ∀ x ∈ degPart (fun p : DeletedCells K ↦ p.1.1.card + p.1.2.card - 2) q,
    deletedToSquare K x ∈ (simplicialChains K).squareGr q :=
  degPart_le (B := SquareSpace K) fun p hp ↦ by
  have h1 := face_card_pos p.2.1
  have h2 := face_card_pos p.2.2.1
  rw [deletedToSquare, onCells_single]
  exact GradedComplex.tmul_mem (i := p.1.1.card - 1) (j := p.1.2.card - 1) (by omega)
    (cell_mem_degPart K fun _ ↦ by omega) (cell_mem_degPart K fun _ ↦ by omega)

/-- The inclusion of the chains of the deleted product in the tensor square of the simplicial
chains. -/
def deletedInclusion : InvolutiveComplex.Hom (deletedProduct K) (simplicialChains K).square where
  toLin := deletedToSquare K
  mem := deletedToSquare_mem K
  comm := cells_ext (B := SquareSpace K) (f := deletedToSquare K ∘ₗ deletedD K)
    (g := (simplicialChains K).squareD ∘ₗ deletedToSquare K) (deletedToSquare_d K)
  equivariant := by
    intro x
    exact cells_ext (B := SquareSpace K) (f := deletedToSquare K ∘ₗ deletedSwap K)
      (g := (simplicialChains K).square.swap ∘ₗ deletedToSquare K) (deletedToSquare_swap K) x

theorem deletedInclusion_single (p : DeletedCells K) :
    (deletedInclusion K).toLin (Finsupp.single p 1) = cell K p.1.1 ⊗ₜ cell K p.1.2 := by
  change deletedToSquare K _ = _
  rw [deletedToSquare, onCells_single]

/-! ### Augmentations -/

/-- The augmentation of the tensor square of the simplicial chains. -/
def squareAug : (K.faces →₀ 𝔽₂) ⊗[𝔽₂] (K.faces →₀ 𝔽₂) →ₗ[𝔽₂] 𝔽₂ :=
  TensorProduct.lift ((LinearMap.mul 𝔽₂ 𝔽₂).compl₁₂ (simplicialAug K) (simplicialAug K))

omit [DecidableEq V] in
theorem squareAug_tmul (x y : K.faces →₀ 𝔽₂) :
    squareAug K (x ⊗ₜ y) = simplicialAug K x * simplicialAug K y := rfl

theorem isAugmentation_squareAug : (simplicialChains K).square.IsAugmentation (squareAug K) where
  pos q hq x hx := (Submodule.mem_bot 𝔽₂).1 (GradedComplex.squareGr_le (fun i j hij x hx y hy ↦ by
    rw [Submodule.mem_bot, squareAug_tmul]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [simplicialAug_pos K (by omega) y hy, mul_zero]
    · rw [simplicialAug_pos K hi x hx, zero_mul]) x hx)
  d := LinearMap.congr_fun (f := squareAug K ∘ₗ (simplicialChains K).square.d) (g := 0)
    (TensorProduct.ext' fun x y ↦ by
      rw [LinearMap.comp_apply, GradedComplex.square_d_tmul, map_add, squareAug_tmul,
        squareAug_tmul, simplicialAug_d, simplicialAug_d, zero_mul, mul_zero, add_zero]
      rfl)
  swap := LinearMap.congr_fun (f := squareAug K ∘ₗ (simplicialChains K).square.swap)
    (g := squareAug K) (TensorProduct.ext' fun x y ↦ mul_comm _ _)

/-- The augmentation of the deleted product: it has the value one on every cell `v × w` for two
different vertices `v` and `w`, and it is zero on all cells of positive dimension. -/
def deletedAug : (DeletedCells K →₀ 𝔽₂) →ₗ[𝔽₂] 𝔽₂ := squareAug K ∘ₗ (deletedInclusion K).toLin

theorem deletedAug_single (p : DeletedCells K) : deletedAug K (Finsupp.single p 1) =
    if p.1.1.card = 1 ∧ p.1.2.card = 1 then 1 else 0 := by
  rw [deletedAug, LinearMap.comp_apply, deletedInclusion_single, squareAug_tmul,
    simplicialAug_cell p.2.1, simplicialAug_cell p.2.2.1]
  split_ifs <;> simp_all

theorem isAugmentation_deletedAug : (deletedProduct K).IsAugmentation (deletedAug K) where
  pos q hq x hx := (isAugmentation_squareAug K).pos q hq _ ((deletedInclusion K).mem q x hx)
  d x := by
    rw [deletedAug, LinearMap.comp_apply, (deletedInclusion K).comm]
    exact (isAugmentation_squareAug K).d _
  swap x := by
    rw [deletedAug, LinearMap.comp_apply, (deletedInclusion K).equivariant]
    exact (isAugmentation_squareAug K).swap _

end TopComb.EquivariantDiagonal
