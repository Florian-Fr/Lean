module

public import TopComb.Morse.AlgebraicPoset
public import TopComb.Morse.SmallFibers
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.Order.SuccPred.Int
public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic

/-!
# Discrete Morse theory for free chain complexes

D. N. Kozlov, *Discrete Morse theory for free chain complexes*, arXiv:cs/0504090.

Let `C` be a chain complex of modules over a commutative ring `R`, indexed by `ℤ`, with a finite
basis `Ω n` of each module `C.X n`. The basis elements form a ranked poset `BasisPoset C Ω` in which
`b` covers `a` if and only if `a` occurs in the boundary of `b`, and the weight `w(b ≻ a)` is the
coefficient of `a` in the boundary of `b`. A partial matching on `(C, Ω)` is a matching of this
poset such that the weights of the matched pairs are units (`IsUnitMatching`).

The module has the statements for a complex with bases; `TopComb.Morse.AlgebraicComplex` and
`TopComb.Morse.AlgebraicDecomposition` have the theory for complexes of any shape.

## Main definitions

* `FreeChain.morseComplex`: the Morse complex of an acyclic matching. It is free on the critical
  basis elements (`FreeChain.morseComplex_X`), and the boundary of a critical basis element is the
  sum over the alternating paths that begin at the element (`FreeChain.morseComplex_d`).
* `FreeChain.atomComplex`: the complex `⋯ → 0 → R --𝟙--> R → 0 → ⋯`.

## Main results

* `FreeChain.nonempty_iso_morseComplex_biprod`: a free chain complex with an acyclic matching is the
  direct sum of its Morse complex and of one atom complex for each matched pair.
* `FreeChain.nonempty_homotopyEquiv_morseComplex`, `FreeChain.quasiIso_morseComplex`,
  `FreeChain.nonempty_homology_iso_morseComplex`: the complex and its Morse complex are homotopy
  equivalent, and they have the same homology.
* `PosetMatching.isAcyclic_iff_exists_linearOrder_of_rank`: a matching on a ranked poset is acyclic
  if and only if there is a linear extension in which the elements of each pair are consecutive, and
  this extension can be chosen such that it does not decrease the rank on the elements that are not
  upper elements of pairs.
* `FreeChain.exists_unitsSMul_basis`: the lower elements of the pairs can be multiplied by units
  such that the weights of the pairs become `1` and the Morse complex does not change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Module Relation

universe u v

namespace TopComb

/-! ### Linear extensions that respect the rank -/

/-- A relation without cycles is contained in a strict linear order. -/
theorem exists_injective_of_forall_not_transGen {P : Type u} {r : P → P → Prop}
    (hr : ∀ x, ¬ TransGen r x x) : ∃ (T : Type u) (_ : LinearOrder T) (g : P → T),
      Function.Injective g ∧ ∀ x y, r x y → g x < g y := by
  let _ : PartialOrder P :=
    { le := ReflTransGen r
      le_refl _ := .refl
      le_trans _ _ _ := ReflTransGen.trans
      le_antisymm x y hxy hyx := by
        rcases reflTransGen_iff_eq_or_transGen.mp hxy with e | hxy
        · exact e.symm
        · exact (hr x (hxy.trans_left hyx)).elim }
  refine ⟨LinearExtension P, inferInstance, toLinearExtension, fun _ _ h => h, fun x y h => ?_⟩
  have hle : x ≤ y := .single h
  exact (toLinearExtension.monotone hle).lt_of_ne fun e =>
    hr x (.single ((show x = y from e) ▸ h))

namespace PosetMatching

/-- **Acyclic matchings and linear extensions**: D. N. Kozlov, *Discrete Morse theory for free chain
complexes*, Proposition 1.3 (arXiv:cs/0504090). Let `M` be a matching on a poset with a rank
function `rk`. Then `M` is acyclic if and only if there is a linear extension `L` of the partial
order such that `M.up a` follows directly after `a` for each lower element `a`. The extension can be
chosen such that it does not decrease the rank on the lower and the critical elements. -/
theorem isAcyclic_iff_exists_linearOrder_of_rank {P : Type u} {N : Type*} [PartialOrder P]
    [LinearOrder N] {M : PosetMatching P} {rk : P → N} (hrk : StrictMono rk)
    (hup : ∀ a ∈ M.lower, rk a ⋖ rk (M.up a)) :
    M.IsAcyclic ↔ ∃ L : LinearOrder P, (∀ x y : P, x ≤ y → L.le x y) ∧
      (∀ a ∈ M.lower, L.lt a (M.up a) ∧ ∀ z, ¬ (L.lt a z ∧ L.lt z (M.up a))) ∧
      ∀ x y, x ∉ M.upper → y ∉ M.upper → L.le x y → rk x ≤ rk y := by
  classical
  refine ⟨fun hM => ?_, fun ⟨L, h1, h2, _⟩ => isAcyclic_iff_exists_linearOrder.mpr ⟨L, h1, h2⟩⟩
  -- the relation between elements of the same rank that the extension has to respect
  let E : P → P → Prop := fun x a => a ∈ M.lower ∧ x ≠ a ∧ x < M.up a
  have hE : ∀ x y, TransGen E x y → x ∈ M.lower → TransGen M.Step x y ∧ y ∈ M.lower := by
    intro x y h hx
    induction h with
    | single h => exact ⟨.single ⟨hx, h.1, h.2⟩, h.1⟩
    | tail _ h ih => exact ⟨ih.1.tail ⟨ih.2, h.1, h.2⟩, h.1⟩
  have hirr : ∀ x, ¬ TransGen E x x := fun x h => by
    obtain ⟨y, _, hy⟩ := TransGen.tail'_iff.mp h
    exact hM x (hE x x h hy.1).1
  obtain ⟨T, _, g, hg, hgE⟩ : ∃ (T : Type u) (_ : LinearOrder T) (g : P → T),
      Function.Injective g ∧ ∀ x y, E x y → g x < g y :=
    exists_injective_of_forall_not_transGen hirr
  have hdown : ∀ x ∉ M.upper, M.down x = x := fun x hx => dite_eq_right hx
  have hrkdown : ∀ x ∈ M.upper, rk (M.down x) < rk x := fun x hx => by
    have h := hrk (lt_up (M.down_mem_lower hx))
    rwa [M.up_down hx] at h
  have hrkle : ∀ x, rk (M.down x) ≤ rk x := fun x => by
    by_cases hx : x ∈ M.upper
    · exact (hrkdown x hx).le
    · rw [hdown x hx]
  let f : P → N ×ₗ T ×ₗ Bool := fun x =>
    toLex (rk (M.down x), toLex (g (M.down x), decide (x ∈ M.upper)))
  have hlt : ∀ x y, f x < f y ↔ rk (M.down x) < rk (M.down y) ∨ rk (M.down x) = rk (M.down y) ∧
      (g (M.down x) < g (M.down y) ∨ g (M.down x) = g (M.down y) ∧
        decide (x ∈ M.upper) < decide (y ∈ M.upper)) := fun x y => by
    simp only [f, Prod.Lex.toLex_lt_toLex]
  have hf : Function.Injective f := fun x y e => by
    simp only [f, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, decide_eq_decide] at e
    have e1 := hg e.2.1
    by_cases hx : x ∈ M.upper
    · rw [← M.up_down hx, ← M.up_down (e.2.2.mp hx), e1]
    · rwa [hdown x hx, hdown y fun hy => hx (e.2.2.mpr hy)] at e1
  have hmono : ∀ x y : P, x < y → f x < f y := fun x y hxy => by
    rw [hlt]
    by_cases hy : y ∈ M.upper
    · obtain ⟨a, ha, rfl⟩ := hy
      rw [M.down_up ha]
      have h1 : rk x ≤ rk a := (hup a ha).le_of_lt (hrk hxy)
      rcases ((hrkle x).trans h1).lt_or_eq with h | h
      · exact .inl h
      · refine .inr ⟨h, ?_⟩
        have hx : x ∉ M.upper := fun hx => ((hrkdown x hx).trans_le h1).ne h
        rw [hdown x hx]
        by_cases hxa : x = a
        · exact .inr ⟨hxa ▸ rfl, by simp [hx, up_mem_upper ha]⟩
        · exact .inl (hgE x a ⟨ha, hxa, hxy⟩)
    · rw [hdown y hy]
      exact .inl ((hrkle x).trans_lt (hrk hxy))
  refine ⟨LinearOrder.lift' f hf, fun x y hxy => ?_, fun a ha => ⟨hmono _ _ (lt_up ha), ?_⟩, ?_⟩
  · rcases hxy.eq_or_lt with rfl | hxy
    · exact le_refl (f x)
    · exact (hmono x y hxy).le
  · rintro z ⟨h1, h2⟩
    have h1 := (hlt _ _).mp h1
    have h2 := (hlt _ _).mp h2
    have ha' : a ∉ M.upper := fun h => M.disjoint_lower_upper.notMem_of_mem_left ha h
    rw [hdown a ha'] at h1
    rw [M.down_up ha] at h2
    rcases h1 with h1 | ⟨e1, h1⟩
    · rcases h2 with h2 | ⟨e2, -⟩
      · exact lt_asymm h1 h2
      · exact h1.ne e2.symm
    · rcases h2 with h2 | ⟨-, h2⟩
      · exact h2.ne e1.symm
      · rcases h1 with h1 | ⟨e1, h1⟩
        · rcases h2 with h2 | ⟨e2, -⟩
          · exact lt_asymm h1 h2
          · exact h1.ne e2.symm
        · rcases h2 with h2 | ⟨-, h2⟩
          · exact h2.ne e1.symm
          · by_cases hz : z ∈ M.upper <;> simp [hz, ha', up_mem_upper ha] at h1 h2
  · intro x y hx hy hxy
    have h : f x ≤ f y := hxy
    have h' : rk (M.down x) ≤ rk (M.down y) := Prod.Lex.monotone_fst _ _ h
    rwa [hdown x hx, hdown y hy] at h'

/-! ### The complex of the matched pairs is acyclic -/

open AlgebraicMorse Finsupp

section Acyclic

variable {P : Type u} [PartialOrder P] {M : PosetMatching P} {R : Type v} [CommRing R] {I : Type*}
  {c : ComplexShape I} {deg : P → I}

/-- The complex of the matched pairs is acyclic, since `inl a ↦ inr a` is a contraction. -/
theorem acyclic_pairComplex (hrel : ∀ a ∈ M.lower, c.Rel (deg (M.up a)) (deg a)) :
    (M.pairComplex R c deg hrel).Acyclic := by
  classical
  have hp := isDifferential_pairDifferential (R := R) hrel
  let s : Module.End R (M.lower ⊕ M.lower →₀ R) :=
    Finsupp.linearCombination R (Sum.elim (fun a => single (.inr a) 1) fun _ => 0)
  have hs1 : ∀ a r, s (single (.inl a) r) = single (.inr a) r := fun a r => by simp [s]
  have hs2 : ∀ a r, s (single (.inr a) r) = 0 := fun a r => by simp [s]
  have H := freeComplexHomotopy hp hp (f := LinearMap.id) (g := 0) deg_eq_of_weight_id
    (by rw [LinearMap.comp_id, LinearMap.id_comp]) (fun _ _ h => (h rfl).elim)
    (by rw [LinearMap.comp_zero, LinearMap.zero_comp]) s (fun x y h => ?_) ?_
  · rw [freeComplexMap_id hp deg_eq_of_weight_id, freeComplexMap_zero] at H
    intro i
    rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero,
      ← HomologicalComplex.homologyMap_id]
    exact (H.homologyMap_eq i).trans (HomologicalComplex.homologyMap_zero _ _ i)
  · rcases x with a | a
    · rw [weight, hs1, single_apply] at h
      obtain rfl := (ite_ne_right_iff.mp h).1
      exact hrel a a.2
    · rw [weight, hs2] at h
      exact (h rfl).elim
  · refine Finsupp.lhom_ext fun x r => ?_
    rcases x with a | a <;> simp [hs1, hs2]

end Acyclic

end PosetMatching

/-! ### Free chain complexes with a basis -/

namespace FreeChain

open AlgebraicMorse PosetMatching

variable {R : Type u} [CommRing R] {ι : ℤ → Type u}

section Poset

variable (C : ChainComplex (ModuleCat.{u} R) ℤ) (Ω : ∀ n, Basis (ι n) R (C.X n))

/-- The weight `w(b ≻ a)`: the coefficient of the basis element `a` in the boundary of the basis
element `b`. A basis element is a pair `⟨n, x⟩` with `x : ι n`. -/
noncomputable def boundaryCoeff (b a : Σ n, ι n) : R :=
  (Ω a.1).repr ((C.d b.1 a.1).hom (Ω b.1 b.2)) a.2

/-- The boundary of a basis element is the sum of the basis elements with the weights as
coefficients. -/
theorem boundary_eq_sum [∀ n, Fintype (ι n)] {m n : ℤ} (b : ι m) :
    (C.d m n).hom (Ω m b) = ∑ a, boundaryCoeff C Ω ⟨m, b⟩ ⟨n, a⟩ • Ω n a :=
  ((Ω n).sum_repr _).symm

theorem fst_eq_of_boundaryCoeff_ne_zero {b a : Σ n, ι n} (h : boundaryCoeff C Ω b a ≠ 0) :
    b.1 = a.1 + 1 := by
  by_contra hn
  rw [boundaryCoeff, C.shape _ _ fun h' => hn h'.symm, ModuleCat.hom_zero, LinearMap.zero_apply,
    map_zero, Finsupp.zero_apply] at h
  exact h rfl

theorem fst_covBy_of_boundaryCoeff_ne_zero (a b : Σ n, ι n) (h : boundaryCoeff C Ω b a ≠ 0) :
    a.1 ⋖ b.1 := by
  rw [fst_eq_of_boundaryCoeff_ne_zero C Ω h]
  exact Order.covBy_add_one a.1

/-- The ranked poset of the basis elements, with the partial order generated by the relations
`b ≻ a` for which the weight `w(b ≻ a)` is not zero. -/
abbrev BasisPoset : Type u :=
  WeightPoset (fun a b : Σ n, ι n => boundaryCoeff C Ω b a ≠ 0) Sigma.fst
    fun a b h => (fst_covBy_of_boundaryCoeff_ne_zero C Ω a b h).lt

variable {C Ω}

/-- The dimension of a basis element. -/
def basisDim (x : BasisPoset C Ω) : ℤ := (show Σ n, ι n from x).1

/-- The weight `w(b ≻ a)` as a function on the poset of the basis elements. -/
noncomputable def basisWeight (b a : BasisPoset C Ω) : R := boundaryCoeff C Ω b a

/-- An element `b` covers `a` if and only if the weight `w(b ≻ a)` is not zero. -/
theorem covBy_iff {a b : BasisPoset C Ω} : a ⋖ b ↔ basisWeight b a ≠ 0 :=
  WeightPoset.covBy_iff (fst_covBy_of_boundaryCoeff_ne_zero C Ω)

/-- The poset of the basis elements is ranked by the dimension. -/
theorem basisDim_covBy {a b : BasisPoset C Ω} (h : a ⋖ b) : basisDim a ⋖ basisDim b :=
  fst_covBy_of_boundaryCoeff_ne_zero C Ω _ _ (covBy_iff.mp h)

theorem basisDim_eq_of_covBy {a b : BasisPoset C Ω} (h : a ⋖ b) : basisDim b = basisDim a + 1 :=
  fst_eq_of_boundaryCoeff_ne_zero C Ω (covBy_iff.mp h)

theorem strictMono_basisDim : StrictMono (basisDim : BasisPoset C Ω → ℤ) :=
  WeightPoset.strictMono_rank

/-- **Partial matchings on a free chain complex with a basis**: D. N. Kozlov, *Discrete Morse theory
for free chain complexes*, Definition 1.1 (arXiv:cs/0504090). They are the matchings on the covering
graph of the poset of the basis elements for which the weights of the matched pairs are invertible.
-/
def IsUnitMatching (M : PosetMatching (BasisPoset C Ω)) : Prop :=
  ∀ a ∈ M.lower, IsUnit (basisWeight (M.up a) a)

theorem isUnitMatching_iff {M : PosetMatching (BasisPoset C Ω)} :
    IsUnitMatching M ↔ ∀ p ∈ M.pairs, IsUnit (basisWeight p.2 p.1) :=
  ⟨fun h p hp => hp.2 ▸ h p.1 hp.1, fun h a ha => h (a, M.up a) ⟨ha, rfl⟩⟩

/-- **Acyclic matchings** (Definition 1.2 of the paper): a matching is acyclic if and only if there
is no cycle `d(b₁) ≺ b₁ ≻ d(b₂) ≺ b₂ ≻ ⋯ ≻ d(bₙ) ≺ bₙ ≻ d(b₁)` with `n ≥ 2` and distinct upper
elements `bᵢ`. Here the cycle is a sequence `b` with `b n = b 0`, in the opposite direction. -/
theorem isAcyclic_iff_not_exists_cycle {M : PosetMatching (BasisPoset C Ω)} :
    M.IsAcyclic ↔ ¬ ∃ n, 2 ≤ n ∧ ∃ b : ℕ → BasisPoset C Ω, b n = b 0 ∧ Set.InjOn b (Set.Iio n) ∧
      ∀ i < n, ∃ a, (a, b i) ∈ M.pairs ∧ basisWeight (b (i + 1)) a ≠ 0 := by
  rw [isAcyclic_iff_covBy_of_rank strictMono_basisDim fun a ha => basisDim_covBy (M.covBy_up ha)]
  have h := M.forall_not_transGen_iff_not_exists_cycle fun x y => basisWeight y x ≠ 0
  rw [← h]
  refine forall_congr' fun x => not_congr ?_
  have e : (fun a' a => M.Step a' a ∧ a' ⋖ M.up a) = fun a' a =>
      a' ∈ M.lower ∧ a ∈ M.lower ∧ a' ≠ a ∧ basisWeight (M.up a) a' ≠ 0 := by
    funext a' a
    exact propext ⟨fun h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, covBy_iff.mp h.2⟩, fun h =>
      ⟨⟨h.1, h.2.1, h.2.2.1, (covBy_iff.mpr h.2.2.2).lt⟩, covBy_iff.mpr h.2.2.2⟩⟩
  rw [e]

/-- D. N. Kozlov, *Discrete Morse theory for free chain complexes*, Proposition 1.3
(arXiv:cs/0504090): a matching on `(C, Ω)` is acyclic if and only if there is a linear extension in
which `M.up a` follows directly after `a` for each lower element `a`. The extension can be chosen
such that it does not decrease the dimension on the lower and the critical elements. -/
theorem isAcyclic_iff_exists_linearOrder {M : PosetMatching (BasisPoset C Ω)} :
    M.IsAcyclic ↔ ∃ L : LinearOrder (BasisPoset C Ω), (∀ x y : BasisPoset C Ω, x ≤ y → L.le x y) ∧
      (∀ a ∈ M.lower, L.lt a (M.up a) ∧ ∀ z, ¬ (L.lt a z ∧ L.lt z (M.up a))) ∧
      ∀ x y, x ∉ M.upper → y ∉ M.upper → L.le x y → basisDim x ≤ basisDim y :=
  isAcyclic_iff_exists_linearOrder_of_rank strictMono_basisDim
    fun _ ha => basisDim_covBy (M.covBy_up ha)

variable (C Ω) in
/-- The bases `Ω n`, indexed by the elements of the poset of dimension `n`. -/
noncomputable def basisOfDim (n : ℤ) : Basis {x : BasisPoset C Ω // basisDim x = n} R (C.X n) :=
  (Ω n).reindex (sigmaFiberEquiv ι n)

variable (C Ω) in
/-- The boundary operator on the free module on all basis elements. -/
noncomputable def totalBoundary : Module.End R (BasisPoset C Ω →₀ R) :=
  totalDifferential C (basisOfDim C Ω)

theorem isDifferential_totalBoundary :
    IsDifferential (ComplexShape.down ℤ) basisDim (totalBoundary C Ω) :=
  isDifferential_totalDifferential C (basisOfDim C Ω)

theorem weight_totalBoundary : weight (totalBoundary C Ω) = basisWeight := by
  funext b a
  have h := weight_totalDifferential C (basisOfDim C Ω) (⟨b, rfl⟩ : {x // basisDim x = basisDim b})
    (⟨a, rfl⟩ : {x // basisDim x = basisDim a})
  have h1 : basisOfDim C Ω (basisDim b) ⟨b, rfl⟩ = Ω _ (show Σ n, ι n from b).2 :=
    Basis.reindex_apply _ _ _
  rw [h1] at h
  exact h.trans (Basis.repr_reindex_apply _ _ _ _)

theorem isMorse_totalBoundary [∀ n, Finite (ι n)] {M : PosetMatching (BasisPoset C Ω)}
    (h : IsUnitMatching M) (hM : M.IsAcyclic) : M.IsMorse (totalBoundary C Ω) := by
  refine IsMorse.of_isAcyclic isDifferential_totalBoundary hM (fun b a hab => ?_) (fun a ha => ?_)
    fun n => ?_
  · rw [weight_totalBoundary] at hab
    exact (covBy_iff.mpr hab).lt
  · rw [weight_totalBoundary]
    exact h a ha
  · have : Finite {x : BasisPoset C Ω // basisDim x = n} := Finite.of_equiv _ (sigmaFiberEquiv ι n)
    exact (Set.toFinite {x : BasisPoset C Ω | basisDim x = n}).subset fun x hx => hx.2

/-! ### Rescaling the basis -/

/-- The weights for the basis that consists of the multiples `e a • a` by units. -/
theorem boundaryCoeff_unitsSMul (e : ∀ n, ι n → Rˣ) (b a : Σ n, ι n) :
    boundaryCoeff C (fun n => (Ω n).unitsSMul (e n)) b a =
      e b.1 b.2 * boundaryCoeff C Ω b a * ↑(e a.1 a.2)⁻¹ := by
  rw [boundaryCoeff, Basis.repr_unitsSMul, Basis.unitsSMul_apply, Units.smul_def (e b.1 b.2),
    map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, Units.smul_def, smul_eq_mul]
  rw [← boundaryCoeff, mul_comm]

/-- **Rescaling the basis**: D. N. Kozlov, *Discrete Morse theory for free chain complexes*, the end
of Section 1 (arXiv:cs/0504090). Replace each lower element `a` of a matched pair by the multiple
`w(M.up a ≻ a) • a`. Then the weights of the matched pairs become `1`. The alternating paths between
elements that are not lower elements of pairs, and their weights, do not change; in particular the
Morse complex does not change. The weights of the new basis `e a • a` are
`w'(x ≻ y) = e(x) w(x ≻ y) / e(y)` by `FreeChain.boundaryCoeff_unitsSMul`. -/
theorem exists_unitsSMul_basis {M : PosetMatching (BasisPoset C Ω)} (h : IsUnitMatching M) :
    ∃ e : BasisPoset C Ω → Rˣ,
      (∀ a ∈ M.lower, (e a : R) = basisWeight (M.up a) a) ∧ (∀ x ∉ M.lower, e x = 1) ∧
      (∀ a ∈ M.lower, (e (M.up a) : R) * basisWeight (M.up a) a * ↑(e a)⁻¹ = 1) ∧
      ∀ s ∉ M.lower, ∀ t ∉ M.lower, ∀ l,
        (M.IsAlternatingPath (fun x y => (e x : R) * basisWeight x y * ↑(e y)⁻¹) s l t ↔
          M.IsAlternatingPath basisWeight s l t) ∧
        (M.IsAlternatingPath basisWeight s l t →
          M.pathWeight (fun x y => (e x : R) * basisWeight x y * ↑(e y)⁻¹) s l t =
            M.pathWeight basisWeight s l t) := by
  classical
  let e : BasisPoset C Ω → Rˣ := fun a => if ha : a ∈ M.lower then (h a ha).unit else 1
  have h1 : ∀ a ∈ M.lower, (e a : R) = basisWeight (M.up a) a := fun a ha => by
    simp only [e, dite_eq_left ha, IsUnit.unit_spec]
  have h2 : ∀ x ∉ M.lower, e x = 1 := fun x hx => dite_eq_right hx
  refine ⟨e, h1, h2, fun a ha => ?_, fun s hs t ht l =>
    ⟨isAlternatingPath_rescale basisWeight e s t l, fun hl => ?_⟩⟩
  · rw [h2 _ (M.up_notMem ha), ← h1 a ha, Units.val_one, one_mul, Units.mul_inv]
  · rw [pathWeight_rescale basisWeight e h s t l hl.1, h2 s hs, h2 t ht]
    simp

end Poset

/-! ### The Morse complex and the main theorem -/

variable {C : ChainComplex (ModuleCat.{u} R) ℤ} {Ω : ∀ n, Basis (ι n) R (C.X n)}
  [∀ n, Finite (ι n)] {M : PosetMatching (BasisPoset C Ω)}

/-- **The Morse complex** of an acyclic matching on a free chain complex with a basis: D. N. Kozlov,
*Discrete Morse theory for free chain complexes*, Definition 1.4 (arXiv:cs/0504090). See
`FreeChain.morseComplex_X` for the modules and `FreeChain.morseComplex_d` for the boundary operator.
-/
noncomputable def morseComplex (h : IsUnitMatching M) (hM : M.IsAcyclic) :
    ChainComplex (ModuleCat.{u} R) ℤ :=
  (isMorse_totalBoundary h hM).morseComplex isDifferential_totalBoundary

variable (h : IsUnitMatching M) (hM : M.IsAcyclic)

/-- In degree `n` the Morse complex is freely generated by the critical basis elements of dimension
`n`. -/
theorem morseComplex_X (n : ℤ) : (morseComplex h hM).X n =
    ModuleCat.of R ({s : M.critical // basisDim (s : BasisPoset C Ω) = n} →₀ R) := rfl

include h hM in
/-- From a critical basis element there are only finitely many alternating paths to critical basis
elements, so that the sum in `FreeChain.morseComplex_d` is finite. -/
theorem finite_isAlternatingPath (s : M.critical) :
    {p : List (BasisPoset C Ω) × BasisPoset C Ω |
      p.2 ∈ M.critical ∧ M.IsAlternatingPath basisWeight (s : BasisPoset C Ω) p.1 p.2}.Finite := by
  rw [← weight_totalBoundary]
  exact (isMorse_totalBoundary h hM).finite_isAlternatingPath_critical s.2

/-- The boundary operator of the Morse complex: the image of a critical basis element `s` is the sum
of `w(p) • p_•` over all alternating paths `p = (s ≻ d(b₁) ≺ b₁ ≻ ⋯ ≺ bₙ ≻ t)` that begin at `s`
and end at a critical basis element `p_• = t`. The path is given by the list of the lower elements
`d(b₁), …, d(bₙ)` and by `t`. -/
theorem morseComplex_d {m n : ℤ} (s : {s : M.critical // basisDim (s : BasisPoset C Ω) = m}) :
    ((morseComplex h hM).d m n).hom (Finsupp.single s (1 : R)) =
      ∑ᶠ p ∈ {p : List (BasisPoset C Ω) ×
            {t : M.critical // basisDim (t : BasisPoset C Ω) = n} |
          M.IsAlternatingPath basisWeight (s : BasisPoset C Ω) p.1 p.2},
        Finsupp.single p.2 (M.pathWeight basisWeight s p.1 p.2) := by
  rw [← weight_totalBoundary]
  exact (isMorse_totalBoundary h hM).morseComplex_d_single isDifferential_totalBoundary s

theorem rel_down_sub_one (d : ℤ) : (ComplexShape.down ℤ).Rel d (d - 1) := sub_add_cancel d 1

variable (R) in
/-- The atom chain complex `Atom(d)`: the complex `⋯ → 0 → R --𝟙--> R → 0 → ⋯` with the nontrivial
modules in the dimensions `d` and `d - 1`. -/
noncomputable def atomComplex (d : ℤ) : ChainComplex (ModuleCat.{u} R) ℤ :=
  HomologicalComplex.double (𝟙 (ModuleCat.of R R)) (rel_down_sub_one d)

/-- **The main theorem of discrete Morse theory for free chain complexes**: D. N. Kozlov, *Discrete
Morse theory for free chain complexes*, Theorem 2.1 (arXiv:cs/0504090). For a free chain complex `C`
with a finite basis in each degree and an acyclic matching, `C` is the direct sum of the Morse
complex and of an acyclic complex `T`. The complex `T` is the direct sum of the atom complexes
`Atom(dim b)` for the matched pairs `(a, b)`. The complex `C` may be unbounded in both directions.
-/
theorem nonempty_iso_morseComplex_biprod :
    Nonempty (C ≅ morseComplex h hM ⊞ ∐ fun p : M.pairs => atomComplex R (basisDim p.1.2)) ∧
      (∐ fun p : M.pairs => atomComplex R (basisDim p.1.2)).Acyclic := by
  have hrel : ∀ a ∈ M.lower, (ComplexShape.down ℤ).Rel (basisDim (M.up a)) (basisDim a) :=
    fun a ha => (basisDim_eq_of_covBy (M.covBy_up ha)).symm
  let E : M.lower ≃ M.pairs :=
    { toFun a := ⟨(a, M.up a), a.2, rfl⟩
      invFun p := ⟨p.1.1, p.2.1⟩
      left_inv _ := rfl
      right_inv p := Subtype.ext (Prod.ext rfl p.2.2) }
  have : (ComplexShape.down ℤ).HasNoLoop := ComplexShape.hasNoLoop_down one_ne_zero
  let e := isColimitPairCofan (M := M) (deg := basisDim) (ModuleCat.of R R) (LinearEquiv.refl R R)
    hrel
  let i : M.pairComplex R (ComplexShape.down ℤ) basisDim hrel ≅
      ∐ fun p : M.pairs => atomComplex R (basisDim p.1.2) :=
    e.coconePointUniqueUpToIso (colimit.isColimit _) ≪≫ Sigma.whiskerEquiv E fun a =>
      doubleCongr rfl (by change basisDim (M.up a) - 1 = _; rw [← hrel a a.2]; simp) _ _
  exact ⟨⟨isoFreeComplex C (basisOfDim C Ω) ≪≫
    (isMorse_totalBoundary h hM).isoBiprod isDifferential_totalBoundary hrel ≪≫
      biprod.mapIso (Iso.refl _) i⟩, fun n => (acyclic_pairComplex hrel n).of_iso i⟩

/-- D. N. Kozlov, *Discrete Morse theory for free chain complexes*, Theorem 2.1 (arXiv:cs/0504090),
as a homotopy equivalence between the complex and its Morse complex. -/
theorem nonempty_homotopyEquiv_morseComplex : Nonempty (HomotopyEquiv C (morseComplex h hM)) :=
  ⟨(isMorse_totalBoundary h hM).homotopyEquivOfBasis C (basisOfDim C Ω)⟩

/-- D. N. Kozlov, *Discrete Morse theory for free chain complexes*, abstract (arXiv:cs/0504090): the
complex and its Morse complex are quasi-isomorphic. -/
theorem quasiIso_morseComplex : ∃ f : C ⟶ morseComplex h hM, QuasiIso f :=
  have ⟨e⟩ := nonempty_homotopyEquiv_morseComplex h hM
  ⟨e.hom, inferInstance⟩

/-- D. N. Kozlov, *Discrete Morse theory for free chain complexes*, Remark 2 (arXiv:cs/0504090):
the complex and its Morse complex have the same homology, also if the complex is unbounded in both
directions. -/
theorem nonempty_homology_iso_morseComplex (n : ℤ) :
    Nonempty (C.homology n ≅ (morseComplex h hM).homology n) :=
  ⟨(isMorse_totalBoundary h hM).homologyIsoOfBasis C (basisOfDim C Ω) n⟩

end FreeChain

end TopComb
