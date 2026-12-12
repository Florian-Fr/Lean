module

public import TopComb.Connectivity.AugChains
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.Order.Sum.Order

/-!
# The augmented chains of a join

For abstract simplicial complexes `K` on `α` and `L` on `β`, with linearly ordered vertices, order
the vertices of the join `K ∗ L` (on `α ⊕ β`) lexicographically, those of `K` first
(`TopComb.sumLexOrder`). Then the augmented chain complex of the join is the tensor product of the
augmented chain complexes of the factors (`TopComb.augChainsJoinIso`):

`C̃(K ∗ L) ≅ C̃(K) ⊗ C̃(L)`.

The faces of `K ∗ L` with `n` vertices are the disjoint unions `σ ⊔ τ` of a face or the empty face
`σ` of `K` with `p` vertices and a face or the empty face `τ` of `L` with `q` vertices, `p + q = n`
(`TopComb.joinFace`). Deleting the `j`-th vertex of `τ` from `σ ⊔ τ` deletes its `(p + j)`-th
vertex, which carries the Koszul sign `(-1)^p` of the tensor product of chain complexes.

See J. Milnor, *Construction of universal bundles. II*, Ann. of Math. 63 (1956), §2, and
A. Hatcher, *Algebraic Topology*, §3.B.
-/

@[expose] public section

noncomputable section

open CategoryTheory Finsupp MonoidalCategory
open scoped TensorProduct

namespace TopComb

variable {α β : Type} [LinearOrder α] [LinearOrder β]

variable (α β) in
/-- The lexicographic order on `α ⊕ β`: the vertices of the left summand come first. -/
abbrev sumLexOrder : LinearOrder (α ⊕ β) := inferInstanceAs (LinearOrder (α ⊕ₗ β))

theorem sumLex_inl_lt_inl {a c : α} :
    @LT.lt (α ⊕ β) (sumLexOrder α β).toLT (Sum.inl c) (Sum.inl a) ↔ c < a :=
  Sum.Lex.inl_lt_inl_iff

theorem sumLex_inr_lt_inr {b c : β} :
    @LT.lt (α ⊕ β) (sumLexOrder α β).toLT (Sum.inr c) (Sum.inr b) ↔ c < b :=
  Sum.Lex.inr_lt_inr_iff

theorem sumLex_inl_lt_inr {a : α} {b : β} :
    @LT.lt (α ⊕ β) (sumLexOrder α β).toLT (Sum.inl a) (Sum.inr b) :=
  Sum.Lex.inl_lt_inr a b

theorem sumLex_not_inr_lt_inl {a : α} {b : β} :
    ¬ @LT.lt (α ⊕ β) (sumLexOrder α β).toLT (Sum.inr b) (Sum.inl a) :=
  Sum.Lex.not_inr_lt_inl

omit [LinearOrder α] [LinearOrder β] in
theorem card_filter_disjSum (s : Finset α) (t : Finset β) (P : α ⊕ β → Prop) [DecidablePred P] :
    ((s.disjSum t).filter P).card =
      (s.filter (fun a => P (Sum.inl a))).card + (t.filter (fun b => P (Sum.inr b))).card := by
  rw [← Finset.card_disjSum]
  congr 1
  ext (x | x) <;> simp

/-- The sign of deleting a vertex of the left factor from a join face. -/
theorem augSign_disjSum_inl (s : Finset α) (t : Finset β) (a : α) :
    @augSign (α ⊕ β) (sumLexOrder α β) (s.disjSum t) (Sum.inl a) = augSign s a := by
  unfold augSign
  rw [card_filter_disjSum]
  simp [sumLex_inl_lt_inl, sumLex_not_inr_lt_inl]

/-- The sign of deleting a vertex of the right factor from a join face: the Koszul sign. -/
theorem augSign_disjSum_inr (s : Finset α) (t : Finset β) (b : β) :
    @augSign (α ⊕ β) (sumLexOrder α β) (s.disjSum t) (Sum.inr b) =
      (-1) ^ s.card * augSign t b := by
  unfold augSign
  rw [card_filter_disjSum, pow_add]
  simp [sumLex_inl_lt_inr, sumLex_inr_lt_inr]

variable {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}

/-- The join of a face (or the empty face) of `K` and a face (or the empty face) of `L`. -/
def joinFace {p q n : ℕ} (h : p + q = n) (σ : AugFace K p) (τ : AugFace L q) :
    AugFace (K.join L) n := by
  refine ⟨σ.1.disjSum τ.1, ?_, by rw [Finset.card_disjSum, σ.2.2, τ.2.2, h]⟩
  by_cases hst : σ.1 = ∅ ∧ τ.1 = ∅
  · left
    rw [hst.1, hst.2]
    rfl
  · right
    rw [AbstractSimplicialComplex.disjSum_mem_join_iff]
    refine ⟨?_, σ.2.1, τ.2.1⟩
    rw [not_and_or] at hst
    rcases hst with h | h
    · exact Or.inl (Finset.nonempty_iff_ne_empty.2 h)
    · exact Or.inr (Finset.nonempty_iff_ne_empty.2 h)

@[simp]
theorem joinFace_val {p q n : ℕ} (h : p + q = n) (σ : AugFace K p) (τ : AugFace L q) :
    (joinFace h σ τ).1 = σ.1.disjSum τ.1 :=
  rfl

/-- The left part of a join face. -/
def leftFace {n : ℕ} (ρ : AugFace (K.join L) n) : AugFace K ρ.1.toLeft.card := by
  refine ⟨ρ.1.toLeft, ?_, rfl⟩
  rcases ρ.2.1 with h | h
  · left; rw [h]; rfl
  · exact ((AbstractSimplicialComplex.mem_join_iff.1 h).2.1)

/-- The right part of a join face. -/
def rightFace {n : ℕ} (ρ : AugFace (K.join L) n) : AugFace L ρ.1.toRight.card := by
  refine ⟨ρ.1.toRight, ?_, rfl⟩
  rcases ρ.2.1 with h | h
  · left; rw [h]; rfl
  · exact ((AbstractSimplicialComplex.mem_join_iff.1 h).2.2)

omit [LinearOrder α] [LinearOrder β] in
theorem leftFace_val {n : ℕ} (ρ : AugFace (K.join L) n) : (leftFace ρ).1 = ρ.1.toLeft := rfl

omit [LinearOrder α] [LinearOrder β] in
theorem rightFace_val {n : ℕ} (ρ : AugFace (K.join L) n) : (rightFace ρ).1 = ρ.1.toRight := rfl

variable (K) in
/-- The basis chain of a finite set of vertices, or zero if it is not a face (or the empty face)
with `n` vertices. -/
def chainOf (n : ℕ) {γ : Type} (K : AbstractSimplicialComplex γ) (t : Finset γ) :
    AugFace K n →₀ ℤ :=
  open Classical in
  if h : (t = ∅ ∨ t ∈ K) ∧ t.card = n then single ⟨t, h⟩ 1 else 0

omit [LinearOrder α] [LinearOrder β] in
theorem chainOf_val {γ : Type} {M : AbstractSimplicialComplex γ} {n : ℕ} (s : AugFace M n) :
    chainOf n M s.1 = single s 1 := by
  simp [chainOf, s.2]

omit [LinearOrder α] [LinearOrder β] in
theorem chainOf_of_not {γ : Type} {M : AbstractSimplicialComplex γ} {n : ℕ} {t : Finset γ}
    (ht : ¬ ((t = ∅ ∨ t ∈ M) ∧ t.card = n)) : chainOf n M t = 0 := by
  unfold chainOf
  exact dite_eq_right_of_eq_false (eq_false ht)

/-- The boundary of a face as a sum over its vertices. -/
theorem augBoundaryFace_eq_sum {γ : Type} [LinearOrder γ] {M : AbstractSimplicialComplex γ}
    {n : ℕ} (s : AugFace M (n + 1)) :
    augBoundaryFace M s = ∑ v ∈ s.1, augSign s.1 v • chainOf n M (s.1.erase v) := by
  rw [augBoundaryFace, ← Finset.sum_coe_sort s.1]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← AugFace.erase_val s v, chainOf_val]

theorem disjSum_erase_inl (s : Finset α) (t : Finset β) (a : α) :
    (s.disjSum t).erase (Sum.inl a) = (s.erase a).disjSum t := by
  ext (x | x) <;> simp

theorem disjSum_erase_inr (s : Finset α) (t : Finset β) (b : β) :
    (s.disjSum t).erase (Sum.inr b) = s.disjSum (t.erase b) := by
  ext (x | x) <;> simp

/-- **The boundary of a join face.** With the vertices of `K` first, deleting a vertex of `τ` from
`σ ⊔ τ` carries the extra sign `(-1)^p`, `p = |σ|`. -/
theorem augBoundaryFace_joinFace {p q n : ℕ} (h : p + q = n + 1) (σ : AugFace K p)
    (τ : AugFace L q) :
    @augBoundaryFace (α ⊕ β) (K.join L) (sumLexOrder α β) n (joinFace h σ τ) =
      ∑ a ∈ σ.1, augSign σ.1 a • chainOf n (K.join L) ((σ.1.erase a).disjSum τ.1) +
        (-1 : ℤ) ^ p •
          ∑ b ∈ τ.1, augSign τ.1 b • chainOf n (K.join L) (σ.1.disjSum (τ.1.erase b)) := by
  rw [@augBoundaryFace_eq_sum (α ⊕ β) (sumLexOrder α β), joinFace_val, Finset.sum_disjSum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [augSign_disjSum_inl, disjSum_erase_inl]
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [augSign_disjSum_inr, disjSum_erase_inr, σ.2.2, mul_smul]

variable (K L) in
/-- The join map on chains, `σ ⊗ τ ↦ σ ⊔ τ`, as a bilinear map. -/
def joinBilin (p q n : ℕ) (h : p + q = n) :
    (AugFace K p →₀ ℤ) →ₗ[ℤ] (AugFace L q →₀ ℤ) →ₗ[ℤ] (AugFace (K.join L) n →₀ ℤ) :=
  linearCombination ℤ fun σ => linearCombination ℤ fun τ => single (joinFace h σ τ) (1 : ℤ)

theorem joinBilin_single {p q n : ℕ} (h : p + q = n) (σ : AugFace K p) (τ : AugFace L q)
    (c d : ℤ) :
    joinBilin K L p q n h (single σ c) (single τ d) = single (joinFace h σ τ) (c * d) := by
  simp [joinBilin, smul_single]

theorem joinBilin_chainOf {p q n : ℕ} (h : p + q = n) (t : Finset α) (u : Finset β)
    (ht : t.card = p) (hu : u.card = q) :
    joinBilin K L p q n h (chainOf p K t) (chainOf q L u) =
      chainOf n (K.join L) (t.disjSum u) := by
  by_cases hT : (t = ∅ ∨ t ∈ K) ∧ t.card = p
  · by_cases hU : (u = ∅ ∨ u ∈ L) ∧ u.card = q
    · rw [show chainOf p K t = single ⟨t, hT⟩ 1 from chainOf_val (M := K) ⟨t, hT⟩,
        show chainOf q L u = single ⟨u, hU⟩ 1 from chainOf_val (M := L) ⟨u, hU⟩,
        joinBilin_single, mul_one, ← chainOf_val]
      rfl
    · rw [chainOf_of_not hU, map_zero, chainOf_of_not]
      rintro ⟨h1, -⟩
      refine hU ⟨?_, hu⟩
      rcases h1 with h1 | h1
      · exact Or.inl (Finset.disjSum_eq_empty.1 h1).2
      · have := (AbstractSimplicialComplex.mem_join_iff.1 h1).2.2
        rwa [Finset.toRight_disjSum] at this
  · rw [chainOf_of_not hT, map_zero, LinearMap.zero_apply, chainOf_of_not]
    rintro ⟨h1, -⟩
    refine hT ⟨?_, ht⟩
    rcases h1 with h1 | h1
    · exact Or.inl (Finset.disjSum_eq_empty.1 h1).1
    · have := (AbstractSimplicialComplex.mem_join_iff.1 h1).2.1
      rwa [Finset.toLeft_disjSum] at this

/-- Morphisms out of the tensor product of two free modules agree when they agree on pairs of
basis vectors. -/
theorem tensor_single_ext {A B : Type} {M : ModuleCat.{0} ℤ}
    {f g : ModuleCat.of ℤ (A →₀ ℤ) ⊗ ModuleCat.of ℤ (B →₀ ℤ) ⟶ M}
    (h : ∀ a b, f.hom (single a 1 ⊗ₜ single b 1) = g.hom (single a 1 ⊗ₜ single b 1)) :
    f = g := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
  induction x using Finsupp.induction_linear with
  | zero => simp only [TensorProduct.zero_tmul, map_zero]
  | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
  | single a c =>
    induction y using Finsupp.induction_linear with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
    | single b d =>
      rw [← smul_single_one a c, ← smul_single_one b d, TensorProduct.smul_tmul_smul,
        map_zsmul, map_zsmul, h]

/-- The morphism out of a free module given by the images of the basis vectors. -/
def freeDesc {X : Type} {N : ModuleCat.{0} ℤ} (v : X → N) : ModuleCat.of ℤ (X →₀ ℤ) ⟶ N :=
  ModuleCat.ofHom (linearCombination ℤ v)

theorem freeDesc_single {X : Type} {N : ModuleCat.{0} ℤ} (v : X → N) (x : X) :
    (freeDesc v).hom (single x 1) = v x := by
  rw [freeDesc, ModuleCat.hom_ofHom, linearCombination_single]
  exact @one_smul ℤ _ _ (Module.toDistribMulAction.toMulAction) (v x)

/-- Morphisms out of a chain group of `C̃(M)` agree when they agree on the basis. -/
theorem augChains_hom_ext {γ : Type} [LinearOrder γ] {M : AbstractSimplicialComplex γ} {n : ℕ}
    {N : ModuleCat.{0} ℤ} {f g : (augChains M).X n ⟶ N}
    (h : ∀ s : AugFace M n, f.hom (single s 1) = g.hom (single s 1)) : f = g :=
  ModuleCat.hom_ext (Finsupp.lhom_ext' fun s => LinearMap.ext_ring (h s))

/-- Morphisms out of `C̃_p(K) ⊗ C̃_q(L)` agree when they agree on pairs of basis vectors. -/
theorem augChains_tensor_hom_ext {p q : ℕ} {N : ModuleCat.{0} ℤ}
    {f g : ((curriedTensor (ModuleCat.{0} ℤ)).obj ((augChains K).X p)).obj ((augChains L).X q) ⟶ N}
    (h : ∀ (σ : AugFace K p) (τ : AugFace L q),
      f.hom (single σ 1 ⊗ₜ single τ 1) = g.hom (single σ 1 ⊗ₜ single τ 1)) : f = g :=
  tensor_single_ext h

variable (K L) in
/-- The augmented chain complex of the join, with the vertices of `K` first. -/
abbrev joinChains : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  @augChains (α ⊕ β) (K.join L) (sumLexOrder α β)

variable (K L) in
/-- The component `C̃_p(K) ⊗ C̃_q(L) → C̃_n(K ∗ L)` of the join map, `p + q = n`. -/
def joinComp (p q n : ℕ) (h : p + q = n) :
    ((curriedTensor (ModuleCat.{0} ℤ)).obj ((augChains K).X p)).obj ((augChains L).X q) ⟶
      (joinChains K L).X n :=
  ModuleCat.MonoidalCategory.tensorLift (M₁ := ModuleCat.of ℤ (AugFace K p →₀ ℤ))
    (M₂ := ModuleCat.of ℤ (AugFace L q →₀ ℤ)) (M₃ := ModuleCat.of ℤ (AugFace (K.join L) n →₀ ℤ))
    (fun x y => joinBilin K L p q n h x y)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp)

theorem joinComp_tmul {p q n : ℕ} (h : p + q = n) (x : AugFace K p →₀ ℤ)
    (y : AugFace L q →₀ ℤ) : (joinComp K L p q n h).hom (x ⊗ₜ y) = joinBilin K L p q n h x y :=
  rfl

theorem joinComp_single {p q n : ℕ} (h : p + q = n) (σ : AugFace K p) (τ : AugFace L q) :
    (joinComp K L p q n h).hom (single σ 1 ⊗ₜ single τ 1) = single (joinFace h σ τ) 1 := by
  show joinBilin K L p q n h (single σ 1) (single τ 1) = _
  rw [joinBilin_single, mul_one]

variable (K L) in
/-- The join map `C̃(K) ⊗ C̃(L) → C̃(K ∗ L)` in degree `n`. -/
def joinXHom (n : ℕ) :
    (HomologicalComplex.tensorObj (augChains K) (augChains L)).X n ⟶ (joinChains K L).X n :=
  HomologicalComplex.mapBifunctorDesc fun p q h => joinComp K L p q n h

omit [LinearOrder α] [LinearOrder β] in
theorem card_left_add_card_right {n : ℕ} (ρ : AugFace (K.join L) n) :
    ρ.1.toLeft.card + ρ.1.toRight.card = n :=
  Finset.card_toLeft_add_card_toRight.trans ρ.2.2

variable (K L) in
/-- The inverse of the join map in degree `n`: `σ ⊔ τ ↦ σ ⊗ τ`. -/
def joinXInv (n : ℕ) :
    (joinChains K L).X n ⟶ (HomologicalComplex.tensorObj (augChains K) (augChains L)).X n :=
  freeDesc fun ρ : AugFace (K.join L) n =>
    (HomologicalComplex.ιTensorObj (augChains K) (augChains L) _ _ n
      (card_left_add_card_right ρ)).hom (single (leftFace ρ) 1 ⊗ₜ single (rightFace ρ) 1)

theorem joinXInv_single {n : ℕ} (ρ : AugFace (K.join L) n) :
    (joinXInv K L n).hom (single ρ 1) =
      (HomologicalComplex.ιTensorObj (augChains K) (augChains L) _ _ n
        (card_left_add_card_right ρ)).hom (single (leftFace ρ) 1 ⊗ₜ single (rightFace ρ) 1) := by
  exact freeDesc_single _ ρ

/-- The summand inclusion of a pair of basis vectors depends only on their vertex sets. -/
theorem ιTensorObj_single_congr {p q p' q' n : ℕ} (h : p + q = n) (h' : p' + q' = n)
    (σ : AugFace K p) (τ : AugFace L q) (σ' : AugFace K p') (τ' : AugFace L q')
    (hσ : σ.1 = σ'.1) (hτ : τ.1 = τ'.1) :
    (HomologicalComplex.ιTensorObj (augChains K) (augChains L) p q n h).hom
        (single σ 1 ⊗ₜ single τ 1) =
      (HomologicalComplex.ιTensorObj (augChains K) (augChains L) p' q' n h').hom
        (single σ' 1 ⊗ₜ single τ' 1) := by
  obtain rfl : p = p' := σ.2.2.symm.trans (hσ ▸ σ'.2.2)
  obtain rfl : q = q' := τ.2.2.symm.trans (hτ ▸ τ'.2.2)
  obtain rfl : σ = σ' := AugFace.ext hσ
  obtain rfl : τ = τ' := AugFace.ext hτ
  rfl

variable (K L) in
/-- The join map is an isomorphism in each degree. -/
def joinXIso (n : ℕ) :
    (HomologicalComplex.tensorObj (augChains K) (augChains L)).X n ≅ (joinChains K L).X n where
  hom := joinXHom K L n
  inv := joinXInv K L n
  hom_inv_id := by
    refine HomologicalComplex.mapBifunctor.hom_ext fun p q h => ?_
    rw [joinXHom, HomologicalComplex.ι_mapBifunctorDesc_assoc, Category.comp_id]
    refine augChains_tensor_hom_ext fun σ τ => ?_
    rw [ModuleCat.comp_apply, joinComp_single, joinXInv_single]
    exact ιTensorObj_single_congr _ _ _ _ _ _ (Finset.toLeft_disjSum) (Finset.toRight_disjSum)
  inv_hom_id := by
    refine @augChains_hom_ext (α ⊕ β) (sumLexOrder α β) _ _ _ _ _ fun ρ => ?_
    rw [ModuleCat.comp_apply, joinXInv_single, ModuleCat.id_apply, ← ModuleCat.comp_apply,
      joinXHom, HomologicalComplex.ι_mapBifunctorDesc, joinComp_single]
    congr 1
    exact AugFace.ext Finset.toLeft_disjSum_toRight

/-- The first part of the differential of `C̃(K) ⊗ C̃(L)`, followed by the join map: deleting the
vertices of `σ`. -/
theorem d₁_joinXHom_single {p q n : ℕ} (h : p + q = n + 1) (σ : AugFace K p) (τ : AugFace L q) :
    (HomologicalComplex.mapBifunctor.d₁ (augChains K) (augChains L) (curriedTensor _)
      (ComplexShape.down ℕ) p q n ≫ joinXHom K L n).hom (single σ 1 ⊗ₜ single τ 1) =
      ∑ a ∈ σ.1, augSign σ.1 a • chainOf n (K.join L) ((σ.1.erase a).disjSum τ.1) := by
  cases p with
  | zero =>
    rw [HomologicalComplex.mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ (by simp)]
    rw [Finset.card_eq_zero.1 σ.2.2]
    simp
  | succ p =>
    rw [HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.down ℕ).Rel (p + 1) p
      from rfl) q n (show p + q = n by omega)]
    rw [show (ComplexShape.down ℕ).ε₁ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (p + 1, q) = 1
      from rfl, one_smul, Category.assoc, joinXHom, HomologicalComplex.ι_mapBifunctorDesc,
      ModuleCat.comp_apply, curriedTensor_map_app, ModuleCat.MonoidalCategory.whiskerRight_apply,
      augChains_d, ModuleCat.ofHom_apply, augBoundary_single, augBoundaryFace_eq_sum, joinComp_tmul,
      ← chainOf_val τ, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_zsmul, LinearMap.smul_apply, joinBilin_chainOf]
    · rw [Finset.card_erase_of_mem ha, σ.2.2]; rfl
    · exact τ.2.2

/-- The second part of the differential of `C̃(K) ⊗ C̃(L)`, followed by the join map: deleting the
vertices of `τ`, with the Koszul sign. -/
theorem d₂_joinXHom_single {p q n : ℕ} (h : p + q = n + 1) (σ : AugFace K p) (τ : AugFace L q) :
    (HomologicalComplex.mapBifunctor.d₂ (augChains K) (augChains L) (curriedTensor _)
      (ComplexShape.down ℕ) p q n ≫ joinXHom K L n).hom (single σ 1 ⊗ₜ single τ 1) =
      (-1 : ℤ) ^ p •
        ∑ b ∈ τ.1, augSign τ.1 b • chainOf n (K.join L) (σ.1.disjSum (τ.1.erase b)) := by
  cases q with
  | zero =>
    rw [HomologicalComplex.mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ (by simp)]
    rw [Finset.card_eq_zero.1 τ.2.2]
    simp
  | succ q =>
    rw [HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ _ (show (ComplexShape.down ℕ).Rel (q + 1) q
      from rfl) n (show p + q = n by omega)]
    rw [show (ComplexShape.down ℕ).ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (p, q + 1) =
      (-1 : ℤˣ) ^ p from rfl, Units.smul_def, Preadditive.zsmul_comp, Category.assoc, joinXHom,
      HomologicalComplex.ι_mapBifunctorDesc]
    simp only [ModuleCat.hom_zsmul, LinearMap.smul_apply, ChainComplex.of_d,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    congr 1
    rw [ModuleCat.comp_apply, curriedTensor_obj_map, ModuleCat.MonoidalCategory.whiskerLeft_apply,
      ModuleCat.ofHom_apply, augBoundary_single, augBoundaryFace_eq_sum, joinComp_tmul,
      ← chainOf_val σ, map_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [map_zsmul, joinBilin_chainOf]
    · exact σ.2.2
    · rw [Finset.card_erase_of_mem hb, τ.2.2]; rfl

variable (K L) in
/-- The join map commutes with the differentials. -/
theorem joinXIso_comm (n : ℕ) :
    (joinXIso K L (n + 1)).hom ≫ (joinChains K L).d (n + 1) n =
      (HomologicalComplex.tensorObj (augChains K) (augChains L)).d (n + 1) n ≫
        (joinXIso K L n).hom := by
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q hpq => ?_
  rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.add_comp, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁_assoc, HomologicalComplex.mapBifunctor.ι_D₂_assoc]
  dsimp only [joinXIso]
  rw [joinXHom, HomologicalComplex.ι_mapBifunctorDesc_assoc]
  refine augChains_tensor_hom_ext fun σ τ => ?_
  rw [ModuleCat.hom_add, LinearMap.add_apply, d₁_joinXHom_single hpq, d₂_joinXHom_single hpq,
    ModuleCat.comp_apply, joinComp_single, ChainComplex.of_d,
    ModuleCat.ofHom_apply, @augBoundary_single (α ⊕ β) (K.join L) (sumLexOrder α β),
    augBoundaryFace_joinFace]

variable (K L) in
/-- **The augmented chains of a join.** With the vertices of `K` before those of `L`,
`C̃(K ∗ L) ≅ C̃(K) ⊗ C̃(L)`. -/
def augChainsJoinIso :
    joinChains K L ≅ HomologicalComplex.tensorObj (augChains K) (augChains L) :=
  (HomologicalComplex.Hom.isoOfComponents (joinXIso K L) (by
    rintro i j (rfl : j + 1 = i)
    exact joinXIso_comm K L j)).symm

end TopComb
