module

public import TopComb.CechBorel.FixedPointModules.RegularCover
public import Mathlib.Algebra.Field.ZMod

/-!
# The transfer sequence of a double cover of pairs

Let `P → Q` be a double cover of pairs of simplicial sets, that is, a regular cover with the group
of order two. With coefficients in the field `𝔽₂` there are the pull-back
`Hⁿ(Q) → Hⁿ(P)`, the transfer `Hⁿ(P) → Hⁿ(Q)`, which adds up the values of a cocycle on the two
simplices over a simplex of `Q`, and the product `Hⁿ(Q) → Hⁿ⁺¹(Q)` with the characteristic class of
the cover. The product is described by functions on simplices
(`TopComb.FixedPointModules.DoubleLabel.edgeProduct`): a label `l` of the vertices of `P` that takes
different values on the two vertices over a vertex of `Q` determines a function `ω` on the
`1`-simplices of `Q`, the sum of the labels of the end points of a lift, and the product of `ω`
with `φ` has the value `ω(σ₀₁) φ(∂₀ σ)` on `σ`.

The sequence `Hⁿ(Q) → Hⁿ(P) → Hⁿ(Q) → Hⁿ⁺¹(Q) → Hⁿ⁺¹(P)` is exact:

* `TopComb.FixedPointModules.DoubleLabel.exists_transfer_eq`: exactness at the third term;
* `TopComb.FixedPointModules.DoubleLabel.exists_product_eq`: exactness at the fourth term;
* `TopComb.FixedPointModules.DoubleLabel.exists_pull_eq`: exactness at the second term.

This is classical, see A. Hatcher, *Algebraic Topology*, Section 3.G.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb.FixedPointModules

/-- **A labelled double cover**: a regular cover `P → Q` of pairs of simplicial sets with the group
of order two, a label of the vertices of `P` in `𝔽₂` that changes under the involution, and the
function `ω` on the `1`-simplices of `Q` whose value is the sum of the labels of the end points of a
lift. -/
structure DoubleLabel (P Q : SSetPair.{0}) where
  /-- The regular cover. -/
  cover : PairCover ℤˣ ⊥ P Q
  /-- The label of a vertex. -/
  label : P.right _⦋0⦌ → ZMod 2
  label_move : ∀ v, label (cover.move 0 (-1) v) = label v + 1
  /-- The function `ω` on the `1`-simplices of the base. -/
  edge : Q.right _⦋1⦌ → ZMod 2
  edge_proj : ∀ τ : P.right _⦋1⦌, edge (cover.proj.right.app (op ⦋1⦌) τ) =
    label (P.right.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op τ) +
      label (P.right.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op τ)

namespace DoubleLabel

variable {P Q : SSetPair.{0}} (D : DoubleLabel P Q)

/-- The projection on simplices. -/
abbrev proj (n : ℕ) : P.right _⦋n⦌ → Q.right _⦋n⦌ := D.cover.proj.right.app (op ⦋n⦌)

/-- The involution on simplices. -/
abbrev flip (n : ℕ) : P.right _⦋n⦌ → P.right _⦋n⦌ := D.cover.move n (-1)

/-- The label of the first vertex of a simplex. -/
def firstLabel (n : ℕ) (σ : P.right _⦋n⦌) : ZMod 2 :=
  D.label (P.right.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op σ)

/-- The two simplices over a simplex. -/
theorem eq_or_eq_flip {n : ℕ} {σ σ' : P.right _⦋n⦌} (h : D.proj n σ = D.proj n σ') :
    σ' = σ ∨ σ' = D.flip n σ := by
  obtain ⟨g, rfl⟩ := D.cover.exists_act n σ σ' h
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact .inl (D.cover.move_one n σ)
  · exact .inr rfl

/-- The involution is an involution. -/
theorem flip_flip {n : ℕ} (σ : P.right _⦋n⦌) : D.flip n (D.flip n σ) = σ := by
  rw [flip, ← D.cover.move_mul, show (-1 : ℤˣ) * -1 = 1 by decide, D.cover.move_one]

/-- A simplex and its image under the involution have the same projection. -/
theorem proj_flip {n : ℕ} (σ : P.right _⦋n⦌) : D.proj n (D.flip n σ) = D.proj n σ :=
  D.cover.proj_move n (-1) σ

/-- The label of the first vertex changes under the involution. -/
theorem firstLabel_flip {n : ℕ} (σ : P.right _⦋n⦌) :
    D.firstLabel n (D.flip n σ) = D.firstLabel n σ + 1 := by
  refine Eq.trans (congrArg D.label ?_) (D.label_move _)
  exact (ConcreteCategory.congr_hom ((D.cover.act (-1)).right.naturality
    (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) σ).symm

/-! ### Functions on simplices -/

/-- The coboundary modulo two. -/
theorem simplexCobd_two {K : SSet.{0}} {n : ℕ} (φ : K _⦋n⦌ → ZMod 2) (σ : K _⦋n + 1⦌) :
    simplexCobd K n φ σ = ∑ i : Fin (n + 2), φ (K.δ i σ) := by
  rw [simplexCobd_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zsmul_eq_mul]
  push_cast
  rw [CharTwo.neg_eq, one_pow, one_mul]

/-- **The transfer of functions**: the sum of the values on the two simplices over a simplex. -/
def transferValues (n : ℕ) : (P.right _⦋n⦌ → ZMod 2) →ₗ[ZMod 2] (Q.right _⦋n⦌ → ZMod 2) where
  toFun φ τ := φ (D.cover.surjective n τ).choose + φ (D.flip n (D.cover.surjective n τ).choose)
  map_add' _ _ := funext fun _ ↦ add_add_add_comm _ _ _ _
  map_smul' a _ := funext fun _ ↦ (mul_add a _ _).symm

/-- The value of the transfer on the image of a simplex. -/
theorem transferValues_proj {n : ℕ} (φ : P.right _⦋n⦌ → ZMod 2) (σ : P.right _⦋n⦌) :
    D.transferValues n φ (D.proj n σ) = φ σ + φ (D.flip n σ) := by
  let σ' := (D.cover.surjective n (D.proj n σ)).choose
  have h : D.proj n σ' = D.proj n σ := (D.cover.surjective n (D.proj n σ)).choose_spec
  change φ σ' + φ (D.flip n σ') = _
  rcases D.eq_or_eq_flip h.symm with h₁ | h₁
  · rw [h₁]
  · rw [h₁, flip_flip, add_comm]

/-- Two functions on the simplices of the base are equal if their pull-backs are equal. -/
theorem ext_proj {n : ℕ} {φ ψ : Q.right _⦋n⦌ → ZMod 2} (h : ∀ σ, φ (D.proj n σ) = ψ (D.proj n σ)) :
    φ = ψ := D.cover.comp_proj_injective (funext h)

/-- The transfer commutes with the coboundary. -/
theorem simplexCobd_transferValues {n : ℕ} (φ : P.right _⦋n⦌ → ZMod 2) :
    simplexCobd Q.right n (D.transferValues n φ) =
      D.transferValues (n + 1) (simplexCobd P.right n φ) := by
  refine D.ext_proj fun σ ↦ ?_
  rw [transferValues_proj, simplexCobd_two, simplexCobd_two, simplexCobd_two,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h₁ : Q.right.δ i (D.proj (n + 1) σ) = D.proj n (P.right.δ i σ) :=
    (SSet.δ_naturality_apply D.cover.proj.right i σ).symm
  have h₂ : P.right.δ i (D.flip (n + 1) σ) = D.flip n (P.right.δ i σ) :=
    (SSet.δ_naturality_apply (D.cover.act (-1)).right i σ).symm
  rw [h₁, h₂, transferValues_proj]

/-- The transfer of a pull-back is zero. -/
theorem transferValues_comp_proj {n : ℕ} (φ : Q.right _⦋n⦌ → ZMod 2) :
    D.transferValues n (φ ∘ D.proj n) = 0 := by
  refine D.ext_proj fun σ ↦ ?_
  rw [transferValues_proj, Function.comp_apply, Function.comp_apply, proj_flip]
  exact CharTwo.add_self_eq_zero _

/-- A function with transfer zero is a pull-back. -/
theorem exists_comp_proj_eq {n : ℕ} {φ : P.right _⦋n⦌ → ZMod 2} (h : D.transferValues n φ = 0) :
    ∃ ψ : Q.right _⦋n⦌ → ZMod 2, ψ ∘ D.proj n = φ := by
  refine ⟨fun τ ↦ φ (D.cover.surjective n τ).choose, funext fun σ ↦ ?_⟩
  have h₁ := (D.cover.surjective n (D.proj n σ)).choose_spec
  rcases D.eq_or_eq_flip h₁.symm with h₂ | h₂
  · exact congrArg φ h₂
  · refine (congrArg φ h₂).trans ?_
    have h₃ := (D.transferValues_proj φ σ).symm.trans (congrFun h (D.proj n σ))
    exact (CharTwo.add_eq_zero.1 h₃).symm

/-- A function on the simplices of the base vanishes on the subcomplex if its pull-back does. -/
theorem vanishesOn_of_comp_proj {n : ℕ} {ψ : Q.right _⦋n⦌ → ZMod 2}
    (h : VanishesOn (pairSub P) (ψ ∘ D.proj n)) : VanishesOn (pairSub Q) ψ := fun τ hτ ↦ by
  obtain ⟨σ, rfl⟩ := D.cover.surjective n τ
  exact h σ (D.cover.mem_sub n σ hτ)

/-- The simplices of the subcomplex are mapped to the subcomplex. -/
theorem proj_mem {n : ℕ} {σ : P.right _⦋n⦌} (hσ : σ ∈ (pairSub P).obj (op ⦋n⦌)) :
    D.proj n σ ∈ (pairSub Q).obj (op ⦋n⦌) := by
  obtain ⟨a, rfl⟩ := mem_pairSub.1 hσ
  refine mem_pairSub.2 ⟨D.cover.proj.left.app _ a, ?_⟩
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (MorphismProperty.Arrow.w D.cover.proj) (op ⦋n⦌)) a

/-- The transfer of a function that vanishes on the subcomplex vanishes on the subcomplex. -/
theorem vanishesOn_transferValues {n : ℕ} {φ : P.right _⦋n⦌ → ZMod 2}
    (h : VanishesOn (pairSub P) φ) : VanishesOn (pairSub Q) (D.transferValues n φ) :=
  D.vanishesOn_of_comp_proj fun σ hσ ↦ by
    refine (D.transferValues_proj φ σ).trans ?_
    rw [h σ hσ, h _ (D.cover.move_mem (-1) hσ), add_zero]

/-- The function `σ ↦ l(σ₀) φ(p σ)`. -/
def labelProduct (n : ℕ) (φ : Q.right _⦋n⦌ → ZMod 2) (σ : P.right _⦋n⦌) : ZMod 2 :=
  D.firstLabel n σ * φ (D.proj n σ)

/-- **The product with the characteristic function of the cover** has the value `ω(σ₀₁) φ(∂₀ σ)` on
`σ`. -/
def edgeProduct (n : ℕ) (φ : Q.right _⦋n⦌ → ZMod 2) (σ : Q.right _⦋n + 1⦌) : ZMod 2 :=
  D.edge (Q.right.map (SimplexCategory.subinterval (n := n + 1) 0 1 (by omega)).op σ) *
    φ (Q.right.δ 0 σ)

/-- The transfer of `σ ↦ l(σ₀) φ(p σ)` is `φ`. -/
theorem transferValues_labelProduct {n : ℕ} (φ : Q.right _⦋n⦌ → ZMod 2) :
    D.transferValues n (D.labelProduct n φ) = φ := by
  refine D.ext_proj fun σ ↦ ?_
  rw [transferValues_proj, labelProduct, labelProduct, firstLabel_flip, proj_flip,
    ← add_mul, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, one_mul]

/-- The function `σ ↦ l(σ₀) φ(p σ)` vanishes on the subcomplex if `φ` does. -/
theorem vanishesOn_labelProduct {n : ℕ} {φ : Q.right _⦋n⦌ → ZMod 2}
    (h : VanishesOn (pairSub Q) φ) : VanishesOn (pairSub P) (D.labelProduct n φ) := fun σ hσ ↦ by
  rw [labelProduct, h _ (D.proj_mem hσ), mul_zero]

/-- The product with the characteristic function vanishes on the subcomplex if `φ` does. -/
theorem vanishesOn_edgeProduct {n : ℕ} {φ : Q.right _⦋n⦌ → ZMod 2}
    (h : VanishesOn (pairSub Q) φ) : VanishesOn (pairSub Q) (D.edgeProduct n φ) := fun σ hσ ↦ by
  have h₁ : φ (Q.right.δ 0 σ) = 0 :=
    h _ ((pairSub Q).map (SimplexCategory.δ (0 : Fin (n + 2))).op hσ)
  rw [edgeProduct, h₁, mul_zero]

/-- **The coboundary of** `σ ↦ l(σ₀) φ(p σ)`. -/
theorem simplexCobd_labelProduct {n : ℕ} (φ : Q.right _⦋n⦌ → ZMod 2) :
    simplexCobd P.right n (D.labelProduct n φ) =
      D.labelProduct (n + 1) (simplexCobd Q.right n φ) + D.edgeProduct n φ ∘ D.proj (n + 1) := by
  funext σ
  let v (i : Fin (n + 2)) : ZMod 2 :=
    D.label (P.right.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op σ)
  have hδ (i : Fin (n + 2)) : D.proj n (P.right.δ i σ) = Q.right.δ i (D.proj (n + 1) σ) :=
    SSet.δ_naturality_apply D.cover.proj.right i σ
  have hcomp {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n + 1⦌) (j : Fin (m + 1)) :
      P.right.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op (P.right.map θ.op σ) =
        P.right.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (θ j)).op σ := by
    rw [← ConcreteCategory.comp_apply, ← P.right.map_comp, ← op_comp, SimplexCategory.const_comp]
    rfl
  have h₀ : D.firstLabel n (P.right.δ 0 σ) = v 1 := congrArg D.label (hcomp (SimplexCategory.δ 0) 0)
  have h₁ (i : Fin (n + 1)) : D.firstLabel n (P.right.δ i.succ σ) = v 0 :=
    congrArg D.label (hcomp (SimplexCategory.δ i.succ) 0)
  have h₂ : D.edgeProduct n φ (D.proj (n + 1) σ) =
      (v 1 + v 0) * φ (Q.right.δ 0 (D.proj (n + 1) σ)) := by
    refine congrArg (· * _) ?_
    have h₃ : Q.right.map (SimplexCategory.subinterval (n := n + 1) 0 1 (by omega)).op
        (D.proj (n + 1) σ) = D.proj 1 (P.right.map
          (SimplexCategory.subinterval (n := n + 1) 0 1 (by omega)).op σ) :=
      (ConcreteCategory.congr_hom (D.cover.proj.right.naturality
        (SimplexCategory.subinterval (n := n + 1) 0 1 (by omega)).op) σ).symm
    rw [h₃, D.edge_proj]
    exact congrArg₂ (· + ·) (congrArg D.label (hcomp _ 1)) (congrArg D.label (hcomp _ 0))
  have h₄ : simplexCobd P.right n (D.labelProduct n φ) σ =
      v 1 * φ (Q.right.δ 0 (D.proj (n + 1) σ)) +
        v 0 * ∑ i : Fin (n + 1), φ (Q.right.δ i.succ (D.proj (n + 1) σ)) := by
    rw [simplexCobd_two]
    refine (Fin.sum_univ_succ _).trans ?_
    rw [Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ ↦ ?_)
    · rw [labelProduct, h₀, hδ]
    · rw [labelProduct, h₁, hδ]
  have h₅ : D.labelProduct (n + 1) (simplexCobd Q.right n φ) σ =
      v 0 * (φ (Q.right.δ 0 (D.proj (n + 1) σ)) +
        ∑ i : Fin (n + 1), φ (Q.right.δ i.succ (D.proj (n + 1) σ))) := by
    refine congrArg (v 0 * ·) ?_
    rw [simplexCobd_two]
    exact Fin.sum_univ_succ _
  rw [Pi.add_apply, Function.comp_apply, h₂, h₄, h₅]
  exact (show ∀ a b c d : ZMod 2, b * c + a * d = a * (c + d) + (b + a) * c by decide) _ _ _ _

/-! ### The homomorphisms in cohomology -/

/-- A linear map on the relative cocycles that vanishes on the coboundaries defines a linear map on
the cohomology. -/
def descend {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {n : ℕ} {P : SSetPair.{0}}
    (f : relCocycles (ZMod 2) P n →ₗ[ZMod 2] V)
    (h : ∀ φ, relClass (ZMod 2) P n φ = 0 → f φ = 0) :
    (relCochains (ZMod 2) P).homology n →ₗ[ZMod 2] V :=
  (LinearMap.ker (relClass (ZMod 2) P n)).liftQ f (fun φ hφ ↦ h φ hφ) ∘ₗ
    ((relClass (ZMod 2) P n).quotKerEquivOfSurjective surjective_relClass).symm.toLinearMap

/-- The value on the class of a cocycle. -/
theorem descend_relClass {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {n : ℕ}
    {P : SSetPair.{0}} (f : relCocycles (ZMod 2) P n →ₗ[ZMod 2] V)
    (h : ∀ φ, relClass (ZMod 2) P n φ = 0 → f φ = 0) (φ : relCocycles (ZMod 2) P n) :
    descend f h (relClass (ZMod 2) P n φ) = f φ := by
  have h₁ : ((relClass (ZMod 2) P n).quotKerEquivOfSurjective surjective_relClass).symm
      (relClass (ZMod 2) P n φ) = Submodule.Quotient.mk φ :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  rw [descend, LinearMap.comp_apply, LinearEquiv.coe_coe, h₁]
  rfl

/-- The transfer on relative cocycles. -/
def transferCocycles (n : ℕ) : relCocycles (ZMod 2) P n →ₗ[ZMod 2] relCocycles (ZMod 2) Q n :=
  ((D.transferValues n).comp (relCocycles (ZMod 2) P n).subtype).codRestrict _ fun φ ↦
    ⟨D.vanishesOn_transferValues φ.2.1, by
      rw [LinearMap.comp_apply, simplexCobd_transferValues]
      exact (congrArg _ φ.2.2).trans (map_zero _)⟩

/-- **The transfer** `Hⁿ(P; 𝔽₂) → Hⁿ(Q; 𝔽₂)`. -/
def transfer (n : ℕ) : (relCochains (ZMod 2) P).homology n →ₗ[ZMod 2]
    (relCochains (ZMod 2) Q).homology n :=
  descend ((relClass (ZMod 2) Q n).comp (D.transferCocycles n)) fun φ hφ ↦ by
    refine (relClass_eq_zero_iff _).2 ?_
    have h := (relClass_eq_zero_iff _).1 hφ
    cases n with
    | zero => exact (congrArg (D.transferValues 0) h).trans (map_zero _)
    | succ n =>
      obtain ⟨w, hw, h₁⟩ := h
      refine ⟨D.transferValues n w, D.vanishesOn_transferValues hw, ?_⟩
      exact (D.simplexCobd_transferValues w).trans (congrArg (D.transferValues (n + 1)) h₁)

/-- The transfer of the class of a cocycle. -/
theorem transfer_relClass {n : ℕ} (φ : relCocycles (ZMod 2) P n) :
    D.transfer n (relClass (ZMod 2) P n φ) = relClass (ZMod 2) Q n (D.transferCocycles n φ) :=
  descend_relClass _ _ φ

/-- The product with the characteristic function maps cocycles to cocycles. -/
theorem edgeProduct_mem_relCocycles {n : ℕ} {φ : Q.right _⦋n⦌ → ZMod 2}
    (h : φ ∈ relCocycles (ZMod 2) Q n) : D.edgeProduct n φ ∈ relCocycles (ZMod 2) Q (n + 1) := by
  refine ⟨D.vanishesOn_edgeProduct h.1, D.ext_proj fun σ ↦ ?_⟩
  have h₁ := D.simplexCobd_labelProduct φ
  have h₂ : D.labelProduct (n + 1) (simplexCobd Q.right n φ) = 0 := by
    rw [h.2]
    exact funext fun _ ↦ mul_zero _
  rw [h₂, zero_add] at h₁
  have h₃ := congrArg (simplexCobd P.right (n + 1)) h₁
  rw [simplexCobd_simplexCobd, simplexCobd_comp] at h₃
  exact (congrFun h₃ σ).symm

/-- The coboundary of `σ ↦ l(σ₀) φ(p σ)` for a cocycle `φ`. -/
theorem simplexCobd_labelProduct_of_cocycle {n : ℕ} {φ : Q.right _⦋n⦌ → ZMod 2}
    (h : simplexCobd Q.right n φ = 0) :
    simplexCobd P.right n (D.labelProduct n φ) = D.edgeProduct n φ ∘ D.proj (n + 1) := by
  have h₂ : D.labelProduct (n + 1) (simplexCobd Q.right n φ) = 0 := by
    rw [h]
    exact funext fun _ ↦ mul_zero _
  rw [simplexCobd_labelProduct, h₂, zero_add]

/-- **The product with the characteristic class is zero**: if the class of the product of a cocycle
`φ` with the characteristic function is zero, then the class of `φ` is a transfer. -/
theorem exists_transfer_eq {n : ℕ} (φ : relCocycles (ZMod 2) Q n)
    (h : relClass (ZMod 2) Q (n + 1) ⟨_, D.edgeProduct_mem_relCocycles φ.2⟩ = 0) :
    ∃ y, D.transfer n y = relClass (ZMod 2) Q n φ := by
  obtain ⟨b, hb, h₁⟩ := (relClass_eq_zero_iff _).1 h
  let ψ : relCocycles (ZMod 2) P n := ⟨D.labelProduct n φ.1 + b ∘ D.proj n,
    (D.vanishesOn_labelProduct φ.2.1).add fun σ hσ ↦ hb _ (D.proj_mem hσ), by
      rw [map_add, D.simplexCobd_labelProduct_of_cocycle φ.2.2, simplexCobd_comp]
      have h₂ : D.edgeProduct n φ.1 = simplexCobd Q.right n b := h₁.symm
      rw [h₂]
      exact funext fun _ ↦ CharTwo.add_self_eq_zero _⟩
  refine ⟨relClass (ZMod 2) P n ψ, (D.transfer_relClass ψ).trans (congrArg _ (Subtype.ext ?_))⟩
  change D.transferValues n (D.labelProduct n φ.1 + b ∘ D.proj n) = φ.1
  rw [map_add, transferValues_labelProduct, transferValues_comp_proj, add_zero]

/-- The pull-back of a class. -/
abbrev pull (n : ℕ) : (relCochains (ZMod 2) Q).homology n →ₗ[ZMod 2]
    (relCochains (ZMod 2) P).homology n := D.cover.pull (ZMod 2) n

/-- The transfer of a pull-back is zero. -/
theorem transfer_pull {n : ℕ} (x : (relCochains (ZMod 2) Q).homology n) :
    D.transfer n (D.pull n x) = 0 := by
  obtain ⟨φ, rfl⟩ := surjective_relClass x
  rw [pull, D.cover.pull_relClass, transfer_relClass]
  refine (congrArg _ (Subtype.ext ?_)).trans (map_zero _)
  exact D.transferValues_comp_proj φ.1

/-- The pull-back of a product with the characteristic class is zero. -/
theorem pull_edgeProduct {n : ℕ} (φ : relCocycles (ZMod 2) Q n) :
    D.pull (n + 1) (relClass (ZMod 2) Q (n + 1) ⟨_, D.edgeProduct_mem_relCocycles φ.2⟩) = 0 := by
  rw [pull, D.cover.pull_relClass]
  exact (relClass_eq_zero_iff _).2 ⟨D.labelProduct n φ.1, D.vanishesOn_labelProduct φ.2.1,
    D.simplexCobd_labelProduct_of_cocycle φ.2.2⟩

/-- **A class with pull-back zero** is a product with the characteristic class. -/
theorem exists_product_eq {n : ℕ} (x : (relCochains (ZMod 2) Q).homology (n + 1))
    (h : D.pull (n + 1) x = 0) : ∃ φ : relCocycles (ZMod 2) Q n,
      relClass (ZMod 2) Q (n + 1) ⟨_, D.edgeProduct_mem_relCocycles φ.2⟩ = x := by
  obtain ⟨ξ, rfl⟩ := surjective_relClass x
  rw [pull, D.cover.pull_relClass] at h
  obtain ⟨z, hz, h₁⟩ := (relClass_eq_zero_iff _).1 h
  have h₁' : ξ.1 ∘ D.proj (n + 1) = simplexCobd P.right n z := h₁.symm
  let η : relCocycles (ZMod 2) Q n := ⟨D.transferValues n z, D.vanishesOn_transferValues hz, by
    rw [simplexCobd_transferValues, ← h₁', transferValues_comp_proj]⟩
  refine ⟨η, (relClass_eq_iff _ _).2 ?_⟩
  obtain ⟨c, hc⟩ := D.exists_comp_proj_eq (φ := D.labelProduct n η.1 + z) (by
    rw [map_add, transferValues_labelProduct]
    exact funext fun _ ↦ CharTwo.add_self_eq_zero _)
  refine ⟨c, D.vanishesOn_of_comp_proj ?_, D.ext_proj fun σ ↦ ?_⟩
  · rw [hc]
    exact (D.vanishesOn_labelProduct η.2.1).add hz
  · have h₂ := congrFun (congrArg (simplexCobd P.right n) hc) σ
    rw [simplexCobd_comp, map_add, D.simplexCobd_labelProduct_of_cocycle η.2.2, ← h₁'] at h₂
    refine h₂.trans ?_
    exact (CharTwo.sub_eq_add (R := ZMod 2) _ _).symm

/-- **A class with transfer zero** is a pull-back. -/
theorem exists_pull_eq {n : ℕ} (y : (relCochains (ZMod 2) P).homology n)
    (h : D.transfer n y = 0) : ∃ x, D.pull n x = y := by
  obtain ⟨υ, rfl⟩ := surjective_relClass y
  rw [transfer_relClass] at h
  have h₀ := (relClass_eq_zero_iff _).1 h
  have key : ∀ υ' : relCocycles (ZMod 2) P n, D.transferValues n υ'.1 = 0 →
      ∃ x, D.pull n x = relClass (ZMod 2) P n υ' := fun υ' hυ ↦ by
    obtain ⟨ξ, hξ⟩ := D.exists_comp_proj_eq hυ
    refine ⟨relClass (ZMod 2) Q n ⟨ξ, D.vanishesOn_of_comp_proj (hξ ▸ υ'.2.1),
      D.ext_proj fun σ ↦ ?_⟩, ?_⟩
    · have h₁ := congrFun (congrArg (simplexCobd P.right n) hξ) σ
      rw [simplexCobd_comp, υ'.2.2] at h₁
      exact h₁
    · rw [pull, D.cover.pull_relClass]
      exact congrArg _ (Subtype.ext hξ)
  cases n with
  | zero => exact key υ h₀
  | succ n =>
    obtain ⟨c, hc, h₁⟩ := h₀
    have h₁' : D.transferValues (n + 1) υ.1 = simplexCobd Q.right n c := h₁.symm
    let β : relCocycles (ZMod 2) P (n + 1) := ⟨simplexCobd P.right n (D.labelProduct n c),
      (D.vanishesOn_labelProduct hc).cobd, simplexCobd_simplexCobd _⟩
    have hβ : relClass (ZMod 2) P (n + 1) β = 0 :=
      (relClass_eq_zero_iff _).2 ⟨_, D.vanishesOn_labelProduct hc, rfl⟩
    obtain ⟨x, hx⟩ := key (υ - β) (by
      change D.transferValues (n + 1) (υ.1 - simplexCobd P.right n (D.labelProduct n c)) = 0
      rw [map_sub, ← simplexCobd_transferValues, transferValues_labelProduct, h₁', sub_self])
    exact ⟨x, hx.trans (by rw [map_sub, hβ, sub_zero])⟩

end DoubleLabel

end TopComb.FixedPointModules
