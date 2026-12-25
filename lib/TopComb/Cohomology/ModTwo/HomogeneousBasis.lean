module

public import TopComb.Cohomology.ModTwo.CohomologyRing
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

@[expose] public section

/-!
# Homogeneous bases of the total cohomology

Let `H*(X) = Height.HRing X` be the total cohomology of a space with coefficients in `𝔽₂`.

* `homogeneousBasis β`: bases `β p` of the groups `Hᵖ(X)` give a basis of `H*(X)`, indexed by the
  pairs `(p, i)`.
* `degreeBasis B hB n`: if every element `B i` of a basis of `H*(X)` is homogeneous of degree
  `deg i`, then the elements of degree `n` form a basis of `Hⁿ(X)`; hence `dim Hⁿ(X)` is their
  number (`finrank_eq_card_degree`).
* `pullLinear g`: the map induced by `g` in total cohomology, as a linear map. It is injective if
  and only if it is injective in every degree (`pullRing_injective_iff`).
-/

noncomputable section

namespace TopComb

open Module
open TopComb.Postnikov (pull)

/-- A linear map that sends a basis to a linearly independent family is injective. -/
theorem injective_of_linearIndependent_basis {K V W I : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] (φ : V →ₗ[K] W) (b : Basis I K V)
    (h : LinearIndependent K (φ ∘ b)) : Function.Injective φ := by
  refine (injective_iff_map_eq_zero φ).mpr fun x hx ↦ ?_
  have h1 : Finsupp.linearCombination K (φ ∘ b) (b.repr x) = 0 := by
    rw [← Finsupp.apply_linearCombination, b.linearCombination_repr, hx]
  exact b.repr.map_eq_zero_iff.mp ((linearIndependent_iff.mp h) _ h1)

namespace Height

variable {X : Type} [TopologicalSpace X] {I : Type*}

/-- Bases of the groups `Hᵖ(X; 𝔽₂)` form a basis of `H*(X; 𝔽₂)`. -/
def homogeneousBasis {ι : ℕ → Type*} (β : ∀ p, Basis (ι p) F (H X p)) :
    Basis (Σ p, ι p) F (HRing X) := DFinsupp.basis β

@[simp] theorem homogeneousBasis_apply {ι : ℕ → Type*} (β : ∀ p, Basis (ι p) F (H X p))
    (s : Σ p, ι p) : homogeneousBasis β s = cls s.1 (β s.1 s.2) := by
  classical
  obtain ⟨p, i⟩ := s
  have h : homogeneousBasis β ⟨p, i⟩ = DFinsupp.mapRange.linearEquiv (fun p ↦ (β p).repr.symm)
      (sigmaFinsuppEquivDFinsupp (Finsupp.single ⟨p, i⟩ (1 : F))) := rfl
  rw [h, sigmaFinsuppEquivDFinsupp_single, DFinsupp.mapRange.linearEquiv_apply,
    DFinsupp.mapRange_single, Basis.repr_symm_single_one]
  rfl

variable (B : Basis I F (HRing X)) {deg : I → ℕ} (hB : ∀ i, ∃ a, B i = cls (deg i) a) (n : ℕ)

include hB in
theorem cls_component (i : I) : cls (deg i) (B i (deg i)) = B i := by
  obtain ⟨a, ha⟩ := hB i
  rw [ha, cls_apply_same]

/-- **The basis of `Hⁿ(X; 𝔽₂)`** consisting of the elements of degree `n` of a homogeneous basis of
`H*(X; 𝔽₂)`. -/
def degreeBasis : Basis {i // deg i = n} F (H X n) :=
  Basis.mk (v := fun i ↦ (B i.1 : HRing X) n) (by
    refine LinearIndependent.of_comp (cls n) ?_
    have : cls n ∘ (fun i : {i // deg i = n} ↦ (B i.1 : HRing X) n) = B ∘ Subtype.val :=
      funext fun i ↦ by
        obtain ⟨i, rfl⟩ := i
        exact cls_component B hB i
    rw [this]
    exact B.linearIndependent.comp _ Subtype.val_injective) (by
    rintro x -
    have h : ∀ z : HRing X, z n ∈
        Submodule.span F (Set.range fun i : {i // deg i = n} ↦ (B i.1 : HRing X) n) := by
      intro z
      have hz : z ∈ Submodule.span F (Set.range B) := B.span_eq ▸ Submodule.mem_top
      induction hz using Submodule.span_induction with
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul r x _ hx => exact Submodule.smul_mem _ r hx
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        by_cases hi : deg i = n
        · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
        · rw [← cls_component B hB i, cls_apply_ne (Ne.symm hi)]
          exact Submodule.zero_mem _
    have h1 := h (cls n x)
    rwa [cls_apply_same] at h1)

@[simp] theorem degreeBasis_apply (i : {i // deg i = n}) :
    degreeBasis B hB n i = (B i.1 : HRing X) n := Basis.mk_apply _ _ _

/-- The elements of the basis of `Hⁿ(X; 𝔽₂)` in `H*(X; 𝔽₂)`. -/
theorem cls_degreeBasis (i : {i // deg i = n}) : cls n (degreeBasis B hB n i) = B i.1 := by
  obtain ⟨i, rfl⟩ := i
  rw [degreeBasis_apply, cls_component B hB]

include B hB in
/-- The dimension of `Hⁿ(X; 𝔽₂)` is the number of elements of degree `n` of a homogeneous basis. -/
theorem finrank_eq_card_degree : finrank F (H X n) = Nat.card {i // deg i = n} :=
  finrank_eq_nat_card_basis (degreeBasis B hB n)

/-! ### Induced maps in total cohomology -/

variable {Y : Type} [TopologicalSpace Y]

/-- A map is injective in total cohomology if and only if it is injective in every degree. -/
theorem pullRing_injective_iff (g : C(X, Y)) :
    Function.Injective (pullRing g) ↔ ∀ p, Function.Injective (pull g R p) := by
  constructor
  · intro h p a b hab
    exact cls_injective p (h (by rw [pullRing_cls, pullRing_cls, hab]))
  · intro h x y hxy
    refine DFinsupp.ext fun p ↦ h p ?_
    have := congrArg (fun z : HRing X ↦ z p) hxy
    simpa only [pullRing_apply] using this

/-- The map `pullRing g` as a linear map. -/
def pullLinear (g : C(X, Y)) : HRing Y →ₗ[F] HRing X :=
  (cohomologyRingMap (K := F) (TopCat.ofHom g)).toLinearMap

@[simp] theorem pullLinear_apply (g : C(X, Y)) (x : HRing Y) : pullLinear g x = pullRing g x := rfl

end Height

end TopComb
