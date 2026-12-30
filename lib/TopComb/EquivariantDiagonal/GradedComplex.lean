module

public import TopComb.EquivariantDiagonal.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Submodule
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# The tensor square of a chain complex and its equivariant cohomology

Let `C` be a nonnegatively graded chain complex of vector spaces over the field with two elements.
The group with two elements acts on `C ⊗ C` by the exchange of the factors, and
`TopComb.EquivariantDiagonal.GradedComplex.square` is this complex. A chain map `f : C → E` induces
an equivariant chain map `f ⊗ f` (`TopComb.EquivariantDiagonal.GradedComplex.Hom.square`).

The theorem `TopComb.EquivariantDiagonal.square_pullback_eq_of_homotopy` says that `f ⊗ f` and
`g ⊗ g` induce the same map `H_G^*(E ⊗ E) → H_G^*(C ⊗ C)` if `f` and `g` are chain homotopic. The
homotopy between `f` and `g` is not assumed to be compatible with an action. If `f + g = ∂h + h∂`,
then the maps `h ⊗ f + g ⊗ h` and `x ⊗ y ↦ h y ⊗ h x` are a homotopy between `f ⊗ f` and `g ⊗ g`
that commutes with the exchange of the factors up to a further homotopy. The proof is given for an
equivariant chain map from `E ⊗ E` to another complex
(`TopComb.EquivariantDiagonal.pullback_eq_of_square`).
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Finset

namespace TopComb.EquivariantDiagonal

set_option backward.isDefEq.respectTransparency false

universe u v w

variable {A : Type u} {B : Type v} {W : Type w} [AddCommGroup A] [Module 𝔽₂ A]
  [AddCommGroup B] [Module 𝔽₂ B] [AddCommGroup W] [Module 𝔽₂ W]

/-! ### Projections to the parts of a grading -/

/-- The projection to the part of degree `q` of a direct sum decomposition. -/
def gradedPrj {gr : ℕ → Submodule 𝔽₂ A} (h : DirectSum.IsInternal gr) (q : ℕ) : A →ₗ[𝔽₂] A :=
  (gr q).subtype ∘ₗ DirectSum.component 𝔽₂ ℕ (fun i ↦ gr i) q ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap gr) h).symm.toLinearMap

section Prj

variable {gr : ℕ → Submodule 𝔽₂ A} (h : DirectSum.IsInternal gr)

theorem gradedPrj_mem (q : ℕ) (x : A) : gradedPrj h q x ∈ gr q := Subtype.prop _

theorem gradedPrj_symm {p : ℕ} (x : gr p) :
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap gr) h).symm x =
      DirectSum.lof 𝔽₂ ℕ (fun i ↦ gr i) p x := by
  rw [LinearEquiv.symm_apply_eq]
  exact (DirectSum.coeLinearMap_lof gr p x).symm

theorem gradedPrj_of_mem {q : ℕ} {x : A} (hx : x ∈ gr q) : gradedPrj h q x = x := by
  change ((DirectSum.component 𝔽₂ ℕ (fun i ↦ gr i) q
    ((LinearEquiv.ofBijective (DirectSum.coeLinearMap gr) h).symm (⟨x, hx⟩ : gr q)) : gr q) : A) = x
  rw [gradedPrj_symm, DirectSum.component.lof_self]

theorem gradedPrj_of_mem_ne {p q : ℕ} (hpq : p ≠ q) {x : A} (hx : x ∈ gr p) :
    gradedPrj h q x = 0 := by
  change ((DirectSum.component 𝔽₂ ℕ (fun i ↦ gr i) q
    ((LinearEquiv.ofBijective (DirectSum.coeLinearMap gr) h).symm (⟨x, hx⟩ : gr p)) : gr q) : A) = 0
  rw [gradedPrj_symm, show DirectSum.component 𝔽₂ ℕ (fun i ↦ gr i) q
    (DirectSum.lof 𝔽₂ ℕ (fun i ↦ gr i) p ⟨x, hx⟩) = 0 from
      (DirectSum.component.of ..).trans (dite_eq_right hpq)]
  rfl

end Prj

/-- A criterion for direct sum decompositions: there are linear maps `P q` that are the identity on
the part of degree `q` and zero on the other parts. -/
theorem isInternal_of_prj {gr : ℕ → Submodule 𝔽₂ A} (P : ℕ → A →ₗ[𝔽₂] A)
    (h1 : ∀ q, ∀ x ∈ gr q, P q x = x) (h2 : ∀ p q, p ≠ q → ∀ x ∈ gr p, P q x = 0)
    (h3 : ⨆ q, gr q = ⊤) : DirectSum.IsInternal gr := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (fun q ↦ Submodule.disjoint_def.2 fun x hx hx' ↦ ?_) h3
  have h4 : ⨆ p, ⨆ (_ : p ≠ q), gr p ≤ LinearMap.ker (P q) :=
    iSup₂_le fun p hp x hx ↦ h2 p q hp x hx
  rw [← h1 q x hx]
  exact h4 hx'

/-! ### Chain complexes -/

/-- A nonnegatively graded chain complex of vector spaces over `𝔽₂`. The type `A` is the direct sum
of the chain groups `gr 0, gr 1, …`. -/
structure GradedComplex (A : Type u) [AddCommGroup A] [Module 𝔽₂ A] where
  /-- The group of chains of degree `q`. -/
  gr : ℕ → Submodule 𝔽₂ A
  /-- The boundary. -/
  d : A →ₗ[𝔽₂] A
  internal : DirectSum.IsInternal gr
  d_mem : ∀ q, ∀ x ∈ gr (q + 1), d x ∈ gr q
  d_zero : ∀ x ∈ gr 0, d x = 0
  d_d : ∀ x, d (d x) = 0

namespace GradedComplex

variable (C : GradedComplex A) (E : GradedComplex B)

theorem iSup_gr : ⨆ q, C.gr q = ⊤ :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top C.gr).1 C.internal |>.2

/-- A chain map. -/
structure Hom where
  /-- The underlying linear map. -/
  toLin : A →ₗ[𝔽₂] B
  mem : ∀ q, ∀ x ∈ C.gr q, toLin x ∈ E.gr q
  comm : ∀ x, toLin (C.d x) = E.d (toLin x)

variable {C E} in
/-- A chain homotopy between two chain maps: a map `h` of degree one with `∂h + h∂ = f + g`. -/
structure Homotopy (f g : Hom C E) where
  /-- The underlying linear map. -/
  toLin : A →ₗ[𝔽₂] B
  mem : ∀ q, ∀ x ∈ C.gr q, toLin x ∈ E.gr (q + 1)
  eq : ∀ x, E.d (toLin x) + toLin (C.d x) = f.toLin x + g.toLin x

/-! ### The tensor square -/

/-- The part of degree `n` of the tensor square. -/
def squareGr (n : ℕ) : Submodule 𝔽₂ (A ⊗[𝔽₂] A) :=
  ⨆ (p : ℕ × ℕ) (_ : p.1 + p.2 = n), Submodule.map₂ (TensorProduct.mk 𝔽₂ A A) (C.gr p.1) (C.gr p.2)

variable {C} in
theorem tmul_mem {i j n : ℕ} (h : i + j = n) {x y : A} (hx : x ∈ C.gr i) (hy : y ∈ C.gr j) :
    x ⊗ₜ[𝔽₂] y ∈ C.squareGr n :=
  le_iSup₂ (f := fun (p : ℕ × ℕ) (_ : p.1 + p.2 = n) ↦
    Submodule.map₂ (TensorProduct.mk 𝔽₂ A A) (C.gr p.1) (C.gr p.2)) (i, j) h
      (Submodule.apply_mem_map₂ _ hx hy)

variable {C} in
/-- To show that a linear map sends the part of degree `n` to a subspace, it suffices to consider
tensors of homogeneous elements. -/
theorem squareGr_le {n : ℕ} {f : A ⊗[𝔽₂] A →ₗ[𝔽₂] B} {N : Submodule 𝔽₂ B}
    (h : ∀ i j, i + j = n → ∀ x ∈ C.gr i, ∀ y ∈ C.gr j, f (x ⊗ₜ y) ∈ N) :
    ∀ z ∈ C.squareGr n, f z ∈ N := by
  have h1 : C.squareGr n ≤ N.comap f :=
    iSup₂_le fun p hp ↦ Submodule.map₂_le.2 fun x hx y hy ↦ h p.1 p.2 hp x hx y hy
  exact fun z hz ↦ h1 hz

theorem iSup_squareGr : ⨆ n, C.squareGr n = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← TensorProduct.map₂_mk_top_top_eq_top, ← C.iSup_gr, Submodule.map₂_iSup_left]
  refine iSup_le fun i ↦ ?_
  rw [Submodule.map₂_iSup_right]
  refine iSup_le fun j ↦ Submodule.map₂_le.2 fun x hx y hy ↦ ?_
  exact Submodule.mem_iSup_of_mem (i + j) (tmul_mem rfl hx hy)

/-- The projection to the part of degree `n` of the tensor square. -/
def squarePrj (n : ℕ) : A ⊗[𝔽₂] A →ₗ[𝔽₂] A ⊗[𝔽₂] A :=
  ∑ p ∈ antidiagonal n, TensorProduct.map (gradedPrj C.internal p.1) (gradedPrj C.internal p.2)

theorem squarePrj_tmul (n : ℕ) (x y : A) : C.squarePrj n (x ⊗ₜ y) =
    ∑ p ∈ antidiagonal n, gradedPrj C.internal p.1 x ⊗ₜ gradedPrj C.internal p.2 y := by
  rw [squarePrj, LinearMap.sum_apply]
  rfl

theorem isInternal_squareGr : DirectSum.IsInternal C.squareGr := by
  refine isInternal_of_prj C.squarePrj (fun n z hz ↦ ?_) (fun m n hmn z hz ↦ ?_) C.iSup_squareGr
  · refine add_eq_zero_iff.1 ((Submodule.mem_bot 𝔽₂).1 (squareGr_le
      (f := C.squarePrj n + LinearMap.id) (fun i j hij x hx y hy ↦ ?_) z hz))
    rw [Submodule.mem_bot, LinearMap.add_apply, squarePrj_tmul, LinearMap.id_apply,
      sum_eq_single (i, j), gradedPrj_of_mem _ hx, gradedPrj_of_mem _ hy, add_self_zero]
    · rintro ⟨i', j'⟩ hp hne
      rw [mem_antidiagonal] at hp
      have h1 : i ≠ i' := fun h ↦ hne (Prod.ext h.symm (by simp only at hp ⊢; omega))
      rw [gradedPrj_of_mem_ne _ h1 hx, TensorProduct.zero_tmul]
    · exact fun h ↦ (h (mem_antidiagonal.2 hij)).elim
  · refine (Submodule.mem_bot 𝔽₂).1 (squareGr_le (fun i j hij x hx y hy ↦ ?_) z hz)
    rw [Submodule.mem_bot, squarePrj_tmul]
    refine sum_eq_zero fun p hp ↦ ?_
    rw [mem_antidiagonal] at hp
    rcases ne_or_eq i p.1 with h | h
    · rw [gradedPrj_of_mem_ne _ h hx, TensorProduct.zero_tmul]
    · rw [gradedPrj_of_mem_ne _ (show j ≠ p.2 by omega) hy, TensorProduct.tmul_zero]

/-- The boundary of the tensor square, `∂(x ⊗ y) = ∂x ⊗ y + x ⊗ ∂y`. -/
def squareD : A ⊗[𝔽₂] A →ₗ[𝔽₂] A ⊗[𝔽₂] A :=
  TensorProduct.map C.d LinearMap.id + TensorProduct.map LinearMap.id C.d

theorem squareD_tmul (x y : A) : C.squareD (x ⊗ₜ y) = C.d x ⊗ₜ y + x ⊗ₜ C.d y := rfl

/-- **The tensor square** `C ⊗ C` of a chain complex, with the exchange of the factors. -/
def square : InvolutiveComplex (A ⊗[𝔽₂] A) where
  gr := C.squareGr
  d := C.squareD
  swap := (TensorProduct.comm 𝔽₂ A A).toLinearMap
  internal := C.isInternal_squareGr
  d_mem n := squareGr_le fun i j hij x hx y hy ↦ by
    rw [squareD_tmul]
    refine Submodule.add_mem _ ?_ ?_
    · cases i with
      | zero => rw [C.d_zero x hx, TensorProduct.zero_tmul]; exact Submodule.zero_mem _
      | succ i => exact tmul_mem (by omega) (C.d_mem i x hx) hy
    · cases j with
      | zero => rw [C.d_zero y hy, TensorProduct.tmul_zero]; exact Submodule.zero_mem _
      | succ j => exact tmul_mem (by omega) hx (C.d_mem j y hy)
  d_zero z hz := (Submodule.mem_bot 𝔽₂).1 (squareGr_le (fun i j hij x hx y hy ↦ by
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    rw [squareD_tmul, C.d_zero x hx, C.d_zero y hy, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero]
    exact Submodule.zero_mem _) z hz)
  d_d := LinearMap.congr_fun (f := C.squareD ∘ₗ C.squareD) (g := 0) (TensorProduct.ext' fun x y ↦ by
    rw [LinearMap.comp_apply, squareD_tmul, map_add, squareD_tmul, squareD_tmul, C.d_d, C.d_d,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, add_zero, add_self_zero]
    rfl)
  swap_mem n := squareGr_le fun i j hij x hx y hy ↦ tmul_mem (by omega) hy hx
  swap_swap := (TensorProduct.comm 𝔽₂ A A).symm_apply_apply
  swap_d := LinearMap.congr_fun (f := (TensorProduct.comm 𝔽₂ A A).toLinearMap ∘ₗ C.squareD)
    (g := C.squareD ∘ₗ (TensorProduct.comm 𝔽₂ A A).toLinearMap) (TensorProduct.ext' fun x y ↦ by
      change (TensorProduct.comm 𝔽₂ A A) (C.squareD (x ⊗ₜ y)) = C.squareD (y ⊗ₜ x)
      rw [squareD_tmul, squareD_tmul, map_add, TensorProduct.comm_tmul, TensorProduct.comm_tmul,
        add_comm])

theorem square_d_tmul (x y : A) : C.square.d (x ⊗ₜ y) = C.d x ⊗ₜ y + x ⊗ₜ C.d y := rfl

theorem square_swap_tmul (x y : A) : C.square.swap (x ⊗ₜ y) = y ⊗ₜ x := rfl

variable {C E}

/-- The equivariant chain map `f ⊗ f`. -/
def Hom.square (f : Hom C E) : InvolutiveComplex.Hom C.square E.square where
  toLin := TensorProduct.map f.toLin f.toLin
  mem _ := squareGr_le fun i j hij x hx y hy ↦ tmul_mem hij (f.mem i x hx) (f.mem j y hy)
  comm := LinearMap.congr_fun (f := TensorProduct.map f.toLin f.toLin ∘ₗ C.squareD)
    (g := E.squareD ∘ₗ TensorProduct.map f.toLin f.toLin) (TensorProduct.ext' fun x y ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, squareD_tmul, map_add, TensorProduct.map_tmul,
        TensorProduct.map_tmul, TensorProduct.map_tmul, squareD_tmul, f.comm, f.comm])
  equivariant := LinearMap.congr_fun
    (f := TensorProduct.map f.toLin f.toLin ∘ₗ (TensorProduct.comm 𝔽₂ A A).toLinearMap)
    (g := (TensorProduct.comm 𝔽₂ B B).toLinearMap ∘ₗ TensorProduct.map f.toLin f.toLin)
    (TensorProduct.ext' fun _ _ ↦ rfl)

theorem Hom.square_tmul (f : Hom C E) (x y : A) :
    f.square.toLin (x ⊗ₜ y) = f.toLin x ⊗ₜ f.toLin y := rfl

end GradedComplex

/-! ### Homotopic maps -/

variable {C : GradedComplex A} {E : GradedComplex B} {D : InvolutiveComplex W}

/-- Let `f` and `g` be chain homotopic maps from `C` to `E`, and let `μ` be an equivariant chain map
from `E ⊗ E` to a complex `D` that maps a subcomplex of `E ⊗ E` as needed. Then `μ ∘ (f ⊗ f)` and
`μ ∘ (g ⊗ g)` induce the same map in equivariant cohomology. -/
theorem pullback_eq_of_square (μ : InvolutiveComplex.Hom E.square D) {f g : GradedComplex.Hom C E}
    (h : GradedComplex.Homotopy f g) (n : ℕ) (x : D.Cohomology ⊥ n) :
    (μ.comp f.square).pullback (S := ⊥) (S' := ⊥) bot_le n x =
      (μ.comp g.square).pullback (S := ⊥) (S' := ⊥) bot_le n x := by
  let K : A ⊗[𝔽₂] A →ₗ[𝔽₂] W := μ.toLin ∘ₗ
    (TensorProduct.map h.toLin f.toLin + TensorProduct.map g.toLin h.toLin)
  let L : A ⊗[𝔽₂] A →ₗ[𝔽₂] W := μ.toLin ∘ₗ TensorProduct.map h.toLin h.toLin ∘ₗ
    (TensorProduct.comm 𝔽₂ A A).toLinearMap
  have hKt : ∀ x y, K (x ⊗ₜ y) =
      μ.toLin (h.toLin x ⊗ₜ f.toLin y + g.toLin x ⊗ₜ h.toLin y) := fun _ _ ↦ rfl
  have hLt : ∀ x y, L (x ⊗ₜ y) = μ.toLin (h.toLin y ⊗ₜ h.toLin x) := fun _ _ ↦ rfl
  have hd : ∀ x y, D.d (μ.toLin (x ⊗ₜ y)) = μ.toLin (E.d x ⊗ₜ y + x ⊗ₜ E.d y) := fun x y ↦
    (μ.comm _).symm
  have hs : ∀ x y, D.swap (μ.toLin (x ⊗ₜ y)) = μ.toLin (y ⊗ₜ x) := fun x y ↦
    (μ.equivariant _).symm
  have hc : ∀ x, E.d (h.toLin x) = h.toLin (C.d x) + (f.toLin x + g.toLin x) := fun x ↦ by
    rw [← h.eq x, add_left_comm, add_self_zero, add_zero]
  refine InvolutiveComplex.pullback_eq_of_homotopy _ _ bot_le bot_le K L bot_le bot_le
    (fun q ↦ GradedComplex.squareGr_le fun i j hij x hx y hy ↦ ?_)
    (fun q ↦ GradedComplex.squareGr_le fun i j hij x hx y hy ↦ ?_)
    (LinearMap.congr_fun (f := D.d ∘ₗ K + K ∘ₗ C.square.d)
      (g := (μ.comp f.square).toLin + (μ.comp g.square).toLin) (TensorProduct.ext' fun x y ↦ ?_))
    (LinearMap.congr_fun (f := D.d ∘ₗ L + L ∘ₗ C.square.d)
      (g := D.swap ∘ₗ K + K ∘ₗ C.square.swap) (TensorProduct.ext' fun x y ↦ ?_))
    (LinearMap.congr_fun (f := D.swap ∘ₗ L) (g := L ∘ₗ C.square.swap)
      (TensorProduct.ext' fun x y ↦ ?_)) n x
  · rw [hKt]
    exact μ.mem _ _ (Submodule.add_mem _
      (GradedComplex.tmul_mem (by omega) (h.mem i x hx) (f.mem j y hy))
      (GradedComplex.tmul_mem (by omega) (g.mem i x hx) (h.mem j y hy)))
  · rw [hLt]
    exact μ.mem _ _ (GradedComplex.tmul_mem (by omega) (h.mem j y hy) (h.mem i x hx))
  · change D.d (K (x ⊗ₜ y)) + K (C.d x ⊗ₜ y + x ⊗ₜ C.d y) =
      μ.toLin (f.toLin x ⊗ₜ f.toLin y) + μ.toLin (g.toLin x ⊗ₜ g.toLin y)
    rw [map_add K, hKt, hKt, hKt, map_add μ.toLin (_ ⊗ₜ _), map_add D.d, hd, hd, hc, hc, ← f.comm,
      ← g.comm]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
    generalize μ.toLin (h.toLin (C.d x) ⊗ₜ f.toLin y) = a₁
    generalize μ.toLin (h.toLin x ⊗ₜ f.toLin (C.d y)) = a₂
    generalize μ.toLin (g.toLin (C.d x) ⊗ₜ h.toLin y) = a₃
    generalize μ.toLin (g.toLin x ⊗ₜ h.toLin (C.d y)) = a₄
    generalize μ.toLin (g.toLin x ⊗ₜ f.toLin y) = a₅
    linear_combination (norm := module) add_self_zero a₁ + add_self_zero a₂ + add_self_zero a₃ +
      add_self_zero a₄ + add_self_zero a₅
  · change D.d (L (x ⊗ₜ y)) + L (C.d x ⊗ₜ y + x ⊗ₜ C.d y) = D.swap (K (x ⊗ₜ y)) + K (y ⊗ₜ x)
    rw [map_add L, hLt, hLt, hLt, hKt, hKt, hd, hc, hc, map_add μ.toLin (h.toLin x ⊗ₜ f.toLin y),
      map_add D.swap, hs, hs]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
    generalize μ.toLin (h.toLin (C.d y) ⊗ₜ h.toLin x) = a₁
    generalize μ.toLin (h.toLin y ⊗ₜ h.toLin (C.d x)) = a₂
    linear_combination (norm := module) add_self_zero a₁ + add_self_zero a₂
  · change D.swap (L (x ⊗ₜ y)) = L (y ⊗ₜ x)
    rw [hLt, hLt, hs]

/-- **Chain homotopic maps have equivariantly homotopic squares, up to homotopy.** If `f` and `g`
are chain homotopic maps from `C` to `E`, then `f ⊗ f` and `g ⊗ g` induce the same map
`H_G^n(E ⊗ E) → H_G^n(C ⊗ C)`. -/
theorem square_pullback_eq_of_homotopy {f g : GradedComplex.Hom C E}
    (h : GradedComplex.Homotopy f g) (n : ℕ) (x : E.square.Cohomology ⊥ n) :
    f.square.pullback (S := ⊥) (S' := ⊥) bot_le n x =
      g.square.pullback (S := ⊥) (S' := ⊥) bot_le n x :=
  pullback_eq_of_square (.id E.square) h n x

end TopComb.EquivariantDiagonal
