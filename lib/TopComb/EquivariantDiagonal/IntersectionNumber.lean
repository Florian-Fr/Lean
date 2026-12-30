module

public import TopComb.EquivariantDiagonal.CrossProduct
public import TopComb.Index.InvolutionDegree.Homology
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Intersection numbers and the intersection form modulo two

Let `M` be a manifold of dimension `m`. The class of the diagonal in
`H^m(M × M, (M × M) ∖ Δ; ℤ/2)` is represented by the diagonal cocycles
(`TopComb.EquivariantDiagonal.IsDiagonalCocycle`). This file defines the following notions.

* `chainSupport c`: the support of a singular chain, the union of the images of the simplices that
  occur in it.
* `diagonalCocycle M m`: a chosen diagonal cocycle.
* `intersectionNumber c c'`: the value of the diagonal class on the cross product `c × c'`. If the
  support of `c` is disjoint from the support of `∂c'`, and the support of `∂c` is disjoint from the
  support of `c'`, then it does not depend on the choice of the cocycle
  (`ev_cross_eq_of_cob`). It is zero if the supports of `c` and `c'` are disjoint
  (`ev_cross_eq_zero`).
* `intersectionForm M k`: the bilinear form `Ω_M` on `H_k(M; ℤ/2)` for a manifold of dimension `2k`,
  whose value on the classes of two cycles `z` and `z'` is the value of the diagonal class on
  `z × z'` (`intersectionForm_eq`).
-/

@[expose] public section

noncomputable section

open Set TopComb TopComb.InvolutionDegree

namespace TopComb.EquivariantDiagonal

set_option backward.isDefEq.respectTransparency false

variable {X Y M : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]
  {p q n m : ℕ}

/-! ### Supports -/

/-- The support of a singular chain: the union of the images of the singular simplices that occur
in it. -/
def chainSupport (c : Chain X n) : Set X :=
  ⋃ σ ∈ (coeff X n c).support, range (Simp.map σ)

theorem mem_supp_chainSupport (c : Chain X n) : c ∈ InvolutionDegree.supp (chainSupport c) n := by
  refine mem_supp_iff.2 fun σ hσ ↦ ?_
  by_contra h
  exact hσ (subset_biUnion_of_mem (u := fun σ : Simp X n ↦ range (Simp.map σ))
    (Finsupp.mem_support_iff.2 h))

theorem chainSupport_subset_iff {c : Chain X n} {A : Set X} :
    chainSupport c ⊆ A ↔ c ∈ InvolutionDegree.supp A n := by
  refine ⟨fun h ↦ supp_mono h n (mem_supp_chainSupport c), fun h ↦ iUnion₂_subset fun σ hσ ↦ ?_⟩
  by_contra h1
  exact Finsupp.mem_support_iff.1 hσ (mem_supp_iff.1 h σ h1)

theorem chainSupport_bd_subset (c : Chain X (n + 1)) :
    chainSupport (bd X n c) ⊆ chainSupport c :=
  chainSupport_subset_iff.2 (bd_mem_supp (mem_supp_chainSupport c))

/-- The value of a cochain that vanishes off the diagonal on the product of two chains with disjoint
supports is zero. -/
theorem ev_cross_eq_zero {φ : Cochain (M × M) n} (hφ : Van (offDiag M) φ) (h : p + q = n)
    {c : Chain M p} {c' : Chain M q} (hd : Disjoint (chainSupport c) (chainSupport c')) :
    ev φ (cross h c c') = 0 := by
  refine ev_eq_zero hφ (supp_mono ?_ n
    (cross_mem_supp h (mem_supp_chainSupport c) (mem_supp_chainSupport c')))
  rintro ⟨x, y⟩ ⟨hx, hy⟩ (hxy : x = y)
  exact disjoint_left.1 hd hx (hxy ▸ hy)

theorem swapMap_eq : swapMap M = ContinuousMap.prodSwap := rfl

/-- The value of the pullback of a cochain under the exchange of the factors. -/
theorem ev_pull_swap_cross (φ : Cochain (M × M) n) (h : p + q = n) (h' : q + p = n)
    (c : Chain M p) (c' : Chain M q) :
    ev (pull (swapMap M) φ) (cross h c c') = ev φ (cross h' c' c) := by
  rw [← ev_push, swapMap_eq, push_swap_cross h h']

/-! ### Intersection numbers -/

open scoped Classical in
/-- A cocycle that represents the class of the diagonal in `H^m(M × M, (M × M) ∖ Δ; ℤ/2)`, for a
manifold `M` of dimension `m`. -/
def diagonalCocycle (M : Type) [TopologicalSpace M] (m : ℕ) : Cochain (M × M) m :=
  if h : ∃ φ : Cochain (M × M) m, IsDiagonalCocycle φ then h.choose else 0

theorem isDiagonalCocycle_diagonalCocycle (h : ∃ φ : Cochain (M × M) m, IsDiagonalCocycle φ) :
    IsDiagonalCocycle (diagonalCocycle M m) := by
  rw [diagonalCocycle, dite_eq_left h]
  exact h.choose_spec

/-- The intersection number modulo two of a chain of degree `p` and a chain of degree `q` in a
manifold of dimension `p + q`: the value of the class of the diagonal on `c × c'`. It is an
invariant of the two chains if each of them has a support that is disjoint from the support of the
boundary of the other chain. -/
def intersectionNumber (c : Chain M p) (c' : Chain M q) : ZMod 2 :=
  ev (diagonalCocycle M (p + q)) (cross rfl c c')

/-- Two cohomologous diagonal cocycles have the same value on the product of two chains such that
the support of each chain is disjoint from the support of the boundary of the other one. -/
theorem ev_cross_eq_of_cob {φ ψ : Cochain (M × M) (p + 1 + (q + 1))}
    (h : Cob (offDiag M) (φ + ψ)) {c : Chain M (p + 1)} {c' : Chain M (q + 1)}
    (h1 : Disjoint (chainSupport (bd M p c)) (chainSupport c'))
    (h2 : Disjoint (chainSupport c) (chainSupport (bd M q c'))) :
    ev φ (cross rfl c c') = ev ψ (cross rfl c c') := by
  obtain ⟨w, hw, hd⟩ : ∃ w : Cochain (M × M) (p + 1 + q), Van (offDiag M) w ∧
    cobd (p + 1 + q) w = φ + ψ := h
  have h3 : ev (φ + ψ) (cross rfl c c') = 0 := by
    rw [← hd]
    refine (ev_bd w (cross (p := p + 1) (q := q + 1) (n := p + 1 + q + 1) rfl c c')).symm.trans ?_
    rw [bd_cross (p := p) (q := q) (n := p + 1 + q) rfl c c', map_add, ev_cross_eq_zero hw _ h1,
      ev_cross_eq_zero hw _ h2, add_zero]
  rw [ev_add] at h3
  exact SmithComplex.eq_of_add_eq_zero h3

/-! ### The intersection form -/

/-- A bilinear form on a vector space descends to a quotient if it vanishes on the kernel. -/
theorem exists_descent {F A B : Type*} [Field F] [AddCommGroup A] [Module F A] [AddCommGroup B]
    [Module F B] (P : A →ₗ[F] B) (hP : Function.Surjective P) (b : A →ₗ[F] A →ₗ[F] F)
    (h1 : ∀ x y, P x = 0 → b x y = 0) (h2 : ∀ x y, P y = 0 → b x y = 0) :
    ∃ β : B →ₗ[F] B →ₗ[F] F, ∀ x y, β (P x) (P y) = b x y := by
  obtain ⟨σ, hσ⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hP)
  have h3 : ∀ x, P (σ (P x) - x) = 0 := fun x ↦ by
    rw [map_sub, sub_eq_zero]
    exact LinearMap.congr_fun hσ (P x)
  refine ⟨(b.compl₂ σ) ∘ₗ σ, fun x y ↦ ?_⟩
  change b (σ (P x)) (σ (P y)) = b x y
  have h4 := h1 _ (σ (P y)) (h3 x)
  have h5 := h2 x _ (h3 y)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h4
  rw [map_sub, sub_eq_zero] at h5
  rw [h4, h5]

/-- The value of a cocycle on the product of a cycle and a boundary is zero. -/
theorem ev_cross_bd_right {φ : Cochain (M × M) n} (hφ : cobd n φ = 0) (h : p + q = n)
    {c : Chain M p} (hc : IsCyc p c) (w : Chain M (q + 1)) :
    ev φ (cross h c (bd M q w)) = 0 := by
  cases p with
  | zero => rw [← bd_cross_zero_left (by omega) c w, ev_bd, hφ, ev_zero]
  | succ p =>
    have h1 := congrArg (ev φ) (bd_cross (n := n) (by omega) c w)
    rw [show bd M p c = 0 from hc, map_zero, LinearMap.zero_apply, zero_add, ev_bd, hφ,
      ev_zero] at h1
    exact h1.symm

/-- The value of a cocycle on the product of a boundary and a cycle is zero. -/
theorem ev_cross_bd_left {φ : Cochain (M × M) n} (hφ : cobd n φ = 0) (h : p + q = n)
    {c : Chain M q} (hc : IsCyc q c) (w : Chain M (p + 1)) :
    ev φ (cross h (bd M p w) c) = 0 := by
  cases q with
  | zero => rw [← bd_cross_zero_right (by omega) w c, ev_bd, hφ, ev_zero]
  | succ q =>
    have h1 := congrArg (ev φ) (bd_cross (n := n) (by omega) w c)
    rw [show bd M q c = 0 from hc, map_zero, add_zero, ev_bd, hφ, ev_zero] at h1
    exact h1.symm

/-- A cocycle of degree `2k` on `M × M` defines a bilinear form on `H_k(M; ℤ/2)`. -/
theorem exists_form (k : ℕ) {φ : Cochain (M × M) (k + k)} (hφ : cobd (k + k) φ = 0) :
    ∃ β : H M k →ₗ[ZMod 2] H M k →ₗ[ZMod 2] ZMod 2, ∀ (x y : Chain M k) (a b : H M k),
      IsCls x a → IsCls y b → β a b = ev φ (cross rfl x y) := by
  let K := (TauCeti.singularChains (ZMod 2)).obj (TopCat.of M)
  let P : K.cycles k →ₗ[ZMod 2] H M k := (K.homologyπ k).hom
  have hP : Function.Surjective P :=
    (ModuleCat.epi_iff_surjective (K.homologyπ k)).1 inferInstance
  let ι : K.cycles k →ₗ[ZMod 2] Chain M k := (K.iCycles k).hom
  have hc : ∀ c, IsCls (ι c) (P c) := fun c ↦ ⟨c, rfl, rfl⟩
  let b : K.cycles k →ₗ[ZMod 2] K.cycles k →ₗ[ZMod 2] ZMod 2 :=
    ((cross (X := M) (Y := M) (rfl : k + k = k + k)).compr₂ (ev φ)).compl₁₂ ι ι
  have hb : ∀ c c', b c c' = ev φ (cross rfl (ι c) (ι c')) := fun _ _ ↦ rfl
  obtain ⟨β, hβ⟩ := exists_descent P hP b (fun x y hx ↦ by
    obtain ⟨z, hz⟩ := (hc x).eq_zero_iff.1 hx
    rw [hb, hz, ev_cross_bd_left hφ rfl (hc y).isCyc]) (fun x y hy ↦ by
    obtain ⟨z, hz⟩ := (hc y).eq_zero_iff.1 hy
    rw [hb, hz, ev_cross_bd_right hφ rfl (hc x).isCyc])
  refine ⟨β, fun x y a a' h h' ↦ ?_⟩
  obtain ⟨c, rfl, rfl⟩ := h
  obtain ⟨c', rfl, rfl⟩ := h'
  exact hβ c c'

open scoped Classical in
/-- **The intersection form** `Ω_M` on `H_k(M; ℤ/2)`, for a manifold `M` of dimension `2k`: the
value of the class of the diagonal on the cross product of two classes. -/
def intersectionForm (M : Type) [TopologicalSpace M] (k : ℕ) :
    H M k →ₗ[ZMod 2] H M k →ₗ[ZMod 2] ZMod 2 :=
  if h : cobd (k + k) (diagonalCocycle M (k + k)) = 0 then (exists_form k h).choose else 0

/-- The value of the intersection form on the classes of two cycles is their intersection number. -/
theorem intersectionForm_eq {k : ℕ} (h : ∃ φ : Cochain (M × M) (k + k), IsDiagonalCocycle φ)
    {x y : Chain M k} {a b : H M k} (hx : IsCls x a) (hy : IsCls y b) :
    intersectionForm M k a b = intersectionNumber x y := by
  have h1 := (isDiagonalCocycle_diagonalCocycle h).cobd_eq
  rw [intersectionForm, dite_eq_left h1]
  exact (exists_form k h1).choose_spec x y a b hx hy

end TopComb.EquivariantDiagonal
