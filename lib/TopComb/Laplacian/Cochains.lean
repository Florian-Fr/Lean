module

public import TopComb.Laplacian.HodgeAlgebra
public import TopComb.Simplicial.Garland
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Weighted cochain spaces and combinatorial Laplacians

A finite complex is a family `S` of finite subsets of a finite type `α` that is closed under subsets
(the conventions of `TopComb.SetChain`; the empty face belongs to `S`, so cohomology is reduced).
As in `TopComb.Expansion.Cochain`, cochains are indexed by the **number of vertices** `n` of the
faces: the cochains of degree `k` belong to `n = k + 1`.

* `FaceWeight S`: positive weights on the faces of `S`, extended by zero to all sets;
  `FaceWeight.counting`, `FaceWeight.vertexProduct` (products of weights of the vertices);
* `Cochain W n`: the real cochains on the faces with `n` vertices, with the inner product
  `⟨φ, ψ⟩ = ∑_s W s φ(s) ψ(s)`;
* `Cochain.d W n : Cochain W n → Cochain W (n + 1)`: the coboundary, `d_comp_d`;
* `FaceWeight.adj`, `coe_adjoint_d`: the adjoint is
  `(d* φ)(s) = W(s)⁻¹ ∑_{v ∉ s} ± W(s ∪ v) φ(s ∪ v)`;
* `up W n = d* d`, `down W n = d d*`, `laplacian W n`: the up, down and full Laplacians;
* `FaceWeight.sqNorm`, `inner_laplacian_self`: `⟨Δ φ, φ⟩ = ‖d* φ‖² + ‖d φ‖²` as sums over faces;
* `HasSpectralBound W n μ`: all eigenvalues of `laplacian W n` are at least `μ`, and
  `hasSpectralBound_iff`: this is the inequality `μ ‖φ‖² ≤ ‖d* φ‖² + ‖d φ‖²`;
* `hasEigenvalue_up_iff_down`: the nonzero eigenvalues of `up W n` and `down W (n + 1)` agree;
* `hasEigenvalue_laplacian_iff`: the nonzero eigenvalues of the Laplacian are those of the up and
  the down Laplacian.

The weighted framework is that of D. Horak, J. Jost, *Spectra of combinatorial Laplace operators on
simplicial complexes* (arXiv:1105.2712).
-/

@[expose] public section

noncomputable section

open Module Finset

namespace TopComb.Laplacian

variable {α : Type*}

/-- **Weights on a complex**: a positive number for each face of `S`, extended by zero to all finite
sets. The family `S` is closed under subsets. -/
structure FaceWeight (S : Set (Finset α)) where
  /-- The weight of a set of vertices. -/
  toFun : Finset α → ℝ
  isLowerSet' : IsLowerSet S
  pos' : ∀ s ∈ S, 0 < toFun s
  zero' : ∀ s ∉ S, toFun s = 0

namespace FaceWeight

variable {S : Set (Finset α)}

instance : CoeFun (FaceWeight S) fun _ => Finset α → ℝ := ⟨toFun⟩

variable (W : FaceWeight S)

include W in
theorem isLowerSet : IsLowerSet S := W.isLowerSet'

include W in
theorem mem_of_subset {s t : Finset α} (ht : t ∈ S) (h : s ⊆ t) : s ∈ S := W.isLowerSet h ht

theorem pos {s : Finset α} (hs : s ∈ S) : 0 < W s := W.pos' s hs

theorem eq_zero {s : Finset α} (hs : s ∉ S) : W s = 0 := W.zero' s hs

theorem nonneg (s : Finset α) : 0 ≤ W s := by
  by_cases hs : s ∈ S
  · exact (W.pos hs).le
  · exact (W.eq_zero hs).ge

theorem ne_zero_iff {s : Finset α} : W s ≠ 0 ↔ s ∈ S :=
  ⟨fun h => by_contra fun hs => h (W.eq_zero hs), fun hs => (W.pos hs).ne'⟩

open Classical in
/-- Product weights: the weight of a face is the product of positive weights of its vertices. -/
def vertexProduct (hS : IsLowerSet S) (a : α → ℝ) (ha : ∀ v, 0 < a v) : FaceWeight S where
  toFun s := if s ∈ S then ∏ v ∈ s, a v else 0
  isLowerSet' := hS
  pos' s hs := by rw [ite_eq_left hs]; exact Finset.prod_pos fun v _ => ha v
  zero' s hs := ite_eq_right hs

theorem vertexProduct_of_mem (hS : IsLowerSet S) (a : α → ℝ) (ha : ∀ v, 0 < a v) {s : Finset α}
    (hs : s ∈ S) : vertexProduct hS a ha s = ∏ v ∈ s, a v := ite_eq_left hs

/-- The weight `1` on all faces: the standard inner product. -/
def counting (hS : IsLowerSet S) : FaceWeight S := vertexProduct hS (fun _ => 1) fun _ => one_pos

theorem counting_of_mem (hS : IsLowerSet S) {s : Finset α} (hs : s ∈ S) : counting hS s = 1 := by
  rw [counting, vertexProduct_of_mem hS _ _ hs, Finset.prod_const_one]

end FaceWeight

/-! ### Functions on the subsets of a finite set -/

section Raw

/-- Summation over pairs of a set `t` and an element `v ∈ t`, by the set `s = t \ {v}`. -/
theorem sum_sum_mem_eq [Fintype α] [DecidableEq α] {M : Type*} [AddCommMonoid M]
    (F : Finset α → α → M) :
    ∑ t, ∑ v ∈ t, F t v = ∑ s, ∑ v ∈ sᶜ, F (insert v s) v := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.1.erase x.2, x.2⟩) (fun x _ => ⟨insert x.2 x.1, x.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨t, v⟩ h
    simp
  · rintro ⟨s, v⟩ h
    simp
  · rintro ⟨t, v⟩ h
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at h
    simp [Finset.insert_erase h]
  · rintro ⟨s, v⟩ h
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_compl] at h
    simp [Finset.erase_insert h]
  · rintro ⟨t, v⟩ h
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at h
    simp [Finset.insert_erase h]

variable [LinearOrder α]

theorem cobd_add (φ ψ : Finset α → ℝ) (t : Finset α) :
    SetChain.cobd (φ + ψ) t = SetChain.cobd φ t + SetChain.cobd ψ t := by
  simp [SetChain.cobd, mul_add, Finset.sum_add_distrib]

theorem cobd_smul (c : ℝ) (φ : Finset α → ℝ) (t : Finset α) :
    SetChain.cobd (c • φ) t = c * SetChain.cobd φ t := by
  simp [SetChain.cobd, Finset.mul_sum, mul_left_comm]

theorem cobd_congr {φ ψ : Finset α → ℝ} {t : Finset α}
    (h : ∀ v ∈ t, φ (t.erase v) = ψ (t.erase v)) :
    SetChain.cobd φ t = SetChain.cobd ψ t :=
  Finset.sum_congr rfl fun v hv => by rw [h v hv]

variable [Fintype α] {S : Set (Finset α)} (W : FaceWeight S)

namespace FaceWeight

/-- The weighted square sum `∑_s W(s) φ(s)²`. -/
def sqNorm (φ : Finset α → ℝ) : ℝ := ∑ s, W s * φ s ^ 2

omit [LinearOrder α] in
theorem sqNorm_nonneg (φ : Finset α → ℝ) : 0 ≤ W.sqNorm φ :=
  Finset.sum_nonneg fun s _ => mul_nonneg (W.nonneg s) (sq_nonneg _)

/-- The adjoint of the coboundary for the weights `W`:
`(d* φ)(s) = W(s)⁻¹ ∑_{v ∉ s} ± W(s ∪ v) φ(s ∪ v)`. -/
def adj (φ : Finset α → ℝ) (s : Finset α) : ℝ :=
  (∑ v ∈ sᶜ, SetChain.sgn ℝ (insert v s) v * (W (insert v s) * φ (insert v s))) / W s

theorem weight_mul_adj (φ : Finset α → ℝ) (s : Finset α) :
    W s * W.adj φ s =
      ∑ v ∈ sᶜ, SetChain.sgn ℝ (insert v s) v * (W (insert v s) * φ (insert v s)) := by
  by_cases hs : s ∈ S
  · rw [adj, mul_div_cancel₀ _ (W.pos hs).ne']
  · rw [W.eq_zero hs, zero_mul]
    refine (Finset.sum_eq_zero fun v _ => ?_).symm
    rw [W.eq_zero fun h => hs (W.mem_of_subset h (Finset.subset_insert _ _)), zero_mul, mul_zero]

/-- The adjunction between `cobd` and `adj`. -/
theorem sum_cobd_mul (φ ψ : Finset α → ℝ) :
    ∑ t, W t * (SetChain.cobd φ t * ψ t) = ∑ s, W s * (φ s * W.adj ψ s) := by
  have h1 : ∀ t, W t * (SetChain.cobd φ t * ψ t) =
      ∑ v ∈ t, SetChain.sgn ℝ t v * φ (t.erase v) * (W t * ψ t) := fun t => by
    rw [SetChain.cobd, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  simp_rw [h1]
  rw [sum_sum_mem_eq]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_left_comm, W.weight_mul_adj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.erase_insert (Finset.mem_compl.1 hv)]
  ring

end FaceWeight

end Raw

/-! ### The cochain spaces -/

/-- The functions that vanish outside the faces of `S` with `n` vertices. -/
def cochainSubmodule (S : Set (Finset α)) (n : ℕ) : Submodule ℝ (Finset α → ℝ) where
  carrier := {φ | ∀ s, ¬ (s ∈ S ∧ #s = n) → φ s = 0}
  add_mem' ha hb s hs := by rw [Pi.add_apply, ha s hs, hb s hs, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c φ hφ s hs := by rw [Pi.smul_apply, hφ s hs, smul_zero]

theorem mem_cochainSubmodule {S : Set (Finset α)} {n : ℕ} {φ : Finset α → ℝ} :
    φ ∈ cochainSubmodule S n ↔ ∀ s, ¬ (s ∈ S ∧ #s = n) → φ s = 0 := Iff.rfl

/-- The real cochains on the faces of `S` with `n` vertices (the cochains of degree `n - 1`), with
the inner product given by the weight `W`. A cochain is a function on all finite sets that vanishes
outside these faces. -/
def Cochain {S : Set (Finset α)} (_W : FaceWeight S) (n : ℕ) : Type _ := cochainSubmodule S n

namespace Cochain

variable {S : Set (Finset α)} {W : FaceWeight S} {n : ℕ}

instance : AddCommGroup (Cochain W n) := inferInstanceAs (AddCommGroup (cochainSubmodule S n))

instance : Module ℝ (Cochain W n) := inferInstanceAs (Module ℝ (cochainSubmodule S n))

instance [Fintype α] : FiniteDimensional ℝ (Cochain W n) :=
  inferInstanceAs (FiniteDimensional ℝ (cochainSubmodule S n))

/-- The function on finite sets given by a cochain. -/
def toFun (φ : Cochain W n) : Finset α → ℝ := Subtype.val (p := (· ∈ cochainSubmodule S n)) φ

instance : CoeFun (Cochain W n) fun _ => Finset α → ℝ := ⟨toFun⟩

/-- The cochain given by a function that vanishes outside the faces with `n` vertices. -/
def mk (φ : Finset α → ℝ) (h : φ ∈ cochainSubmodule S n) : Cochain W n := ⟨φ, h⟩

@[simp] theorem mk_apply (φ : Finset α → ℝ) (h : φ ∈ cochainSubmodule S n) :
    (mk φ h : Cochain W n).toFun = φ := rfl

theorem mem (φ : Cochain W n) : φ.toFun ∈ cochainSubmodule S n :=
  Subtype.prop (p := (· ∈ cochainSubmodule S n)) φ

@[ext] theorem ext {φ ψ : Cochain W n} (h : ∀ s ∈ S, #s = n → φ s = ψ s) : φ = ψ :=
  Subtype.ext (funext fun s => by
    by_cases hs : s ∈ S ∧ #s = n
    · exact h s hs.1 hs.2
    · exact (φ.mem s hs).trans (ψ.mem s hs).symm)

theorem apply_of_notMem (φ : Cochain W n) {s : Finset α} (hs : s ∉ S) : φ s = 0 :=
  φ.mem s fun h => hs h.1

theorem apply_of_card_ne (φ : Cochain W n) {s : Finset α} (hs : #s ≠ n) : φ s = 0 :=
  φ.mem s fun h => hs h.2

@[simp] theorem coe_add (φ ψ : Cochain W n) : ⇑(φ + ψ) = φ + ψ := rfl

@[simp] theorem coe_smul (c : ℝ) (φ : Cochain W n) : ⇑(c • φ) = c • φ := rfl

@[simp] theorem coe_zero : ⇑(0 : Cochain W n) = 0 := rfl

@[simp] theorem coe_sub (φ ψ : Cochain W n) : ⇑(φ - ψ) = φ - ψ := rfl

/-- The cochain space is isomorphic to its space of functions. -/
def equivSubmodule (W : FaceWeight S) (n : ℕ) : Cochain W n ≃ₗ[ℝ] cochainSubmodule S n :=
  LinearEquiv.refl ℝ _

open Classical in
/-- The restriction of a function to the faces with `n` vertices. -/
def restrict (W : FaceWeight S) (n : ℕ) : (Finset α → ℝ) →ₗ[ℝ] Cochain W n where
  toFun φ := mk (fun s => if s ∈ S ∧ #s = n then φ s else 0) fun _ hs => ite_eq_right hs
  map_add' φ ψ := by
    refine ext fun s h1 h2 => ?_
    change (if s ∈ S ∧ #s = n then φ s + ψ s else 0) =
      (if s ∈ S ∧ #s = n then φ s else 0) + if s ∈ S ∧ #s = n then ψ s else 0
    simp [h1, h2]
  map_smul' c φ := by
    refine ext fun s h1 h2 => ?_
    change (if s ∈ S ∧ #s = n then c * φ s else 0) = c * if s ∈ S ∧ #s = n then φ s else 0
    simp [h1, h2]

theorem restrict_apply_of_mem (φ : Finset α → ℝ) {s : Finset α} (h1 : s ∈ S) (h2 : #s = n) :
    restrict W n φ s = φ s := by
  classical
  exact ite_eq_left ⟨h1, h2⟩

@[simp] theorem restrict_coe (φ : Cochain W n) : restrict W n φ = φ :=
  ext fun _ h1 h2 => restrict_apply_of_mem _ h1 h2

variable [Fintype α]

/-- The weighted inner product on the cochains. -/
@[instance_reducible] def core (W : FaceWeight S) (n : ℕ) :
    InnerProductSpace.Core ℝ (Cochain W n) where
  inner φ ψ := ∑ s, W s * (φ s * ψ s)
  conj_inner_symm φ ψ := by
    simp only [conj_trivial]
    exact Finset.sum_congr rfl fun s _ => by ring
  re_inner_nonneg φ := by
    simp only [RCLike.re_to_real]
    exact Finset.sum_nonneg fun s _ => mul_nonneg (W.nonneg s) (mul_self_nonneg _)
  add_left φ ψ χ := by
    simp only [coe_add, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  smul_left φ ψ c := by
    simp only [coe_smul, Pi.smul_apply, smul_eq_mul, conj_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  definite φ h := by
    refine ext fun s h1 h2 => ?_
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
      mul_nonneg (W.nonneg s) (mul_self_nonneg (φ s))).1 h s (Finset.mem_univ s)
    exact mul_self_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (W.pos h1).ne')

instance : NormedAddCommGroup (Cochain W n) := (core W n).toNormedAddCommGroup

instance : InnerProductSpace ℝ (Cochain W n) := InnerProductSpace.ofCore (core W n).toCore

theorem inner_def (φ ψ : Cochain W n) : inner ℝ φ ψ = ∑ s, W s * (φ s * ψ s) := rfl

theorem norm_sq_eq (φ : Cochain W n) : ‖φ‖ ^ 2 = W.sqNorm φ := by
  rw [← real_inner_self_eq_norm_sq, inner_def, FaceWeight.sqNorm]
  exact Finset.sum_congr rfl fun s _ => by rw [sq]

/-! ### The coboundary and its adjoint -/

variable [LinearOrder α]

omit [Fintype α] in
theorem cobd_eq_zero_of_card_ne (φ : Cochain W n) {t : Finset α} (ht : #t ≠ n + 1) :
    SetChain.cobd φ t = 0 := by
  refine Finset.sum_eq_zero fun v hv => ?_
  rw [φ.apply_of_card_ne, mul_zero]
  have := Finset.card_erase_add_one hv
  omega

variable (W n) in
/-- The coboundary of the complex `S` in the degree of the faces with `n` vertices. -/
def d : Cochain W n →ₗ[ℝ] Cochain W (n + 1) :=
  restrict W (n + 1) ∘ₗ
    { toFun := fun φ => SetChain.cobd φ
      map_add' := fun φ ψ => funext fun t => cobd_add φ ψ t
      map_smul' := fun c φ => funext fun t => cobd_smul c φ t }

omit [Fintype α] in
theorem d_apply_of_mem (φ : Cochain W n) {t : Finset α} (ht : t ∈ S) :
    d W n φ t = SetChain.cobd φ t := by
  by_cases hc : #t = n + 1
  · exact restrict_apply_of_mem (W := W) _ ht hc
  · rw [apply_of_card_ne _ hc, cobd_eq_zero_of_card_ne φ hc]

omit [Fintype α] in
theorem d_d (φ : Cochain W n) : d W (n + 1) (d W n φ) = 0 := by
  refine ext fun t ht _ => ?_
  rw [d_apply_of_mem _ ht, cobd_congr (ψ := SetChain.cobd φ) fun v _ =>
    d_apply_of_mem φ (W.mem_of_subset ht (Finset.erase_subset v t)), SetChain.cobd_cobd]
  rfl

omit [Fintype α] in
theorem d_comp_d (W : FaceWeight S) (n : ℕ) : d W (n + 1) ∘ₗ d W n = 0 := LinearMap.ext d_d

/-- **The adjoint of the coboundary** is given by the formula `FaceWeight.adj`. -/
theorem coe_adjoint_d (φ : Cochain W (n + 1)) : ⇑((d W n).adjoint φ) = W.adj φ := by
  have hmem : W.adj φ ∈ cochainSubmodule S n := by
    intro s hs
    by_cases h1 : s ∈ S
    · have h2 : #s ≠ n := fun h => hs ⟨h1, h⟩
      rw [FaceWeight.adj, Finset.sum_eq_zero, zero_div]
      intro v hv
      rw [φ.apply_of_card_ne (s := insert v s), mul_zero, mul_zero]
      rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hv)]
      omega
    · rw [FaceWeight.adj, W.eq_zero h1, div_zero]
  have h : (d W n).adjoint φ = (mk (W.adj φ) hmem : Cochain W n) := by
    refine ext_inner_left ℝ fun ψ => ?_
    rw [LinearMap.adjoint_inner_right, inner_def, inner_def]
    refine Eq.trans ?_ (W.sum_cobd_mul ψ φ)
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t ∈ S
    · rw [d_apply_of_mem ψ ht]
    · rw [W.eq_zero ht, zero_mul, zero_mul]
  rw [h, mk_apply]

theorem norm_d_sq (φ : Cochain W n) : ‖d W n φ‖ ^ 2 = W.sqNorm (SetChain.cobd φ) := by
  rw [norm_sq_eq]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : t ∈ S
  · rw [d_apply_of_mem φ ht]
  · rw [W.eq_zero ht, zero_mul, zero_mul]

theorem norm_adjoint_d_sq (φ : Cochain W (n + 1)) :
    ‖(d W n).adjoint φ‖ ^ 2 = W.sqNorm (W.adj φ) := by
  rw [norm_sq_eq, coe_adjoint_d]

end Cochain

/-! ### The Laplacians -/

section Laplacian

open Cochain

variable [LinearOrder α] [Fintype α] {S : Set (Finset α)}

/-- The up Laplacian `d* d` on the faces with `n` vertices. -/
def up (W : FaceWeight S) (n : ℕ) : Cochain W n →ₗ[ℝ] Cochain W n := (d W n).adjoint ∘ₗ d W n

/-- The down Laplacian `d d*` on the faces with `n` vertices. It is zero for `n = 0`. -/
def down (W : FaceWeight S) : ∀ n, Cochain W n →ₗ[ℝ] Cochain W n
  | 0 => 0
  | n + 1 => d W n ∘ₗ (d W n).adjoint

/-- **The combinatorial Laplacian** `d d* + d* d` on the faces with `n` vertices, that is, in degree
`n - 1`, for the reduced cochain complex. -/
def laplacian (W : FaceWeight S) (n : ℕ) : Cochain W n →ₗ[ℝ] Cochain W n := down W n + up W n

variable {W : FaceWeight S} {n : ℕ}

theorem laplacian_succ (W : FaceWeight S) (n : ℕ) :
    laplacian W (n + 1) = hodge (d W n) (d W (n + 1)) := rfl

theorem isSymmetric_up (W : FaceWeight S) (n : ℕ) : (up W n).IsSymmetric :=
  LinearMap.isSymmetric_adjoint_comp_self _

theorem isSymmetric_down (W : FaceWeight S) : ∀ n, (down W n).IsSymmetric
  | 0 => LinearMap.IsSymmetric.zero
  | _ + 1 => LinearMap.isSymmetric_self_comp_adjoint _

theorem isSymmetric_laplacian (W : FaceWeight S) (n : ℕ) : (laplacian W n).IsSymmetric :=
  (isSymmetric_down W n).add (isSymmetric_up W n)

theorem inner_up_self (φ : Cochain W n) :
    inner ℝ (up W n φ) φ = W.sqNorm (SetChain.cobd φ) := by
  rw [up, LinearMap.comp_apply, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq, norm_d_sq]

theorem inner_down_self (φ : Cochain W n) : inner ℝ (down W n φ) φ = W.sqNorm (W.adj φ) := by
  cases n with
  | zero =>
    rw [down, LinearMap.zero_apply, inner_zero_left, FaceWeight.sqNorm]
    refine (Finset.sum_eq_zero fun s _ => ?_).symm
    rw [FaceWeight.adj, Finset.sum_eq_zero, zero_div]
    · simp
    · intro v _
      rw [φ.apply_of_card_ne (s := insert v s) (by simp), mul_zero, mul_zero]
  | succ n =>
    rw [down, LinearMap.comp_apply, ← LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
      norm_adjoint_d_sq]

/-- `⟨Δ φ, φ⟩ = ‖d* φ‖² + ‖d φ‖²`. -/
theorem inner_laplacian_self (φ : Cochain W n) :
    inner ℝ (laplacian W n φ) φ = W.sqNorm (W.adj φ) + W.sqNorm (SetChain.cobd φ) := by
  rw [laplacian, LinearMap.add_apply, inner_add_left, inner_down_self, inner_up_self]

/-- The Laplacian is positive semidefinite. -/
theorem nonneg_of_hasEigenvalue_laplacian {ν : ℝ} (h : End.HasEigenvalue (laplacian W n) ν) :
    0 ≤ ν :=
  (forall_le_eigenvalue_iff (isSymmetric_laplacian W n)).2 (fun φ => by
    rw [zero_mul, inner_laplacian_self]
    exact add_nonneg (W.sqNorm_nonneg _) (W.sqNorm_nonneg _)) ν h

variable (W n) in
/-- All eigenvalues of the Laplacian on the faces with `n` vertices are at least `μ`. -/
def HasSpectralBound (μ : ℝ) : Prop := ∀ ν, End.HasEigenvalue (laplacian W n) ν → μ ≤ ν

theorem hasSpectralBound_iff {μ : ℝ} : HasSpectralBound W n μ ↔
    ∀ φ : Cochain W n, μ * W.sqNorm φ ≤ W.sqNorm (W.adj φ) + W.sqNorm (SetChain.cobd φ) := by
  rw [HasSpectralBound, forall_le_eigenvalue_iff (isSymmetric_laplacian W n)]
  refine forall_congr' fun φ => ?_
  rw [norm_sq_eq, inner_laplacian_self]

theorem HasSpectralBound.mono {μ ν : ℝ} (h : HasSpectralBound W n μ) (hν : ν ≤ μ) :
    HasSpectralBound W n ν := fun x hx => hν.trans (h x hx)

/-- The nonzero eigenvalues of the up Laplacian on faces with `n` vertices and of the down Laplacian
on faces with `n + 1` vertices agree, with multiplicities. -/
def eigenspaceUpEquivDown (W : FaceWeight S) (n : ℕ) {μ : ℝ} (hμ : μ ≠ 0) :
    End.eigenspace (up W n) μ ≃ₗ[ℝ] End.eigenspace (down W (n + 1)) μ :=
  eigenspaceGramEquiv (d W n) hμ

theorem hasEigenvalue_up_iff_down {μ : ℝ} (hμ : μ ≠ 0) :
    End.HasEigenvalue (up W n) μ ↔ End.HasEigenvalue (down W (n + 1)) μ :=
  hasEigenvalue_gram_iff (d W n) hμ

/-- The nonzero eigenvalues of the Laplacian are those of the up and the down Laplacian. -/
theorem hasEigenvalue_laplacian_iff {μ : ℝ} (hμ : μ ≠ 0) :
    End.HasEigenvalue (laplacian W n) μ ↔
      End.HasEigenvalue (down W n) μ ∨ End.HasEigenvalue (up W n) μ := by
  cases n with
  | zero =>
    have h : End.eigenspace (down W 0) μ = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun φ hφ => ?_
      rw [End.mem_eigenspace_iff] at hφ
      exact (smul_eq_zero.1 hφ.symm).resolve_left hμ
    rw [End.hasEigenvalue_iff (f := down W 0), h, laplacian, show down W 0 = 0 from rfl, zero_add]
    simp
  | succ n => exact hasEigenvalue_hodge_iff (d_comp_d W n) hμ

/-- The multiplicity of `μ ≠ 0` in the Laplacian is the sum of its multiplicities in the up
Laplacians of the faces with `n` and with `n + 1` vertices. -/
theorem finrank_eigenspace_laplacian (W : FaceWeight S) (n : ℕ) {μ : ℝ} (hμ : μ ≠ 0) :
    finrank ℝ (End.eigenspace (laplacian W (n + 1)) μ) =
      finrank ℝ (End.eigenspace (up W n) μ) + finrank ℝ (End.eigenspace (up W (n + 1)) μ) := by
  rw [laplacian_succ, finrank_eigenspace_hodge (d_comp_d W n) hμ,
    (eigenspaceUpEquivDown W n hμ).finrank_eq]
  rfl

end Laplacian

end TopComb.Laplacian
