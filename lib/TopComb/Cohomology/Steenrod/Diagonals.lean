module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

@[expose] public section

/-!
# Steenrod's higher diagonals on the standard simplices

Mod-two chains on the standard simplex `Δ[n]`, in all degrees and with degenerate
simplices kept, form the module `Ch n`. Its square `PC n = Ch n ⊗ Ch n` carries the
boundary `D`, the face maps `P (δ j)` and the swap `T`.

The cone on the first vertex contracts `PC n` onto the vertex pair (`D_Hc`). From it
we build, by induction on degree, elements `diag i n ∈ PC n` with
* `diag 0 n = AW n`, the Alexander–Whitney diagonal of the top simplex: the sum of
  front faces tensored with back faces (`AW_eq_sum`), and
* `D (diag i n) = diag (i-1) n + T (diag (i-1) n) + ∑ⱼ P (δ j) (diag i (n-1))`, the
  first two terms absent for `i = 0` and the last for `n = 0` (`D_diag`).

These are Steenrod's higher diagonals. Any two such systems are related by a chain
homotopy built the same way (`IsHigherDiagonals`, `D_diff`). Evaluated on a simplicial
set they give the cup-`i` products, and through them the Steenrod squares.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/SteenrodDiagonals.lean`.
-/

noncomputable section

namespace TopComb.Steenrod

open CategoryTheory Simplicial SimplexCategory TensorProduct

local notation "𝔽" => ZMod 2

theorem two_eq_zero : (2 : 𝔽) = 0 := rfl

theorem zsmul_mod_two {M : Type*} [AddCommGroup M] [Module 𝔽 M] (n : ℤ) (x : M) :
    n • x = ((n : 𝔽)) • x := (Int.cast_smul_eq_zsmul 𝔽 n x).symm

theorem nsmul_mod_two {M : Type*} [AddCommGroup M] [Module 𝔽 M] (n : ℕ) (x : M) :
    n • x = ((n : 𝔽)) • x := (Nat.cast_smul_eq_nsmul 𝔽 n x).symm

theorem ofNat_mod_two (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : 𝔽) = ((n % 2 : ℕ) : 𝔽) := by
  rw [ZMod.natCast_mod]; rfl

theorem neg_mod_two (a : 𝔽) : -a = a := ZMod.neg_eq_self_mod_two a

/-- Closes an equation in a module over `ZMod 2` that holds after cancelling
equal pairs. -/
local macro "char_two" : tactic =>
  `(tactic| ((rw [← sub_eq_zero]; abel_nf) <;>
    (simp only [zsmul_mod_two, nsmul_mod_two, smul_smul]; push_cast;
      simp [ofNat_mod_two, neg_mod_two])))

theorem add_self_mod_two {M : Type*} [AddCommGroup M] [Module 𝔽 M] (x : M) : x + x = 0 := by
  char_two

/-! ### Chains on the standard simplex -/

/-- The simplices of the standard `n`-simplex, in every degree. -/
abbrev Smp (n : ℕ) := Σ p : ℕ, (⦋p⦌ ⟶ ⦋n⦌)

/-- Mod-two chains on the standard `n`-simplex, in every degree, degenerate
simplices included. -/
abbrev Ch (n : ℕ) := Smp n →₀ 𝔽

/-- The chain of a single simplex. -/
def ch {n p : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌) : Ch n := Finsupp.single ⟨p, f⟩ 1

theorem Ch.hom_ext {n : ℕ} {M : Type*} [AddCommGroup M] [Module 𝔽 M]
    {φ ψ : Ch n →ₗ[𝔽] M} (h : ∀ p (f : ⦋p⦌ ⟶ ⦋n⦌), φ (ch f) = ψ (ch f)) : φ = ψ :=
  Finsupp.lhom_ext' fun s => LinearMap.ext_ring (h s.1 s.2)

/-- A linear map out of `Ch n`, given on simplices. -/
def onSimplices {n : ℕ} {M : Type*} [AddCommGroup M] [Module 𝔽 M] (v : Smp n → M) :
    Ch n →ₗ[𝔽] M :=
  Finsupp.linearCombination 𝔽 v

@[simp] theorem onSimplices_ch {n p : ℕ} {M : Type*} [AddCommGroup M] [Module 𝔽 M]
    (v : Smp n → M) (f : ⦋p⦌ ⟶ ⦋n⦌) : onSimplices v (ch f) = v ⟨p, f⟩ := by
  simp [onSimplices, ch]

/-- The boundary of a simplex, the sum of its faces. -/
def bdS {n : ℕ} : Smp n → Ch n
  | ⟨0, _⟩ => 0
  | ⟨p + 1, f⟩ => ∑ j : Fin (p + 2), ch (δ j ≫ f)

/-- The boundary of chains. -/
def bd (n : ℕ) : Ch n →ₗ[𝔽] Ch n := onSimplices bdS

@[simp] theorem bd_ch_zero {n : ℕ} (f : ⦋0⦌ ⟶ ⦋n⦌) : bd n (ch f) = 0 := by
  simp [bd, bdS]

@[simp] theorem bd_ch_succ {n p : ℕ} (f : ⦋p + 1⦌ ⟶ ⦋n⦌) :
    bd n (ch f) = ∑ j : Fin (p + 2), ch (δ j ≫ f) := by
  simp [bd, bdS]

/-- Pushing chains forward along a map of standard simplices. -/
def push {m n : ℕ} (h : ⦋m⦌ ⟶ ⦋n⦌) : Ch m →ₗ[𝔽] Ch n := onSimplices fun s => ch (s.2 ≫ h)

@[simp] theorem push_ch {m n p : ℕ} (h : ⦋m⦌ ⟶ ⦋n⦌) (f : ⦋p⦌ ⟶ ⦋m⦌) :
    push h (ch f) = ch (f ≫ h) := by
  simp [push]

/-- The augmentation, counting vertices. -/
def aug (n : ℕ) : Ch n →ₗ[𝔽] 𝔽 := onSimplices fun s => if s.1 = 0 then 1 else 0

@[simp] theorem aug_ch {n p : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌) : aug n (ch f) = if p = 0 then 1 else 0 := by
  simp [aug]

/-- The first vertex. -/
def vtx (n : ℕ) : ⦋0⦌ ⟶ ⦋n⦌ := const ⦋0⦌ ⦋n⦌ 0

/-- The chain of the first vertex. -/
def v0 (n : ℕ) : Ch n := ch (vtx n)

/-- Projection onto the first vertex. -/
def eps (n : ℕ) : Ch n →ₗ[𝔽] Ch n := (aug n).smulRight (v0 n)

@[simp] theorem eps_apply {n : ℕ} (x : Ch n) : eps n x = aug n x • v0 n := rfl

/-- The cone from the first vertex on a simplex. -/
def coneFun {n p : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌) : Fin (p + 2) →o Fin (n + 1) where
  toFun := Fin.cons 0 (fun i => f.toOrderHom i)
  monotone' := by
    intro a b hab
    induction a using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ a =>
      induction b using Fin.cases with
      | zero => exact absurd hab (by simp)
      | succ b => simpa using f.toOrderHom.monotone (Fin.succ_le_succ_iff.mp hab)

theorem coneFun_zero {n p : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌) : coneFun f 0 = 0 := rfl

theorem coneFun_succ {n p : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌) (i : Fin (p + 1)) :
    coneFun f i.succ = f.toOrderHom i := rfl

/-- The cone from the first vertex on a simplex. -/
def cone1 {n p : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌) : ⦋p + 1⦌ ⟶ ⦋n⦌ := mkHom (coneFun f)

theorem δ_zero_cone1 {n p : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌) : δ 0 ≫ cone1 f = f := by
  ext i : 3
  simp [cone1, coneFun_succ, δ]

theorem δ_succ_cone1 {n p : ℕ} (f : ⦋p + 1⦌ ⟶ ⦋n⦌) (k : Fin (p + 2)) :
    δ k.succ ≫ cone1 f = cone1 (δ k ≫ f) := by
  ext i : 3
  induction i using Fin.cases with
  | zero => simp [cone1, coneFun_zero, δ]
  | succ i => simp [cone1, coneFun_succ, δ, Fin.succ_succAbove_succ]

theorem δ_one_cone1 {n : ℕ} (f : ⦋0⦌ ⟶ ⦋n⦌) : δ 1 ≫ cone1 f = vtx n := by
  ext i : 3
  fin_cases i
  simp [cone1, coneFun_zero, δ, vtx]

theorem cone1_comp {m n p : ℕ} (f : ⦋p⦌ ⟶ ⦋m⦌) (h : ⦋m⦌ ⟶ ⦋n⦌) (h0 : h.toOrderHom 0 = 0) :
    cone1 f ≫ h = cone1 (f ≫ h) := by
  ext i : 3
  induction i using Fin.cases with
  | zero => simp [cone1, coneFun_zero, h0]
  | succ i => simp [cone1, coneFun_succ]

theorem vtx_comp {m n : ℕ} (h : ⦋m⦌ ⟶ ⦋n⦌) (h0 : h.toOrderHom 0 = 0) : vtx m ≫ h = vtx n := by
  ext i : 3
  fin_cases i
  simp [vtx, h0]

theorem vtx_zero : vtx 0 = 𝟙 ⦋0⦌ := by
  ext i : 3
  fin_cases i
  simp [vtx]

theorem δ_succ_zero {n : ℕ} (k : Fin (n + 2)) : (δ k.succ).toOrderHom 0 = 0 := by
  simp [δ, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr (Fin.zero_le k))]

/-- The cone from the first vertex on chains. -/
def cone (n : ℕ) : Ch n →ₗ[𝔽] Ch n := onSimplices fun s => ch (cone1 s.2)

@[simp] theorem cone_ch {n p : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌) : cone n (ch f) = ch (cone1 f) := by
  simp [cone]

/-! ### Identities for a single factor -/

/-- The cone contracts chains onto the first vertex. -/
theorem bd_cone {n : ℕ} (x : Ch n) : bd n (cone n x) = x + eps n x + cone n (bd n x) := by
  suffices h : bd n ∘ₗ cone n = LinearMap.id + eps n + cone n ∘ₗ bd n from
    LinearMap.congr_fun h x
  refine Ch.hom_ext fun p f => ?_
  rcases p with _ | p
  · simp [Fin.sum_univ_two, δ_zero_cone1, δ_one_cone1, v0]
  · simp only [LinearMap.comp_apply, cone_ch, bd_ch_succ, map_sum, LinearMap.add_apply,
      LinearMap.id_apply, eps_apply, aug_ch]
    rw [Fin.sum_univ_succ, δ_zero_cone1]
    simp [δ_succ_cone1]

theorem aug_bd {n : ℕ} (x : Ch n) : aug n (bd n x) = 0 := by
  suffices h : aug n ∘ₗ bd n = 0 from LinearMap.congr_fun h x
  refine Ch.hom_ext fun p f => ?_
  rcases p with _ | p
  · simp
  · rcases p with _ | p
    · simp [Fin.sum_univ_two]; rfl
    · simp

theorem aug_cone {n : ℕ} (x : Ch n) : aug n (cone n x) = 0 := by
  suffices h : aug n ∘ₗ cone n = 0 from LinearMap.congr_fun h x
  exact Ch.hom_ext fun p f => by simp

@[simp] theorem aug_v0 (n : ℕ) : aug n (v0 n) = 1 := by simp [v0]

@[simp] theorem bd_v0 (n : ℕ) : bd n (v0 n) = 0 := by simp [v0]

theorem eps_bd {n : ℕ} (x : Ch n) : eps n (bd n x) = 0 := by simp [aug_bd]

theorem bd_eps {n : ℕ} (x : Ch n) : bd n (eps n x) = 0 := by simp

theorem eps_cone {n : ℕ} (x : Ch n) : eps n (cone n x) = 0 := by simp [aug_cone]

theorem aug_push {m n : ℕ} (h : ⦋m⦌ ⟶ ⦋n⦌) (x : Ch m) : aug n (push h x) = aug m x := by
  suffices e : aug n ∘ₗ push h = aug m from LinearMap.congr_fun e x
  exact Ch.hom_ext fun p f => by simp

theorem push_bd {m n : ℕ} (h : ⦋m⦌ ⟶ ⦋n⦌) (x : Ch m) : push h (bd m x) = bd n (push h x) := by
  suffices e : push h ∘ₗ bd m = bd n ∘ₗ push h from LinearMap.congr_fun e x
  refine Ch.hom_ext fun p f => ?_
  rcases p with _ | p <;> simp

theorem push_comp {l m n : ℕ} (h : ⦋l⦌ ⟶ ⦋m⦌) (h' : ⦋m⦌ ⟶ ⦋n⦌) (x : Ch l) :
    push (h ≫ h') x = push h' (push h x) := by
  suffices e : push (h ≫ h') = push h' ∘ₗ push h from LinearMap.congr_fun e x
  exact Ch.hom_ext fun p f => by simp

theorem push_id {n : ℕ} (x : Ch n) : push (𝟙 ⦋n⦌) x = x := by
  suffices e : push (𝟙 ⦋n⦌) = LinearMap.id from LinearMap.congr_fun e x
  exact Ch.hom_ext fun p f => by simp

theorem push_cone {m n : ℕ} (h : ⦋m⦌ ⟶ ⦋n⦌) (h0 : h.toOrderHom 0 = 0) (x : Ch m) :
    push h (cone m x) = cone n (push h x) := by
  suffices e : push h ∘ₗ cone m = cone n ∘ₗ push h from LinearMap.congr_fun e x
  exact Ch.hom_ext fun p f => by simp [cone1_comp f h h0]

theorem eps_push {m n : ℕ} (h : ⦋m⦌ ⟶ ⦋n⦌) (x : Ch m) :
    eps n (push h x) = eps n (push h (eps m x)) := by
  simp [aug_push]

/-! ### Faces of faces -/

/-- Each map `⦋n⦌ ⟶ ⦋n + 2⦌` that is a face of a face arises in exactly two ways,
so the double sum over faces of faces vanishes mod two. -/
theorem sum_faces_faces {M : Type*} [AddCommGroup M] [Module 𝔽 M] {n : ℕ}
    (g : (⦋n⦌ ⟶ ⦋n + 2⦌) → M) :
    ∑ j : Fin (n + 3), ∑ i : Fin (n + 2), g (δ i ≫ δ j) = 0 := by
  rw [Finset.sum_comm, ← Finset.sum_product']
  let P := Fin (n + 2) × Fin (n + 3)
  let S : Finset P := {ij : P | (ij.2 : ℕ) ≤ (ij.1 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S]
  suffices e : ∑ ij ∈ S, g (δ ij.1 ≫ δ ij.2) = ∑ ij ∈ Sᶜ, g (δ ij.1 ≫ δ ij.2) by
    rw [e, add_self_mod_two]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt ij.1)),
      ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hij ⊢
    omega
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using congr($(h).snd),
      by simpa [φ, Fin.castSucc_castLT] using congr(Fin.castSucc $(h).fst)⟩
  · rintro ⟨i', j'⟩ hij'
    simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    refine ⟨(j'.pred <| ?_, Fin.castSucc i'), ?_, ?_⟩
    · rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hij'
    · simpa [S] using Nat.le_sub_one_of_lt hij'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨i, j⟩ hij
    congr 1
    exact (SimplexCategory.δ_comp_δ'' (Fin.le_iff_val_le_val.mpr (by simpa [S] using hij))).symm

/-! ### Pairs of chains -/

/-- Mod-two chains on `Δ[n] × Δ[n]` in the Eilenberg–Zilber sense: `Ch n ⊗ Ch n`. -/
abbrev PC (n : ℕ) := Ch n ⊗[𝔽] Ch n

/-- The boundary of the tensor square. Signs vanish mod two. -/
def D (n : ℕ) : PC n →ₗ[𝔽] PC n := (bd n).rTensor (Ch n) + (bd n).lTensor (Ch n)

@[simp] theorem D_tmul {n : ℕ} (x y : Ch n) : D n (x ⊗ₜ y) = bd n x ⊗ₜ y + x ⊗ₜ bd n y := rfl

/-- A map of simplices acting on both factors. -/
def P {m n : ℕ} (h : ⦋m⦌ ⟶ ⦋n⦌) : PC m →ₗ[𝔽] PC n := TensorProduct.map (push h) (push h)

@[simp] theorem P_tmul {m n : ℕ} (h : ⦋m⦌ ⟶ ⦋n⦌) (x y : Ch m) :
    P h (x ⊗ₜ y) = push h x ⊗ₜ push h y := rfl

/-- The swap of the two factors. -/
def T (n : ℕ) : PC n →ₗ[𝔽] PC n := (TensorProduct.comm 𝔽 (Ch n) (Ch n)).toLinearMap

@[simp] theorem T_tmul {n : ℕ} (x y : Ch n) : T n (x ⊗ₜ y) = y ⊗ₜ x := rfl

/-- The contraction of `PC n` from the cone on the first vertex. -/
def Hc (n : ℕ) : PC n →ₗ[𝔽] PC n :=
  (cone n).rTensor (Ch n) + TensorProduct.map (eps n) (cone n)

@[simp] theorem Hc_tmul {n : ℕ} (x y : Ch n) :
    Hc n (x ⊗ₜ y) = cone n x ⊗ₜ y + eps n x ⊗ₜ cone n y := rfl

/-- The augmentation of the tensor square. -/
def aug2 (n : ℕ) : PC n →ₗ[𝔽] 𝔽 := TensorProduct.lift ((LinearMap.mul 𝔽 𝔽).compl₁₂ (aug n) (aug n))

@[simp] theorem aug2_tmul {n : ℕ} (x y : Ch n) : aug2 n (x ⊗ₜ y) = aug n x * aug n y := rfl

/-- The sum of all faces, `PC n ⟶ PC (n + 1)`. -/
def fs (n : ℕ) : PC n →ₗ[𝔽] PC (n + 1) := ∑ j : Fin (n + 2), P (δ j)

theorem fs_apply {n : ℕ} (z : PC n) : fs n z = ∑ j : Fin (n + 2), P (δ j) z := by
  simp [fs]

theorem P_comp {l m n : ℕ} (h : ⦋l⦌ ⟶ ⦋m⦌) (h' : ⦋m⦌ ⟶ ⦋n⦌) (z : PC l) :
    P (h ≫ h') z = P h' (P h z) := by
  suffices e : P (h ≫ h') = P h' ∘ₗ P h from LinearMap.congr_fun e z
  exact TensorProduct.ext' fun x y => by simp [push_comp]

theorem D_P {m n : ℕ} (h : ⦋m⦌ ⟶ ⦋n⦌) (z : PC m) : D n (P h z) = P h (D m z) := by
  suffices e : D n ∘ₗ P h = P h ∘ₗ D m from LinearMap.congr_fun e z
  exact TensorProduct.ext' fun x y => by simp [push_bd]

theorem D_T {n : ℕ} (z : PC n) : D n (T n z) = T n (D n z) := by
  suffices e : D n ∘ₗ T n = T n ∘ₗ D n from LinearMap.congr_fun e z
  exact TensorProduct.ext' fun x y => by simp [add_comm]

theorem T_P {m n : ℕ} (h : ⦋m⦌ ⟶ ⦋n⦌) (z : PC m) : T n (P h z) = P h (T m z) := by
  suffices e : T n ∘ₗ P h = P h ∘ₗ T m from LinearMap.congr_fun e z
  exact TensorProduct.ext' fun x y => by simp

theorem T_T {n : ℕ} (z : PC n) : T n (T n z) = z := by
  suffices e : T n ∘ₗ T n = LinearMap.id from LinearMap.congr_fun e z
  exact TensorProduct.ext' fun x y => by simp

theorem aug2_T {n : ℕ} (z : PC n) : aug2 n (T n z) = aug2 n z := by
  suffices e : aug2 n ∘ₗ T n = aug2 n from LinearMap.congr_fun e z
  exact TensorProduct.ext' fun x y => by simp [mul_comm]

theorem aug2_P {m n : ℕ} (h : ⦋m⦌ ⟶ ⦋n⦌) (z : PC m) : aug2 n (P h z) = aug2 m z := by
  suffices e : aug2 n ∘ₗ P h = aug2 m from LinearMap.congr_fun e z
  exact TensorProduct.ext' fun x y => by simp [aug_push]

theorem aug2_Hc {n : ℕ} (z : PC n) : aug2 n (Hc n z) = 0 := by
  suffices e : aug2 n ∘ₗ Hc n = 0 from LinearMap.congr_fun e z
  exact TensorProduct.ext' fun x y => by simp [aug_cone]

theorem aug2_fs {n : ℕ} (z : PC n) (hz : aug2 n z = 0) : aug2 (n + 1) (fs n z) = 0 := by
  simp [fs_apply, aug2_P, hz]

theorem D_fs {n : ℕ} (z : PC n) : D (n + 1) (fs n z) = fs n (D n z) := by
  simp [fs_apply, D_P]

theorem T_fs {n : ℕ} (z : PC n) : T (n + 1) (fs n z) = fs n (T n z) := by
  simp [fs_apply, T_P]

theorem fs_fs {n : ℕ} (z : PC n) : fs (n + 1) (fs n z) = 0 := by
  simp only [fs_apply, map_sum, ← P_comp]
  rw [Finset.sum_comm]
  exact sum_faces_faces fun h => P h z

/-- The cone contraction: `D Hc + Hc D` is the identity up to the vertex pair. -/
theorem D_Hc {n : ℕ} (z : PC n) :
    D n (Hc n z) = z + aug2 n z • (v0 n ⊗ₜ v0 n) + Hc n (D n z) := by
  suffices e : D n ∘ₗ Hc n =
      LinearMap.id + (aug2 n).smulRight (v0 n ⊗ₜ v0 n) + Hc n ∘ₗ D n from
    LinearMap.congr_fun e z
  refine TensorProduct.ext' fun x y => ?_
  simp only [LinearMap.comp_apply, Hc_tmul, map_add, D_tmul, LinearMap.add_apply,
    LinearMap.id_apply, LinearMap.smulRight_apply, aug2_tmul, bd_cone, bd_eps, eps_bd,
    zero_tmul, add_tmul, tmul_add]
  have e : (aug n x * aug n y) • (v0 n ⊗ₜ[𝔽] v0 n) = eps n x ⊗ₜ eps n y := by
    rw [eps_apply, eps_apply, smul_tmul_smul]
  rw [e]
  char_two

/-- The cone on the first factor: `D (cone ⊗ 1) = 1 + eps ⊗ 1 + (cone ⊗ 1) D`. -/
theorem D_coneL {n : ℕ} (z : PC n) :
    D n ((cone n).rTensor (Ch n) z) =
      z + (eps n).rTensor (Ch n) z + (cone n).rTensor (Ch n) (D n z) := by
  suffices e : D n ∘ₗ (cone n).rTensor (Ch n) =
      LinearMap.id + (eps n).rTensor (Ch n) + (cone n).rTensor (Ch n) ∘ₗ D n from
    LinearMap.congr_fun e z
  refine TensorProduct.ext' fun x y => ?_
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, D_tmul, bd_cone, LinearMap.add_apply,
    LinearMap.id_apply, map_add, add_tmul]
  char_two

theorem P_coneL {m n : ℕ} (h : ⦋m⦌ ⟶ ⦋n⦌) (h0 : h.toOrderHom 0 = 0) (z : PC m) :
    P h ((cone m).rTensor (Ch m) z) = (cone n).rTensor (Ch n) (P h z) := by
  suffices e : P h ∘ₗ (cone m).rTensor (Ch m) = (cone n).rTensor (Ch n) ∘ₗ P h from
    LinearMap.congr_fun e z
  exact TensorProduct.ext' fun x y => by simp [push_cone h h0]

theorem epsL_coneL {n : ℕ} (z : PC n) :
    (eps n).rTensor (Ch n) ((cone n).rTensor (Ch n) z) = 0 := by
  suffices e : (eps n).rTensor (Ch n) ∘ₗ (cone n).rTensor (Ch n) = 0 from
    LinearMap.congr_fun e z
  exact TensorProduct.ext' fun x y => by simp [aug_cone]

theorem epsL_P {m n : ℕ} (h : ⦋m⦌ ⟶ ⦋n⦌) (z : PC m) :
    (eps n).rTensor (Ch n) (P h z) =
      TensorProduct.map (eps n ∘ₗ push h) (push h) ((eps m).rTensor (Ch m) z) := by
  suffices e : (eps n).rTensor (Ch n) ∘ₗ P h =
      TensorProduct.map (eps n ∘ₗ push h) (push h) ∘ₗ (eps m).rTensor (Ch m) from
    LinearMap.congr_fun e z
  exact TensorProduct.ext' fun x y => by
    simp only [LinearMap.comp_apply, P_tmul, LinearMap.rTensor_tmul, map_tmul]
    rw [eps_push]

/-! ### The Alexander–Whitney diagonal -/

/-- The Alexander–Whitney diagonal of the top simplex of `Δ[n]`, by recursion on `n`:
the vertex `0` times the top simplex, plus the cone on the diagonal of the last face. -/
def AW : (n : ℕ) → PC n
  | 0 => v0 0 ⊗ₜ v0 0
  | n + 1 => v0 (n + 1) ⊗ₜ ch (𝟙 ⦋n + 1⦌) + (cone (n + 1)).rTensor _ (P (δ 0) (AW n))

theorem epsL_AW (n : ℕ) : (eps n).rTensor (Ch n) (AW n) = v0 n ⊗ₜ ch (𝟙 ⦋n⦌) := by
  cases n with
  | zero => simp [AW, v0, vtx_zero]
  | succ n => simp [AW, epsL_coneL]

theorem D_AW_zero : D 0 (AW 0) = 0 := by simp [AW]

theorem faces_AW_zero :
    ∑ k : Fin 1, P (δ k.succ) (AW 0) =
      v0 1 ⊗ₜ (∑ k : Fin 1, ch (δ k.succ)) + (cone 1).rTensor _ (P (δ 0) (D 0 (AW 0))) := by
  have e : δ (1 : Fin 2) = vtx 1 := by
    ext i : 3; fin_cases i; simp [δ, vtx]
  simp [AW, v0, vtx_zero, e]

theorem faces_AW_succ (n : ℕ) (ih : D (n + 1) (AW (n + 1)) = fs n (AW n)) :
    ∑ k : Fin (n + 2), P (δ k.succ) (AW (n + 1)) =
      v0 (n + 2) ⊗ₜ (∑ k : Fin (n + 2), ch (δ k.succ)) +
        (cone (n + 2)).rTensor _ (P (δ 0) (D (n + 1) (AW (n + 1)))) := by
  rw [ih, fs_apply, map_sum, map_sum, tmul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [AW, map_add, P_tmul, v0, push_ch, Category.id_comp, vtx_comp _ (δ_succ_zero k)]
  rw [P_coneL _ (δ_succ_zero k), ← P_comp, ← P_comp, SimplexCategory.δ_comp_δ (Fin.zero_le k),
    Fin.castSucc_zero]

theorem D_AW_succ_of_faces (n : ℕ)
    (hf : ∑ k : Fin (n + 1), P (δ k.succ) (AW n) =
      v0 (n + 1) ⊗ₜ (∑ k : Fin (n + 1), ch (δ k.succ)) +
        (cone (n + 1)).rTensor _ (P (δ 0) (D n (AW n)))) :
    D (n + 1) (AW (n + 1)) = fs n (AW n) := by
  rw [fs_apply, Fin.sum_univ_succ, hf]
  have e1 : (eps (n + 1)).rTensor (Ch (n + 1)) (P (δ 0) (AW n)) = v0 (n + 1) ⊗ₜ ch (δ 0) := by
    rw [epsL_P, epsL_AW]
    simp [v0]
  rw [AW, map_add, D_coneL, e1, D_P, D_tmul, bd_v0, zero_tmul, zero_add, bd_ch_succ,
    Fin.sum_univ_succ (fun j => ch (δ j ≫ 𝟙 ⦋n + 1⦌))]
  simp only [Category.comp_id, tmul_add]
  char_two

/-- The Alexander–Whitney diagonal is a chain map. -/
theorem D_AW_succ (n : ℕ) : D (n + 1) (AW (n + 1)) = fs n (AW n) := by
  induction n with
  | zero => exact D_AW_succ_of_faces 0 faces_AW_zero
  | succ n ih => exact D_AW_succ_of_faces (n + 1) (faces_AW_succ n ih)

/-! ### The Alexander–Whitney formula -/

/-- The front `a`-face `0 ≤ 1 ≤ ⋯ ≤ a` of `Δ[n]`, clamped at `n`. -/
def front (n a : ℕ) : ⦋a⦌ ⟶ ⦋n⦌ :=
  mkHom ⟨fun i => ⟨min i n, by omega⟩, fun i i' h => by
    simp only [Fin.mk_le_mk]; exact min_le_min_right _ (Fin.le_iff_val_le_val.mp h)⟩

/-- The back `b`-face `n - b ≤ ⋯ ≤ n` of `Δ[n]`, clamped at `n`. -/
def back (n b : ℕ) : ⦋b⦌ ⟶ ⦋n⦌ :=
  mkHom ⟨fun i => ⟨min (i + (n - b)) n, by omega⟩, fun i i' h => by
    simp only [Fin.mk_le_mk]
    exact min_le_min_right _ (Nat.add_le_add_right (Fin.le_iff_val_le_val.mp h) _)⟩

theorem front_apply (n a : ℕ) (i : Fin (a + 1)) :
    ((front n a).toOrderHom i : ℕ) = min (i : ℕ) n := rfl

theorem back_apply (n b : ℕ) (i : Fin (b + 1)) :
    ((back n b).toOrderHom i : ℕ) = min ((i : ℕ) + (n - b)) n := rfl

theorem subinterval_apply {n : ℕ} (j l : ℕ) (h : j + l ≤ n) (i : Fin (l + 1)) :
    ((subinterval j l h).toOrderHom i : ℕ) = i + j := rfl

theorem δ_zero_apply' {n : ℕ} (i : Fin (n + 1)) : ((δ (0 : Fin (n + 2))).toOrderHom i : ℕ) = i + 1 := by
  simp [δ]

theorem front_eq_subinterval {n a : ℕ} (h : 0 + a ≤ n) : front n a = subinterval 0 a h := by
  ext i : 3
  apply Fin.ext
  rw [front_apply, subinterval_apply]
  omega

theorem back_eq_subinterval {n a b : ℕ} (h : a + b ≤ n) (h' : a + b = n) :
    back n b = subinterval a b h := by
  ext i : 3
  apply Fin.ext
  rw [back_apply, subinterval_apply]
  omega

/-- **The Alexander–Whitney formula**: `AW n` is the sum over `a + b = n` of the
front `a`-face tensored with the back `b`-face. -/
theorem AW_eq_sum (n : ℕ) :
    AW n = ∑ x ∈ Finset.antidiagonal n, ch (front n x.1) ⊗ₜ ch (back n x.2) := by
  induction n with
  | zero =>
    have h1 : front 0 0 = vtx 0 := by ext i : 3; fin_cases i; rfl
    have h2 : back 0 0 = vtx 0 := by ext i : 3; fin_cases i; rfl
    simp [AW, v0, h1, h2]
  | succ n ih =>
    rw [Finset.Nat.sum_antidiagonal_succ, AW, ih, map_sum, map_sum]
    have h1 : front (n + 1) 0 = vtx (n + 1) := by
      ext i : 3; fin_cases i; rfl
    have h2 : back (n + 1) (n + 1) = 𝟙 _ := by
      ext i : 3
      apply Fin.ext
      rw [back_apply]
      have := i.isLt
      simp at this ⊢
      omega
    rw [h1, h2, ← v0]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have h3 : cone1 (front n x.1 ≫ δ 0) = front (n + 1) (x.1 + 1) := by
      ext i : 3
      induction i using Fin.cases with
      | zero => rfl
      | succ i =>
        apply Fin.ext
        simp only [cone1, mkHom]
        erw [coneFun_succ]
        rw [front_apply, comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, δ_zero_apply',
          front_apply, Fin.val_succ]
        omega
    have h4 : back n x.2 ≫ δ 0 = back (n + 1) x.2 := by
      ext i : 3
      apply Fin.ext
      rw [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, δ_zero_apply', back_apply,
        back_apply]
      omega
    simp [h3, h4]

/-! ### Higher diagonals -/

/-- Symmetrization `z + T z`. -/
def sym {n : ℕ} (z : PC n) : PC n := z + T n z

/-- Steenrod's higher diagonals: `diag 0` is Alexander–Whitney, and `diag (i+1)` is a
chain homotopy between `diag i` and its transpose, built with the cone contraction. -/
def diag : ℕ → (n : ℕ) → PC n
  | 0, n => AW n
  | i + 1, 0 => Hc 0 (sym (diag i 0))
  | i + 1, n + 1 => Hc (n + 1) (sym (diag i (n + 1)) + fs n (diag (i + 1) n))

theorem diag_zero (n : ℕ) : diag 0 n = AW n := by simp [diag]

theorem D_sym {n : ℕ} (z : PC n) : D n (sym z) = sym (D n z) := by
  simp [sym, D_T]

theorem sym_zero {n : ℕ} : sym (0 : PC n) = 0 := by
  simp [sym]

theorem sym_add {n : ℕ} (a b : PC n) : sym (a + b) = sym a + sym b := by
  simp only [sym, map_add]; abel

theorem sym_sym {n : ℕ} (z : PC n) : sym (sym z) = 0 := by
  simp only [sym, map_add, T_T]
  char_two

theorem aug2_sym {n : ℕ} (z : PC n) : aug2 n (sym z) = 0 := by
  simp only [sym, map_add, aug2_T]
  exact add_self_mod_two _

theorem fs_sym {n : ℕ} (z : PC n) : fs n (sym z) = sym (fs n z) := by
  simp [sym, T_fs]

theorem aug2_diag_succ (i n : ℕ) : aug2 n (diag (i + 1) n) = 0 := by
  cases n <;> simp [diag, aug2_Hc]

/-- If `D y = 0` and `y` has augmentation zero, then `D (Hc y) = y`. -/
theorem D_Hc_of {n : ℕ} (y : PC n) (hD : D n y = 0) (ha : aug2 n y = 0) : D n (Hc n y) = y := by
  rw [D_Hc, hD, ha, map_zero, zero_smul, add_zero, add_zero]

/-- The symmetrized previous term `x (i-1) n + T (x (i-1) n)` of a family, `0` for
`i = 0`. -/
def prevSym (x : ℕ → (n : ℕ) → PC n) : ℕ → (n : ℕ) → PC n
  | 0, _ => 0
  | i + 1, n => sym (x i n)

/-- The faces `∑ⱼ P (δ j) (x i (n-1))` of a family one degree down, `0` for `n = 0`. -/
def prevFace (x : ℕ → (n : ℕ) → PC n) (i : ℕ) : (n : ℕ) → PC n
  | 0 => 0
  | m + 1 => fs m (x i m)

theorem sym_prevSym (x : ℕ → (n : ℕ) → PC n) (i n : ℕ) : sym (prevSym x i n) = 0 := by
  cases i with
  | zero => simp [prevSym, sym]
  | succ i => exact sym_sym _

theorem fs_prevFace (x : ℕ → (n : ℕ) → PC n) (i n : ℕ) : fs n (prevFace x i n) = 0 := by
  cases n with
  | zero => simp [prevFace]
  | succ m => exact fs_fs _

theorem aug2_prevFace (x : ℕ → (n : ℕ) → PC n) (i n : ℕ)
    (h : ∀ m, aug2 m (x i m) = 0) : aug2 n (prevFace x i n) = 0 := by
  cases n with
  | zero => simp [prevFace]
  | succ m => exact aug2_fs _ (h m)

theorem diag_succ (i n : ℕ) :
    diag (i + 1) n = Hc n (sym (diag i n) + prevFace diag (i + 1) n) := by
  cases n <;> simp [diag, prevFace]

/-- **The defining relation of Steenrod's higher diagonals**:
`D (diag i n) = diag (i-1) n + T (diag (i-1) n) + ∑ⱼ P (δ j) (diag i (n-1))`, where the
first two terms are absent for `i = 0` and the last for `n = 0`. -/
theorem D_diag (i n : ℕ) : D n (diag i n) = prevSym diag i n + prevFace diag i n := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => simp [diag, D_AW_zero, prevSym, prevFace]
    | succ n => simp [diag, D_AW_succ, prevSym, prevFace]
  | succ i ihi =>
    have ha : ∀ n, aug2 n (sym (diag i n) + prevFace diag (i + 1) n) = 0 := fun n => by
      rw [map_add, aug2_sym, aug2_prevFace _ _ _ (aug2_diag_succ i), add_zero]
    induction n with
    | zero =>
      have hD : D 0 (sym (diag i 0) + prevFace diag (i + 1) 0) = 0 := by
        rw [map_add, D_sym, ihi, sym_add, sym_prevSym]
        simp [prevFace, sym]
      rw [diag_succ, D_Hc_of _ hD (ha 0)]
      simp [prevSym, prevFace]
    | succ m ihn =>
      have hD : D (m + 1) (sym (diag i (m + 1)) + prevFace diag (i + 1) (m + 1)) = 0 := by
        rw [map_add, D_sym, ihi, sym_add, sym_prevSym, zero_add]
        simp only [prevFace]
        rw [D_fs, ihn, map_add, fs_prevFace, add_zero, prevSym, fs_sym]
        exact add_self_mod_two (sym (fs m (diag i m)))
      rw [diag_succ, D_Hc_of _ hD (ha (m + 1))]
      rfl

/-! ### Independence of the choice of higher diagonals -/

/-- A system of higher diagonals: a family `x i n ∈ PC n` that starts with the
Alexander–Whitney diagonal, satisfies the defining relation, and has augmentation zero
for `i ≥ 1` (as any family of the expected degree `n + i` does). -/
structure IsHigherDiagonals (x : ℕ → (n : ℕ) → PC n) : Prop where
  zero : ∀ n, x 0 n = AW n
  rel : ∀ i n, D n (x i n) = prevSym x i n + prevFace x i n
  aug : ∀ i n, aug2 n (x (i + 1) n) = 0

theorem isHigherDiagonals_diag : IsHigherDiagonals diag :=
  ⟨diag_zero, D_diag, aug2_diag_succ⟩

/-- A chain homotopy between two systems of higher diagonals, built with the cone
contraction. -/
def diff (x x' : ℕ → (n : ℕ) → PC n) : ℕ → (n : ℕ) → PC n
  | 0, _ => 0
  | i + 1, 0 => Hc 0 (x (i + 1) 0 + x' (i + 1) 0 + sym (diff x x' i 0))
  | i + 1, n + 1 => Hc (n + 1) (x (i + 1) (n + 1) + x' (i + 1) (n + 1) +
      sym (diff x x' i (n + 1)) + fs n (diff x x' (i + 1) n))

theorem diff_succ (x x' : ℕ → (n : ℕ) → PC n) (i n : ℕ) :
    diff x x' (i + 1) n =
      Hc n (x (i + 1) n + x' (i + 1) n + sym (diff x x' i n) + prevFace (diff x x') (i + 1) n) := by
  cases n <;> simp [diff, prevFace]

theorem aug2_diff_succ (x x' : ℕ → (n : ℕ) → PC n) (i n : ℕ) :
    aug2 n (diff x x' (i + 1) n) = 0 := by
  rw [diff_succ, aug2_Hc]

/-- Two systems of higher diagonals differ by a boundary:
`x i n + x' i n = D e + (e (i-1) n + T e (i-1) n) + ∑ⱼ P (δ j) e i (n-1)` for `e = diff x x'`. -/
theorem D_diff {x x' : ℕ → (n : ℕ) → PC n} (hx : IsHigherDiagonals x)
    (hx' : IsHigherDiagonals x') (i n : ℕ) :
    D n (diff x x' i n) =
      x i n + x' i n + prevSym (diff x x') i n + prevFace (diff x x') i n := by
  induction i generalizing n with
  | zero =>
    cases n <;> simp [diff, hx.zero, hx'.zero, prevSym, prevFace] <;> char_two
  | succ i ihi =>
    have ha : ∀ n, aug2 n (x (i + 1) n + x' (i + 1) n + sym (diff x x' i n) +
        prevFace (diff x x') (i + 1) n) = 0 := fun n => by
      rw [map_add, map_add, map_add, hx.aug, hx'.aug, aug2_sym,
        aug2_prevFace _ _ _ (aug2_diff_succ x x' i)]
      simp
    induction n with
    | zero =>
      have hD : D 0 (x (i + 1) 0 + x' (i + 1) 0 + sym (diff x x' i 0) +
          prevFace (diff x x') (i + 1) 0) = 0 := by
        rw [map_add, map_add, map_add, D_sym, hx.rel, hx'.rel, ihi, sym_add, sym_add, sym_add,
          sym_prevSym]
        simp only [prevSym, prevFace, sym_zero, map_zero, add_zero]
        char_two
      rw [diff_succ, D_Hc_of _ hD (ha 0)]
      rfl
    | succ m ihn =>
      have hD : D (m + 1) (x (i + 1) (m + 1) + x' (i + 1) (m + 1) + sym (diff x x' i (m + 1)) +
          prevFace (diff x x') (i + 1) (m + 1)) = 0 := by
        rw [map_add, map_add, map_add, D_sym, hx.rel, hx'.rel, ihi, sym_add, sym_add, sym_add,
          sym_prevSym]
        simp only [prevFace]
        rw [D_fs, ihn]
        simp only [prevSym, map_add, fs_prevFace, fs_sym]
        char_two
      rw [diff_succ, D_Hc_of _ hD (ha (m + 1))]
      rfl

end TopComb.Steenrod
