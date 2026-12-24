module

public import TopComb.Cohomology.Steenrod.Cochains
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Submodule.EqLocus

@[expose] public section

/-!
# Higher diagonals on nondegenerate simplices

The higher diagonals `Steenrod.diag` involve degenerate simplices. This file constructs a system
`Steenrod.ndiag` of higher diagonals (`Steenrod.isHigherDiagonals_ndiag`) such that `ndiag i n`
is a sum of terms `f ⊗ g` for injective simplices `f`, `g` of `Δ[n]` with
`dim f + dim g = n + i` (`Steenrod.ndiag_mem`). Therefore `ndiag i n = 0` for `i > n`
(`Steenrod.ndiag_eq_zero`), and `ndiag n n` is the square of the top simplex
(`Steenrod.ndiag_self`). For the products of cochains this means: for a cochain `a` of degree `p`,
`a ∪ᵢ a = 0` if `i > p` (`Steenrod.cupWith_ndiag_eq_zero`) and `a ∪ₚ a = a`
(`Steenrod.cupWith_ndiag_self`).

The construction is the one of `Steenrod.diag`, with the cone that is set to zero on the simplices
that contain the first vertex.
-/

noncomputable section

namespace TopComb.Steenrod

open CategoryTheory Simplicial SimplexCategory TensorProduct Opposite

local notation "𝔽" => ZMod 2

/-- Closes an equation in a module over `ZMod 2` that holds after cancelling
equal pairs. -/
local macro "char_two" : tactic =>
  `(tactic| ((rw [← sub_eq_zero]; abel_nf) <;>
    (simp only [zsmul_mod_two, nsmul_mod_two, smul_smul]; push_cast;
      simp [ofNat_mod_two, neg_mod_two])))

/-! ### The normalized cone -/

/-- The cone from the first vertex, zero on the simplices that begin with the first vertex. -/
def ncone (n : ℕ) : Ch n →ₗ[𝔽] Ch n :=
  onSimplices fun s => if s.2.toOrderHom 0 = 0 then 0 else ch (cone1 s.2)

theorem ncone_ch_of_eq {n p : ℕ} {f : ⦋p⦌ ⟶ ⦋n⦌} (h : f.toOrderHom 0 = 0) :
    ncone n (ch f) = 0 := by
  rw [ncone, onSimplices_ch]
  exact ite_eq_left h

theorem ncone_ch_of_ne {n p : ℕ} {f : ⦋p⦌ ⟶ ⦋n⦌} (h : f.toOrderHom 0 ≠ 0) :
    ncone n (ch f) = ch (cone1 f) := by
  rw [ncone, onSimplices_ch]
  exact ite_eq_right h

theorem comp_apply_zero {n p : ℕ} (f : ⦋p + 1⦌ ⟶ ⦋n⦌) (k : Fin (p + 1)) :
    (δ k.succ ≫ f).toOrderHom 0 = f.toOrderHom 0 := by
  rw [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  refine congrArg f.toOrderHom ?_
  simp [δ, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr (Fin.zero_le k))]

theorem comp_δ_zero_apply_zero {n p : ℕ} (f : ⦋p + 1⦌ ⟶ ⦋n⦌) :
    (δ 0 ≫ f).toOrderHom 0 = f.toOrderHom 1 := by
  rw [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  refine congrArg _ (Fin.ext ?_)
  rw [δ_zero_apply']
  simp

theorem injective_of_mono {n p : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌) [Mono f] : Function.Injective f.toOrderHom :=
  mono_iff_injective.1 inferInstance

theorem comp_δ_zero_ne {n p : ℕ} (f : ⦋p + 1⦌ ⟶ ⦋n⦌) [Mono f] :
    (δ 0 ≫ f).toOrderHom 0 ≠ 0 := by
  rw [comp_δ_zero_apply_zero]
  intro h
  have h1 : f.toOrderHom 0 = f.toOrderHom 1 :=
    le_antisymm (f.toOrderHom.monotone (Fin.zero_le _)) (h ▸ Fin.zero_le _)
  exact absurd (injective_of_mono f h1) (by simp)

theorem cone1_comp_δ_zero {n p : ℕ} (f : ⦋p + 1⦌ ⟶ ⦋n⦌) (h : f.toOrderHom 0 = 0) :
    cone1 (δ 0 ≫ f) = f := by
  ext i : 3
  induction i using Fin.cases with
  | zero => exact h.symm
  | succ i =>
    refine congrArg f.toOrderHom (Fin.ext ?_)
    rw [δ_zero_apply']
    rfl

/-- **The normalized cone contracts the injective simplices onto the first vertex.** -/
theorem bd_ncone {n p : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌) [Mono f] :
    bd n (ncone n (ch f)) = ch f + eps n (ch f) + ncone n (bd n (ch f)) := by
  by_cases h : f.toOrderHom 0 = 0
  · rw [ncone_ch_of_eq h, map_zero]
    cases p with
    | zero =>
      have e : f = vtx n := by
        ext i : 3
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
        exact h
      rw [eps_apply, aug_ch, ite_eq_left rfl, one_smul, bd_ch_zero, map_zero, add_zero, v0, e,
        add_self_mod_two]
    | succ p =>
      rw [bd_ch_succ, map_sum, Fin.sum_univ_succ, ncone_ch_of_ne (comp_δ_zero_ne f),
        cone1_comp_δ_zero f h, Finset.sum_eq_zero fun k _ => ncone_ch_of_eq
          ((comp_apply_zero f k).trans h), eps_apply, aug_ch, ite_eq_right (Nat.succ_ne_zero p),
        zero_smul, add_zero]
      exact (add_self_mod_two _).symm
  · have e : ncone n (bd n (ch f)) = cone n (bd n (ch f)) := by
      cases p with
      | zero => rw [bd_ch_zero, map_zero, map_zero]
      | succ p =>
        rw [bd_ch_succ, map_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [cone_ch]
        refine ncone_ch_of_ne ?_
        induction k using Fin.cases with
        | zero => exact comp_δ_zero_ne f
        | succ k => rwa [comp_apply_zero]
    rw [ncone_ch_of_ne h, e, ← cone_ch, bd_cone]

theorem mono_cone1 {n p : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌) [Mono f] (h : f.toOrderHom 0 ≠ 0) :
    Mono (cone1 f) := by
  have h0 : ∀ i, f.toOrderHom i ≠ 0 := fun i hi =>
    h (Fin.le_zero_iff.1 (hi ▸ f.toOrderHom.monotone (Fin.zero_le i)))
  refine mono_iff_injective.2 fun i j => ?_
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact fun _ => rfl
    | succ j => exact fun e => absurd e.symm (h0 j)
  | succ i =>
    induction j using Fin.cases with
    | zero => exact fun e => absurd e (h0 i)
    | succ j => exact fun e => congrArg Fin.succ (injective_of_mono f e)

theorem aug_ncone {n : ℕ} (x : Ch n) : aug n (ncone n x) = 0 := by
  suffices h : aug n ∘ₗ ncone n = 0 from LinearMap.congr_fun h x
  refine Ch.hom_ext fun p f => ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  by_cases h : f.toOrderHom 0 = 0
  · rw [ncone_ch_of_eq h, map_zero]
  · rw [ncone_ch_of_ne h, aug_ch, ite_eq_right (Nat.succ_ne_zero p)]

/-! ### The contraction of pairs -/

/-- The contraction of `PC n` from the normalized cone. -/
def nHc (n : ℕ) : PC n →ₗ[𝔽] PC n :=
  (ncone n).rTensor (Ch n) + TensorProduct.map (eps n) (ncone n)

theorem nHc_tmul {n : ℕ} (x y : Ch n) :
    nHc n (x ⊗ₜ y) = ncone n x ⊗ₜ y + eps n x ⊗ₜ ncone n y := rfl

/-- **Pairs of injective simplices**: the span of `f ⊗ g` for injective simplices `f`, `g` of
`Δ[n]` whose dimensions have the sum `d`. -/
def Nd (n d : ℕ) : Submodule 𝔽 (PC n) :=
  Submodule.span 𝔽 {z | ∃ (p q : ℕ) (f : ⦋p⦌ ⟶ ⦋n⦌) (g : ⦋q⦌ ⟶ ⦋n⦌),
    Mono f ∧ Mono g ∧ p + q = d ∧ z = ch f ⊗ₜ ch g}

theorem tmul_mem_Nd {n p q d : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌) (g : ⦋q⦌ ⟶ ⦋n⦌) [hf : Mono f] [hg : Mono g]
    (h : p + q = d) : ch f ⊗ₜ ch g ∈ Nd n d :=
  Submodule.subset_span ⟨p, q, f, g, hf, hg, h, rfl⟩

/-- Induction for the elements of `Nd n d`. -/
theorem Nd_le {n d : ℕ} {S : Submodule 𝔽 (PC n)}
    (h : ∀ (p q : ℕ) (f : ⦋p⦌ ⟶ ⦋n⦌) (g : ⦋q⦌ ⟶ ⦋n⦌) [Mono f] [Mono g], p + q = d →
      ch f ⊗ₜ ch g ∈ S) : Nd n d ≤ S :=
  Submodule.span_le.2 fun _ ⟨p, q, f, g, hf, hg, hd, hz⟩ => hz ▸ @h p q f g hf hg hd

theorem map_mem_Nd {n d : ℕ} {N : Type*} [AddCommMonoid N] [Module 𝔽 N] (φ : PC n →ₗ[𝔽] N)
    {S : Submodule 𝔽 N} (h : ∀ (p q : ℕ) (f : ⦋p⦌ ⟶ ⦋n⦌) (g : ⦋q⦌ ⟶ ⦋n⦌) [Mono f] [Mono g],
      p + q = d → φ (ch f ⊗ₜ ch g) ∈ S) {z : PC n} (hz : z ∈ Nd n d) : φ z ∈ S :=
  Nd_le (S := S.comap φ) h hz

/-- Two linear maps that agree on the pairs `f ⊗ g` of `Nd n d` agree on `Nd n d`. -/
theorem eq_on_Nd {n d : ℕ} {N : Type*} [AddCommMonoid N] [Module 𝔽 N] (φ ψ : PC n →ₗ[𝔽] N)
    (h : ∀ (p q : ℕ) (f : ⦋p⦌ ⟶ ⦋n⦌) (g : ⦋q⦌ ⟶ ⦋n⦌) [Mono f] [Mono g], p + q = d →
      φ (ch f ⊗ₜ ch g) = ψ (ch f ⊗ₜ ch g)) {z : PC n} (hz : z ∈ Nd n d) : φ z = ψ z :=
  Nd_le (S := LinearMap.eqLocus φ ψ) h hz

/-- **The normalized contraction**: `D H + H D` is the identity up to the vertex pair, on the
pairs of injective simplices. -/
theorem D_nHc {n d : ℕ} {z : PC n} (hz : z ∈ Nd n d) :
    D n (nHc n z) = z + aug2 n z • (v0 n ⊗ₜ v0 n) + nHc n (D n z) := by
  refine eq_on_Nd (D n ∘ₗ nHc n)
    (LinearMap.id + (aug2 n).smulRight (v0 n ⊗ₜ v0 n) + nHc n ∘ₗ D n) ?_ hz
  intro p q f g _ _ _
  have e : (aug n (ch f) * aug n (ch g)) • (v0 n ⊗ₜ[𝔽] v0 n) =
      eps n (ch f) ⊗ₜ eps n (ch g) := by
    rw [eps_apply, eps_apply, smul_tmul_smul]
  have hx := bd_ncone f
  have hy := bd_ncone g
  have h1 := bd_eps (ch f)
  have h2 := eps_bd (ch f)
  generalize ch f = x at *
  generalize ch g = y at *
  simp only [LinearMap.comp_apply, nHc_tmul, map_add, D_tmul, LinearMap.add_apply,
    LinearMap.id_apply, LinearMap.smulRight_apply, aug2_tmul, hx, hy, h1, h2,
    zero_tmul, add_tmul, tmul_add]
  rw [e]
  char_two

theorem aug2_nHc {n : ℕ} (z : PC n) : aug2 n (nHc n z) = 0 := by
  suffices e : aug2 n ∘ₗ nHc n = 0 from LinearMap.congr_fun e z
  exact TensorProduct.ext' fun x y => by
    rw [LinearMap.comp_apply, nHc_tmul, map_add, aug2_tmul, aug2_tmul, aug_ncone, aug_ncone,
      zero_mul, mul_zero, add_zero, LinearMap.zero_apply]

theorem nHc_mem {n d : ℕ} {z : PC n} (hz : z ∈ Nd n d) : nHc n z ∈ Nd n (d + 1) := by
  refine map_mem_Nd (nHc n) (fun p q f g _ _ h => ?_) hz
  rw [nHc_tmul]
  refine add_mem ?_ ?_
  · by_cases h0 : f.toOrderHom 0 = 0
    · rw [ncone_ch_of_eq h0, zero_tmul]
      exact zero_mem _
    · have := mono_cone1 f h0
      rw [ncone_ch_of_ne h0]
      exact tmul_mem_Nd _ _ (by omega)
  · rw [eps_apply, aug_ch]
    split_ifs with hp
    · by_cases h0 : g.toOrderHom 0 = 0
      · rw [ncone_ch_of_eq h0, tmul_zero]
        exact zero_mem _
      · have := mono_cone1 g h0
        have hv : Mono (vtx n) :=
          mono_iff_injective.2 fun i j _ => Subsingleton.elim (α := Fin 1) i j
        rw [ncone_ch_of_ne h0, one_smul]
        exact tmul_mem_Nd _ _ (by omega)
    · rw [zero_smul, zero_tmul]
      exact zero_mem _

theorem T_mem {n d : ℕ} {z : PC n} (hz : z ∈ Nd n d) : T n z ∈ Nd n d :=
  map_mem_Nd (T n) (fun p q f g _ _ h => tmul_mem_Nd g f (by omega)) hz

theorem sym_mem {n d : ℕ} {z : PC n} (hz : z ∈ Nd n d) : sym z ∈ Nd n d :=
  add_mem hz (T_mem hz)

theorem fs_mem {n d : ℕ} {z : PC n} (hz : z ∈ Nd n d) : fs n z ∈ Nd (n + 1) d := by
  rw [fs_apply]
  refine sum_mem fun j _ => map_mem_Nd (P (δ j)) (fun p q f g _ _ h => ?_) hz
  rw [P_tmul, push_ch, push_ch]
  exact tmul_mem_Nd _ _ h

theorem mono_front {n a : ℕ} (h : a ≤ n) : Mono (front n a) :=
  mono_iff_injective.2 fun (i j : Fin (a + 1)) e => by
    have := congrArg Fin.val e
    rw [front_apply, front_apply] at this
    exact Fin.ext (by omega)

theorem mono_back {n b : ℕ} (h : b ≤ n) : Mono (back n b) :=
  mono_iff_injective.2 fun (i j : Fin (b + 1)) e => by
    have := congrArg Fin.val e
    rw [back_apply, back_apply] at this
    exact Fin.ext (by omega)

theorem AW_mem (n : ℕ) : AW n ∈ Nd n n := by
  rw [AW_eq_sum]
  refine sum_mem fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  have := mono_front (n := n) (a := x.1) (by omega)
  have := mono_back (n := n) (b := x.2) (by omega)
  exact tmul_mem_Nd _ _ hx

/-! ### The normalized system -/

/-- **The normalized higher diagonals.** -/
def ndiag : ℕ → (n : ℕ) → PC n
  | 0, n => AW n
  | i + 1, 0 => nHc 0 (sym (ndiag i 0))
  | i + 1, n + 1 => nHc (n + 1) (sym (ndiag i (n + 1)) + fs n (ndiag (i + 1) n))

theorem ndiag_zero (n : ℕ) : ndiag 0 n = AW n := by simp [ndiag]

theorem ndiag_succ (i n : ℕ) :
    ndiag (i + 1) n = nHc n (sym (ndiag i n) + prevFace ndiag (i + 1) n) := by
  cases n <;> simp [ndiag, prevFace]

theorem prevFace_mem {x : ℕ → (n : ℕ) → PC n} {i n : ℕ} (h : ∀ m, m < n → x i m ∈ Nd m (m + i))
    {d : ℕ} (hd : n + i = d + 1) : prevFace x i n ∈ Nd n d := by
  cases n with
  | zero => exact zero_mem _
  | succ m =>
    obtain rfl : m + i = d := by omega
    exact fs_mem (h m (Nat.lt_succ_self m))

/-- `ndiag i n` is a sum of pairs of injective simplices of total dimension `n + i`. -/
theorem ndiag_mem (i n : ℕ) : ndiag i n ∈ Nd n (n + i) := by
  induction i generalizing n with
  | zero => rw [ndiag_zero]; exact AW_mem n
  | succ i ihi =>
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      rw [ndiag_succ]
      exact nHc_mem (add_mem (sym_mem (ihi n)) (prevFace_mem ihn rfl))

theorem aug2_ndiag_succ (i n : ℕ) : aug2 n (ndiag (i + 1) n) = 0 := by
  rw [ndiag_succ, aug2_nHc]

/-- If `D y = 0` and `y` has augmentation zero, then `D (H y) = y`, for `y ∈ Nd n d`. -/
theorem D_nHc_of {n d : ℕ} {y : PC n} (hy : y ∈ Nd n d) (hD : D n y = 0) (ha : aug2 n y = 0) :
    D n (nHc n y) = y := by
  rw [D_nHc hy, hD, ha, map_zero, zero_smul, add_zero, add_zero]

/-- **The defining relation of higher diagonals** for `ndiag`. -/
theorem D_ndiag (i n : ℕ) : D n (ndiag i n) = prevSym ndiag i n + prevFace ndiag i n := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => simp [ndiag, D_AW_zero, prevSym, prevFace]
    | succ n => simp [ndiag, D_AW_succ, prevSym, prevFace]
  | succ i ihi =>
    have hm : ∀ n, sym (ndiag i n) + prevFace ndiag (i + 1) n ∈ Nd n (n + i) := fun n =>
      add_mem (sym_mem (ndiag_mem i n)) (prevFace_mem (fun m _ => ndiag_mem _ m) rfl)
    have ha : ∀ n, aug2 n (sym (ndiag i n) + prevFace ndiag (i + 1) n) = 0 := fun n => by
      rw [map_add, aug2_sym, aug2_prevFace _ _ _ (aug2_ndiag_succ i), add_zero]
    induction n with
    | zero =>
      have hD : D 0 (sym (ndiag i 0) + prevFace ndiag (i + 1) 0) = 0 := by
        rw [map_add, D_sym, ihi, sym_add, sym_prevSym]
        simp [prevFace, sym]
      rw [ndiag_succ, D_nHc_of (hm 0) hD (ha 0)]
      simp [prevSym, prevFace]
    | succ m ihn =>
      have hD : D (m + 1) (sym (ndiag i (m + 1)) + prevFace ndiag (i + 1) (m + 1)) = 0 := by
        rw [map_add, D_sym, ihi, sym_add, sym_prevSym, zero_add]
        simp only [prevFace]
        rw [D_fs, ihn, map_add, fs_prevFace, add_zero, prevSym, fs_sym]
        exact add_self_mod_two (sym (fs m (ndiag i m)))
      rw [ndiag_succ, D_nHc_of (hm _) hD (ha (m + 1))]
      rfl

/-- **`ndiag` is a system of higher diagonals.** -/
theorem isHigherDiagonals_ndiag : IsHigherDiagonals ndiag :=
  ⟨ndiag_zero, D_ndiag, aug2_ndiag_succ⟩

/-! ### The top terms -/

theorem le_of_mono {n p : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌) [Mono f] : p ≤ n :=
  len_le_of_mono f

/-- **`ndiag i n = 0` for `i > n`.** -/
theorem ndiag_eq_zero {i n : ℕ} (h : n < i) : ndiag i n = 0 :=
  eq_on_Nd LinearMap.id 0 (fun p q f g _ _ e => by
    have := le_of_mono f
    have := le_of_mono g
    omega) (ndiag_mem i n)

/-- The coefficient of a simplex in a chain. -/
def cf {n p : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌) : Ch n →ₗ[𝔽] 𝔽 := Finsupp.lapply ⟨p, f⟩

theorem cf_self {n p : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌) : cf f (ch f) = 1 := Finsupp.single_eq_same

theorem cf_ne {n p : ℕ} {f g : ⦋p⦌ ⟶ ⦋n⦌} (h : g ≠ f) : cf f (ch g) = 0 :=
  Finsupp.single_eq_of_ne fun e => h (eq_of_heq (Sigma.mk.inj_iff.1 e).2).symm

theorem cf_dim {n p q : ℕ} {f : ⦋p⦌ ⟶ ⦋n⦌} {g : ⦋q⦌ ⟶ ⦋n⦌} (h : q ≠ p) : cf f (ch g) = 0 :=
  Finsupp.single_eq_of_ne fun e => h (Sigma.mk.inj_iff.1 e).1.symm

/-- The coefficient of `f ⊗ g`. -/
def cf2 {n p q : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌) (g : ⦋q⦌ ⟶ ⦋n⦌) : PC n →ₗ[𝔽] 𝔽 :=
  TensorProduct.lift ((LinearMap.mul 𝔽 𝔽).compl₁₂ (cf f) (cf g))

theorem cf2_tmul {n p q : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌) (g : ⦋q⦌ ⟶ ⦋n⦌) (x y : Ch n) :
    cf2 f g (x ⊗ₜ y) = cf f x * cf g y := rfl

theorem cf2_T {n p q : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌) (g : ⦋q⦌ ⟶ ⦋n⦌) (z : PC n) :
    cf2 f g (T n z) = cf2 g f z := by
  suffices e : cf2 f g ∘ₗ T n = cf2 g f from LinearMap.congr_fun e z
  exact TensorProduct.ext' fun x y => by
    rw [LinearMap.comp_apply, T_tmul, cf2_tmul, cf2_tmul, mul_comm]

theorem cf_id_ncone {m : ℕ} (x : Ch (m + 1)) :
    cf (𝟙 ⦋m + 1⦌) (ncone (m + 1) x) = cf (δ 0) x := by
  suffices e : cf (𝟙 ⦋m + 1⦌) ∘ₗ ncone (m + 1) = cf (δ 0) from LinearMap.congr_fun e x
  refine Ch.hom_ext fun p f => ?_
  rw [LinearMap.comp_apply]
  have hδ : (δ (0 : Fin (m + 2))).toOrderHom 0 ≠ 0 := fun h => by
    have := congrArg Fin.val h
    rw [δ_zero_apply'] at this
    simp at this
  by_cases hp : p = m
  · subst hp
    by_cases h : f.toOrderHom 0 = 0
    · rw [ncone_ch_of_eq h, map_zero, cf_ne fun e => hδ (by rwa [← e])]
    · rw [ncone_ch_of_ne h]
      by_cases hf : f = δ 0
      · subst hf
        have e : cone1 (δ (0 : Fin (p + 2))) = 𝟙 _ := by
          have := cone1_comp_δ_zero (𝟙 ⦋p + 1⦌) rfl
          rwa [Category.comp_id] at this
        rw [e, cf_self, cf_self]
      · rw [cf_ne hf, cf_ne fun e => hf ?_]
        rw [← δ_zero_cone1 f, e, Category.comp_id]
  · rw [cf_dim hp]
    by_cases h : f.toOrderHom 0 = 0
    · rw [ncone_ch_of_eq h, map_zero]
    · rw [ncone_ch_of_ne h, cf_dim (by omega)]

theorem cf2_id_nHc {m : ℕ} (z : PC (m + 1)) :
    cf2 (𝟙 ⦋m + 1⦌) (𝟙 ⦋m + 1⦌) (nHc (m + 1) z) = cf2 (δ 0) (𝟙 ⦋m + 1⦌) z := by
  suffices e : cf2 (𝟙 ⦋m + 1⦌) (𝟙 ⦋m + 1⦌) ∘ₗ nHc (m + 1) = cf2 (δ 0) (𝟙 ⦋m + 1⦌) from
    LinearMap.congr_fun e z
  refine TensorProduct.ext' fun x y => ?_
  rw [LinearMap.comp_apply, nHc_tmul, map_add, cf2_tmul, cf2_tmul, cf2_tmul, cf_id_ncone,
    eps_apply, map_smul, v0, cf_dim (Nat.succ_ne_zero m).symm, smul_zero, zero_mul, add_zero]

theorem cf_δ_bd_id (m : ℕ) : cf (δ (0 : Fin (m + 2))) (bd (m + 1) (ch (𝟙 ⦋m + 1⦌))) = 1 := by
  rw [bd_ch_succ, map_sum, Finset.sum_eq_single 0]
  · rw [Category.comp_id, cf_self]
  · intro k _ hk
    rw [Category.comp_id]
    exact cf_ne fun e => hk (δ_injective e)
  · exact fun h => absurd (Finset.mem_univ _) h

theorem cf2_δ_D {m : ℕ} {z : PC (m + 1)} (hz : z ∈ Nd (m + 1) (m + 1 + m)) :
    cf2 (δ 0) (δ 0) (D (m + 1) z) =
      cf2 (δ 0) (𝟙 ⦋m + 1⦌) z + cf2 (𝟙 ⦋m + 1⦌) (δ 0) z := by
  refine eq_on_Nd (cf2 (δ 0) (δ 0) ∘ₗ D (m + 1))
    (cf2 (δ 0) (𝟙 ⦋m + 1⦌) + cf2 (𝟙 ⦋m + 1⦌) (δ 0)) (fun p q f g _ _ h => ?_) hz
  have hp := le_of_mono f
  have hq := le_of_mono g
  rw [LinearMap.comp_apply, D_tmul, map_add, LinearMap.add_apply]
  simp only [cf2_tmul]
  rcases (show p = m ∧ q = m + 1 ∨ p = m + 1 ∧ q = m by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [eq_id_of_mono g, cf_dim (g := 𝟙 ⦋p + 1⦌) (by omega), cf_δ_bd_id, cf_self, mul_zero,
      cf_dim (f := 𝟙 ⦋p + 1⦌) (g := f) (by omega), zero_mul, zero_add, add_zero]
  · rw [eq_id_of_mono f, cf_dim (g := 𝟙 ⦋q + 1⦌) (by omega), cf_δ_bd_id, cf_self, zero_mul,
      zero_mul, add_zero, zero_add]

/-- **`ndiag n n` is the square of the top simplex.** -/
theorem ndiag_self (n : ℕ) : ndiag n n = ch (𝟙 ⦋n⦌) ⊗ₜ ch (𝟙 ⦋n⦌) := by
  have key : ∀ n, ndiag n n =
      cf2 (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) (ndiag n n) • (ch (𝟙 ⦋n⦌) ⊗ₜ ch (𝟙 ⦋n⦌)) := fun n =>
    eq_on_Nd LinearMap.id ((cf2 (𝟙 ⦋n⦌) (𝟙 ⦋n⦌)).smulRight (ch (𝟙 ⦋n⦌) ⊗ₜ ch (𝟙 ⦋n⦌)))
      (fun p q f g _ _ h => by
        have hp := le_of_mono f
        have hq := le_of_mono g
        obtain rfl : p = n := by omega
        obtain rfl : q = p := by omega
        rw [eq_id_of_mono f, eq_id_of_mono g, LinearMap.smulRight_apply, cf2_tmul, cf_self,
          one_mul, one_smul]
        rfl) (ndiag_mem n n)
  induction n with
  | zero => rw [ndiag_zero, AW, v0, vtx_zero]
  | succ m ih =>
    rw [key]
    have h1 : ndiag (m + 1) (m + 1) = nHc (m + 1) (sym (ndiag m (m + 1))) := by
      rw [ndiag_succ, prevFace, ndiag_eq_zero (Nat.lt_succ_self m), map_zero, add_zero]
    have h2 := congrArg (cf2 (δ 0) (δ 0)) (D_ndiag m (m + 1))
    rw [cf2_δ_D (ndiag_mem m (m + 1)), map_add, prevFace, ih] at h2
    have h3 : cf2 (δ 0) (δ 0) (prevSym ndiag m (m + 1)) = 0 := by
      cases m with
      | zero => exact map_zero _
      | succ m => rw [prevSym, sym, map_add, cf2_T, add_self_mod_two]
    have h4 : cf2 (δ 0) (δ 0) (fs m (ch (𝟙 ⦋m⦌) ⊗ₜ ch (𝟙 ⦋m⦌))) = 1 := by
      rw [fs_apply, map_sum, Finset.sum_eq_single 0]
      · rw [P_tmul, push_ch, Category.id_comp, cf2_tmul, cf_self, one_mul]
      · intro k _ hk
        rw [P_tmul, push_ch, Category.id_comp, cf2_tmul, cf_ne fun e => hk (δ_injective e),
          zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [h3, h4, zero_add] at h2
    rw [h1, cf2_id_nHc, sym, map_add, cf2_T, h2, one_smul]

/-! ### Products of homogeneous cochains -/

variable {K : SSet} {a b : Cochains K}

/-- The value of a pair of cochains of degrees `p`, `q` on `Nd n d` vanishes if `p > n`, `q > n` or
`p + q ≠ d`. -/
theorem pr_eq_zero_of_mem_Nd {p q n d : ℕ} (ha : ∀ m ≠ p, a m = 0) (hb : ∀ m ≠ q, b m = 0)
    (σ : K _⦋n⦌) {z : PC n} (hz : z ∈ Nd n d) (h : p + q ≠ d ∨ n < p ∨ n < q) :
    pr σ a b z = 0 := by
  refine eq_on_Nd (pr σ a b) 0 (fun p' q' f g _ _ e => ?_) hz
  have hp := le_of_mono f
  have hq := le_of_mono g
  rw [pr_tmul, ev_ch, ev_ch, LinearMap.zero_apply]
  by_cases h' : p' = p
  · rw [hb q' (by omega), Pi.zero_apply, mul_zero]
  · rw [ha p' h', Pi.zero_apply, zero_mul]

/-- The `∪ᵢ`-product of cochains of degrees `p` and `q` vanishes in the degrees `n` with
`n + i ≠ p + q`. -/
theorem cupWith_ndiag_degree {p q i n : ℕ} (ha : ∀ m ≠ p, a m = 0) (hb : ∀ m ≠ q, b m = 0)
    (h : p + q ≠ n + i) : cupWith ndiag i a b n = 0 :=
  funext fun σ => pr_eq_zero_of_mem_Nd ha hb σ (ndiag_mem i n) (Or.inl h)

/-- **`a ∪ᵢ b = 0` for `i` greater than the degree of `a` or of `b`.** -/
theorem cupWith_ndiag_eq_zero {p q i : ℕ} (ha : ∀ m ≠ p, a m = 0) (hb : ∀ m ≠ q, b m = 0)
    (h : p < i ∨ q < i) : cupWith ndiag i a b = 0 := by
  funext n
  by_cases e : p + q = n + i
  · exact funext fun σ => pr_eq_zero_of_mem_Nd ha hb σ (ndiag_mem i n) (Or.inr (by omega))
  · exact cupWith_ndiag_degree ha hb e

/-- **`a ∪ₚ a = a` for a cochain of degree `p`.** -/
theorem cupWith_ndiag_self {p : ℕ} (ha : ∀ m ≠ p, a m = 0) : cupWith ndiag p a a = a := by
  funext n
  by_cases h : n = p
  · subst h
    funext σ
    rw [cupWith, ndiag_self, pr_tmul, ev_ch, op_id, K.map_id]
    have key : ∀ x : 𝔽, x * x = x := by decide
    exact key _
  · rw [cupWith_ndiag_degree ha ha (by omega), ha n h]

end TopComb.Steenrod
