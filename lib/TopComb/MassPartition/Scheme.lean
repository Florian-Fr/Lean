module

public import TopComb.MassPartition.Reductions
public import TopComb.Basic.AverageGroup
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# The configuration space / test map scheme for `k` hyperplanes

The hyperoctahedral group `W_k = (ℤ/2)^k ⋊ 𝔖_k` (`Wk k`, a semidirect product) acts on the
product configuration space `Y_{d,k} = (S^d)^k` of `k`-tuples of oriented hyperplanes
(`wkAct`: `(β ⋊ σ) · x = ((-1)^{βᵢ} x_{σ⁻¹ i})ᵢ`) and on `j` copies of `ℝ^{(ℤ/2)^k}` by permuting
the labels of the orthants (`tgtAct`: `(β ⋊ σ) · α = (βᵢ + α_{σ⁻¹ i})ᵢ`); `U_k^{⊕j}` is the
subspace of vectors whose `j` blocks have coordinate sum zero. This is the setting of Section 2 of
P. V. M. Blagojević, F. Frick, A. Haase, G. M. Ziegler, *Topology of the Grünbaum–Hadwiger–Ramos
hyperplane mass partition problem* (arXiv:1502.02975).

* `IsWkMapOn S F`: `F` is continuous on the invariant set `S ⊆ Y_{d,k}`, takes values in
  `U_k^{⊕j}` there and is `W_k`-equivariant; `IsWkMapOn.of_generators`: equivariance for the
  antipodes on single factors and for the permutations suffices.
* `forall_exists_zero_iff_not_exists_sphere`: "every `W_k`-map `S → V` has a zero" is "there is no
  `W_k`-map `S → S(V)`", for every subspace `V` (radial projection), where `S(V)` is the unit
  sphere of the standard inner product.
* `testMap μ`: the test map `x ↦ (μ_l(O_β(x)) − μ_l(ℝ^d)/2^k)_{l, β}` of `j` masses
  (`isWkMapOn_testMap`); its zeros are common equipartitions
  (`exists_isEquipartitionK_of_testMap_eq_zero`, `exists_testMap_eq_zero_of_isEquipartitionK`);
  for masses that are not all zero they lie in the free part `Z_{d,k} = freeConfig d k`
  (`mem_freeConfig_of_testMap_eq_zero`).
* `massEquipartPropK_of_forall_exists_zero`: if every `W_k`-map on `S ⊆ Y_{d,k}` has a zero in
  `S`, then `Δ(j, k) ≤ d` (Proposition 2.1 of arXiv:1502.02975, for `S = Y_{d,k}` and
  `S = Z_{d,k}`).
* `exists_equivariant_extension_wk`: equivariant extension from a closed invariant subset of
  `Y_{d,k}` into an invariant subspace (`exists_equivariant_extension_group` for `W_k`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace TopComb.MassPartition

open TopComb.Products

variable {d k j : ℕ}

/-! ### The group `W_k` -/

/-- `𝔖_k` acts on `(ℤ/2)^k` by `σ • β = β ∘ σ⁻¹`. -/
def permAut (k : ℕ) : Equiv.Perm (Fin k) →* MulAut (Multiplicative (Fin k → ZMod 2)) where
  toFun σ :=
    { toFun := fun β => Multiplicative.ofAdd (Multiplicative.toAdd β ∘ σ.symm)
      invFun := fun β => Multiplicative.ofAdd (Multiplicative.toAdd β ∘ σ)
      left_inv := fun β => by
        apply Multiplicative.toAdd.injective
        funext i; simp
      right_inv := fun β => by
        apply Multiplicative.toAdd.injective
        funext i; simp
      map_mul' := fun β γ => rfl }
  map_one' := rfl
  map_mul' := fun σ τ => rfl

@[simp] theorem toAdd_permAut (σ : Equiv.Perm (Fin k)) (β : Multiplicative (Fin k → ZMod 2)) :
    Multiplicative.toAdd (permAut k σ β) = Multiplicative.toAdd β ∘ σ.symm := rfl

/-- The hyperoctahedral group `W_k = (ℤ/2)^k ⋊ 𝔖_k` of signed permutations. -/
abbrev Wk (k : ℕ) := Multiplicative (Fin k → ZMod 2) ⋊[permAut k] Equiv.Perm (Fin k)

instance (k : ℕ) : Fintype (Wk k) := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

/-- The antipode on the factor `i`. -/
def Wk.flip (i : Fin k) : Wk k := ⟨Multiplicative.ofAdd (Pi.single i 1), 1⟩

/-- The permutation `σ` of the factors. -/
def Wk.perm (σ : Equiv.Perm (Fin k)) : Wk k := ⟨1, σ⟩

@[simp] theorem perm_one_symm_apply (i : Fin k) : (1 : Equiv.Perm (Fin k)).symm i = i := rfl

/-- `v` or `-v` according to `b ∈ ℤ/2`. -/
def signFlip {α : Type*} [Neg α] (b : ZMod 2) (v : α) : α := if b = 0 then v else -v

theorem zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  have : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  exact this b

@[simp] theorem signFlip_zero {α : Type*} [Neg α] (v : α) : signFlip 0 v = v := by
  simp [signFlip]

@[simp] theorem signFlip_one {α : Type*} [Neg α] (v : α) : signFlip 1 v = -v := by
  simp [signFlip]

theorem signFlip_add {α : Type*} [InvolutiveNeg α] (a b : ZMod 2) (v : α) :
    signFlip (a + b) v = signFlip a (signFlip b v) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 from rfl]

theorem signFlip_neg {α : Type*} [InvolutiveNeg α] (b : ZMod 2) (v : α) :
    signFlip b (-v) = -signFlip b v := by
  rcases zmod2_cases b with rfl | rfl <;> simp

/-- `W_k` acting on `k`-tuples: `(β ⋊ σ) · x = ((-1)^{βᵢ} x_{σ⁻¹ i})ᵢ`. -/
def wkAct {α : Type*} [Neg α] (g : Wk k) (x : Fin k → α) : Fin k → α :=
  fun i => signFlip (Multiplicative.toAdd g.left i) (x (g.right.symm i))

theorem isGroupAct_wkAct {α : Type*} [InvolutiveNeg α] :
    IsGroupAct (wkAct (k := k) (α := α)) where
  one x := by funext i; simp [wkAct, perm_one_symm_apply]
  mul g h x := by
    funext i
    simp only [wkAct, SemidirectProduct.mul_left, SemidirectProduct.mul_right, toAdd_mul,
      Pi.add_apply, signFlip_add]
    rfl

theorem continuous_wkAct {α : Type*} [TopologicalSpace α] [Neg α] [ContinuousNeg α] (g : Wk k) :
    Continuous (wkAct (α := α) g) := by
  refine continuous_pi fun i => ?_
  simp only [wkAct, signFlip]
  split_ifs
  · exact continuous_apply _
  · exact (continuous_apply _).neg

theorem wkAct_flip {α : Type*} [Neg α] (i : Fin k) (x : Fin k → α) :
    wkAct (Wk.flip i) x = update x i (-x i) := by
  funext i'
  rcases eq_or_ne i' i with rfl | h
  · simp [wkAct, Wk.flip, perm_one_symm_apply]
  · simp [wkAct, Wk.flip, Pi.single_eq_of_ne h, update_of_ne h, perm_one_symm_apply]

theorem wkAct_perm {α : Type*} [Neg α] (σ : Equiv.Perm (Fin k)) (x : Fin k → α) :
    wkAct (Wk.perm σ) x = x ∘ σ.symm := by
  funext i
  simp [wkAct, Wk.perm]

/-! ### The target `U_k^{⊕j}` -/

/-- `j` copies of `ℝ^{(ℤ/2)^k}`; `U_k^{⊕j}` is the subspace of vectors whose blocks have
coordinate sum zero. -/
abbrev WkTarget (j k : ℕ) := Fin j → (Fin k → ZMod 2) → ℝ

/-- `W_k` acting on `ℝ^{(ℤ/2)^k}` blockwise by permuting the labels:
`(g · v)_α = v_{g⁻¹ α}` with `(β ⋊ σ) · α = β + α ∘ σ⁻¹`. -/
def tgtAct (g : Wk k) : WkTarget j k →ₗ[ℝ] WkTarget j k where
  toFun v l α := v l ((α + Multiplicative.toAdd g.left) ∘ g.right)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tgtAct_apply (g : Wk k) (v : WkTarget j k) (l : Fin j) (α : Fin k → ZMod 2) :
    tgtAct g v l α = v l ((α + Multiplicative.toAdd g.left) ∘ g.right) := rfl

theorem isLinearGroupAct_tgtAct : IsLinearGroupAct (tgtAct (j := j) (k := k)) where
  one v := by
    funext l α
    simp [tgtAct_apply]
  mul g h v := by
    funext l α
    simp only [tgtAct_apply, SemidirectProduct.mul_left, SemidirectProduct.mul_right, toAdd_mul]
    congr 1
    funext i
    simp [add_assoc]

theorem tgtAct_flip (i : Fin k) (v : WkTarget j k) (l : Fin j) (α : Fin k → ZMod 2) :
    tgtAct (Wk.flip i) v l α = v l (α + Pi.single i 1) := by
  simp [tgtAct_apply, Wk.flip]

theorem tgtAct_perm (σ : Equiv.Perm (Fin k)) (v : WkTarget j k) (l : Fin j)
    (α : Fin k → ZMod 2) : tgtAct (Wk.perm σ) v l α = v l (α ∘ σ) := by
  simp [tgtAct_apply, Wk.perm]

/-- The bijection `α ↦ (α + β) ∘ σ` of the labels. -/
theorem bijective_label (β : Fin k → ZMod 2) (σ : Equiv.Perm (Fin k)) :
    Bijective fun α : Fin k → ZMod 2 => (α + β) ∘ σ := by
  refine Finite.injective_iff_bijective.mp fun α α' h => ?_
  funext i
  have := congrFun h (σ.symm i)
  simpa using this

theorem sum_tgtAct (g : Wk k) (v : WkTarget j k) (l : Fin j) :
    ∑ α, tgtAct g v l α = ∑ α, v l α :=
  Fintype.sum_bijective _ (bijective_label _ _) _ _ fun _ => rfl

/-! ### `W_k`-maps -/

/-- A `W_k`-map on `S ⊆ Y_{d,k} = (S^d)^k` with values in `U_k^{⊕j}`: continuous on `S`, with
coordinate sum zero in each block, and equivariant. -/
structure IsWkMapOn (S : Set (Fin k → Examples.Sphere d)) (F : (Fin k → Examples.Sphere d) →
    WkTarget j k) : Prop where
  continuousOn : ContinuousOn F S
  sum_eq_zero : ∀ x ∈ S, ∀ l, ∑ β, F x l β = 0
  equivariant : ∀ g, ∀ x ∈ S, F (wkAct g x) = tgtAct g (F x)

/-- The pair `⟨β, 1⟩` for a sum `β + γ` is the product of the pairs. -/
theorem Wk.mk_add (β γ : Fin k → ZMod 2) :
    (⟨Multiplicative.ofAdd (β + γ), 1⟩ : Wk k) = ⟨Multiplicative.ofAdd β, 1⟩ *
      ⟨Multiplicative.ofAdd γ, 1⟩ := by
  ext <;> simp

theorem Wk.eq_mk_mul_perm (g : Wk k) : g = ⟨g.left, 1⟩ * Wk.perm g.right := by
  ext <;> simp [Wk.perm]

/-- **Equivariance on generators suffices**: for an invariant set `S`, a map that commutes with
the antipodes on single factors and with permutations of the factors is equivariant. -/
theorem IsWkMapOn.of_generators {S : Set (Fin k → Examples.Sphere d)}
    (hS : ∀ g, MapsTo (wkAct g) S S) {F : (Fin k → Examples.Sphere d) → WkTarget j k}
    (hc : ContinuousOn F S) (hsum : ∀ x ∈ S, ∀ l, ∑ β, F x l β = 0)
    (hneg : ∀ x ∈ S, ∀ i l β, F (update x i (-x i)) l β = F x l (β + Pi.single i 1))
    (hperm : ∀ x ∈ S, ∀ (σ : Equiv.Perm (Fin k)) l β, F (x ∘ σ) l β = F x l (β ∘ σ.symm)) :
    IsWkMapOn S F := by
  let P : Wk k → Prop := fun g => ∀ x ∈ S, F (wkAct g x) = tgtAct g (F x)
  have hmul : ∀ g h, P g → P h → P (g * h) := fun g h hg hh x hx => by
    rw [isGroupAct_wkAct.mul, hg _ (hS h hx), hh x hx, isLinearGroupAct_tgtAct.mul]
  have hone : P 1 := fun x _ => by rw [isGroupAct_wkAct.one, isLinearGroupAct_tgtAct.one]
  have hflip : ∀ i, P (Wk.flip i) := fun i x hx => by
    funext l β
    rw [wkAct_flip, tgtAct_flip, hneg x hx]
  have hperm' : ∀ σ, P (Wk.perm σ) := fun σ x hx => by
    funext l β
    rw [wkAct_perm, tgtAct_perm, hperm x hx]
    simp
  have hsingle : ∀ (i : Fin k) (b : ZMod 2),
      P ⟨Multiplicative.ofAdd (Pi.single i b), 1⟩ := fun i b => by
    rcases zmod2_cases b with rfl | rfl
    · simpa using hone
    · exact hflip i
  have hleft : ∀ β : Fin k → ZMod 2, P ⟨Multiplicative.ofAdd β, 1⟩ := by
    intro β
    have key : ∀ T : Finset (Fin k),
        P ⟨Multiplicative.ofAdd (∑ i ∈ T, Pi.single i (β i)), 1⟩ := by
      intro T
      induction T using Finset.induction_on with
      | empty => simpa using hone
      | insert a T ha ih =>
        rw [Finset.sum_insert ha, Wk.mk_add]
        exact hmul _ _ (hsingle a (β a)) ih
    simpa [Finset.univ_sum_single] using key Finset.univ
  refine ⟨hc, hsum, fun g => ?_⟩
  rw [Wk.eq_mk_mul_perm g]
  exact hmul _ _ (hleft _) (hperm' _)

theorem IsWkMapOn.mono {S T : Set (Fin k → Examples.Sphere d)}
    {F : (Fin k → Examples.Sphere d) → WkTarget j k} (hF : IsWkMapOn T F) (hST : S ⊆ T) :
    IsWkMapOn S F :=
  ⟨hF.continuousOn.mono hST, fun x hx => hF.sum_eq_zero x (hST hx),
    fun g x hx => hF.equivariant g x (hST hx)⟩

/-- If every `W_k`-map on `S` has a zero in `S`, so does every `W_k`-map on a larger set. -/
theorem forall_exists_zero_of_subset {S T : Set (Fin k → Examples.Sphere d)} (hST : S ⊆ T)
    (h : ∀ F : (Fin k → Examples.Sphere d) → WkTarget j k, IsWkMapOn S F → ∃ x ∈ S, F x = 0) :
    ∀ F : (Fin k → Examples.Sphere d) → WkTarget j k, IsWkMapOn T F → ∃ x ∈ T, F x = 0 :=
  fun F hF => let ⟨x, hx, h0⟩ := h F (hF.mono hST); ⟨x, hST hx, h0⟩

/-! ### Maps into the unit sphere -/

/-- The squared Euclidean norm `∑_{l, β} v_{l,β}²` of `ℝ^{(ℤ/2)^k}`^j. -/
def tgtNormSq (v : WkTarget j k) : ℝ := ∑ l, ∑ β, v l β ^ 2

theorem tgtNormSq_tgtAct (g : Wk k) (v : WkTarget j k) : tgtNormSq (tgtAct g v) = tgtNormSq v :=
  Finset.sum_congr rfl fun l _ =>
    Fintype.sum_bijective _ (bijective_label _ _) _ (fun α => v l α ^ 2) fun _ => rfl

theorem tgtNormSq_smul (c : ℝ) (v : WkTarget j k) : tgtNormSq (c • v) = c ^ 2 * tgtNormSq v := by
  simp only [tgtNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem tgtNormSq_pos {v : WkTarget j k} (hv : v ≠ 0) : 0 < tgtNormSq v := by
  obtain ⟨l, β, h⟩ : ∃ l β, v l β ≠ 0 := by
    by_contra! h
    exact hv (funext fun l => funext fun β => h l β)
  exact lt_of_lt_of_le (pow_pos (abs_pos.mpr h) 2 |>.trans_eq (sq_abs _))
    ((Finset.single_le_sum (f := fun β => v l β ^ 2) (fun β _ => sq_nonneg _)
      (Finset.mem_univ β)).trans (Finset.single_le_sum (f := fun l => ∑ β, v l β ^ 2)
        (fun l _ => Finset.sum_nonneg fun β _ => sq_nonneg _) (Finset.mem_univ l)))

theorem continuous_tgtNormSq : Continuous (tgtNormSq (j := j) (k := k)) := by
  unfold tgtNormSq
  fun_prop

/-- **Maps into the sphere versus maps without zeros.** For a subspace `V` of
`ℝ^{(ℤ/2)^k}`^j, every `W_k`-map `S → V` has a zero in `S` exactly when there is no `W_k`-map from
`S` into the unit sphere of `V`: a map without zeros is radially projected. -/
theorem forall_exists_zero_iff_not_exists_sphere {S : Set (Fin k → Examples.Sphere d)}
    (V : Submodule ℝ (WkTarget j k)) :
    (∀ F, IsWkMapOn S F → (∀ x ∈ S, F x ∈ V) → ∃ x ∈ S, F x = 0) ↔
      ¬ ∃ F, IsWkMapOn S F ∧ (∀ x ∈ S, F x ∈ V) ∧ ∀ x ∈ S, tgtNormSq (F x) = 1 := by
  constructor
  · rintro h ⟨F, hF, hV, h1⟩
    obtain ⟨x, hx, h0⟩ := h F hF hV
    have := h1 x hx
    rw [h0] at this
    simp [tgtNormSq] at this
  · intro h F hF hV
    by_contra! h0
    apply h
    have hpos : ∀ x ∈ S, 0 < tgtNormSq (F x) := fun x hx => tgtNormSq_pos (h0 x hx)
    refine ⟨fun x => (√(tgtNormSq (F x)))⁻¹ • F x, ⟨?_, fun x hx l => ?_, fun g x hx => ?_⟩,
      fun x hx => V.smul_mem _ (hV x hx), fun x hx => ?_⟩
    · refine ContinuousOn.smul (ContinuousOn.inv₀ (f := fun x => √(tgtNormSq (F x))) ?_
      fun x hx => ?_) hF.continuousOn
      · exact (continuous_tgtNormSq.comp_continuousOn hF.continuousOn).sqrt
      · exact (Real.sqrt_pos.mpr (hpos x hx)).ne'
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hF.sum_eq_zero x hx l, mul_zero]
    · rw [hF.equivariant g x hx, tgtNormSq_tgtAct, map_smul]
    · rw [tgtNormSq_smul, inv_pow, Real.sq_sqrt (hpos x hx).le,
        inv_mul_cancel₀ (hpos x hx).ne']

/-! ### Equivariant extension -/

/-- **Equivariant extension on `Y_{d,k}`.** A map that is continuous and equivariant on a closed
invariant set `A ⊆ Y_{d,k}` with values there in an invariant subspace `V` agrees on `A` with a
continuous equivariant map `Y_{d,k} → V`. -/
theorem exists_equivariant_extension_wk {A : Set (Fin k → Examples.Sphere d)} (hA : IsClosed A)
    (hAinv : ∀ g, MapsTo (wkAct g) A A) {V : Submodule ℝ (WkTarget j k)}
    (hV : ∀ g, ∀ v ∈ V, tgtAct g v ∈ V) {f : (Fin k → Examples.Sphere d) → WkTarget j k}
    (hf : ContinuousOn f A) (hfV : ∀ x ∈ A, f x ∈ V)
    (hfeq : ∀ g, ∀ x ∈ A, f (wkAct g x) = tgtAct g (f x)) :
    ∃ F : (Fin k → Examples.Sphere d) → WkTarget j k, Continuous F ∧ (∀ x, F x ∈ V) ∧
      (∀ g x, F (wkAct g x) = tgtAct g (F x)) ∧ ∀ x ∈ A, F x = f x :=
  exists_equivariant_extension_group isGroupAct_wkAct continuous_wkAct isLinearGroupAct_tgtAct
    hA hAinv hV hf hfV hfeq

/-! ### The test map of `j` masses -/

/-- The orthants of permuted hyperplanes. -/
theorem orthant_comp_perm (x : Fin k → EuclideanSpace ℝ (Fin (d + 1))) (σ : Equiv.Perm (Fin k))
    (β : Fin k → ZMod 2) : orthant (x ∘ σ) β = orthant x (β ∘ σ.symm) := by
  ext y
  simp only [orthant, mem_ofPred_eq, comp_apply]
  exact ⟨fun h i => by simpa using h (σ.symm i), fun h i => by simpa using h (σ i)⟩

/-- The orthant masses of a mass depend continuously on the hyperplanes. -/
theorem IsMass.continuous_measureReal_orthant {μ : Measure (E d)} (hμ : IsMass μ)
    (β : Fin k → ZMod 2) :
    Continuous fun x : Fin k → Examples.Sphere d =>
      μ.real (orthant (fun i => (x i : EuclideanSpace ℝ (Fin (d + 1)))) β) := by
  have := hμ.1
  rw [continuous_iff_continuousAt]
  intro x₀
  have hx₀ : ∀ i, (x₀ i : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := fun i h => by
    simpa [h] using (x₀ i).2
  have hae : ∀ᵐ y ∂μ, ∀ i, hypValue (x₀ i : EuclideanSpace ℝ (Fin (d + 1))) y ≠ 0 := by
    rw [ae_all_iff]
    intro i
    exact measure_mono_null (fun y hy => by simpa using hy) (hμ.measure_hypValue_eq_zero (hx₀ i))
  have hlim := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) (nhds x₀)
    (measurableSet_orthant _ β) (fun x => measurableSet_orthant
      (fun i => (x i : EuclideanSpace ℝ (Fin (d + 1)))) β) (by
    filter_upwards [hae] with y hy
    have hev : ∀ i, ∀ᶠ x in nhds x₀, (0 < walshSign (β i) *
        hypValue ((x : Fin k → Examples.Sphere d) i : EuclideanSpace ℝ (Fin (d + 1))) y ↔
        0 < walshSign (β i) * hypValue (x₀ i : EuclideanSpace ℝ (Fin (d + 1))) y) := by
      intro i
      have hc : Continuous fun x : Fin k → Examples.Sphere d =>
          walshSign (β i) * hypValue (x i : EuclideanSpace ℝ (Fin (d + 1))) y :=
        continuous_const.mul ((continuous_hypValue y).comp
          (continuous_subtype_val.comp (continuous_apply i)))
      have hs : walshSign (β i) ≠ 0 := by
        unfold walshSign; split_ifs <;> norm_num
      rcases lt_or_gt_of_ne (mul_ne_zero hs (hy i)) with hneg | hpos
      · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hneg)] with x hx
        exact iff_of_false (not_lt.mpr hx.le) (not_lt.mpr hneg.le)
      · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hpos)] with x hx
        exact iff_of_true hx hpos
    filter_upwards [Filter.eventually_all.mpr hev] with x hx
    simp only [orthant, mem_ofPred_eq]
    exact forall_congr' hx)
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim

/-- For a mass, the real orthant masses add up to the total mass. -/
theorem IsMass.sum_measureReal_orthant {μ : Measure (E d)} (hμ : IsMass μ)
    {x : Fin k → EuclideanSpace ℝ (Fin (d + 1))} (hx : ∀ i, x i ≠ 0) :
    ∑ β, μ.real (orthant x β) = μ.real univ := by
  have := hμ.1
  simp only [measureReal_def]
  rw [← ENNReal.toReal_sum fun β _ => measure_ne_top _ _, hμ.sum_measure_orthant hx]

/-- **The test map** of `j` masses: `x ↦ (μ_l(O_β(x)) − μ_l(ℝ^d)/2^k)_{l, β}`, where `O_β(x)` is
the open orthant of the oriented hyperplanes `x₁, …, x_k` on the sides `(-1)^{β_i}`. -/
def testMap (μ : Fin j → Measure (E d)) (x : Fin k → Examples.Sphere d) : WkTarget j k :=
  fun l β => (μ l).real (orthant (fun i => (x i : EuclideanSpace ℝ (Fin (d + 1)))) β) -
    (μ l).real univ / 2 ^ k

theorem sphere_ne_zero (v : Examples.Sphere d) : (v : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 :=
  fun h => by simpa [h] using v.2

/-- **The test map of masses is a `W_k`-map** on `Y_{d,k}`. -/
theorem isWkMapOn_testMap {μ : Fin j → Measure (E d)} (hμ : ∀ l, IsMass (μ l)) :
    IsWkMapOn univ (testMap (k := k) μ) := by
  refine IsWkMapOn.of_generators (fun _ _ _ => mem_univ _) ?_ ?_ ?_ ?_
  · exact (continuous_pi fun l => continuous_pi fun β =>
      ((hμ l).continuous_measureReal_orthant β).sub continuous_const).continuousOn
  · intro x _ l
    simp only [testMap, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
    rw [(hμ l).sum_measureReal_orthant fun i => sphere_ne_zero (x i)]
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [mul_div_cancel₀ _ (by positivity), sub_self]
  · intro x _ i l β
    simp only [testMap]
    congr 2
    rw [← orthant_update_neg]
    congr 1
    funext i'
    rcases eq_or_ne i' i with rfl | h
    · simp
    · simp [update_of_ne h]
  · intro x _ σ l β
    simp only [testMap]
    congr 2
    exact orthant_comp_perm (fun i => (x i : EuclideanSpace ℝ (Fin (d + 1)))) σ β

theorem testMap_eq_zero_iff {μ : Fin j → Measure (E d)} {x : Fin k → Examples.Sphere d} :
    testMap μ x = 0 ↔ ∀ l β,
      (μ l).real (orthant (fun i => (x i : EuclideanSpace ℝ (Fin (d + 1)))) β) =
        (μ l).real univ / 2 ^ k := by
  simp only [funext_iff, testMap, Pi.zero_apply, sub_eq_zero]

/-- A side of a hyperplane at infinity is empty. -/
theorem exists_orthant_eq_empty_of_hypNormal_eq_zero {x : Fin k → EuclideanSpace ℝ (Fin (d + 1))}
    {i : Fin k} (hx : x i ≠ 0) (h0 : hypNormal (x i) = 0) :
    ∃ β, orthant x β = ∅ := by
  have ha := (hypNormal_ne_zero_or hx).resolve_left (by simpa using h0)
  let b : ZMod 2 := if 0 < x i (Fin.last d) then 0 else 1
  refine ⟨Pi.single i b, ?_⟩
  ext y
  simp only [orthant, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
  refine ⟨i, ?_⟩
  simp only [Pi.single_eq_same, hypValue, h0, inner_zero_left, zero_sub, b]
  split_ifs with hpos
  · rw [walshSign_zero]; linarith
  · rw [walshSign_one]
    have : x i (Fin.last d) < 0 := lt_of_le_of_ne (not_lt.mp hpos) ha
    linarith

/-- **Zeros of the test map are equipartitions** (Proposition 2.1(1) of arXiv:1502.02975): for
`d ≥ 1`, a zero of the test map of `j` masses gives `k` affine hyperplanes that equipartition all
of them. -/
theorem exists_isEquipartitionK_of_testMap_eq_zero (hd : 1 ≤ d) {μ : Fin j → Measure (E d)}
    (hμ : ∀ l, IsMass (μ l)) {x : Fin k → Examples.Sphere d} (hx : testMap μ x = 0) :
    ∃ (u : Fin k → E d) (a : Fin k → ℝ), ∀ l, IsEquipartitionK (μ l) u a := by
  have := fun l => (hμ l).1
  rw [testMap_eq_zero_iff] at hx
  by_cases hall : ∀ l, μ l univ = 0
  · -- all masses vanish: any hyperplanes work
    refine ⟨fun _ => EuclideanSpace.single ⟨0, hd⟩ 1, fun _ => 0, fun l => ⟨fun i => ?_,
      fun β γ => ?_⟩⟩
    · simp
    · rw [measure_mono_null (subset_univ _) (hall l), measure_mono_null (subset_univ _) (hall l)]
  push Not at hall
  obtain ⟨l₀, hl₀⟩ := hall
  -- no hyperplane is at infinity
  have hnorm : ∀ i, hypNormal (x i : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := by
    intro i h0
    obtain ⟨β, hβ⟩ := exists_orthant_eq_empty_of_hypNormal_eq_zero
      (x := fun i => (x i : EuclideanSpace ℝ (Fin (d + 1)))) (sphere_ne_zero (x i)) h0
    have := hx l₀ β
    rw [hβ, measureReal_empty] at this
    have hpos : 0 < (μ l₀).real univ :=
      ENNReal.toReal_pos hl₀ (measure_ne_top _ _)
    have : (0 : ℝ) < (μ l₀).real univ / 2 ^ k := by positivity
    linarith
  refine ⟨fun i => hypNormal (x i : EuclideanSpace ℝ (Fin (d + 1))),
    fun i => (x i : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d), fun l => ⟨hnorm, fun β γ => ?_⟩⟩
  have hO : ∀ β, affineOrthant (fun i => hypNormal (x i : EuclideanSpace ℝ (Fin (d + 1))))
      (fun i => (x i : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d)) β =
      orthant (fun i => (x i : EuclideanSpace ℝ (Fin (d + 1)))) β := fun β => by
    ext y
    simp [affineOrthant, orthant, hypValue]
  rw [hO, hO, ← ofReal_measureReal (measure_ne_top _ _),
    ← ofReal_measureReal (measure_ne_top _ (orthant _ γ)), hx l β, hx l γ]

/-- **Equipartitions are zeros of the test map**: `k` affine hyperplanes that equipartition `j`
masses, as points of `S^d`, are a zero of the test map. -/
theorem exists_testMap_eq_zero_of_isEquipartitionK {μ : Fin j → Measure (E d)}
    (hμ : ∀ l, IsMass (μ l)) {u : Fin k → E d} {a : Fin k → ℝ} (hu : ∀ i, u i ≠ 0)
    (h : ∀ l, IsEquipartitionK (μ l) u a) : ∃ x : Fin k → Examples.Sphere d, testMap μ x = 0 := by
  have := fun l => (hμ l).1
  let P : Fin k → EuclideanSpace ℝ (Fin (d + 1)) := fun i => hypPoint (u i) (a i)
  have hP : ∀ i, P i ≠ 0 := fun i => hypPoint_ne_zero (hu i) _
  have hpos : ∀ i, 0 < ‖P i‖⁻¹ := fun i => inv_pos.mpr (norm_pos_iff.mpr (hP i))
  refine ⟨fun i => ⟨‖P i‖⁻¹ • P i, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hP i))]⟩, ?_⟩
  rw [testMap_eq_zero_iff]
  intro l β
  simp only
  rw [orthant_smul P hpos β, ← affineOrthant_eq_orthant]
  have h2 := (h l).two_pow_mul (hμ l) β
  rw [eq_div_iff (by positivity), mul_comm, measureReal_def, measureReal_def, ← h2,
    ENNReal.toReal_mul]
  simp

/-! ### The free part `Z_{d,k}` -/

/-- The free configuration space `Z_{d,k}`: `k`-tuples of points of `S^d` with `x_r ≠ ±x_s` for
`r ≠ s`. -/
def freeConfig (d k : ℕ) : Set (Fin k → Examples.Sphere d) :=
  {x | ∀ r s, r ≠ s → x r ≠ x s ∧ x r ≠ -x s}

theorem signFlip_ne {α : Type*} [InvolutiveNeg α] {u v : α} (h1 : u ≠ v) (h2 : u ≠ -v)
    (a b : ZMod 2) : signFlip a u ≠ signFlip b v ∧ signFlip a u ≠ -signFlip b v := by
  have h3 : -u ≠ v := fun h => h2 (by rw [← h, neg_neg])
  have h4 : -u ≠ -v := fun h => h1 (neg_injective h)
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [h1, h2, h3, h4]

/-- `Z_{d,k}` is invariant. -/
theorem wkAct_mem_freeConfig (g : Wk k) : MapsTo (wkAct g) (freeConfig d k) (freeConfig d k) := by
  intro x hx r s hrs
  exact signFlip_ne (hx _ _ fun h => hrs (g.right.symm.injective h)).1
    (hx _ _ fun h => hrs (g.right.symm.injective h)).2 _ _

theorem isOpen_freeConfig : IsOpen (freeConfig d k) := by
  rw [← isClosed_compl_iff]
  have : (freeConfig d k)ᶜ = ⋃ r, ⋃ s, ⋃ (_ : r ≠ s),
      ({x | x r = x s} ∪ {x | x r = -x s}) := by
    ext x
    simp only [freeConfig, mem_compl_iff, mem_ofPred_eq, not_forall, not_and_or, not_not,
      mem_iUnion, mem_union, exists_prop]
  rw [this]
  refine isClosed_iUnion_of_finite fun r => isClosed_iUnion_of_finite fun s =>
    isClosed_iUnion_of_finite fun _ => IsClosed.union ?_ ?_
  · exact isClosed_eq (continuous_apply r) (continuous_apply s)
  · exact isClosed_eq (continuous_apply r) (continuous_apply s).neg

/-- On the non-free part some orthant is empty: two hyperplanes coincide up to orientation. -/
theorem exists_orthant_eq_empty_of_not_mem_freeConfig {x : Fin k → Examples.Sphere d}
    (hx : x ∉ freeConfig d k) :
    ∃ β, orthant (fun i => (x i : EuclideanSpace ℝ (Fin (d + 1)))) β = ∅ := by
  simp only [freeConfig, mem_ofPred_eq, not_forall, not_and_or, not_not] at hx
  obtain ⟨r, s, hrs, h | h⟩ := hx
  · refine ⟨Pi.single r 1, eq_empty_iff_forall_notMem.mpr fun y hy => ?_⟩
    have h1 := hy r
    have h2 := hy s
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hrs), walshSign_zero,
      walshSign_one, h] at h1 h2
    linarith
  · refine ⟨0, eq_empty_iff_forall_notMem.mpr fun y hy => ?_⟩
    have h1 := hy r
    have h2 := hy s
    simp only [Pi.zero_apply, walshSign_zero, one_mul, h, Examples.Sphere, coe_neg_sphere,
      hypValue_neg] at h1 h2
    linarith

/-- **The zeros of the test map lie in `Z_{d,k}`** when some mass is nonzero. -/
theorem mem_freeConfig_of_testMap_eq_zero {μ : Fin j → Measure (E d)} (hμ : ∀ l, IsMass (μ l))
    (hne : ∃ l, μ l univ ≠ 0) {x : Fin k → Examples.Sphere d} (hx : testMap μ x = 0) :
    x ∈ freeConfig d k := by
  by_contra hfree
  obtain ⟨l, hl⟩ := hne
  have := (hμ l).1
  obtain ⟨β, hβ⟩ := exists_orthant_eq_empty_of_not_mem_freeConfig hfree
  have := (testMap_eq_zero_iff.mp hx) l β
  rw [hβ, measureReal_empty] at this
  have hpos : 0 < (μ l).real univ := ENNReal.toReal_pos hl (measure_ne_top _ _)
  have : (0 : ℝ) < (μ l).real univ / 2 ^ k := by positivity
  linarith

/-- For masses that are not all zero, the test map has a zero on `Y_{d,k}` exactly when it has one
on `Z_{d,k}`. -/
theorem exists_testMap_eq_zero_iff_free {μ : Fin j → Measure (E d)} (hμ : ∀ l, IsMass (μ l))
    (hne : ∃ l, μ l univ ≠ 0) :
    (∃ x : Fin k → Examples.Sphere d, testMap μ x = 0) ↔
      ∃ x ∈ freeConfig d k, testMap μ x = 0 :=
  ⟨fun ⟨x, hx⟩ => ⟨x, mem_freeConfig_of_testMap_eq_zero hμ hne hx, hx⟩,
    fun ⟨x, _, hx⟩ => ⟨x, hx⟩⟩

/-- **Proposition 2.1(2)** of arXiv:1502.02975 (with "every `W_k`-map has a zero" in place of
"there is no `W_k`-map into the sphere", see `forall_exists_zero_iff_not_exists_sphere`): if
every `W_k`-map on a set `S ⊆ Y_{d,k}` has a zero in `S`, then any `j` masses on `ℝ^d` (`d ≥ 1`)
have a common equipartition by `k` hyperplanes, that is, `Δ(j, k) ≤ d`. The cases of interest
are `S = Y_{d,k}` and `S = Z_{d,k}`. -/
theorem massEquipartPropK_of_forall_exists_zero (hd : 1 ≤ d)
    {S : Set (Fin k → Examples.Sphere d)}
    (h : ∀ F : (Fin k → Examples.Sphere d) → WkTarget j k, IsWkMapOn S F → ∃ x ∈ S, F x = 0) :
    MassEquipartPropK j k d := by
  intro μ hμ
  obtain ⟨x, -, hx⟩ := h _ ((isWkMapOn_testMap hμ).mono (subset_univ S))
  exact exists_isEquipartitionK_of_testMap_eq_zero hd hμ hx

end TopComb.MassPartition
