module

public import TopComb.Basic.Action
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The representation `W_r^{⊕d}` (Blueprint (`papers/2612.02152/docs/blueprint.md`) §1.3–1.4)

* `pr`: the equivariant projection `(ℝ^d)^r → W_r^{⊕d}` with kernel the diagonal;
* `Wsub`: `W_r^{⊕d}` as a submodule, and Lemma 1.1 (`finrank_Wsub`);
* `blockEmbed`: equivariant block embeddings `W_r^{⊕a} → W_r^{⊕d}` along `Fin a ↪ Fin d`;
* `pairW`: the splitting `W_r^{⊕a} × W_r^{⊕b} ≅ W_r^{⊕(a+b)}`;
* Lemma 1.2 (`exists_srMap_SW_iff`): maps to the sphere versus maps to `W ∖ 0`.
-/

noncomputable section

open Finset

namespace TopComb

variable {r d : ℕ}

/-! ### Membership in `W` -/

theorem mem_W {y : Fin r → Fin d → ℝ} : y ∈ W r d ↔ ∑ i, y i = 0 := Iff.rfl

theorem mem_W_iff_forall {y : Fin r → Fin d → ℝ} : y ∈ W r d ↔ ∀ j, ∑ i, y i j = 0 := by
  rw [mem_W, funext_iff]
  simp [Finset.sum_apply]

theorem zero_mem_W : (0 : Fin r → Fin d → ℝ) ∈ W r d := by simp [mem_W]

theorem add_mem_W {y w : Fin r → Fin d → ℝ} (hy : y ∈ W r d) (hw : w ∈ W r d) :
    y + w ∈ W r d := by
  rw [mem_W] at *
  simp [Finset.sum_add_distrib, hy, hw]

theorem smul_mem_W (c : ℝ) {y : Fin r → Fin d → ℝ} (hy : y ∈ W r d) : c • y ∈ W r d := by
  rw [mem_W] at *
  simp [← Finset.smul_sum, hy]

theorem neg_mem_W {y : Fin r → Fin d → ℝ} (hy : y ∈ W r d) : -y ∈ W r d := by
  simpa using smul_mem_W (-1) hy

theorem sub_mem_W {y w : Fin r → Fin d → ℝ} (hy : y ∈ W r d) (hw : w ∈ W r d) :
    y - w ∈ W r d := by
  simpa [sub_eq_add_neg] using add_mem_W hy (neg_mem_W hw)

theorem sum_mem_W {ι : Type*} (s : Finset ι) {y : ι → Fin r → Fin d → ℝ}
    (hy : ∀ k ∈ s, y k ∈ W r d) : ∑ k ∈ s, y k ∈ W r d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_W
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_W (hy a (mem_insert_self a s)) (ih fun k hk => hy k (mem_insert_of_mem hk))

theorem tupAct_mem_W (π : Equiv.Perm (Fin r)) {y : Fin r → Fin d → ℝ} (hy : y ∈ W r d) :
    tupAct π y ∈ W r d := by
  rw [mem_W] at *
  rw [sum_tupAct, hy]

@[simp] theorem tupAct_mem_W_iff (π : Equiv.Perm (Fin r)) {y : Fin r → Fin d → ℝ} :
    tupAct π y ∈ W r d ↔ y ∈ W r d := by
  rw [mem_W, mem_W, sum_tupAct]

theorem isClosed_W : IsClosed (W r d) :=
  isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const

/-- `W_r^{⊕d}` as a submodule. -/
def Wsub (r d : ℕ) : Submodule ℝ (Fin r → Fin d → ℝ) :=
  LinearMap.ker (∑ i : Fin r, LinearMap.proj (R := ℝ) (φ := fun _ : Fin r => Fin d → ℝ) i)

theorem coe_Wsub : (Wsub r d : Set (Fin r → Fin d → ℝ)) = W r d := by
  ext y
  simp [Wsub, mem_W]

theorem mem_Wsub {y : Fin r → Fin d → ℝ} : y ∈ Wsub r d ↔ y ∈ W r d := by
  rw [← SetLike.mem_coe, coe_Wsub]

/-- **Lemma 1.1.** `dim W_r^{⊕d} = (r - 1) d`. -/
theorem finrank_Wsub (hr : 1 ≤ r) : Module.finrank ℝ (Wsub r d) = (r - 1) * d := by
  set S : (Fin r → Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    ∑ i : Fin r, LinearMap.proj (R := ℝ) (φ := fun _ : Fin r => Fin d → ℝ) i with hS
  have hsurj : Function.Surjective S := by
    intro v
    refine ⟨fun i => if i = ⟨0, hr⟩ then v else 0, ?_⟩
    simp [hS]
  have h := LinearMap.finrank_range_add_finrank_ker S
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h
  have hdim : Module.finrank ℝ (Fin r → Fin d → ℝ) = r * d := by
    rw [Module.finrank_pi_fintype]
    simp
  have hW : Module.finrank ℝ (Wsub r d) = Module.finrank ℝ (LinearMap.ker S) := rfl
  rw [hW, Nat.sub_one_mul]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

/-! ### The projection `pr` -/

/-- `pr y = y - (1/r) (∑ y, …, ∑ y)`, the equivariant projection onto `W` with kernel the
diagonal. -/
def pr {M : Type*} [AddCommGroup M] [Module ℝ M] (y : Fin r → M) : Fin r → M :=
  fun i => y i - (r : ℝ)⁻¹ • ∑ j, y j

theorem pr_apply {M : Type*} [AddCommGroup M] [Module ℝ M] (y : Fin r → M) (i : Fin r) :
    pr y i = y i - (r : ℝ)⁻¹ • ∑ j, y j := rfl

theorem sum_pr {M : Type*} [AddCommGroup M] [Module ℝ M] (y : Fin r → M) :
    ∑ i, pr y i = 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  simp only [pr_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul,
    sub_self]

theorem pr_mem_W (y : Fin r → Fin d → ℝ) : pr y ∈ W r d := sum_pr y

theorem pr_tupAct {M : Type*} [AddCommGroup M] [Module ℝ M] (π : Equiv.Perm (Fin r))
    (y : Fin r → M) : pr (tupAct π y) = tupAct π (pr y) := by
  funext i
  have h : ∑ j, y (π.symm j) = ∑ j, y j := Equiv.sum_comp π.symm y
  simp only [pr_apply, tupAct_apply]
  rw [h]

theorem pr_of_sum_eq_zero {M : Type*} [AddCommGroup M] [Module ℝ M] {y : Fin r → M}
    (hy : ∑ i, y i = 0) : pr y = y := by
  funext i
  simp [pr_apply, hy]

theorem pr_of_mem_W {y : Fin r → Fin d → ℝ} (hy : y ∈ W r d) : pr y = y := pr_of_sum_eq_zero hy

theorem pr_eq_zero_iff {M : Type*} [AddCommGroup M] [Module ℝ M] {y : Fin r → M} :
    pr y = 0 ↔ ∀ i j, y i = y j := by
  constructor
  · intro h i j
    have hi := congrFun h i
    have hj := congrFun h j
    simp only [pr_apply, Pi.zero_apply, sub_eq_zero] at hi hj
    rw [hi, hj]
  · intro h
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · funext i; exact i.elim0
    funext i
    have : ∑ j, y j = (r : ℝ) • y i := by
      rw [Finset.sum_congr rfl fun j _ => h j i]
      simp [← Nat.cast_smul_eq_nsmul ℝ]
    simp [pr_apply, this, smul_smul, inv_mul_cancel₀ (show (r : ℝ) ≠ 0 by positivity)]

theorem pr_add {M : Type*} [AddCommGroup M] [Module ℝ M] (y w : Fin r → M) :
    pr (y + w) = pr y + pr w := by
  funext i
  simp only [pr_apply, Pi.add_apply, Finset.sum_add_distrib, smul_add]
  abel

theorem pr_smul {M : Type*} [AddCommGroup M] [Module ℝ M] (c : ℝ) (y : Fin r → M) :
    pr (c • y) = c • pr y := by
  funext i
  simp only [pr_apply, Pi.smul_apply, ← Finset.smul_sum, smul_sub, smul_comm c]

theorem continuous_pr {M : Type*} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousSMul ℝ M] :
    Continuous (pr : (Fin r → M) → Fin r → M) :=
  continuous_pi fun i => (continuous_apply i).sub
    ((continuous_finsetSum _ fun j _ => continuous_apply j).const_smul _)

/-- `pr` as a linear map. -/
def prLin {M : Type*} [AddCommGroup M] [Module ℝ M] : (Fin r → M) →ₗ[ℝ] (Fin r → M) where
  toFun := pr
  map_add' := pr_add
  map_smul' := pr_smul

@[simp] theorem prLin_apply {M : Type*} [AddCommGroup M] [Module ℝ M] (y : Fin r → M) :
    prLin y = pr y := rfl

theorem pr_sum {M : Type*} [AddCommGroup M] [Module ℝ M] {ι : Type*} (s : Finset ι)
    (y : ι → Fin r → M) : pr (∑ k ∈ s, y k) = ∑ k ∈ s, pr (y k) :=
  map_sum (prLin (r := r) (M := M)) y s

/-! ### Block embeddings and the splitting -/

/-- The block embedding `W_r^{⊕a} → W_r^{⊕d}` along an injection `e : Fin a ↪ Fin d`
(coordinates outside the image are `0`). -/
def blockEmbed {a : ℕ} (e : Fin a ↪ Fin d) (y : Fin r → Fin a → ℝ) : Fin r → Fin d → ℝ :=
  fun i j => ∑ k, if e k = j then y i k else 0

@[simp] theorem blockEmbed_apply_emb {a : ℕ} (e : Fin a ↪ Fin d) (y : Fin r → Fin a → ℝ)
    (i : Fin r) (k : Fin a) : blockEmbed e y i (e k) = y i k := by
  simp [blockEmbed, e.injective.eq_iff]

theorem blockEmbed_apply_notMem {a : ℕ} (e : Fin a ↪ Fin d) (y : Fin r → Fin a → ℝ) (i : Fin r)
    {j : Fin d} (hj : ∀ k, e k ≠ j) : blockEmbed e y i j = 0 := by
  simp [blockEmbed, hj]

theorem blockEmbed_add {a : ℕ} (e : Fin a ↪ Fin d) (y w : Fin r → Fin a → ℝ) :
    blockEmbed e (y + w) = blockEmbed e y + blockEmbed e w := by
  funext i j
  simp [blockEmbed, ite_add_zero, Finset.sum_add_distrib]

theorem blockEmbed_smul {a : ℕ} (e : Fin a ↪ Fin d) (c : ℝ) (y : Fin r → Fin a → ℝ) :
    blockEmbed e (c • y) = c • blockEmbed e y := by
  funext i j
  simp only [blockEmbed, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem blockEmbed_tupAct {a : ℕ} (e : Fin a ↪ Fin d) (π : Equiv.Perm (Fin r))
    (y : Fin r → Fin a → ℝ) : blockEmbed e (tupAct π y) = tupAct π (blockEmbed e y) := rfl

theorem blockEmbed_injective {a : ℕ} (e : Fin a ↪ Fin d) :
    Function.Injective (blockEmbed (r := r) e) := by
  intro y w h
  funext i k
  simpa using congrFun (congrFun h i) (e k)

theorem blockEmbed_eq_zero_iff {a : ℕ} (e : Fin a ↪ Fin d) {y : Fin r → Fin a → ℝ} :
    blockEmbed e y = 0 ↔ y = 0 := by
  constructor
  · intro h
    apply blockEmbed_injective e
    rw [h]
    funext i j
    simp [blockEmbed]
  · rintro rfl
    funext i j
    simp [blockEmbed]

theorem blockEmbed_mem_W {a : ℕ} (e : Fin a ↪ Fin d) {y : Fin r → Fin a → ℝ}
    (hy : y ∈ W r a) : blockEmbed e y ∈ W r d := by
  rw [mem_W_iff_forall] at *
  intro j
  simp only [blockEmbed]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  split_ifs with h
  · exact hy k
  · simp

theorem continuous_blockEmbed {a : ℕ} (e : Fin a ↪ Fin d) :
    Continuous (blockEmbed (r := r) e) := by
  refine continuous_pi fun i => continuous_pi fun j => continuous_finsetSum _ fun k _ => ?_
  split_ifs
  · exact (continuous_apply k).comp (continuous_apply i)
  · exact continuous_const

/-- Two block embeddings with disjoint images: the sum vanishes only if both parts do. -/
theorem blockEmbed_add_eq_zero_iff {a b : ℕ} (e : Fin a ↪ Fin d) (e' : Fin b ↪ Fin d)
    (hdisj : ∀ k k', e k ≠ e' k') {y : Fin r → Fin a → ℝ} {w : Fin r → Fin b → ℝ} :
    blockEmbed e y + blockEmbed e' w = 0 ↔ y = 0 ∧ w = 0 := by
  constructor
  · intro h
    constructor
    · funext i k
      have := congrFun (congrFun h i) (e k)
      simpa [blockEmbed_apply_notMem e' w i (fun k' => (hdisj k k').symm)] using this
    · funext i k
      have := congrFun (congrFun h i) (e' k)
      simpa [blockEmbed_apply_notMem e y i (fun k' => hdisj k' k)] using this
  · rintro ⟨rfl, rfl⟩
    rw [(blockEmbed_eq_zero_iff e).mpr rfl, (blockEmbed_eq_zero_iff e').mpr rfl, add_zero]

/-- The splitting `W_r^{⊕a} × W_r^{⊕b} → W_r^{⊕(a+b)}`, `((yᵢ), (wᵢ)) ↦ ((yᵢ, wᵢ))`. -/
def pairW {a b : ℕ} (y : Fin r → Fin a → ℝ) (w : Fin r → Fin b → ℝ) : Fin r → Fin (a + b) → ℝ :=
  fun i => Fin.append (y i) (w i)

theorem pairW_tupAct {a b : ℕ} (π : Equiv.Perm (Fin r)) (y : Fin r → Fin a → ℝ)
    (w : Fin r → Fin b → ℝ) : pairW (tupAct π y) (tupAct π w) = tupAct π (pairW y w) := rfl

theorem pairW_eq_zero_iff {a b : ℕ} {y : Fin r → Fin a → ℝ} {w : Fin r → Fin b → ℝ} :
    pairW y w = 0 ↔ y = 0 ∧ w = 0 := by
  constructor
  · intro h
    refine ⟨funext fun i => funext fun k => ?_, funext fun i => funext fun k => ?_⟩
    · simpa [pairW] using congrFun (congrFun h i) (Fin.castAdd b k)
    · simpa [pairW] using congrFun (congrFun h i) (Fin.natAdd a k)
  · rintro ⟨rfl, rfl⟩
    funext i j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp [pairW]

theorem pairW_mem_W {a b : ℕ} {y : Fin r → Fin a → ℝ} {w : Fin r → Fin b → ℝ}
    (hy : y ∈ W r a) (hw : w ∈ W r b) : pairW y w ∈ W r (a + b) := by
  rw [mem_W_iff_forall] at *
  intro j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simpa [pairW] using hy k
  · simpa [pairW] using hw k

theorem continuous_pairW {a b : ℕ} :
    Continuous (fun p : (Fin r → Fin a → ℝ) × (Fin r → Fin b → ℝ) => pairW p.1 p.2) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [pairW, Fin.append_left]
    fun_prop
  · simp only [pairW, Fin.append_right]
    fun_prop

/-! ### Lemma 1.2: the sphere versus `W ∖ 0` -/

/-- `W_r^{⊕d} ∖ {0}`. -/
def Wne (r d : ℕ) : Set (Fin r → Fin d → ℝ) :=
  {y | y ∈ W r d ∧ y ≠ 0}

/-- The Euclidean norm squared on `(ℝ^d)^r`. -/
def nsq (y : Fin r → Fin d → ℝ) : ℝ :=
  ∑ i, ∑ j, y i j ^ 2

theorem nsq_nonneg (y : Fin r → Fin d → ℝ) : 0 ≤ nsq y := by
  unfold nsq
  positivity

theorem nsq_eq_zero_iff {y : Fin r → Fin d → ℝ} : nsq y = 0 ↔ y = 0 := by
  constructor
  · intro h
    unfold nsq at h
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)] at h
    funext i j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp (h i (mem_univ _))
      j (mem_univ _)
    simpa using this
  · rintro rfl
    simp [nsq]

theorem continuous_nsq : Continuous (nsq : (Fin r → Fin d → ℝ) → ℝ) := by
  unfold nsq
  fun_prop

@[simp] theorem nsq_tupAct (π : Equiv.Perm (Fin r)) (y : Fin r → Fin d → ℝ) :
    nsq (tupAct π y) = nsq y := by
  unfold nsq
  exact Equiv.sum_comp π.symm (fun i => ∑ j, y i j ^ 2)

theorem nsq_smul (c : ℝ) (y : Fin r → Fin d → ℝ) : nsq (c • y) = c ^ 2 * nsq y := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

/-- Radial projection `y ↦ y / ‖y‖`. -/
def normalize (y : Fin r → Fin d → ℝ) : Fin r → Fin d → ℝ :=
  (Real.sqrt (nsq y))⁻¹ • y

theorem normalize_mem_SW {y : Fin r → Fin d → ℝ} (hy : y ∈ Wne r d) : normalize y ∈ SW r d := by
  refine ⟨smul_mem_W _ hy.1, ?_⟩
  have hpos : 0 < nsq y := lt_of_le_of_ne (nsq_nonneg y) (Ne.symm (nsq_eq_zero_iff.not.mpr hy.2))
  change nsq (normalize y) = 1
  rw [normalize, nsq_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

theorem normalize_tupAct (π : Equiv.Perm (Fin r)) (y : Fin r → Fin d → ℝ) :
    normalize (tupAct π y) = tupAct π (normalize y) := by
  simp [normalize]

theorem continuousOn_normalize : ContinuousOn (normalize (r := r) (d := d)) (Wne r d) := by
  have h : ContinuousOn (fun y : Fin r → Fin d → ℝ => (Real.sqrt (nsq y))⁻¹) (Wne r d) := by
    refine ((Real.continuous_sqrt.comp continuous_nsq).continuousOn).inv₀ fun y hy => ?_
    have hpos : 0 < nsq y :=
      lt_of_le_of_ne (nsq_nonneg y) (Ne.symm (nsq_eq_zero_iff.not.mpr hy.2))
    exact (Real.sqrt_pos.mpr hpos).ne'
  exact h.smul continuousOn_id

theorem SW_subset_Wne : SW r d ⊆ Wne r d := by
  intro y hy
  refine ⟨hy.1, fun h => ?_⟩
  have : nsq y = 1 := hy.2
  rw [h] at this
  simp [nsq] at this

/-- **Lemma 1.2.** There is an `𝔖_r`-map `Z → S(W_r^{⊕d})` iff there is one `Z → W_r^{⊕d} ∖ 0`. -/
theorem exists_srMap_SW_iff {E : Type*} [TopologicalSpace E] {actE : Equiv.Perm (Fin r) → E → E}
    {Z : Set E} :
    (∃ f, IsSrMap actE tupAct Z (SW r d) f) ↔ (∃ f, IsSrMap actE tupAct Z (Wne r d) f) := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, hf.mono subset_rfl SW_subset_Wne⟩
  · rintro ⟨f, hf⟩
    refine ⟨normalize ∘ f, continuousOn_normalize.comp hf.1 hf.2.1,
      fun x hx => normalize_mem_SW (hf.2.1 hx), fun π x hx => ?_⟩
    simp [Function.comp, hf.2.2 π x hx, normalize_tupAct]

end TopComb

end
