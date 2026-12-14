module

public import ZeroSumRamsey.Chessboard
public import TopComb.Combinatorics.Chessboard.SigmaBridge
public import TopComb.Volovikov.Ozaydin
public import TopComb.Prime.Regular

/-!
# Lemma 5.5, Theorem 1.5, Corollary 1.6 and the second proof of EGZ (arXiv:2310.17065)

* `lemma_5_5`: every continuous `ℤ/p`-equivariant map `Δ_{p,2p−1} → Δ_{p−1}` hits the
  barycenter; `lemma_5_5_elementary`: the same for the elementary abelian groups `(ℤ/p)^k` of
  order `q = p^k` and `Δ_{q,2q−1} → Δ_{q−1}`;
* `theorem_1_5`, `theorem_1_5_elementary`: the fractional EGZ theorem for probability measures on
  `ℤ/p` and on `(ℤ/p)^k`;
* `corollary_1_6`, `corollary_1_6_elementary`: shifted sets forming a balanced collection;
* `exists_bijective_add_of_chessboard`, `egz_of_chessboard`: the second proof of the
  Erdős–Ginzburg–Ziv theorem for primes, through the chessboard complex.

The rows of the chessboard are indexed by the group `A`, which acts by shifting them. The proof of
Lemma 5.5 is the paper's: `Δ_{q,2q−1}` is the symmetric chessboard complex `sigmaCx q (2q − 2) 0`
of the library, which is shellable of dimension `q − 1` and hence `(q − 2)`-connected; after
subtracting the barycenter, the map lands in the sum-zero vectors `W_q`, and Volovikov's theorem
(Dold's theorem for `ℤ/p`) for the left regular action of `A` on `Fin q` gives a zero.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace ZeroSumRamsey

/-! ### Volovikov's theorem for a transitive elementary abelian group of permutations -/

/-- **Volovikov's theorem** for a commutative group `H` of permutations of `Fin r` of exponent
`p`, acting transitively: every `H`-equivariant map from an `((r − 1)D − 1)`-connected `H`-space to
`W_r^{⊕D}` has a zero. -/
theorem exists_eq_zero_of_transitive_subgroup {r D p : ℕ} (hp : p.Prime)
    (H : Subgroup (Equiv.Perm (Fin r))) (hcomm : ∀ g ∈ H, ∀ h ∈ H, g * h = h * g)
    (hpow : ∀ h ∈ H, h ^ p = 1) (htrans : ∀ i j : Fin r, ∃ h ∈ H, h i = j) {X : Type}
    [TopologicalSpace X] [MulAction H X] [ContinuousConstSMul H X]
    (hconn : TopologicalSpace.IsNConnected ((r - 1) * D - 1) X) {g : X → Fin r → Fin D → ℝ}
    (hg : Continuous g) (hgW : ∀ x, g x ∈ W r D)
    (hge : ∀ (h : H) (x : X), g (h • x) = tupAct (h : Equiv.Perm (Fin r)) (g x)) :
    ∃ x, g x = 0 := by
  by_contra h0
  push Not at h0
  refine Volovikov.not_equivariant_of_isNConnected r D p hp H hcomm hpow
    (fun y hy => exists_tupAct_ne_of_transitive htrans hy) X hconn (normalize ∘ g)
    (continuousOn_normalize.comp_continuous hg fun x => ⟨hgW x, h0 x⟩)
    (fun x => normalize_mem_SW ⟨hgW x, h0 x⟩) ?_
  intro h x
  simp only [Function.comp_apply]
  rw [hge, normalize_tupAct]

/-! ### The left regular representation of `A` on `Fin q` -/

section Regular

variable {A : Type} [AddCommGroup A] {q : ℕ} (e : A ≃ Fin q)

/-- The permutation `e b ↦ e (a + b)` of `Fin q`: the translation by `a`, transported along `e`
(Mathlib's `Equiv.permCongr`). For `A = ℤ/r` and the standard identification with `Fin r`, these
are the permutations `TopComb.cyclicLabelPerm` of the library. -/
def rowRegPerm (a : A) : Equiv.Perm (Fin q) :=
  e.permCongr (Equiv.addLeft a)

theorem rowRegPerm_apply (a : A) (k : Fin q) : rowRegPerm e a k = e (a + e.symm k) :=
  rfl

theorem rowRegPerm_symm_apply (a : A) (k : Fin q) :
    (rowRegPerm e a).symm k = e (-a + e.symm k) := by
  rw [Equiv.symm_apply_eq, rowRegPerm_apply, Equiv.symm_apply_apply, add_neg_cancel_left,
    Equiv.apply_symm_apply]

/-- The left regular representation of `A` as a homomorphism to `𝔖_q`. -/
def rowRegHom : Multiplicative A →* Equiv.Perm (Fin q) where
  toFun a := rowRegPerm e a.toAdd
  map_one' := by
    ext k
    simp [rowRegPerm_apply]
  map_mul' a b := by
    ext k
    simp [rowRegPerm_apply, add_assoc]

theorem rowRegHom_apply (a : A) : rowRegHom e (Multiplicative.ofAdd a) = rowRegPerm e a :=
  rfl

theorem rowRegHom_comm (g : Equiv.Perm (Fin q)) (hg : g ∈ (rowRegHom e).range)
    (h : Equiv.Perm (Fin q)) (hh : h ∈ (rowRegHom e).range) : g * h = h * g := by
  obtain ⟨a, rfl⟩ := hg
  obtain ⟨b, rfl⟩ := hh
  rw [← map_mul, ← map_mul, mul_comm]

theorem rowRegHom_pow {p : ℕ} (hA : ∀ a : A, p • a = 0) (h : Equiv.Perm (Fin q))
    (hh : h ∈ (rowRegHom e).range) : h ^ p = 1 := by
  obtain ⟨a, rfl⟩ := hh
  rw [← map_pow]
  have : a ^ p = 1 := by
    change Multiplicative.ofAdd (p • a.toAdd) = 1
    rw [hA]
    rfl
  rw [this, map_one]

theorem rowRegHom_trans (i j : Fin q) : ∃ h ∈ (rowRegHom e).range, h i = j :=
  ⟨rowRegPerm e (e.symm j - e.symm i), ⟨Multiplicative.ofAdd _, rfl⟩, by
    rw [rowRegPerm_apply, sub_add_cancel, Equiv.apply_symm_apply]⟩

end Regular

/-! ### From the library's chessboard complexes to `chessboardSpace` -/

section Transport

variable {A : Type} {n : ℕ}

/-- The identification of the library's model `Fin n → Fin (2n − 2 + 1) → ℝ` (parts indexed by
`Fin n`) with `ℝ^{A × [2n − 1]}`, along `e : A ≃ Fin n`. -/
def toBoard (e : A ≃ Fin n) (z : Fin n → Fin (2 * n - 2 + 1) → ℝ) : A × Fin (2 * n - 1) → ℝ :=
  fun v => z (e v.1) (Fin.castLE (by omega) v.2)

theorem continuous_toBoard (e : A ≃ Fin n) : Continuous (toBoard e) :=
  continuous_pi fun v => (continuous_apply _).comp (continuous_apply (e v.1))

theorem toBoard_mem [Fintype A] (e : A ≃ Fin n) (hn : 1 ≤ n) {z : Fin n → Fin (2 * n - 2 + 1) → ℝ}
    (hz : z ∈ SigmaSet n (2 * n - 2) (fun _ => 0)) :
    toBoard e z ∈ chessboardSpace A (Fin (2 * n - 1)) := by
  have hcast : 2 * n - 2 + 1 = 2 * n - 1 := by omega
  obtain ⟨⟨h0, h1, hdisj⟩, π, hπ⟩ := hz
  refine mem_chessboardSpace_of (fun v => h0 _ _) ?_ (fun v w hv hw h => ?_)
    (fun v w hv hw h => ?_)
  · rw [← h1, Fintype.sum_prod_type]
    refine Fintype.sum_equiv e _ _ fun a => ?_
    exact Fintype.sum_equiv (finCongr hcast.symm) _ _ fun j => congrArg (z (e a)) (Fin.ext rfl)
  · -- one square per row: the support of each part has at most one vertex
    have hle := hπ (e v.1)
    simp only [suppCard_apply, zero_add] at hle
    have hv' : Fin.castLE (by omega) v.2 ∈ supp (z (e v.1)) := mem_supp.2 hv
    have hw' : Fin.castLE (by omega) w.2 ∈ supp (z (e v.1)) := by
      rw [mem_supp]
      simpa [toBoard, h] using hw
    have := card_le_one.1 hle _ hv' _ hw'
    exact Prod.ext h (Fin.ext (by simpa [Fin.ext_iff] using this))
  · -- one square per column: the parts have disjoint supports
    by_contra hvw
    have h1' : v.1 ≠ w.1 := fun h' => hvw (Prod.ext h' h)
    have hd := hdisj (e v.1) (e w.1) (e.injective.ne h1')
    rw [disjoint_supp_iff] at hd
    have := hd (Fin.castLE (by omega) v.2)
    simp only [toBoard] at hv hw
    rw [← h] at hw
    exact mul_ne_zero hv hw this

theorem toBoard_tupAct [AddCommGroup A] (e : A ≃ Fin n) (a : A)
    (z : Fin n → Fin (2 * n - 2 + 1) → ℝ) :
    toBoard e (tupAct (rowRegPerm e a) z) = rowShift a (toBoard e z) := by
  funext v
  show tupAct (rowRegPerm e a) z (e v.1) _ = z (e (v.1 - a)) _
  rw [tupAct_apply, rowRegPerm_symm_apply, Equiv.symm_apply_apply, neg_add_eq_sub]

end Transport

/-! ### Lemma 5.5 -/

/-- **Lemma 5.5** of arXiv:2310.17065 for elementary abelian groups (the remark at the end of
§5): let `A` be a finite abelian group of order `q ≥ 2` and exponent dividing the prime `p`
(so `A ≅ (ℤ/p)^k`). Every continuous `A`-equivariant map `Δ_{q,2q−1} → Δ_{q−1}`, for `A` shifting
the rows of the chessboard and the coordinates of `ℝ^A`, hits the barycenter. -/
theorem exists_eq_barycenter_of_elementary {p : ℕ} (hp : p.Prime) {A : Type} [AddCommGroup A]
    [Fintype A] [DecidableEq A] (hA : ∀ a : A, p • a = 0) {n : ℕ} (hn : Fintype.card A = n)
    (h2 : 2 ≤ n) (f : (A × Fin (2 * n - 1) → ℝ) → A → ℝ)
    (hf : ContinuousOn f (chessboardSpace A (Fin (2 * n - 1))))
    (hmaps : Set.MapsTo f (chessboardSpace A (Fin (2 * n - 1))) (simplex A))
    (heq : ∀ a, ∀ x ∈ chessboardSpace A (Fin (2 * n - 1)), f (rowShift a x) = shiftFun a (f x)) :
    ∃ x ∈ chessboardSpace A (Fin (2 * n - 1)), f x = simplexBarycenter A := by
  classical
  let e : A ≃ Fin n := Fintype.equivFinOfCardEq hn
  let H := (rowRegHom e).range
  let X := (sigmaCx n (2 * n - 2) (fun _ => 0)).Realization
  have : ContinuousConstSMul H X := ⟨fun h => by
    simpa only [Subgroup.smul_def] using continuous_const_smul (h : Equiv.Perm (Fin n))⟩
  have hconn : TopologicalSpace.IsNConnected ((n - 1) * 1 - 1) X := by
    have : Nonempty (Σ _ : Fin (2 * n - 2 + 1), Fin n) := ⟨⟨0, ⟨0, by omega⟩⟩⟩
    have hsh := isShellable_sigmaCx (r := n) (N := 2 * n - 2) (fun _ => 0) (fun _ _ => by omega)
      (by simp; omega)
    rw [show (∑ _i : Fin n, (0 + 1)) - 1 = (n - 1 - 1) + 1 by simp; omega] at hsh
    rw [mul_one]
    exact isNConnected_of_isShellable _ hsh
  have hmem : ∀ x : X, toBoard e (sigmaToSet x) ∈ chessboardSpace A (Fin (2 * n - 1)) :=
    fun x => toBoard_mem e (by omega) (sigmaToSet_mem x)
  let g : X → Fin n → Fin 1 → ℝ := fun x k _ => f (toBoard e (sigmaToSet x)) (e.symm k) - (n : ℝ)⁻¹
  have hgc : Continuous g := by
    have hF : Continuous fun x : X => f (toBoard e (sigmaToSet x)) :=
      hf.comp_continuous ((continuous_toBoard e).comp continuous_sigmaToSet) hmem
    exact continuous_pi fun k => continuous_pi fun _ =>
      ((continuous_apply _).comp hF).sub continuous_const
  have hgW : ∀ x, g x ∈ W n 1 := by
    intro x
    funext j
    have hs := (hmaps (hmem x)).2
    simp only [g, Finset.sum_apply, Pi.zero_apply, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Fintype.sum_equiv e.symm _ _ fun _ => rfl, hs]
    rw [mul_inv_cancel₀ (by exact_mod_cast (show n ≠ 0 by omega)), sub_self]
  have hge : ∀ (h : H) (x : X), g (h • x) = tupAct (h : Equiv.Perm (Fin n)) (g x) := by
    rintro ⟨h, a, rfl⟩ x
    have hsmul : sigmaToSet ((⟨_, a, rfl⟩ : H) • x) =
        tupAct (rowRegPerm e a.toAdd) (sigmaToSet x) :=
      sigmaToSet_smul _ x
    funext k j
    simp only [g, hsmul]
    rw [show rowRegHom e a = rowRegPerm e a.toAdd from rfl, toBoard_tupAct, heq _ _ (hmem x)]
    simp only [tupAct_apply, shiftFun, rowRegPerm_symm_apply, Equiv.symm_apply_apply,
      neg_add_eq_sub]
  obtain ⟨x, hx⟩ := exists_eq_zero_of_transitive_subgroup hp H (rowRegHom_comm e)
    (rowRegHom_pow e hA) (rowRegHom_trans e) hconn hgc hgW hge
  refine ⟨_, hmem x, funext fun a => ?_⟩
  have := congrFun (congrFun hx (e a)) 0
  simp only [g, Equiv.symm_apply_apply, Pi.zero_apply, sub_eq_zero] at this
  rw [this, simplexBarycenter, FairDivision.barycenter, hn]

/-- **Lemma 5.5** of arXiv:2310.17065: for `p` prime, every continuous `ℤ/p`-equivariant map
`Δ_{p,2p−1} → Δ_{p−1}` hits the barycenter of `Δ_{p−1}`. Here `ℤ/p` acts by shifting the rows of
the `p × (2p − 1)` chessboard and the coordinates of `ℝ^{ℤ/p} ⊇ Δ_{p−1}`. -/
theorem lemma_5_5 {p : ℕ} [hp : Fact p.Prime] (f : (ZMod p × Fin (2 * p - 1) → ℝ) → ZMod p → ℝ)
    (hf : ContinuousOn f (chessboardSpace (ZMod p) (Fin (2 * p - 1))))
    (hmaps : Set.MapsTo f (chessboardSpace (ZMod p) (Fin (2 * p - 1))) (simplex (ZMod p)))
    (heq : ∀ a, ∀ x ∈ chessboardSpace (ZMod p) (Fin (2 * p - 1)),
      f (rowShift a x) = shiftFun a (f x)) :
    ∃ x ∈ chessboardSpace (ZMod p) (Fin (2 * p - 1)), f x = simplexBarycenter (ZMod p) :=
  exists_eq_barycenter_of_elementary hp.out (fun a => by simp) (ZMod.card p) hp.out.two_le f hf
    hmaps heq

/-- **Lemma 5.5** of arXiv:2310.17065 for the elementary abelian groups `(ℤ/p)^k`, `k ≥ 1` (the
remark at the end of §5): every continuous `(ℤ/p)^k`-equivariant map `Δ_{q,2q−1} → Δ_{q−1}`,
`q = p^k`, hits the barycenter. -/
theorem lemma_5_5_elementary {p k : ℕ} [hp : Fact p.Prime] (hk : 1 ≤ k)
    (f : ((Fin k → ZMod p) × Fin (2 * p ^ k - 1) → ℝ) → (Fin k → ZMod p) → ℝ)
    (hf : ContinuousOn f (chessboardSpace (Fin k → ZMod p) (Fin (2 * p ^ k - 1))))
    (hmaps : Set.MapsTo f (chessboardSpace (Fin k → ZMod p) (Fin (2 * p ^ k - 1)))
      (simplex (Fin k → ZMod p)))
    (heq : ∀ a, ∀ x ∈ chessboardSpace (Fin k → ZMod p) (Fin (2 * p ^ k - 1)),
      f (rowShift a x) = shiftFun a (f x)) :
    ∃ x ∈ chessboardSpace (Fin k → ZMod p) (Fin (2 * p ^ k - 1)),
      f x = simplexBarycenter (Fin k → ZMod p) := by
  refine exists_eq_barycenter_of_elementary hp.out (fun a => by funext i; simp) (by simp) ?_
    f hf hmaps heq
  calc 2 ≤ p := hp.out.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos hk

/-! ### Theorem 1.5 -/

section Fractional

variable {A : Type} [AddCommGroup A] [Fintype A]

/-- The linear extension of the vertex map `(i, j) ↦ μ_j + i` of the chessboard. -/
def shiftCombination {C : Type*} [Fintype C] (μ : C → A → ℝ) (x : A × C → ℝ) : A → ℝ :=
  ∑ v, x v • shiftFun v.1 (μ v.2)

theorem continuous_shiftCombination {C : Type*} [Fintype C] (μ : C → A → ℝ) :
    Continuous (shiftCombination μ) :=
  continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const

theorem sum_shiftCombination {C : Type*} [Fintype C] {μ : C → A → ℝ}
    (hμ : ∀ j, μ j ∈ simplex A) (x : A × C → ℝ) :
    ∑ b, shiftCombination μ x b = ∑ v, x v := by
  simp only [shiftCombination, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_comm]
  simp_rw [← mul_sum, sum_shiftFun, (hμ _).2, mul_one]

theorem shiftCombination_mem {C : Type*} [Fintype C] {μ : C → A → ℝ}
    (hμ : ∀ j, μ j ∈ simplex A) {x : A × C → ℝ} (hx : x ∈ chessboardSpace A C) :
    shiftCombination μ x ∈ simplex A := by
  refine ⟨fun b => ?_, ?_⟩
  · simp only [shiftCombination, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_nonneg fun v _ => mul_nonneg (hx.1 v) ((hμ _).1 _)
  · rw [sum_shiftCombination hμ]
    exact hx.2.1

omit [Fintype A] in
theorem shiftFun_single [DecidableEq A] (i a : A) :
    shiftFun i (Pi.single a (1 : ℝ)) = Pi.single (a + i) (1 : ℝ) := by
  funext b
  simp only [shiftFun, Pi.single_apply, sub_eq_iff_eq_add]

omit [AddCommGroup A] in
theorem piSingle_mem_simplex [DecidableEq A] (a : A) : Pi.single a (1 : ℝ) ∈ simplex A :=
  ⟨fun b => by rw [Pi.single_apply]; split_ifs <;> simp, by simp⟩

theorem shiftCombination_rowShift {C : Type*} [Fintype C] (μ : C → A → ℝ) (a : A)
    (x : A × C → ℝ) :
    shiftCombination μ (rowShift a x) = shiftFun a (shiftCombination μ x) := by
  funext b
  simp only [shiftCombination, rowShift, shiftFun, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Fintype.sum_equiv ((Equiv.subRight a).prodCongr (Equiv.refl C)) _ _ fun v => ?_
  simp only [Equiv.prodCongr_apply, Equiv.subRight_apply, Equiv.coe_refl, Prod.map, id_eq]
  rw [sub_sub_sub_cancel_right]

/-- **Theorem 1.5** of arXiv:2310.17065 for a finite abelian group `A` of order `n ≥ 2` and
exponent dividing a prime `p`: for probability measures `μ_1, …, μ_{2n−1}` on `A` there are an
injection `π : A → [2n − 1]` and convex coefficients `λ_i`, `i ∈ A`, such that
`∑_i λ_i (μ_{π(i)} + i)` is the uniform measure. -/
theorem exists_shiftCombination_eq_barycenter [DecidableEq A] {p : ℕ} (hp : p.Prime)
    (hA : ∀ a : A, p • a = 0)
    {n : ℕ} (hn : Fintype.card A = n) (h2 : 2 ≤ n) (μ : Fin (2 * n - 1) → A → ℝ)
    (hμ : ∀ j, μ j ∈ simplex A) :
    ∃ (π : A ↪ Fin (2 * n - 1)) (l : A → ℝ), l ∈ simplex A ∧
      ∑ i, l i • shiftFun i (μ (π i)) = simplexBarycenter A := by
  obtain ⟨x, hx, hfx⟩ := exists_eq_barycenter_of_elementary hp hA hn h2 (shiftCombination μ)
    (continuous_shiftCombination μ).continuousOn (fun x hx => shiftCombination_mem hμ hx)
    (fun a x _ => shiftCombination_rowShift μ a x)
  obtain ⟨π, hπ⟩ := exists_embedding_of_mem_chessboardSpace hx (by simp [hn]; omega)
  refine ⟨π, fun i => x (i, π i), ⟨fun i => hx.1 _, ?_⟩, ?_⟩
  · have h1 := hπ (M := ℝ) (fun _ => 1)
    simp only [smul_eq_mul, mul_one] at h1
    rw [← h1]
    exact hx.2.1
  · rw [← hfx, shiftCombination, hπ]

/-- The uniform probability measure on a nonempty finite set `S ⊆ A`. -/
def uniformOn [DecidableEq A] (S : Finset A) : A → ℝ :=
  fun a => if a ∈ S then (#S : ℝ)⁻¹ else 0

omit [AddCommGroup A] in
theorem uniformOn_mem [DecidableEq A] {S : Finset A} (hS : S.Nonempty) :
    uniformOn S ∈ simplex A := by
  refine ⟨fun a => ?_, ?_⟩
  · unfold uniformOn
    split_ifs
    · positivity
    · exact le_rfl
  · simp only [uniformOn]
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_inv_cancel₀]
    exact Nat.cast_ne_zero.2 hS.card_pos.ne'

end Fractional

/-- **Theorem 1.5** of arXiv:2310.17065 (fractional EGZ theorem): for probability measures
`μ_1, …, μ_{2p−1}` on `ℤ/p`, `p` prime, there are an injection `π : ℤ/p → [2p − 1]` and convex
coefficients `λ_i`, `i ∈ ℤ/p`, such that `∑_i λ_i (μ_{π(i)} + i)` is the uniform probability
measure on `ℤ/p`. Probability measures on `ℤ/p` are points of the standard simplex
`simplex (ZMod p)`, and `μ + i` is `shiftFun i μ`. -/
theorem theorem_1_5 {p : ℕ} [hp : Fact p.Prime] (μ : Fin (2 * p - 1) → ZMod p → ℝ)
    (hμ : ∀ j, μ j ∈ simplex (ZMod p)) :
    ∃ (π : ZMod p ↪ Fin (2 * p - 1)) (l : ZMod p → ℝ), l ∈ simplex (ZMod p) ∧
      ∑ i, l i • shiftFun i (μ (π i)) = simplexBarycenter (ZMod p) :=
  exists_shiftCombination_eq_barycenter hp.out (fun a => by simp) (ZMod.card p) hp.out.two_le μ hμ

/-- `2 ≤ p ^ k` for `p` prime and `k ≥ 1`. -/
theorem two_le_pow_of_prime {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : 2 ≤ p ^ k :=
  calc 2 ≤ p := hp.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk

/-- **Theorem 1.5** of arXiv:2310.17065 for the elementary abelian groups `(ℤ/p)^k`, `k ≥ 1` (the
remark at the end of §5): for probability measures `μ_1, …, μ_{2q−1}` on `(ℤ/p)^k`, `q = p^k`,
there are an injection `π : (ℤ/p)^k → [2q − 1]` and convex coefficients `λ_i` such that
`∑_i λ_i (μ_{π(i)} + i)` is the uniform probability measure. -/
theorem theorem_1_5_elementary {p k : ℕ} [hp : Fact p.Prime] (hk : 1 ≤ k)
    (μ : Fin (2 * p ^ k - 1) → (Fin k → ZMod p) → ℝ)
    (hμ : ∀ j, μ j ∈ simplex (Fin k → ZMod p)) :
    ∃ (π : (Fin k → ZMod p) ↪ Fin (2 * p ^ k - 1)) (l : (Fin k → ZMod p) → ℝ),
      l ∈ simplex (Fin k → ZMod p) ∧
      ∑ i, l i • shiftFun i (μ (π i)) = simplexBarycenter (Fin k → ZMod p) :=
  exists_shiftCombination_eq_barycenter hp.out (fun a => by funext i; simp) (by simp)
    (two_le_pow_of_prime hp.out hk) μ hμ

/-! ### Corollary 1.6 -/

/-- A family `F : ι → Finset α` of subsets of `α` is **balanced** if it has a perfect fractional
matching: weights `m i ∈ [0, 1]` with `∑_{i | v ∈ F i} m i = 1` for every `v ∈ α`. A set that
occurs twice in the family counts twice. -/
def IsBalanced {ι α : Type*} [Fintype ι] [DecidableEq α] (F : ι → Finset α) : Prop :=
  ∃ m : ι → ℝ, (∀ i, 0 ≤ m i ∧ m i ≤ 1) ∧ ∀ v : α, ∑ i ∈ univ.filter (fun i => v ∈ F i), m i = 1

/-- **Corollary 1.6** of arXiv:2310.17065 for a finite abelian group `A` of order `n ≥ 2` and
exponent dividing a prime `p`. -/
theorem exists_isBalanced_of_elementary {p : ℕ} (hp : p.Prime) {A : Type} [AddCommGroup A]
    [Fintype A] [DecidableEq A] (hA : ∀ a : A, p • a = 0) {n : ℕ} (hn : Fintype.card A = n)
    (h2 : 2 ≤ n) (S : Fin (2 * n - 1) → Finset A) (hS : ∀ j, (S j).Nonempty) :
    ∃ π : A ↪ Fin (2 * n - 1), IsBalanced (fun i => (S (π i)).image (· + i)) := by
  obtain ⟨π, l, hl, hsum⟩ := exists_shiftCombination_eq_barycenter hp hA hn h2
    (fun j => uniformOn (S j)) (fun j => uniformOn_mem (hS j))
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- the weight of the shifted set `S (π i) + i`
  let m : A → ℝ := fun i => n * l i / #(S (π i))
  have hcardpos : ∀ i, (0 : ℝ) < #(S (π i)) := fun i => by exact_mod_cast (hS _).card_pos
  have hmem : ∀ i b, b ∈ (S (π i)).image (· + i) ↔ b - i ∈ S (π i) := by
    intro i b
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
    · exact fun h => ⟨b - i, h, sub_add_cancel b i⟩
  have hkey : ∀ b, ∑ i ∈ univ.filter (fun i => b ∈ (S (π i)).image (· + i)), m i = 1 := by
    intro b
    have hb := congrFun hsum b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, shiftFun, uniformOn,
      simplexBarycenter, FairDivision.barycenter, hn] at hb
    rw [sum_filter]
    have : ∀ i, (if b ∈ (S (π i)).image (· + i) then m i else 0) =
        n * (l i * if b - i ∈ S (π i) then (#(S (π i)) : ℝ)⁻¹ else 0) := by
      intro i
      by_cases h : b - i ∈ S (π i)
      · rw [ite_eq_left ((hmem i b).2 h), ite_eq_left h]
        simp only [m]
        field_simp
      · rw [ite_eq_right ((hmem i b).not.2 h), ite_eq_right h]
        simp
    rw [sum_congr rfl fun i _ => this i, ← mul_sum, hb, mul_inv_cancel₀ hnpos.ne']
  refine ⟨π, m, fun i => ⟨?_, ?_⟩, hkey⟩
  · exact div_nonneg (mul_nonneg hnpos.le (hl.1 i)) (hcardpos i).le
  · obtain ⟨a, ha⟩ := hS (π i)
    have hb : a + i ∈ (S (π i)).image (· + i) := mem_image_of_mem _ ha
    rw [← hkey (a + i)]
    exact single_le_sum (f := m) (fun j _ => div_nonneg (mul_nonneg hnpos.le (hl.1 j))
      (hcardpos j).le) (mem_filter.2 ⟨mem_univ _, hb⟩)

/-- **Corollary 1.6** of arXiv:2310.17065: for nonempty sets `A_1, …, A_{2p−1} ⊆ ℤ/p`, `p` prime,
there is an injection `π : ℤ/p → [2p − 1]` such that the sets `A_{π(i)} + i`, `i ∈ ℤ/p`, form a
balanced collection. -/
theorem corollary_1_6 {p : ℕ} [hp : Fact p.Prime] (S : Fin (2 * p - 1) → Finset (ZMod p))
    (hS : ∀ j, (S j).Nonempty) :
    ∃ π : ZMod p ↪ Fin (2 * p - 1), IsBalanced (fun i => (S (π i)).image (· + i)) :=
  exists_isBalanced_of_elementary hp.out (fun a => by simp) (ZMod.card p) hp.out.two_le S hS

/-- **Corollary 1.6** of arXiv:2310.17065 for the elementary abelian groups `(ℤ/p)^k`, `k ≥ 1`
(the remark at the end of §5): for nonempty sets `A_1, …, A_{2q−1} ⊆ (ℤ/p)^k`, `q = p^k`, there is
an injection `π : (ℤ/p)^k → [2q − 1]` such that the sets `A_{π(i)} + i` form a balanced
collection. -/
theorem corollary_1_6_elementary {p k : ℕ} [hp : Fact p.Prime] (hk : 1 ≤ k)
    (S : Fin (2 * p ^ k - 1) → Finset (Fin k → ZMod p)) (hS : ∀ j, (S j).Nonempty) :
    ∃ π : (Fin k → ZMod p) ↪ Fin (2 * p ^ k - 1),
      IsBalanced (fun i => (S (π i)).image (· + i)) :=
  exists_isBalanced_of_elementary hp.out (fun a => by funext i; simp) (by simp)
    (two_le_pow_of_prime hp.out hk) S hS

/-! ### EGZ from Theorem 1.5 and Corollary 1.6 -/

/-- If a combination `∑_i λ_i e_{b(i)}` of vertices of `Δ_{n−1}` is the barycenter, then the map
`b` is a bijection: every vertex has to occur. -/
theorem bijective_of_sum_smul_single_eq_barycenter {A : Type*} [Fintype A] [DecidableEq A]
    (b : A → A) (l : A → ℝ) (h : ∑ i, l i • Pi.single (b i) (1 : ℝ) = simplexBarycenter A) :
    Function.Bijective b := by
  suffices hs : Function.Surjective b from ⟨Finite.injective_iff_surjective.2 hs, hs⟩
  intro c
  by_contra hc
  push Not at hc
  have : Nonempty A := ⟨c⟩
  have hc' : ∀ i, c ≠ b i := fun i => (hc i).symm
  have h0 := congrFun h c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hc', ite_false,
    mul_zero, sum_const_zero] at h0
  exact (simplexBarycenter_pos (A := A) c).ne h0

/-- The remark after **Theorem 1.5** of arXiv:2310.17065: if the measures are the Dirac measures
at `a_j`, then realizing the uniform measure as a combination of the `μ_{π(i)} + i` requires the
values `a_{π(i)} + i` to be pairwise distinct (so every element of `A` is one of them). -/
theorem bijective_add_of_dirac {A : Type} {C : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (a : C → A) (π : A ↪ C) (l : A → ℝ)
    (h : ∑ i, l i • shiftFun i (Pi.single (a (π i)) (1 : ℝ)) = simplexBarycenter A) :
    Function.Bijective fun i => a (π i) + i := by
  simp only [shiftFun_single] at h
  exact bijective_of_sum_smul_single_eq_barycenter _ l h

/-- If the values `a_{π(i)} + i`, `i ∈ A`, are pairwise distinct, then `∑_i a_{π(i)} = 0`. -/
theorem sum_eq_zero_of_bijective_add {A C : Type*} [AddCommGroup A] [Fintype A] (a : C → A)
    (π : A ↪ C) (h : Function.Bijective fun i => a (π i) + i) : ∑ i, a (π i) = 0 := by
  have hs := Equiv.sum_comp (Equiv.ofBijective _ h) id
  simp only [Equiv.ofBijective_apply, id_eq, sum_add_distrib] at hs
  exact add_eq_right.1 hs

/-- An injection `π : ℤ/n → [2n − 1]` with the values `a_{π(i)} + i` pairwise distinct gives a
subsequence of length `n` with sum zero. -/
theorem egz_of_bijective_add {n : ℕ} [NeZero n] (a : Fin (2 * n - 1) → ZMod n)
    (π : ZMod n ↪ Fin (2 * n - 1)) (h : Function.Bijective fun i => a (π i) + i) :
    ∃ s : Finset (Fin (2 * n - 1)), #s = n ∧ ∑ j ∈ s, a j = 0 :=
  ⟨univ.map π, by simp, by rw [sum_map]; exact sum_eq_zero_of_bijective_add a π h⟩

/-- **The Erdős–Ginzburg–Ziv theorem for primes from Theorem 1.5** (the remark after Theorem 1.5
of arXiv:2310.17065): Theorem 1.5 for the Dirac measures at `a_1, …, a_{2p−1} ∈ ℤ/p` gives a
subsequence of length `p` with sum zero. -/
theorem egz_of_theorem_1_5 {p : ℕ} [hp : Fact p.Prime] (a : Fin (2 * p - 1) → ZMod p) :
    ∃ s : Finset (Fin (2 * p - 1)), #s = p ∧ ∑ j ∈ s, a j = 0 := by
  obtain ⟨π, l, -, h⟩ := theorem_1_5 (fun j => Pi.single (a j) 1)
    (fun j => piSingle_mem_simplex (a j))
  exact egz_of_bijective_add a π (bijective_add_of_dirac a π l h)

/-- A balanced family of singletons `{b(i)}`, `i ∈ A`, on the ground set `A` covers every element
of `A`, so `b` is a bijection. -/
theorem bijective_of_isBalanced_singleton {A : Type*} [Fintype A] [DecidableEq A] (b : A → A)
    (h : IsBalanced fun i => ({b i} : Finset A)) : Function.Bijective b := by
  suffices hs : Function.Surjective b from ⟨Finite.injective_iff_surjective.2 hs, hs⟩
  obtain ⟨m, -, hm⟩ := h
  intro c
  by_contra hc
  push Not at hc
  have h1 := hm c
  rw [filter_false_of_mem fun i _ => by simpa [eq_comm] using hc i, sum_empty] at h1
  exact zero_ne_one h1

/-- **The Erdős–Ginzburg–Ziv theorem for primes from Corollary 1.6** (the remark before
Corollary 1.6 of arXiv:2310.17065): Corollary 1.6 for the singletons `{a_1}, …, {a_{2p−1}}` in
`ℤ/p` gives a subsequence of length `p` with sum zero. -/
theorem egz_of_corollary_1_6 {p : ℕ} [hp : Fact p.Prime] (a : Fin (2 * p - 1) → ZMod p) :
    ∃ s : Finset (Fin (2 * p - 1)), #s = p ∧ ∑ j ∈ s, a j = 0 := by
  obtain ⟨π, h⟩ := corollary_1_6 (fun j => {a j}) (fun j => singleton_nonempty (a j))
  simp only [image_singleton] at h
  exact egz_of_bijective_add a π (bijective_of_isBalanced_singleton _ h)

/-! ### The second proof of the Erdős–Ginzburg–Ziv theorem for primes -/

/-- The linear extension of the vertex map `(i, j) ↦ a_j + i` is `shiftCombination` for the
Dirac measures at `a_j`. -/
theorem vertexLinearExt_eq_shiftCombination {A : Type} {C : Type*} [AddCommGroup A] [Fintype A]
    [DecidableEq A] [Fintype C] (a : C → A) :
    vertexLinearExt (fun v : A × C => a v.2 + v.1) =
      shiftCombination (fun j => Pi.single (a j) (1 : ℝ)) := by
  funext x
  rw [vertexLinearExt_eq_sum]
  simp only [shiftCombination, shiftFun_single]

/-- The chessboard form of EGZ (the second proof of the EGZ theorem for primes in §5 of
arXiv:2310.17065): for `a_1, …, a_{2p−1} ∈ ℤ/p`, `p` prime, the simplicial map
`(i, j) ↦ a_j + i` hits the barycenter (Lemma 5.5), so there is an injection
`π : ℤ/p → [2p − 1]` with `{a_{π(i)} + i | i ∈ ℤ/p} = ℤ/p`. -/
theorem exists_bijective_add_of_chessboard {p : ℕ} [hp : Fact p.Prime]
    (a : Fin (2 * p - 1) → ZMod p) :
    ∃ π : ZMod p ↪ Fin (2 * p - 1), Function.Bijective fun i => a (π i) + i := by
  classical
  have hφ := vertexLinearExt_eq_shiftCombination (A := ZMod p) a
  obtain ⟨x, hx, hfx⟩ :=
    lemma_5_5 (vertexLinearExt fun v : ZMod p × Fin (2 * p - 1) => a v.2 + v.1)
    (continuous_vertexLinearExt _).continuousOn (fun x hx => vertexLinearExt_mem _ hx.1 hx.2.1)
    (fun b x _ => by rw [hφ]; exact shiftCombination_rowShift _ b x)
  obtain ⟨π, hπ⟩ := exists_embedding_of_mem_chessboardSpace hx
    (by simp only [ZMod.card, Fintype.card_fin]; have := hp.out.two_le; omega)
  refine ⟨π, bijective_of_sum_smul_single_eq_barycenter _ (fun i => x (i, π i)) ?_⟩
  rw [← hfx, vertexLinearExt_eq_sum, hπ]

/-- **The Erdős–Ginzburg–Ziv theorem for primes**, by the second proof in §5 of
arXiv:2310.17065 (through the chessboard complex `Δ_{p,2p−1}`): every sequence
`a_1, …, a_{2p−1}` in `ℤ/p` has a subsequence of length `p` with sum zero. -/
theorem egz_of_chessboard {p : ℕ} [hp : Fact p.Prime] (a : Fin (2 * p - 1) → ZMod p) :
    ∃ s : Finset (Fin (2 * p - 1)), #s = p ∧ ∑ j ∈ s, a j = 0 := by
  obtain ⟨π, hπ⟩ := exists_bijective_add_of_chessboard a
  exact egz_of_bijective_add a π hπ

end ZeroSumRamsey

end
