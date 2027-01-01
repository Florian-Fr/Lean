module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import TopComb.QuasitoricManifolds.Lifting.FacetDeterminants
public import TopComb.QuasitoricManifolds.Space

/-!
# Buchstaber numbers

Let `K` be a simplicial complex on a finite set `ι` with `m` elements. The Buchstaber number `s(K)`
is the largest dimension of a subtorus of `(S¹)^ι` that acts freely on the moment-angle complex of
`K`. The real Buchstaber number `s_ℝ(K)` is the largest rank of a subgroup of `{1, -1}^ι` that acts
freely on the real moment-angle complex of `K`.

A subtorus of dimension `r` is given here by an integer matrix `M` whose `r` columns are a basis of
a saturated sublattice of `ℤ^ι`; the subtorus is the image of `ℝ^r` under `t ↦ exp (2πi M t)`. By
the classification of the closed connected subgroups of a torus, which is not proved here, all
subtori are of this form.

If `K` is pure of dimension `n`, then both numbers are at most `m - (n + 1)`. If `K` has a
characteristic function over `𝔽₂`, then `s_ℝ(K) = m - (n + 1)`. If `s(K) = m - (n + 1)`, then `K`
has an integral characteristic function.

## Main definitions

* `TopComb.QuasitoricManifolds.realBuchstaberNumber K`: the number `s_ℝ(K)`.
* `TopComb.QuasitoricManifolds.buchstaberNumber K`: the number `s(K)`.
* `TopComb.QuasitoricManifolds.subtorus M`: the subtorus of the matrix `M`.

## Main results

* `TopComb.QuasitoricManifolds.realBuchstaberNumber_le`,
  `TopComb.QuasitoricManifolds.buchstaberNumber_le`: the upper bounds.
* `TopComb.QuasitoricManifolds.realBuchstaberNumber_eq_of_isCharacteristic`: the value of the real
  Buchstaber number for complexes with a characteristic function over `𝔽₂`.
* `TopComb.QuasitoricManifolds.exists_isCharacteristic_of_buchstaberNumber_eq`: complexes with
  Buchstaber number `m - (n + 1)` have an integral characteristic function.

## References

* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Section 4.8.
* S. Choi, H. Jang, *A finite-geometric obstruction and a polytopal separation of Buchstaber
  invariants*, arXiv:2610.07631, Section 1.
-/

@[expose] public section

open Matrix TopComb.FaceRing PreAbstractSimplicialComplex

namespace TopComb.QuasitoricManifolds

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι}

/-! ### Free actions -/

/-- **Free actions on moment-angle complexes.** The subgroup `H` of `G^ι` acts freely on the space
`(D(E), S(E))^K`: an element of `H` that fixes a point is trivial. The space is the moment-angle
complex of `K` for the action of the circle on `ℂ`, and the real moment-angle complex of `K` for the
action of `{1, -1}` on `ℝ`. -/
def ActsFreely (G E : Type*) [CommGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MulAction G E] [SphereAction G E] (K : PreAbstractSimplicialComplex ι)
    (H : Subgroup (ι → G)) : Prop :=
  ∀ g ∈ H, ∀ z : momentSub G E K, g • z = z → g = 1

/-- A subgroup acts freely if and only if it has trivial intersection with the coordinate subgroups
of the faces. -/
theorem actsFreely_iff {G E : Type*} [CommGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MulAction G E] [SphereAction G E] {H : Subgroup (ι → G)} :
    ActsFreely G E K H ↔ ∀ σ ∈ augFaces K, ∀ g ∈ H, (∀ i ∉ σ, g i = 1) → g = 1 := by
  classical
  constructor
  · intro h σ hσ g hg hgσ
    refine h g hg ⟨fun i => if i ∈ σ then 0 else SphereAction.base G, mem_momentSub.mpr
      ⟨fun i => ?_, σ, hσ, fun i hi => ?_⟩⟩ (Subtype.ext (funext fun i => ?_))
    · split_ifs
      · rw [norm_zero]
        exact zero_le_one
      · exact SphereAction.norm_base.le
    · rw [ite_eq_right hi]
      exact SphereAction.norm_base
    · rw [smul_momentSub_apply]
      dsimp only
      split_ifs with hi
      · rw [← norm_eq_zero, SphereAction.norm_smul, norm_zero]
      · rw [hgσ i hi, one_smul]
  · intro h g hg z hz
    obtain ⟨-, σ, hσ, hz₁⟩ := mem_momentSub.mp z.2
    refine h σ hσ g hg fun i hi => SphereAction.eq_one_of_smul_eq (x := z.1 i) ?_ ?_
    · rw [← norm_ne_zero_iff, hz₁ i hi]
      exact one_ne_zero
    · exact congrFun (congrArg Subtype.val hz) i

/-! ### The real Buchstaber number -/

/-- **The real Buchstaber number** `s_ℝ(K)`: the largest `r` such that a subgroup of `{1, -1}^ι` of
rank `r`, that is, with `2^r` elements, acts freely on the real moment-angle complex of `K`. -/
noncomputable def realBuchstaberNumber (K : PreAbstractSimplicialComplex ι) : ℕ :=
  sSup {r | ∃ H : Subgroup (ι → ℤˣ), Nat.card H = 2 ^ r ∧ ActsFreely ℤˣ ℝ K H}

variable [Fintype ι]

theorem le_of_actsFreely_real {H : Subgroup (ι → ℤˣ)} {r : ℕ} (hr : Nat.card H = 2 ^ r)
    (hH : ActsFreely ℤˣ ℝ K H) {σ : Finset ι} (hσ : σ ∈ augFaces K) :
    r ≤ Fintype.card ι - σ.card := by
  classical
  let f : H → ({i // i ∉ σ} → ℤˣ) := fun g i => g.1 i
  have hf : Function.Injective f := fun g h hgh => by
    have := actsFreely_iff.mp hH σ hσ (g / h : H).1 (g / h).2 fun i hi => by
      have h₁ : g.1 i = h.1 i := congrFun hgh ⟨i, hi⟩
      rw [Subgroup.coe_div, Pi.div_apply, h₁, div_self']
    exact div_eq_one.mp (Subtype.ext this)
  have h₁ := Nat.card_le_card_of_injective f hf
  rw [hr, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_units_int,
    Fintype.card_subtype_compl, Fintype.card_coe] at h₁
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h₁

omit [Fintype ι] in
theorem nonempty_realRanks :
    {r | ∃ H : Subgroup (ι → ℤˣ), Nat.card H = 2 ^ r ∧ ActsFreely ℤˣ ℝ K H}.Nonempty :=
  ⟨0, ⊥, by simp, fun _ hg _ _ => Subgroup.mem_bot.mp hg⟩

/-- The real Buchstaber number is at most `m - |σ|` for every face `σ`. -/
theorem realBuchstaberNumber_le {σ : Finset ι} (hσ : σ ∈ augFaces K) :
    realBuchstaberNumber K ≤ Fintype.card ι - σ.card :=
  csSup_le nonempty_realRanks fun _ ⟨_, hr, hH⟩ => le_of_actsFreely_real hr hH hσ

/-- **The real Buchstaber number of a complex with a characteristic function over `𝔽₂`.** If a
characteristic function has `d` rows, and `K` has a face with `d` elements, then
`s_ℝ(K) = m - d`. -/
theorem realBuchstaberNumber_eq_of_isCharacteristic {d : ℕ} {Λ : Matrix (Fin d) ι (ZMod 2)}
    (hΛ : IsCharacteristic K Λ) {σ : Finset ι} (hσ : σ ∈ augFaces K) (hd : σ.card = d) :
    realBuchstaberNumber K = Fintype.card ι - d := by
  classical
  have hle := realBuchstaberNumber_le hσ
  rw [hd] at hle
  refine le_antisymm hle (le_csSup ⟨_, fun _ ⟨_, hr, hH⟩ => le_of_actsFreely_real hr hH hσ⟩
    ⟨characterKernel ℤˣ Λ, ?_, actsFreely_iff.mpr fun τ hτ g hg h =>
      eq_one_of_mem_characterKernel (hΛ.spansFace hτ) hg h⟩)
  have h₁ := Subgroup.card_eq_card_quotient_mul_card_subgroup (characterKernel ℤˣ Λ)
  have h₂ := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
    (matrixHom ℤˣ Λ).toMonoidHom (surjective_matrixHom (hΛ.spansFace hσ) hd)).toEquiv
  change Nat.card ((ι → ℤˣ) ⧸ characterKernel ℤˣ Λ) = _ at h₂
  rw [h₂, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_units_int, Fintype.card_fin] at h₁
  have h₃ : d ≤ Fintype.card ι := hd ▸ Finset.card_le_univ σ
  refine Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num : 0 < 2) d) ?_
  rw [← h₁, ← pow_add, Nat.add_sub_cancel' h₃]

/-! ### Subtori -/

variable {r : ℕ}

/-- The columns of the integer matrix `M` are a basis of a saturated sublattice of `ℤ^ι`: they are
linearly independent, and if a nonzero multiple of a vector `x` is in the lattice that they span,
then `x` is in this lattice. -/
def IsSaturatedBasis (M : Matrix ι (Fin r) ℤ) : Prop :=
  LinearIndependent ℤ M.col ∧ ∀ (k : ℤ) (x : ι → ℤ), k ≠ 0 →
    k • x ∈ Submodule.span ℤ (Set.range M.col) → x ∈ Submodule.span ℤ (Set.range M.col)

/-- **The subtorus of a matrix**: the image of `ℝ^r` in `(S¹)^ι` under `t ↦ exp (2πi M t)`. If the
columns of `M` are a basis of a saturated sublattice of rank `r`, this is a subtorus of dimension
`r`. -/
noncomputable def subtorus (M : Matrix ι (Fin r) ℤ) : Subgroup (ι → Circle) where
  carrier := Set.range fun (t : Fin r → ℝ) i =>
    Circle.exp (2 * Real.pi * (M.map (Int.cast : ℤ → ℝ) *ᵥ t) i)
  mul_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    refine ⟨s + t, funext fun i => ?_⟩
    simp only [mulVec_add, Pi.add_apply, mul_add, Circle.exp_add, Pi.mul_apply]
  one_mem' := ⟨0, funext fun i => by simp⟩
  inv_mem' := by
    rintro _ ⟨t, rfl⟩
    refine ⟨-t, funext fun i => ?_⟩
    simp only [mulVec_neg, Pi.neg_apply, mul_neg, Circle.exp_neg, Pi.inv_apply]

/-- **The Buchstaber number** `s(K)`: the largest `r` such that a subtorus of `(S¹)^ι` of dimension
`r` acts freely on the moment-angle complex of `K`. The subtori of dimension `r` are encoded as the
images of `ℝ^r` under `t ↦ exp (2πi M t)`, for the integer matrices `M` whose `r` columns are a
basis of a saturated sublattice of `ℤ^ι`. -/
noncomputable def buchstaberNumber (K : PreAbstractSimplicialComplex ι) : ℕ :=
  sSup {r | ∃ M : Matrix ι (Fin r) ℤ, IsSaturatedBasis M ∧ ActsFreely Circle ℂ K (subtorus M)}

theorem exp_two_pi_mul_eq_one_iff {x : ℝ} :
    Circle.exp (2 * Real.pi * x) = 1 ↔ ∃ k : ℤ, x = k := by
  rw [← Circle.exp_zero, Circle.exp_eq_exp]
  refine exists_congr fun k => ?_
  rw [zero_add, mul_comm (k : ℝ)]
  exact mul_right_inj' (by positivity)

omit [Fintype ι] in
/-- The subtorus of `M` acts freely if and only if for every face `σ` the vector `M t` is integral
whenever its coordinates outside `σ` are integers. -/
theorem actsFreely_subtorus_iff {M : Matrix ι (Fin r) ℤ} :
    ActsFreely Circle ℂ K (subtorus M) ↔ ∀ σ ∈ augFaces K, ∀ t : Fin r → ℝ,
      (∀ i ∉ σ, ∃ k : ℤ, (M.map (Int.cast : ℤ → ℝ) *ᵥ t) i = k) →
        ∀ i, ∃ k : ℤ, (M.map (Int.cast : ℤ → ℝ) *ᵥ t) i = k := by
  rw [actsFreely_iff]
  refine forall₂_congr fun σ _ => ⟨fun h t ht i => ?_, ?_⟩
  · exact exp_two_pi_mul_eq_one_iff.mp (congrFun (h _ ⟨t, rfl⟩ fun i hi =>
      exp_two_pi_mul_eq_one_iff.mpr (ht i hi)) i)
  · rintro h _ ⟨t, rfl⟩ ht
    exact funext fun i => exp_two_pi_mul_eq_one_iff.mpr
      (h t (fun i hi => exp_two_pi_mul_eq_one_iff.mp (ht i hi)) i)

/-- If all real multiples of a number are integers, the number is zero. -/
theorem eq_zero_of_forall_mul_eq_int {x : ℝ} (h : ∀ s : ℝ, ∃ k : ℤ, s * x = k) : x = 0 := by
  by_contra hx
  obtain ⟨k, hk⟩ := h (1 / 2 * x⁻¹)
  rw [mul_assoc, inv_mul_cancel₀ hx, mul_one] at hk
  have : (1 : ℝ) = ((2 * k : ℤ) : ℝ) := by
    push_cast
    linarith
  have h₁ : (1 : ℤ) = 2 * k := by exact_mod_cast this
  omega

omit [Fintype ι] in
/-- If the subtorus of `M` acts freely, and `M t` is zero outside a face, then `M t = 0`. -/
theorem mulVec_eq_zero_of_actsFreely {M : Matrix ι (Fin r) ℤ}
    (hM : ActsFreely Circle ℂ K (subtorus M)) {σ : Finset ι} (hσ : σ ∈ augFaces K)
    {t : Fin r → ℝ} (ht : ∀ i ∉ σ, (M.map (Int.cast : ℤ → ℝ) *ᵥ t) i = 0) :
    M.map (Int.cast : ℤ → ℝ) *ᵥ t = 0 := by
  refine funext fun i => eq_zero_of_forall_mul_eq_int fun s => ?_
  have h := actsFreely_subtorus_iff.mp hM σ hσ (s • t) (fun i hi => ⟨0, by
    rw [mulVec_smul, Pi.smul_apply, ht i hi, smul_zero, Int.cast_zero]⟩) i
  rwa [mulVec_smul] at h

section Lattice

variable {M : Matrix ι (Fin r) ℤ}

omit [Fintype ι] in
theorem mem_span_col_iff {x : ι → ℤ} :
    x ∈ Submodule.span ℤ (Set.range M.col) ↔ ∃ u, M *ᵥ u = x := by
  rw [← Matrix.range_mulVecLin]
  rfl

omit [Fintype ι] in
/-- The quotient by a saturated lattice is torsion-free. -/
theorem IsSaturatedBasis.isTorsionFree (h : IsSaturatedBasis M) :
    Module.IsTorsionFree ℤ ((ι → ℤ) ⧸ Submodule.span ℤ (Set.range M.col)) := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun k x hx => ?_
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.Quotient.mk_eq_zero, or_iff_not_imp_left]
    exact fun hk => h.2 k v hk hx

/-- A saturated sublattice of rank `r` is the kernel of a surjective homomorphism to `ℤ^d`, for
`r + d = m`. -/
theorem IsSaturatedBasis.exists_surjective (h : IsSaturatedBasis M) {d : ℕ}
    (hd : r + d = Fintype.card ι) : ∃ Λ : Matrix (Fin d) ι ℤ,
      Function.Surjective Λ.mulVec ∧ ∀ x, Λ *ᵥ x = 0 ↔ ∃ u, M *ᵥ u = x := by
  classical
  have := h.isTorsionFree
  let L := Submodule.span ℤ (Set.range M.col)
  have hL : Module.finrank ℤ L = r := by
    rw [finrank_span_eq_card h.1, Fintype.card_fin]
  have hQ : Module.finrank ℤ ((ι → ℤ) ⧸ L) = d := by
    have := L.finrank_quotient_add_finrank
    rw [Module.finrank_fintype_fun_eq_card, hL] at this
    omega
  let b := Module.finBasisOfFinrankEq ℤ ((ι → ℤ) ⧸ L) hQ
  let p : (ι → ℤ) →ₗ[ℤ] (Fin d → ℤ) := b.equivFun.toLinearMap ∘ₗ L.mkQ
  have hp : ∀ x, LinearMap.toMatrix' p *ᵥ x = p x := fun x => LinearMap.toMatrix'_mulVec p x
  refine ⟨LinearMap.toMatrix' p, fun y => ?_, fun x => ?_⟩
  · obtain ⟨x, hx⟩ := b.equivFun.surjective.comp L.mkQ_surjective y
    exact ⟨x, (hp x).trans hx⟩
  · rw [hp, ← mem_span_col_iff]
    simp only [p, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      Submodule.mkQ_apply, LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
    rfl

/-- The matrix of a basis of a saturated sublattice is injective on real vectors. -/
theorem IsSaturatedBasis.eq_zero_of_mulVec (h : IsSaturatedBasis M) {t : Fin r → ℝ}
    (ht : M.map (Int.cast : ℤ → ℝ) *ᵥ t = 0) : t = 0 := by
  have h₁ : LinearIndependent ℝ (M.map (Int.cast : ℤ → ℝ)).col :=
    linearIndependent_algebraMap_comp_iff (R := ℤ) (S := ℝ).mpr h.1
  exact mulVec_injective_iff.mpr h₁ (ht.trans (mulVec_zero _).symm)

end Lattice

/-- If a subtorus of dimension `r` acts freely, then `r ≤ m - |σ|` for every face `σ`. -/
theorem le_of_actsFreely {M : Matrix ι (Fin r) ℤ} (h : IsSaturatedBasis M)
    (hM : ActsFreely Circle ℂ K (subtorus M)) {σ : Finset ι} (hσ : σ ∈ augFaces K) :
    r ≤ Fintype.card ι - σ.card := by
  classical
  let A : Matrix {i // i ∉ σ} (Fin r) ℝ := (M.map (Int.cast : ℤ → ℝ)).submatrix (↑) id
  have hA : Function.Injective A.mulVecLin := by
    refine (injective_iff_map_eq_zero _).mpr fun t ht => ?_
    exact h.eq_zero_of_mulVec (mulVec_eq_zero_of_actsFreely hM hσ fun i hi =>
      congrFun ht ⟨i, hi⟩)
  have := LinearMap.finrank_le_finrank_of_injective hA
  rwa [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl,
    Fintype.card_coe] at this

omit [Fintype ι] in
theorem nonempty_ranks : {r | ∃ M : Matrix ι (Fin r) ℤ, IsSaturatedBasis M ∧
    ActsFreely Circle ℂ K (subtorus M)}.Nonempty := by
  refine ⟨0, 0, ⟨linearIndependent_empty_type, fun k x hk hx => ?_⟩, ?_⟩
  · rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hx ⊢
    exact (smul_eq_zero.mp hx).resolve_left hk
  · rintro _ ⟨t, rfl⟩ _ _
    exact funext fun i => by simp

/-- The Buchstaber number is at most `m - |σ|` for every face `σ`. -/
theorem buchstaberNumber_le {σ : Finset ι} (hσ : σ ∈ augFaces K) :
    buchstaberNumber K ≤ Fintype.card ι - σ.card :=
  csSup_le nonempty_ranks fun _ ⟨_, hM, hH⟩ => le_of_actsFreely hM hH hσ

/-- The Buchstaber number is attained. -/
theorem exists_actsFreely_buchstaberNumber (K : PreAbstractSimplicialComplex ι) :
    ∃ M : Matrix ι (Fin (buchstaberNumber K)) ℤ, IsSaturatedBasis M ∧
      ActsFreely Circle ℂ K (subtorus M) :=
  Nat.sSup_mem nonempty_ranks ⟨_, fun _ ⟨_, hM, hH⟩ =>
    le_of_actsFreely hM hH (K := K) (σ := ∅) (.inl rfl)⟩

/-- **From free subtori to characteristic functions.** Let the subtorus of `M` have dimension
`m - d` and act freely on the moment-angle complex of `K`, and let `Λ` be a surjection `ℤ^ι → ℤ^d`
with the kernel `M ℤ^r`. For every face with `d` elements the columns of `Λ` are a basis. -/
theorem spansFace_of_actsFreely {M : Matrix ι (Fin r) ℤ}
    (hM : ActsFreely Circle ℂ K (subtorus M)) {d : ℕ} {Λ : Matrix (Fin d) ι ℤ}
    (hΛ : Function.Surjective Λ.mulVec) (hker : ∀ x, Λ *ᵥ x = 0 ↔ ∃ u, M *ᵥ u = x)
    {σ : Finset ι} (hσ : σ ∈ augFaces K) (hd : σ.card = d) : SpansFace Λ σ := by
  classical
  let e : Fin d ≃ σ := (finCongr hd.symm).trans σ.equivFin.symm
  let A : Matrix (Fin d) (Fin d) ℤ := Λ.submatrix id fun j => (e j : ι)
  -- the vector with the coordinates `x` in `σ` and `0` outside `σ`
  let c : (Fin d → ℤ) → ι → ℤ := fun x i => if hi : i ∈ σ then x (e.symm ⟨i, hi⟩) else 0
  have hc₀ : ∀ x, ∀ i ∉ σ, c x i = 0 := fun x i hi => dite_eq_right hi
  have hc : ∀ x j, c x (e j) = x j := fun x j => by
    simp only [c, Finset.coe_mem, dite_true, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hAc : ∀ x, A *ᵥ x = Λ *ᵥ c x := fun x => by
    funext a
    change ∑ j, Λ a (e j) * x j = ∑ i, Λ a i * c x i
    rw [← Finset.sum_subset (Finset.subset_univ σ) fun i _ hi => by rw [hc₀ x i hi, mul_zero],
      ← Finset.sum_coe_sort σ, ← e.sum_comp]
    exact Finset.sum_congr rfl fun j _ => by rw [hc]
  have hcast : ∀ (u : Fin r → ℤ) i, (M.map (Int.cast : ℤ → ℝ) *ᵥ fun j => (u j : ℝ)) i =
      ((M *ᵥ u) i : ℤ) := fun u i => by
    simp only [mulVec, dotProduct, map_apply, Int.cast_sum, Int.cast_mul]
  have hdet : A.det ≠ 0 := by
    intro h₀
    obtain ⟨x, hx, hAx⟩ := exists_mulVec_eq_zero_iff.mpr h₀
    obtain ⟨u, hu⟩ := (hker _).mp ((hAc x).symm.trans hAx)
    have h₁ := mulVec_eq_zero_of_actsFreely hM hσ (t := fun j => (u j : ℝ)) fun i hi => by
      rw [hcast, hu, hc₀ x i hi, Int.cast_zero]
    refine hx (funext fun j => ?_)
    have h₂ := congrFun h₁ (e j)
    rw [hcast, hu, hc] at h₂
    exact Int.cast_eq_zero.mp h₂
  have hsurj : Function.Surjective A.mulVec := by
    intro y
    obtain ⟨w, hw⟩ := hΛ y
    let x := A.adjugate *ᵥ y
    have hx : A *ᵥ x = A.det • y := by
      rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
    obtain ⟨u, hu⟩ := (hker (A.det • w - c x)).mp (by
      rw [mulVec_sub, mulVec_smul, ← hAc, hx]
      exact sub_eq_zero.mpr (congrArg _ hw))
    have hdet' : (A.det : ℝ) ≠ 0 := by exact_mod_cast hdet
    have hval : ∀ i, (M.map (Int.cast : ℤ → ℝ) *ᵥ ((A.det : ℝ)⁻¹ • fun j => (u j : ℝ))) i =
        w i - (A.det : ℝ)⁻¹ * c x i := fun i => by
      rw [mulVec_smul, Pi.smul_apply, hcast, hu, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, Int.cast_sub, Int.cast_mul, mul_sub, inv_mul_cancel_left₀ hdet']
    have hint := actsFreely_subtorus_iff.mp hM σ hσ _ fun i hi => ⟨w i, by
      rw [hval, hc₀ x i hi, Int.cast_zero, mul_zero, sub_zero]⟩
    choose k hk using hint
    have hx' : x = A.det • fun j => w (e j) - k (e j) := funext fun j => by
      have h₁ := hk (e j)
      rw [hval, hc, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', eq_comm,
        inv_mul_eq_iff_eq_mul₀ hdet'] at h₁
      rw [Pi.smul_apply, smul_eq_mul]
      exact_mod_cast h₁
    refine ⟨fun j => w (e j) - k (e j), smul_right_injective _ hdet ?_⟩
    change A.det • A *ᵥ _ = A.det • y
    rw [← mulVec_smul, ← hx', hx]
  rw [spansFace_iff_isUnit_det e]
  obtain ⟨B, hB⟩ := mulVec_surjective_iff_exists_right_inverse.mp hsurj
  exact IsUnit.of_mul_eq_one B.det (by rw [← det_mul, hB, det_one])

/-- **Complexes with the largest possible Buchstaber number.** If `K` is pure of dimension `n`
with at least one face, and `s(K) = m - (n + 1)`, then `K` has an integral characteristic
function. -/
theorem exists_isCharacteristic_of_buchstaberNumber_eq {n : ℕ} (hK : K.IsPure n)
    (hne : ∃ σ, σ ∈ K) (h : buchstaberNumber K = Fintype.card ι - (n + 1)) :
    ∃ Λ : Matrix (Fin (n + 1)) ι ℤ, IsCharacteristic K Λ := by
  obtain ⟨M, hM, hfree⟩ := exists_actsFreely_buchstaberNumber K
  obtain ⟨σ, hσ⟩ := hne
  obtain ⟨τ, -, -, hc⟩ := hK.exists_coface hσ
  have h₁ := hc ▸ Finset.card_le_univ τ
  obtain ⟨Λ, hΛ, hker⟩ := hM.exists_surjective (d := n + 1) (by omega)
  refine ⟨Λ, fun σ hσ => ?_⟩
  obtain ⟨τ, hτ, hστ, hc⟩ := hK.exists_coface hσ
  exact (spansFace_of_actsFreely hfree hΛ hker (.inr hτ) hc).mono hστ

/-- **A strict inequality of Buchstaber numbers.** If a pure complex of dimension `n` has a
characteristic function over `𝔽₂`, but no integral characteristic function, then
`s(K) < s_ℝ(K) = m - (n + 1)`. -/
theorem buchstaberNumber_lt_realBuchstaberNumber {n : ℕ} (hK : K.IsPure n) (hne : ∃ σ, σ ∈ K)
    (h₂ : ∃ Λ : Matrix (Fin (n + 1)) ι (ZMod 2), IsCharacteristic K Λ)
    (h₀ : ¬ ∃ Λ : Matrix (Fin (n + 1)) ι ℤ, IsCharacteristic K Λ) :
    buchstaberNumber K < realBuchstaberNumber K ∧
      realBuchstaberNumber K = Fintype.card ι - (n + 1) := by
  obtain ⟨Λ, hΛ⟩ := h₂
  obtain ⟨σ, hσ⟩ := hne
  obtain ⟨τ, hτ, -, hc⟩ := hK.exists_coface hσ
  have h₁ := realBuchstaberNumber_eq_of_isCharacteristic hΛ (.inr hτ) hc
  have h₃ := buchstaberNumber_le (K := K) (.inr hτ)
  rw [hc] at h₃
  exact ⟨h₁ ▸ lt_of_le_of_ne h₃ fun h =>
    h₀ (exists_isCharacteristic_of_buchstaberNumber_eq hK ⟨σ, hσ⟩ h), h₁⟩

end TopComb.QuasitoricManifolds
