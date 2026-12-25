module

public import TopComb.CircleSigns.TangentTransport
public import TopComb.StageTangent.TangentTubes

/-!
# Weight frames at a fixed point

Let `L : TM → ℂⁿ` be a tangent model of a smooth circle action on `M`, and let `p` be a fixed point.
The complexification `E_p` of the tangent space splits by weights, and the part of the weight `i` is
conjugate to the part of the weight `-i`. Bases of the parts of the weights `i ≥ 1` and a real basis
of the vectors of weight `0` give an isomorphism `ℂ^q → T_p M`. For the weights in a given set `P`
the coordinates are conjugated, which changes the weight `i` of the coordinate to `-i`.

* `TopComb.GenusLocalization.signWeight`: the weight `i`, or `-i` if `i ∈ P`;
* `TopComb.GenusLocalization.conjOn`: the identity of `ℂ`, or the conjugation if `i ∈ P`;
* `TopComb.GenusLocalization.IsTangentFrame`: a weight frame `e` such that the parts of the weights
  `i ≥ 1` of `L(e(v))` are linear combinations of the coordinates of `v`, conjugated for `i ∈ P`;
* `TopComb.GenusLocalization.exists_isTangentFrame`: the existence of such frames.
-/

@[expose] public section

noncomputable section

open Module Set Manifold Bundle
open scoped Manifold ContDiff ComplexConjugate Finset

namespace TopComb.GenusLocalization

open CircleSigns StageTangent StageLocalization ComplexProjectionBundle

/-! ### Conjugated coordinates -/

open Classical in
/-- The weight `i`, or `-i` if `i ∈ P`. -/
def signWeight (P : Set ℕ) (i : ℕ) : ℤ := if i ∈ P then -(i : ℤ) else i

open Classical in
/-- The identity of `ℂ`, or the conjugation if `i ∈ P`. -/
def conjOn (P : Set ℕ) (i : ℕ) : ℂ ≃ₗ[ℝ] ℂ :=
  if i ∈ P then Complex.conjAe.toLinearEquiv else .refl ℝ ℂ

theorem conjOn_of_mem {P : Set ℕ} {i : ℕ} (h : i ∈ P) (z : ℂ) : conjOn P i z = conj z := by
  rw [conjOn, ite_eq_left h]
  rfl

theorem conjOn_of_notMem {P : Set ℕ} {i : ℕ} (h : i ∉ P) (z : ℂ) : conjOn P i z = z := by
  rw [conjOn, ite_eq_right h]
  rfl

@[simp] theorem conjOn_conjOn (P : Set ℕ) (i : ℕ) (z : ℂ) : conjOn P i (conjOn P i z) = z := by
  by_cases h : i ∈ P
  · rw [conjOn_of_mem h, conjOn_of_mem h, Complex.conj_conj]
  · rw [conjOn_of_notMem h, conjOn_of_notMem h]

theorem signWeight_zero (P : Set ℕ) : signWeight P 0 = 0 := by
  rw [signWeight]
  split_ifs <;> simp

/-- The conjugation changes the weight. -/
theorem conjOn_signWeight (P : Set ℕ) (i : ℕ) (c : Circle) (z : ℂ) :
    conjOn P i (((c ^ signWeight P i : Circle) : ℂ) * z) =
      ((c ^ (i : ℤ) : Circle) : ℂ) * conjOn P i z := by
  by_cases h : i ∈ P
  · rw [conjOn_of_mem h, conjOn_of_mem h, signWeight, ite_eq_left h, map_mul, zpow_neg,
      Circle.coe_inv_eq_conj, Complex.conj_conj]
  · rw [conjOn_of_notMem h, conjOn_of_notMem h, signWeight, ite_eq_right h]

/-! ### Frames -/

variable {n : ℕ} {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M]
  [ChartedSpace HM M] [MulAction Circle M] [IsManifold IM 1 M] {E : CircleBundle M n}

/-- Every vector of `E_x` that is fixed by the conjugation is the image of a tangent vector. -/
theorem exists_tangent_of_op (T : TangentModel IM E) {x : M} {u : EuclideanSpace ℂ (Fin n)}
    (hu : u ∈ E.bundle.fiber x) (h : T.op u = u) : ∃ a : TangentSpace IM x, T.map ⟨x, a⟩ = u := by
  obtain ⟨a, b, hab⟩ := (T.mem_fiber x u).1 hu
  have h₁ := congrArg T.op hab
  rw [map_add, map_smulₛₗ, T.op_map, T.op_map, Complex.conj_I, neg_smul, h, ← hab] at h₁
  have h₂ : (2 : ℂ) • (Complex.I • T.map ⟨x, b⟩) = 0 := by
    linear_combination (norm := module) (-1 : ℂ) • h₁
  refine ⟨a, ?_⟩
  rw [← hab, (smul_eq_zero.1 h₂).resolve_left two_ne_zero, add_zero]

/-- **A weight frame given by a tangent model.** The coordinate `j` belongs to the part of the
weight `k_j ≥ 0` of `E_p`, conjugated if `k_j ∈ P`. For `i ≥ 1` the part of the weight `i` of
`L(e(v))` is `∑_{k_j = i} v_j b_j`, where `v_j` is replaced by its conjugate if `i ∈ P`. -/
structure IsTangentFrame (T : TangentModel IM E) (p : M) (P : Set ℕ) {q : ℕ} (k : Fin q → ℕ)
    (b : Fin q → EuclideanSpace ℂ (Fin n)) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : ((Fin q → ℂ) × F) ≃L[ℝ] EM) : Prop where
  isWeightFrame : IsWeightFrame IM (fun j ↦ signWeight P (k j)) p e
  coordProj_map : ∀ i : ℕ, 0 < i → ∀ v,
    coordProj E.weight {(i : ℤ)} (T.map (tangentAt IM p (e v))) =
      ∑ j with k j = i, conjOn P i (v.1 j) • b j

/-- The vectors of the weight `i` in the fibre of an equivariant bundle over a point. -/
def weightFiber (E : CircleBundle M n) (x : M) (i : ℤ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin n)) where
  carrier := {v | v ∈ E.bundle.fiber x ∧ ∀ l, E.weight l ≠ i → v l = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ ↦ rfl⟩
  add_mem' hv hw := ⟨Submodule.add_mem _ hv.1 hw.1, fun l hl ↦ by
    rw [PiLp.add_apply, hv.2 l hl, hw.2 l hl, add_zero]⟩
  smul_mem' c _ hv := ⟨Submodule.smul_mem _ c hv.1, fun l hl ↦ by
    rw [PiLp.smul_apply, hv.2 l hl, smul_zero]⟩

omit [IsManifold IM 1 M] [ChartedSpace HM M] in
theorem weightOp_of_mem {x : M} {i : ℤ} {v : EuclideanSpace ℂ (Fin n)}
    (hv : v ∈ weightFiber E x i) (c : Circle) :
    weightOp E.weight c v = ((c ^ i : Circle) : ℂ) • v := by
  ext l
  rw [weightOp_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hl : E.weight l = i
  · rw [hl]
  · rw [hv.2 l hl, mul_zero, mul_zero]

omit [IsManifold IM 1 M] [ChartedSpace HM M] in
/-- The projections to the parts of the weights preserve the fibre over a fixed point. -/
theorem isSplit_point {p : M} (hp : ∀ c : Circle, c • p = p) (A : Set ℤ)
    {v : EuclideanSpace ℂ (Fin n)} (hv : v ∈ E.bundle.fiber p) :
    coordProj E.weight A v ∈ E.bundle.fiber p := by
  let _ : MulAction Circle Unit :=
    { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  exact (E.pullback (.const Unit p) fun c _ ↦ (hp c).symm).isSplit_of_trivial
    (fun _ _ ↦ rfl) A () v hv

variable [FiniteDimensional ℝ EM]

/-- **The frame of a family of vectors.** Let `b_j ∈ E_p` be vectors of the weights `k_j ≥ 0`, such
that the `b_j` with `k_j = i` are linearly independent for `i ≥ 1` and the vectors
`z b_j + J(z b_j)` with `k_j = 0` are independent. If their number is half the dimension of `M`,
then they give a weight frame. -/
theorem exists_isTangentFrame_of_family (T : TangentModel IM E) {p : M}
    (hp : ∀ c : Circle, c • p = p) (P : Set ℕ) {q : ℕ} (hq : finrank ℝ EM = 2 * q)
    {k : Fin q → ℕ} {b : Fin q → EuclideanSpace ℂ (Fin n)}
    (hb : ∀ j, b j ∈ weightFiber E p (k j))
    (h₁ : ∀ i : ℕ, 0 < i → ∀ z : Fin q → ℂ, ∑ j with k j = i, z j • b j = 0 →
      ∀ j, k j = i → z j = 0)
    (h₀ : ∀ z : Fin q → ℂ, ∑ j with k j = 0, (z j • b j + T.op (z j • b j)) = 0 →
      ∀ j, k j = 0 → z j = 0)
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [Subsingleton F] :
    ∃ e : ((Fin q → ℂ) × F) ≃L[ℝ] EM, IsTangentFrame T p P k b e := by
  let L : EM →ₗ[ℝ] EuclideanSpace ℂ (Fin n) := T.fiberMap p
  have hL : Function.Injective L := (injective_iff_map_eq_zero _).2 fun v hv ↦ T.eq_zero p v hv
  let y (v : Fin q → ℂ) (j : Fin q) : EuclideanSpace ℂ (Fin n) := conjOn P (k j) (v j) • b j
  let Φ : (Fin q → ℂ) →ₗ[ℝ] EuclideanSpace ℂ (Fin n) :=
    { toFun := fun v ↦ ∑ j, (y v j + T.op (y v j))
      map_add' := fun v w ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [y, Pi.add_apply, map_add, add_smul]
        abel
      map_smul' := fun c v ↦ by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h : y (c • v) j = c • y v j := by
          simp only [y, Pi.smul_apply, map_smul]
          exact smul_assoc _ _ _
        rw [h, T.op_real_smul, RingHom.id_apply, smul_add] }
  have hyw (v : Fin q → ℂ) (j) : y v j ∈ weightFiber E p (k j) := Submodule.smul_mem _ _ (hb j)
  -- the parts of positive weights
  have hpart (i : ℕ) (hi : 0 < i) (v) :
      coordProj E.weight {(i : ℤ)} (Φ v) = ∑ j with k j = i, y v j := by
    change coordProj _ _ (∑ j, (y v j + T.op (y v j))) = _
    rw [map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h2 : coordProj E.weight {(i : ℤ)} (T.op (y v j)) = 0 := by
      have h3 : y v j = coordProj E.weight {(k j : ℤ)} (y v j) :=
        (coordProj_eq_self_iff.2 fun l hl ↦ (hyw v j).2 l hl).symm
      rw [h3, T.op_coordProj, coordProj_coordProj]
      refine PiLp.ext fun l ↦ coordProj_apply_notMem _ fun h ↦ ?_
      have h₃ : E.weight l = i := h.1
      have h₄ : -E.weight l = k j := h.2
      omega
    rw [map_add, h2, add_zero]
    split_ifs with h
    · exact coordProj_eq_self_iff.2 fun l hl ↦ (hyw v j).2 l (h ▸ hl)
    · refine PiLp.ext fun l ↦ ?_
      by_cases hl : E.weight l ∈ ({(i : ℤ)} : Set ℤ)
      · rw [coordProj_apply_mem _ hl]
        refine (hyw v j).2 l fun h3 ↦ h ?_
        have := (mem_singleton_iff.1 hl).symm.trans h3
        omega
      · exact coordProj_apply_notMem _ hl
  have hΦ : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have h2 (j) (hj : 0 < k j) : v j = 0 := by
      have h3 := hpart (k j) hj v
      rw [hv, map_zero] at h3
      refine (conjOn P (k j)).map_eq_zero_iff.1
        (h₁ (k j) hj (fun l ↦ conjOn P (k l) (v l)) h3.symm j rfl)
    have h3 : ∑ j with k j = 0, (y v j + T.op (y v j)) = 0 := by
      rw [Finset.sum_filter]
      refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hv
      split_ifs with h
      · rfl
      · simp only [y, h2 j (Nat.pos_of_ne_zero h), map_zero, zero_smul, add_zero]
    funext j
    rcases Nat.eq_zero_or_pos (k j) with hj | hj
    · exact (conjOn P (k j)).map_eq_zero_iff.1
        (h₀ (fun l ↦ conjOn P (k l) (v l)) h3 j hj)
    · exact h2 j hj
  have hop (v) : T.op (Φ v) = Φ v := by
    change T.op (∑ j, (y v j + T.op (y v j))) = ∑ j, (y v j + T.op (y v j))
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_add, T.op_op, add_comm]
  have hmem (v) : Φ v ∈ LinearMap.range L := by
    have h : ∑ j, (y v j + T.op (y v j)) ∈ E.bundle.fiber p := Submodule.sum_mem _ fun j _ ↦
      Submodule.add_mem _ (hyw v j).1 (T.op_mem p _ (hyw v j).1)
    obtain ⟨a, ha⟩ := exists_tangent_of_op T h (hop v)
    exact ⟨a, ha⟩
  let R := LinearEquiv.ofInjective L hL
  let e₁ : (Fin q → ℂ) →ₗ[ℝ] EM := R.symm.toLinearMap ∘ₗ Φ.codRestrict _ hmem
  have he₁ (v) : L (e₁ v) = Φ v := congrArg Subtype.val (R.apply_symm_apply ⟨Φ v, hmem v⟩)
  have hinj : Function.Injective e₁ := fun v w h ↦ hΦ (by rw [← he₁, h, he₁])
  let e₂ : (Fin q → ℂ) ≃ₗ[ℝ] EM := LinearEquiv.ofInjectiveOfFinrankEq e₁ hinj (by
    rw [finrank_pi_fintype, hq]
    simp [Complex.finrank_real_complex, mul_comm])
  let e₀ : ((Fin q → ℂ) × F) ≃ₗ[ℝ] (Fin q → ℂ) :=
    { toFun := Prod.fst
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun v ↦ (v, 0)
      left_inv := fun v ↦ Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ ↦ rfl }
  let e := (e₀.trans e₂).toContinuousLinearEquiv
  have he (v) : L (e v) = Φ v.1 := he₁ v.1
  refine ⟨e, ⟨⟨hp, fun c v ↦ hL ?_⟩, fun i hi v ↦ ?_⟩⟩
  · have h₂ : L (dAct IM c p (e v)) = weightOp E.weight c (L (e v)) := by
      refine Eq.trans ?_ (T.map_smul c p (e v))
      change T.map (tangentAt IM p (dAct IM c p (e v))) =
        T.map (tangentAt IM (c • p) (dAct IM c p (e v)))
      rw [hp]
    rw [h₂, he, he]
    change weightOp E.weight c (∑ j, (y v.1 j + T.op (y v.1 j))) =
      ∑ j, (y (fun j ↦ ((c ^ signWeight P (k j) : Circle) : ℂ) * v.1 j) j +
        T.op (y (fun j ↦ ((c ^ signWeight P (k j) : Circle) : ℂ) * v.1 j) j))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h₃ : y (fun j ↦ ((c ^ signWeight P (k j) : Circle) : ℂ) * v.1 j) j =
        weightOp E.weight c (y v.1 j) := by
      rw [weightOp_of_mem (hyw v.1 j)]
      change conjOn P (k j) (_ * v.1 j) • b j = _ • conjOn P (k j) (v.1 j) • b j
      rw [conjOn_signWeight, mul_smul]
    rw [h₃, map_add, T.op_weightOp]
  · refine (congrArg _ (he v)).trans ((hpart i hi v.1).trans (Finset.sum_congr rfl fun j hj ↦ ?_))
    change conjOn P (k j) (v.1 j) • b j = _
    rw [(Finset.mem_filter.1 hj).2]

/-- **The existence of weight frames.** Let `m` be a bound for the absolute values of the weights of
`E`, and let the dimension of `M` be `2 q`. At a fixed point there is a weight frame for which
`k_j ≤ m`, and for `i ≥ 1` the number of the `j` with `k_j = i` is the rank of the part of the
weight `i`. -/
theorem exists_isTangentFrame (T : TangentModel IM E) {p : M} (hp : ∀ c : Circle, c • p = p)
    (P : Set ℕ) {q : ℕ} (hq : finrank ℝ EM = 2 * q) {m : ℕ} (hm : ∀ l, |E.weight l| ≤ m)
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [Subsingleton F] :
    ∃ (k : Fin q → ℕ) (b : Fin q → EuclideanSpace ℂ (Fin n)) (e : ((Fin q → ℂ) × F) ≃L[ℝ] EM),
      IsTangentFrame T p P k b e ∧ (∀ j, k j ≤ m) ∧ ∀ i : Fin m,
        #{j | k j = i + 1} = finrank ℂ (weightFiber E p ((i + 1 : ℕ) : ℤ)) := by
  classical
  let L : EM →ₗ[ℝ] EuclideanSpace ℂ (Fin n) := T.fiberMap p
  have hL : Function.Injective L := (injective_iff_map_eq_zero _).2 fun v hv ↦ T.eq_zero p v hv
  let A (i : Fin m) := weightFiber E p ((i + 1 : ℕ) : ℤ)
  let r (i : Fin m) : ℕ := finrank ℂ (A i)
  let β (i : Fin m) : Basis (Fin (r i)) ℂ (A i) := finBasis ℂ (A i)
  let pr (i : Fin m) := coordProj E.weight {((i + 1 : ℕ) : ℤ)}
  have hpr (i : Fin m) (a : EM) : pr i (L a) ∈ A i := by
    refine ⟨isSplit_point hp _ (T.map_mem p a), fun l hl ↦ ?_⟩
    exact coordProj_apply_notMem _ hl
  -- the vectors of weight zero
  let Q : EM →ₗ[ℝ] ∀ i, A i := LinearMap.pi fun i ↦
    (((pr i).toLinearMap.restrictScalars ℝ).comp L).codRestrict ((A i).restrictScalars ℝ) (hpr i)
  let Z : Submodule ℝ EM := LinearMap.ker Q
  have hZ (a : Z) (l : Fin n) (hl : E.weight l ≠ 0) : L a l = 0 := by
    refine T.toRealStructure.apply_eq_zero (T.op_map _) (fun i hi ↦ ?_) hl
    by_cases him : i ≤ m
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j + 1 := ⟨i - 1, by omega⟩
      exact congrArg Subtype.val (congrFun a.2 (⟨j, by omega⟩ : Fin m))
    · refine PiLp.ext fun l ↦ coordProj_apply_notMem _ fun h ↦ him ?_
      have h₁ := (le_abs_self _).trans (hm l)
      rw [mem_singleton_iff.1 h] at h₁
      exact_mod_cast h₁
  have hQ : Function.Surjective Q := fun w ↦ by
    obtain ⟨a, ha⟩ := T.exists_coordProj_eq (k := fun i : Fin m ↦ (i : ℕ) + 1)
      (fun i j h ↦ Fin.ext (Nat.succ_injective h)) (fun _ ↦ Nat.succ_pos _) p
      (e := fun i ↦ (w i : EuclideanSpace ℂ (Fin n))) (fun i ↦ (w i).2.1) fun i ↦ (w i).2.2
    exact ⟨a, funext fun i ↦ Subtype.ext (ha i)⟩
  have hdim : 2 * ∑ i, r i + finrank ℝ Z = 2 * q := by
    rw [← hq, ← LinearMap.finrank_range_add_finrank_ker Q, LinearMap.range_eq_top.2 hQ,
      finrank_top, finrank_pi_fintype, Finset.mul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ (finrank_real_of_complex _).symm)
  let s := q - ∑ i, r i
  have hs : finrank ℝ Z = 2 * s := by omega
  let ζ : (Fin s → ℂ) ≃ₗ[ℝ] Z := LinearEquiv.ofFinrankEq _ _ (by
    rw [finrank_pi_fintype, hs]
    simp [Complex.finrank_real_complex, mul_comm])
  let κ := (Σ i : Fin m, Fin (r i)) ⊕ Fin s
  let κe : κ ≃ Fin q := Fintype.equivFinOfCardEq (by simp [κ]; omega)
  let k' : κ → ℕ := Sum.elim (fun x ↦ (x.1 : ℕ) + 1) fun _ ↦ 0
  let b' : κ → EuclideanSpace ℂ (Fin n) := Sum.elim (fun x ↦ (β x.1 x.2 : A x.1)) fun l ↦
    (2 : ℂ)⁻¹ • (L (ζ (Pi.single l 1)) - Complex.I • L (ζ (Pi.single l Complex.I)))
  have hLζ (z : Fin s → ℂ) : ∑ l, (z l • b' (.inr l) + T.op (z l • b' (.inr l))) = L (ζ z) := by
    have h₁ (l : Fin s) (c : ℂ) : c • b' (.inr l) + T.op (c • b' (.inr l)) =
        L (ζ (Pi.single l c)) := by
      have h₂ : (Pi.single l c : Fin s → ℂ) =
          c.re • (Pi.single l 1 : Fin s → ℂ) + c.im • (Pi.single l Complex.I : Fin s → ℂ) := by
        rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
        congr 1
        simp [Complex.re_add_im]
      have h₃ (a : EM) : T.op (L a) = L a := T.op_map _
      have h₅ : L (ζ (c.re • (Pi.single l 1 : Fin s → ℂ) + c.im • (Pi.single l Complex.I :
          Fin s → ℂ))) = c.re • L (ζ (Pi.single l 1)) + c.im • L (ζ (Pi.single l Complex.I)) := by
        rw [map_add, Submodule.coe_add, map_add, map_smul, map_smul, Submodule.coe_smul,
          Submodule.coe_smul, map_smul, map_smul]
      rw [h₂, h₅]
      have h₆ := h₃ (ζ (Pi.single l 1))
      have h₇ := h₃ (ζ (Pi.single l Complex.I))
      change c • (2 : ℂ)⁻¹ • (L (ζ (Pi.single l 1)) - Complex.I • L (ζ (Pi.single l Complex.I))) +
        T.op (c • (2 : ℂ)⁻¹ • (L (ζ (Pi.single l 1)) -
          Complex.I • L (ζ (Pi.single l Complex.I)))) = _
      generalize L (ζ (Pi.single l 1)) = u at h₆ ⊢
      generalize L (ζ (Pi.single l Complex.I)) = v at h₇ ⊢
      rw [map_smulₛₗ T.op, map_smulₛₗ T.op, map_sub T.op, map_smulₛₗ T.op, h₆, h₇]
      ext i
      obtain ⟨x, y⟩ := c
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, map_inv₀,
        map_ofNat, Complex.conj_I, Complex.real_smul, Complex.mk_eq_add_mul_I, map_add, map_mul,
        Complex.conj_ofReal]
      linear_combination (-(y : ℂ) * v i) * Complex.I_mul_I
    have h₄ : z = ∑ l, Pi.single l (z l) := (Finset.univ_sum_single z).symm
    conv_rhs => rw [h₄, map_sum]
    rw [Submodule.coe_sum, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ h₁ l (z l)
  have hsum (g : κ → EuclideanSpace ℂ (Fin n)) (i : ℕ) :
      ∑ j with k' (κe.symm j) = i, g (κe.symm j) =
        ∑ a : Fin m, (if (a : ℕ) + 1 = i then ∑ l, g (.inl ⟨a, l⟩) else 0) +
          if 0 = i then ∑ l, g (.inr l) else 0 := by
    rw [Finset.sum_filter, κe.symm.sum_comp fun x ↦ if k' x = i then g x else 0,
      Fintype.sum_sum_type, Fintype.sum_sigma]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs with h
      · exact Finset.sum_congr rfl fun l _ ↦ ite_eq_left h
      · exact Finset.sum_eq_zero fun l _ ↦ ite_eq_right h
    · split_ifs with h
      · exact Finset.sum_congr rfl fun l _ ↦ ite_eq_left h
      · exact Finset.sum_eq_zero fun l _ ↦ ite_eq_right h
  have hb (j) : b' (κe.symm j) ∈ weightFiber E p (k' (κe.symm j)) := by
    generalize κe.symm j = x
    rcases x with x | x
    · exact (β x.1 x.2).2
    · refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ?_)) <;>
        exact ⟨T.map_mem _ _, hZ _⟩
  have hb₁ (i : ℕ) (hi : 0 < i) (z : Fin q → ℂ)
      (hz : ∑ j with k' (κe.symm j) = i, z j • b' (κe.symm j) = 0) (j) (hj : k' (κe.symm j) = i) :
      z j = 0 := by
    obtain ⟨x, rfl⟩ := κe.surjective j
    have h₁ := (hsum (fun x ↦ z (κe x) • b' x) i).symm.trans
      ((Finset.sum_congr rfl fun j _ ↦ by simp).trans hz)
    rw [ite_eq_right hi.ne, add_zero] at h₁
    rw [κe.symm_apply_apply] at hj
    rcases x with ⟨a, l⟩ | l
    · have ha : (a : ℕ) + 1 = i := hj
      rw [Finset.sum_eq_single a (fun c _ hc ↦ ite_eq_right fun h ↦ hc (Fin.ext (by omega)))
        fun h ↦ absurd (Finset.mem_univ a) h, ite_eq_left ha] at h₁
      refine Fintype.linearIndependent_iff.1 (β a).linearIndependent
        (fun l ↦ z (κe (.inl ⟨a, l⟩))) (Subtype.ext ?_) l
      rw [Submodule.coe_sum]
      exact h₁
    · exact absurd hj hi.ne
  have hb₀ (z : Fin q → ℂ) (hz : ∑ j with k' (κe.symm j) = 0,
      (z j • b' (κe.symm j) + T.op (z j • b' (κe.symm j))) = 0) (j) (hj : k' (κe.symm j) = 0) :
      z j = 0 := by
    obtain ⟨x, rfl⟩ := κe.surjective j
    have h₁ := (hsum (fun x ↦ z (κe x) • b' x + T.op (z (κe x) • b' x)) 0).symm.trans
      ((Finset.sum_congr rfl fun j _ ↦ by simp).trans hz)
    rw [ite_eq_left rfl, Finset.sum_eq_zero fun a _ ↦ ite_eq_right (Nat.succ_ne_zero _), zero_add,
      hLζ fun l ↦ z (κe (.inr l))] at h₁
    rw [κe.symm_apply_apply] at hj
    rcases x with ⟨a, l⟩ | l
    · exact absurd hj (Nat.succ_ne_zero _)
    · have h₂ : ζ (fun l ↦ z (κe (.inr l))) = 0 :=
        Subtype.ext (hL (h₁.trans (map_zero L).symm))
      exact congrFun (ζ.map_eq_zero_iff.1 h₂) l
  obtain ⟨e, he⟩ := exists_isTangentFrame_of_family T hp P hq (k := k' ∘ κe.symm)
    (b := b' ∘ κe.symm) hb hb₁ hb₀ F
  refine ⟨_, _, e, he, fun j ↦ ?_, fun i ↦ ?_⟩
  · change k' (κe.symm j) ≤ m
    generalize κe.symm j = x
    rcases x with x | x
    · exact x.1.2
    · exact Nat.zero_le _
  · rw [Finset.card_filter]
    refine (κe.symm.sum_comp fun x ↦ if k' x = i + 1 then 1 else 0).trans ?_
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp [k', r, A]
    · intro a _ ha
      refine Finset.sum_eq_zero fun l _ ↦ ite_eq_right fun h ↦ ha (Fin.ext ?_)
      exact Nat.succ_injective h
    · exact fun h ↦ absurd (Finset.mem_univ i) h

end TopComb.GenusLocalization
