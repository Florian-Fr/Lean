module

public import TopComb.TransformationGroups.BasicExamples.SymmetricProducts
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Topology.FiberBundle.Trivialization

/-!
# Symmetric products of the circle

The multiplication `(z₁, …, zₙ) ↦ z₁ ⋯ zₙ` induces a map `d : SPⁿ(S¹) → S¹`
(`TopComb.symmetricProductDet`).

* `TopComb.affinePermutationGroup n`: the group `Γ` of the transformations `x ↦ (x_{σ i} + mᵢ)ᵢ` of
  `N = {x ∈ ℝⁿ | ∑ xᵢ = 0}`, with a permutation `σ` and integers `mᵢ` with `∑ mᵢ = 0`.
* `TopComb.isOrbitFundamentalDomain_circleAlcove`: the simplex of the `x ∈ N` with
  `x₁ ≥ x₂ ≥ … ≥ xₙ ≥ x₁ - 1` is a fundamental domain of `Γ`.
* `TopComb.affinePermutationQuotientHomeomorph`, `TopComb.circleAlcoveHomeomorph`: the fibre
  `d⁻¹(1)` is homeomorphic to `N/Γ` and to this simplex.
* `TopComb.exists_trivialization_symmetricProductDet`: `d` is a fibre bundle with fibre `d⁻¹(1)`.

This is a part of Exercise 11 of I.(2.19) of T. tom Dieck, *Transformation Groups*.
-/

@[expose] public section

open Set Topology MulAction

namespace TopComb

variable {n : ℕ}

/-! ### The map to the circle -/

/-- The map `SPⁿ(S¹) → S¹` induced by the multiplication `(z₁, …, zₙ) ↦ z₁ ⋯ zₙ`. -/
noncomputable def symmetricProductDet (n : ℕ) : SymmetricProduct (Fin n) Circle → Circle :=
  Quotient.lift (fun z : Fin n → Circle => ∏ i, z i) fun z w h => by
    obtain ⟨σ, rfl⟩ := SymmetricProduct.mk_eq_mk_iff.1 (Quotient.sound h)
    exact Equiv.prod_comp σ w

@[simp]
theorem symmetricProductDet_mk (z : Fin n → Circle) :
    symmetricProductDet n (.mk z) = ∏ i, z i :=
  rfl

theorem continuous_symmetricProductDet : Continuous (symmetricProductDet n) :=
  SymmetricProduct.isQuotientMap_mk.continuous_iff.2
    (show Continuous fun z : Fin n → Circle => ∏ i, z i by fun_prop)

instance : T2Space (SymmetricProduct (Fin n) Circle) :=
  have : T2Space (orbitRel.Quotient (ConjAct (Matrix.unitaryGroup (Fin n) ℂ))
    (Matrix.unitaryGroup (Fin n) ℂ)) := t2Space_quotient_conjAct _
  (symmetricProductCircleHomeomorph (Fin n)).symm.t2Space

/-! ### The group acting on the hyperplane `∑ xᵢ = 0` -/

/-- The hyperplane `N = {x ∈ ℝⁿ | ∑ xᵢ = 0}`. -/
abbrev ZeroSumHyperplane (n : ℕ) : Type := {x : Fin n → ℝ // ∑ i, x i = 0}

/-- The group of the transformations `x ↦ (x_{σ i} + mᵢ)ᵢ` of `N`, for permutations `σ` and
integers `mᵢ` with `∑ mᵢ = 0`. -/
def affinePermutationGroup (n : ℕ) : Subgroup (Equiv.Perm (ZeroSumHyperplane n)) where
  carrier := {f | ∃ (σ : Equiv.Perm (Fin n)) (m : Fin n → ℤ), ∑ i, m i = 0 ∧
    ∀ x i, (f x).1 i = x.1 (σ i) + m i}
  one_mem' := ⟨1, 0, by simp, fun x i => by simp⟩
  mul_mem' := by
    rintro f g ⟨σ, m, hm, hf⟩ ⟨τ, l, hl, hg⟩
    refine ⟨τ * σ, fun i => l (σ i) + m i, ?_, fun x i => ?_⟩
    · rw [Finset.sum_add_distrib, hm, Equiv.sum_comp σ l, hl, add_zero]
    · rw [Equiv.Perm.mul_apply, hf, hg]; push_cast; exact add_assoc _ _ _
  inv_mem' := by
    rintro f ⟨σ, m, hm, hf⟩
    refine ⟨σ⁻¹, fun i => -m (σ⁻¹ i), ?_, fun x i => ?_⟩
    · rw [Finset.sum_neg_distrib, Equiv.sum_comp σ⁻¹ m, hm, neg_zero]
    · have := hf (f⁻¹ x) (σ⁻¹ i)
      rw [show f (f⁻¹ x) = x from f.apply_symm_apply x,
        show σ (σ⁻¹ i) = i from σ.apply_symm_apply i] at this
      rw [this]; push_cast; ring

theorem mem_orbit_affinePermutationGroup_iff {x y : ZeroSumHyperplane n} :
    y ∈ orbit (affinePermutationGroup n) x ↔
      ∃ (σ : Equiv.Perm (Fin n)) (m : Fin n → ℤ), ∀ i, y.1 i = x.1 (σ i) + m i := by
  constructor
  · rintro ⟨⟨f, σ, m, -, hf⟩, rfl⟩
    exact ⟨σ, m, hf x⟩
  · rintro ⟨σ, m, h⟩
    have hm : ∑ i, m i = 0 := by
      have h1 : ∑ i, y.1 i = ∑ i, x.1 (σ i) + ∑ i, (m i : ℝ) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => h i
      rw [y.2, Equiv.sum_comp σ x.1, x.2, zero_add] at h1
      exact_mod_cast h1.symm
    have hm' : ∑ i, (m i : ℝ) = 0 := by exact_mod_cast hm
    let f : Equiv.Perm (ZeroSumHyperplane n) :=
      { toFun := fun x => ⟨fun i => x.1 (σ i) + m i, by
          rw [Finset.sum_add_distrib, Equiv.sum_comp σ x.1, x.2, hm', add_zero]⟩
        invFun := fun x => ⟨fun i => x.1 (σ⁻¹ i) - m (σ⁻¹ i), by
          rw [Finset.sum_sub_distrib, Equiv.sum_comp σ⁻¹ x.1, x.2,
            Equiv.sum_comp σ⁻¹ fun i => (m i : ℝ), hm', sub_zero]⟩
        left_inv := fun x => Subtype.ext (funext fun i => by simp)
        right_inv := fun x => Subtype.ext (funext fun i => by simp) }
    exact ⟨⟨f, σ, m, hm, fun _ _ => rfl⟩, Subtype.ext (funext fun i => (h i).symm)⟩

/-- The simplex `x₁ ≥ x₂ ≥ … ≥ xₙ ≥ x₁ - 1` in the hyperplane `∑ xᵢ = 0`. -/
def circleAlcove (n : ℕ) : Set (ZeroSumHyperplane n) :=
  {x | Antitone x.1 ∧ ∀ i j, x.1 i ≤ x.1 j + 1}

theorem exists_mem_circleAlcove (x : ZeroSumHyperplane n) :
    ∃ y ∈ circleAlcove n, y ∈ orbit (affinePermutationGroup n) x := by
  classical
  let u : Fin n → ℝ := fun i => Int.fract (x.1 i)
  let ρ := Tuple.sortDesc u
  have hρ : Antitone (u ∘ ρ) := Tuple.antitone_sortDesc u
  have hu0 : ∀ i, 0 ≤ u i := fun i => Int.fract_nonneg _
  have hu1 : ∀ i, u i < 1 := fun i => Int.fract_lt_one _
  have hK : ∑ i, u i = ((-∑ i, ⌊x.1 i⌋ : ℤ) : ℝ) := by
    simp only [u, Int.fract, Finset.sum_sub_distrib, x.2]; push_cast; ring
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (-∑ i, ⌊x.1 i⌋ : ℤ) = k := Int.eq_ofNat_of_zero_le (by
    have : (0 : ℝ) ≤ ((-∑ i, ⌊x.1 i⌋ : ℤ) : ℝ) := hK ▸ Finset.sum_nonneg fun i _ => hu0 i
    exact_mod_cast this)
  rw [hk, Int.cast_natCast] at hK
  have hkn : k ≤ n := by
    have : (k : ℝ) ≤ n := by
      rw [← hK]
      refine (Finset.sum_le_sum fun i _ => (hu1 i).le).trans (by simp)
    exact_mod_cast this
  let e : Fin n → ℤ := fun i => if (i : ℕ) < k then 1 else 0
  have he : ∑ i, (e i : ℝ) = k := by
    have h1 : ∑ i, e i = k := by
      simp only [e, Finset.sum_boole]
      rw [Fin.card_filter_val_lt, min_eq_right hkn]
    exact_mod_cast h1
  let w : Fin n → ℝ := fun i => u (ρ i) - e i
  have hw : ∑ i, w i = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp ρ u, hK, he, sub_self]
  have hw1 : ∀ i j, w i ≤ w j + 1 := by
    intro i j
    have h1 := hu1 (ρ i)
    have h2 := hu0 (ρ j)
    by_cases hi : (i : ℕ) < k <;> by_cases hj : (j : ℕ) < k <;>
      simp only [w, e, hi, hj, ite_true, ite_false, Int.cast_one, Int.cast_zero]
    · linarith
    · linarith
    · have : u (ρ i) ≤ u (ρ j) := hρ (Fin.le_def.2 (by omega))
      linarith
    · linarith
  let τ := Tuple.sortDesc w
  refine ⟨⟨w ∘ τ, (Equiv.sum_comp τ w).trans hw⟩, ⟨Tuple.antitone_sortDesc w,
    fun i j => hw1 _ _⟩, mem_orbit_affinePermutationGroup_iff.2
    ⟨ρ * τ, fun i => -⌊x.1 (ρ (τ i))⌋ - e (τ i), fun i => ?_⟩⟩
  simp only [w, u, Int.fract, Function.comp_apply, Equiv.Perm.mul_apply]
  push_cast; ring

theorem eq_of_mem_circleAlcove {x y : ZeroSumHyperplane n} (hx : x ∈ circleAlcove n)
    (hy : y ∈ circleAlcove n) (h : y ∈ orbit (affinePermutationGroup n) x) : x = y := by
  classical
  obtain ⟨σ, m, h⟩ := mem_orbit_affinePermutationGroup_iff.1 h
  have hm : ∑ i, m i = 0 := by
    have h1 : ∑ i, y.1 i = ∑ i, x.1 (σ i) + ∑ i, (m i : ℝ) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => h i
    rw [y.2, Equiv.sum_comp σ x.1, x.2, zero_add] at h1
    exact_mod_cast h1.symm
  obtain hn | hn := isEmpty_or_nonempty (Fin n)
  · exact Subtype.ext (funext fun i => hn.elim i)
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min x.1
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min y.1
  -- for a function `φ` the differences `φ(yᵢ) - φ(x_{σ i})` are multiples of `mᵢ`
  have key : ∀ φ : ℝ → ℤ, ∃ c : ℤ, ∀ i, φ (y.1 i) - φ (x.1 (σ i)) = m i * c := by
    intro φ
    have hx1 : ∀ i, x.1 i ≤ x.1 i₀ + 1 := fun i => hx.2 i i₀
    have hy1 : ∀ i, y.1 i ≤ y.1 j₀ + 1 := fun i => hy.2 i j₀
    have hzero : (∀ i, m i = 0) → ∃ c : ℤ, ∀ i, φ (y.1 i) - φ (x.1 (σ i)) = m i * c := fun h0 =>
      ⟨0, fun i => by rw [h i, h0 i]; simp⟩
    obtain hlt | heq | hlt := lt_trichotomy (x.1 i₀) (y.1 j₀)
    · refine hzero fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => ?_).1 hm i
        (Finset.mem_univ i)
      have : (-1 : ℝ) < m i := by linarith [h i, hx1 (σ i), hj₀ i]
      have : -1 < m i := by exact_mod_cast this
      omega
    · refine ⟨φ (x.1 i₀ + 1) - φ (x.1 i₀), fun i => ?_⟩
      have h1 : (-1 : ℝ) ≤ m i := by linarith [h i, hx1 (σ i), hj₀ i]
      have h2 : (m i : ℝ) ≤ 1 := by linarith [h i, hy1 i, hi₀ (σ i)]
      have h1' : -1 ≤ m i := by exact_mod_cast h1
      have h2' : m i ≤ 1 := by exact_mod_cast h2
      obtain hmi | hmi | hmi : m i = -1 ∨ m i = 0 ∨ m i = 1 := by omega
      · have hi := h i
        rw [hmi] at hi ⊢
        push_cast at hi
        have e1 : x.1 (σ i) = x.1 i₀ + 1 := le_antisymm (hx1 _) (by linarith [hj₀ i])
        have e2 : y.1 i = x.1 i₀ := by linarith
        rw [e1, e2]; ring
      · rw [h i, hmi]; simp
      · have hi := h i
        rw [hmi] at hi ⊢
        push_cast at hi
        have e1 : x.1 (σ i) = x.1 i₀ := le_antisymm (by linarith [hy1 i]) (hi₀ _)
        have e2 : y.1 i = x.1 i₀ + 1 := by linarith
        rw [e1, e2]; ring
    · refine hzero fun i => neg_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
        (f := fun i => -m i) fun i _ => ?_).1 (by simp [hm]) i (Finset.mem_univ i))
      have : (m i : ℝ) < 1 := by linarith [h i, hy1 i, hi₀ (σ i)]
      have : m i < 1 := by exact_mod_cast this
      omega
  have hcount : ∀ a, Function.occCount x.1 a = Function.occCount y.1 a := by
    intro a
    obtain ⟨c, hc⟩ := key fun t => if t = a then 1 else 0
    have h1 : ∑ i, ((if y.1 i = a then 1 else 0) - (if x.1 (σ i) = a then 1 else 0) : ℤ) = 0 := by
      rw [Finset.sum_congr rfl fun i _ => hc i, ← Finset.sum_mul, hm, zero_mul]
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ fun i => if x.1 i = a then (1 : ℤ) else 0] at h1
    rw [Function.occCount_eq_sum, Function.occCount_eq_sum]
    exact_mod_cast (sub_eq_zero.1 h1).symm
  obtain ⟨τ, hτ⟩ := Function.exists_perm_of_occCount_eq hcount
  refine Subtype.ext ?_
  have := Tuple.unique_antitone (f := y.1) (σ := τ) (τ := 1) (by rw [hτ]; exact hx.1) hy.1
  rw [← hτ, this]; rfl

/-- The simplex `x₁ ≥ x₂ ≥ … ≥ xₙ ≥ x₁ - 1` is a fundamental domain for the action of `Γ` on `N`. -/
theorem isOrbitFundamentalDomain_circleAlcove (n : ℕ) :
    IsOrbitFundamentalDomain (affinePermutationGroup n) (circleAlcove n) :=
  isOrbitFundamentalDomain_iff.2 fun x => by
    obtain ⟨y, hy, hyx⟩ := exists_mem_circleAlcove x
    refine ⟨y, ⟨hy, hyx⟩, fun z ⟨hz, hzx⟩ => (eq_of_mem_circleAlcove hy hz ?_).symm⟩
    rwa [orbit_eq_iff.2 hyx]

/-! ### The fibre of the map to the circle -/

/-- The fibre `d⁻¹(1)` of `d : SPⁿ(S¹) → S¹`. -/
abbrev SymmetricProductDetFiber (n : ℕ) : Type :=
  {s : SymmetricProduct (Fin n) Circle // symmetricProductDet n s = 1}

theorem circleExp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Circle.exp (∑ i ∈ s, f i) = ∏ i ∈ s, Circle.exp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, Circle.exp_add, ih]

theorem continuous_zeroSumHyperplane_apply (i : Fin n) :
    Continuous fun x : ZeroSumHyperplane n => x.1 i :=
  (continuous_apply i).comp continuous_subtype_val

/-- The map `N → d⁻¹(1)`, `(x₁, …, xₙ) ↦ [exp 2πi x₁, …, exp 2πi xₙ]`. -/
noncomputable def expFiberMap (x : ZeroSumHyperplane n) : SymmetricProductDetFiber n :=
  ⟨.mk fun i => Circle.exp (2 * Real.pi * x.1 i), by
    rw [symmetricProductDet_mk, ← circleExp_sum, ← Finset.mul_sum, x.2, mul_zero,
      Circle.exp_zero]⟩

theorem continuous_expFiberMap : Continuous (expFiberMap : ZeroSumHyperplane n → _) :=
  Continuous.subtype_mk (SymmetricProduct.isQuotientMap_mk.continuous.comp
    (continuous_pi fun i => Circle.exp.continuous.comp
      ((continuous_zeroSumHyperplane_apply i).const_mul _))) _

theorem expFiberMap_eq_iff {x y : ZeroSumHyperplane n} :
    expFiberMap y = expFiberMap x ↔ y ∈ orbit (affinePermutationGroup n) x := by
  rw [mem_orbit_affinePermutationGroup_iff, Subtype.ext_iff]
  refine SymmetricProduct.mk_eq_mk_iff.trans (exists_congr fun σ => ?_)
  rw [funext_iff]
  refine Iff.trans ?_ (Classical.skolem (p := fun i (k : ℤ) => y.1 i = x.1 (σ i) + k))
  refine forall_congr' fun i => ?_
  rw [Function.comp_apply, eq_comm, Circle.exp_eq_exp]
  refine exists_congr fun m => ?_
  have : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [mul_comm (m : ℝ), ← mul_add, mul_right_inj' this]

theorem expFiberMap_surjective : Function.Surjective (expFiberMap : ZeroSumHyperplane n → _) := by
  classical
  rintro ⟨s, hs⟩
  obtain ⟨z, rfl⟩ := SymmetricProduct.mk_surjective s
  rw [symmetricProductDet_mk] at hs
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let t : Fin n → ℝ := fun i => Complex.arg (z i) / (2 * Real.pi)
  have ht : ∀ i, Circle.exp (2 * Real.pi * t i) = z i := fun i => by
    rw [mul_div_cancel₀ _ hpi, Circle.exp_arg]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∑ i, t i = m := by
    have h1 : Circle.exp (2 * Real.pi * ∑ i, t i) = Circle.exp 0 := by
      rw [Finset.mul_sum, circleExp_sum, Finset.prod_congr rfl fun i _ => ht i, hs,
        Circle.exp_zero]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    refine ⟨m, mul_left_cancel₀ hpi ?_⟩
    rw [hm]; ring
  obtain hn | ⟨⟨i₀⟩⟩ := isEmpty_or_nonempty (Fin n)
  · exact ⟨⟨fun _ => 0, by simp⟩, Subtype.ext
      (congrArg SymmetricProduct.mk (funext fun i => hn.elim i))⟩
  refine ⟨⟨fun i => t i - if i = i₀ then (m : ℝ) else 0, by simp [hm]⟩,
    Subtype.ext (congrArg SymmetricProduct.mk (funext fun i => ?_))⟩
  change Circle.exp (2 * Real.pi * (t i - if i = i₀ then (m : ℝ) else 0)) = z i
  rw [← ht i, Circle.exp_eq_exp]
  split_ifs
  · exact ⟨-m, by push_cast; ring⟩
  · exact ⟨0, by push_cast; ring⟩

theorem isCompact_circleAlcove (n : ℕ) : IsCompact (circleAlcove n) := by
  have hcl : IsClosed (circleAlcove n) := by
    have : circleAlcove n = (⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), {x | x.1 j ≤ x.1 i}) ∩
        ⋂ (i : Fin n) (j : Fin n), {x | x.1 i ≤ x.1 j + 1} := by
      ext x; simp [circleAlcove, Antitone]
    rw [this]
    refine .inter (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_)
      (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
    · exact isClosed_le (continuous_zeroSumHyperplane_apply j)
        (continuous_zeroSumHyperplane_apply i)
    · exact isClosed_le (continuous_zeroSumHyperplane_apply i)
        ((continuous_zeroSumHyperplane_apply j).add continuous_const)
  have hN : IsClosedEmbedding (Subtype.val : ZeroSumHyperplane n → Fin n → ℝ) :=
    (isClosed_eq (f := fun x : Fin n → ℝ => ∑ i, x i) (by fun_prop)
      continuous_const).isClosedEmbedding_subtypeVal
  rw [hN.isCompact_iff]
  refine (isCompact_Icc (a := fun _ : Fin n => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset
    (hN.isClosedMap _ hcl) ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨fun i => ?_, fun i => ?_⟩
  · obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (f := fun _ => (0 : ℝ))
      (g := x.1) ⟨i, Finset.mem_univ i⟩ (by rw [x.2]; simp)
    change (-1 : ℝ) ≤ x.1 i
    linarith [hx.2 j i]
  · obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (f := x.1)
      (g := fun _ => (0 : ℝ)) ⟨i, Finset.mem_univ i⟩ (by rw [x.2]; simp)
    change x.1 i ≤ (1 : ℝ)
    linarith [hx.2 i j]

/-- The simplex `x₁ ≥ x₂ ≥ … ≥ xₙ ≥ x₁ - 1` is homeomorphic to the fibre `d⁻¹(1)`. -/
noncomputable def circleAlcoveHomeomorph (n : ℕ) :
    circleAlcove n ≃ₜ SymmetricProductDetFiber n :=
  haveI := isCompact_iff_compactSpace.1 (isCompact_circleAlcove n)
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun x : circleAlcove n => expFiberMap x.1) ⟨fun x y h =>
      Subtype.ext (eq_of_mem_circleAlcove y.2 x.2 (expFiberMap_eq_iff.1 h)).symm, fun s => by
        obtain ⟨x, rfl⟩ := expFiberMap_surjective s
        obtain ⟨y, hy, hyx⟩ := exists_mem_circleAlcove x
        exact ⟨⟨y, hy⟩, expFiberMap_eq_iff.2 hyx⟩⟩)
    (continuous_expFiberMap.comp continuous_subtype_val)

theorem circleAlcoveHomeomorph_apply (x : circleAlcove n) :
    circleAlcoveHomeomorph n x = expFiberMap x.1 :=
  rfl

theorem isQuotientMap_expFiberMap : IsQuotientMap (expFiberMap : ZeroSumHyperplane n → _) :=
  .of_comp continuous_subtype_val continuous_expFiberMap
    (circleAlcoveHomeomorph n).isQuotientMap

/-- The orbit space `N/Γ` is homeomorphic to the fibre `d⁻¹(1)`. -/
noncomputable def affinePermutationQuotientHomeomorph (n : ℕ) :
    orbitRel.Quotient (affinePermutationGroup n) (ZeroSumHyperplane n) ≃ₜ
      SymmetricProductDetFiber n :=
  orbitSpaceHomeomorph expFiberMap isQuotientMap_expFiberMap fun _ _ => expFiberMap_eq_iff

theorem affinePermutationQuotientHomeomorph_mk (x : ZeroSumHyperplane n) :
    affinePermutationQuotientHomeomorph n (Quotient.mk _ x) = expFiberMap x :=
  rfl

/-! ### Local triviality -/

/-- The multiplication `(w, [z₁, …, zₙ]) ↦ [w z₁, …, w zₙ]`. -/
noncomputable def circleMulSymmetricProduct (w : Circle) (s : SymmetricProduct (Fin n) Circle) :
    SymmetricProduct (Fin n) Circle :=
  SymmetricProduct.congr (Homeomorph.mulLeft w) s

theorem circleMulSymmetricProduct_mk (w : Circle) (z : Fin n → Circle) :
    circleMulSymmetricProduct w (.mk z) = .mk fun i => w * z i :=
  rfl

theorem continuous_circleMulSymmetricProduct : Continuous
    fun p : Circle × SymmetricProduct (Fin n) Circle => circleMulSymmetricProduct p.1 p.2 := by
  have h : IsQuotientMap (Prod.map id SymmetricProduct.mk :
      Circle × (Fin n → Circle) → Circle × SymmetricProduct (Fin n) Circle) := by
    refine IsClosedMap.isQuotientMap (Continuous.isClosedMap ?_) ?_
      (Function.surjective_id.prodMap SymmetricProduct.mk_surjective)
    all_goals exact continuous_id.prodMap SymmetricProduct.isQuotientMap_mk.continuous
  refine h.continuous_iff.2 ?_
  change Continuous fun p : Circle × (Fin n → Circle) => SymmetricProduct.mk fun i => p.1 * p.2 i
  exact SymmetricProduct.isQuotientMap_mk.continuous.comp (by fun_prop)

theorem circleMulSymmetricProduct_inv_mul (w : Circle) (s : SymmetricProduct (Fin n) Circle) :
    circleMulSymmetricProduct w⁻¹ (circleMulSymmetricProduct w s) = s := by
  obtain ⟨z, rfl⟩ := SymmetricProduct.mk_surjective s
  simp [circleMulSymmetricProduct_mk]

theorem symmetricProductDet_circleMul (w : Circle) (s : SymmetricProduct (Fin n) Circle) :
    symmetricProductDet n (circleMulSymmetricProduct w s) = w ^ n * symmetricProductDet n s := by
  obtain ⟨z, rfl⟩ := SymmetricProduct.mk_surjective s
  simp [circleMulSymmetricProduct_mk, Finset.prod_mul_distrib]

/-- Near every point of the circle there is a continuous `n`-th root. -/
theorem exists_continuousOn_circle_root (hn : n ≠ 0) (w₀ : Circle) :
    ∃ (U : Set Circle) (r : Circle → Circle), IsOpen U ∧ w₀ ∈ U ∧ ContinuousOn r U ∧
      ∀ w, r w ^ n = w := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  refine ⟨{w | ((w / w₀ : Circle) : ℂ) ∈ Complex.slitPlane},
    fun w => Circle.exp (Complex.arg ((w / w₀ : Circle) : ℂ) / n) *
      Circle.exp (Complex.arg w₀ / n), ?_, ?_, ?_, fun w => ?_⟩
  · exact Complex.isOpen_slitPlane.preimage (by fun_prop)
  · simp
  · refine ContinuousOn.mul (Circle.exp.continuous.comp_continuousOn (ContinuousOn.div_const
      (fun w hw => ?_) _)) continuousOn_const
    exact (ContinuousAt.comp (f := fun w : Circle => ((w / w₀ : Circle) : ℂ))
      (Complex.continuousAt_arg hw) (by fun_prop)).continuousWithinAt
  · rw [mul_pow, ← Circle.exp_natCast_mul, ← Circle.exp_natCast_mul, mul_div_cancel₀ _ hn',
      mul_div_cancel₀ _ hn', Circle.exp_arg, Circle.exp_arg, div_mul_cancel]

/-- The map `d : SPⁿ(S¹) → S¹` is a fibre bundle with fibre `d⁻¹(1)`. -/
theorem exists_trivialization_symmetricProductDet (hn : n ≠ 0) (w₀ : Circle) :
    ∃ e : Bundle.Trivialization (SymmetricProductDetFiber n) (symmetricProductDet n),
      w₀ ∈ e.baseSet := by
  obtain ⟨U, r, hU, hw₀, hr, hrn⟩ := exists_continuousOn_circle_root hn w₀
  let g : SymmetricProduct (Fin n) Circle → SymmetricProductDetFiber n := fun s =>
    ⟨circleMulSymmetricProduct (r (symmetricProductDet n s))⁻¹ s, by
      rw [symmetricProductDet_circleMul, inv_pow, hrn, inv_mul_cancel]⟩
  let k : Circle × SymmetricProductDetFiber n → SymmetricProduct (Fin n) Circle := fun p =>
    circleMulSymmetricProduct (r p.1) p.2.1
  have hk : ∀ p, symmetricProductDet n (k p) = p.1 := fun p => by
    rw [symmetricProductDet_circleMul, hrn, p.2.2, mul_one]
  have hkg : ∀ s, k (symmetricProductDet n s, g s) = s := fun s => by
    have := circleMulSymmetricProduct_inv_mul (r (symmetricProductDet n s))⁻¹ s
    rwa [inv_inv] at this
  have hgk : ∀ p, g (k p) = p.2 := fun p => by
    refine Subtype.ext ?_
    change circleMulSymmetricProduct (r (symmetricProductDet n (k p)))⁻¹ (k p) = _
    rw [hk]
    exact circleMulSymmetricProduct_inv_mul _ _
  have hg : ContinuousOn g (symmetricProductDet n ⁻¹' U) := by
    have hi : IsInducing (Subtype.val : SymmetricProductDetFiber n → _) := .induced _
    refine hi.continuousOn_iff.2 ?_
    have h1 : ContinuousOn (fun s => r (symmetricProductDet n s)) (symmetricProductDet n ⁻¹' U) :=
      hr.comp continuous_symmetricProductDet.continuousOn fun _ hs => hs
    exact continuous_circleMulSymmetricProduct.comp_continuousOn
      (f := fun s => ((r (symmetricProductDet n s))⁻¹, s)) (h1.inv.prodMk continuousOn_id)
  have hkc : ContinuousOn k (U ×ˢ univ) := by
    have h1 : ContinuousOn (fun p : Circle × SymmetricProductDetFiber n => r p.1) (U ×ˢ univ) :=
      hr.comp continuousOn_fst fun p hp => (mem_prod.1 hp).1
    exact continuous_circleMulSymmetricProduct.comp_continuousOn
      (f := fun p : Circle × SymmetricProductDetFiber n => (r p.1, p.2.1))
      (h1.prodMk (continuous_subtype_val.comp continuous_snd).continuousOn)
  clear_value k g
  let e : OpenPartialHomeomorph (SymmetricProduct (Fin n) Circle)
      (Circle × SymmetricProductDetFiber n) :=
    { toFun := fun s => (symmetricProductDet n s, g s)
      invFun := k
      source := symmetricProductDet n ⁻¹' U
      target := U ×ˢ univ
      map_source' := fun s hs => ⟨hs, mem_univ _⟩
      map_target' := fun p hp => by rw [mem_preimage, hk]; exact hp.1
      left_inv' := fun s _ => hkg s
      right_inv' := fun p _ => Prod.ext (hk p) (hgk p)
      open_source := hU.preimage continuous_symmetricProductDet
      open_target := hU.prod isOpen_univ
      continuousOn_toFun := continuous_symmetricProductDet.continuousOn.prodMk hg
      continuousOn_invFun := hkc }
  exact ⟨{ e with
    baseSet := U
    open_baseSet := hU
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun _ _ => rfl }, hw₀⟩

end TopComb
