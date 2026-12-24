module

public import TopComb.EquivariantHomotopy.HomotopyRep.JoinSpheres
public import TopComb.EquivariantHomotopy.HomotopyRep.PairJoinAssoc

/-!
# The standard homeomorphisms of joins of spheres

The join of `S^{m-1}` and `S^{n-1}` is identified with `S^{m+n-1}` by
`[x, y; t] ↦ (√t x, √(1-t) y)`. These homeomorphisms are associative up to homotopy.
-/

@[expose] public section

noncomputable section

open Set Topology Metric
open scoped unitInterval RealInnerProductSpace

namespace TopComb.HomotopySphere

/-! ### Homotopies in spheres -/

section Homotopy

variable {P : Type*} [TopologicalSpace P] {n : ℕ}

/-- Two maps into a sphere are homotopic if the coordinates never have opposite signs. -/
theorem homotopic_of_mul_nonneg {f g : C(P, Model n)}
    (h : ∀ p i, 0 ≤ (f p).1 i * (g p).1 i) : f.Homotopic g := by
  let v (q : I × P) : EuclideanSpace ℝ (Fin n) :=
    (1 - (q.1 : ℝ)) • (f q.2).1 + (q.1 : ℝ) • (g q.2).1
  have hv : Continuous v := by fun_prop
  have hv0 (q : I × P) : v q ≠ 0 := fun h0 => by
    have hf : ‖(f q.2).1‖ = 1 := mem_sphere_zero_iff_norm.mp (f q.2).2
    have hg : ‖(g q.2).1‖ = 1 := mem_sphere_zero_iff_norm.mp (g q.2).2
    have hi : 0 ≤ ⟪(f q.2).1, (g q.2).1⟫ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
      exact h q.2 i
    have h1 : ‖v q‖ ^ 2 = (1 - (q.1 : ℝ)) ^ 2 + (q.1 : ℝ) ^ 2 +
        2 * ((1 - (q.1 : ℝ)) * q.1 * ⟪(f q.2).1, (g q.2).1⟫) := by
      rw [norm_add_sq_real, norm_smul, norm_smul, hf, hg, real_inner_smul_left,
        real_inner_smul_right, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    rw [h0, norm_zero] at h1
    have h2 : 0 ≤ (1 - (q.1 : ℝ)) * q.1 * ⟪(f q.2).1, (g q.2).1⟫ :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr q.1.2.2) q.1.2.1) hi
    nlinarith [sq_nonneg (1 - (q.1 : ℝ)), sq_nonneg (q.1 : ℝ), sq_nonneg (1 - 2 * (q.1 : ℝ))]
  refine ⟨⟨⟨fun q => ⟨‖v q‖⁻¹ • v q, ?_⟩, ?_⟩, fun p => Subtype.ext ?_, fun p =>
    Subtype.ext ?_⟩⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv0 q))]
  · exact Continuous.subtype_mk ((hv.norm.inv₀ fun q => norm_ne_zero_iff.mpr (hv0 q)).smul hv) _
  · have h1 : v (0, p) = (f p).1 := by simp [v]
    change ‖v (0, p)‖⁻¹ • v (0, p) = _
    rw [h1, mem_sphere_zero_iff_norm.mp (f p).2, inv_one, one_smul]
  · have h1 : v (1, p) = (g p).1 := by simp [v]
    change ‖v (1, p)‖⁻¹ • v (1, p) = _
    rw [h1, mem_sphere_zero_iff_norm.mp (g p).2, inv_one, one_smul]

/-- The identification of the standard spheres for equal indices. -/
def castModel {m n : ℕ} (h : m = n) : Model m ≃ₜ Model n := h ▸ Homeomorph.refl _

theorem castModel_apply {m n : ℕ} (h : m = n) (x : Model m) (i : Fin n) :
    (castModel h x).1 i = x.1 (Fin.cast h.symm i) := by subst h; rfl

end Homotopy

/-! ### The standard homeomorphisms -/

/-- The vector `(v, w)`. -/
def appendIsometry (m n : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (m + n)) where
  toFun z := WithLp.toLp 2 (Fin.append z.fst.ofLp z.snd.ofLp)
  map_add' z w := by
    ext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  map_smul' r z := by
    ext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  invFun v := WithLp.toLp 2 (WithLp.toLp 2 fun i => v (Fin.castAdd n i),
    WithLp.toLp 2 fun i => v (Fin.natAdd m i))
  left_inv z := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> ext i <;> simp
  right_inv v := by
    ext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  norm_map' z := by
    rw [WithLp.prod_norm_eq_of_L2, EuclideanSpace.norm_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
    simp

/-- The homeomorphism `S^{m-1} * S^{n-1} ≃ S^{m+n-1}`, `[x, y; t] ↦ (√t x, √(1-t) y)`. -/
def modelJoin (m n : ℕ) : PairJoin (Model m) (Model n) ≃ₜ Model (m + n) :=
  ((UnitPair.homeomorph _ _).symm.trans (RepSphere.pairHomeomorph _ _)).trans
    (RepSphere.congr (1 : Unit →* _) (1 : Unit →* _) (appendIsometry m n))

variable {m n : ℕ}

theorem modelJoin_eq (p : PairJoin (Model m) (Model n)) :
    ∃ z : UnitPair (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)),
      UnitPair.toJoin z = p ∧ (∀ i, (modelJoin m n p).1 (Fin.castAdd n i) = z.1.1 i) ∧
      ∀ i, (modelJoin m n p).1 (Fin.natAdd m i) = z.1.2 i := by
  let z := (UnitPair.homeomorph (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))).symm p
  refine ⟨z, (UnitPair.homeomorph _ _).apply_symm_apply p, fun i => ?_, fun i => ?_⟩
  · exact Fin.append_left _ _ i
  · exact Fin.append_right _ _ i

/-- The first coordinates of a point of the join are a nonnegative multiple of those of the point
of the first sphere. -/
theorem modelJoin_castAdd (p : PairJoin (Model m) (Model n)) (h : 0 < p.wt) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i, (modelJoin m n p).1 (Fin.castAdd n i) = c * (p.fst h).1 i := by
  obtain ⟨z, rfl, h₁, -⟩ := modelJoin_eq p
  refine ⟨‖z.1.1‖, norm_nonneg _, fun i => (h₁ i).trans ?_⟩
  change _ = ‖z.1.1‖ * (‖z.1.1‖⁻¹ * z.1.1 i)
  rw [mul_inv_cancel_left₀ (UnitPair.norm_fst h)]

theorem modelJoin_castAdd_eq_zero (p : PairJoin (Model m) (Model n)) (h : ¬ 0 < p.wt) (i : Fin m) :
    (modelJoin m n p).1 (Fin.castAdd n i) = 0 := by
  obtain ⟨z, rfl, h₁, -⟩ := modelJoin_eq p
  rw [h₁]
  have h2 : ¬ (0 : ℝ) < ‖z.1.1‖ ^ 2 := h
  have h3 : z.1.1 = 0 := by
    by_contra h4
    exact h2 (by positivity)
  rw [h3]
  rfl

/-- The last coordinates of a point of the join are a nonnegative multiple of those of the point
of the second sphere. -/
theorem modelJoin_natAdd (p : PairJoin (Model m) (Model n)) (h : p.wt < 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i, (modelJoin m n p).1 (Fin.natAdd m i) = c * (p.snd h).1 i := by
  obtain ⟨z, rfl, -, h₁⟩ := modelJoin_eq p
  refine ⟨‖z.1.2‖, norm_nonneg _, fun i => (h₁ i).trans ?_⟩
  change _ = ‖z.1.2‖ * (‖z.1.2‖⁻¹ * z.1.2 i)
  rw [mul_inv_cancel_left₀ (UnitPair.norm_snd h)]

theorem modelJoin_natAdd_eq_zero (p : PairJoin (Model m) (Model n)) (h : ¬ p.wt < 1) (i : Fin n) :
    (modelJoin m n p).1 (Fin.natAdd m i) = 0 := by
  obtain ⟨z, rfl, -, h₁⟩ := modelJoin_eq p
  rw [h₁]
  have h2 : ¬ ‖z.1.1‖ ^ 2 < (1 : ℝ) := h
  have h3 : z.1.2 = 0 := by
    by_contra h4
    have h5 : 0 < ‖z.1.2‖ ^ 2 := by positivity
    exact h2 (by linarith [z.2])
  rw [h3]
  rfl

/-- **The standard homeomorphisms are associative up to homotopy.** -/
theorem modelJoin_assoc (a b c : ℕ) :
    ContinuousMap.Homotopic
      ((ContinuousMap.mk (castModel (add_assoc a b c)) (Homeomorph.continuous _)).comp
        ((ContinuousMap.mk (modelJoin (a + b) c) (Homeomorph.continuous _)).comp
        (PairJoin.map ⟨modelJoin a b, Homeomorph.continuous _⟩ (ContinuousMap.id (Model c)))))
      (((ContinuousMap.mk (modelJoin a (b + c)) (Homeomorph.continuous _)).comp
        (PairJoin.map (ContinuousMap.id (Model a)) ⟨modelJoin b c, Homeomorph.continuous _⟩)).comp
          ⟨PairJoin.assoc (Model a) (Model b) (Model c), Homeomorph.continuous _⟩) := by
  refine homotopic_of_mul_nonneg fun p i => ?_
  let q : PairJoin (Model (a + b)) (Model c) :=
    PairJoin.map (modelJoin a b) (ContinuousMap.id (Model c)) p
  let r : PairJoin (Model a) (Model (b + c)) :=
    PairJoin.map (ContinuousMap.id (Model a)) (modelJoin b c) (PairJoin.assocFun p)
  change 0 ≤ (castModel (add_assoc a b c) (modelJoin (a + b) c q)).1 i * (modelJoin a (b + c) r).1 i
  rw [castModel_apply]
  have hr : r.wt = p.innerWt := rfl
  refine Fin.addCases (fun i => ?_) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i
  · rw [show Fin.cast (add_assoc a b c).symm (Fin.castAdd (b + c) i) =
      Fin.castAdd c (Fin.castAdd b i) from rfl]
    by_cases h : 0 < p.innerWt
    · obtain ⟨u, hu, h₁⟩ := modelJoin_castAdd q (PairJoin.pos_of_innerWt h)
      obtain ⟨v, hv, h₂⟩ := modelJoin_castAdd (p.fst (PairJoin.pos_of_innerWt h))
        (PairJoin.inner_fst_pos h)
      obtain ⟨w, hw, h₃⟩ := modelJoin_castAdd r h
      have e₁ : (modelJoin (a + b) c q).1 (Fin.castAdd c (Fin.castAdd b i)) = u * (v *
          ((p.fst (PairJoin.pos_of_innerWt h)).fst (PairJoin.inner_fst_pos h)).1 i) :=
        (h₁ _).trans (congrArg (u * ·) (h₂ i))
      have e₃ : (modelJoin a (b + c) r).1 (Fin.castAdd (b + c) i) = w *
          ((p.fst (PairJoin.pos_of_innerWt h)).fst (PairJoin.inner_fst_pos h)).1 i := h₃ i
      rw [e₁, e₃]
      have := mul_nonneg (mul_nonneg hu hv) hw
      nlinarith [mul_nonneg this (mul_self_nonneg
        (((p.fst (PairJoin.pos_of_innerWt h)).fst (PairJoin.inner_fst_pos h)).1 i))]
    · rw [modelJoin_castAdd_eq_zero r h, mul_zero]
  · rw [show Fin.cast (add_assoc a b c).symm (Fin.natAdd a (Fin.castAdd c i)) =
      Fin.castAdd c (Fin.natAdd a i) from Fin.ext rfl]
    by_cases h : p.innerWt < 1
    · by_cases h' : 0 < p.outerWt h
      · have hp := PairJoin.wt_pos_of_outer h'
        have hp' := PairJoin.inner_lt_one_of_outer h'
        obtain ⟨u, hu, h₁⟩ := modelJoin_castAdd q hp
        obtain ⟨v, hv, h₂⟩ := modelJoin_natAdd (p.fst hp) hp'
        obtain ⟨w, hw, h₃⟩ := modelJoin_natAdd r h
        obtain ⟨x, hx, h₄⟩ := modelJoin_castAdd ((PairJoin.assocFun p).snd h) h'
        have e₁ : (modelJoin (a + b) c q).1 (Fin.castAdd c (Fin.natAdd a i)) = u * (v *
            ((p.fst hp).snd hp').1 i) := (h₁ _).trans (congrArg (u * ·) (h₂ i))
        have e₃ : (modelJoin a (b + c) r).1 (Fin.natAdd a (Fin.castAdd c i)) = w * (x *
            ((p.fst hp).snd hp').1 i) := (h₃ _).trans (congrArg (w * ·) (h₄ i))
        rw [e₁, e₃]
        nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hu hv) (mul_nonneg hw hx))
          (mul_self_nonneg (((p.fst hp).snd hp').1 i))]
      · obtain ⟨w, hw, h₃⟩ := modelJoin_natAdd r h
        have e₃ : (modelJoin a (b + c) r).1 (Fin.natAdd a (Fin.castAdd c i)) = w * 0 :=
          (h₃ _).trans (congrArg (w * ·)
            (modelJoin_castAdd_eq_zero ((PairJoin.assocFun p).snd h) h' i))
        rw [e₃, mul_zero, mul_zero]
    · rw [modelJoin_natAdd_eq_zero r h, mul_zero]
  · rw [show Fin.cast (add_assoc a b c).symm (Fin.natAdd a (Fin.natAdd b i)) =
      Fin.natAdd (a + b) i from Fin.ext (Nat.add_assoc _ _ _).symm]
    by_cases h : p.innerWt < 1
    · by_cases h' : p.outerWt h < 1
      · have hp := PairJoin.wt_lt_one_of_outer h'
        obtain ⟨u, hu, h₁⟩ := modelJoin_natAdd q hp
        obtain ⟨w, hw, h₃⟩ := modelJoin_natAdd r h
        obtain ⟨x, hx, h₄⟩ := modelJoin_natAdd ((PairJoin.assocFun p).snd h) h'
        have e₁ : (modelJoin (a + b) c q).1 (Fin.natAdd (a + b) i) = u * (p.snd hp).1 i := h₁ i
        have e₃ : (modelJoin a (b + c) r).1 (Fin.natAdd a (Fin.natAdd b i)) = w * (x *
            (p.snd hp).1 i) := (h₃ _).trans (congrArg (w * ·) (h₄ i))
        rw [e₁, e₃]
        nlinarith [mul_nonneg (mul_nonneg hu (mul_nonneg hw hx))
          (mul_self_nonneg ((p.snd hp).1 i))]
      · obtain ⟨w, hw, h₃⟩ := modelJoin_natAdd r h
        have e₃ : (modelJoin a (b + c) r).1 (Fin.natAdd a (Fin.natAdd b i)) = w * 0 :=
          (h₃ _).trans (congrArg (w * ·)
            (modelJoin_natAdd_eq_zero ((PairJoin.assocFun p).snd h) h' i))
        rw [e₃, mul_zero, mul_zero]
    · rw [modelJoin_natAdd_eq_zero r h, mul_zero]

end TopComb.HomotopySphere
