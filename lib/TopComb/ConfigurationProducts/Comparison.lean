module

public import TopComb.ConfigurationProducts.SphereCubes
public import TopComb.ConfigurationProducts.StructureMap
public import TopComb.ConfigurationRestriction.EpicycleMap

/-!
# The structural map of the little cubes and the epicycles

Let `d = k + 1`. The evaluation at the centres of the cubes induces homotopy equivalences
`C_d(n)/𝔖_n → F(ℝ^d, n)/𝔖_n` (`unorderedCubesEquiv`) and
`(C_d(2^m)/𝔖 × C_d(2^m)/𝔖) ×_{ℤ/2} C_d(2) → (F(ℝ^d, 2^m)/𝔖 × F(ℝ^d, 2^m)/𝔖) ×_{ℤ/2} S^{d-1}`
(`cubeSquareEquiv`). They transform the structural map of the little cubes operad, up to homotopy,
into the map `[{pᵢ}, {qⱼ}, s] ↦ {s + σ(pᵢ)/2} ∪ {-s + σ(qⱼ)/2}`, where `σ` is the homeomorphism of
`ℝ^d` with the open unit ball (`evaluation_comp_structureMap`). Hence the map `ρ_{m+1}` of the
Ptolemaic epicycles factors up to homotopy through the structural map
(`orbitSphereEpicycles_homotopic_structureMap`): this is diagram (64) of P. V. M. Blagojević,
F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces
mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Topology
open TopComb.Examples TopComb.WreathTower TopComb.InverseBundle TopComb.ConfigurationRestriction
open TopComb.Geometry (Vec Conf UnorderedEuclidean)
open TopComb.Configuration
open TopComb.ProjectionBundle (sphereVec norm_sphereVec)
open scoped ContinuousMap

namespace TopComb.ConfigurationProducts

/-! ### The evaluation on orbit spaces -/

/-- **The homotopy equivalence `C_d(n)/𝔖_n → F(ℝ^d, n)/𝔖_n`** that is induced by the evaluation at
the centres of the cubes. -/
def unorderedCubesEquiv (d n : ℕ) : UnorderedCubes (Fin d) n ≃ₕ UnorderedEuclidean d n :=
  (cubesEquivConfiguration (Fin d) n).orbitHomotopyEquiv

/-- The centres of the cubes, as a configuration in `ℝ^d`. -/
def centreConf {d n : ℕ} (c : CubeConfiguration (Fin d) n) : Conf d n := evCentres (Fin d) n c

theorem unorderedCubesEquiv_proj {d n : ℕ} (c : CubeConfiguration (Fin d) n) :
    unorderedCubesEquiv d n (cubesProj _ n c) = proj d n (centreConf c) :=
  EquivariantMap.orbitMap_mk _ _

theorem unorderedCubesEquiv_symm_proj {d n : ℕ} (p : Conf d n) :
    (unorderedCubesEquiv d n).symm (proj d n p) = cubesProj _ n (largestCubes p) :=
  EquivariantMap.orbitMap_mk _ _

variable {k m : ℕ}

variable (k m) in
/-- **The homotopy equivalence**
`(C_d(2^m)/𝔖 × C_d(2^m)/𝔖) ×_{ℤ/2} C_d(2) → (F(ℝ^d, 2^m)/𝔖 × F(ℝ^d, 2^m)/𝔖) ×_{ℤ/2} S^{d-1}`
induced by the evaluations at the centres of the cubes and by the map
`F(ℝ^d, 2) → S^{d-1}`, `(x₁, x₂) ↦ (x₁ - x₂) / |x₁ - x₂|`, for `d = k + 1`. -/
def cubeSquareEquiv : SwapSquare (UnorderedCubes (Fin (k + 1)) (2 ^ m))
    (CubeConfiguration (Fin (k + 1)) 2) ≃ₕ WreathSquare (UnorderedEuclidean (k + 1) (2 ^ m)) k :=
  swapSquareEquiv (unorderedCubesEquiv (k + 1) (2 ^ m)) (cubesSphereEquiv k)

/-! ### Two families of maps -/

/-- The image of the point `x`, moved into `(0, 1)^d` by the function `S` of `slide`, in the cube
with centre `(1/2, …, 1/2) + s/4` and half side `1/(8d)`. -/
def cubePoint (s x : Vec (k + 1)) : Vec (k + 1) :=
  WithLp.toLp 2 fun a ↦
    1 / 2 + s a / 4 + 2 * sphereHalfSide k * (Real.sigmoid (x a) - 1 / 2)

/-- The vector with the coordinates `(S(x_a) - 1/2)/(4d)`. -/
def innerPoint (x : Vec (k + 1)) : Vec (k + 1) :=
  WithLp.toLp 2 fun a ↦ 2 * sphereHalfSide k * (Real.sigmoid (x a) - 1 / 2)

theorem cubePoint_eq (s x : Vec (k + 1)) :
    cubePoint s x = WithLp.toLp 2 (fun _ ↦ 1 / 2) + (4 : ℝ)⁻¹ • s + innerPoint x := by
  ext a
  simp only [cubePoint, innerPoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem norm_innerPoint_le (x : Vec (k + 1)) : ‖innerPoint x‖ ≤ 1 / 8 := by
  have h0 := sphereHalfSide_pos (k := k)
  have h1 (a) : ‖innerPoint x a‖ ≤ sphereHalfSide k := by
    have h2 := Real.sigmoid_pos (x a)
    have h3 := Real.sigmoid_lt_one (x a)
    change |2 * sphereHalfSide k * (Real.sigmoid (x a) - 1 / 2)| ≤ _
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have h2 : ‖innerPoint x‖ ^ 2 ≤ (1 / 8) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ a, innerPoint x a ^ 2 ≤ ∑ _a : Fin (k + 1), sphereHalfSide k ^ 2 :=
          Finset.sum_le_sum fun a _ ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (h1 a) 2
      _ = (k + 1 : ℝ) * sphereHalfSide k ^ 2 := by simp
      _ ≤ (1 / 8) ^ 2 := by
          have h4 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          rw [← card_mul_sphereHalfSide (k := k), mul_pow]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  exact le_of_sq_le_sq h2 (by norm_num)

theorem inner_innerPoint_sub_pos {x y : Vec (k + 1)} (h : x ≠ y) :
    0 < inner ℝ (innerPoint x - innerPoint y) (x - y) := by
  have h0 := sphereHalfSide_pos (k := k)
  obtain ⟨b, hb⟩ : ∃ b, x b ≠ y b := by
    by_contra! h1
    exact h (PiLp.ext h1)
  have h1 (a) : inner ℝ ((innerPoint x - innerPoint y) a) ((x - y) a) =
      2 * sphereHalfSide k * ((Real.sigmoid (x a) - Real.sigmoid (y a)) * (x a - y a)) := by
    simp only [PiLp.sub_apply, innerPoint, RCLike.inner_apply, conj_trivial]
    ring
  have h2 (u v : ℝ) (huv : u ≠ v) : 0 < (Real.sigmoid u - Real.sigmoid v) * (u - v) := by
    rcases huv.lt_or_gt with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.2 (Real.sigmoid_strictMono h)) (sub_neg.2 h)
    · exact mul_pos (sub_pos.2 (Real.sigmoid_strictMono h)) (sub_pos.2 h)
  rw [PiLp.inner_apply]
  refine Finset.sum_pos' (fun a _ ↦ ?_) ⟨b, Finset.mem_univ b, ?_⟩
  · rw [h1]
    rcases eq_or_ne (x a) (y a) with h3 | h3
    · rw [h3, sub_self, zero_mul, mul_zero]
    · have := h2 _ _ h3
      positivity
  · rw [h1]
    have := h2 _ _ hb
    positivity

/-- The homeomorphism `σ` of `ℝ^d` with the open unit ball satisfies `⟨σ(x) - σ(y), x - y⟩ ≥ 0`. -/
theorem inner_ballMap_sub_nonneg (x y : Vec (k + 1)) :
    0 ≤ inner ℝ (Configuration.ballMap (k + 1) x - Configuration.ballMap (k + 1) y) (x - y) := by
  set a := (√(1 + ‖x‖ ^ 2))⁻¹ with ha
  set b := (√(1 + ‖y‖ ^ 2))⁻¹ with hb
  have ha0 : 0 ≤ a := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hb0 : 0 ≤ b := inv_nonneg.2 (Real.sqrt_nonneg _)
  have h1 : inner ℝ (Configuration.ballMap (k + 1) x - Configuration.ballMap (k + 1) y) (x - y) =
      a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a + b) * inner ℝ x y := by
    rw [ballMap_eq, ballMap_eq, ← ha, ← hb, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm x y]
    ring
  have h2 : 0 ≤ (‖x‖ - ‖y‖) * (a * ‖x‖ - b * ‖y‖) := by
    have h (r r' : ℝ) (hr : 0 ≤ r) (h : r < r') :
        (√(1 + r ^ 2))⁻¹ * r < (√(1 + r' ^ 2))⁻¹ * r' := by
      have := radius_strictMono le_rfl zero_le_one (by norm_num) hr h
      simpa only [zero_add, one_mul] using this
    rcases lt_trichotomy ‖x‖ ‖y‖ with h3 | h3 | h3
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h3.le)
        (sub_nonpos.2 (h _ _ (norm_nonneg x) h3).le)
    · rw [h3, sub_self, zero_mul]
    · exact mul_nonneg (sub_nonneg.2 h3.le) (sub_nonneg.2 (h _ _ (norm_nonneg y) h3).le)
  rw [h1]
  have h3 := mul_le_mul_of_nonneg_left (real_inner_le_norm x y) (add_nonneg ha0 hb0)
  nlinarith

/-- The segments between the points of the two families. -/
def linePoint (t : unitInterval) (s x : Vec (k + 1)) : Vec (k + 1) :=
  (1 - (t : ℝ)) • cubePoint s x + (t : ℝ) • (s + (2 : ℝ)⁻¹ • Configuration.ballMap (k + 1) x)

theorem linePoint_injective (t : unitInterval) (s : Vec (k + 1)) :
    Function.Injective (linePoint t s) := by
  intro x y h
  by_contra hxy
  have h1 : (1 - (t : ℝ)) • (innerPoint x - innerPoint y) + ((t : ℝ) * 2⁻¹) •
      (Configuration.ballMap (k + 1) x - Configuration.ballMap (k + 1) y) = 0 := by
    rw [← sub_eq_zero.2 h, linePoint, linePoint, cubePoint_eq, cubePoint_eq]
    module
  rcases t.2.2.lt_or_eq with ht | ht
  · have h2 := congrArg (inner ℝ · (x - y)) h1
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at h2
    have h3 := mul_pos (sub_pos.2 ht) (inner_innerPoint_sub_pos hxy)
    have h4 := mul_nonneg (mul_nonneg t.2.1 (by norm_num : (0 : ℝ) ≤ 2⁻¹))
      (inner_ballMap_sub_nonneg x y)
    linarith
  · rw [ht, sub_self, zero_smul, zero_add, one_mul] at h1
    exact hxy (ballMap_injective (sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left (by norm_num))))

theorem linePoint_ne (t : unitInterval) {s : Vec (k + 1)} (hs : ‖s‖ = 1) (x y : Vec (k + 1)) :
    linePoint t s x ≠ linePoint t (-s) y := by
  intro h
  have ht0 := t.2.1
  have ht1 := sub_nonneg.2 t.2.2
  have h1 : ((1 - (t : ℝ)) * 2⁻¹ + t * 2) • s = (1 - (t : ℝ)) • (innerPoint y - innerPoint x) +
      ((t : ℝ) * 2⁻¹) •
        (Configuration.ballMap (k + 1) y - Configuration.ballMap (k + 1) x) := by
    rw [← sub_eq_zero, ← sub_eq_zero.2 h, linePoint, linePoint, cubePoint_eq, cubePoint_eq]
    module
  have h2 := congrArg norm h1
  rw [norm_smul, hs, mul_one, Real.norm_of_nonneg (by positivity)] at h2
  have h3 := norm_add_le ((1 - (t : ℝ)) • (innerPoint y - innerPoint x)) (((t : ℝ) * 2⁻¹) •
    (Configuration.ballMap (k + 1) y - Configuration.ballMap (k + 1) x))
  rw [← h2, norm_smul, norm_smul, Real.norm_of_nonneg ht1,
    Real.norm_of_nonneg (by positivity)] at h3
  have h4 : ‖innerPoint y - innerPoint x‖ ≤ 1 / 4 :=
    (norm_sub_le _ _).trans (by linarith [norm_innerPoint_le x, norm_innerPoint_le y])
  have h5 : ‖Configuration.ballMap (k + 1) y - Configuration.ballMap (k + 1) x‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [norm_ballMap_lt x, norm_ballMap_lt y])
  have h6 := mul_le_mul_of_nonneg_left h4 ht1
  have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ (t : ℝ) * 2⁻¹)
  linarith

/-! ### Two blocks of points -/

/-- The points `A(s, pᵢ)` and `A(-s, qⱼ)`. -/
def pairPoint (A : Vec (k + 1) → Vec (k + 1) → Vec (k + 1))
    (z : Conf (k + 1) (2 ^ m) × Conf (k + 1) (2 ^ m) × Sphere k) (i : Fin (2 ^ (m + 1))) :
    Vec (k + 1) :=
  Sum.elim (fun j ↦ A (sphereVec k z.2.2) (z.1.1 j)) (fun j ↦ A (-sphereVec k z.2.2) (z.2.1.1 j))
    ((blocks m).symm i)

theorem pairPoint_inl (A : Vec (k + 1) → Vec (k + 1) → Vec (k + 1))
    (z : Conf (k + 1) (2 ^ m) × Conf (k + 1) (2 ^ m) × Sphere k) (j : Fin (2 ^ m)) :
    pairPoint A z (blocks m (.inl j)) = A (sphereVec k z.2.2) (z.1.1 j) := by
  rw [pairPoint, Equiv.symm_apply_apply, Sum.elim_inl]

theorem pairPoint_inr (A : Vec (k + 1) → Vec (k + 1) → Vec (k + 1))
    (z : Conf (k + 1) (2 ^ m) × Conf (k + 1) (2 ^ m) × Sphere k) (j : Fin (2 ^ m)) :
    pairPoint A z (blocks m (.inr j)) = A (-sphereVec k z.2.2) (z.2.1.1 j) := by
  rw [pairPoint, Equiv.symm_apply_apply, Sum.elim_inr]

theorem pairPoint_injective {A : Vec (k + 1) → Vec (k + 1) → Vec (k + 1)}
    (h1 : ∀ s, Function.Injective (A s)) (h2 : ∀ s, ‖s‖ = 1 → ∀ x y, A s x ≠ A (-s) y)
    (z : Conf (k + 1) (2 ^ m) × Conf (k + 1) (2 ^ m) × Sphere k) :
    Function.Injective (pairPoint A z) :=
  (Function.Injective.sumElim ((h1 _).comp z.1.2) ((h1 _).comp z.2.1.2)
    fun _ _ ↦ h2 _ (norm_sphereVec z.2.2) _ _).comp (blocks m).symm.injective

variable (k m) in
/-- The projection of `F(ℝ^d, 2^m) × F(ℝ^d, 2^m) × S^{d-1}` to the orbit space. -/
def pairConfProj : C(Conf (k + 1) (2 ^ m) × Conf (k + 1) (2 ^ m) × Sphere k,
    WreathSquare (UnorderedEuclidean (k + 1) (2 ^ m)) k) :=
  (WreathSquare.mk (X := UnorderedEuclidean (k + 1) (2 ^ m)) (k := k)).comp
    (((proj _ _).prodMap ((proj _ _).prodMap (.id _)) :
      C(Conf (k + 1) (2 ^ m) × Conf (k + 1) (2 ^ m) × Sphere k,
        UnorderedEuclidean (k + 1) (2 ^ m) × UnorderedEuclidean (k + 1) (2 ^ m) × Sphere k)))

variable (k m) in
theorem isOpenQuotientMap_pairConfProj : IsOpenQuotientMap (pairConfProj k m) :=
  (WreathSquare.isOpenQuotientMap_mk (X := UnorderedEuclidean (k + 1) (2 ^ m)) (k := k)).comp
    ((isOpenQuotientMap_proj _ _).prodMap ((isOpenQuotientMap_proj _ _).prodMap .id))

/-- For triples in the same orbit the points differ by a permutation that does not depend on
`A`. -/
theorem exists_perm_pairPoint {z z' : Conf (k + 1) (2 ^ m) × Conf (k + 1) (2 ^ m) × Sphere k}
    (h : pairConfProj k m z = pairConfProj k m z') :
    ∃ σ : Equiv.Perm (Fin (2 ^ (m + 1))), ∀ A i, pairPoint A z i = pairPoint A z' (σ i) := by
  obtain ⟨p, q, s⟩ := z
  obtain ⟨p', q', s'⟩ := z'
  have h' : WreathSquare.mk (proj _ _ p, proj _ _ q, s) =
      WreathSquare.mk (proj _ _ p', proj _ _ q', s') := h
  rcases WreathSquare.mk_eq_mk_iff.1 h' with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
  · obtain ⟨σ, hσ⟩ := proj_eq_iff.1 h1
    obtain ⟨τ, hτ⟩ := proj_eq_iff.1 h2
    refine ⟨(blocks m).permCongr (Equiv.sumCongr σ τ), fun A i ↦ ?_⟩
    obtain ⟨j | j, rfl⟩ := (blocks m).surjective i
    · rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl,
        pairPoint_inl, pairPoint_inl, hσ]
    · rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr,
        pairPoint_inr, pairPoint_inr, hτ]
  · obtain ⟨σ, hσ⟩ := proj_eq_iff.1 h1
    obtain ⟨τ, hτ⟩ := proj_eq_iff.1 h2
    refine ⟨(blocks m).permCongr ((Equiv.sumCongr σ τ).trans (Equiv.sumComm _ _)), fun A i ↦ ?_⟩
    obtain ⟨j | j, rfl⟩ := (blocks m).surjective i
    · rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.trans_apply, Equiv.sumCongr_apply,
        Sum.map_inl, Equiv.sumComm_apply, Sum.swap_inl, pairPoint_inl, pairPoint_inr, hσ]
      rfl
    · rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.trans_apply, Equiv.sumCongr_apply,
        Sum.map_inr, Equiv.sumComm_apply, Sum.swap_inr, pairPoint_inr, pairPoint_inl, hτ]
      exact congrArg (A · (p'.1 (τ j))) (neg_neg (sphereVec k s'))

/-! ### The two maps -/

/-- The centres of the cubes in the image of the structural map. -/
def composeConf : C(Conf (k + 1) (2 ^ m) × Conf (k + 1) (2 ^ m) × Sphere k,
    Conf (k + 1) (2 ^ (m + 1))) :=
  ⟨fun z ↦ centreConf (composePair (largestCubes z.1) (largestCubes z.2.1) (sphereCubes z.2.2)),
    (evCentres _ _).continuous.comp ((continuous_largestCubes.comp continuous_fst).composePair
      (continuous_largestCubes.comp (continuous_fst.comp continuous_snd))
      (continuous_sphereCubes.comp (continuous_snd.comp continuous_snd)))⟩

theorem centre_comp {ι : Type*} (c c' : LittleCube ι) (a : ι) :
    (c.comp c').centre a = c.coord a (c'.centre a) := by
  simp only [LittleCube.centre, LittleCube.comp, LittleCube.coord]
  ring

theorem centre_comp_largestCubes {n : ℕ} (s : Sphere k) (i : Fin 2) (p : Conf (k + 1) n)
    (j : Fin n) (a : Fin (k + 1)) :
    (((sphereCubes s).cube i).comp ((largestCubes p).cube j)).centre a =
      1 / 2 + ![1, -1] i * (s.1 a / 4) +
        2 * sphereHalfSide k * (Real.sigmoid (p.1 j a) - 1 / 2) := by
  have h : ((largestCubes p).cube j).centre a = Real.sigmoid (p.1 j a) :=
    (congrFun (congrFun (centres_largestCubes p) j) a).trans (slide_one _)
  rw [centre_comp, h]
  change sphereCentres s i a - sphereHalfSide k + (sphereCentres s i a + sphereHalfSide k -
    (sphereCentres s i a - sphereHalfSide k)) * Real.sigmoid (p.1 j a) = _
  rw [sphereCentres]
  ring

theorem composeConf_eq (z : Conf (k + 1) (2 ^ m) × Conf (k + 1) (2 ^ m) × Sphere k) :
    (composeConf z).1 = pairPoint cubePoint z := by
  funext i
  obtain ⟨p, q, s⟩ := z
  have h (i) (a) : (composeConf (p, q, s)).1 i a = ((composePair (largestCubes p) (largestCubes q)
    (sphereCubes s)).cube i).centre a := rfl
  obtain ⟨j | j, rfl⟩ := (blocks m).surjective i
  · ext a
    rw [pairPoint_inl, h, cube_composePair_inl, centre_comp_largestCubes]
    simp only [Matrix.cons_val_zero, one_mul]
    rfl
  · ext a
    rw [pairPoint_inr, h, cube_composePair_inr, centre_comp_largestCubes]
    rw [show (![1, -1] : Fin 2 → ℝ) 1 = -1 from rfl, neg_one_mul, ← neg_div]
    rfl

variable (k m) in
/-- The map `(F(ℝ^d, 2^m)/𝔖 × F(ℝ^d, 2^m)/𝔖) ×_{ℤ/2} S^{d-1} → F(ℝ^d, 2^{m+1})/𝔖`,
`[{pᵢ}, {qⱼ}, s] ↦ {s + σ(pᵢ)/2} ∪ {-s + σ(qⱼ)/2}`. -/
def doubleMap : C(WreathSquare (UnorderedEuclidean (k + 1) (2 ^ m)) k,
    UnorderedEuclidean (k + 1) (2 ^ (m + 1))) :=
  (castMap (k + 1) (by rw [pow_succ, mul_two])).comp (squareMap k (2 ^ m))

theorem doubleMap_pairConfProj (p q : Conf (k + 1) (2 ^ m)) (s : Sphere k) :
    ∃ h, doubleMap k m (pairConfProj k m (p, q, s)) = proj (k + 1) (2 ^ (m + 1))
      ⟨pairPoint (fun s x ↦ s + (2 : ℝ)⁻¹ • Configuration.ballMap (k + 1) x) (p, q, s), h⟩ := by
  have h1 : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ, mul_two]
  have h2 : _ = pairPoint (fun s x ↦ s + (2 : ℝ)⁻¹ • Configuration.ballMap (k + 1) x) (p, q, s) :=
    castConf_appendConf h1 s p q
  refine ⟨h2 ▸ (castConf h1 _).2, ?_⟩
  refine (congrArg (castMap (k + 1) h1) ((squareMap_mk _ _ s).trans
    (spherePairAt_proj k _ _ s p q))).trans
      ((castMap_proj h1 _).trans (congrArg _ (Subtype.ext h2)))

/-! ### The homotopies -/

/-- On the pairs of cubes `sphereCubes s` the structural map is homotopic to `doubleMap`. -/
theorem homotopic_doubleMap : (((unorderedCubesEquiv (k + 1) (2 ^ (m + 1))).toFun.comp
    (structureMap (Fin (k + 1)) m)).comp (cubeSquareEquiv k m).invFun).Homotopic
      (doubleMap k m) := by
  let A₁ (s x : Vec (k + 1)) : Vec (k + 1) := s + (2 : ℝ)⁻¹ • Configuration.ballMap (k + 1) x
  have hA₁ (z : Conf (k + 1) (2 ^ m) × Conf (k + 1) (2 ^ m) × Sphere k) :
      Function.Injective (pairPoint A₁ z) := (doubleMap_pairConfProj z.1 z.2.1 z.2.2).choose
  let F₁ : C(Conf (k + 1) (2 ^ m) × Conf (k + 1) (2 ^ m) × Sphere k,
      Conf (k + 1) (2 ^ (m + 1))) := ⟨fun z ↦ ⟨pairPoint A₁ z, hA₁ z⟩, by
    refine (continuous_pi fun i ↦ ?_).subtype_mk _
    have hs : Continuous (sphereVec k) := continuous_subtype_val
    have hp (j : Fin (2 ^ m)) : Continuous fun p : Conf (k + 1) (2 ^ m) ↦ p.1 j :=
      (continuous_apply j).comp continuous_subtype_val
    obtain ⟨j | j, rfl⟩ := (blocks m).surjective i
    · simp only [pairPoint_inl]
      exact (hs.comp (continuous_snd.comp continuous_snd)).add
        (((Configuration.ballMap (k + 1)).continuous.comp ((hp j).comp continuous_fst)).const_smul
          (2 : ℝ)⁻¹)
    · simp only [pairPoint_inr]
      exact (hs.comp (continuous_snd.comp continuous_snd)).neg.add
        (((Configuration.ballMap (k + 1)).continuous.comp
          ((hp j).comp (continuous_fst.comp continuous_snd))).const_smul (2 : ℝ)⁻¹)⟩
  refine homotopic_of_line (isOpenQuotientMap_pairConfProj k m) composeConf F₁ (fun z ↦ ?_)
    (fun z ↦ (doubleMap_pairConfProj z.1 z.2.1 z.2.2).choose_spec) (fun t z ↦ ?_) fun z z' h ↦ ?_
  · obtain ⟨p, q, s⟩ := z
    have h1 : (cubeSquareEquiv k m).invFun (pairConfProj k m (p, q, s)) =
        SwapSquare.mk (cubesProj _ _ (largestCubes p), cubesProj _ _ (largestCubes q),
          sphereCubes s) := by
      refine (swapSquareEquiv_symm_mk _ _ _ _ _).trans ?_
      rw [unorderedCubesEquiv_symm_proj, unorderedCubesEquiv_symm_proj, cubesSphereEquiv_invFun]
      rfl
    refine (congrArg (fun y ↦ unorderedCubesEquiv (k + 1) (2 ^ (m + 1))
      (structureMap (Fin (k + 1)) m y)) h1).trans ?_
    rw [structureMap_mk, unorderedCubesEquiv_proj]
    rfl
  · have h : (fun i ↦ (1 - (t : ℝ)) • (composeConf z).1 i + (t : ℝ) • (F₁ z).1 i) =
        pairPoint (linePoint t) z := by
      funext i
      rw [composeConf_eq]
      change (1 - (t : ℝ)) • pairPoint cubePoint z i + (t : ℝ) • pairPoint A₁ z i = _
      obtain ⟨j | j, rfl⟩ := (blocks m).surjective i
      · rw [pairPoint_inl, pairPoint_inl, pairPoint_inl, linePoint]
      · rw [pairPoint_inr, pairPoint_inr, pairPoint_inr, linePoint]
    rw [h]
    exact pairPoint_injective (linePoint_injective t) (fun s hs ↦ linePoint_ne t hs) z
  · obtain ⟨σ, hσ⟩ := exists_perm_pairPoint h
    refine ⟨σ, fun i ↦ ⟨?_, hσ A₁ i⟩⟩
    rw [composeConf_eq, composeConf_eq]
    exact hσ _ i

variable (k m) in
/-- **The structural map of the little cubes operad and the unordered configurations.** The
evaluations at the centres of the cubes transform the structural map, up to homotopy, into the map
`[{pᵢ}, {qⱼ}, s] ↦ {s + σ(pᵢ)/2} ∪ {-s + σ(qⱼ)/2}`. -/
theorem evaluation_comp_structureMap : ((unorderedCubesEquiv (k + 1) (2 ^ (m + 1))).toFun.comp
    (structureMap (Fin (k + 1)) m)).Homotopic
      ((doubleMap k m).comp (cubeSquareEquiv k m).toFun) := by
  have h1 := (homotopic_doubleMap (k := k) (m := m)).comp (.refl (cubeSquareEquiv k m).toFun)
  rw [ContinuousMap.comp_assoc] at h1
  exact (ContinuousMap.Homotopic.comp (.refl _) (cubeSquareEquiv k m).left_inv).symm.trans h1

variable {ε : ℝ}

variable (k m) in
/-- **Diagram (64) of arXiv:2004.12350**: the map `ρ_{m+1}` of the Ptolemaic epicycles is homotopic
to the composition of `(ρ_m × ρ_m) ×_{ℤ/2} id`, a homotopy inverse of the evaluations at the centres
of the cubes, the structural map of the little cubes operad and the evaluation at the centres. -/
theorem orbitSphereEpicycles_homotopic_structureMap (h0 : 0 < ε) (h1 : ε < 1 / 3) :
    (orbitSphereEpicycles k h0 h1 (m + 1)).Homotopic
      ((((unorderedCubesEquiv (k + 1) (2 ^ (m + 1))).toFun.comp (structureMap (Fin (k + 1)) m)).comp
        (cubeSquareEquiv k m).invFun).comp
          (WreathSquare.map (orbitSphereEpicycles k h0 h1 m))) :=
  (orbitSphereEpicycles_homotopic k h0 h1 m).trans
    (ContinuousMap.Homotopic.comp homotopic_doubleMap.symm (.refl _))

end TopComb.ConfigurationProducts
