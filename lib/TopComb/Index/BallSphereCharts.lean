module

public import TopComb.Index.BallSphereDegree
public import TopComb.Index.OrientationCalculus

@[expose] public section

/-!
# Hemisphere charts of `ℝⁿ⁺¹ × Sⁿ`

The interior `M = ℝⁿ⁺¹ × Sⁿ` of `W = Bⁿ⁺¹ × Sⁿ` (`BallSphereInt n`) is covered by the open sets
`hemi i σ = {(x, q) | σ qᵢ > 0}` (`σ = ±1`), each homeomorphic to the unit ball of the model
`ℝⁿ⁺¹ × ℝⁿ` (`modelBall n`, the unit ball for the max norm) by
`hemiHomeo i σ : (x, q) ↦ (x / √(1 + |x|²), q without its coordinate i)`.

* `connectedSpace_hemi`: the sets `hemi i σ` are connected;
* `reflBS`: the reflection `(x, q) ↦ (x, (−q₀, q₁, …, qₙ))`; it reverses every orientation of `M`
  for `n ≥ 1` (`comap_reflBS`), computed at the pole `(0, eₙ)` in the chart `hemi n 1`;
* `comap_hemi_neg`: if an orientation of `M` agrees on `hemi 0 1` with the orientation pulled back
  from the model by the chart, it is opposite to the pulled-back orientation on `hemi 0 (−1)`
  (the reflection carries one chart into the other);
* `diagE`: diagonal linear maps of `ℝᵏ` and their determinants.
-/

noncomputable section

open Metric Module Set Topology Filter TauCeti TauCeti.HomologicalOrientation

namespace TopComb.BallSphereDegree

/-! ### Diagonal linear maps -/

section Diag

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The diagonal linear map `w ↦ (s_k w_k)_k` of `ℝ^ι`. -/
def diagE (s : ι → ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    ((EuclideanSpace.equiv ι ℝ).symm.toLinearMap ∘ₗ Matrix.toLin' (Matrix.diagonal s) ∘ₗ
      (EuclideanSpace.equiv ι ℝ).toLinearMap)

theorem diagE_apply (s : ι → ℝ) (w : EuclideanSpace ℝ ι) (k : ι) : diagE s w k = s k * w k := by
  simp [diagE, Matrix.mulVec_diagonal]

theorem det_diagE (s : ι → ℝ) : (diagE s).det = ∏ k, s k := by
  rw [ContinuousLinearMap.det, diagE, LinearMap.coe_toContinuousLinearMap]
  have := LinearMap.det_conj (Matrix.toLin' (Matrix.diagonal s))
    (EuclideanSpace.equiv ι ℝ).symm.toLinearEquiv
  rw [LinearMap.det_toLin', Matrix.det_diagonal] at this
  exact this

end Diag

variable {n : ℕ}

/-! ### Removing and inserting a coordinate -/

/-- The vector `q` of `ℝⁿ⁺¹` without its coordinate `i`. -/
def dropE (i : Fin (n + 1)) (q : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Fin.removeNth i (WithLp.ofLp q))

/-- The vector of `ℝⁿ⁺¹` with coordinate `a` at `i` and the coordinates of `w` elsewhere. -/
def insE (i : Fin (n + 1)) (a : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.insertNth i a (WithLp.ofLp w))

theorem dropE_apply (i : Fin (n + 1)) (q : EuclideanSpace ℝ (Fin (n + 1))) (k : Fin n) :
    dropE i q k = q (i.succAbove k) := rfl

theorem insE_apply_same (i : Fin (n + 1)) (a : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    insE i a w i = a := by
  simp [insE]

theorem insE_apply_succAbove (i : Fin (n + 1)) (a : ℝ) (w : EuclideanSpace ℝ (Fin n))
    (k : Fin n) : insE i a w (i.succAbove k) = w k := by
  simp [insE]

theorem dropE_insE (i : Fin (n + 1)) (a : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    dropE i (insE i a w) = w := by
  simp [dropE, insE]

theorem insE_dropE (i : Fin (n + 1)) (q : EuclideanSpace ℝ (Fin (n + 1))) :
    insE i (q i) (dropE i q) = q := by
  simp [dropE, insE]

theorem norm_sq_dropE (i : Fin (n + 1)) (q : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖dropE i q‖ ^ 2 = ‖q‖ ^ 2 - q i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succAbove _ i]
  simp [dropE_apply]

theorem norm_sq_insE (i : Fin (n + 1)) (a : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    ‖insE i a w‖ ^ 2 = a ^ 2 + ‖w‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succAbove _ i]
  simp [insE]

theorem continuous_dropE (i : Fin (n + 1)) : Continuous (dropE (n := n) i) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => PiLp.continuous_apply 2 _ _)

theorem continuous_insE (i : Fin (n + 1)) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) => insE i p.1 p.2 :=
  (PiLp.continuous_toLp 2 _).comp (Continuous.finInsertNth i continuous_fst
    ((PiLp.continuous_ofLp 2 _).comp continuous_snd))

/-- A unit vector with `σ qᵢ > 0`, `σ = ±1`, has `qᵢ = σ √(1 − |q without i|²)`. -/
theorem apply_eq_of_hemi {i : Fin (n + 1)} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {q : EuclideanSpace ℝ (Fin (n + 1))} (hq : ‖q‖ = 1) (hpos : 0 < σ * q i) :
    q i = σ * √(1 - ‖dropE i q‖ ^ 2) := by
  rw [norm_sq_dropE, hq, one_pow, sub_sub_cancel, Real.sqrt_sq_eq_abs]
  rcases hσ with rfl | rfl
  · rw [one_mul] at hpos ⊢
    rw [abs_of_pos hpos]
  · rw [neg_one_mul, neg_pos] at hpos
    rw [abs_of_neg hpos]
    ring

/-! ### The hemisphere charts -/

/-- The open set `{(x, q) | σ qᵢ > 0}` of `ℝⁿ⁺¹ × Sⁿ`. -/
def hemi (i : Fin (n + 1)) (σ : ℝ) : TopologicalSpace.Opens (BallSphereInt n) :=
  ⟨{p | 0 < σ * (p.2 : EuclideanSpace ℝ (Fin (n + 1))) i},
    isOpen_lt continuous_const (continuous_const.mul
      ((PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp continuous_snd)))⟩

theorem mem_hemi {i : Fin (n + 1)} {σ : ℝ} {p : BallSphereInt n} :
    p ∈ hemi i σ ↔ 0 < σ * (p.2 : EuclideanSpace ℝ (Fin (n + 1))) i := Iff.rfl

/-- The unit ball of the model `ℝⁿ⁺¹ × ℝⁿ` (for the max norm). -/
def modelBall (n : ℕ) : TopologicalSpace.Opens (BallSphereModel n) := ⟨ball 0 1, isOpen_ball⟩

theorem mem_modelBall {w : BallSphereModel n} : w ∈ modelBall n ↔ ‖w.1‖ < 1 ∧ ‖w.2‖ < 1 := by
  change w ∈ ball (0 : BallSphereModel n) 1 ↔ _
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]

theorem norm_dropE_lt {i : Fin (n + 1)} {σ : ℝ} {q : EuclideanSpace ℝ (Fin (n + 1))}
    (hq : ‖q‖ = 1) (hpos : 0 < σ * q i) : ‖dropE i q‖ < 1 := by
  have h := norm_sq_dropE i q
  rw [hq] at h
  have hqi : q i ≠ 0 := fun h0 => by rw [h0, mul_zero] at hpos; exact lt_irrefl _ hpos
  have : 0 < q i ^ 2 := by positivity
  nlinarith [norm_nonneg (dropE i q)]

theorem norm_insE_hemi {i : Fin (n + 1)} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ < 1) :
    ‖insE i (σ * √(1 - ‖w‖ ^ 2)) w‖ = 1 := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h1 : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have h := norm_sq_insE i (σ * √(1 - ‖w‖ ^ 2)) w
  rw [mul_pow, hσ2, one_mul, Real.sq_sqrt h1, sub_add_cancel] at h
  nlinarith [norm_nonneg (insE i (σ * √(1 - ‖w‖ ^ 2)) w)]

theorem pos_insE_hemi {i : Fin (n + 1)} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ < 1) :
    0 < σ * insE i (σ * √(1 - ‖w‖ ^ 2)) w i := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [insE_apply_same, ← mul_assoc, hσ2, one_mul]
  exact Real.sqrt_pos.2 (by nlinarith [norm_nonneg w])

/-- **The hemisphere chart** `(x, q) ↦ (x / √(1 + |x|²), q without its coordinate i)` of
`{σ qᵢ > 0}` onto the unit ball of `ℝⁿ⁺¹ × ℝⁿ`. -/
def hemiHomeo (i : Fin (n + 1)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : hemi i σ ≃ₜ modelBall n where
  toFun p := ⟨((Homeomorph.unitBall p.1.1 : EuclideanSpace ℝ (Fin (n + 1))),
      dropE i (p.1.2 : EuclideanSpace ℝ (Fin (n + 1)))),
    mem_modelBall.2 ⟨mem_ball_zero_iff.1 (Homeomorph.unitBall p.1.1).2,
      norm_dropE_lt (mem_sphere_zero_iff_norm.1 p.1.2.2) p.2⟩⟩
  invFun w := ⟨(Homeomorph.unitBall.symm ⟨w.1.1, mem_ball_zero_iff.2 (mem_modelBall.1 w.2).1⟩,
      ⟨insE i (σ * √(1 - ‖w.1.2‖ ^ 2)) w.1.2,
        mem_sphere_zero_iff_norm.2 (norm_insE_hemi hσ (mem_modelBall.1 w.2).2)⟩),
    pos_insE_hemi hσ (mem_modelBall.1 w.2).2⟩
  left_inv p := by
    obtain ⟨⟨x, q⟩, hp⟩ := p
    have hq := mem_sphere_zero_iff_norm.1 q.2
    refine Subtype.ext (Prod.ext ?_ (Subtype.ext ?_))
    · simp
    · change insE i (σ * √(1 - ‖dropE i (q : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2))
        (dropE i (q : EuclideanSpace ℝ (Fin (n + 1)))) = q
      rw [← apply_eq_of_hemi hσ hq hp, insE_dropE]
  right_inv w := by
    obtain ⟨⟨u, v⟩, hw⟩ := w
    refine Subtype.ext (Prod.ext ?_ ?_)
    · simp
    · exact dropE_insE i _ v
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact continuous_subtype_val.comp (Homeomorph.unitBall.continuous.comp
        (continuous_fst.comp continuous_subtype_val))
    · exact (continuous_dropE i).comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_subtype_val))
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact Homeomorph.unitBall.symm.continuous.comp (Continuous.subtype_mk
        (continuous_fst.comp continuous_subtype_val) _)
    · refine Continuous.subtype_mk ((continuous_insE i).comp (Continuous.prodMk ?_ ?_)) _
      · exact continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub
          ((continuous_norm.comp (continuous_snd.comp continuous_subtype_val)).pow 2)))
      · exact continuous_snd.comp continuous_subtype_val

theorem hemiHomeo_apply_fst (i : Fin (n + 1)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : hemi i σ) :
    ((hemiHomeo i hσ p : modelBall n) : BallSphereModel n).1 =
      (Homeomorph.unitBall p.1.1 : EuclideanSpace ℝ (Fin (n + 1))) := rfl

theorem hemiHomeo_apply_snd (i : Fin (n + 1)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : hemi i σ) :
    ((hemiHomeo i hσ p : modelBall n) : BallSphereModel n).2 =
      dropE i (p.1.2 : EuclideanSpace ℝ (Fin (n + 1))) := rfl

/-- The chart as an open embedding into the model. -/
theorem isOpenEmbedding_hemiChart (i : Fin (n + 1)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsOpenEmbedding fun p : hemi i σ => ((hemiHomeo i hσ p : modelBall n) : BallSphereModel n) :=
  (modelBall n).isOpenEmbedding'.comp (hemiHomeo i hσ).isOpenEmbedding

instance connectedSpace_modelBall : ConnectedSpace (modelBall n) :=
  isConnected_iff_connectedSpace.1 ((convex_ball (0 : BallSphereModel n) 1).isConnected
    ⟨0, mem_ball_self one_pos⟩)

theorem connectedSpace_hemi (i : Fin (n + 1)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ConnectedSpace (hemi i σ) :=
  (hemiHomeo i hσ).symm.surjective.connectedSpace (hemiHomeo i hσ).symm.continuous

theorem connectedSpace_ballSphereInt (hn : 1 ≤ n) : ConnectedSpace (BallSphereInt n) := by
  have := connectedSpace_examplesSphere hn
  infer_instance

/-! ### The reflection in the first coordinate of the sphere -/

/-- The reflection `q ↦ (−q₀, q₁, …, qₙ)` of `ℝⁿ⁺¹`. -/
def reflE (q : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Function.update (WithLp.ofLp q) 0 (-q 0))

theorem reflE_apply (q : EuclideanSpace ℝ (Fin (n + 1))) (k : Fin (n + 1)) :
    reflE q k = if k = 0 then -q 0 else q k := by
  by_cases hk : k = 0
  · subst hk; simp [reflE]
  · simp [reflE, hk]

theorem reflE_reflE (q : EuclideanSpace ℝ (Fin (n + 1))) : reflE (reflE q) = q := by
  ext k
  rw [reflE_apply, reflE_apply, reflE_apply]
  split_ifs with hk <;> simp_all

theorem norm_reflE (q : EuclideanSpace ℝ (Fin (n + 1))) : ‖reflE q‖ = ‖q‖ := by
  have h : ‖reflE q‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    change reflE q k ^ 2 = q k ^ 2
    rw [reflE_apply]
    split_ifs with hk
    · rw [hk, neg_sq]
    · rfl
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem continuous_reflE : Continuous (reflE (n := n)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  by_cases hk : k = 0
  · subst hk
    simp only [Function.update_self]
    exact (PiLp.continuous_apply 2 _ 0).neg
  · simp only [Function.update_of_ne hk]
    exact PiLp.continuous_apply 2 _ k

/-- The reflection `q ↦ (−q₀, q₁, …, qₙ)` of `Sⁿ`. -/
def reflS (q : Examples.Sphere n) : Examples.Sphere n :=
  ⟨reflE q, mem_sphere_zero_iff_norm.2 (by rw [norm_reflE]; exact mem_sphere_zero_iff_norm.1 q.2)⟩

/-- **The reflection** `(x, q) ↦ (x, (−q₀, q₁, …, qₙ))` of `ℝⁿ⁺¹ × Sⁿ`. -/
def reflBS (n : ℕ) : BallSphereInt n ≃ₜ BallSphereInt n where
  toFun p := (p.1, reflS p.2)
  invFun p := (p.1, reflS p.2)
  left_inv _ := Prod.ext rfl (Subtype.ext (reflE_reflE _))
  right_inv _ := Prod.ext rfl (Subtype.ext (reflE_reflE _))
  continuous_toFun := continuous_fst.prodMk
    ((continuous_reflE.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  continuous_invFun := continuous_fst.prodMk
    ((continuous_reflE.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

theorem reflBS_apply (p : BallSphereInt n) : reflBS n p = (p.1, reflS p.2) := rfl

/-- The pole `(0, eₙ)`. -/
def poleBS (n : ℕ) : BallSphereInt n := (0, SphereDegree.pole n)

theorem poleBS_mem : poleBS n ∈ hemi (Fin.last n) 1 := by
  simp [mem_hemi, poleBS, SphereDegree.pole]

theorem reflBS_mem_hemi_last (hn : 1 ≤ n) {p : BallSphereInt n} (hp : p ∈ hemi (Fin.last n) 1) :
    reflBS n p ∈ hemi (Fin.last n) 1 := by
  have h0 : (Fin.last n) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  change 0 < 1 * reflE (p.2 : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)
  rw [reflE_apply]
  simpa [h0, mem_hemi] using hp

/-- The reflection of the coordinate `0` of `ℝⁿ`, `n ≥ 1`. -/
def reflDiag (hn : 1 ≤ n) : Fin n → ℝ := fun k => if k = ⟨0, hn⟩ then -1 else 1

theorem prod_reflDiag (hn : 1 ≤ n) : ∏ k, reflDiag hn k = -1 := by
  simp [reflDiag, Finset.prod_ite_eq']

/-- The reflection in coordinates of the chart over `qₙ > 0`. -/
def reflModel (hn : 1 ≤ n) : BallSphereModel n →L[ℝ] BallSphereModel n :=
  (ContinuousLinearMap.id ℝ _).prodMap (diagE (reflDiag hn))

theorem det_reflModel (hn : 1 ≤ n) : (reflModel hn).det = -1 := by
  rw [ContinuousLinearMap.det, reflModel, ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap]
  rw [← ContinuousLinearMap.det, ← ContinuousLinearMap.det, det_diagE, prod_reflDiag,
    ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id, one_mul]

theorem dropE_last_reflE (hn : 1 ≤ n) (q : EuclideanSpace ℝ (Fin (n + 1))) :
    dropE (Fin.last n) (reflE q) = diagE (reflDiag hn) (dropE (Fin.last n) q) := by
  ext k
  rw [diagE_apply, dropE_apply, dropE_apply, reflE_apply, Fin.succAbove_last, reflDiag]
  by_cases hk : k = ⟨0, hn⟩
  · subst hk
    have h0 : Fin.castSucc (⟨0, hn⟩ : Fin n) = 0 := rfl
    simp [h0]
  · have : Fin.castSucc k ≠ 0 := by
      intro h
      apply hk
      ext
      have := congrArg Fin.val h
      simpa using this
    simp [this, hk]

variable {N : ℕ}

/-- **The reflection reverses the orientation** of `ℝⁿ⁺¹ × Sⁿ`, `n ≥ 1`: its local index at the
pole `(0, eₙ)`, computed in the chart over `qₙ > 0`, is the sign of the determinant of a
coordinate reflection. -/
theorem comap_reflBS (hn : 1 ≤ n)
    (o : HomologicalOrientation (BallSphereInt n) (BallSphereModel n) N)
    (hN : finrank ℝ (BallSphereModel n) = N) :
    o.comap (reflBS n).isOpenEmbedding = -o := by
  have := connectedSpace_ballSphereInt hn
  refine OrientationCalculus.comap_eq_neg_of_localIndex o hN _ (poleBS n) ?_
  -- An orientation of the model.
  obtain ⟨O⟩ := nonempty_of_simplyConnectedSpace (M := BallSphereModel n) hN
  set U := hemi (Fin.last n) (1 : ℝ)
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have := connectedSpace_hemi (Fin.last n) h1
  set c := fun p : U => ((hemiHomeo (Fin.last n) h1 p : modelBall n) : BallSphereModel n)
  have hc : IsOpenEmbedding c := isOpenEmbedding_hemiChart (Fin.last n) h1
  -- The reflection restricted to `U`.
  set fU : C(U, U) := ⟨fun p => ⟨reflBS n p.1, reflBS_mem_hemi_last hn p.2⟩,
    ((reflBS n).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hloc := localIndex_comap hN o o U.isOpenEmbedding' U.isOpenEmbedding' (f := fU)
    (g := ⟨reflBS n, (reflBS n).continuous⟩) (x := ⟨poleBS n, poleBS_mem⟩)
    (Eventually.of_forall fun _ => rfl)
  change _ = o.localIndex o ⟨reflBS n, (reflBS n).continuous⟩ (poleBS n) at hloc
  rw [show (⟨⇑(reflBS n), (reflBS n).isOpenEmbedding.continuous⟩ : C(BallSphereInt n,
    BallSphereInt n)) = ⟨reflBS n, (reflBS n).continuous⟩ from rfl, ← hloc]
  -- In the chart over `qₙ > 0` the reflection is linear, of determinant `-1`.
  have hsd : (O.comap hc).localIndex (O.comap hc) fU ⟨poleBS n, poleBS_mem⟩ = -1 := by
    have h := O.localIndex_comap_eq_sign_det hN hc hc (f := fU) (φ := reflModel hn)
      (x := ⟨poleBS n, poleBS_mem⟩) (Eventually.of_forall fun z => ?_)
      (reflModel hn).hasFDerivAt (by rw [det_reflModel]; norm_num)
    · rw [h, det_reflModel]
      simp
    · refine Prod.ext rfl ?_
      change diagE (reflDiag hn) (dropE (Fin.last n) _) = dropE (Fin.last n) (reflE _)
      rw [dropE_last_reflE hn]
  rcases eq_or_eq_neg hN (O.comap hc) (o.comap U.isOpenEmbedding') with h | h
  · rw [h]; exact hsd
  · rw [h, localIndex_neg_left _ _ hN, localIndex_neg_right _ _ hN, neg_neg]; exact hsd

/-- The reflection carries `{q₀ < 0}` into `{q₀ > 0}`. -/
theorem reflBS_mem_hemi_zero {p : BallSphereInt n} (hp : p ∈ hemi 0 (-1)) :
    reflBS n p ∈ hemi 0 1 := by
  change 0 < 1 * reflE (p.2 : EuclideanSpace ℝ (Fin (n + 1))) 0
  have : 0 < -1 * (p.2 : EuclideanSpace ℝ (Fin (n + 1))) 0 := hp
  simp only [reflE_apply, reduceIte]
  linarith

theorem dropE_zero_reflE (q : EuclideanSpace ℝ (Fin (n + 1))) : dropE 0 (reflE q) = dropE 0 q := by
  ext k
  simp [dropE_apply, reflE_apply]

/-- **The two charts over `q₀ ≠ 0` induce opposite orientations.** If an orientation `o` of
`ℝⁿ⁺¹ × Sⁿ` agrees on `{q₀ > 0}` with the orientation `s` of the model pulled back by the chart, it
is opposite to the pulled-back orientation on `{q₀ < 0}`. -/
theorem comap_hemi_neg (hn : 1 ≤ n)
    (o : HomologicalOrientation (BallSphereInt n) (BallSphereModel n) N)
    (hN : finrank ℝ (BallSphereModel n) = N)
    {s : HomologicalOrientation (BallSphereModel n) (BallSphereModel n) N}
    (hplus : o.comap (hemi 0 (1 : ℝ)).isOpenEmbedding' =
      s.comap (isOpenEmbedding_hemiChart 0 (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1))) :
    o.comap (hemi 0 (-1 : ℝ)).isOpenEmbedding' =
      -s.comap (isOpenEmbedding_hemiChart 0 (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)) := by
  set r : hemi 0 (-1 : ℝ) → hemi 0 (1 : ℝ) := fun p => ⟨reflBS n p.1, reflBS_mem_hemi_zero p.2⟩
  have hr : IsOpenEmbedding r := by
    refine (IsOpenEmbedding.of_comp_iff r (hemi 0 (1 : ℝ)).isOpenEmbedding').1 ?_
    exact (reflBS n).isOpenEmbedding.comp (hemi 0 (-1 : ℝ)).isOpenEmbedding'
  have e1 := congrArg (fun t => t.comap hr) hplus
  rw [comap_comap_of_comp_eq o _ hr ((reflBS n).isOpenEmbedding.comp
      (hemi 0 (-1 : ℝ)).isOpenEmbedding') rfl,
    ← HomologicalOrientation.comap_comap o (reflBS n).isOpenEmbedding, comap_reflBS hn o hN,
    HomologicalOrientation.comap_neg,
    comap_comap_of_comp_eq s _ hr (isOpenEmbedding_hemiChart 0
      (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)) ?_] at e1
  · rw [← e1, neg_neg]
  · funext p
    refine Prod.ext rfl ?_
    change dropE 0 (reflE _) = dropE 0 _
    rw [dropE_zero_reflE]

end TopComb.BallSphereDegree
