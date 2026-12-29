module

public import TopComb.TolerantTverberg.Dimension.Collar
public import TopComb.TolerantTverberg.Dimension.PrismSignsDet

/-!
# Formula (B.5): the intersection numbers after a homotopy is inserted

The map `collarMap s f₀ G` is affine near its `r`-fold points on balanced tuples. At the points
that come from `f₀` the local signs are those of `f₀` (`CollarInput.inner`), at the points that come
from a crossing of `G` they are given by `exists_prismSign` (`CollarInput.isPrismPoint`).

* `collarStmt`: the statement `CollarStmt`, for `d = r k = e + 1`, `r ≥ 2`, `k ≥ 3`.
* `collarStmt_of_two_le`: the same for all `s ≥ 2` with `r s = (r - 1) (e + 1)`.

The numbering is that of arXiv:2612.30206.
-/

@[expose] public section

noncomputable section

open Finset TopComb Topology

namespace TopComb.TolerantTverberg.Dimension

variable {r N e s d : ℕ}

/-! ### General lemmas -/

theorem exists_dist_of_eventually {f g : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {σ : Finset (Fin (N + 1))} {x : Fin (N + 1) → ℝ}
    (h : ∀ᶠ z in 𝓝 x, z ∈ TopComb.face σ → f z = g z) :
    ∃ ε > 0, ∀ z ∈ TopComb.face σ, dist z x < ε → f z = g z := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
  exact ⟨ε, hε, fun z hz hd => h hd hz⟩

/-- If the derivatives along the faces are multiplied by a positive number, the local sign does not
change. -/
theorem localSign_eq_of_smul {f f' : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {σ : Fin r → Finset (Fin (N + 1))} {x x' : Fin r → Fin (N + 1) → ℝ}
    {L : Fin r → (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ)} {c : ℝ} (hc : 0 < c)
    (hL : ∀ i, ∀ v ∈ σ i, lineDeriv ℝ f (x i) (edgeVec (σ i) v) = L i (edgeVec (σ i) v))
    (hL' : ∀ i, ∀ v ∈ σ i, lineDeriv ℝ f' (x' i) (edgeVec (σ i) v) =
      (c • L i) (edgeVec (σ i) v)) :
    localSign f' σ x' = localSign f σ x := by
  by_cases h : #(colSet d σ) = r * d
  swap
  · simp [localSign, h]
  let q : Fin r × Fin d → ℝ := fun b => if (ofLex (colLabel σ h b)).1 = ⊤ then 1 else c
  have hq : ∀ b, 0 < q b := fun b => by
    simp only [q]
    split_ifs
    exacts [one_pos, hc]
  have hM : interMatrix f' σ x' h = interMatrix f σ x h * Matrix.diagonal q := by
    ext ⟨i, k⟩ b
    rw [Matrix.mul_diagonal, interMatrix_apply, interMatrix_apply]
    rcases mem_colSet.1 (colLabel_mem σ h b) with ⟨j, v, hv, hb⟩ | ⟨k', hb⟩
    · have hqb : q b = c := by simp [q, hb]
      rw [hqb, hb, colVec_coe hL j i (mem_of_mem_erase hv), colVec_coe
        (L := fun i => c • L i) hL' j i (mem_of_mem_erase hv)]
      split_ifs
      · rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      · rw [zero_mul]
    · have hqb : q b = 1 := by simp [q, hb]
      rw [hqb, hb, colVec_top, colVec_top, mul_one]
  rw [localSign_eq h, localSign_eq h, hM, Matrix.det_mul, Matrix.det_diagonal, sign_mul,
    sign_pos (prod_pos fun b _ => hq b), mul_one]

/-! ### The points that come from `f₀` -/

section Points

variable {f₀ : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ} {f g : (Fin (N + 1) → ℝ) → Fin e → ℝ}
  {G : ℝ → (Fin (N + 1) → ℝ) → Fin e → ℝ}

/-- The homothety `x ↦ 2 x - bary A`. -/
def expandAff (A : Finset (Fin (N + 1))) : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin (N + 1) → ℝ) :=
  (2 : ℝ) • AffineMap.id ℝ (Fin (N + 1) → ℝ) - AffineMap.const ℝ _ (bary A)

theorem expandAff_apply (A : Finset (Fin (N + 1))) (x : Fin (N + 1) → ℝ) :
    expandAff A x = (2 : ℝ) • x - bary A := by simp [expandAff]

theorem expandAff_linear (A : Finset (Fin (N + 1))) (x : Fin (N + 1) → ℝ) :
    (expandAff A).linear x = (2 : ℝ) • x := by simp [expandAff]

/-- The affine map `x ↦ F (2 x - bary A)`, raised by `1/2`. -/
def innerAff (A : Finset (Fin (N + 1))) (F : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin (e + 1) → ℝ)) :
    (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin (e + 1) → ℝ) :=
  F.comp (expandAff A) + AffineMap.const ℝ _ (lift 0 (1 / 2))

theorem CollarInput.exists_affine_inner (H : CollarInput r s f₀ f g G)
    {A : Finset (Fin (N + 1))} (hA : #A = s + 1) {x : Fin (N + 1) → ℝ}
    (hd : 1 / 2 < depth A ((2⁻¹ : ℝ) • (x + bary A))) {ε : ℝ} (hε : 0 < ε)
    {F : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin (e + 1) → ℝ)}
    (hF : ∀ z ∈ TopComb.face A, dist z x < ε → f₀ z = F z) :
    ∃ δ > 0, ∀ z ∈ TopComb.face A, dist z ((2⁻¹ : ℝ) • (x + bary A)) < δ →
      collarMap s f₀ G z = innerAff A F z := by
  refine exists_dist_of_eventually ?_
  have h1 := (continuous_depth A).continuousAt.eventually_const_lt hd
  have hc : Continuous fun z : Fin (N + 1) → ℝ => (2 : ℝ) • z - bary A :=
    (continuous_id.const_smul (2 : ℝ)).sub continuous_const
  have h2 : ∀ᶠ z in 𝓝 ((2⁻¹ : ℝ) • (x + bary A)), dist ((2 : ℝ) • z - bary A) x < ε := by
    refine (hc.dist continuous_const).continuousAt.eventually_lt_const ?_
    beta_reduce
    rw [smul_smul]
    norm_num [hε]
  filter_upwards [h1, h2] with z hz1 hz2 hz
  rw [collarMap_eq hA hz, H.collarFace_of_ge hA hz hz1.le, hF _ (expand_mem_face hz hz1.le) hz2]
  rw [← expandAff_apply]
  rfl

/-- At the `r`-fold points that come from `f₀` the new map is affine, with the local signs of
`f₀`. -/
theorem CollarInput.inner (H : CollarInput r s f₀ f g G) (hrs : r * s = (r - 1) * (e + 1))
    {A : Fin r → Finset (Fin (N + 1))} (hA : IsTuple (s + 1) A) {x : Fin r → Fin (N + 1) → ℝ}
    (hx : x ∈ interPts f₀ A) :
    (∀ i, IsAffineNear (collarMap s f₀ G) (A i) (innerPt A x i)) ∧
      localSign (collarMap s f₀ G) A (innerPt A x) = localSign f₀ A x := by
  have htr := (H.gp.transverse A (isCell_of_isTuple hrs hA) x hx).1
  have hmem := H.innerPt_mem hA hx
  choose hxo ε hε F hF using htr
  choose δ hδ hnear using fun i => H.exists_affine_inner (hA.1 i) (hmem.2 i) (hε i) (hF i)
  refine ⟨fun i => ⟨δ i, hδ i, _, hnear i⟩, ?_⟩
  refine localSign_eq_of_smul (L := fun i => (F i).linear) two_pos (fun i v hv => ?_)
    fun i v hv => ?_
  · have hne : (A i).Nonempty := ⟨v, hv⟩
    exact lineDeriv_eq_of_isAffineNear (hxo i) (hε i) (hF i) (minV_mem hne) hv
  · have hne : (A i).Nonempty := ⟨v, hv⟩
    have hop : innerPt A x i ∈ openFace (A i) := by
      have h1 := hmem.1.1 i
      refine ⟨h1.1, eq_of_subset_of_card_le h1.2 ?_⟩
      by_contra! hlt
      have h2 := depth_eq_zero h1 hlt
      have h3 := hmem.2 i
      rw [h2] at h3
      norm_num at h3
    have h4 := lineDeriv_eq_of_isAffineNear hop (hδ i) (hnear i) (minV_mem hne) hv
    refine h4.trans ?_
    rw [innerAff, AffineMap.add_linear, AffineMap.const_linear, add_zero, AffineMap.comp_linear,
      LinearMap.comp_apply]
    exact (congrArg _ (expandAff_linear _ _)).trans (map_smul _ _ _)

/-! ### The points that come from crossings -/

/-- The map `lift` as a linear map. -/
def liftLin (e : ℕ) : (Fin e → ℝ) × ℝ →ₗ[ℝ] (Fin (e + 1) → ℝ) where
  toFun q := lift q.1 q.2
  map_add' q q' := (lift_add _ _ _ _).symm
  map_smul' c q := by
    funext k
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp
    · simp [lift_castSucc]

theorem liftLin_apply (y : Fin e → ℝ) (t : ℝ) : liftLin e (y, t) = lift y t := rfl

/-- The linear part of `x ↦ (time, pushed radial projection)` on the prism over `A ∖ {w}`. -/
def outerLin (A : Finset (Fin (N + 1))) (w : Fin (N + 1)) :
    (Fin (N + 1) → ℝ) →ₗ[ℝ] ℝ × (Fin (N + 1) → ℝ) :=
  LinearMap.prod (-(4 * (#A : ℝ)) • LinearMap.proj w)
    (LinearMap.id + ((#A : ℝ) • (LinearMap.proj w : (Fin (N + 1) → ℝ) →ₗ[ℝ] ℝ)).smulRight
      (bary (A.erase w) - bary A))

theorem outerLin_apply (A : Finset (Fin (N + 1))) (w : Fin (N + 1)) (x : Fin (N + 1) → ℝ) :
    outerLin A w x = (-(4 * (#A * x w)), x + (#A * x w) • (bary (A.erase w) - bary A)) := by
  simp [outerLin, mul_assoc]

/-- The linear part of the new map near a point over a crossing; `B` is the affine map with
`G t z = B (t, z)`. -/
def prismLin (A : Finset (Fin (N + 1))) (w : Fin (N + 1))
    (B : ℝ × (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin e → ℝ)) :
    (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (e + 1) → ℝ) :=
  liftLin e ∘ₗ LinearMap.prod (B.linear ∘ₗ outerLin A w) ((#A : ℝ) • LinearMap.proj w)

theorem prismLin_apply (A : Finset (Fin (N + 1))) (w : Fin (N + 1))
    (B : ℝ × (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin e → ℝ)) (x : Fin (N + 1) → ℝ) :
    prismLin A w B x = lift (B.linear (outerLin A w x)) (#A * x w) := by
  simp [prismLin, liftLin_apply]

/-- The affine map that agrees with the new map near a point over a crossing. -/
def prismAff (A : Finset (Fin (N + 1))) (w : Fin (N + 1))
    (B : ℝ × (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin e → ℝ)) :
    (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin (e + 1) → ℝ) :=
  (prismLin A w B).toAffineMap + AffineMap.const ℝ _ (lift (B (1, 0)) 0)

theorem prismAff_apply (A : Finset (Fin (N + 1))) (w : Fin (N + 1))
    (B : ℝ × (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin e → ℝ)) (x : Fin (N + 1) → ℝ) :
    prismAff A w B x = prismLin A w B x + lift (B (1, 0)) 0 := rfl

/-- **Near a point over a crossing the new map is affine.** -/
theorem exists_affine_outer (hs : 1 ≤ s) {A : Finset (Fin (N + 1))} (hA : #A = s + 1)
    {w : Fin (N + 1)} (hw : w ∈ A) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε)
    {B : ℝ × (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin e → ℝ)}
    (hB : ∀ t' z, |t' - t| < ε → z ∈ TopComb.face (A.erase w) →
      dist z (bary (A.erase w)) < ε → G t' z = B (t', z)) :
    ∃ δ > 0, ∀ z ∈ TopComb.face A,
      dist z (((1 - t) / 4) • bary A + (1 - (1 - t) / 4) • bary (A.erase w)) < δ →
        collarMap s f₀ G z = prismAff A w B z := by
  obtain ⟨ht0, ht1⟩ := ht
  set μ : ℝ := (1 - t) / 4 with hμ
  have hμ0 : 0 < μ := by rw [hμ]; linarith
  have hμ1 : μ < 1 / 4 := by rw [hμ]; linarith
  have hU : #(A.erase w) = s := by rw [card_erase_of_mem hw, hA, Nat.add_sub_cancel]
  have hne : (A.erase w).Nonempty := card_pos.1 (by omega)
  have hz := bary_mem_face hne
  have hc := card_pos_real ⟨w, hw⟩
  have hc' := card_pos_real hne
  set x : Fin (N + 1) → ℝ := μ • bary A + (1 - μ) • bary (A.erase w) with hx
  have hxw : x w = μ * (#A : ℝ)⁻¹ := combination_apply_self hw hz
  have hdx : depth A x = μ := depth_combination hw hz (by linarith)
  refine exists_dist_of_eventually ?_
  have hcw : Continuous fun z : Fin (N + 1) → ℝ => (#A : ℝ) * z w :=
    continuous_const.mul (continuous_apply w)
  have hxμ : (#A : ℝ) * x w = μ := by rw [hxw]; field_simp
  -- the least coordinate
  have h1 : ∀ᶠ z : Fin (N + 1) → ℝ in 𝓝 x, ∀ v ∈ A.erase w, z w < z v := by
    refine (Filter.eventually_all_finset _).2 fun v hv => ?_
    refine (continuous_apply w).continuousAt.eventually_lt (continuous_apply v).continuousAt ?_
    change x w < x v
    rw [hxw]
    simp only [hx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bary_of_mem (mem_of_mem_erase hv),
      bary_of_mem hv]
    have : 0 < (1 - μ) * (#(A.erase w) : ℝ)⁻¹ := mul_pos (by linarith) (inv_pos.2 hc')
    linarith
  have h2 : ∀ᶠ z : Fin (N + 1) → ℝ in 𝓝 x, (#A : ℝ) * z w < 1 / 4 :=
    hcw.continuousAt.eventually_lt_const (by beta_reduce; rw [hxμ]; exact hμ1)
  -- the radial projection
  have h3 : ∀ᶠ z in 𝓝 x, radial A z ∈ TopComb.face (A.erase w) →
      ∀ ν : ℝ, push s ν (radial A z) = radial A z + ν • (bary (A.erase w) - radial A z) := by
    have hopen : IsOpen {z | depth A z ≠ 1} := isOpen_ne_fun (continuous_depth A) continuous_const
    have hat : ContinuousAt (radial A) x := continuousOn_radial.continuousAt
      (hopen.mem_nhds (by rw [Set.mem_ofPred_eq, hdx]; linarith))
    have hrx : radial A x = bary (A.erase w) := radial_combination hw hz (by linarith)
    have h4 := eventually_push_eq hU hs
    rw [← hrx] at h4
    have h5 := hat.eventually h4
    rwa [hrx] at h5
  -- the time and the place
  have h4 : ∀ᶠ z : Fin (N + 1) → ℝ in 𝓝 x, |1 - 4 * ((#A : ℝ) * z w) - t| < ε := by
    have hcc : Continuous fun z : Fin (N + 1) → ℝ => |1 - 4 * ((#A : ℝ) * z w) - t| :=
      ((continuous_const.sub (continuous_const.mul hcw)).sub continuous_const).abs
    refine hcc.continuousAt.eventually_lt_const ?_
    beta_reduce
    rw [hxμ, hμ]
    have : 1 - 4 * ((1 - t) / 4) - t = 0 := by ring
    rw [this, abs_zero]
    exact hε
  have h5 : ∀ᶠ z : Fin (N + 1) → ℝ in 𝓝 x,
      dist (z + ((#A : ℝ) * z w) • (bary (A.erase w) - bary A)) (bary (A.erase w)) < ε := by
    have hcc : Continuous fun z : Fin (N + 1) → ℝ =>
        dist (z + ((#A : ℝ) * z w) • (bary (A.erase w) - bary A)) (bary (A.erase w)) :=
      (continuous_id.add (hcw.smul continuous_const)).dist continuous_const
    refine hcc.continuousAt.eventually_lt_const ?_
    beta_reduce
    rw [hxμ, hx]
    have : μ • bary A + (1 - μ) • bary (A.erase w) + μ • (bary (A.erase w) - bary A) =
        bary (A.erase w) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [this, dist_self]
    exact hε
  filter_upwards [h1, h2, h3, h4, h5] with z hz1 hz2 hz3 hz4 hz5 hzA
  have hmin : ∀ v ∈ A, z w ≤ z v := fun v hv => by
    by_cases hvw : v = w
    · rw [hvw]
    · exact (hz1 v (mem_erase.2 ⟨hvw, hv⟩)).le
  have hd : depth A z = #A * z w := depth_eq hw hmin
  set m : ℝ := (#A : ℝ) * z w with hm
  have hr1 := radial_mem_face hzA (by rw [hd]; linarith) hw hmin
  have hpush : push s (collarPush m) (radial A z) = z + m • (bary (A.erase w) - bary A) := by
    rw [collarPush, min_eq_left (by linarith), hz3 hr1]
    have h6 := eq_add_radial (x := z) (A := A) (by rw [hd]; linarith)
    rw [hd] at h6
    conv_rhs => rw [h6]
    rw [sub_smul, one_smul, smul_sub, smul_sub]
    abel
  have hmem := push_radial_mem_face (s := s) hzA (by rw [hd]; linarith) hw hmin
  rw [hd, hpush] at hmem
  rw [collarMap_eq hA hzA, collarFace_of_le (by rw [hd]; linarith), hd, hpush, collarTime,
    max_eq_right (by linarith), hB _ _ hz4 hmem hz5, prismAff_apply, prismLin_apply, lift_add,
    add_zero, outerLin_apply, ← hm]
  congr 1
  have h7 : ((1 - 4 * m, z + m • (bary (A.erase w) - bary A)) : ℝ × (Fin (N + 1) → ℝ)) =
      (-(4 * m), z + m • (bary (A.erase w) - bary A)) +ᵥ ((1, 0) : ℝ × (Fin (N + 1) → ℝ)) := by
    rw [vadd_eq_add, Prod.mk_add_mk, add_zero]
    congr 1
    ring
  rw [h7, B.map_vadd, vadd_eq_add]

/-- The point of the new map over a crossing is a prism point, and the new map is affine there. -/
theorem CollarInput.outer {t : ℕ} (H : CollarInput r (t + 1) f₀ f g G)
    {A : Fin r → Finset (Fin (N + 1))} (hA : IsTuple (t + 1 + 1) A) {w : Fin r → Fin (N + 1)}
    (hw : ∀ i, w i ∈ A i) {p : ℝ × (Fin r → Fin (N + 1) → ℝ)}
    (hp : p ∈ homInterPts G (facets A w)) :
    (∀ i, IsAffineNear (collarMap (t + 1) f₀ G) (A i) (outerPt A p i)) ∧
      ∃ L M τ, IsPrismPoint t (collarMap (t + 1) f₀ G) G A w (outerPt A p) p L M τ 4 := by
  have hU := isTuple_facets hA hw
  have hne : ∀ i, (facets A w i).Nonempty := fun i => card_pos.1 (by rw [hU.1 i]; omega)
  have hb := H.hom.eq_bary hU hp
  obtain ⟨ht, hpo, hB, -⟩ := (H.hom.crossing _ hU p hp).2
  choose ε hε B hB using hB
  have hmem := H.outerPt_mem (by omega) hA hw hp
  have hx : ∀ i, outerPt A p i =
      ((1 - p.1) / 4) • bary (A i) + (1 - (1 - p.1) / 4) • bary ((A i).erase (w i)) := fun i => by
    rw [outerPt, hb i]
    rfl
  choose δ hδ hnear using fun i => exists_affine_outer (f₀ := f₀) (s := t + 1) (by omega) (hA.1 i)
    (hw i) ht (hε i) (B := B i) fun t' z h1 h2 h3 => hB i t' z h1 h2 (by rw [hb i]; exact h3)
  have hnear' : ∀ i, ∀ z ∈ TopComb.face (A i), dist z (outerPt A p i) < δ i →
      collarMap (t + 1) f₀ G z = prismAff (A i) (w i) (B i) z := fun i => by
    rw [hx i]
    exact hnear i
  refine ⟨fun i => ⟨δ i, hδ i, _, hnear' i⟩, fun i => prismLin (A i) (w i) (B i),
    fun i => (B i).linear ∘ₗ LinearMap.inr ℝ ℝ _, fun i => (B i).linear (1, 0), hA.1, hw,
    fun i v hv => ?_, fun i v hv => ?_, fun i k => ?_, by norm_num, fun i v hv => ?_, fun i => ?_⟩
  · -- the derivative of the new map
    have hop : outerPt A p i ∈ openFace (A i) := by
      have h1 := hmem.1.1 i
      refine ⟨h1.1, eq_of_subset_of_card_le h1.2 ?_⟩
      by_contra! hlt
      have h2 := depth_eq_zero h1 hlt
      rw [hmem.2 i] at h2
      linarith [ht.2]
    refine (lineDeriv_eq_of_isAffineNear hop (hδ i) (hnear' i) (minV_mem ⟨v, hv⟩) hv).trans ?_
    rw [prismAff, AffineMap.add_linear, AffineMap.const_linear, add_zero]
    rfl
  · -- the derivative of `G` along the facet
    have h1 : ∀ z ∈ TopComb.face (facets A w i), dist z (p.2 i) < ε i → G p.1 z =
        ((B i).comp (((LinearMap.inr ℝ ℝ (Fin (N + 1) → ℝ)).toAffineMap) +
          AffineMap.const ℝ _ ((p.1, 0) : ℝ × (Fin (N + 1) → ℝ)))) z := fun z hz hd => by
      rw [hB i p.1 z (by rw [sub_self, abs_zero]; exact hε i) hz hd]
      simp
    refine (lineDeriv_eq_of_isAffineNear (hpo i) (hε i) h1 (minV_mem ⟨v, hv⟩) hv).trans ?_
    rw [AffineMap.comp_linear, AffineMap.add_linear, AffineMap.const_linear, add_zero]
    rfl
  · -- the derivative of `G` in time
    have h1 : ∀ u : ℝ, ((u, p.2 i) : ℝ × (Fin (N + 1) → ℝ)) =
        ((u - p.1) • ((1, 0) : ℝ × (Fin (N + 1) → ℝ))) +ᵥ (p.1, p.2 i) := fun u => by
      simp
    have h2 : (fun u => G u (p.2 i) k) =ᶠ[𝓝 p.1]
        fun u => (u - p.1) * (B i).linear (1, 0) k + B i (p.1, p.2 i) k := by
      filter_upwards [Metric.ball_mem_nhds p.1 (hε i)] with u hu
      rw [hB i u (p.2 i) (by simpa [Real.dist_eq] using hu) (hp.2.1 i)
        (by rw [dist_self]; exact hε i), h1 u, (B i).map_vadd, map_smul]
      rfl
    rw [h2.deriv_eq]
    have h3 : HasDerivAt (fun u : ℝ => (u - p.1) * (B i).linear (1, 0) k + B i (p.1, p.2 i) k)
        (1 * (B i).linear (1, 0) k) p.1 :=
      (((hasDerivAt_id p.1).sub_const p.1).mul_const _).add_const _
    rw [h3.deriv, one_mul]
  · -- the edges of the facet
    have h1 : edgeVec (facets A w i) v (w i) = 0 := edgeVec_eq_zero hv (notMem_erase _ _)
    rw [prismLin_apply, outerLin_apply, h1]
    simp
  · -- the direction between the barycenters
    have h1 : (#(A i) : ℝ) * (bary (A i) - bary (facets A w i)) (w i) = 1 := by
      rw [Pi.sub_apply, bary_of_mem (hw i),
        bary_of_notMem (s := facets A w i) (notMem_erase (w i) (A i)), sub_zero]
      exact mul_inv_cancel₀ (card_pos_real ⟨_, hw i⟩).ne'
    rw [prismLin_apply, outerLin_apply, h1, one_smul]
    congr 1
    have h2 : ((-(4 * 1), bary (A i) - bary (facets A w i) +
        (bary ((A i).erase (w i)) - bary (A i))) : ℝ × (Fin (N + 1) → ℝ)) =
        (-4 : ℝ) • ((1, 0) : ℝ × (Fin (N + 1) → ℝ)) := by
      rw [show bary ((A i).erase (w i)) = bary (facets A w i) from rfl]
      simp
    rw [h2, map_smul, neg_smul]

/-! ### The intersection numbers -/

theorem innerPt_injective (A : Fin r → Finset (Fin (N + 1))) : Function.Injective (innerPt A) := by
  intro x y h
  funext i
  have h1 := smul_right_injective _ (by norm_num : (2⁻¹ : ℝ) ≠ 0) (congrFun h i)
  exact add_right_cancel h1

/-- The points over different facet tuples are different. -/
theorem outerPt_ne {A : Fin r → Finset (Fin (N + 1))} (hA : IsTuple (s + 1) A)
    (hG : IsCrossingHomotopy r s f g G) {w w' : Fin r → Fin (N + 1)} (hw : ∀ i, w i ∈ A i)
    (hw' : ∀ i, w' i ∈ A i) (hww : w ≠ w') {p p' : ℝ × (Fin r → Fin (N + 1) → ℝ)}
    (hp : p ∈ homInterPts G (facets A w)) (hp' : p' ∈ homInterPts G (facets A w')) :
    outerPt A p ≠ outerPt A p' := by
  have key : ∀ {w w' : Fin r → Fin (N + 1)} {p p' : ℝ × (Fin r → Fin (N + 1) → ℝ)} {i : Fin r},
      (∀ i, w i ∈ A i) → (∀ i, w' i ∈ A i) → w i ≠ w' i → p ∈ homInterPts G (facets A w) →
      p' ∈ homInterPts G (facets A w') → outerPt A p i (w i) < outerPt A p i (w' i) := by
    intro w w' p p' i hw hw' hi hp hp'
    have hU := isTuple_facets hA hw
    have ht := (hG.crossing _ hU p hp).2.1
    have hm : w' i ∈ facets A w i := mem_erase.2 ⟨hi.symm, hw' i⟩
    have h1 : (0 : ℝ) < (1 - (1 - p.1) / 4) * (#(facets A w i) : ℝ)⁻¹ :=
      mul_pos (by linarith [ht.1]) (inv_pos.2 (card_pos_real ⟨_, hm⟩))
    simp only [outerPt, hG.eq_bary hU hp i, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      bary_of_mem (hw i), bary_of_mem (hw' i), bary_of_mem hm,
      bary_of_notMem (show w i ∉ facets A w i from notMem_erase _ _)]
    linarith
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hww
  intro h
  have h1 := key hw hw' hi hp hp'
  have h2 := key hw' hw hi.symm hp' hp
  rw [h] at h1
  exact lt_asymm h1 h2

theorem injOn_outerPt (hr : 1 ≤ r) {A : Fin r → Finset (Fin (N + 1))} (hA : IsTuple (s + 1) A)
    (hG : IsCrossingHomotopy r s f g G) {w : Fin r → Fin (N + 1)} (hw : ∀ i, w i ∈ A i) :
    Set.InjOn (outerPt A) (homInterPts G (facets A w)) := by
  intro p hp p' hp' h
  have hU := isTuple_facets hA hw
  have h2 : p.2 = p'.2 := funext fun i => by rw [hG.eq_bary hU hp, hG.eq_bary hU hp']
  refine Prod.ext ?_ h2
  have h3 := congrFun (congrFun h ⟨0, hr⟩) (w ⟨0, hr⟩)
  simp only [outerPt, hG.eq_bary hU hp, hG.eq_bary hU hp', Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, bary_of_mem (hw _),
    bary_of_notMem (show w ⟨0, hr⟩ ∉ facets A w ⟨0, hr⟩ from notMem_erase _ _), mul_zero,
    add_zero] at h3
  have h4 := mul_right_cancel₀ (inv_pos.2 (card_pos_real ⟨_, hw ⟨0, hr⟩⟩)).ne' h3
  linarith

/-- **Formula (B.5) of arXiv:2612.30206.** -/
theorem CollarInput.interNum_eq (H : CollarInput r s f₀ f g G) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hrs : r * s = (r - 1) * (e + 1)) {A : Fin r → Finset (Fin (N + 1))}
    (hA : IsTuple (s + 1) A) {κ : ℤ}
    (hκ : ∀ w, (∀ i, w i ∈ A i) → ∀ p ∈ homInterPts G (facets A w),
      localSign (collarMap s f₀ G) A (outerPt A p) =
        κ * (facetSign A w * crossSign G (facets A w) p)) :
    interNum (collarMap s f₀ G) A = interNum f₀ A +
      κ * ∑ w ∈ Fintype.piFinset A, facetSign A w * crossNum G (facets A w) := by
  have hmem : ∀ {w}, w ∈ Fintype.piFinset A → ∀ i, w i ∈ A i := fun h => Fintype.mem_piFinset.1 h
  have hfin₀ := H.gp.finite A (isCell_of_isTuple hrs hA)
  have hfin : ∀ w ∈ (Fintype.piFinset A : Set (Fin r → Fin (N + 1))),
      (outerPt A '' homInterPts G (facets A w)).Finite := fun w hw =>
    (H.hom.finite _ (isTuple_facets hA (hmem hw))).image _
  have hdisj : Disjoint (innerPt A '' interPts f₀ A)
      (⋃ w ∈ (Fintype.piFinset A : Set (Fin r → Fin (N + 1))),
        outerPt A '' homInterPts G (facets A w)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ h
    obtain ⟨w, hw, p, hp, h⟩ := Set.mem_iUnion₂.1 h
    have h1 := (H.innerPt_mem hA hx).2 ⟨0, hr⟩
    rw [← h, (H.outerPt_mem hs hA (hmem hw) hp).2] at h1
    have := (H.hom.crossing _ (isTuple_facets hA (hmem hw)) p hp).2.1.1
    linarith
  have hpair : (Fintype.piFinset A : Set (Fin r → Fin (N + 1))).PairwiseDisjoint fun w =>
      outerPt A '' homInterPts G (facets A w) := by
    intro w hw w' hw' hww
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', h⟩
    exact outerPt_ne hA H.hom (hmem hw) (hmem hw') hww hp hp' h.symm
  rw [interNum, H.interPts_collarMap hs hA, finsum_mem_union hdisj (hfin₀.image _)
    ((Finset.finite_toSet _).biUnion hfin), finsum_mem_image (innerPt_injective A).injOn,
    finsum_mem_biUnion hpair (Finset.finite_toSet _) hfin, finsum_mem_coe_finset, mul_sum]
  congr 1
  · exact finsum_mem_congr rfl fun x hx => (H.inner hrs hA hx).2
  · refine sum_congr rfl fun w hw => ?_
    rw [finsum_mem_image (injOn_outerPt hr hA H.hom (hmem hw)), crossNum, ← mul_assoc,
      mul_finsum_mem]
    refine finsum_mem_congr rfl fun p hp => ?_
    rw [hκ w (hmem hw) p hp, mul_assoc]

end Points

/-- **The insertion of a homotopy**, formula (B.5), for all `s ≥ 2` with `r s = (r - 1) (e + 1)`. -/
theorem collarStmt_of_two_le (hr : 1 ≤ r) (hs : 2 ≤ s) (hrs : r * s = (r - 1) * (e + 1)) :
    CollarStmt r s e := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hrs' : r * (t + 1) + (e + 1) = r * (e + 1) := by
    obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    rw [hrs, Nat.add_sub_cancel]
    ring
  obtain ⟨κ, hκ, hsign⟩ := exists_prismSign hrs'
  refine ⟨κ, hκ, fun N f₀ f g G h1 h2 h3 h4 h5 h6 => ?_⟩
  have H : CollarInput r (t + 1) f₀ f g G := ⟨h1, h2, h3, h4, h5, h6⟩
  have hhalf := H.isHalfSpaceMap hr hs hrs
  have hs1 : ∀ {A : Fin r → Finset (Fin (N + 1))}, IsTuple (t + 1 + 1) A → ∀ w,
      (∀ i, w i ∈ A i) → ∀ p ∈ homInterPts G (facets A w),
      localSign (collarMap (t + 1) f₀ G) A (outerPt A p) =
        κ * (facetSign A w * crossSign G (facets A w) p) := fun hA w hw p hp => by
    obtain ⟨L, M, τ, hP⟩ := (H.outer hA hw hp).2
    exact hsign N _ G _ w _ p L M τ 4 hP
  refine ⟨collarMap (t + 1) f₀ G, hhalf, ⟨hhalf.continuousOn, fun σ hσ hlt => ?_, fun σ hσ => ?_,
    fun σ hσ x hx => ?_⟩, fun A hA => H.interNum_eq hr (by omega) hrs hA (hs1 hA)⟩
  · exact hhalf.interPts_eq_empty_of_prodDim_lt hσ (by rw [hrs]; exact hlt)
  · have hA := isTuple_of_isCell hrs hσ
    rw [H.interPts_collarMap (by omega) hA]
    refine ((H.gp.finite σ hσ).image _).union ((Finset.finite_toSet _).biUnion fun w hw => ?_)
    exact (H.hom.finite _ (isTuple_facets hA (Fintype.mem_piFinset.1 hw))).image _
  · have hA := isTuple_of_isCell hrs hσ
    have hop := fun i => mem_openFace_of_mem_interPts hhalf hA hx i
    rcases H.exists_of_mem hA hx with ⟨y, hy, rfl⟩ | ⟨w, hw, p, hp, rfl⟩
    · obtain ⟨h7, h8⟩ := H.inner hrs hA hy
      exact ⟨fun i => ⟨hop i, h7 i⟩, by rw [h8]; exact (H.gp.transverse σ hσ y hy).2⟩
    · refine ⟨fun i => ⟨hop i, (H.outer hA hw hp).1 i⟩, ?_⟩
      rw [hs1 hA w hw p hp]
      have h9 := (H.hom.crossing _ (isTuple_facets hA hw) p hp).2.2.2.2
      refine mul_ne_zero (by rcases hκ with h | h <;> simp [h]) (mul_ne_zero ?_ h9)
      exact prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (by norm_num)

/-- The insertion of a homotopy for `d = r k = e + 1` with `r ≥ 2` and `k ≥ 3`. -/
theorem collarStmt {k : ℕ} (hr : 2 ≤ r) (hk : 3 ≤ k) (he : r * k = e + 1) :
    CollarStmt r ((r - 1) * k) e := by
  refine collarStmt_of_two_le (by omega) ?_ (by rw [← he]; ring)
  have : 1 * 3 ≤ (r - 1) * k := Nat.mul_le_mul (by omega) hk
  omega

end TopComb.TolerantTverberg.Dimension
