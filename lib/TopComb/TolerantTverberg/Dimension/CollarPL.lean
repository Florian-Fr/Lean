module

public import TopComb.TolerantTverberg.Dimension.CollarSign
public import TopComb.EquivariantTriangulation.Model
public import TopComb.PLApprox.GP
public import TopComb.PLMfd.Geometric
public import TopComb.PLTop.Margin

/-!
# A piecewise linear half-space map with the same intersection numbers (Lemma B.3)

Let `f` be a half-space map in general position on the `s`-skeleton that is only continuous. Its
interpolation on a fine subdivision agrees with `f` near the `r`-fold points, since `f` is affine
there, and has no other `r`-fold points. It maps `L` to `H`, but it may also map other points close
to `L` to `H`. For this reason a small piecewise linear function that is positive exactly near `L`
and off `L` (`bump`) is added to the height.

* `exists_fine_interp`: interpolations of small mesh are close to the map.
* `exists_margin_off`: outside the neighbourhoods of the `r`-fold points the images are apart.
* `plStmt`: the statement `PLStmt`, for `d = r k = e + 1`, `r ≥ 2`, `k ≥ 3`.
* `plStmt_of_one_le`: the same for all `r ≥ 1` and `s` with `r s = (r - 1) (e + 1)`.

The numbering is that of arXiv:2612.30206.
-/

@[expose] public section

noncomputable section

open Finset TopComb Topology

namespace TopComb.TolerantTverberg.Dimension

variable {r N e s d : ℕ}

/-! ### The correction of the height -/

/-- The sum of the depths in all `s`-faces. On the `s`-skeleton it vanishes exactly on `L`. -/
def totalDepth (s : ℕ) (x : Fin (N + 1) → ℝ) : ℝ :=
  ∑ A ∈ (univ : Finset (Fin (N + 1))).powersetCard (s + 1), depth A x

theorem continuous_totalDepth (s : ℕ) : Continuous (totalDepth (N := N) s) :=
  continuous_finsetSum _ fun A _ => continuous_depth A

theorem totalDepth_nonneg {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) : 0 ≤ totalDepth s x :=
  sum_nonneg fun _ _ => depth_nonneg_of_mem hx

theorem totalDepth_eq_zero {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) (h : #(supp x) ≤ s) :
    totalDepth s x = 0 :=
  sum_eq_zero fun A hA => depth_eq_zero_of_card_lt hx (by rw [(mem_powersetCard.1 hA).2]; omega)

theorem totalDepth_pos {x : Fin (N + 1) → ℝ} {A : Finset (Fin (N + 1))} (hA : #A = s + 1)
    (hx : x ∈ openFace A) : 0 < totalDepth s x :=
  (depth_pos hx).trans_le (single_le_sum (f := fun A => depth A x)
    (fun _ _ => depth_nonneg_of_mem hx.1) (mem_powersetCard.2 ⟨subset_univ A, hA⟩))

/-- The function that is added to the height. -/
def bump (s : ℕ) (δ : ℝ) (x : Fin (N + 1) → ℝ) : ℝ :=
  min (totalDepth s x) (max 0 (δ - totalDepth s x))

theorem bump_nonneg {δ : ℝ} {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) : 0 ≤ bump s δ x :=
  le_min (totalDepth_nonneg hx) (le_max_left _ _)

theorem bump_le {δ : ℝ} (hδ : 0 ≤ δ) {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) :
    bump s δ x ≤ δ :=
  (min_le_right _ _).trans (max_le hδ (by linarith [totalDepth_nonneg (s := s) hx]))

theorem bump_eq_zero {δ : ℝ} {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N)
    (h : δ ≤ totalDepth s x) : bump s δ x = 0 := by
  rw [bump, max_eq_left (by linarith), min_eq_right (totalDepth_nonneg hx)]

theorem isPLOn_depth (A : Finset (Fin (N + 1))) (S : Set (Fin (N + 1) → ℝ)) :
    TauCeti.IsPLOn (depth A) S := by
  by_cases hA : A.Nonempty
  · have hinf : TauCeti.IsPLOn (fun x : Fin (N + 1) → ℝ => A.inf' hA x) S := by
      induction hA using Finset.Nonempty.cons_induction with
      | singleton a =>
        simpa using MW.LinearFrame.Cap.isPLOn_linearMap
          (LinearMap.proj a : (Fin (N + 1) → ℝ) →ₗ[ℝ] ℝ) S
      | cons a A ha hA ih =>
        simp only [Finset.inf'_cons hA]
        exact isPLOn_min (MW.LinearFrame.Cap.isPLOn_linearMap
          (LinearMap.proj a : (Fin (N + 1) → ℝ) →ₗ[ℝ] ℝ) S) ih
    exact (isPLOn_const_mul hinf (#A : ℝ)).congr fun x _ => by rw [depth, dite_eq_left hA]
  · exact (MW.LinearFrame.Cap.isPLOn_const (0 : ℝ) S).congr fun x _ => by
      rw [depth, dite_eq_right hA]

theorem isPLOn_bump (s : ℕ) (δ : ℝ) (S : Set (Fin (N + 1) → ℝ)) :
    TauCeti.IsPLOn (bump s δ) S := by
  have h1 : TauCeti.IsPLOn (totalDepth (N := N) s) S :=
    EquivariantTriangulation.isPLOn_sum _ fun A _ => isPLOn_depth A S
  refine isPLOn_min h1 (isPLOn_max (MW.LinearFrame.Cap.isPLOn_const 0 S) ?_)
  exact (isPLOn_add (MW.LinearFrame.Cap.isPLOn_const δ S) (isPLOn_neg h1)).congr
    fun x _ => sub_eq_add_neg _ _

/-! ### Interpolation -/

section Interp

open PLApprox

variable {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {m : ℕ} {x : Fin (N + 1) → ℝ}

/-- The interpolation of `f` on the subdivision of mesh `1/m`. -/
def meshMap (m : ℕ) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : (Fin (N + 1) → ℝ) → Fin d → ℝ :=
  interp m fun b => f (pt m b)

theorem meshMap_eq_sum (m : ℕ) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (x : Fin (N + 1) → ℝ) :
    meshMap m f x = ∑ b ∈ carrierL m x, ψ m b x • f (pt m b) :=
  (sum_carrierL m x _).symm

/-- If `f` is affine on the carrier of `x`, the interpolation has the same value at `x`. -/
theorem meshMap_eq_of_affine (hm : 0 < m) (hx : x ∈ Simplex N)
    (g : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ))
    (h : ∀ b ∈ carrierL m x, f (pt m b) = g (pt m b)) : meshMap m f x = g x := by
  have hg : ∀ y, g y = g.linear y + g 0 := fun y => congrFun g.decomp y
  have h1 := sum_carrierL m x (pt m)
  rw [sum_ψ_smul_pt hm hx] at h1
  rw [meshMap_eq_sum, sum_congr rfl fun b hb => by rw [h b hb, hg, smul_add], sum_add_distrib,
    ← sum_smul, sum_carrierL_ψ hx, one_smul, hg x]
  congr 1
  conv_rhs => rw [← h1]
  simp only [map_sum, map_smul]

/-- **Interpolations of small mesh.** -/
theorem exists_fine_interp (K : Cx N) (hf : ContinuousOn f K.space) {ε ρ : ℝ} (hε : 0 < ε)
    (hρ : 0 < ρ) : ∃ m > 0, (∀ x ∈ K.space, ‖meshMap m f x - f x‖ < ε) ∧
      ∀ x ∈ Simplex N, ∀ b ∈ carrierL m x, dist (pt m b) x < ρ := by
  obtain ⟨η, hη, hU⟩ := Metric.uniformContinuousOn_iff.1
    (K.isCompact_space.uniformContinuousOn_of_continuous hf) ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / min η ρ)
  have hηρ : 0 < min η ρ := lt_min hη hρ
  have hm' : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm0 : 0 < m := by exact_mod_cast hm'
  have h2m : 2 / (m : ℝ) < min η ρ := by
    rw [div_lt_iff₀ hm']
    rw [div_lt_iff₀ hηρ] at hm
    linarith
  have hd : ∀ x ∈ Simplex N, ∀ b ∈ carrierL m x, dist (pt m b) x < min η ρ := fun x hx b hb => by
    refine (dist_pi_lt_iff hηρ).2 fun v => ?_
    rw [Real.dist_eq, abs_sub_comm]
    exact (abs_sub_pt_lt hm0 hx.2 (mem_filter.1 hb).2 v).trans h2m
  refine ⟨m, hm0, fun x hx => ?_, fun x hx b hb => (hd x hx b hb).trans_le (min_le_right _ _)⟩
  have hxS : x ∈ Simplex N := ⟨hx.1, hx.2.1⟩
  rw [← dist_eq_norm, meshMap_eq_sum]
  refine (convex_ball (f x) ε).sum_mem (fun b _ => ψ_nonneg m b x) (sum_carrierL_ψ hxS)
    fun b hb => ?_
  obtain ⟨hbL, hψ⟩ := mem_filter.1 hb
  exact hU _ (pt_mem_space hm0 hx hbL hψ) x hx ((hd x hxS b hb).trans_le (min_le_left _ _))

end Interp

/-! ### Margins -/

/-- Outside the neighbourhoods of the `r`-fold points two of the image points have a positive
distance. -/
theorem exists_margin_off {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f K.space) {A : Fin r → Finset (Fin (N + 1))} (hA : ∀ i, A i ∈ K.faces)
    {η : ℝ} (hη : 0 < η) :
    ∃ c > 0, ∀ x : Fin r → Fin (N + 1) → ℝ, (∀ i, x i ∈ TopComb.face (A i)) →
      (∀ y ∈ interPts f A, η ≤ dist x y) → ∃ i j, c ≤ dist (f (x i)) (f (x j)) := by
  set C : Set (Fin r → Fin (N + 1) → ℝ) :=
    (Set.univ.pi fun i => TopComb.face (A i)) ∩ ⋂ y ∈ interPts f A, {x | η ≤ dist x y} with hC
  have hCc : IsCompact C := (isCompact_univ_pi fun i => TopComb.isCompact_face (A i)).inter_right
    (isClosed_biInter fun y _ => isClosed_le continuous_const (continuous_id.dist continuous_const))
  let φ : (Fin r → Fin (N + 1) → ℝ) → ℝ := fun x => ∑ i, ∑ j, dist (f (x i)) (f (x j))
  have hφ : ContinuousOn φ C := by
    have h1 : ∀ i, ContinuousOn (fun x : Fin r → Fin (N + 1) → ℝ => f (x i)) C := fun i =>
      hf.comp (continuous_apply i).continuousOn fun x hx =>
        face_subset_space (hA i) (hx.1 i (Set.mem_univ i))
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      continuous_dist.comp_continuousOn ((h1 i).prodMk (h1 j))
  have hmem : ∀ x : Fin r → Fin (N + 1) → ℝ, (∀ i, x i ∈ TopComb.face (A i)) →
      (∀ y ∈ interPts f A, η ≤ dist x y) → x ∈ C := fun x h1 h2 =>
    ⟨fun i _ => h1 i, Set.mem_iInter₂.2 h2⟩
  rcases C.eq_empty_or_nonempty with h0 | hne
  · refine ⟨1, one_pos, fun x h1 h2 => ?_⟩
    have := hmem x h1 h2
    rw [h0] at this
    exact this.elim
  obtain ⟨x₀, hx₀, hmin⟩ := hCc.exists_isMinOn hne hφ
  have hφ0 : 0 < φ x₀ := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => sum_nonneg fun j _ => dist_nonneg) fun h => ?_
    have h1 : x₀ ∈ interPts f A := by
      refine ⟨fun i => hx₀.1 i (Set.mem_univ i), fun i j => dist_le_zero.1 ?_⟩
      rw [h]
      exact (single_le_sum (f := fun j => dist (f (x₀ i)) (f (x₀ j)))
        (fun _ _ => dist_nonneg) (mem_univ j)).trans
        (single_le_sum (f := fun i => ∑ j, dist (f (x₀ i)) (f (x₀ j)))
          (fun _ _ => sum_nonneg fun _ _ => dist_nonneg) (mem_univ i))
    have h2 : η ≤ dist x₀ x₀ := Set.mem_iInter₂.1 hx₀.2 x₀ h1
    rw [dist_self] at h2
    linarith
  refine ⟨φ x₀ / (r * r + 1), by positivity, fun x h1 h2 => ?_⟩
  by_contra! hcon
  have h3 : φ x₀ ≤ φ x := hmin (hmem x h1 h2)
  have h4 : φ x ≤ ∑ _i : Fin r, ∑ _j : Fin r, φ x₀ / (r * r + 1) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => (hcon i j).le
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  have h5 : (r : ℝ) * (r * (φ x₀ / (r * r + 1))) * (r * r + 1) = r * r * φ x₀ := by
    field_simp
  have h6 : (0 : ℝ) < r * r + 1 := by positivity
  have h7 := mul_le_mul_of_nonneg_right (h3.trans h4) h6.le
  rw [h5] at h7
  linarith

/-- For finitely many conditions that hold for small numbers there is one number for all. -/
theorem exists_pos_forall {ι : Type*} [Finite ι] {P : ι → ℝ → Prop}
    (h : ∀ i, ∃ ε > 0, ∀ ε' > 0, ε' ≤ ε → P i ε') : ∃ ε > 0, ∀ i, P i ε := by
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, P i ε := by
    refine Filter.eventually_all.2 fun i => ?_
    obtain ⟨ε, hε, hP⟩ := h i
    filter_upwards [Ioc_mem_nhdsGT hε] with ε' hε'
    exact hP ε' hε'.1 hε'.2
  obtain ⟨ε, hP, hε⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨ε, hε, hP⟩

/-! ### The piecewise linear map -/

/-- Near the `r`-fold points on balanced tuples the map is affine and the total depth is bounded
below. -/
theorem exists_uniform_nhds (hrs : r * s = (r - 1) * (e + 1))
    {f : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ}
    (hgp : IsGPCont (skelCard N (s + 1)) (fun _ : Fin r => s) f) :
    ∃ ρ > 0, ∀ A : Fin r → Finset (Fin (N + 1)), IsTuple (s + 1) A → ∀ y ∈ interPts f A, ∀ i,
      (∃ g : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin (e + 1) → ℝ),
        ∀ z ∈ TopComb.face (A i), dist z (y i) < ρ → f z = g z) ∧
      ∀ z, dist z (y i) < ρ → ρ ≤ totalDepth s z := by
  let I := {A : Fin r → Finset (Fin (N + 1)) // IsTuple (s + 1) A}
  have hfin : ∀ A : I, Finite (interPts f A.1) := fun A =>
    (hgp.finite A.1 (isCell_of_isTuple hrs A.2)).to_subtype
  obtain ⟨ρ, hρ, h⟩ := exists_pos_forall (ι := (Σ A : I, interPts f A.1) × Fin r)
    (P := fun q ρ => (∃ g : (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin (e + 1) → ℝ),
        ∀ z ∈ TopComb.face (q.1.1.1 q.2), dist z (q.1.2.1 q.2) < ρ → f z = g z) ∧
      ∀ z, dist z (q.1.2.1 q.2) < ρ → ρ ≤ totalDepth s z) fun ⟨⟨⟨A, hA⟩, ⟨y, hy⟩⟩, i⟩ => by
    obtain ⟨hyo, ε, hε, g, hg⟩ := (hgp.transverse A (isCell_of_isTuple hrs hA) y hy).1 i
    have h0 := totalDepth_pos (hA.1 i) hyo
    obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1
      ((continuous_totalDepth s).continuousAt.eventually_const_lt (half_lt_self h0))
    refine ⟨min ε (min δ (totalDepth s (y i) / 2)), by positivity, fun ε' _ hε'' =>
      ⟨⟨g, fun z hz hd => hg z hz (hd.trans_le (hε''.trans (min_le_left _ _)))⟩, fun z hd => ?_⟩⟩
    have h2 := hε''.trans (min_le_right _ _)
    exact (h2.trans (min_le_right _ _)).trans (h1 (hd.trans_le (h2.trans (min_le_left _ _)))).le
  exact ⟨ρ, hρ, fun A hA y hy i => h (⟨⟨A, hA⟩, ⟨y, hy⟩⟩, i)⟩

/-- A map that agrees with `f` near its `r`-fold points and has no others is in general position,
with the same intersection numbers. -/
theorem isGPCont_of_eq_near (hrs : r * s = (r - 1) * (e + 1))
    {f f' : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ}
    (hf' : IsHalfSpaceMap r s (skelCard N (s + 1)) f')
    (hgp : IsGPCont (skelCard N (s + 1)) (fun _ : Fin r => s) f) {η : ℝ} (hη : 0 < η)
    (hpts : ∀ A : Fin r → Finset (Fin (N + 1)), IsTuple (s + 1) A → interPts f' A = interPts f A)
    (hnear : ∀ A : Fin r → Finset (Fin (N + 1)), IsTuple (s + 1) A → ∀ y ∈ interPts f A, ∀ i,
      ∀ z ∈ TopComb.face (A i), dist z (y i) < η → f' z = f z) :
    IsGPCont (skelCard N (s + 1)) (fun _ : Fin r => s) f' ∧
      ∀ A : Fin r → Finset (Fin (N + 1)), IsTuple (s + 1) A → interNum f' A = interNum f A := by
  have key : ∀ A : Fin r → Finset (Fin (N + 1)), IsTuple (s + 1) A → ∀ y ∈ interPts f A,
      (∀ i, y i ∈ openFace (A i) ∧ IsAffineNear f' (A i) (y i)) ∧
        localSign f' A y = localSign f A y := by
    intro A hA y hy
    choose hyo ε hε g hg using (hgp.transverse A (isCell_of_isTuple hrs hA) y hy).1
    have hg' : ∀ i, ∀ z ∈ TopComb.face (A i), dist z (y i) < min (ε i) η → f' z = g i z :=
      fun i z hz hd => (hnear A hA y hy i z hz (hd.trans_le (min_le_right _ _))).trans
        (hg i z hz (hd.trans_le (min_le_left _ _)))
    have hε' : ∀ i, 0 < min (ε i) η := fun i => lt_min (hε i) hη
    refine ⟨fun i => ⟨hyo i, _, hε' i, g i, hg' i⟩, ?_⟩
    refine localSign_eq_of_smul (L := fun i => (g i).linear) one_pos (fun i v hv => ?_)
      fun i v hv => ?_
    · exact lineDeriv_eq_of_isAffineNear (hyo i) (hε i) (hg i) (minV_mem ⟨v, hv⟩) hv
    · rw [one_smul]
      exact lineDeriv_eq_of_isAffineNear (hyo i) (hε' i) (hg' i) (minV_mem ⟨v, hv⟩) hv
  refine ⟨⟨hf'.continuousOn, fun σ hσ hlt =>
    hf'.interPts_eq_empty_of_prodDim_lt hσ (by rw [hrs]; exact hlt), fun σ hσ => ?_,
    fun σ hσ y hy => ?_⟩, fun A hA => ?_⟩
  · rw [hpts σ (isTuple_of_isCell hrs hσ)]
    exact hgp.finite σ hσ
  · have hA := isTuple_of_isCell hrs hσ
    rw [hpts σ hA] at hy
    obtain ⟨h1, h2⟩ := key σ hA y hy
    exact ⟨h1, by rw [h2]; exact (hgp.transverse σ hσ y hy).2⟩
  · rw [interNum, interNum, hpts A hA]
    exact finsum_mem_congr rfl fun y hy => (key A hA y hy).2

/-- **A piecewise linear half-space map with the same intersection numbers**, for all `r ≥ 1` and
`s` with `r s = (r - 1) (e + 1)`. -/
theorem plStmt_of_one_le (hr : 1 ≤ r) (hrs : r * s = (r - 1) * (e + 1)) : PLStmt r s e := by
  intro N f hf hgp
  set K := skelCard N (s + 1) with hK
  obtain ⟨ρ, hρ, hnhd⟩ := exists_uniform_nhds hrs hgp
  -- the margins on balanced tuples and on `L`
  obtain ⟨c, hc, hmar⟩ := exists_pos_forall
    (ι := {A : Fin r → Finset (Fin (N + 1)) // IsTuple (s + 1) A})
    (P := fun A c => ∀ x : Fin r → Fin (N + 1) → ℝ, (∀ i, x i ∈ TopComb.face (A.1 i)) →
      (∀ y ∈ interPts f A.1, ρ / 2 ≤ dist x y) → ∃ i j, c ≤ dist (f (x i)) (f (x j)))
    fun ⟨A, hA⟩ => by
      obtain ⟨c, hc, h⟩ := exists_margin_off hf.continuousOn (A := A)
        (fun i => ⟨card_pos.1 (by rw [hA.1 i]; omega), (hA.1 i).le⟩) (half_pos hρ)
      refine ⟨c, hc, fun c' _ hc' x h1 h2 => ?_⟩
      obtain ⟨i, j, h3⟩ := h x h1 h2
      exact ⟨i, j, hc'.trans h3⟩
  obtain ⟨c₁, hc₁, hmar₁⟩ := exists_margin_of_continuousOn hf.continuousOn
    {τ : Fin r → Finset (Fin (N + 1)) | (∀ i, (τ i).Nonempty ∧ #(τ i) ≤ s) ∧
      Pairwise fun i j => Disjoint (τ i) (τ j)}
    fun τ hτ => ⟨fun i => ⟨(hτ.1 i).1, (hτ.1 i).2.trans (Nat.le_succ s)⟩,
      hf.interPts_eq_empty τ (fun i => (hτ.1 i).2) hτ.2⟩
  set κ := min (c / 2) c₁ with hκ
  have hκ0 : 0 < κ := lt_min (half_pos hc) hc₁
  set δ := min ρ (κ / 2) with hδ
  have hδ0 : 0 < δ := lt_min hρ (half_pos hκ0)
  -- the least height away from `L`
  obtain ⟨c₂, hc₂, hheight⟩ : ∃ c₂ > 0, ∀ x ∈ K.space, δ ≤ totalDepth s x →
      c₂ ≤ f x (Fin.last e) := by
    have hcomp : IsCompact (K.space ∩ {x | δ ≤ totalDepth s x}) :=
      K.isCompact_space.inter_right (isClosed_le continuous_const (continuous_totalDepth s))
    rcases (K.space ∩ {x | δ ≤ totalDepth s x}).eq_empty_or_nonempty with h0 | hne
    · refine ⟨1, one_pos, fun x h1 h2 => ?_⟩
      have h3 : x ∈ K.space ∩ {x | δ ≤ totalDepth s x} := ⟨h1, h2⟩
      rw [h0] at h3
      exact h3.elim
    · obtain ⟨x₀, hx₀, hmin⟩ := hcomp.exists_isMinOn hne
        ((continuous_apply (Fin.last e)).comp_continuousOn
          (hf.continuousOn.mono Set.inter_subset_left))
      refine ⟨f x₀ (Fin.last e), hf.height_pos x₀ hx₀.1 ?_, fun x h1 h2 => hmin ⟨h1, h2⟩⟩
      by_contra! hle
      have h1 := totalDepth_eq_zero ⟨hx₀.1.1, hx₀.1.2.1⟩ hle
      have h2 : δ ≤ totalDepth s x₀ := hx₀.2
      linarith
  obtain ⟨m, hm, hclose, hmesh⟩ := exists_fine_interp K hf.continuousOn
    (lt_min (half_pos hκ0) hc₂) (half_pos hρ)
  let f' : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ := fun x => meshMap m f x + lift 0 (bump s δ x)
  have hKS : ∀ {x}, x ∈ K.space → x ∈ Simplex N := fun hx => ⟨hx.1, hx.2.1⟩
  -- `f'` agrees with `f` near the `r`-fold points
  have hnear : ∀ A : Fin r → Finset (Fin (N + 1)), IsTuple (s + 1) A → ∀ y ∈ interPts f A, ∀ i,
      ∀ z ∈ TopComb.face (A i), dist z (y i) < ρ / 2 → f' z = f z := by
    intro A hA y hy i z hz hd
    obtain ⟨⟨g, hg⟩, hdep⟩ := hnhd A hA y hy i
    have h1 : bump s δ z = 0 := bump_eq_zero hz.1
      ((min_le_left _ _).trans (hdep z (hd.trans (half_lt_self hρ))))
    have h2 : meshMap m f z = g z := meshMap_eq_of_affine hm hz.1 g fun b hb =>
      hg _ (PLApprox.pt_mem_face_of_carrierL hm hz hb) (by
        have := hmesh z hz.1 b hb
        linarith [dist_triangle (PLApprox.pt m b) z (y i)])
    have h3 : (lift 0 0 : Fin (e + 1) → ℝ) = 0 := (liftLin e).map_zero
    simp only [f', h1, h2, h3, add_zero]
    exact (hg z hz (hd.trans (half_lt_self hρ))).symm
  -- `f'` is close to `f`
  have hdist : ∀ x ∈ K.space, dist (f' x) (f x) < κ := by
    intro x hx
    have h1 := (hclose x hx).trans_le (min_le_left _ _)
    have h2 : ‖(lift 0 (bump s δ x) : Fin (e + 1) → ℝ)‖ ≤ κ / 2 := by
      refine (pi_norm_le_iff_of_nonneg (half_pos hκ0).le).2 fun k => ?_
      refine Fin.lastCases ?_ (fun k => ?_) k
      · rw [lift_last, Real.norm_of_nonneg (bump_nonneg (hKS hx))]
        exact (bump_le hδ0.le (hKS hx)).trans (min_le_right _ _)
      · rw [lift_castSucc, Pi.zero_apply, norm_zero]
        exact (half_pos hκ0).le
    rw [dist_eq_norm, show f' x - f x = (meshMap m f x - f x) + lift 0 (bump s δ x) by
      simp only [f']; abel]
    linarith [norm_add_le (meshMap m f x - f x) (lift 0 (bump s δ x))]
  -- the `r`-fold points
  have hpts : ∀ A : Fin r → Finset (Fin (N + 1)), IsTuple (s + 1) A →
      interPts f' A = interPts f A := by
    intro A hA
    have hAK : ∀ i, A i ∈ K.faces := fun i =>
      ⟨card_pos.1 (by rw [hA.1 i]; omega), (hA.1 i).le⟩
    have hself : ∀ y ∈ interPts f A, ∀ i, f' (y i) = f (y i) := fun y hy i =>
      hnear A hA y hy i _ (hy.1 i) (by rw [dist_self]; exact half_pos hρ)
    ext x
    refine ⟨fun hx => ?_, fun hx => ⟨hx.1, fun i j => by
      rw [hself x hx, hself x hx, hx.2 i j]⟩⟩
    by_cases hfar : ∀ y ∈ interPts f A, ρ / 2 ≤ dist x y
    · obtain ⟨i, j, hij⟩ := hmar ⟨A, hA⟩ x hx.1 hfar
      have h1 := hdist _ (face_subset_space (hAK i) (hx.1 i))
      have h2 := hdist _ (face_subset_space (hAK j) (hx.1 j))
      rw [hx.2 i j, dist_comm] at h1
      have h3 := dist_triangle (f (x i)) (f' (x j)) (f (x j))
      have h4 : κ ≤ c / 2 := min_le_left _ _
      linarith
    · push Not at hfar
      obtain ⟨y, hy, hd⟩ := hfar
      have h1 : ∀ i, f' (x i) = f (x i) := fun i =>
        hnear A hA y hy i _ (hx.1 i) ((dist_le_pi_dist x y i).trans_lt hd)
      exact ⟨hx.1, fun i j => by rw [← h1, ← h1, hx.2 i j]⟩
  -- the heights
  have hlast : ∀ x, f' x (Fin.last e) = meshMap m f x (Fin.last e) + bump s δ x := fun x => by
    simp only [f', Pi.add_apply, lift_last]
  have hmlast : ∀ x, meshMap m f x (Fin.last e) =
      ∑ b ∈ PLApprox.carrierL m x,
        PLApprox.ψ m b x * f (PLApprox.pt m b) (Fin.last e) := fun x => by
    rw [meshMap_eq_sum, Finset.sum_apply]
    rfl
  have hptK : ∀ {x}, x ∈ K.space → ∀ b ∈ PLApprox.carrierL m x, PLApprox.pt m b ∈ K.space :=
    fun hx b hb => face_subset_space hx.2.2
      (PLApprox.pt_mem_face_of_carrierL hm (mem_face_supp (hKS hx)) hb)
  have hnn : ∀ x ∈ K.space, 0 ≤ f x (Fin.last e) := fun x hx => by
    rcases le_or_gt #(supp x) s with h | h
    · exact (hf.height_eq_zero x hx h).ge
    · exact (hf.height_pos x hx h).le
  have hPL : TauCeti.IsPLOn f' K.space := by
    refine MW.LinearFrame.Cap.isPLOn_add
      ((Cx.isPLOn_iff K _).1 (PLApprox.isPLOn_interp hm K _)) ?_
    exact ((MW.LinearFrame.Cap.isPLOn_linearMap (liftLin e ∘ₗ LinearMap.inr ℝ _ ℝ) Set.univ).comp
      (isPLOn_bump s δ K.space) fun _ _ => Set.mem_univ _).congr fun x _ => rfl
  have hhalf : IsHalfSpaceMap r s K f' := by
    refine ⟨hPL.continuousOn, fun x hx h => ?_, fun x hx h => ?_, fun τ hτ hd => ?_⟩
    · have h1 : bump s δ x = 0 := by
        rw [bump, totalDepth_eq_zero (hKS hx) h]
        exact min_eq_left (le_max_left _ _)
      rw [hlast, h1, add_zero, hmlast]
      refine sum_eq_zero fun b hb => ?_
      have h2 := PLApprox.pt_mem_face_of_carrierL hm (mem_face_supp (hKS hx)) hb
      rw [hf.height_eq_zero _ (hptK hx b hb) ((card_le_card h2.2).trans h), mul_zero]
    · have hc : #(supp x) = s + 1 := by
        have := (mem_space_skelCard.1 hx).2
        omega
      have h0 := totalDepth_pos hc ⟨hKS hx, rfl⟩
      rw [hlast]
      rcases le_or_gt δ (totalDepth s x) with h1 | h1
      · have h2 := ((norm_le_pi_norm _ (Fin.last e)).trans_lt (hclose x hx)).trans_le
          (min_le_right _ _)
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at h2
        linarith [hheight x hx h1, bump_nonneg (s := s) (δ := δ) (hKS hx), h2.1]
      · have h2 : 0 ≤ meshMap m f x (Fin.last e) := by
          rw [hmlast]
          exact sum_nonneg fun b hb => mul_nonneg (PLApprox.ψ_nonneg m b x) (hnn _ (hptK hx b hb))
        have h3 : 0 < bump s δ x := lt_min h0 (lt_max_of_lt_right (sub_pos.2 h1))
        linarith
    · rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have hne : ∀ i, (τ i).Nonempty := fun i => nonempty_of_mem_face (hx.1 i)
      obtain ⟨k, hk⟩ := hmar₁ τ ⟨fun i => ⟨hne i, hτ i⟩, hd⟩ x hx.1 (f' (x ⟨0, hr⟩))
      have h1 := hdist _ (mem_space_of_mem_face ((hτ k).trans (Nat.le_succ s)) (hx.1 k))
      rw [hx.2 k ⟨0, hr⟩] at h1
      exact absurd (h1.trans_le (min_le_right _ _)) (not_lt.2 hk)
  obtain ⟨h1, h2⟩ := isGPCont_of_eq_near hrs hhalf hgp (half_pos hρ) hpts hnear
  exact ⟨f', hhalf, isGP_iff.2 ⟨(Cx.isPLOn_iff K _).2 hPL, h1⟩, h2⟩

/-- The same for `d = r k = e + 1` with `r ≥ 2` and `k ≥ 3`. -/
theorem plStmt {k : ℕ} (hr : 2 ≤ r) (_hk : 3 ≤ k) (he : r * k = e + 1) :
    PLStmt r ((r - 1) * k) e :=
  plStmt_of_one_le (by omega) (by rw [← he]; ring)

end TopComb.TolerantTverberg.Dimension
