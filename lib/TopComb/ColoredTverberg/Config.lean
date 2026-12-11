module

public import TopComb.ColoredTverberg.Rainbow
public import TopComb.PL.Intersection
public import TopComb.Tverberg.Constraints.ColorMass

@[expose] public section

/-!
# The reference configuration for optimal colored Tverberg

Each ordinary color is sent to one vertex of the standard simplex. The distinguished final
vertex is sent to its barycenter. The coincidence classification is proved for the full
rainbow deleted product, without a prescribed dimension vector.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace TopComb

variable {r d N : ℕ}

/-- The reference vertices used in the BMZ obstruction calculation. -/
def bmzPt (r d : ℕ) (v : Fin ((r - 1) * (d + 1) + 1)) (k : Fin d) : ℝ :=
  if v = Fin.last ((r - 1) * (d + 1)) then (d + 1 : ℝ)⁻¹
  else if bmzCol r d v = k.succ.castSucc then 1 else 0

/-- The affine BMZ reference map. -/
abbrev bmzMap (r d : ℕ) := affMap (bmzPt r d)

/-- The affine-combination formula is linear on the ambient coordinate space. -/
def affMapLinear (p : Fin (N + 1) → Fin d → ℝ) :
    (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun := affMap p
  map_add' x y := by simp [affMap, add_smul, sum_add_distrib]
  map_smul' a x := by simp [affMap, mul_smul, smul_sum]

theorem isAffineNear_affMap (p : Fin (N + 1) → Fin d → ℝ)
    (σ : Finset (Fin (N + 1))) (x : Fin (N + 1) → ℝ) : IsAffineNear (affMap p) σ x :=
  ⟨1, zero_lt_one, (affMapLinear p).toAffineMap, fun _ _ _ => rfl⟩

theorem lineDeriv_affMap (p : Fin (N + 1) → Fin d → ℝ)
    (x v : Fin (N + 1) → ℝ) : lineDeriv ℝ (affMap p) x v = affMap p v := by
  exact ((LinearMap.toContinuousLinearMap (affMapLinear p)).hasFDerivAt.hasLineDerivAt v).lineDeriv

theorem affMap_vertVec (p : Fin (N + 1) → Fin d → ℝ) (v : Fin (N + 1)) :
    affMap p (vertVec (v : ℕ)) = p v := by
  classical
  simp [affMap, vertVec, Fin.val_inj]

theorem lineDeriv_affMap_edge (p : Fin (N + 1) → Fin d → ℝ)
    (x : Fin (N + 1) → ℝ) (u v : Fin (N + 1)) :
    lineDeriv ℝ (affMap p) x (vertVec (v : ℕ) - vertVec (u : ℕ)) = p v - p u := by
  rw [lineDeriv_affMap]
  change affMapLinear p (vertVec (v : ℕ) - vertVec (u : ℕ)) = _
  rw [map_sub]
  exact congrArg₂ (· - ·) (affMap_vertVec p v) (affMap_vertVec p u)

/-- All `d+1` barycentric coordinates of the reference map, including the omitted zeroth
coordinate of the target standard simplex. -/
def bmzMass (r d : ℕ) (x : Fin ((r - 1) * (d + 1) + 1) → ℝ)
    (c : Fin (d + 1)) : ℝ :=
  colorMass (bmzCol r d) x c.castSucc + x (Fin.last _) / (d + 1 : ℝ)

@[simp] theorem bmzPt_last (r d : ℕ) (k : Fin d) :
    bmzPt r d (Fin.last _) k = (d + 1 : ℝ)⁻¹ := by
  simp [bmzPt]

theorem bmzMap_apply (r d : ℕ) (x : Fin ((r - 1) * (d + 1) + 1) → ℝ)
    (k : Fin d) : bmzMap r d x k = bmzMass r d x k.succ := by
  classical
  have hterm (v : Fin ((r - 1) * (d + 1) + 1)) :
      x v * bmzPt r d v k =
        (if bmzCol r d v = k.succ.castSucc then x v else 0) +
          (if v = Fin.last _ then x v / (d + 1 : ℝ) else 0) := by
    by_cases hv : v = Fin.last _
    · subst v
      have hk : (Fin.last (d + 1) : Fin (d + 2)) ≠ k.succ.castSucc :=
        ne_of_gt (Fin.castSucc_lt_last k.succ)
      simp only [bmzPt, ite_true, bmzCol_last, hk, ite_false, zero_add, div_eq_mul_inv]
    · simp [bmzPt, hv]
  simp only [bmzMap, affMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [hterm]
  simp [bmzMass, colorMass, Finset.sum_filter, Finset.sum_add_distrib]

theorem bmzMass_nonneg (r d : ℕ) {x : Fin ((r - 1) * (d + 1) + 1) → ℝ}
    (hx : ∀ v, 0 ≤ x v) (c : Fin (d + 1)) : 0 ≤ bmzMass r d x c := by
  exact add_nonneg (colorMass_nonneg _ hx _) (div_nonneg (hx _) (by positivity))

theorem colorMass_bmz_last (hr : 2 ≤ r)
    (x : Fin ((r - 1) * (d + 1) + 1) → ℝ) :
    colorMass (bmzCol r d) x (Fin.last _) = x (Fin.last _) := by
  classical
  simp [colorMass, Finset.sum_filter, bmzCol_eq_last_iff hr]

theorem sum_bmzMass (hr : 2 ≤ r) {x : Fin ((r - 1) * (d + 1) + 1) → ℝ}
    (hx : x ∈ Simplex ((r - 1) * (d + 1))) : ∑ c, bmzMass r d x c = 1 := by
  have h := colorMass_sum (bmzCol r d) x
  rw [Fin.sum_univ_castSucc, colorMass_bmz_last hr, hx.2] at h
  calc
    ∑ c, bmzMass r d x c =
        (∑ c : Fin (d + 1), colorMass (bmzCol r d) x c.castSucc) + x (Fin.last _) := by
      simp only [bmzMass, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      congr 1
      field_simp
    _ = 1 := h

theorem bmzMass_eq_of_map_eq (hr : 2 ≤ r)
    {x y : Fin ((r - 1) * (d + 1) + 1) → ℝ}
    (hx : x ∈ Simplex ((r - 1) * (d + 1)))
    (hy : y ∈ Simplex ((r - 1) * (d + 1))) (hxy : bmzMap r d x = bmzMap r d y) :
    bmzMass r d x = bmzMass r d y := by
  have htail (k : Fin d) : bmzMass r d x k.succ = bmzMass r d y k.succ := by
    simpa only [bmzMap_apply] using congrFun hxy k
  funext c
  refine Fin.cases ?_ htail c
  have h₀ := sum_bmzMass hr hx
  have h₁ := sum_bmzMass hr hy
  rw [Fin.sum_univ_succ] at h₀ h₁
  have hs : ∑ k : Fin d, bmzMass r d x k.succ = ∑ k : Fin d, bmzMass r d y k.succ :=
    sum_congr rfl (fun k _ => htail k)
  linarith

/-- Each ordinary color is absent from at least one of `r` pairwise disjoint faces. -/
theorem exists_bmzColor_absent (hr : 2 ≤ r)
    (μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1)))
    (hdisj : ∀ i j, i ≠ j → Disjoint (μ i) (μ j)) (c : Fin (d + 1)) :
    ∃ i, ∀ v ∈ μ i, bmzCol r d v ≠ c.castSucc := by
  classical
  by_contra h
  push Not at h
  choose v hv hc using h
  have hinj : Function.Injective v := by
    intro i j hij
    by_contra hne
    exact disjoint_left.mp (hdisj i j hne) (hv i) (hij ▸ hv j)
  have hcard := card_le_card_of_injOn v
    (s := univ) (t := univ.filter (fun v => bmzCol r d v = c.castSucc))
    (fun i _ => mem_filter.mpr ⟨mem_univ _, hc i⟩) hinj.injOn
  rw [card_univ, Fintype.card_fin, card_bmzCol_fiber hr] at hcard
  omega

theorem colorMass_eq_zero_of_absent
    {ι : Type*} [DecidableEq ι] (col : Fin (N + 1) → ι)
    {σ : Finset (Fin (N + 1))} {x : Fin (N + 1) → ℝ} (hx : x ∈ face σ)
    {c : ι} (hc : ∀ v ∈ σ, col v ≠ c) : colorMass col x c = 0 := by
  classical
  apply sum_eq_zero
  intro v hv
  by_contra hne
  exact hc v (hx.2 (mem_supp.mpr hne)) (mem_filter.mp hv).2

/-- On a rainbow face, a color mass is exactly the coordinate of its unique vertex, including
vertices whose coordinate happens to be zero. -/
theorem colorMass_eq_coordinate_of_face
    {ι : Type*} [DecidableEq ι] (col : Fin (N + 1) → ι)
    {σ : Finset (Fin (N + 1))} (hσ : Set.InjOn col (σ : Set _))
    {x : Fin (N + 1) → ℝ} (hx : x ∈ face σ) {v : Fin (N + 1)} (hv : v ∈ σ) :
    colorMass col x (col v) = x v := by
  classical
  apply sum_eq_single v
  · intro w hw hwv
    by_contra hw0
    exact hwv (hσ (hx.2 (mem_supp.mpr hw0)) hv (mem_filter.mp hw).2)
  · intro hv'
    exact (hv' (mem_filter.mpr ⟨mem_univ _, rfl⟩)).elim

/-- Any coincidence of the reference map on disjoint rainbow faces is special. -/
theorem isBMZSpecial_of_interPts_bmzMap (hr : 2 ≤ r)
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (hμ : IsPiCell (bmzCx r d) (fun _ => (r - 1) * (d + 1)) μ)
    {x : Fin r → Fin ((r - 1) * (d + 1) + 1) → ℝ}
    (hx : x ∈ interPts (bmzMap r d) μ) : IsBMZSpecial r d μ := by
  classical
  have hden : (0 : ℝ) < d + 1 := by positivity
  have hm (i j : Fin r) (c : Fin (d + 1)) : bmzMass r d (x i) c = bmzMass r d (x j) c :=
    congrFun (bmzMass_eq_of_map_eq hr (hx.1 i).1 (hx.1 j).1 (hx.2 i j)) c
  let i₀ : Fin r := ⟨0, by omega⟩
  have hsum : 0 < ∑ c, bmzMass r d (x i₀) c := by rw [sum_bmzMass hr (hx.1 i₀).1]; norm_num
  obtain ⟨c₀, _, hc₀⟩ := sum_pos_iff_of_nonneg
    (fun c _ => bmzMass_nonneg r d (hx.1 i₀).1.1 c) |>.mp hsum
  obtain ⟨j, hj⟩ := exists_bmzColor_absent hr μ hμ.2.1 c₀
  have hjstar : 0 < x j (Fin.last _) := by
    have hpos : 0 < bmzMass r d (x j) c₀ := by rw [hm j i₀]; exact hc₀
    rw [bmzMass, colorMass_eq_zero_of_absent _ (hx.1 j) hj, zero_add] at hpos
    exact (div_pos_iff_of_pos_right hden).mp hpos
  have hjmem : Fin.last ((r - 1) * (d + 1)) ∈ μ j :=
    (hx.1 j).2 (mem_supp.mpr (ne_of_gt hjstar))
  have hpos (c : Fin (d + 1)) : 0 < bmzMass r d (x j) c :=
    add_pos_of_nonneg_of_pos (colorMass_nonneg _ (hx.1 j).1.1 _) (div_pos hjstar hden)
  have habsent (c : Fin (d + 1)) : ∀ v ∈ μ j, bmzCol r d v ≠ c.castSucc := by
    obtain ⟨k, hk⟩ := exists_bmzColor_absent hr μ hμ.2.1 c
    have hkstar : 0 < x k (Fin.last _) := by
      have hp : 0 < bmzMass r d (x k) c := by rw [hm k j]; exact hpos c
      rw [bmzMass, colorMass_eq_zero_of_absent _ (hx.1 k) hk, zero_add] at hp
      exact (div_pos_iff_of_pos_right hden).mp hp
    have hkj : k = j := by
      by_contra hne
      exact disjoint_left.mp (hμ.2.1 k j hne)
        ((hx.1 k).2 (mem_supp.mpr (ne_of_gt hkstar))) hjmem
    simpa [hkj] using hk
  have hjsingle : μ j = {Fin.last ((r - 1) * (d + 1))} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨hjmem, fun v hv => ?_⟩
    rcases Fin.eq_castSucc_or_eq_last (bmzCol r d v) with ⟨c, hc⟩ | hc
    · exact (habsent c v hv hc).elim
    · exact (bmzCol_eq_last_iff hr).mp hc
  refine ⟨hμ, j, hjsingle, fun i hij c => ?_⟩
  have his : x i (Fin.last _) = 0 := by
    by_contra hne
    exact disjoint_left.mp (hμ.2.1 i j hij) ((hx.1 i).2 (mem_supp.mpr hne)) hjmem
  have himass : 0 < colorMass (bmzCol r d) (x i) c.castSucc := by
    have hp : 0 < bmzMass r d (x i) c := by rw [hm i j]; exact hpos c
    simpa [bmzMass, his] using hp
  obtain ⟨v, hv, hvpos⟩ := sum_pos_iff_of_nonneg
    (fun v _ => (hx.1 i).1.1 v) |>.mp himass
  exact ⟨v, (hx.1 i).2 (mem_supp.mpr (ne_of_gt hvpos)), (mem_filter.mp hv).2⟩

/-- The unique coincidence tuple on a special cell. -/
def bmzCenter (r d : ℕ)
    (μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1)))
    (i : Fin r) (v : Fin ((r - 1) * (d + 1) + 1)) : ℝ :=
  if v ∈ μ i then
    if v = Fin.last ((r - 1) * (d + 1)) then 1 else (d + 1 : ℝ)⁻¹
  else 0

theorem coordinate_eq_one_of_mem_face_singleton {v : Fin (N + 1)}
    {x : Fin (N + 1) → ℝ} (hx : x ∈ face {v}) : x v = 1 := by
  have hs : ∑ w, x w = x v := by
    apply sum_eq_single v
    · intro w _ hw
      by_contra hw0
      exact hw (mem_singleton.mp (hx.2 (mem_supp.mpr hw0)))
    · simp
  exact hs.symm.trans hx.1.2

theorem interPts_bmzMap_eq_center (hr : 2 ≤ r)
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (hμ : IsPiCell (bmzCx r d) (fun _ => (r - 1) * (d + 1)) μ)
    {x : Fin r → Fin ((r - 1) * (d + 1) + 1) → ℝ}
    (hx : x ∈ interPts (bmzMap r d) μ) : x = bmzCenter r d μ := by
  classical
  obtain ⟨_, j, hj, _⟩ := isBMZSpecial_of_interPts_bmzMap hr hμ hx
  have hjmem : Fin.last ((r - 1) * (d + 1)) ∈ μ j := by simp [hj]
  have hxj : x j (Fin.last _) = 1 :=
    coordinate_eq_one_of_mem_face_singleton (hj ▸ hx.1 j)
  have hmj (c : Fin (d + 1)) : bmzMass r d (x j) c = (d + 1 : ℝ)⁻¹ := by
    rw [bmzMass, colorMass_eq_zero_of_absent _ (hx.1 j), hxj]
    · simp
    · intro v hv
      have hv' : v = Fin.last ((r - 1) * (d + 1)) := by simpa [hj] using hv
      subst v
      simpa only [bmzCol_last] using ne_of_gt (Fin.castSucc_lt_last c)
  funext i v
  by_cases hv : v ∈ μ i
  · rw [bmzCenter, ite_eq_left hv]
    by_cases hij : i = j
    · subst i
      have hv' : v = Fin.last ((r - 1) * (d + 1)) := by simpa [hj] using hv
      subst v
      simpa using hxj
    · have hnotstar : Fin.last ((r - 1) * (d + 1)) ∉ μ i :=
        fun h => disjoint_left.mp (hμ.2.1 i j hij) h hjmem
      have hvstar : v ≠ Fin.last ((r - 1) * (d + 1)) := fun h => hnotstar (h ▸ hv)
      rw [ite_eq_right hvstar]
      have hxstar : x i (Fin.last _) = 0 :=
        notMem_supp.mp (fun h => hnotstar ((hx.1 i).2 h))
      obtain ⟨c, hc⟩ := (Fin.eq_castSucc_or_eq_last (bmzCol r d v)).resolve_right
        (fun h => hvstar ((bmzCol_eq_last_iff hr).mp h))
      have hm := congrFun
        (bmzMass_eq_of_map_eq hr (hx.1 i).1 (hx.1 j).1 (hx.2 i j)) c
      rw [hmj, bmzMass, hxstar, zero_div, add_zero, ← hc,
        colorMass_eq_coordinate_of_face _ (hμ.1 i).2 (hx.1 i) hv] at hm
      exact hm
  · rw [bmzCenter, ite_eq_right hv]
    exact notMem_supp.mp (fun h => hv ((hx.1 i).2 h))

theorem interPts_bmzMap_finite (hr : 2 ≤ r)
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (hμ : IsPiCell (bmzCx r d) (fun _ => (r - 1) * (d + 1)) μ) :
    (interPts (bmzMap r d) μ).Finite := by
  apply (Set.finite_singleton (bmzCenter r d μ)).subset
  intro x hx
  exact Set.mem_singleton_iff.mpr (interPts_bmzMap_eq_center hr hμ hx)

theorem interPts_bmzMap_eq_empty_of_not_special (hr : 2 ≤ r)
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (hμ : IsPiCell (bmzCx r d) (fun _ => (r - 1) * (d + 1)) μ)
    (h : ¬ IsBMZSpecial r d μ) : interPts (bmzMap r d) μ = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact h (isBMZSpecial_of_interPts_bmzMap hr hμ hx)

theorem phi_bmzMap_eq_zero_of_not_special (hr : 2 ≤ r)
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (h : ¬ IsBMZSpecial r d μ) :
    phi (bmzCx r d) (fun _ => (r - 1) * (d + 1)) (bmzMap r d) μ = 0 := by
  classical
  unfold phi
  split_ifs with hμ
  · simp [interNum, interPts_bmzMap_eq_empty_of_not_special hr hμ.1 h]
  · rfl

end TopComb
