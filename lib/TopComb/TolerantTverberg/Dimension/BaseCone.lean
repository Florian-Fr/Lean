module

public import TopComb.TolerantTverberg.Dimension.BaseSign
public import TopComb.TolerantTverberg.Dimension.Frame
public import TopComb.Prescribable.Exact

/-!
# Cone maps near the points of an `s`-face

On an `s`-face `A` the cone map with vertices `g` and apices `a` is
`x ↦ ∑ x_v (g v, 0) + (min x) b` with `b = (s + 1) a_A - ∑ (g v, 0)` (`coneMap_eq`). Where the
least coordinate of `x` is `x_w`, this is the linear map `pieceMap s g a A w`, the map of the cone
piece over the facet `A ∖ {w}`.

* `continuousOn_coneMap`: cone maps are continuous.
* `isAffineNear_coneMap`, `lineDeriv_coneMap`: the map is affine near a point whose least
  coordinate on `A` is attained at one vertex only.
* `existsUnique_min_of_isAffineNear`: conversely, if the apex lies above `H` and the map is affine
  near an interior point, the least coordinate is attained at one vertex only.
* `isHalfSpaceMap_coneMap_of_isGP`: a cone map with apices above `H` that is in general position on
  `L` is a half-space map.
-/

@[expose] public section

noncomputable section

open Finset TopComb Topology

namespace TopComb.TolerantTverberg.Dimension

variable {r N e s : ℕ} {g : Fin (N + 1) → Fin e → ℝ} {a : Finset (Fin (N + 1)) → Fin (e + 1) → ℝ}
  {A : Finset (Fin (N + 1))} {x : Fin (N + 1) → ℝ}

/-- The vector `(s + 1) a_A - ∑_{v ∈ A} (g v, 0)`. -/
def coneVec (s : ℕ) (g : Fin (N + 1) → Fin e → ℝ) (a : Finset (Fin (N + 1)) → Fin (e + 1) → ℝ)
    (A : Finset (Fin (N + 1))) : Fin (e + 1) → ℝ :=
  (s + 1 : ℝ) • a A - ∑ v ∈ A, lift (g v) 0

/-- The linear map that agrees with the cone map on the cone piece of `A` over the facet
`A ∖ {w}`, the points of `A` with least coordinate `x_w`. -/
def pieceMap (s : ℕ) (g : Fin (N + 1) → Fin e → ℝ) (a : Finset (Fin (N + 1)) → Fin (e + 1) → ℝ)
    (A : Finset (Fin (N + 1))) (w : Fin (N + 1)) : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (e + 1) → ℝ) :=
  ∑ v ∈ A, (LinearMap.proj v : (Fin (N + 1) → ℝ) →ₗ[ℝ] ℝ).smulRight (lift (g v) 0) +
    (LinearMap.proj w : (Fin (N + 1) → ℝ) →ₗ[ℝ] ℝ).smulRight (coneVec s g a A)

theorem pieceMap_apply (w : Fin (N + 1)) (x : Fin (N + 1) → ℝ) :
    pieceMap s g a A w x = ∑ v ∈ A, x v • lift (g v) 0 + x w • coneVec s g a A := by
  simp [pieceMap]

theorem pieceMap_sub (w w' : Fin (N + 1)) (x : Fin (N + 1) → ℝ) :
    pieceMap s g a A w' x = pieceMap s g a A w x + (x w' - x w) • coneVec s g a A := by
  rw [pieceMap_apply, pieceMap_apply, sub_smul]
  abel

theorem lift_castSucc (y : Fin e → ℝ) (t : ℝ) (k : Fin e) : lift y t k.castSucc = y k :=
  Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _

theorem coneVec_last : coneVec s g a A (Fin.last e) = (s + 1) * a A (Fin.last e) := by
  simp [coneVec]

/-- The piece `w` in terms of the points `g v`, `v ∈ A ∖ {w}`, and the apex: horizontal part. -/
theorem pieceMap_castSucc {w : Fin (N + 1)} (hw : w ∈ A) (x : Fin (N + 1) → ℝ) (k : Fin e) :
    pieceMap s g a A w x k.castSucc =
      ∑ v ∈ A.erase w, (x v - x w) * g v k + (s + 1) * x w * a A k.castSucc := by
  rw [pieceMap_apply]
  simp only [coneVec, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, lift_castSucc,
    smul_eq_mul]
  rw [← add_sum_erase _ _ hw, ← add_sum_erase _ (fun v => g v k) hw]
  simp only [sub_mul, sum_sub_distrib, ← mul_sum]
  ring

/-- The height of the piece `w`. -/
theorem pieceMap_last (w : Fin (N + 1)) (x : Fin (N + 1) → ℝ) :
    pieceMap s g a A w x (Fin.last e) = (s + 1) * x w * a A (Fin.last e) := by
  rw [pieceMap_apply]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, lift_last, coneVec_last, smul_eq_mul,
    mul_zero, sum_const_zero, zero_add]
  ring

/-! ### The cone map on a face -/

theorem eq_zero_of_mem_face (hx : x ∈ TopComb.face A) {v : Fin (N + 1)} (hv : v ∉ A) : x v = 0 :=
  notMem_supp.1 fun h => hv (hx.2 h)

theorem lift_affMap (hx : x ∈ TopComb.face A) :
    lift (affMap g x) 0 = ∑ v ∈ A, x v • lift (g v) 0 := by
  funext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp
  · rw [lift_castSucc]
    simp only [affMap, Finset.sum_apply, Pi.smul_apply, lift_castSucc]
    exact (sum_subset (subset_univ A) fun v _ hv => by
      rw [eq_zero_of_mem_face hx hv, zero_smul]).symm

/-- On an `s`-face the cone map is `x ↦ ∑ x_v (g v, 0) + (min x) b`. -/
theorem coneMap_eq (hA : #A = s + 1) (hne : A.Nonempty) (hx : x ∈ TopComb.face A) :
    coneMap s g a x = ∑ v ∈ A, x v • lift (g v) 0 + A.inf' hne x • coneVec s g a A := by
  by_cases h : #(supp x) = s + 1
  · obtain rfl : supp x = A := eq_of_subset_of_card_le hx.2 (by omega)
    rw [coneMap, dite_eq_left ⟨hne, h⟩, coneVec]
    simp only [sub_smul, sum_sub_distrib, smul_sub, smul_smul, ← smul_sum, mul_comm]
    abel
  · have hlt : #(supp x) < #A := by
      have := card_le_card hx.2
      omega
    obtain ⟨v, hvA, hv⟩ := exists_mem_notMem_of_card_lt_card hlt
    have h0 : A.inf' hne x = 0 := by
      refine le_antisymm ?_ ((le_inf'_iff _ _).2 fun v _ => hx.1.1 v)
      rw [← notMem_supp.1 hv]
      exact inf'_le _ hvA
    rw [coneMap_of_card_le (by omega), h0, zero_smul, add_zero, lift_affMap hx]

theorem inf'_eq_of_le (hne : A.Nonempty) {w : Fin (N + 1)} (hw : w ∈ A)
    (hmin : ∀ v ∈ A, x w ≤ x v) : A.inf' hne x = x w :=
  le_antisymm (inf'_le _ hw) ((le_inf'_iff _ _).2 hmin)

theorem coneMap_eq_pieceMap (hA : #A = s + 1) (hx : x ∈ TopComb.face A) {w : Fin (N + 1)}
    (hw : w ∈ A) (hmin : ∀ v ∈ A, x w ≤ x v) : coneMap s g a x = pieceMap s g a A w x := by
  have hne : A.Nonempty := ⟨w, hw⟩
  rw [coneMap_eq hA hne hx, inf'_eq_of_le hne hw hmin, pieceMap_apply]

theorem coneMap_last (hA : #A = s + 1) (hne : A.Nonempty) (hx : x ∈ TopComb.face A) :
    coneMap s g a x (Fin.last e) = A.inf' hne x * ((s + 1) * a A (Fin.last e)) := by
  rw [coneMap_eq hA hne hx]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, lift_last, coneVec_last, smul_eq_mul,
    mul_zero, sum_const_zero, zero_add]

theorem continuousOn_coneMap : ContinuousOn (coneMap s g a) (skelCard N (s + 1)).space := by
  rw [Cx.space_eq_biUnion, Set.biUnion_eq_iUnion]
  refine (locallyFinite_of_finite _).continuousOn_iUnion
    (fun σ => TopComb.isClosed_face _) fun σ => ?_
  obtain ⟨σ, hσne, hσ⟩ := σ
  change ContinuousOn _ (TopComb.face σ)
  rcases hσ.lt_or_eq with h | h
  · refine ContinuousOn.congr (f := fun x => lift (affMap g x) 0) ?_ fun x hx =>
      coneMap_of_card_le ((card_le_card hx.2).trans (by omega))
    refine Continuous.continuousOn (continuous_pi fun k => ?_)
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp only [lift_last]
      exact continuous_const
    · simp only [lift_castSucc]
      exact (continuous_apply k).comp (continuous_affMap g)
  · refine ContinuousOn.congr ?_ fun x hx => coneMap_eq h hσne hx
    have h1 : Continuous fun x : Fin (N + 1) → ℝ => σ.inf' hσne x :=
      Continuous.finset_inf'_apply hσne fun v _ => continuous_apply v
    have h2 : Continuous fun x : Fin (N + 1) → ℝ => ∑ v ∈ σ, x v • lift (g v) 0 :=
      continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const
    exact (h2.add (h1.smul continuous_const)).continuousOn

/-! ### Affine near a point -/

/-- If the least coordinate on `A` is attained at `w` only, the cone map agrees with
`pieceMap s g a A w` near `x`. -/
theorem exists_forall_coneMap_eq (hA : #A = s + 1) {w : Fin (N + 1)} (hw : w ∈ A)
    (hmin : ∀ v ∈ A, v ≠ w → x w < x v) :
    ∃ ε > 0, ∀ z ∈ TopComb.face A, dist z x < ε → coneMap s g a z = pieceMap s g a A w z := by
  obtain ⟨ε, hε, hεv⟩ : ∃ ε > 0, ∀ v ∈ A, v ≠ w → 2 * ε ≤ x v - x w := by
    by_cases hne : (A.erase w).Nonempty
    · obtain ⟨u, hu, huv⟩ := exists_min_image (A.erase w) x hne
      have := hmin u (mem_of_mem_erase hu) (ne_of_mem_erase hu)
      refine ⟨(x u - x w) / 2, by linarith, fun v hv hvw => ?_⟩
      have := huv v (mem_erase.2 ⟨hvw, hv⟩)
      linarith
    · exact ⟨1, one_pos, fun v hv hvw => absurd ⟨v, mem_erase.2 ⟨hvw, hv⟩⟩ hne⟩
  refine ⟨ε, hε, fun z hz hzx => coneMap_eq_pieceMap hA hz hw fun v hv => ?_⟩
  by_cases hvw : v = w
  · rw [hvw]
  · have h1 := (dist_le_pi_dist z x v).trans_lt hzx
    have h2 := (dist_le_pi_dist z x w).trans_lt hzx
    rw [Real.dist_eq, abs_lt] at h1 h2
    have h3 := hεv v hv hvw
    linarith

theorem isAffineNear_coneMap (hA : #A = s + 1) {w : Fin (N + 1)} (hw : w ∈ A)
    (hmin : ∀ v ∈ A, v ≠ w → x w < x v) : IsAffineNear (coneMap s g a) A x := by
  obtain ⟨ε, hε, h⟩ := exists_forall_coneMap_eq (g := g) (a := a) hA hw hmin
  exact ⟨ε, hε, (pieceMap s g a A w).toAffineMap, h⟩

/-- The derivatives of the cone map along the edges of `A`. -/
theorem lineDeriv_coneMap (hA : #A = s + 1) (hx : x ∈ openFace A) {w : Fin (N + 1)} (hw : w ∈ A)
    (hmin : ∀ v ∈ A, v ≠ w → x w < x v) {v : Fin (N + 1)} (hv : v ∈ A) :
    lineDeriv ℝ (coneMap s g a) x (edgeVec A v) = pieceMap s g a A w (edgeVec A v) := by
  obtain ⟨ε, hε, h⟩ := exists_forall_coneMap_eq (g := g) (a := a) hA hw hmin
  exact lineDeriv_eq_of_isAffineNear (g := (pieceMap s g a A w).toAffineMap) hx hε h
    (minV_mem ⟨w, hw⟩) hv

theorem pos_of_mem_openFace (hx : x ∈ openFace A) {v : Fin (N + 1)} (hv : v ∈ A) : 0 < x v := by
  rw [← hx.2] at hv
  exact lt_of_le_of_ne (hx.1.1 v) (Ne.symm (mem_supp.1 hv))

/-- If the apex lies above `H` and the cone map is affine near an interior point `x` of `A`, the
least coordinate of `x` on `A` is attained at one vertex only. -/
theorem exists_min_of_isAffineNear (hA : #A = s + 1) (ha : 0 < a A (Fin.last e))
    (hx : x ∈ openFace A) (hf : IsAffineNear (coneMap s g a) A x) :
    ∃ w ∈ A, ∀ v ∈ A, v ≠ w → x w < x v := by
  have hne : A.Nonempty := by rw [← card_pos]; omega
  obtain ⟨w, hw, hwmin⟩ := exists_min_image A x hne
  refine ⟨w, hw, fun v hv hvw => ?_⟩
  by_contra! hle
  have hxv : x v = x w := le_antisymm hle (hwmin v hv)
  obtain ⟨ε, hε, G, hG⟩ := hf
  have hw0 := pos_of_mem_openFace hx hw
  -- the points `x ± t (e_w - e_v)`
  set t := min (ε / 2) (x w) with ht
  have ht0 : 0 < t := lt_min (by linarith) hw0
  have htw : t ≤ x w := min_le_right _ _
  have htε : t < ε := (min_le_left _ _).trans_lt (by linarith)
  set u : Fin (N + 1) → ℝ := Pi.single w 1 - Pi.single v 1 with hu
  have huw : u w = 1 := by simp [hu, Ne.symm hvw]
  have huv : u v = -1 := by simp [hu, hvw]
  have huo : ∀ l, l ≠ w → l ≠ v → u l = 0 := fun l h1 h2 => by
    simp [hu, h1, h2]
  have hu1 : ∀ l, |u l| ≤ 1 := fun l => by
    by_cases h1 : l = w
    · subst h1; simp [huw]
    · by_cases h2 : l = v
      · subst h2; simp [huv]
      · simp [huo l h1 h2]
  have hz : ∀ c : ℝ, |c| = t → x + c • u ∈ TopComb.face A ∧ dist (x + c • u) x < ε ∧
      A.inf' hne (x + c • u) ≤ x w - t := by
    intro c hc
    have hc1 := neg_abs_le c
    have hc2 := le_abs_self c
    refine ⟨⟨⟨fun l => ?_, ?_⟩, fun l hl => ?_⟩, ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases h1 : l = w
      · subst h1; rw [huw]; linarith
      · by_cases h2 : l = v
        · subst h2; rw [huv]; linarith
        · rw [huo l h1 h2]; simpa using hx.1.1 l
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx.1.2]
      simp [hu, Pi.single_apply]
    · by_contra hlA
      have h1 : l ≠ w := fun h => hlA (h ▸ hw)
      have h2 : l ≠ v := fun h => hlA (h ▸ hv)
      refine mem_supp.1 hl ?_
      have h3 : x l = 0 := notMem_supp.1 (hx.2 ▸ hlA)
      simp [huo l h1 h2, h3]
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hc]
      have h1 : ‖u‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 hu1
      nlinarith
    · rcases abs_cases c with ⟨h1, -⟩ | ⟨h1, -⟩
      · refine (inf'_le _ hv).trans ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, huv, hxv]
        linarith
      · refine (inf'_le _ hw).trans ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, huw]
        linarith
  obtain ⟨h1, h1d, h1m⟩ := hz t (abs_of_pos ht0)
  obtain ⟨h2, h2d, h2m⟩ := hz (-t) (by rw [abs_neg, abs_of_pos ht0])
  have hxA : x ∈ TopComb.face A := openFace_subset_face _ hx
  have hmid : G (x + t • u) + G (x + (-t) • u) = (2 : ℝ) • G x := by
    have e1 : ∀ c : ℝ, G (x + c • u) = G x + c • G.linear u := fun c => by
      rw [show x + c • u = c • u +ᵥ x from add_comm _ _, G.map_vadd, map_smul, vadd_eq_add]
      exact add_comm _ _
    rw [e1, e1, two_smul, neg_smul]
    abel
  have hlast := congrFun hmid (Fin.last e)
  rw [← hG _ h1 h1d, ← hG _ h2 h2d, ← hG x hxA (by rwa [dist_self]), Pi.add_apply, Pi.smul_apply,
    coneMap_last hA hne h1, coneMap_last hA hne h2, coneMap_last hA hne hxA,
    inf'_eq_of_le hne hw hwmin, smul_eq_mul] at hlast
  have hpos : 0 < ((s : ℝ) + 1) * a A (Fin.last e) := by positivity
  nlinarith

/-! ### Half-space maps -/

/-- A cone map with apices above `H` that is in general position on `L` is a half-space map. -/
theorem isHalfSpaceMap_coneMap_of_isGP (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hrs : r * s = (r - 1) * (e + 1)) (ha : ∀ A, #A = s + 1 → 0 < a A (Fin.last e))
    (hg : IsGP (skelCard N s) (ddH r s) (affMap g)) :
    IsHalfSpaceMap r s (skelCard N (s + 1)) (coneMap s g a) where
  continuousOn := continuousOn_coneMap
  height_eq_zero p _ hp := by rw [coneMap_of_card_le hp, lift_last]
  height_pos p hp hps := by
    obtain ⟨hpS, hpc⟩ := mem_space_skelCard.1 hp
    have hc : #(supp p) = s + 1 := by omega
    have hne := supp_nonempty_of_mem_Simplex hpS
    have hpA : p ∈ openFace (supp p) := ⟨hpS, rfl⟩
    rw [coneMap_last hc hne (openFace_subset_face _ hpA)]
    have := ha _ hc
    exact mul_pos ((Finset.lt_inf'_iff _).2 fun v hv => pos_of_mem_openFace hpA hv)
      (by positivity)
  interPts_eq_empty τ hτ hd := by
    rw [← interPts_eq_empty_of_isGP hr hs hrs hg hτ hd]
    ext x
    refine and_congr_right fun hx => forall₂_congr fun i j => ?_
    have hle : ∀ i, #(supp (x i)) ≤ s := fun i => (card_le_card (hx i).2).trans (hτ i)
    rw [coneMap_of_card_le (hle i), coneMap_of_card_le (hle j)]
    exact ⟨lift_left_injective, fun h => by rw [h]⟩

/-! ### Balanced tuples as cells -/

theorem prodDim_of_isTuple {A : Fin r → Finset (Fin (N + 1))} (hA : IsTuple (s + 1) A) :
    prodDim A = r * s := by
  simp [prodDim, dims, hA.1]

theorem isCell_of_isTuple (hrs : r * s = (r - 1) * (e + 1)) {A : Fin r → Finset (Fin (N + 1))}
    (hA : IsTuple (s + 1) A) :
    IsCell (skelCard N (s + 1)) (fun _ : Fin r => s) ((r - 1) * (e + 1)) A :=
  ⟨⟨fun i => ⟨card_pos.1 (by rw [hA.1 i]; omega), (hA.1 i).le⟩, fun _ _ hij => hA.2 hij, 1,
    fun i => (hA.1 i).le⟩, by rw [prodDim_of_isTuple hA, hrs]⟩

/-- The cells of dimension `(r - 1) d` of the `s`-skeleton are the balanced tuples. -/
theorem isTuple_of_isCell (hrs : r * s = (r - 1) * (e + 1)) {A : Fin r → Finset (Fin (N + 1))}
    (hA : IsCell (skelCard N (s + 1)) (fun _ : Fin r => s) ((r - 1) * (e + 1)) A) :
    IsTuple (s + 1) A := by
  obtain ⟨⟨hK, hd, -⟩, hdim⟩ := hA
  have hle : ∀ i ∈ (univ : Finset (Fin r)), #(A i) - 1 ≤ s := fun i _ => by
    have := (hK i).2
    omega
  have hsum : ∑ i, (#(A i) - 1) = ∑ _i : Fin r, s := by
    rw [← hrs] at hdim
    simpa [prodDim, dims] using hdim
  refine ⟨fun i => ?_, fun i j hij => hd i j hij⟩
  have h1 := (sum_eq_sum_iff_of_le hle).1 hsum i (mem_univ i)
  have h2 := (hK i).1.card_pos
  omega

/-- In a coincidence of a half-space map on a balanced tuple all points are interior points. -/
theorem mem_openFace_of_mem_interPts {f : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ}
    (hf : IsHalfSpaceMap r s (skelCard N (s + 1)) f) {A : Fin r → Finset (Fin (N + 1))}
    (hA : IsTuple (s + 1) A) {x : Fin r → Fin (N + 1) → ℝ} (hx : x ∈ interPts f A) (i : Fin r) :
    x i ∈ openFace (A i) := by
  have h1 : x ∈ interPts f fun j => supp (x j) := ⟨fun j => mem_face_supp (hx.1 j).1, hx.2⟩
  have h2 := hf.lt_card (σ := fun j => supp (x j)) (fun j => ⟨supp_nonempty_of_mem_Simplex
    (hx.1 j).1, (card_le_card (hx.1 j).2).trans (hA.1 j).le⟩)
    (fun j l hjl => (hA.2 hjl).mono (hx.1 j).2 (hx.1 l).2) ⟨x, h1⟩ i
  exact ⟨(hx.1 i).1, eq_of_subset_of_card_le (hx.1 i).2 (by rw [hA.1 i]; exact h2)⟩

end TopComb.TolerantTverberg.Dimension
