module

public import TopComb.OrientedMatroid.DualLists
public import TopComb.Polytopes.InteriorPoints
public import TopComb.Polytopes.TilingVertices

/-!
# A zonotopal tiling in dimension three with few simple vertices

A regular tiling of a three-dimensional zonotope has at least four simple vertices that are vertices
of the zonotope. This is not true for all tilings. An oriented matroid of rank four on eight
elements with only fourteen simplicial regions gives a tiling with seven zones, no two of them
parallel, that has only seven simple vertices. Only three of these lie on the boundary of the
zonotope. In particular the tiling is not regular.

The oriented matroid is given by its circuits and cocircuits, and its contraction at the additional
element is that of seven integer vectors. The kernel checks the lists.

## Main definitions

* `Polytopes.sevenVectors`: the seven vectors in `ℝ³`.
* `Polytopes.sevenLift`: the lift of their oriented matroid by one element.

## Main results

* `Polytopes.signedSum_mem_interior_iff`: the vertices of a tiling in the interior of the zonotope.
* `Polytopes.isLift_sevenLift`: the oriented matroid is a lift.
* `Polytopes.ncard_isSimpleTilingVertex_sevenLift`: **the tiling has exactly seven simple vertices,
  exactly three of them on the boundary.**
* `Polytopes.not_isRegularTiling_sevenLift`: the tiling is not regular.

## References

* J.-P. Roudneff, B. Sturmfels, *Simplicial cells in arrangements and mutations of oriented
  matroids*, Geom. Dedicata 27 (1988), 153–170.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Theorem 7.35.
-/

@[expose] public section

open Set Module Convex TopComb.OrientedMatroid TopComb.AffineArrangement
open scoped TopComb.SignVector

namespace TopComb.Polytopes

/-! ### Vertices of tilings in the interior -/

/-- The point of a sign vector without zeros is an interior point of a full-dimensional zonotope if
and only if no nonzero covector of the vectors conforms to the sign vector. -/
theorem signedSum_mem_interior_iff {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {v : ι → E}
    (hv : Submodule.span ℝ (range v) = ⊤) (z : E) (σ : ι → SignType) :
    signedSum v z σ ∈ interior (zonotopeCell v z 0) ↔
      ∀ Y ∈ (ofVectors ℝ v).covectors, Y ≤ₛ σ → Y = 0 := by
  have hx : signedSum v z σ ∈ zonotopeCell v z 0 :=
    zonotopeCell_subset_zonotope v z σ (center_mem_zonotopeCell v z σ)
  have hσ : ∀ Y ∈ (ofVectors ℝ v).covectors, Y ≤ₛ σ → signedSum v z σ ∈ zonotopeCell v z Y :=
    fun Y hY h => (mem_zonotopeCell_iff_of_mem_covectors hY fun i => coe_signType_mem (σ i)).2
      fun i hi => by rw [h i hi]
  refine ((tfae_mem_interior (isPolytope_zonotopeCell v z 0) hx rfl).out 1 3 rfl rfl).trans ?_
  constructor
  · intro h Y hY hYσ
    obtain ⟨φ, rfl⟩ := exists_signsOf_eq hY
    have h1 := hσ _ hY hYσ
    rw [← setOf_isMaxOn_zonotopeCell] at h1
    by_contra h0
    refine h (LinearMap.toContinuousLinearMap φ) _ rfl (fun hφ => h0 ?_) h1.2
    have h2 : φ = 0 := LinearMap.toContinuousLinearMap.injective (hφ.trans (map_zero _).symm)
    funext i
    simp [signsOf, h2]
  · rintro h l _ rfl hl hle
    have h1 : signedSum v z σ ∈ zonotopeCell v z (signsOf v l.toLinearMap) := by
      rw [← setOf_isMaxOn_zonotopeCell]
      exact ⟨hx, hle⟩
    have hY := signsOf_mem_covectors v l.toLinearMap
    have h2 := (mem_zonotopeCell_iff_of_mem_covectors hY fun i => coe_signType_mem (σ i)).1 h1
    have h3 := h _ hY fun i hi => by
      have h4 := h2 i hi
      revert h4
      rcases SignType.trichotomy (signsOf v l.toLinearMap i) with h' | h' | h' <;>
        rcases SignType.trichotomy (σ i) with h'' | h'' | h'' <;> rw [h', h''] <;> norm_num
    refine hl (ContinuousLinearMap.coe_injective (LinearMap.ext_on_range hv fun i => ?_))
    exact sign_eq_zero_iff.1 (congrFun h3 i)

/-! ### The vectors and the lift -/

/-- The integer coordinates of the seven vectors. -/
def sevenIntVectors : Fin 7 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1], ![3, 4, 2], ![4, 3, 1], ![1, -1, 4]]

/-- Seven vectors in `ℝ³`, any three of them linearly independent. -/
def sevenVectors (i : Fin 7) : Fin 3 → ℝ := fun j => (sevenIntVectors i j : ℝ)

/-- The circuits of an oriented matroid of rank four on eight elements, one of each pair `±X`. -/
def sevenCircuits : List (List SignType) :=
  (
    [6426, 3330, 5301, 1170, 5625, 4977, 1776, 1614, 6096, 5934, 5880, 1920, 2649, 6240, 6024,
    6348, 1875, 2604, 4575, 444, 4899, 808, 322, 160, 916, 430, 1240, 5128, 4642, 4480, 2977,
    3085, 3409, 925, 1249, 1774, 1612, 1882, 2611, 6094, 5932, 451, 5149, 4663, 4501, 3322,
    5293, 1162, 5617, 4969, 4423, 1867, 2596, 4567, 436, 4891] :
    List ℕ).map (signsOfCode 8)

/-- The cocircuits of an oriented matroid of rank four on eight elements, one of each pair `±X`. -/
def sevenCocircuits : List (List SignType) :=
  (
    [3267, 5085, 5328, 5409, 5436, 1089, 723, 1290, 5178, 885, 2856, 3423, 3018, 2721, 2316,
    5079, 5322, 5403, 1110, 3243, 1065, 2113, 1528, 4444, 1636, 3661, 1717, 2161, 4294, 4159,
    3754, 2539, 2008, 4924, 5167, 1603, 4519, 4141, 3736, 1792, 4708, 361, 706, 1273, 5161, 868,
    2839, 3406, 3001, 2704, 2299, 553, 148, 2686, 2281, 337] :
    List ℕ).map (signsOfCode 8)

/-- Linear dependences of the seven vectors with the signs of the circuits. -/
def sevenDependences : List (Fin 7 → ℤ) :=
    [![0, 0, 1, 42, -11, -1, -5], ![0, 3, 0, -40, 9, 2, 5], ![0, 1, 12, -11, 0, 3, -1],
    ![0, 1, 7, -11, 1, 2, 0], ![0, 7, 10, 0, -5, 4, -1], ![0, 1, 1, 17, -5, 0, -2],
    ![1, -1, -1, 0, 1, -1, 0], ![1, -1, -5, 7, 0, -2, 0], ![35, -7, 0, 0, 16, -20, -3],
    ![3, -1, 0, 6, 0, -2, -1], ![8, -1, 17, 0, 0, -1, -4], ![9, 0, -2, -1, 4, -5, 0],
    ![1, 0, -1, -25, 7, 0, 3], ![37, 0, 0, -1, 14, -19, -2], ![9, 0, 18, -1, 0, -1, -4],
    ![14, 0, 31, 0, -1, -1, -7], ![7, 2, 0, -1, 2, -3, 0], ![4, 5, 0, -22, 5, 0, 3],
    ![3, 1, 6, -2, 0, 0, -1], ![2, 1, 3, -5, 1, 0, 0], ![5, 2, 10, 0, -1, 0, -2],
    ![-4, -3, -1, 0, 0, 1, 0], ![-3, -4, -2, 0, 1, 0, 0], ![-1, -1, -1, 1, 0, 0, 0],
    ![-3, -2, 0, -1, 0, 1, 0], ![-1, -2, 0, -2, 1, 0, 0], ![-5, -2, 0, 0, -1, 2, 0],
    ![-15, -13, 0, 0, 0, 4, -1], ![-5, -9, 0, 0, 2, 0, -1], ![-3, -5, 0, 4, 0, 0, -1],
    ![-7, 0, -13, 0, 0, 1, 3], ![-9, 0, 0, -13, 0, 5, 2], ![-35, 0, 0, 0, -13, 18, 2],
    ![-1, 0, 2, -3, 0, 1, 0], ![-7, 0, 2, 0, -3, 4, 0], ![0, -7, -5, 0, 4, -3, 0],
    ![0, -1, -3, 4, 0, -1, 0], ![0, -4, 0, -5, 3, -1, 0], ![0, -1, 0, -10, 3, 0, 1],
    ![0, -7, 0, 0, 3, -2, -1], ![0, -3, 0, 5, 0, -1, -1], ![0, -1, 1, -3, 1, 0, 0],
    ![0, -7, 15, 0, 0, 1, -4], ![0, -7, 10, 0, 1, 0, -3], ![0, -2, 3, 1, 0, 0, -1],
    ![0, 0, 0, -35, 9, 1, 4], ![0, 0, 9, -7, 0, 2, -1], ![0, 0, 4, -7, 1, 1, 0],
    ![0, 0, 5, 0, -1, 1, -1], ![0, 0, 1, 7, -2, 0, -1], ![1, -1, 4, 0, 0, 0, -1],
    ![2, 0, 0, -1, 1, -1, 0], ![1, 0, 0, -18, 5, 0, 2], ![2, 0, 5, -1, 0, 0, -1],
    ![1, 0, 2, -4, 1, 0, 0], ![7, 0, 18, 0, -1, 0, -4]]

/-- Linear forms with the signs of the cocircuits that vanish at the additional element. -/
def sevenForms : List (Fin 3 → ℤ) :=
    [![0, 0, 1], ![0, 1, -3], ![0, 1, -2], ![0, 1, -1], ![0, 1, 0], ![0, 4, 1], ![13, -15, -7],
    ![5, -3, -2], ![2, -1, -1], ![18, -10, -7], ![3, -4, 0], ![1, -1, 0], ![4, -3, 0],
    ![2, -3, 1], ![2, -5, 7], ![1, 0, -4], ![2, 0, -3], ![1, 0, -1], ![4, 0, -1], ![1, 0, 0],
    ![1, 1, 0]]

theorem dualCheck_seven : dualCheck 8 sevenCircuits sevenCocircuits = true := by decide +kernel

theorem dualCheck_seven_tails :
    dualCheck 7 (sevenCircuits.map List.tail) (zeroTails sevenCocircuits) = true := by
  decide +kernel

/-- The lift of the oriented matroid of the seven vectors by one element. -/
def sevenLift : OrientedMatroid (Option (Fin 7)) :=
  (isDualPair_of_dualCheck dualCheck_seven).toOrientedMatroid.restrict fun o => o.elim 0 Fin.succ

private theorem withSign_mem_iff {X : Fin 7 → SignType} {s : SignType} :
    withSign X s ∈ sevenLift.covectors ↔
      sevenCircuits.all (fun c => SignCheck.orth c (s :: List.ofFn X)) = true := by
  have h1 : List.ofFn (Fin.cons s X : Fin 8 → SignType) = s :: List.ofFn X := by
    rw [List.ofFn_succ]
    rfl
  rw [← h1, ← mem_covectors_listSet_iff dualCheck_seven]
  constructor
  · rintro ⟨Y, hY, h⟩
    have h2 : (Fin.cons s X : Fin 8 → SignType) = Y := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact (congrFun h none).symm
      · exact (congrFun h (some j)).symm
    exact h2 ▸ hY
  · refine fun h => ⟨_, h, funext fun o => ?_⟩
    cases o <;> rfl

private theorem sum_eq_zero {d : Fin 7 → ℤ}
    (hd : ∀ j, ∑ i, d i * sevenIntVectors i j = 0) : ∑ i, (d i : ℝ) • sevenVectors i = 0 := by
  funext j
  rw [Finset.sum_apply, Pi.zero_apply]
  simp only [Pi.smul_apply, smul_eq_mul, sevenVectors]
  exact_mod_cast hd j

theorem ofVectors_seven : ofVectors ℝ sevenVectors =
    (isDualPair_of_dualCheck dualCheck_seven_tails).toOrientedMatroid := by
  have hC : ∀ l ∈ sevenCircuits.map List.tail, ∃ d ∈ sevenDependences,
      (∀ j, ∑ i, d i * sevenIntVectors i j = 0) ∧ ∀ i, SignType.sign (d i) = listSign 7 l i := by
    decide +kernel
  have hD : ∀ l ∈ zeroTails sevenCocircuits, ∃ f ∈ sevenForms,
      ∀ i, SignType.sign (∑ j, sevenIntVectors i j * f j) = listSign 7 l i := by
    decide +kernel
  have hC' : ∀ l ∈ sevenCircuits.map List.tail,
      listSign 7 l ∈ (ofVectors ℝ sevenVectors).vectors := fun l hl => by
    obtain ⟨d, -, h1, h2⟩ := hC l hl
    refine mem_vectors_ofVectors.2 ⟨fun i => d i, sum_eq_zero h1, fun i => ?_⟩
    rw [← h2 i]
    exact sign_intCast (d i)
  have hD' : ∀ l ∈ zeroTails sevenCocircuits,
      listSign 7 l ∈ (ofVectors ℝ sevenVectors).covectors := fun l hl => by
    obtain ⟨f, -, h⟩ := hD l hl
    refine ⟨∑ j, (f j : ℝ) • LinearMap.proj j, fun i => ?_⟩
    rw [← h i, ← sign_intCast (α := ℝ)]
    congr 1
    simp [sevenVectors, mul_comm]
  refine eq_toOrientedMatroid _ ?_ ?_
  · rintro _ ⟨l, hl, rfl | rfl⟩
    · exact hC' l hl
    · rw [← covectors_dual]
      exact OrientedMatroid.neg_mem _ (by rw [covectors_dual]; exact hC' l hl)
  · rintro _ ⟨l, hl, rfl | rfl⟩
    · exact hD' l hl
    · exact OrientedMatroid.neg_mem _ (hD' l hl)

private theorem mem_covectors_iff {X : Fin 7 → SignType} :
    X ∈ (ofVectors ℝ sevenVectors).covectors ↔
      sevenCircuits.all (fun c => SignCheck.orth c.tail (List.ofFn X)) = true := by
  rw [ofVectors_seven, mem_covectors_listSet_iff dualCheck_seven_tails, List.all_map]
  rfl

/-- The oriented matroid `sevenLift` is a lift of the oriented matroid of the seven vectors. -/
theorem isLift_sevenLift : IsLift (ofVectors ℝ sevenVectors) sevenLift := by
  constructor
  · intro X
    rw [withSign_mem_iff, mem_covectors_iff, List.all_eq_true, List.all_eq_true]
    have h : ∀ c ∈ sevenCircuits, c ≠ [] := by decide +kernel
    refine forall₂_congr fun c hc => ?_
    obtain ⟨a, c, rfl⟩ := List.exists_cons_of_ne_nil (h c hc)
    simp [SignCheck.orth, SignCheck.hasMul]
  · have h : ∃ d ∈ sevenCocircuits, listSign 8 d 0 ≠ 0 := by decide +kernel
    obtain ⟨d, hd, h⟩ := h
    exact ⟨_, ⟨_, (isDualPair_of_dualCheck dualCheck_seven).right_subset_covectors
      ⟨d, hd, Or.inl rfl⟩, rfl⟩, h⟩

theorem rank_ofVectors_seven : (ofVectors ℝ sevenVectors).rank = 3 := by
  have h := rank_restrict_of_check dualCheck_seven_tails (m := 7) le_rfl (I := [0, 1, 2])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  rwa [Fin.castLE_rfl, OrientedMatroid.restrict_id, ← ofVectors_seven] at h

theorem span_sevenVectors : Submodule.span ℝ (range sevenVectors) = ⊤ := by
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [← rank_ofVectors, rank_ofVectors_seven, finrank_fin_fun]

/-- No two of the seven vectors are parallel. -/
theorem isSimpleFamily_sevenVectors : IsSimpleFamily ℝ sevenVectors := by
  have h : ∀ i j : Fin 7, i ≠ j → ∃ d ∈ zeroTails sevenCocircuits,
      listSign 7 d i = 0 ∧ listSign 7 d j ≠ 0 := by
    decide +kernel
  have key : ∀ i j : Fin 7, i ≠ j → ∃ φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ,
      φ (sevenVectors i) = 0 ∧ φ (sevenVectors j) ≠ 0 := fun i j hij => by
    obtain ⟨d, hd, h1, h2⟩ := h i j hij
    have h3 : listSign 7 d ∈ (ofVectors ℝ sevenVectors).covectors := by
      rw [ofVectors_seven]
      exact (isDualPair_of_dualCheck dualCheck_seven_tails).right_subset_covectors
        ⟨d, hd, Or.inl rfl⟩
    obtain ⟨φ, hφ⟩ := h3
    exact ⟨φ, sign_eq_zero_iff.1 ((hφ i).trans h1), fun h0 =>
      h2 ((hφ j).symm.trans (sign_eq_zero_iff.2 h0))⟩
  refine fun i => ⟨fun h0 => ?_, fun j hij hj => ?_⟩
  · obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨φ, -, h1⟩ := key j i hj
    exact h1 (by rw [h0, map_zero])
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hj
    obtain ⟨φ, h1, h2⟩ := key i j (Ne.symm hij)
    exact h2 (by rw [← ha, map_smul, h1, smul_zero])

/-! ### The simple vertices -/

/-- The sign vectors of the simple vertices of the tiling. -/
def sevenSimple : List (List SignType) :=
  (
    [2065, 1201, 1861, 1913, 1373, 1097, 2177] :
    List ℕ).map (signsOfCode 7)

/-- The Boolean form of the condition for simple vertices. -/
private def simpleCheck (l : List SignType) : Bool :=
  let aff : List SignType → Bool := fun l => sevenCircuits.all fun c => SignCheck.orth c (1 :: l)
  let deg := ((List.finRange 7).filter fun i => aff (l.set i.1 0)).length
  l.all (fun s => decide (s ≠ 0)) && aff l &&
    if sevenCircuits.all fun c => SignCheck.orth c.tail l then deg == 3 else deg == 4

private theorem mem_simpleSigns_iff {σ : Fin 7 → SignType} :
    σ ∈ simpleSigns sevenLift (ofVectors ℝ sevenVectors) ↔ simpleCheck (List.ofFn σ) = true := by
  have h0 : (∀ i, σ i ≠ 0) ↔ (List.ofFn σ).all (fun s => decide (s ≠ 0)) = true := by
    rw [List.all_eq_true, List.forall_mem_ofFn_iff]
    simp only [decide_eq_true_iff]
  have h1 : ∀ i, List.ofFn (Function.update σ i 0) = (List.ofFn σ).set i.1 0 := fun i => by
    refine List.ext_getElem (by simp) fun k h1 h2 => ?_
    rw [List.getElem_ofFn, List.getElem_set]
    split_ifs with h
    · subst h
      simp
    · rw [List.getElem_ofFn, Function.update_of_ne fun h' => h (congrArg Fin.val h').symm]
  have h2 : {i | Function.update σ i 0 ∈ sevenLift.affineCovectors}.ncard =
      ((List.finRange 7).filter fun i => sevenCircuits.all fun c =>
        SignCheck.orth c (1 :: (List.ofFn σ).set i.1 0)).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _), ← ncard_coe_finset]
    congr 1
    ext i
    rw [List.coe_toFinset, mem_ofPred_eq, mem_affineCovectors, withSign_mem_iff, h1]
    simp only [mem_ofPred_eq, List.mem_filter, List.mem_finRange, true_and]
  rw [simpleSigns, mem_ofPred_eq, h0, mem_affineCovectors, withSign_mem_iff, mem_covectors_iff, h2,
    rank_ofVectors_seven, simpleCheck, Bool.and_eq_true, Bool.and_eq_true, and_assoc,
    and_left_comm]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  split_ifs with h
  · rw [beq_iff_eq]
    exact ⟨fun h' => h'.elim And.right fun h' => absurd h h'.1, fun h' => Or.inl ⟨h, h'⟩⟩
  · rw [beq_iff_eq]
    exact ⟨fun h' => h'.elim (fun h' => absurd h'.1 h) And.right, fun h' => Or.inr ⟨h, h'⟩⟩

private theorem ncard_eq_length {n : ℕ} {S : Set (Fin n → SignType)} {L : List (List SignType)}
    (hS : ∀ σ, σ ∈ S ↔ List.ofFn σ ∈ L) (hL : L.Nodup) (hn : ∀ l ∈ L, l.length = n)
    {q : (Fin n → SignType) → Prop} (b : List SignType → Bool)
    (hb : ∀ σ, q σ ↔ b (List.ofFn σ) = true) :
    {σ | σ ∈ S ∧ q σ}.ncard = (L.filter b).length := by
  rw [← List.toFinset_card_of_nodup (hL.filter _), ← ncard_coe_finset,
    ← ncard_image_of_injective _ (List.ofFn_injective (n := n))]
  congr 1
  ext l
  rw [List.coe_toFinset]
  simp only [mem_image, mem_ofPred_eq, List.mem_filter]
  constructor
  · rintro ⟨σ, ⟨h5, h6⟩, rfl⟩
    exact ⟨(hS σ).1 h5, (hb σ).1 h6⟩
  · rintro ⟨h5, h6⟩
    have h7 := ofFn_listSign (hn l h5)
    exact ⟨listSign n l, ⟨(hS _).2 (by rwa [h7]), (hb _).2 (by rwa [h7])⟩, h7⟩

private theorem check_simple :
    SignCheck.all 7 (fun l => simpleCheck l == sevenSimple.contains l) = true := by
  decide +kernel

private theorem mem_simpleSigns_iff_mem {σ : Fin 7 → SignType} :
    σ ∈ simpleSigns sevenLift (ofVectors ℝ sevenVectors) ↔ List.ofFn σ ∈ sevenSimple := by
  have h := SignCheck.all_eq_true check_simple σ
  rw [beq_iff_eq] at h
  rw [mem_simpleSigns_iff, h, List.contains_iff_mem]

private theorem setOf_simpleSigns_eq {q : (Fin 7 → SignType) → Prop} (b : List SignType → Bool)
    (hb : ∀ σ, q σ ↔ b (List.ofFn σ) = true) :
    {σ | σ ∈ simpleSigns sevenLift (ofVectors ℝ sevenVectors) ∧ q σ}.ncard =
      (sevenSimple.filter b).length :=
  ncard_eq_length (fun _ => mem_simpleSigns_iff_mem) (by decide +kernel) (by decide +kernel) b hb

private theorem check_conforms : SignCheck.all 7 (fun Y => sevenSimple.all fun l =>
    !SignCheck.conforms Y l || (sevenCircuits.all fun c => SignCheck.orth c.tail l) ||
      !(sevenCircuits.all fun c => SignCheck.orth c.tail Y) ||
      decide (Y = List.replicate 7 0)) = true := by
  decide +kernel

/-- The sign vector of a simple vertex is a covector of the vectors if and only if some nonzero
covector conforms to it. -/
private theorem mem_covectors_iff_of_simple {σ : Fin 7 → SignType}
    (hσ : σ ∈ simpleSigns sevenLift (ofVectors ℝ sevenVectors)) :
    σ ∈ (ofVectors ℝ sevenVectors).covectors ↔
      ¬∀ Y ∈ (ofVectors ℝ sevenVectors).covectors, Y ≤ₛ σ → Y = 0 := by
  constructor
  · exact fun h h1 => hσ.2.1 0 (congrFun (h1 σ h fun _ _ => rfl) 0)
  · intro h
    by_contra h0
    refine h fun Y hY hYσ => ?_
    have h4 := List.all_eq_true.1 (SignCheck.all_eq_true check_conforms Y) _
      (mem_simpleSigns_iff_mem.1 hσ)
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true',
      ← Bool.not_eq_true, ← Bool.not_eq_true, ← mem_covectors_iff, ← mem_covectors_iff,
      SignCheck.conforms_ofFn, decide_eq_true_iff] at h4
    have h5 := (h4.resolve_left (not_or.2 ⟨not_or.2 ⟨not_not.2 hYσ, h0⟩, not_not.2 hY⟩))
    rw [← List.ofFn_const] at h5
    exact List.ofFn_injective h5

/-- **A tiling with few simple vertices** (G. M. Ziegler, *Lectures on Polytopes*, Theorem 7.35(i)).
The tiling of the three-dimensional zonotope of the seven vectors that belongs to the lift
`sevenLift` has exactly seven simple vertices. Exactly three of them are vertices of the zonotope,
and these are the simple vertices on its boundary. -/
theorem ncard_isSimpleTilingVertex_sevenLift (z : Fin 3 → ℝ) :
    affineDim (zonotopeCell sevenVectors z 0) = 3 ∧
    {x | IsSimpleTilingVertex (isZonotopalTiling_affineCovectors isLift_sevenLift
      z).toComplex x}.ncard = 7 ∧
    {x | IsSimpleTilingVertex (isZonotopalTiling_affineCovectors isLift_sevenLift
      z).toComplex x ∧ x ∈ (zonotopeCell sevenVectors z 0).extremePoints ℝ}.ncard = 3 ∧
    {x | IsSimpleTilingVertex (isZonotopalTiling_affineCovectors isLift_sevenLift
      z).toComplex x ∧ x ∈ frontier (zonotopeCell sevenVectors z 0)}.ncard = 3 := by
  have hv : ∀ i, sevenVectors i ≠ 0 := fun i => (isSimpleFamily_sevenVectors i).1
  have key := ncard_isSimpleTilingVertex isLift_sevenLift hv
    (fun X _ hX => existsUnique_zero_of_rk_eq_one isSimpleFamily_sevenVectors hX) z
  have h3 := (setOf_simpleSigns_eq (q := (· ∈ (ofVectors ℝ sevenVectors).covectors))
    (fun l => sevenCircuits.all fun c => SignCheck.orth c.tail l)
    fun _ => mem_covectors_iff).trans (show _ = 3 by decide +kernel)
  refine ⟨by rw [affineDim_zonotope, rank_ofVectors_seven], ?_, ?_, ?_⟩
  · have h := (key (fun _ => True) (fun _ => True) fun _ _ => Iff.rfl).trans
      (setOf_simpleSigns_eq (fun _ => true) fun _ => by simp)
    simp only [and_true] at h
    exact h.trans (by decide +kernel)
  · exact (key _ _ fun σ hσ => mem_extremePoints_iff_mem_covectors hv hσ.2.1).trans h3
  · refine (key _ _ fun σ hσ => ?_).trans h3
    rw [mem_covectors_iff_of_simple hσ, ← signedSum_mem_interior_iff span_sevenVectors z,
      (isPolytope_zonotopeCell sevenVectors z 0).isCompact.isClosed.frontier_eq]
    exact and_iff_right (zonotopeCell_subset_zonotope _ z σ (center_mem_zonotopeCell _ z σ))

/-- The tiling with few simple vertices is not regular. -/
theorem not_isRegularTiling_sevenLift :
    ¬IsRegularTiling sevenVectors sevenLift.affineCovectors := by
  intro h
  obtain ⟨h, hh⟩ := h.exists_eq isLift_sevenLift
  have hu : IsSimpleFamily ℝ (liftVectors sevenVectors h) := by
    have hv := isSimpleFamily_sevenVectors
    refine fun o => ⟨fun h0 => ?_, fun o' ho hmem => ?_⟩
    · cases o with
      | none => simpa using congrArg Prod.snd h0
      | some i => exact (hv i).1 (congrArg Prod.fst h0)
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
      cases o with
      | none =>
        cases o' with
        | none => exact ho rfl
        | some j => exact (hv j).1 (by simpa using (congrArg Prod.fst ha).symm)
      | some i =>
        cases o' with
        | none =>
          have h1 : a • sevenVectors i = 0 := congrArg Prod.fst ha
          rcases smul_eq_zero.1 h1 with rfl | h1
          · simpa using congrArg Prod.snd ha
          · exact (hv i).1 h1
        | some j =>
          exact (hv i).2 j (fun h' => ho (congrArg some h'))
            (Submodule.mem_span_singleton.2 ⟨a, congrArg Prod.fst ha⟩)
  have h1 := rank_add_one_le_ncard_simple hu 0
  have h3 := (setOf_simpleSigns_eq (q := (· ∈ (ofVectors ℝ sevenVectors).covectors))
    (fun l => sevenCircuits.all fun c => SignCheck.orth c.tail l)
    fun _ => mem_covectors_iff).trans (show _ = 3 by decide +kernel)
  rw [(ncard_simple_liftVectors hu 0).1, ← hh, h3, affineDim_zonotope, rank_ofVectors_seven] at h1
  exact absurd h1 (by norm_num)

end TopComb.Polytopes
