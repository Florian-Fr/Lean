module

public import TopComb.TolerantTverberg.Dimension.CancelMargin
public import TopComb.TolerantTverberg.Dimension.Disjunction
public import TopComb.PLApprox.Unconditional

/-!
# Cancellation (Lemma B.7)

`cancelStmt`: the statement `CancelStmt` of `TopComb.TolerantTverberg.Dimension.Interfaces`. All
`r`-fold points on balanced tuples with `r`-intersection number `0` can be removed from a half-space
map `f`.

* `exists_forall_interPts_eq_empty`: the induction. Pairs of `r`-fold points of opposite sign are
  removed one after another inside a convex open set `W` by `DisjunctionInStmt`.
* `exists_isHalfSpaceMap_eqOn_of_disjunctionIn`: the lemma with `f' = f` on `L`. The map `f` is
  replaced by a close map `g` that is also strongly in general position. The pairs of `g` are
  removed in an open half-space `W` above `H`, which gives `g'`, and `g'` is changed back to `f`
  near `H`: the new map is `f + χ (g - f) + (g' - g)`, where `χ` is `0` on `L` and `1` at some
  height.

The numbering is that of arXiv:2612.30206.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace TopComb.TolerantTverberg.Dimension

variable {r N e s d : ℕ}

/-! ### Removing the pairs -/

/-- If two `r`-fold points of opposite sign are removed and the other signs are kept, the
`r`-intersection number does not change. -/
theorem interNum_eq_of_diff_pair {f f' : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {A : Fin r → Finset (Fin (N + 1))} (hfin : (interPts f A).Finite)
    {x y : Fin r → Fin (N + 1) → ℝ} (hx : x ∈ interPts f A) (hy : y ∈ interPts f A)
    (hxs : localSign f A x = 1) (hys : localSign f A y = -1)
    (h : interPts f' A = interPts f A \ {x, y})
    (hs : ∀ z ∈ interPts f' A, localSign f' A z = localSign f A z) :
    interNum f' A = interNum f A := by
  have hxy : x ≠ y := by
    rintro rfl
    rw [hxs] at hys
    norm_num at hys
  have h1 : interNum f' A = ∑ᶠ z ∈ interPts f A \ {x, y}, localSign f A z := by
    rw [interNum, finsum_mem_congr rfl hs, h]
  have h2 := finsum_mem_add_sdiff (f := localSign f A) (Set.pair_subset hx hy) hfin
  rw [finsum_mem_pair hxy, hxs, hys] at h2
  rw [h1, interNum, ← h2]
  ring

/-- **Lemma B.7 of arXiv:2612.30206, the induction.** Let `g` be in strong general position, let `W`
be convex and open, and suppose that the images of the cores of all `s`-faces lie in `W` and that
the `r`-fold points on balanced tuples lie in the cores. Then `g` can be changed on the cores, with
images in `W`, such that no `r`-fold points remain on the balanced tuples with `r`-intersection
number `0`. -/
theorem exists_forall_interPts_eq_empty (hrs : r * s = (r - 1) * d)
    (hD : DisjunctionInStmt r s d) {κ : ℝ} (hκ : 0 < κ) {W : Set (Fin d → ℝ)} (hW : IsOpen W)
    (hWc : Convex ℝ W) (g : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (hg : IsGP (skelCard N (s + 1)) (fun _ : Fin r => s) g)
    (hgs : IsStrongGP (skelCard N (s + 1)) g)
    (hgW : ∀ B : Finset (Fin (N + 1)), #B = s + 1 → g '' core κ B ⊆ W)
    (hcore : ∀ A : Fin r → Finset (Fin (N + 1)), IsTuple (s + 1) A →
      ∀ x ∈ interPts g A, ∀ i, x i ∈ core κ (A i)) :
    ∃ g' : (Fin (N + 1) → ℝ) → Fin d → ℝ,
      IsGP (skelCard N (s + 1)) (fun _ : Fin r => s) g' ∧
      (∀ p ∈ (skelCard N (s + 1)).space, (∀ B, #B = s + 1 → p ∉ core κ B) → g' p = g p) ∧
      (∀ B : Finset (Fin (N + 1)), #B = s + 1 → g' '' core κ B ⊆ W) ∧
      ∀ A : Fin r → Finset (Fin (N + 1)), IsTuple (s + 1) A → interNum g A = 0 →
        interPts g' A = ∅ := by
  classical
  induction hn : ∑ A : Fin r → Finset (Fin (N + 1)) with IsTuple (s + 1) A, (interPts g A).ncard
    using Nat.strong_induction_on generalizing g with
  | _ n ih =>
  by_cases hall : ∀ A : Fin r → Finset (Fin (N + 1)), IsTuple (s + 1) A → interNum g A = 0 →
      interPts g A = ∅
  · exact ⟨g, hg, fun _ _ _ => rfl, hgW, hall⟩
  push Not at hall
  obtain ⟨A, hA, hA0, hne⟩ := hall
  have hAc := hA.isCell hrs
  obtain ⟨x, hx, y, hy, hxs, hys⟩ := hg.exists_opposite hAc hA0 hne
  obtain ⟨g₁, hg₁, hgs₁, hoff, hW₁, hpts, hsign, hother⟩ := hD N g hg hgs A hA x hx y hy hxs hys
    κ hκ (hcore A hA x hx) (hcore A hA y hy) W hW hWc fun i => hgW _ (hA.1 i)
  have hA1 : interNum g₁ A = 0 :=
    (interNum_eq_of_diff_pair (hg.finite hAc) hx hy hxs hys hpts hsign).trans hA0
  have hssub : interPts g₁ A ⊂ interPts g A := by
    rw [hpts]
    exact Set.sdiff_ssubset_left_iff.2 ⟨x, hx, Or.inl rfl⟩
  -- the step on the other tuples
  have hsub : ∀ B : Fin r → Finset (Fin (N + 1)), IsTuple (s + 1) B →
      interPts g₁ B ⊆ interPts g B := fun B hB => by
    by_cases hπ : ∃ π : Equiv.Perm (Fin r), tupAct π A = B
    · obtain ⟨π, rfl⟩ := hπ
      rw [interPts_tupAct, interPts_tupAct]
      exact Set.image_mono hssub.subset
    · push Not at hπ
      exact (hother B hB hπ).1.subset
  have hnum : ∀ B : Fin r → Finset (Fin (N + 1)), IsTuple (s + 1) B → interNum g B = 0 →
      interNum g₁ B = 0 := fun B hB h0 => by
    by_cases hπ : ∃ π : Equiv.Perm (Fin r), tupAct π A = B
    · obtain ⟨π, rfl⟩ := hπ
      rw [interNum_tupAct, hA1, mul_zero]
    · push Not at hπ
      obtain ⟨h1, h2⟩ := hother B hB hπ
      rw [interNum, finsum_mem_congr rfl h2, h1]
      exact h0
  have hW₁' : ∀ B : Finset (Fin (N + 1)), #B = s + 1 → g₁ '' core κ B ⊆ W := by
    rintro B hB _ ⟨p, hp, rfl⟩
    by_cases hi : ∃ i, p ∈ core κ (A i)
    · obtain ⟨i, hi⟩ := hi
      exact hW₁ i ⟨p, hi, rfl⟩
    · push Not at hi
      rw [hoff p (face_subset_space (mem_faces_skelCard.2 ⟨card_pos.1 (by omega), hB.le⟩)
        (core_subset_face hp)) hi]
      exact hgW B hB ⟨p, hp, rfl⟩
  have hlt : ∑ B : Fin r → Finset (Fin (N + 1)) with IsTuple (s + 1) B, (interPts g₁ B).ncard
      < n := by
    rw [← hn]
    refine sum_lt_sum (fun B hB => ?_) ⟨A, mem_filter.2 ⟨mem_univ _, hA⟩, ?_⟩
    · have hB := (mem_filter.1 hB).2
      exact Set.ncard_le_ncard (hsub B hB) (hg.finite (hB.isCell hrs))
    · exact Set.ncard_lt_ncard hssub (hg.finite hAc)
  obtain ⟨g', hg', hoff', hW', hempty⟩ := ih _ hlt g₁ hg₁ hgs₁ hW₁'
    (fun B hB z hz => hcore B hB z (hsub B hB hz)) rfl
  refine ⟨g', hg', fun p hp hpB => ?_, hW', fun B hB h0 => hempty B hB (hnum B hB h0)⟩
  rw [hoff' p hp hpB, hoff p hp fun i => hpB _ (hA.1 i)]

/-! ### The change near `H` -/

/-- **Lemma B.7 of arXiv:2612.30206** from the disjunction theorem in a convex open set, with the
clause that the new map agrees with `f` on `L`. -/
theorem exists_isHalfSpaceMap_eqOn_of_disjunctionIn (hr : 2 ≤ r) (he : 1 ≤ e)
    (hrs : r * s = (r - 1) * (e + 1)) (hD : DisjunctionInStmt r s (e + 1))
    {f : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ} (hf : IsHalfSpaceMap r s (skelCard N (s + 1)) f)
    (hfgp : IsGP (skelCard N (s + 1)) (fun _ : Fin r => s) f) :
    ∃ f' : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ,
      IsHalfSpaceMap r s (skelCard N (s + 1)) f' ∧ Set.EqOn f' f (skelCard N s).space ∧
      ∀ A : Fin r → Finset (Fin (N + 1)), IsTuple (s + 1) A → interNum f A = 0 →
        interPts f' A = ∅ := by
  have hse : s ≤ e + 1 := by
    refine Nat.le_of_mul_le_mul_left (c := r) ?_ (by omega)
    rw [hrs]
    exact Nat.mul_le_mul_right _ (Nat.sub_le r 1)
  set K := skelCard N (s + 1) with hK
  obtain ⟨κ, hκ, η₁, hη₁, hclose⟩ := exists_core_of_close hrs hfgp
  obtain ⟨δ₁, hδ₁, hheight⟩ := exists_le_height hf hκ
  obtain ⟨η₂, hη₂, hnum⟩ := exists_interNum_eq_of_close hr (by omega) (fun _ => hse)
    (by simpa using hrs) hfgp
  obtain ⟨δ, hδ, hδ4⟩ : ∃ δ > 0, 4 * δ = δ₁ := ⟨δ₁ / 4, by positivity, by ring⟩
  set ε := min (min (η₁ / 2) η₂) δ with hε
  have hεpos : 0 < ε := lt_min (lt_min (half_pos hη₁) hη₂) hδ
  have hε₁ : ε + ε ≤ η₁ := by
    have : ε ≤ η₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hε₂ : ε ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hεδ : ε ≤ δ := min_le_right _ _
  -- the approximation
  obtain ⟨g, hg, hgs, hgf⟩ := exists_isGP_isStrongGP_approx r (e + 1) (fun _ => s) hr (fun _ => hse)
    N K f hf.continuousOn ε hεpos
  have hcoord : ∀ {u v : Fin (e + 1) → ℝ} {c : ℝ}, ‖u - v‖ < c →
      |u (Fin.last e) - v (Fin.last e)| < c := fun {u v c} h =>
    (norm_le_pi_norm (u - v) (Fin.last e)).trans_lt h
  have hfaceK : ∀ {B : Finset (Fin (N + 1))}, #B = s + 1 → ∀ {p}, p ∈ TopComb.face B →
      p ∈ K.space := fun {B} hB {p} hp =>
    face_subset_space (mem_faces_skelCard.2 ⟨card_pos.1 (by omega), hB.le⟩) hp
  -- the removal of the pairs above `H`
  let W : Set (Fin (e + 1) → ℝ) := {y | 2 * δ < y (Fin.last e)}
  have hW : IsOpen W := isOpen_lt continuous_const (continuous_apply _)
  have hWc : Convex ℝ W := by
    intro y hy z hz a b ha hb hab
    exact convex_Ioi (2 * δ) hy hz ha hb hab
  have happrox : ∀ {h : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ} {p q : Fin (N + 1) → ℝ},
      ‖h p - f p‖ < ε → ‖h q - f q‖ < ε → h p = h q → ‖f p - f q‖ < η₁ := by
    intro h p q hp hq hpq
    calc ‖f p - f q‖ = ‖(h q - f q) - (h p - f p)‖ := by rw [hpq]; congr 1; abel
      _ ≤ ‖h q - f q‖ + ‖h p - f p‖ := norm_sub_le _ _
      _ < ε + ε := add_lt_add hq hp
      _ ≤ η₁ := hε₁
  obtain ⟨g', hg', hoff, hgW', hempty⟩ := exists_forall_interPts_eq_empty hrs hD hκ hW hWc g hg hgs
    (by
      rintro B hB _ ⟨p, hp, rfl⟩
      have h1 := hheight B hB p hp
      have h2 := abs_lt.1 (hcoord (hgf p (hfaceK hB (core_subset_face hp))))
      change 2 * δ < g p (Fin.last e)
      linarith [h2.1])
    fun A hA x hx => hclose A hA x hx.1 fun i j =>
      happrox (h := g) (hgf _ (hfaceK (hA.1 i) (hx.1 i))) (hgf _ (hfaceK (hA.1 j) (hx.1 j)))
        (hx.2 i j)
  -- the new map
  let χ : (Fin (N + 1) → ℝ) → ℝ := fun p => min 1 (f p (Fin.last e) / δ)
  let F : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ := fun p =>
    f p + χ p • (g p - f p) + (g' p - g p)
  have hf0 : ∀ p ∈ K.space, 0 ≤ f p (Fin.last e) := fun p hp => by
    rcases le_or_gt #(supp p) s with h | h
    · exact (hf.height_eq_zero p hp h).ge
    · exact (hf.height_pos p hp h).le
  have hχ0 : ∀ p ∈ K.space, 0 ≤ χ p := fun p hp =>
    le_min zero_le_one (div_nonneg (hf0 p hp) hδ.le)
  have hχ1 : ∀ p, χ p ≤ 1 := fun p => min_le_left _ _
  have hχδ : ∀ p, χ p * δ ≤ f p (Fin.last e) := fun p =>
    (le_div_iff₀ hδ).1 (min_le_right _ _)
  -- at height `δ` the new map is `g'`
  have hF1 : ∀ p, δ ≤ f p (Fin.last e) → F p = g' p := fun p hp => by
    have : χ p = 1 := min_eq_left ((one_le_div hδ).2 hp)
    simp only [F, this, one_smul]
    abel
  have hFcore : ∀ B : Finset (Fin (N + 1)), #B = s + 1 → ∀ p ∈ core κ B,
      δ ≤ f p (Fin.last e) ∧ 2 * δ < F p (Fin.last e) := fun B hB p hp => by
    have h1 : δ ≤ f p (Fin.last e) := by linarith [hheight B hB p hp]
    refine ⟨h1, ?_⟩
    rw [hF1 p h1]
    exact hgW' B hB ⟨p, hp, rfl⟩
  -- outside the cores the new map is close to `f`
  have hFoff : ∀ p ∈ K.space, (∀ B, #B = s + 1 → p ∉ core κ B) → F p = f p + χ p • (g p - f p) :=
    fun p hp hpB => by simp only [F, hoff p hp hpB, sub_self, add_zero]
  have hFclose : ∀ p ∈ K.space, (∀ B, #B = s + 1 → p ∉ core κ B) → ‖F p - f p‖ < ε :=
    fun p hp hpB => by
      rw [hFoff p hp hpB, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hχ0 p hp)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ1 p)).trans_lt (hgf p hp)
  have hFL : ∀ p ∈ K.space, #(supp p) ≤ s → F p = f p := fun p hp hps => by
    have h0 : χ p = 0 := by simp [χ, hf.height_eq_zero p hp hps]
    rw [hFoff p hp fun B hB hpB => by rw [hpB.1.2] at hps; omega, h0, zero_smul, add_zero]
  have hFL' : Set.EqOn F f (skelCard N s).space := fun p hp =>
    have h := mem_space_skelCard.1 hp
    hFL p (mem_space_skelCard.2 ⟨h.1, h.2.trans (Nat.le_succ s)⟩) h.2
  refine ⟨F, ⟨?_, fun p hp hps => ?_, fun p hp hps => ?_, fun τ hτ hd => ?_⟩, hFL',
    fun A hA h0 => ?_⟩
  · have hc : ContinuousOn χ K.space := continuous_min.comp_continuousOn
      (continuousOn_const.prodMk
        (((continuous_apply _).comp_continuousOn hf.continuousOn).div_const δ))
    exact (hf.continuousOn.add (hc.smul (hg.2.1.sub hf.continuousOn))).add (hg'.2.1.sub hg.2.1)
  · rw [hFL p hp hps, hf.height_eq_zero p hp hps]
  · by_cases hpB : ∃ B, #B = s + 1 ∧ p ∈ core κ B
    · obtain ⟨B, hB, hpB⟩ := hpB
      linarith [(hFcore B hB p hpB).2]
    · push Not at hpB
      have h1 := hf.height_pos p hp hps
      have h2 := (abs_lt.1 ((hcoord (hgf p hp)).trans_le hεδ)).1
      have h3 : 0 < χ p := lt_min one_pos (div_pos h1 hδ)
      have h4 := hχδ p
      rw [hFoff p hp hpB]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      nlinarith [mul_pos h3 (neg_lt_iff_pos_add.1 h2)]
  · rw [← hf.interPts_eq_empty τ hτ hd]
    have hτF : ∀ i, ∀ p ∈ TopComb.face (τ i), F p = f p := fun i p hp =>
      hFL' (mem_space_skelCard.2 ⟨hp.1, (card_le_card hp.2).trans (hτ i)⟩)
    ext x
    refine and_congr_right fun hx => forall₂_congr fun i j => ?_
    rw [hτF i _ (hx i), hτF j _ (hx j)]
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hx, hxF⟩
    have hxK : ∀ i, x i ∈ K.space := fun i => hfaceK (hA.1 i) (hx i)
    by_cases hcase : ∃ i, ∃ B, #B = s + 1 ∧ x i ∈ core κ B
    · -- one point in a core: all points are above height `δ`, where the new map is `g'`
      obtain ⟨i, B, hB, hiB⟩ := hcase
      have hup : ∀ j, δ ≤ f (x j) (Fin.last e) := fun j => by
        by_cases hj : ∃ B, #B = s + 1 ∧ x j ∈ core κ B
        · obtain ⟨B', hB', hjB⟩ := hj
          exact (hFcore B' hB' _ hjB).1
        · push Not at hj
          have h1 := (hFcore B hB _ hiB).2
          rw [hxF i j] at h1
          have h2 := (abs_lt.1 ((hcoord (hFclose _ (hxK j) hj)).trans_le hεδ)).2
          linarith
      have hmem : x ∈ interPts g' A := ⟨hx, fun j l => by
        rw [← hF1 _ (hup j), ← hF1 _ (hup l)]
        exact hxF j l⟩
      have hgA := hnum g hg (fun p hp => (hgf p hp).trans_le hε₂) A (hA.isCell hrs)
      rw [hempty A hA (hgA.trans h0)] at hmem
      exact hmem
    · -- no point in a core: they are approximate `r`-fold points of `f`
      push Not at hcase
      exact hcase ⟨0, by omega⟩ _ (hA.1 _) (hclose A hA x hx (fun i j =>
        happrox (h := F) (hFclose _ (hxK i) (hcase i)) (hFclose _ (hxK j) (hcase j)) (hxF i j)) _)

/-- `CancelStmt` from the disjunction theorem in a convex open set. -/
theorem cancelStmt_of_disjunctionIn (hr : 2 ≤ r) (he : 1 ≤ e) (hrs : r * s = (r - 1) * (e + 1))
    (hD : DisjunctionInStmt r s (e + 1)) : CancelStmt r s e := fun _ _ hf hfgp =>
  have ⟨f', h, _, h'⟩ := exists_isHalfSpaceMap_eqOn_of_disjunctionIn hr he hrs hD hf hfgp
  ⟨f', h, h'⟩

/-- **Lemma B.7 of arXiv:2612.30206**, the statement `CancelStmt`, for `d = r k = e + 1`,
`s = (r - 1) k` with `r ≥ 2` and `k ≥ 3`. -/
theorem cancelStmt {k : ℕ} (hr : 2 ≤ r) (hk : 3 ≤ k) (he : r * k = e + 1) :
    CancelStmt r ((r - 1) * k) e := by
  refine cancelStmt_of_disjunctionIn hr (by nlinarith) ?_ (disjunctionInStmt hr hk he)
  rw [← he]
  ring

end TopComb.TolerantTverberg.Dimension
