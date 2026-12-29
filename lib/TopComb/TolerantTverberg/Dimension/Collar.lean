module

public import TopComb.TolerantTverberg.Dimension.CollarGeom

/-!
# The collar: a homotopy inserted below a half-space map

Let `f₀` be a half-space map on the `s`-skeleton with restriction `f : L → H`, and `G` a homotopy of
maps `L → H` from `f` to `g`. On an `s`-face `A` the map `collarFace s f₀ G A` is, in terms of the
depth `μ` and the radial projection `y` of a point `x`,

* for `μ ≥ 1/2` the map `f₀` after the homothety `x ↦ 2 x - bary A`, raised by `1/2`,
* for `μ ≤ 1/2` the point at height `μ` over `G t y'` with `t = max (0, 1 - 4 μ)`, where `y'` is `y`
  moved towards the barycenter of its face (`push`), so that `x ↦ y'` is affine near the points over
  the barycenters.

These maps fit together to `collarMap s f₀ G` on the `s`-skeleton.

* `CollarInput.isHalfSpaceMap`: the result is a half-space map.
* `CollarInput.interPts_collarMap`: its `r`-fold points on a balanced tuple `A` are the images of
  those of `f₀` and of the crossings of `G` on the facets `A_i ∖ {w_i}`.
-/

@[expose] public section

noncomputable section

open Finset TopComb Topology

namespace TopComb.TolerantTverberg.Dimension

variable {r N e s : ℕ}

/-! ### Definition -/

/-- The time that belongs to the depth `μ`. -/
def collarTime (μ : ℝ) : ℝ := max 0 (1 - 4 * μ)

/-- The amount of the push that belongs to the depth `μ`. -/
def collarPush (μ : ℝ) : ℝ := min μ (1 / 2 - μ)

/-- The new map on the `s`-face `A`. -/
def collarFace (s : ℕ) (f₀ : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ)
    (G : ℝ → (Fin (N + 1) → ℝ) → Fin e → ℝ) (A : Finset (Fin (N + 1))) (x : Fin (N + 1) → ℝ) :
    Fin (e + 1) → ℝ :=
  if depth A x ≤ 1 / 2 then
    lift (G (collarTime (depth A x)) (push s (collarPush (depth A x)) (radial A x))) (depth A x)
  else f₀ ((2 : ℝ) • x - bary A) + lift 0 (1 / 2)

/-- The new map on the `s`-skeleton. -/
def collarMap (s : ℕ) (f₀ : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ)
    (G : ℝ → (Fin (N + 1) → ℝ) → Fin e → ℝ) (x : Fin (N + 1) → ℝ) : Fin (e + 1) → ℝ :=
  if #(supp x) = s + 1 then collarFace s f₀ G (supp x) x else lift (G 1 x) 0

/-- The hypotheses of `CollarStmt`. -/
structure CollarInput (r s : ℕ) (f₀ : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ)
    (f g : (Fin (N + 1) → ℝ) → Fin e → ℝ) (G : ℝ → (Fin (N + 1) → ℝ) → Fin e → ℝ) : Prop where
  half : IsHalfSpaceMap r s (skelCard N (s + 1)) f₀
  gp : IsGPCont (skelCard N (s + 1)) (fun _ : Fin r => s) f₀
  restr : ∀ p ∈ (skelCard N s).space, f₀ p = lift (f p) 0
  gp_f : IsGP (skelCard N s) (ddH r s) f
  gp_g : IsGP (skelCard N s) (ddH r s) g
  hom : IsCrossingHomotopy r s f g G

/-! ### Elementary properties -/

theorem lift_add (y y' : Fin e → ℝ) (t t' : ℝ) :
    lift y t + lift y' t' = lift (y + y') (t + t') := by
  funext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · rw [Pi.add_apply, lift_last, lift_last, lift_last]
  · rw [Pi.add_apply, lift_castSucc, lift_castSucc, lift_castSucc, Pi.add_apply]

theorem continuousOn_lift {X : Type*} [TopologicalSpace X] {S : Set X} {y : X → Fin e → ℝ}
    {t : X → ℝ} (hy : ContinuousOn y S) (ht : ContinuousOn t S) :
    ContinuousOn (fun x => lift (y x) (t x)) S := by
  refine continuousOn_pi.2 fun k => ?_
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simpa only [lift_last] using ht
  · simp only [lift_castSucc]
    exact (continuous_apply k).comp_continuousOn hy

theorem collarTime_mem {μ : ℝ} (h : 0 ≤ μ) : collarTime μ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩

theorem collarPush_nonneg {μ : ℝ} (h : 0 ≤ μ) (h' : μ ≤ 1 / 2) : 0 ≤ collarPush μ :=
  le_min h (sub_nonneg.2 h')

theorem collarPush_lt_one {μ : ℝ} (h' : μ ≤ 1 / 2) : collarPush μ < 1 :=
  (min_le_left _ _).trans_lt (by linarith)

theorem mem_space_of_mem_face {m : ℕ} {σ : Finset (Fin (N + 1))} (hσ : #σ ≤ m)
    {x : Fin (N + 1) → ℝ} (hx : x ∈ TopComb.face σ) : x ∈ (skelCard N m).space :=
  mem_space_skelCard.2 ⟨hx.1, (card_le_card hx.2).trans hσ⟩

/-- A half-space map has no `r`-fold points on the cells of dimension less than `r s`. -/
theorem IsHalfSpaceMap.interPts_eq_empty_of_prodDim_lt {K : Cx N} {dd : Fin r → ℕ}
    {f : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ} (hf : IsHalfSpaceMap r s K f)
    {σ : Fin r → Finset (Fin (N + 1))} (hσ : IsPiCell K dd σ) (h : prodDim σ < r * s) :
    interPts f σ = ∅ := by
  by_contra hne
  have h1 := hf.lt_card hσ.1 (fun i j hij => hσ.2.1 i j hij) (Set.nonempty_iff_ne_empty.2 hne)
  have h2 : ∑ _i : Fin r, s ≤ ∑ i, dims σ i := sum_le_sum fun i _ => by
    have := h1 i
    simp only [dims]
    omega
  have h3 : r * s ≤ prodDim σ := by simpa [prodDim] using h2
  omega

section Face

variable {f₀ : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ} {f g : (Fin (N + 1) → ℝ) → Fin e → ℝ}
  {G : ℝ → (Fin (N + 1) → ℝ) → Fin e → ℝ} {A : Finset (Fin (N + 1))} {x : Fin (N + 1) → ℝ}

theorem collarFace_of_le (h : depth A x ≤ 1 / 2) : collarFace s f₀ G A x =
    lift (G (collarTime (depth A x)) (push s (collarPush (depth A x)) (radial A x)))
      (depth A x) := ite_eq_left h

/-- The pushed radial projection lies in the facet opposite to a vertex with least coordinate. -/
theorem push_radial_mem_face (hx : x ∈ TopComb.face A) (h : depth A x ≤ 1 / 2)
    {w : Fin (N + 1)} (hw : w ∈ A) (hmin : ∀ v ∈ A, x w ≤ x v) :
    push s (collarPush (depth A x)) (radial A x) ∈ TopComb.face (A.erase w) := by
  have h1 := radial_mem_face hx (by linarith) hw hmin
  have h2 := push_mem_face (s := s) h1.1 (collarPush_nonneg (depth_nonneg hx) h)
    (collarPush_lt_one h).le
  exact ⟨h2.1, h2.2.trans h1.2⟩

theorem push_radial_mem_space (hA : #A = s + 1) (hx : x ∈ TopComb.face A)
    (h : depth A x ≤ 1 / 2) :
    push s (collarPush (depth A x)) (radial A x) ∈ (skelCard N s).space := by
  obtain ⟨w, hw, hmin⟩ := exists_min (nonempty_of_mem_face hx) x
  exact mem_space_of_mem_face (by rw [card_erase_of_mem hw, hA, Nat.add_sub_cancel])
    (push_radial_mem_face hx h hw hmin)

/-- Both formulas agree at depth `1/2`. -/
theorem CollarInput.collarFace_of_ge (H : CollarInput r s f₀ f g G) (hA : #A = s + 1)
    (hx : x ∈ TopComb.face A) (h : 1 / 2 ≤ depth A x) :
    collarFace s f₀ G A x = f₀ ((2 : ℝ) • x - bary A) + lift 0 (1 / 2) := by
  rcases h.eq_or_lt with h | h
  · have hy : radial A x = (2 : ℝ) • x - bary A := by
      rw [radial, ← h, smul_sub, smul_smul]
      norm_num
    have hp0 : collarPush (depth A x) = 0 := by rw [← h]; norm_num [collarPush]
    have ht0 : collarTime (depth A x) = 0 := by rw [← h]; norm_num [collarTime]
    have hmem := push_radial_mem_space (s := s) hA hx h.ge
    rw [collarFace_of_le h.ge, hp0, ht0, push_zero, hy, ← h]
    rw [hp0, push_zero, hy] at hmem
    rw [H.restr _ hmem, lift_add, add_zero, zero_add, H.hom.isHomotopyOn.2.1 hmem]
  · exact ite_eq_right (not_le.2 h)

/-- On the boundary of `A` the new map is `g`. -/
theorem collarFace_of_card_lt (hx : x ∈ TopComb.face A) (h : #(supp x) < #A) :
    collarFace s f₀ G A x = lift (G 1 x) 0 := by
  have h0 := depth_eq_zero hx h
  have hp0 : collarPush 0 = 0 := by norm_num [collarPush]
  have ht0 : collarTime 0 = 1 := by norm_num [collarTime]
  rw [collarFace_of_le (by rw [h0]; norm_num), h0, hp0, ht0, push_zero, radial_eq_self h0]

/-- On an `s`-face the new map is `collarFace`. -/
theorem collarMap_eq (hA : #A = s + 1) (hx : x ∈ TopComb.face A) :
    collarMap s f₀ G x = collarFace s f₀ G A x := by
  rw [collarMap]
  split_ifs with h
  · rw [eq_of_subset_of_card_le hx.2 (by rw [hA, h])]
  · refine (collarFace_of_card_lt hx ?_).symm
    have := card_le_card hx.2
    omega

theorem CollarInput.collarMap_of_card_le (H : CollarInput r s f₀ f g G)
    (hx : x ∈ (skelCard N s).space) : collarMap s f₀ G x = lift (g x) 0 := by
  have := (mem_space_skelCard.1 hx).2
  rw [collarMap, ite_eq_right (by omega), H.hom.isHomotopyOn.2.2 hx]

theorem CollarInput.height_nonneg (H : CollarInput r s f₀ f g G)
    (hx : x ∈ (skelCard N (s + 1)).space) : 0 ≤ f₀ x (Fin.last e) := by
  rcases le_or_gt #(supp x) s with h | h
  · exact (H.half.height_eq_zero x hx h).ge
  · exact (H.half.height_pos x hx h).le

/-- The heights of the new map. -/
theorem CollarInput.collarFace_last (H : CollarInput r s f₀ f g G) (hA : #A = s + 1)
    (hx : x ∈ TopComb.face A) : (depth A x ≤ 1 / 2 ∧
      collarFace s f₀ G A x (Fin.last e) = depth A x) ∨
      (1 / 2 < depth A x ∧ 1 / 2 ≤ collarFace s f₀ G A x (Fin.last e)) := by
  rcases le_or_gt (depth A x) (1 / 2) with h | h
  · exact Or.inl ⟨h, by rw [collarFace_of_le h, lift_last]⟩
  · refine Or.inr ⟨h, ?_⟩
    rw [H.collarFace_of_ge hA hx h.le, Pi.add_apply, lift_last]
    have := H.height_nonneg (mem_space_of_mem_face hA.le (expand_mem_face hx h.le))
    linarith

theorem CollarInput.continuousOn_collarFace (H : CollarInput r s f₀ f g G) (hs : 2 ≤ s)
    (hA : #A = s + 1) : ContinuousOn (collarFace s f₀ G A) (TopComb.face A) := by
  have hc := continuous_depth A
  have hcl := TopComb.isClosed_face A
  have hcov : TopComb.face A = (TopComb.face A ∩ {x | depth A x ≤ 1 / 2}) ∪
      (TopComb.face A ∩ {x | 1 / 2 ≤ depth A x}) := by
    rw [← Set.inter_union_distrib_left]
    refine (Set.inter_eq_left.2 fun x _ => ?_).symm
    exact le_total (depth A x) (1 / 2)
  rw [hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (hcl.inter (isClosed_le hc continuous_const))
    (hcl.inter (isClosed_le continuous_const hc))
  · refine ContinuousOn.congr ?_ fun x hx => collarFace_of_le hx.2
    refine continuousOn_lift ?_ hc.continuousOn
    have hrad : ContinuousOn (radial A) (TopComb.face A ∩ {x | depth A x ≤ 1 / 2}) :=
      continuousOn_radial.mono fun x hx h => by
        have h2 : depth A x ≤ 1 / 2 := hx.2
        rw [h] at h2
        norm_num at h2
    have hpush : ContinuousOn (fun x => push s (collarPush (depth A x)) (radial A x))
        (TopComb.face A ∩ {x | depth A x ≤ 1 / 2}) := by
      refine (continuousOn_push hs).comp (f := fun x => (collarPush (depth A x), radial A x))
        (ContinuousOn.prodMk ?_ hrad) fun x hx => ⟨Set.mem_univ _, ?_⟩
      · exact (hc.min (continuous_const.sub hc)).continuousOn
      · obtain ⟨w, hw, hmin⟩ := exists_min (nonempty_of_mem_face hx.1) x
        have h2 : depth A x ≤ 1 / 2 := hx.2
        exact mem_space_of_mem_face (by rw [card_erase_of_mem hw, hA, Nat.add_sub_cancel])
          (radial_mem_face hx.1 (by linarith) hw hmin)
    refine H.hom.isHomotopyOn.1.comp (f := fun x => (collarTime (depth A x),
      push s (collarPush (depth A x)) (radial A x))) (ContinuousOn.prodMk ?_ hpush)
      fun x hx => ⟨collarTime_mem (depth_nonneg hx.1), push_radial_mem_space hA hx.1 hx.2⟩
    exact (continuous_const.max (continuous_const.sub (continuous_const.mul hc))).continuousOn
  · refine ContinuousOn.congr ?_ fun x hx => H.collarFace_of_ge hA hx.1 hx.2
    refine ContinuousOn.add ?_ continuousOn_const
    have hc2 : Continuous fun x : Fin (N + 1) → ℝ => (2 : ℝ) • x - bary A :=
      (continuous_id.const_smul (2 : ℝ)).sub continuous_const
    refine H.half.continuousOn.comp (f := fun x => (2 : ℝ) • x - bary A) hc2.continuousOn
      fun x hx => mem_space_of_mem_face hA.le (expand_mem_face hx.1 hx.2)

theorem CollarInput.continuousOn_collarMap (H : CollarInput r s f₀ f g G) (hs : 2 ≤ s) :
    ContinuousOn (collarMap s f₀ G) (skelCard N (s + 1)).space := by
  rw [Cx.space_eq_biUnion, Set.biUnion_eq_iUnion]
  refine (locallyFinite_of_finite _).continuousOn_iUnion
    (fun σ => TopComb.isClosed_face _) fun σ => ?_
  obtain ⟨σ, hσne, hσ⟩ := σ
  change ContinuousOn _ (TopComb.face σ)
  rcases hσ.lt_or_eq with h | h
  · refine ContinuousOn.congr (f := fun x => lift (g x) 0) ?_ fun x hx =>
      H.collarMap_of_card_le (mem_space_of_mem_face (by omega) hx)
    exact continuousOn_lift (H.gp_g.continuousOn.mono fun x hx =>
      mem_space_of_mem_face (by omega) hx) continuousOn_const
  · exact (H.continuousOn_collarFace hs h).congr fun x hx => collarMap_eq h hx

/-- The new map is a half-space map. -/
theorem CollarInput.isHalfSpaceMap (H : CollarInput r s f₀ f g G) (hr : 1 ≤ r) (hs : 2 ≤ s)
    (hrs : r * s = (r - 1) * (e + 1)) :
    IsHalfSpaceMap r s (skelCard N (s + 1)) (collarMap s f₀ G) where
  continuousOn := H.continuousOn_collarMap hs
  height_eq_zero p hp h := by
    rw [H.collarMap_of_card_le (mem_space_skelCard.2 ⟨(mem_space_skelCard.1 hp).1, h⟩), lift_last]
  height_pos p hp h := by
    obtain ⟨hpS, hpc⟩ := mem_space_skelCard.1 hp
    have hc : #(supp p) = s + 1 := by omega
    have hpA := mem_face_supp hpS
    rw [collarMap_eq hc hpA]
    rcases H.collarFace_last hc hpA with ⟨-, h1⟩ | ⟨-, h1⟩
    · rw [h1]
      exact depth_pos ⟨hpS, rfl⟩
    · linarith
  interPts_eq_empty τ hτ hd := by
    rw [← interPts_eq_empty_of_isGP hr (by omega) hrs H.gp_g hτ hd]
    ext x
    refine and_congr_right fun hx => forall₂_congr fun i j => ?_
    rw [H.collarMap_of_card_le (mem_space_of_mem_face (hτ i) (hx i)),
      H.collarMap_of_card_le (mem_space_of_mem_face (hτ j) (hx j))]
    exact ⟨lift_left_injective, fun h => by rw [h]⟩

end Face

/-! ### The `r`-fold points -/

section Points

variable {f₀ : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ} {f g : (Fin (N + 1) → ℝ) → Fin e → ℝ}
  {G : ℝ → (Fin (N + 1) → ℝ) → Fin e → ℝ} {A : Fin r → Finset (Fin (N + 1))}
  {w : Fin r → Fin (N + 1)}

/-- The tuple of the new map that belongs to a tuple of `f₀`. -/
def innerPt (A : Fin r → Finset (Fin (N + 1))) (x : Fin r → Fin (N + 1) → ℝ) :
    Fin r → Fin (N + 1) → ℝ := fun i => (2⁻¹ : ℝ) • (x i + bary (A i))

/-- The tuple of the new map that belongs to a crossing of `G` at the time `t`; its depth is
`(1 - t) / 4`. -/
def outerPt (A : Fin r → Finset (Fin (N + 1))) (p : ℝ × (Fin r → Fin (N + 1) → ℝ)) :
    Fin r → Fin (N + 1) → ℝ :=
  fun i => ((1 - p.1) / 4) • bary (A i) + (1 - (1 - p.1) / 4) • p.2 i

theorem isTuple_facets (hA : IsTuple (s + 1) A) (hw : ∀ i, w i ∈ A i) : IsTuple s (facets A w) :=
  ⟨fun i => by rw [facets, card_erase_of_mem (hw i), hA.1 i, Nat.add_sub_cancel],
    fun i j hij => (hA.2 hij).mono (erase_subset _ _) (erase_subset _ _)⟩

/-- An `r`-fold point of `f₀` gives one of the new map. -/
theorem CollarInput.innerPt_mem (H : CollarInput r s f₀ f g G) (hA : IsTuple (s + 1) A)
    {x : Fin r → Fin (N + 1) → ℝ} (hx : x ∈ interPts f₀ A) :
    innerPt A x ∈ interPts (collarMap s f₀ G) A ∧ ∀ i, 1 / 2 < depth (A i) (innerPt A x i) := by
  have hd : ∀ i, 1 / 2 < depth (A i) (innerPt A x i) := fun i => by
    have := depth_pos (mem_openFace_of_mem_interPts H.half hA hx i)
    rw [innerPt, depth_shrink (hx.1 i)]
    linarith
  have hm : ∀ i, innerPt A x i ∈ TopComb.face (A i) := fun i => shrink_mem_face (hx.1 i)
  have he : ∀ i, collarMap s f₀ G (innerPt A x i) = f₀ (x i) + lift 0 (1 / 2) := fun i => by
    rw [collarMap_eq (hA.1 i) (hm i), H.collarFace_of_ge (hA.1 i) (hm i) (hd i).le]
    congr 2
    rw [innerPt, smul_smul]
    norm_num
  exact ⟨⟨hm, fun i j => by rw [he, he, hx.2 i j]⟩, hd⟩

/-- The value of the new map at the points over the barycenters of the facets. -/
theorem collarFace_outer {A : Finset (Fin (N + 1))} {w : Fin (N + 1)} (hw : w ∈ A)
    (hne : (A.erase w).Nonempty) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    collarFace s f₀ G A (((1 - t) / 4) • bary A + (1 - (1 - t) / 4) • bary (A.erase w)) =
      lift (G t (bary (A.erase w))) ((1 - t) / 4) := by
  obtain ⟨h0, h1⟩ := ht
  have hz := bary_mem_face hne
  have hd := depth_combination (μ := (1 - t) / 4) hw hz (by linarith)
  rw [collarFace_of_le (by rw [hd]; linarith), radial_combination hw hz (by linarith), hd,
    push_bary]
  congr 2
  rw [collarTime, max_eq_right (by linarith)]
  ring

theorem IsCrossingHomotopy.eq_bary (hG : IsCrossingHomotopy r s f g G)
    {U : Fin r → Finset (Fin (N + 1))} (hU : IsTuple s U)
    {p : ℝ × (Fin r → Fin (N + 1) → ℝ)} (hp : p ∈ homInterPts G U) (i : Fin r) :
    p.2 i = bary (U i) := congrFun (hG.crossing U hU p hp).1 i

/-- A crossing of `G` on facets of the `A_i` gives an `r`-fold point of the new map. -/
theorem CollarInput.outerPt_mem (H : CollarInput r s f₀ f g G) (hs : 1 ≤ s)
    (hA : IsTuple (s + 1) A) (hw : ∀ i, w i ∈ A i) {p : ℝ × (Fin r → Fin (N + 1) → ℝ)}
    (hp : p ∈ homInterPts G (facets A w)) :
    outerPt A p ∈ interPts (collarMap s f₀ G) A ∧
      ∀ i, depth (A i) (outerPt A p i) = (1 - p.1) / 4 := by
  have hU := isTuple_facets hA hw
  have hne : ∀ i, (facets A w i).Nonempty := fun i => card_pos.1 (by rw [hU.1 i]; omega)
  have ht := (H.hom.crossing _ hU p hp).2.1
  have hb := H.hom.eq_bary hU hp
  have hz : ∀ i, p.2 i ∈ TopComb.face ((A i).erase (w i)) := hp.2.1
  have hm : ∀ i, outerPt A p i ∈ TopComb.face (A i) := fun i =>
    combination_mem_face (hw i) (hz i) (by linarith [ht.2]) (by linarith [ht.1])
  have he : ∀ i, collarMap s f₀ G (outerPt A p i) = lift (G p.1 (p.2 i)) ((1 - p.1) / 4) :=
    fun i => by
      rw [collarMap_eq (hA.1 i) (hm i), outerPt, hb i]
      exact collarFace_outer (hw i) (hne i) ht
  exact ⟨⟨hm, fun i j => by rw [he, he, hp.2.2 i j]⟩,
    fun i => depth_combination (hw i) (hz i) (by linarith [ht.1])⟩

/-- Every `r`-fold point of the new map is of one of the two kinds. -/
theorem CollarInput.exists_of_mem (H : CollarInput r s f₀ f g G)
    (hA : IsTuple (s + 1) A) {x : Fin r → Fin (N + 1) → ℝ}
    (hx : x ∈ interPts (collarMap s f₀ G) A) :
    (∃ y ∈ interPts f₀ A, innerPt A y = x) ∨
      ∃ w, (∀ i, w i ∈ A i) ∧ ∃ p ∈ homInterPts G (facets A w), outerPt A p = x := by
  have hxf : ∀ i j, collarFace s f₀ G (A i) (x i) = collarFace s f₀ G (A j) (x j) := fun i j => by
    rw [← collarMap_eq (hA.1 i) (hx.1 i), ← collarMap_eq (hA.1 j) (hx.1 j), hx.2 i j]
  have hh := fun i => H.collarFace_last (hA.1 i) (hx.1 i)
  by_cases hlow : ∃ i, depth (A i) (x i) < 1 / 2
  · -- all points have the same depth `μ < 1/2`
    right
    obtain ⟨i₀, hi₀⟩ := hlow
    set μ := depth (A i₀) (x i₀) with hμ
    have hd : ∀ i, depth (A i) (x i) = μ := fun i => by
      have h1 := congrFun (hxf i i₀) (Fin.last e)
      rcases hh i₀ with ⟨-, h2⟩ | ⟨h2, -⟩
      · rcases hh i with ⟨-, h3⟩ | ⟨-, h3⟩
        · rw [← h3, h1, h2]
        · rw [h1, h2] at h3
          linarith
      · linarith
    have hle : ∀ i, depth (A i) (x i) ≤ 1 / 2 := fun i => by rw [hd]; exact hi₀.le
    have hμ0 : 0 ≤ μ := depth_nonneg (hx.1 i₀)
    choose w hw hmin using fun i => exists_min (nonempty_of_mem_face (hx.1 i)) (x i)
    have hU := isTuple_facets hA hw
    set z : Fin r → Fin (N + 1) → ℝ := fun i => push s (collarPush μ) (radial (A i) (x i)) with hz
    have hzm : ∀ i, z i ∈ TopComb.face (facets A w i) := fun i => by
      have := push_radial_mem_face (s := s) (hx.1 i) (hle i) (hw i) (hmin i)
      rwa [hd] at this
    have hp : (collarTime μ, z) ∈ homInterPts G (facets A w) := by
      refine ⟨collarTime_mem hμ0, hzm, fun i j => ?_⟩
      have h1 := hxf i j
      rw [collarFace_of_le (hle i), collarFace_of_le (hle j), hd, hd] at h1
      exact lift_left_injective h1
    have ht := (H.hom.crossing _ hU _ hp).2.1
    have hμ1 : 0 < 1 - 4 * μ := by
      have h1 : 0 < max 0 (1 - 4 * μ) := ht.1
      simpa using h1
    have htime : collarTime μ = 1 - 4 * μ := max_eq_right hμ1.le
    have hy : ∀ i, radial (A i) (x i) = bary (facets A w i) := fun i => by
      have h1 := radial_mem_face (hx.1 i) (by linarith [hle i]) (hw i) (hmin i)
      refine eq_bary_of_push_eq h1.1 ((card_le_card h1.2).trans (hU.1 i).le) (hU.1 i)
        (collarPush_nonneg hμ0 hi₀.le) (collarPush_lt_one hi₀.le) (H.hom.eq_bary hU hp i)
    refine ⟨w, hw, _, hp, funext fun i => ?_⟩
    have h4 : (1 - (1 - 4 * μ)) / 4 = μ := by ring
    have h5 := eq_add_radial (x := x i) (A := A i) (by rw [hd]; linarith)
    rw [hd] at h5
    have h6 : z i = radial (A i) (x i) := (H.hom.eq_bary hU hp i).trans (hy i).symm
    change ((1 - collarTime μ) / 4) • bary (A i) + (1 - (1 - collarTime μ) / 4) • z i = x i
    rw [h6, htime, h4]
    exact h5.symm
  · left
    push Not at hlow
    have hm := fun i => expand_mem_face (hx.1 i) (hlow i)
    refine ⟨fun i => (2 : ℝ) • x i - bary (A i), ⟨hm, fun i j => ?_⟩, funext fun i => ?_⟩
    · have h1 := hxf i j
      rw [H.collarFace_of_ge (hA.1 i) (hx.1 i) (hlow i),
        H.collarFace_of_ge (hA.1 j) (hx.1 j) (hlow j)] at h1
      exact add_right_cancel h1
    · rw [innerPt, sub_add_cancel, smul_smul]
      norm_num

/-- **The `r`-fold points of the new map** on a balanced tuple `A`. -/
theorem CollarInput.interPts_collarMap (H : CollarInput r s f₀ f g G) (hs : 1 ≤ s)
    (hA : IsTuple (s + 1) A) :
    interPts (collarMap s f₀ G) A = innerPt A '' interPts f₀ A ∪
      ⋃ w ∈ (Fintype.piFinset A : Set (Fin r → Fin (N + 1))),
        outerPt A '' homInterPts G (facets A w) := by
  ext x
  simp only [Set.mem_union, Set.mem_image, Set.mem_iUnion, mem_coe, Fintype.mem_piFinset,
    exists_prop]
  constructor
  · exact H.exists_of_mem hA
  · rintro (⟨y, hy, rfl⟩ | ⟨w, hw, p, hp, rfl⟩)
    · exact (H.innerPt_mem hA hy).1
    · exact (H.outerPt_mem hs hA hw hp).1

end Points

end TopComb.TolerantTverberg.Dimension
