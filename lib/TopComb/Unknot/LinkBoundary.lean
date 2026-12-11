module

public import TopComb.Unknot.ConeBoundary

@[expose] public section

/-!
# Link pairs at boundary points are proper (B2 at `∂L`)

`TopComb.linkBoundaryStmt : LinkBoundaryStmt`. In a proper `(q+1, n+1)` ball pair `(B, D)`, at a
point `x ∈ ∂D`, a cone neighbourhood `x * Lk` of `x` in `B` whose trace on `D` is `x * (Lk ∩ D)`,
with `Lk` and `Lk ∩ D` PL balls, satisfies `∂(Lk ∩ D) = (Lk ∩ D) ∩ ∂Lk`.

## Proof

For `y ∈ Lk ∩ D` take a point `w = t y + (1 − t) x` close to `x` (`0 < t < 1`). Then:
* `y ∈ ∂Lk ↔ w ∈ ∂(x * Lk)` (`TopComb.mem_plBoundary_coneSet_iff`: the boundary of the cone on a
  ball is the base together with the cone on the boundary of the base);
* `w ∈ ∂(x * Lk) ↔ w ∈ ∂B`: both are boundaries in the cone sense (`TopComb.boundaryStmt`), and
  `x * Lk` is a neighbourhood of `w` in `B` (`TopComb.mem_plManifoldBoundary_iff_of_mem_nhdsWithin`);
* the same for `D`, and `w ∈ ∂D ↔ w ∈ ∂B` since `w ∈ D` and `D ∩ ∂B = ∂D`.

The boundary of the cone on a ball is computed in the model, the standard simplex as the cone on a
facet from the opposite vertex, where the boundary is the set of points with a zero barycentric
coordinate (`TopComb.mem_plManifoldBoundary_stdFace_iff`, from the link models).
-/

noncomputable section

open Set Metric Topology Filter TauCeti TopComb

namespace TopComb

/-! ### The standard simplex -/

section Simplex

theorem isPLBall_stdFace_univ (m : ℕ) :
    IsPLBallE (m + 1) (stdFace (Finset.univ : Finset (Fin (m + 2)))) := by
  rw [← realizedCoords_simplex]
  exact isPLBall_realizedCoords_simplex (by simp)

/-- **The boundary of the standard simplex**: the points with a zero barycentric coordinate. -/
theorem mem_plManifoldBoundary_stdFace_iff {m : ℕ} {p : Fin (m + 2) → ℝ}
    (hp : p ∈ stdFace (Finset.univ : Finset (Fin (m + 2)))) :
    p ∈ plManifoldBoundary m (stdFace (Finset.univ : Finset (Fin (m + 2)))) ↔ ∃ i, p i = 0 := by
  constructor
  · rintro ⟨-, L, hN, hL⟩
    by_contra h
    push Not at h
    have hP : suppSet p = Finset.univ := Finset.eq_univ_of_forall fun i => mem_suppSet.2 (h i)
    obtain ⟨e⟩ := hN.nonempty_plEquiv (isConeNbhd_linkModel hp)
    exact ((isPLSphere_linkModel hP).of_plEquiv e).not_isPLBall hL
  · rintro ⟨i, hi⟩
    have hP : suppSet p ≠ Finset.univ := fun h => by
      have : i ∈ suppSet p := h ▸ Finset.mem_univ i
      exact mem_suppSet.1 this hi
    exact ⟨hp, linkModel p, isConeNbhd_linkModel hp, isPLBall_linkModel hp hP⟩

theorem mem_plBoundary_stdFace_iff {m : ℕ} {p : Fin (m + 2) → ℝ}
    (hp : p ∈ stdFace (Finset.univ : Finset (Fin (m + 2)))) :
    p ∈ plBoundary (m + 1) (stdFace (Finset.univ : Finset (Fin (m + 2)))) ↔ ∃ i, p i = 0 := by
  rw [← (isPLBall_stdFace_univ m).plManifoldBoundary_eq, mem_plManifoldBoundary_stdFace_iff hp]

/-- The embedding `ℝ^{m+2} → ℝ^{m+3}`, `g ↦ (g, 0)`. -/
def snocZero (m : ℕ) : (Fin (m + 2) → ℝ) →L[ℝ] (Fin (m + 3) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g => Fin.snoc g 0
      map_add' := fun g g' => by
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
      map_smul' := fun a g => by
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j <;> simp }

theorem snocZero_apply (m : ℕ) (g : Fin (m + 2) → ℝ) : snocZero m g = Fin.snoc g 0 := rfl

theorem image_snocZero_stdFace (m : ℕ) :
    snocZero m '' stdFace (Finset.univ : Finset (Fin (m + 2))) =
      stdFace (Finset.univ.erase (Fin.last (m + 2))) := by
  ext f
  simp only [mem_image, mem_stdFace_iff, snocZero_apply, Finset.mem_univ, not_true_eq_false,
    IsEmpty.forall_iff, implies_true, and_true, Finset.mem_erase, ne_eq, and_true, not_not]
  constructor
  · rintro ⟨g, ⟨hg0, hg1⟩, rfl⟩
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hg0]
    · rw [Fin.sum_univ_castSucc]; simpa using hg1
    · rw [hi]; simp
  · rintro ⟨hf0, hf1, hfl⟩
    refine ⟨fun j => f j.castSucc, ⟨fun j => hf0 _, ?_⟩, ?_⟩
    · rw [Fin.sum_univ_castSucc, hfl _ rfl, add_zero] at hf1; exact hf1
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [hfl _ rfl]
      · simp

/-- **The boundary of a facet** of the standard simplex: the points with a zero coordinate other
than the last. -/
theorem mem_plBoundary_facet_iff {q : ℕ} {f : Fin (q + 2) → ℝ}
    (hf : f ∈ stdFace (Finset.univ.erase (Fin.last (q + 1)))) :
    f ∈ plBoundary q (stdFace (Finset.univ.erase (Fin.last (q + 1)))) ↔
      ∃ i, i ≠ Fin.last (q + 1) ∧ f i = 0 := by
  rcases q with _ | m
  · rw [plBoundary_zero]
    simp only [mem_empty_iff_false, false_iff, not_exists, not_and]
    intro i hi hfi
    obtain ⟨-, hsum, hl⟩ := mem_stdFace_iff.1 hf
    have h1 : f 1 = 0 := hl 1 (by simp)
    have hi0 : i = 0 := by
      fin_cases i
      · rfl
      · exact absurd rfl hi
    rw [Fin.sum_univ_two, h1, add_zero, ← hi0, hfi] at hsum
    exact zero_ne_one hsum
  · -- transport the boundary of the standard simplex by `g ↦ (g, 0)`
    have hinj : Function.Injective (snocZero m) := fun g g' h => by
      funext j
      have := congrFun h j.castSucc
      simpa [snocZero_apply] using this
    let Ψ : PLEquiv (stdFace (Finset.univ : Finset (Fin (m + 2))))
        (stdFace (Finset.univ.erase (Fin.last (m + 2)))) :=
      PLEquiv.ofInjOn' (isCell_stdFace _).isCompactPolyhedron
        (isPLOn_continuousAffineMap (snocZero m).toContinuousAffineMap _) hinj.injOn
        (image_snocZero_stdFace m)
    have hΔ := isPLBall_stdFace_univ m
    obtain ⟨g, hg, rfl⟩ := (image_snocZero_stdFace m).symm ▸ hf
    have h1 := Ψ.image_plBoundary hΔ ⟨g, hg⟩
    have hΨg : (Ψ.toHomeomorph ⟨g, hg⟩ : Fin (m + 3) → ℝ) = snocZero m g :=
      PLEquiv.ofInjOn'_apply _ _ _ _ _
    rw [hΨg] at h1
    rw [h1, mem_plBoundary_stdFace_iff hg]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j.castSucc, Fin.castSucc_ne_last j, by simpa [snocZero_apply] using hj⟩
    · rintro ⟨i, hi, hfi⟩
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
      exact ⟨j, by simpa [snocZero_apply] using hfi⟩

end Simplex

/-! ### The boundary of a cone on a ball -/

section ConeBall

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The boundary of the cone on a ball**, away from the apex and the base: a point
`t y + (1 − t) x` with `0 < t < 1` lies on the boundary of `x * L` exactly when `y` lies on the
boundary of `L`. -/
theorem mem_plBoundary_coneSet_iff {q : ℕ} {L : Set F} (hL : IsPLBallE q L) {x : F}
    (hx : IsConeInjective x L) {y : F} (hy : y ∈ L) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t • y + (1 - t) • x ∈ plBoundary (q + 1) (coneSet x L) ↔ y ∈ plBoundary q L := by
  set l := Fin.last (q + 1)
  set Bd := stdFace (Finset.univ.erase l)
  have hBd : IsPLBallE q Bd := by
    show IsPLBallE q (stdFace (Finset.univ.erase l))
    rw [← realizedCoords_simplex]
    exact isPLBall_realizedCoords_simplex (by simp [l])
  obtain ⟨e₀⟩ := hBd
  obtain ⟨e⟩ := hL
  set g : PLEquiv Bd L := e₀.symm.trans e
  let hlin : (Fin (q + 2) → ℝ) →ᴬ[ℝ] ℝ :=
    (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (q + 2) => ℝ) l)).toContinuousAffineMap
  obtain ⟨Φ, hΦ⟩ := exists_plEquiv_coneSet_of_model stdFace_univ_eq_cone_facet
    (isCell_stdFace _).isCompactPolyhedron (isCell_stdFace _).2
    (isPLOn_continuousAffineMap hlin univ) (fun y hy t _ => by
      have hyl : y l = 0 := (mem_stdFace_iff.1 hy).2.2 l (by simp [l])
      simp [hlin, hyl, l]) g hx
  set f := g.toHomeomorph.symm ⟨y, hy⟩
  have hgf : (g.toHomeomorph f : F) = y := by simp [f]
  set b : Fin (q + 2) → ℝ := Pi.single l 1
  set p := b + t • ((f : Fin (q + 2) → ℝ) - b)
  have hp : p ∈ stdFace (Finset.univ : Finset (Fin (q + 2))) := by
    rw [stdFace_univ_eq_cone_facet]
    exact ⟨f, f.2, t, ⟨ht0.le, ht1.le⟩, rfl⟩
  have hΦp : (Φ.toHomeomorph ⟨p, hp⟩ : F) = t • y + (1 - t) • x := by
    rw [hΦ f f.2 t ⟨ht0.le, ht1.le⟩ hp, hgf]
  have h1 := Φ.image_plBoundary (isPLBall_stdFace_univ q) ⟨p, hp⟩
  rw [hΦp] at h1
  rw [h1]
  change p ∈ _ ↔ _
  have hfl : (f : Fin (q + 2) → ℝ) l = 0 := (mem_stdFace_iff.1 f.2).2.2 l (by simp [l])
  have hcoord : ∀ i, p i = 0 ↔ i ≠ l ∧ (f : Fin (q + 2) → ℝ) i = 0 := by
    intro i
    by_cases hi : i = l
    · subst hi
      simp only [p, b, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, hfl,
        smul_eq_mul, ne_eq, not_true_eq_false, false_and, iff_false]
      intro h; apply ht1.ne; linarith
    · simp only [p, b, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_of_ne hi,
        smul_eq_mul, sub_zero, zero_add, ne_eq, hi, not_false_eq_true, true_and,
        mul_eq_zero, ht0.ne', false_or]
  have h2 : (∃ i, p i = 0) ↔ ∃ i, i ≠ l ∧ (f : Fin (q + 2) → ℝ) i = 0 := by
    simp only [hcoord]
  rw [mem_plBoundary_stdFace_iff hp, h2, ← mem_plBoundary_facet_iff f.2, ← hgf]
  exact (g.image_plBoundary ⟨e₀⟩ f).symm

end ConeBall

/-! ### Locality and the statement -/

section Local

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The boundary in the cone sense is local**: if `C ⊆ X` is a neighbourhood of `w` in `X`, then
`w` is a boundary point of `C` exactly when it is one of `X`. -/
theorem mem_plManifoldBoundary_iff_of_mem_nhdsWithin {n : ℕ} {X C : Set E} (hCX : C ⊆ X)
    {w : E} (hwC : w ∈ C) (hC : C ∈ 𝓝[X] w) :
    w ∈ plManifoldBoundary n C ↔ w ∈ plManifoldBoundary n X := by
  constructor
  · rintro ⟨-, L, hN, hL⟩
    exact ⟨hCX hwC, L, ⟨hN.1, hN.2.1, hN.2.2.1, hN.2.2.2.1.trans hCX,
      nhdsWithin_le_of_mem hC hN.2.2.2.2⟩, hL⟩
  · rintro ⟨-, L, hN, hL⟩
    obtain ⟨r, hr, hrX⟩ := Metric.mem_nhdsWithin_iff.1 hC
    obtain ⟨L', hN', ⟨eL⟩, hsub⟩ := hN.exists_shrink hr
    exact ⟨hwC, L', ⟨hN'.1, hN'.2.1, hN'.2.2.1,
      fun z hz => hrX ⟨hsub hz, hN'.2.2.2.1 hz⟩, nhdsWithin_mono w hCX hN'.2.2.2.2⟩,
      hL.of_plEquiv eL⟩

omit [FiniteDimensional ℝ E] in
/-- The cone neighbourhood `x * L` of `x` in `X` is also a neighbourhood in `X` of the points
`t y + (1 − t) x`, `y ∈ L`, for small `t > 0`. -/
theorem IsConeNbhd.exists_mem_nhdsWithin {X : Set E} {x : E} {L : Set E} (hN : IsConeNbhd X x L)
    {y : E} : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ coneSet x L ∈ 𝓝[X] (t • y + (1 - t) • x) := by
  obtain ⟨r, hr, hrX⟩ := Metric.mem_nhdsWithin_iff.1 hN.2.2.2.2
  set t : ℝ := min (1 / 2) (r / (2 * (‖y - x‖ + 1))) with htdef
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hr (by positivity))
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨t, ht0, ht1, Metric.mem_nhdsWithin_iff.2 ⟨r / 2, half_pos hr, fun z hz => ?_⟩⟩
  refine hrX ⟨?_, hz.2⟩
  have hw : dist (t • y + (1 - t) • x) x < r / 2 := by
    rw [dist_eq_norm, show t • y + (1 - t) • x - x = t • (y - x) by module, norm_smul,
      Real.norm_of_nonneg ht0.le]
    have : t ≤ r / (2 * (‖y - x‖ + 1)) := min_le_right _ _
    calc t * ‖y - x‖ ≤ r / (2 * (‖y - x‖ + 1)) * ‖y - x‖ := by gcongr
      _ < r / 2 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
        nlinarith [norm_nonneg (y - x)]
  calc dist z x ≤ dist z (t • y + (1 - t) • x) + dist (t • y + (1 - t) • x) x := dist_triangle _ _ _
    _ < r / 2 + r / 2 := add_lt_add hz.1 hw
    _ = r := by ring

/-- **`LinkBoundaryStmt` holds**: link pairs at boundary points of a proper ball pair are proper. -/
theorem linkBoundaryStmt : LinkBoundaryStmt := by
  intro q n E _ _ _ B D h x hx Lk hN hcone hLk hLkD
  have hinjD : IsConeInjective x (Lk ∩ D) := fun y hy y' hy' t ht t' ht' h =>
    hN.2.2.1 y hy.1 y' hy'.1 t ht t' ht' h
  have hCball : IsPLBallE (q + 1) (coneSet x Lk) := hLk.isPLBall_coneSet hN.2.2.1
  have hCDball : IsPLBallE (n + 1) (coneSet x (Lk ∩ D)) := hLkD.isPLBall_coneSet hinjD
  have key : ∀ y ∈ Lk ∩ D, (y ∈ plBoundary q Lk ↔ y ∈ plBoundary n (Lk ∩ D)) := by
    intro y hy
    obtain ⟨t, ht0, ht1, hCw⟩ := hN.exists_mem_nhdsWithin (y := y)
    set w := t • y + (1 - t) • x
    have hwC : w ∈ coneSet x Lk := ⟨y, hy.1, t, ⟨ht0.le, ht1.le⟩, rfl⟩
    have hwCD : w ∈ coneSet x (Lk ∩ D) := ⟨y, hy, t, ⟨ht0.le, ht1.le⟩, rfl⟩
    have hwD : w ∈ D := (hcone ▸ hwCD : w ∈ coneSet x Lk ∩ D).2
    have hCDw : coneSet x (Lk ∩ D) ∈ 𝓝[D] w := by
      rw [← hcone]
      exact inter_mem (nhdsWithin_mono w h.1.2.2 hCw) self_mem_nhdsWithin
    have hCDsub : coneSet x (Lk ∩ D) ⊆ D := fun z hz => (hcone ▸ hz : z ∈ coneSet x Lk ∩ D).2
    have h1 : y ∈ plBoundary q Lk ↔ w ∈ plBoundary (q + 1) B := by
      rw [← mem_plBoundary_coneSet_iff hLk hN.2.2.1 hy.1 ht0 ht1, ← hCball.plManifoldBoundary_eq,
        mem_plManifoldBoundary_iff_of_mem_nhdsWithin hN.2.2.2.1 hwC hCw,
        h.1.1.plManifoldBoundary_eq]
    have h2 : y ∈ plBoundary n (Lk ∩ D) ↔ w ∈ plBoundary (n + 1) D := by
      rw [← mem_plBoundary_coneSet_iff hLkD hinjD hy ht0 ht1, ← hCDball.plManifoldBoundary_eq,
        mem_plManifoldBoundary_iff_of_mem_nhdsWithin hCDsub hwCD hCDw,
        h.1.2.1.plManifoldBoundary_eq]
    rw [h1, h2, ← h.2]
    exact ⟨fun hb => ⟨hwD, hb⟩, fun hb => hb.2⟩
  ext y
  constructor
  · rintro ⟨hy, hyb⟩
    exact (key y hy).1 hyb
  · intro hy
    have hy' := plBoundary_subset _ _ hy
    exact ⟨hy', (key y hy').2 hy⟩

/-- **B3 for proper ball pairs**, from `P_{n−1}`, `S_{n−1}` and A4 for ball pairs
(`ConeStdBallPairStmt`). -/
theorem isLocallyFlatPair_of_isProperBallPair' (hCB : ConeStdBallPairStmt) {n : ℕ}
    (hP : UnknotBallStmt (n - 1)) (hS : UnknotSphereStmt (n - 1)) {q : ℕ} (hq : n + 3 ≤ q)
    {B D : Set E} (h : IsProperBallPair q n B D) : IsLocallyFlatPair q n B D :=
  isLocallyFlatPair_of_boundary boundaryStmt linkBoundaryStmt hCB hP hS hq h

end Local

end TopComb
