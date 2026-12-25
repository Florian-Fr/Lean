module

public import TopComb.WreathSquare.Diagonal
public import TopComb.Cohomology.Flags.RealCut
public import TopComb.Homotopy.EuclideanRetract

@[expose] public section

/-!
# Restriction to the diagonal is injective in high degrees

Let `X` be a compact Euclidean neighbourhood retract with `Hⁱ(X; 𝔽₂) = 0` for `i > n`, let
`W_k = WreathSquare X k` be the orbit space of `X × X × S^k` under `(x, y, s) ↦ (y, x, -s)`, and
`δ = diagonal X k : X × ℝP^k → W_k`, `(x, [s]) ↦ [x, x, s]`.

**Theorem** (`exists_pull_diagonal_injective`). There is a number `M` such that
`δ^* : H^j(W_k; 𝔽₂) → H^j(X × ℝP^k; 𝔽₂)` is injective whenever `2n < j` and `j + M ≤ k`.

Proof. Let `X ⊂ ℝ^N` be a neighbourhood retract, `f` the class of the double cover and `δ^* y = 0`.

* A neighbourhood `|x - y| < ε` of the image of `δ` in `W_k` can be deformed into the image of `δ`
  (`exists_near_diagonal`): move `x` and `y` to their midpoint in `ℝ^N` and apply the retraction. So
  `y` restricts to zero there.
* On the complement of the image, `(x, y, s) ↦ (x - y)/|x - y|` is an odd map to a sphere, hence
  `f^{N+1}` restricts to zero there (`pull_mono_firstClass_offDiagonal`).
* Hence `f^{N+1} ⌣ y = 0`. Multiplication by `f` is injective on `H^j(W_k)` for `2n < j < k`
  (`cup_firstClass_injective`), since the kernel consists of transfers from
  `H^j(X × X × S^k) = 0`. So `y = 0`.

**Corollary** (`eq_zero_of_pull_diagonal_eq_zero`). A family of classes `y_k ∈ H^j(W_k; 𝔽₂)`,
`j > 2n`, compatible with the inclusions `W_k ⊂ W_{k+1}` and with `δ^* y_k = 0` for all large `k` is
zero.
-/

noncomputable section

namespace TopComb

open CategoryTheory Limits MonoidalCategory TauCeti Topology Set Examples
open TopComb.Postnikov (pull pull_comp pull_homotopic pull_id)

/-! ### Products with a gap in the cohomology -/

namespace Height

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- `Hⁱ(X × Y; 𝔽₂) = 0` if for all `p + q = i` one of the groups `Hᵖ(X; 𝔽₂)`, `H^q(Y; 𝔽₂)` is
zero. -/
theorem subsingleton_prod_of_forall {i : ℕ}
    (h : ∀ p q, p + q = i → Subsingleton (H X p) ∨ Subsingleton (H Y q)) :
    Subsingleton (H (X × Y) i) := by
  rw [subsingleton_iff_homology]
  refine ModuleCat.subsingleton_of_isZero ?_
  refine IsZero.of_iso ?_
    (TopCat.singularHomologyKunnethUnitIso (TopCat.of X) (TopCat.of Y) i).symm
  rw [IsZero.iff_id_eq_zero]
  refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq ↦ IsZero.eq_of_src ?_ _ _
  rcases h p q hpq with h | h
  · have h0 : IsZero (HomologyGroup X p) := ModuleCat.isZero_iff_subsingleton.mpr
      ((subsingleton_iff_homology p).mp h)
    exact (tensorRight (HomologyGroup Y q)).map_isZero h0
  · have h0 : IsZero (HomologyGroup Y q) := ModuleCat.isZero_iff_subsingleton.mpr
      ((subsingleton_iff_homology q).mp h)
    exact (tensorLeft (HomologyGroup X p)).map_isZero h0

end Height

/-! ### Odd maps on open parts of a double cover -/

namespace Height.DoubleCover

variable {E B : Type} [TopologicalSpace E] [MulAction ℤˣ E] [TopologicalSpace B]

/-- Let `p : E → B` be a principal double cover and `S ⊆ B`. If there is an odd map `φ` from
`p⁻¹(S)` to the sphere `S^N`, then `w₁^{N+1}` restricts to zero on `S`. -/
theorem pull_mono_w₁_eq_zero_of_odd {p : C(E, B)} (hp : IsQuotientCoveringMap p ℤˣ) (S : Set B)
    {N : ℕ} (φ : C(p ⁻¹' S, Sphere N))
    (hφ : ∀ (e : E) (he : e ∈ p ⁻¹' S) (he' : (-1 : ℤˣ) • e ∈ p ⁻¹' S),
      φ ⟨(-1 : ℤˣ) • e, he'⟩ = -φ ⟨e, he⟩) :
    pull (ContinuousMap.subtypeVal S) R (N + 1) (mono (w₁ hp) (N + 1)) = 0 := by
  have hst (g : ℤˣ) (e : E) (he : e ∈ p ⁻¹' S) : g • e ∈ p ⁻¹' S := by
    rw [mem_preimage, hp.map_smul g]
    exact he
  let act : MulAction ℤˣ (p ⁻¹' S) :=
    { smul := fun g e ↦ ⟨g • e.1, hst g e.1 e.2⟩
      one_smul := fun e ↦ Subtype.ext (one_smul _ _)
      mul_smul := fun g g' e ↦ Subtype.ext (mul_smul _ _ _) }
  let q : C(p ⁻¹' S, S) := ⟨S.restrictPreimage p, p.continuous.restrictPreimage⟩
  have hq : IsQuotientCoveringMap q ℤˣ :=
    { toIsQuotientMap := (hp.isCoveringMap.restrictPreimage S).isQuotientMap fun b ↦ by
        obtain ⟨e, he⟩ := hp.surjective b.1
        exact ⟨⟨e, show p e ∈ S from he ▸ b.2⟩, Subtype.ext he⟩
      continuous_const_smul := fun g ↦
        ((hp.continuous_const_smul g).comp continuous_subtype_val).subtype_mk _
      apply_eq_iff_mem_orbit := by
        intro e e'
        constructor
        · intro h
          obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp (congrArg Subtype.val h)
          exact ⟨g, Subtype.ext hg⟩
        · rintro ⟨g, rfl⟩
          exact Subtype.ext (hp.map_smul g)
      disjoint := by
        intro e
        obtain ⟨U, hU, hd⟩ := hp.disjoint e.1
        refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt hU, ?_⟩
        rintro g ⟨y, ⟨z, hz, rfl⟩, hy⟩
        exact hd g ⟨_, ⟨z.1, hz, rfl⟩, hy⟩ }
  have hodd (e : p ⁻¹' S) : φ ((-1 : ℤˣ) • e) = (-1 : ℤˣ) • φ e :=
    (hφ e.1 e.2 _).trans (TauCeti.Sphere.neg_one_smul (φ e)).symm
  have hfac : Function.FactorsThrough ((projection N).comp φ) q := by
    intro e e' h
    obtain ⟨g, rfl⟩ := hq.apply_eq_iff_mem_orbit.mp h
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact congrArg ((projection N).comp φ) (one_smul ℤˣ e')
    · exact (congrArg (projection N) (hφ e'.1 e'.2 _)).trans
        (TauCeti.RealProjectiveSpace.mk_neg N _)
  let g : C(S, RP N) := hq.toIsQuotientMap.lift ((projection N).comp φ) hfac
  have h1 : pull (ContinuousMap.subtypeVal S) R 1 (w₁ hp) = w₁ hq :=
    w₁_natural hq hp (ContinuousMap.subtypeVal (p ⁻¹' S)) (ContinuousMap.subtypeVal S)
      (fun _ ↦ rfl) fun _ ↦ rfl
  have h2 : pull g R 1 (Geometry.antipodalClass N) = w₁ hq :=
    w₁_natural hq (Geometry.antipodal_principal N) φ g
      (fun e ↦ (DFunLike.congr_fun (hq.toIsQuotientMap.lift_comp _ hfac) e).symm) hodd
  have h3 : mono (Geometry.antipodalClass N) (N + 1) = 0 :=
    not_not.mp (mt (Geometry.antipodal_power_iff N N).mp (lt_irrefl N))
  rw [pull_mono, h1, ← h2, ← pull_mono, h3, map_zero]

end Height.DoubleCover

namespace WreathSquare

open Height Height.DoubleCover

variable {X : Type} [TopologicalSpace X] {k n : ℕ}

/-! ### Multiplication by the class of the double cover -/

/-- If `Hⁱ(X) = 0` for `i > n`, then `Hʲ(X × X × S^k) = 0` for `2n < j < k`. -/
theorem Cover.subsingleton_cohomology_of_lt (hX : ∀ i, n < i → Subsingleton (H X i)) {j : ℕ}
    (hj : 2 * n < j) (hk : j < k) : Subsingleton (H (Cover X k) j) := by
  have : Subsingleton (H ((X × X) × Sphere k) j) := subsingleton_prod_of_forall fun p q h ↦ by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact Or.inl (subsingleton_prod hX hX (show n + n < p by omega))
    · exact Or.inr (subsingleton_sphere_of_ne hq.ne' (by omega))
  exact (pullEquiv (Cover.homeomorph X k) j).symm.toEquiv.subsingleton

/-- Multiplication by `f` is injective on `Hʲ(WreathSquare X k)` for `2n < j < k`. -/
theorem cup_firstClass_injective (hX : ∀ i, n < i → Subsingleton (H X i)) {j m : ℕ}
    (hj : 2 * n < j) (hk : j < k) (h : 1 + j = m) {y : H (WreathSquare X k) j}
    (hy : cup h (firstClass X k) y = 0) : y = 0 :=
  have := Cover.subsingleton_cohomology_of_lt hX hj hk
  eq_zero_of_w₁_cup_eq_zero isQuotientCoveringMap_mk h y hy

/-- Multiplication by `f^M` is injective on `Hʲ(WreathSquare X k)` for `2n < j` and `j + M ≤ k`. -/
theorem mono_cup_injective (hX : ∀ i, n < i → Subsingleton (H X i)) {j : ℕ} (hj : 2 * n < j)
    {M m : ℕ} (hk : j + M ≤ k) (h : M + j = m) {y : H (WreathSquare X k) j}
    (hy : cup h (mono (firstClass X k) M) y = 0) : y = 0 := by
  induction M generalizing m with
  | zero =>
    obtain rfl : m = j := by omega
    exact (cup_one_left h y).symm.trans hy
  | succ M ih =>
    obtain ⟨i, hi⟩ : ∃ i, M + j = i := ⟨_, rfl⟩
    rw [mono_succ] at hy
    refine ih (by omega) hi (cup_firstClass_injective hX (by omega) (by omega)
      (show 1 + i = m by omega) ?_)
    exact ((TopCat.of (WreathSquare X k)).singularCup_assoc_unit F
      (show 1 + M = M + 1 by omega) h hi (by omega) (firstClass X k)
      (mono (firstClass X k) M) y).symm.trans hy

/-! ### The distance from the diagonal -/

section Distance

variable {N : ℕ} {e : X → EuclideanSpace ℝ (Fin N)} (he : Continuous e)

/-- The function `[x, y, s] ↦ |e x - e y|` for a map `e : X → ℝ^N`. -/
def distance : C(WreathSquare X k, ℝ) :=
  lift ⟨fun p ↦ ‖e p.1 - e p.2.1‖, by fun_prop⟩ fun x y _ ↦ norm_sub_rev (e y) (e x)

@[simp] theorem distance_mk (x y : X) (s : Sphere k) :
    distance he (mk (x, y, s)) = ‖e x - e y‖ := lift_mk _ _ x y s

/-- Where `e x ≠ e y`, the power `f^{N+1}` is zero: `(x, y, s) ↦ (e x - e y)/|e x - e y|` is an odd
map to a sphere. -/
theorem pull_mono_firstClass_offDiagonal :
    pull (ContinuousMap.subtypeVal {q : WreathSquare X k | distance he q ≠ 0}) R (N + 1)
      (mono (firstClass X k) (N + 1)) = 0 := by
  let L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (N + 1)) :=
    fun v ↦ WithLp.toLp 2 (Fin.snoc (fun i ↦ v i) 0)
  have hL (v) : ‖L v‖ = ‖v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
    simp [L]
  have hLc : Continuous L := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp only [Fin.snoc_last]; exact continuous_const
    · simp only [Fin.snoc_castSucc]; fun_prop
  have hLn (v) : L (-v) = -L v := by
    ext i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp [L]
  let D : Set (WreathSquare X k) := {q | distance he q ≠ 0}
  have hD (p : mk ⁻¹' D) : ‖L (e p.1.1 - e p.1.2.1)‖ ≠ 0 := by
    rw [hL]
    exact fun h ↦ p.2 ((distance_mk he p.1.1 p.1.2.1 p.1.2.2).trans h)
  have hval : Continuous fun p : mk ⁻¹' D ↦ (p.1 : X × X × Sphere k) := continuous_subtype_val
  have hc : Continuous fun p : mk ⁻¹' D ↦ L (e p.1.1 - e p.1.2.1) :=
    hLc.comp ((he.comp (continuous_fst.comp hval)).sub
      (he.comp ((continuous_fst.comp continuous_snd).comp hval)))
  have hφ (p : mk ⁻¹' D) : ‖L (e p.1.1 - e p.1.2.1)‖⁻¹ • L (e p.1.1 - e p.1.2.1) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hD p)]
  let φ : C(mk ⁻¹' D, Sphere N) := ⟨fun p ↦ ⟨_, hφ p⟩, ((hc.norm.inv₀ hD).smul hc).subtype_mk hφ⟩
  refine pull_mono_w₁_eq_zero_of_odd isQuotientCoveringMap_mk D φ fun p hp hp' ↦ Subtype.ext ?_
  change ‖L (e p.2.1 - e p.1)‖⁻¹ • L (e p.2.1 - e p.1) =
    -(‖L (e p.1 - e p.2.1)‖⁻¹ • L (e p.1 - e p.2.1))
  rw [← neg_sub (e p.1), hLn, norm_neg, smul_neg]

end Distance

/-! ### A neighbourhood of the diagonal -/

/-- **The neighbourhood of the diagonal.** Let `X` be compact, embedded by `e` in `ℝ^N` with a
retraction `r` of an open set `U ⊇ e(X)`. For some `ε > 0` the inclusion into `WreathSquare X k` of
the set of the points `[x, y, s]` with `|e x - e y| < ε` is homotopic to a map through the
diagonal, for all `k`. -/
theorem exists_near_diagonal [CompactSpace X] {N : ℕ} {e : X → EuclideanSpace ℝ (Fin N)}
    (he : Continuous e) {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) (heU : range e ⊆ U)
    {r : EuclideanSpace ℝ (Fin N) → X} (hr : ContinuousOn r U) (hre : ∀ x, r (e x) = x) :
    ∃ ε > (0 : ℝ), ∀ k, ∃ π : C({q : WreathSquare X k | distance he q < ε}, X × RP k),
      (ContinuousMap.subtypeVal {q : WreathSquare X k | distance he q < ε}).Homotopic
        ((diagonal X k).comp π) := by
  obtain ⟨ε, hε, hεU⟩ := (isCompact_range he).exists_thickening_subset_open hU heU
  refine ⟨ε, hε, fun k ↦ ?_⟩
  let A : Set (WreathSquare X k) := {q | distance he q < ε}
  have hA {x y : X} {s : Sphere k} : mk (x, y, s) ∈ A ↔ ‖e x - e y‖ < ε :=
    iff_of_eq (congrArg (· < ε) (distance_mk he x y s))
  -- the path from `e x` to the midpoint of `e x` and `e y`
  let c : unitInterval → X → X → EuclideanSpace ℝ (Fin N) :=
    fun t x y ↦ e x + ((t : ℝ) / 2) • (e y - e x)
  have hcU (t : unitInterval) (x y : X) (h : ‖e x - e y‖ < ε) : c t x y ∈ U := by
    refine hεU (Metric.mem_thickening_iff.mpr ⟨e x, mem_range_self x, ?_⟩)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_sub_rev, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [t.2.1])]
    nlinarith [t.2.1, t.2.2, norm_nonneg (e x - e y)]
  have hc1 (x y : X) : c 1 x y = c 1 y x := by
    simp only [c, Set.Icc.coe_one]
    module
  let A' : Set (Cover X k) := mk ⁻¹' A
  have hmem (p : A') : ‖e p.1.1 - e p.1.2.1‖ < ε := hA.mp p.2
  have hmem' (p : A') : ‖e p.1.2.1 - e p.1.1‖ < ε := (norm_sub_rev _ _).trans_lt (hmem p)
  have hval : Continuous fun p : A' ↦ (p.1 : X × X × Sphere k) := continuous_subtype_val
  have hx : Continuous fun p : A' ↦ p.1.1 := continuous_fst.comp hval
  have hy : Continuous fun p : A' ↦ p.1.2.1 := (continuous_fst.comp continuous_snd).comp hval
  have hs : Continuous fun p : A' ↦ p.1.2.2 := (continuous_snd.comp continuous_snd).comp hval
  have hcont {T : Type} [TopologicalSpace T] {t : T → unitInterval} {x y : T → X}
      (ht : Continuous t) (hx : Continuous x) (hy : Continuous y)
      (h : ∀ z, ‖e (x z) - e (y z)‖ < ε) : Continuous fun z ↦ r (c (t z) (x z) (y z)) := by
    refine hr.comp_continuous ?_ fun z ↦ hcU _ _ _ (h z)
    exact (he.comp hx).add ((by fun_prop : Continuous fun z ↦ ((t z : ℝ) / 2)).smul
      ((he.comp hy).sub (he.comp hx)))
  have hq : IsOpenQuotientMap (A.restrictPreimage (mk (X := X) (k := k))) :=
    isOpenQuotientMap_mk.restrictPreimage A
  -- points of `A'` with the same image
  have hfib {p p' : A'} (h : A.restrictPreimage mk p = A.restrictPreimage mk p') :
      p.1 = p'.1 ∨ p.1 = (-1 : ℤˣ) • p'.1 := mk_eq_mk_iff_smul.mp (congrArg Subtype.val h)
  -- the map to `X × ℝP^k`
  let π' : C(A', X × RP k) := ⟨fun p ↦ (r (c 1 p.1.1 p.1.2.1), projection k p.1.2.2),
    (hcont continuous_const hx hy hmem).prodMk ((projection k).continuous.comp hs)⟩
  have hπ' : Function.FactorsThrough π' (⟨_, hq.continuous⟩ : C(A', A)) := by
    intro p p' h
    rcases hfib h with h | h
    · rw [Subtype.ext h]
    · change (r (c 1 p.1.1 p.1.2.1), projection k p.1.2.2) = _
      rw [h]
      exact Prod.ext (congrArg r (hc1 _ _)) (projection_neg _)
  let π : C(A, X × RP k) :=
    IsQuotientMap.lift (f := ⟨_, hq.continuous⟩) hq.isQuotientMap π' hπ'
  have hπ (p : A') : π (A.restrictPreimage mk p) = π' p :=
    DFunLike.congr_fun (IsQuotientMap.lift_comp (f := ⟨_, hq.continuous⟩) hq.isQuotientMap π' hπ') p
  -- the homotopy
  have hQ : IsOpenQuotientMap (Prod.map id (A.restrictPreimage (mk (X := X) (k := k))) :
      unitInterval × A' → unitInterval × A) := IsOpenQuotientMap.id.prodMap hq
  let K' : C(unitInterval × A', WreathSquare X k) :=
    mk.comp ⟨fun z ↦ ((r (c z.1 z.2.1.1 z.2.1.2.1), r (c z.1 z.2.1.2.1 z.2.1.1), z.2.1.2.2) :
      X × X × Sphere k),
      (hcont continuous_fst (hx.comp continuous_snd) (hy.comp continuous_snd)
        fun z ↦ hmem z.2).prodMk ((hcont continuous_fst (hy.comp continuous_snd)
          (hx.comp continuous_snd) fun z ↦ hmem' z.2).prodMk (hs.comp continuous_snd))⟩
  have hK' : Function.FactorsThrough K'
      (⟨_, hQ.continuous⟩ : C(unitInterval × A', unitInterval × A)) := by
    rintro ⟨t, p⟩ ⟨t', p'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk_inj.mp h
    obtain rfl : t = t' := h1
    rcases hfib h2 with h | h
    · rw [Subtype.ext h]
    · change mk (r (c t p.1.1 p.1.2.1), r (c t p.1.2.1 p.1.1), p.1.2.2) = _
      rw [h]
      exact mk_swap _ _ _
  let K : C(unitInterval × A, WreathSquare X k) :=
    IsQuotientMap.lift (f := ⟨_, hQ.continuous⟩) hQ.isQuotientMap K' hK'
  have hK (t : unitInterval) (p : A') : K (t, A.restrictPreimage mk p) = K' (t, p) :=
    DFunLike.congr_fun
      (IsQuotientMap.lift_comp (f := ⟨_, hQ.continuous⟩) hQ.isQuotientMap K' hK') (t, p)
  refine ⟨π, ⟨⟨K, fun a ↦ ?_, fun a ↦ ?_⟩⟩⟩
  · obtain ⟨p, rfl⟩ := hq.surjective a
    refine (hK 0 p).trans ?_
    have h0 (x y : X) : r (c 0 x y) = x := by simp [c, hre]
    change mk (r (c 0 p.1.1 p.1.2.1), r (c 0 p.1.2.1 p.1.1), p.1.2.2) = mk p.1
    rw [h0, h0]
    rfl
  · obtain ⟨p, rfl⟩ := hq.surjective a
    refine (hK 1 p).trans ?_
    change _ = diagonal X k (π _)
    rw [hπ]
    refine Eq.trans ?_ (diagonal_projection _ _).symm
    change mk (r (c 1 p.1.1 p.1.2.1), r (c 1 p.1.2.1 p.1.1), p.1.2.2) = _
    rw [hc1 p.1.2.1]

/-! ### Injectivity -/

/-- **Restriction to the diagonal is injective in high degrees.** Let `X` be a compact Euclidean
neighbourhood retract with `Hⁱ(X; 𝔽₂) = 0` for `i > n`. There is a number `M` such that
`δ^* : Hʲ(WreathSquare X k; 𝔽₂) → Hʲ(X × ℝP^k; 𝔽₂)` is injective if `2n < j` and `j + M ≤ k`. -/
theorem exists_pull_diagonal_injective [CompactSpace X] (h : IsEuclideanNeighborhoodRetract X)
    (hX : ∀ i, n < i → Subsingleton (H X i)) :
    ∃ M, ∀ k j, 2 * n < j → j + M ≤ k → Function.Injective (pull (diagonal X k) R j) := by
  obtain ⟨N, e, U, r, he, hU, heU, hr, hre⟩ := h
  obtain ⟨ε, hε, hdiag⟩ := exists_near_diagonal he.continuous hU heU hr hre
  refine ⟨N + 1, fun k j hj hk ↦ (injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_⟩
  obtain ⟨π, hπ⟩ := hdiag k
  refine mono_cup_injective hX hj hk rfl (cup_eq_zero_of_cover rfl
    (A := {q | distance he.continuous q ≠ 0}) (B := {q | distance he.continuous q < ε})
    (isOpen_ne_fun (distance he.continuous).continuous continuous_const)
    (isOpen_lt (distance he.continuous).continuous continuous_const) ?_ _ y
    (pull_mono_firstClass_offDiagonal he.continuous) ?_)
  · refine eq_univ_of_forall fun q ↦ ?_
    by_cases h0 : distance he.continuous q = 0
    · exact Or.inr (h0.trans_lt hε)
    · exact Or.inl h0
  · rw [pull_homotopic hπ, pull_comp, hy, map_zero]

/-- **Compatible families of classes.** Let `X` be a compact Euclidean neighbourhood retract with
`Hⁱ(X; 𝔽₂) = 0` for `i > n`, and let `y_k ∈ Hʲ(WreathSquare X k; 𝔽₂)`, `j > 2n`, be classes that are
compatible with the inclusions `WreathSquare X k → WreathSquare X (k + 1)`. If `y_k` restricts to
zero on the diagonal `X × ℝP^k` for all large `k`, then `y_k = 0` for all `k`. -/
theorem eq_zero_of_pull_diagonal_eq_zero [CompactSpace X] (h : IsEuclideanNeighborhoodRetract X)
    (hX : ∀ i, n < i → Subsingleton (H X i)) {j : ℕ} (hj : 2 * n < j)
    (y : ∀ k, H (WreathSquare X k) j) (hy : ∀ k, pull (inclusion X k) R j (y (k + 1)) = y k)
    (hδ : ∃ K, ∀ k, K ≤ k → pull (diagonal X k) R j (y k) = 0) (k : ℕ) : y k = 0 := by
  obtain ⟨M, hM⟩ := exists_pull_diagonal_injective h hX
  obtain ⟨K, hK⟩ := hδ
  have hlarge (l : ℕ) : y (k + l) = 0 → y k = 0 := by
    induction l with
    | zero => exact id
    | succ l ih =>
      intro h0
      refine ih ?_
      rw [← hy (k + l)]
      exact (congrArg _ h0).trans (map_zero _)
  refine hlarge (K + j + M) (hM _ j hj (by omega) ?_)
  rw [hK _ (by omega), map_zero]

end WreathSquare

end TopComb
