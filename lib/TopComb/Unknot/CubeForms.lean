module

public import TopComb.Unknot.Glue
public import TopComb.Unknot.CubeChart

@[expose] public section

/-!
# The cube forms of Zeeman unknotting

This file derives the cube form of unknotting that the consumers use (U1)
from the statement `Pₚ` (`TopComb.UnknotBallStmt p`), in the vocabulary of the PL library. The
bridge to `TopComb.MW.R2.ZeemanU1Stmt` is `TopComb.MW.R2.Unknot`.

## Main results

* `TopComb.blockMap`: the block map `(u, v) ↦ (κ u, v)` of the cube, PL when `κ` is.
* `TopComb.isPLBall_closedBall`, `TopComb.plBoundary_closedBall`: the cube is a PL ball with boundary
  the unit sphere.
* `TopComb.exists_cubeUnknotPL` (**E2, U1-PL in the cube**): a proper, injective, PL map
  `φ : [-1,1]^p → [-1,1]^{p+c}`, `c ≥ 3`, is carried to the standard inclusion `x ↦ (x, 0)` by a
  PL homeomorphism `H` of the cube `[-1,1]^{p+c}` (given with its PL inverse) that preserves the
  boundary, provided `Pₚ` holds. `TopComb.exists_cubeUnknot` is its homeomorphism form.
* `TopComb.exists_cubeUnknot_rel` (**E3, U2**): the relative pointwise form, by the topological
  Alexander trick `TopComb.radialExt`.

## Route

`Pₚ` gives a PL homeomorphism of pairs `e : (crossBall q, coordSub) ≅ ([-1,1]^q, φ([-1,1]^p))`.
Then `H₀ = T ∘ e⁻¹`, with `T` the PL chart of `TopComb.Unknot.CubeChart`, is a PL homeomorphism
of the cube preserving the boundary and carrying
`φ([-1,1]^p)` onto `[-1,1]^p × 0`. It induces a self-homeomorphism `k` of `[-1,1]^p`
(`H₀ (φ x) = (k x, 0)`), and the block map `(u, v) ↦ (k⁻¹ u, v)` of the cube corrects `H₀` to the
pointwise form.

## References

* E. C. Zeeman, *Seminar on combinatorial topology*, IHES (1963), Ch. IV, Theorem 9.
-/

noncomputable section

open Set Metric Filter Topology TauCeti

namespace TopComb

variable {q n : ℕ}

/-! ### The cube in coordinates -/

theorem mem_closedBall_iff_abs {z : Fin q → ℝ} : z ∈ closedBall (0 : Fin q → ℝ) 1 ↔ ∀ i, |z i| ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  simp only [Real.norm_eq_abs]

theorem mem_sphere_iff_exists {z : Fin q → ℝ} :
    z ∈ sphere (0 : Fin q → ℝ) 1 ↔ (∀ i, |z i| ≤ 1) ∧ ∃ i, |z i| = 1 := by
  rw [mem_sphere_zero_iff_norm]
  constructor
  · intro h
    refine ⟨mem_closedBall_iff_abs.1 (by rw [mem_closedBall_zero_iff, h]), ?_⟩
    by_contra hne
    push Not at hne
    have : ‖z‖ < 1 := (pi_norm_lt_iff zero_lt_one).2 fun i => by
      rw [Real.norm_eq_abs]
      exact lt_of_le_of_ne (mem_closedBall_iff_abs.1 (by rw [mem_closedBall_zero_iff, h]) i)
        (hne i)
    linarith
  · rintro ⟨hle, i, hi⟩
    refine le_antisymm (mem_closedBall_zero_iff.1 (mem_closedBall_iff_abs.2 hle)) ?_
    rw [← hi, ← Real.norm_eq_abs]
    exact norm_le_pi_norm z i

theorem closedBall_eq_Icc : closedBall (0 : Fin q → ℝ) 1 = Icc (-1) 1 := by
  ext z
  rw [mem_closedBall_iff_abs]
  simp only [mem_Icc, Pi.le_def, Pi.neg_apply, Pi.one_apply, abs_le]
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩

theorem isCell_closedBall (q : ℕ) : IsConvexCell (closedBall (0 : Fin q → ℝ) 1) :=
  ⟨by rw [closedBall_eq_Icc, ← pi_univ_Icc]; exact isConvexPolyhedron_pi_Icc _ _,
    isCompact_closedBall 0 1⟩

theorem isPLBall_closedBall (q : ℕ) : IsPLBallE q (closedBall (0 : Fin q → ℝ) 1) := by
  obtain ⟨φ, hφ, hinj, him, -⟩ := isPLBall_of_zero_mem_interior (isCell_closedBall q)
    (by rw [interior_closedBall _ one_ne_zero]; exact mem_ball_self one_pos)
  exact isPLBall_iff_isPLBallIn.2 ⟨φ, hφ, hinj, him⟩

theorem plBoundary_closedBall (q : ℕ) :
    plBoundary q (closedBall (0 : Fin q → ℝ) 1) = sphere 0 1 := by
  rw [plBoundary_eq_frontier (isPLBall_closedBall q) isClosed_closedBall,
    frontier_closedBall _ one_ne_zero]

/-! ### Block maps of the cube -/

section Block

variable {p : ℕ} (h : p ≤ q)

/-- The **block map** `(u, v) ↦ (κ u, v)` of `ℝ^q = ℝ^p × ℝ^{q-p}`. -/
def blockMap (κ : (Fin p → ℝ) → Fin p → ℝ) (w : Fin q → ℝ) : Fin q → ℝ :=
  w + zeroExt h (κ (restrictFirst h w) - restrictFirst h w)

theorem restrictFirst_blockMap (κ : (Fin p → ℝ) → Fin p → ℝ) (w : Fin q → ℝ) :
    restrictFirst h (blockMap h κ w) = κ (restrictFirst h w) := by
  simp [blockMap, map_add, restrictFirst_zeroExt]

theorem blockMap_apply_of_le (κ : (Fin p → ℝ) → Fin p → ℝ) (w : Fin q → ℝ) {i : Fin q}
    (hi : p ≤ (i : ℕ)) : blockMap h κ w i = w i := by
  simp [blockMap, zeroExt_apply, not_lt.2 hi]

theorem blockMap_apply_castLE (κ : (Fin p → ℝ) → Fin p → ℝ) (w : Fin q → ℝ) (j : Fin p) :
    blockMap h κ w (Fin.castLE h j) = κ (restrictFirst h w) j := by
  rw [← restrictFirst_apply h (blockMap h κ w) j, restrictFirst_blockMap]

theorem blockMap_blockMap {κ κ' : (Fin p → ℝ) → Fin p → ℝ} {w : Fin q → ℝ}
    (hκ : κ' (κ (restrictFirst h w)) = restrictFirst h w) :
    blockMap h κ' (blockMap h κ w) = w := by
  rw [blockMap, restrictFirst_blockMap, hκ, blockMap]
  rw [add_assoc, ← map_add]
  simp

theorem blockMap_zeroExt {κ : (Fin p → ℝ) → Fin p → ℝ} (x : Fin p → ℝ) :
    blockMap h κ (zeroExt h x) = zeroExt h (κ x) := by
  rw [blockMap, restrictFirst_zeroExt, ← map_add, add_sub_cancel]

/-- A coordinate of `w` of index `< p` is a coordinate of `restrictFirst w`. -/
theorem exists_abs_eq_iff (w : Fin q → ℝ) (a : ℝ) :
    (∃ i, |w i| = a) ↔ (∃ j, |restrictFirst h w j| = a) ∨ ∃ i : Fin q, p ≤ (i : ℕ) ∧ |w i| = a := by
  constructor
  · rintro ⟨i, hi⟩
    by_cases hip : (i : ℕ) < p
    · exact Or.inl ⟨⟨i, hip⟩, by rw [restrictFirst_apply]; exact hi⟩
    · exact Or.inr ⟨i, not_lt.1 hip, hi⟩
  · rintro (⟨j, hj⟩ | ⟨i, -, hi⟩)
    · exact ⟨_, hj⟩
    · exact ⟨i, hi⟩

theorem forall_abs_le_iff (w : Fin q → ℝ) (a : ℝ) :
    (∀ i, |w i| ≤ a) ↔ (∀ j, |restrictFirst h w j| ≤ a) ∧ ∀ i : Fin q, p ≤ (i : ℕ) → |w i| ≤ a := by
  constructor
  · intro hw
    exact ⟨fun j => hw _, fun i _ => hw i⟩
  · rintro ⟨h1, h2⟩ i
    by_cases hip : (i : ℕ) < p
    · have := h1 ⟨i, hip⟩
      rwa [restrictFirst_apply] at this
    · exact h2 i (not_lt.1 hip)

theorem blockMap_mem_closedBall {κ : (Fin p → ℝ) → Fin p → ℝ} {w : Fin q → ℝ}
    (hw : w ∈ closedBall (0 : Fin q → ℝ) 1)
    (hκ : κ (restrictFirst h w) ∈ closedBall (0 : Fin p → ℝ) 1) :
    blockMap h κ w ∈ closedBall (0 : Fin q → ℝ) 1 := by
  rw [mem_closedBall_iff_abs, forall_abs_le_iff h, restrictFirst_blockMap]
  refine ⟨mem_closedBall_iff_abs.1 hκ, fun i hi => ?_⟩
  rw [blockMap_apply_of_le h κ w hi]
  exact mem_closedBall_iff_abs.1 hw i

theorem restrictFirst_mem_closedBall {w : Fin q → ℝ} (hw : w ∈ closedBall (0 : Fin q → ℝ) 1) :
    restrictFirst h w ∈ closedBall (0 : Fin p → ℝ) 1 :=
  mem_closedBall_iff_abs.2 ((forall_abs_le_iff h w 1).1 (mem_closedBall_iff_abs.1 hw)).1

theorem blockMap_mem_sphere_iff {κ : (Fin p → ℝ) → Fin p → ℝ} {w : Fin q → ℝ}
    (hw : w ∈ closedBall (0 : Fin q → ℝ) 1)
    (hκ : κ (restrictFirst h w) ∈ closedBall (0 : Fin p → ℝ) 1)
    (hκs : κ (restrictFirst h w) ∈ sphere (0 : Fin p → ℝ) 1 ↔
      restrictFirst h w ∈ sphere (0 : Fin p → ℝ) 1) :
    blockMap h κ w ∈ sphere (0 : Fin q → ℝ) 1 ↔ w ∈ sphere (0 : Fin q → ℝ) 1 := by
  have hb := mem_closedBall_iff_abs.1 (blockMap_mem_closedBall h hw hκ)
  have hw' := mem_closedBall_iff_abs.1 hw
  have hκ' := mem_closedBall_iff_abs.1 hκ
  have hr := mem_closedBall_iff_abs.1 (restrictFirst_mem_closedBall h hw)
  rw [mem_sphere_iff_exists, mem_sphere_iff_exists, and_iff_right hb, and_iff_right hw']
  rw [mem_sphere_iff_exists, mem_sphere_iff_exists, and_iff_right hκ', and_iff_right hr] at hκs
  rw [exists_abs_eq_iff h (blockMap h κ w), exists_abs_eq_iff h w, restrictFirst_blockMap, hκs]
  refine or_congr Iff.rfl ⟨fun ⟨i, hi, h1⟩ => ⟨i, hi, ?_⟩, fun ⟨i, hi, h1⟩ => ⟨i, hi, ?_⟩⟩
  · rwa [blockMap_apply_of_le h κ w hi] at h1
  · rwa [blockMap_apply_of_le h κ w hi]

theorem continuousOn_blockMap {κ : (Fin p → ℝ) → Fin p → ℝ} {s : Set (Fin p → ℝ)}
    (hκ : ContinuousOn κ s) :
    ContinuousOn (blockMap h κ) (restrictFirst h ⁻¹' s) := by
  refine continuousOn_id.add ((zeroExt h).continuous.comp_continuousOn
    ((hκ.comp (restrictFirst h).continuous.continuousOn fun _ hw => hw).sub
      (restrictFirst h).continuous.continuousOn))

theorem isPLOn_blockMap {κ : (Fin p → ℝ) → Fin p → ℝ} {s : Set (Fin p → ℝ)}
    (hκ : TauCeti.IsPLOn κ s) : TauCeti.IsPLOn (blockMap h κ) (restrictFirst h ⁻¹' s) := by
  let L : ((Fin q → ℝ) × (Fin p → ℝ)) →L[ℝ] (Fin q → ℝ) :=
    ContinuousLinearMap.fst ℝ _ _ + (zeroExt h).comp
      (ContinuousLinearMap.snd ℝ _ _ - (restrictFirst h).comp (ContinuousLinearMap.fst ℝ _ _))
  have hpair : TauCeti.IsPLOn (fun w => (w, κ (restrictFirst h w))) (restrictFirst h ⁻¹' s) :=
    (isPLOn_id _).prodMk (hκ.comp (isPLOn_continuousAffineMap
      (restrictFirst h).toContinuousAffineMap _) fun _ hw => hw)
  refine ((isPLOn_continuousAffineMap L.toContinuousAffineMap univ).comp hpair
    fun _ _ => mem_univ _).congr fun w _ => ?_
  simp [L, blockMap, map_sub]

end Block

theorem zeroExt_mem_closedBall_iff {p : ℕ} (h : p ≤ q) {x : Fin p → ℝ} :
    zeroExt h x ∈ closedBall (0 : Fin q → ℝ) 1 ↔ x ∈ closedBall (0 : Fin p → ℝ) 1 := by
  rw [mem_closedBall_iff_abs, forall_abs_le_iff h, restrictFirst_zeroExt, mem_closedBall_iff_abs]
  refine ⟨fun h1 => h1.1, fun h1 => ⟨h1, fun i hi => ?_⟩⟩
  rw [zeroExt_mem_coordSub h x i hi, abs_zero]
  exact zero_le_one

theorem zeroExt_mem_sphere_iff {p : ℕ} (h : p ≤ q) {x : Fin p → ℝ} :
    zeroExt h x ∈ sphere (0 : Fin q → ℝ) 1 ↔ x ∈ sphere (0 : Fin p → ℝ) 1 := by
  rw [mem_sphere_iff_exists, mem_sphere_iff_exists, exists_abs_eq_iff h, forall_abs_le_iff h,
    restrictFirst_zeroExt]
  have h0 : ∀ i : Fin q, p ≤ (i : ℕ) → zeroExt h x i = 0 := zeroExt_mem_coordSub h x
  constructor
  · rintro ⟨⟨h1, -⟩, h2 | ⟨i, hi, h3⟩⟩
    · exact ⟨h1, h2⟩
    · rw [h0 i hi, abs_zero] at h3
      exact absurd h3 zero_ne_one
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun i hi => by rw [h0 i hi, abs_zero]; exact zero_le_one⟩, Or.inl h2⟩

/-! ### E2: U1 in the cube -/

/-- **E2, PL unknotting in the cube (U1-PL)** (`ZeemanU1PLStmt`). Assume `Pₚ`. Let
`φ : [-1,1]^p → [-1,1]^{p+c}`, `c ≥ 3`, be PL, injective and proper (`φ⁻¹(∂) = ∂`). Then a PL
homeomorphism `H` of the cube `[-1,1]^{p+c}`, given with its PL inverse `H'` and preserving the
boundary sphere, carries `φ` to the standard inclusion `x ↦ (x, 0)`. -/
theorem exists_cubeUnknotPL {p c : ℕ} (hP : UnknotBallStmt p) (hc : 3 ≤ c)
    {φ : (Fin p → ℝ) → Fin (p + c) → ℝ}
    (hφm : MapsTo φ (closedBall 0 1) (closedBall 0 1))
    (hφb : ∀ u ∈ closedBall (0 : Fin p → ℝ) 1,
      φ u ∈ sphere (0 : Fin (p + c) → ℝ) 1 ↔ u ∈ sphere (0 : Fin p → ℝ) 1)
    (hφ : IsPiecewiseAffineOn φ (closedBall 0 1)) (hinj : InjOn φ (closedBall 0 1)) :
    ∃ H H' : (Fin (p + c) → ℝ) → Fin (p + c) → ℝ,
      IsPiecewiseAffineOn H (closedBall 0 1) ∧ IsPiecewiseAffineOn H' (closedBall 0 1) ∧
      MapsTo H (closedBall 0 1) (closedBall 0 1) ∧ MapsTo H' (closedBall 0 1) (closedBall 0 1) ∧
      LeftInvOn H' H (closedBall 0 1) ∧ LeftInvOn H H' (closedBall 0 1) ∧
      (∀ y ∈ closedBall (0 : Fin (p + c) → ℝ) 1,
        H y ∈ sphere (0 : Fin (p + c) → ℝ) 1 ↔ y ∈ sphere (0 : Fin (p + c) → ℝ) 1) ∧
      ∀ x ∈ closedBall (0 : Fin p → ℝ) 1, H (φ x) = zeroExt (Nat.le_add_right p c) x := by
  have hpq : p ≤ p + c := Nat.le_add_right p c
  set Bq : Set (Fin (p + c) → ℝ) := closedBall 0 1 with hBq
  set Cp : Set (Fin p → ℝ) := closedBall 0 1 with hCp
  have hCpoly : IsCompactPolyhedron Cp := (isCell_closedBall p).isCompactPolyhedron
  set D := φ '' Cp with hD
  let eφ : PLEquiv Cp D := PLEquiv.ofInjOn' hCpoly hφ.isPLOn hinj rfl
  have heφ : ∀ x : Cp, (eφ.toHomeomorph x : Fin (p + c) → ℝ) = φ x := fun x =>
    PLEquiv.ofInjOn'_apply _ _ _ _ x
  have hDB : D ⊆ Bq := hφm.image_subset
  -- the proper ball pair `(Bq, D)`
  have hbdD : plBoundary p D = φ '' sphere 0 1 := by
    rw [eφ.plBoundary_target (isPLBall_closedBall p), plBoundary_closedBall]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (heφ x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, sphere_subset_closedBall hx⟩, hx, (heφ ⟨x, sphere_subset_closedBall hx⟩).symm⟩
  have hpair : IsProperBallPair (p + c) p Bq D := by
    refine ⟨⟨isPLBall_closedBall _, (isPLBall_closedBall p).of_plEquiv eφ, hDB⟩, ?_⟩
    rw [plBoundary_closedBall, hbdD]
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, (hφb x hx).1 hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, sphere_subset_closedBall hx, rfl⟩, (hφb x (sphere_subset_closedBall hx)).2 hx⟩
  obtain ⟨-, -, e, he⟩ := hP (p + c) (by omega) (Fin (p + c) → ℝ) Bq D hpair
  obtain ⟨f, g, hf, hg, hfe, hge⟩ := e.exists_maps
  obtain ⟨-, φi, -, hφi, -, hφie⟩ := eφ.exists_maps
  -- the PL homeomorphism `e` in ambient terms
  have hgB : ∀ z ∈ Bq, g z ∈ crossBall (p + c) := fun z hz => by
    rw [hge ⟨z, hz⟩]
    exact Subtype.coe_prop _
  have hfg : ∀ z ∈ Bq, f (g z) = z := fun z hz => by
    rw [hge ⟨z, hz⟩, hfe (e.toHomeomorph.symm ⟨z, hz⟩)]
    simp
  have hfB : ∀ x ∈ crossBall (p + c), f x ∈ Bq := fun x hx => by
    rw [hfe ⟨x, hx⟩]
    exact Subtype.coe_prop _
  have hgf : ∀ x ∈ crossBall (p + c), g (f x) = x := fun x hx => by
    rw [hfe ⟨x, hx⟩, hge (e.toHomeomorph ⟨x, hx⟩)]
    simp
  have hgS : ∀ z ∈ Bq, g z ∈ crossSphere (p + c) ↔ z ∈ sphere (0 : Fin (p + c) → ℝ) 1 :=
    fun z hz => by
      have := e.mapsPair_crossSphere_plBoundary (e.toHomeomorph.symm ⟨z, hz⟩)
      rw [Homeomorph.apply_symm_apply, plBoundary_closedBall] at this
      rw [hge ⟨z, hz⟩]
      exact this.symm
  have hfD : ∀ x ∈ crossBall (p + c), f x ∈ D ↔ x ∈ coordSub (p + c) p := fun x hx => by
    rw [hfe ⟨x, hx⟩]
    exact he ⟨x, hx⟩
  have hgD : ∀ z ∈ Bq, z ∈ D → g z ∈ coordSub (p + c) p := fun z hz hzD => by
    rw [← hfD _ (hgB z hz), hfg z hz]
    exact hzD
  have hφiD : ∀ y ∈ D, φi y ∈ Cp ∧ φ (φi y) = y := fun y hy => by
    rw [hφie ⟨y, hy⟩]
    refine ⟨Subtype.coe_prop _, ?_⟩
    rw [← heφ]
    simp
  have hφiφ : ∀ x ∈ Cp, φi (φ x) = x := fun x hx => by
    have := hφie (eφ.toHomeomorph ⟨x, hx⟩)
    rw [heφ] at this
    rw [this]
    simp
  -- the PL homeomorphism `H₀ = T ∘ e⁻¹` and its inverse, through the PL chart `T`
  obtain ⟨T, T', hT, hT', hTm, hT'm, hT'T, hTT', hTS, hTL⟩ := exists_plCubeChart (p + c)
  have hT'L : ∀ n, ∀ w ∈ Bq, T' w ∈ coordSub (p + c) n ↔ w ∈ coordSub (p + c) n :=
    fun n w hw => by rw [← hTL n _ (hT'm hw), hTT' hw]
  set H₀ : (Fin (p + c) → ℝ) → Fin (p + c) → ℝ := fun z => T (g z) with hH₀
  set H₀' : (Fin (p + c) → ℝ) → Fin (p + c) → ℝ := fun w => f (T' w) with hH₀'
  have hH₀B : ∀ z ∈ Bq, H₀ z ∈ Bq := fun z hz => hTm (hgB z hz)
  have hH₀'c : ∀ w ∈ Bq, T' w ∈ crossBall (p + c) := fun w hw => hT'm hw
  have hH₀'B : ∀ w ∈ Bq, H₀' w ∈ Bq := fun w hw => hfB _ (hH₀'c w hw)
  have hH₀'H₀ : ∀ z ∈ Bq, H₀' (H₀ z) = z := fun z hz => by
    simp only [hH₀, hH₀', hT'T (hgB z hz), hfg z hz]
  have hH₀H₀' : ∀ w ∈ Bq, H₀ (H₀' w) = w := fun w hw => by
    simp only [hH₀, hH₀', hgf _ (hH₀'c w hw), hTT' hw]
  have hH₀S : ∀ z ∈ Bq, H₀ z ∈ sphere (0 : Fin (p + c) → ℝ) 1 ↔
      z ∈ sphere (0 : Fin (p + c) → ℝ) 1 := fun z hz => by
    rw [hTS _ (hgB z hz), hgS z hz]
  have hH₀pl : TauCeti.IsPLOn H₀ Bq := hT.comp hg fun z hz => hgB z hz
  have hH₀'pl : TauCeti.IsPLOn H₀' Bq := hf.comp hT' fun w hw => hH₀'c w hw
  -- the induced self-homeomorphism `k` of `[-1,1]^p` and its inverse `k'`
  have hH₀φ : ∀ x ∈ Cp, zeroExt hpq (restrictFirst hpq (H₀ (φ x))) = H₀ (φ x) := fun x hx =>
    zeroExt_restrictFirst hpq ((hTL p _ (hgB _ (hφm hx))).2 (hgD _ (hφm hx) ⟨x, hx, rfl⟩))
  set k : (Fin p → ℝ) → Fin p → ℝ := fun x => restrictFirst hpq (H₀ (φ x)) with hk
  set k' : (Fin p → ℝ) → Fin p → ℝ := fun y => φi (H₀' (zeroExt hpq y)) with hk'
  have hkC : ∀ x ∈ Cp, k x ∈ Cp := fun x hx =>
    restrictFirst_mem_closedBall hpq (hH₀B _ (hφm hx))
  have hzC : ∀ y ∈ Cp, zeroExt hpq y ∈ Bq := fun y hy => (zeroExt_mem_closedBall_iff hpq).2 hy
  have hH₀'D : ∀ y ∈ Cp, H₀' (zeroExt hpq y) ∈ D := fun y hy =>
    (hfD _ (hH₀'c _ (hzC y hy))).2 ((hT'L p _ (hzC y hy)).2 (zeroExt_mem_coordSub hpq y))
  have hk'C : ∀ y ∈ Cp, k' y ∈ Cp := fun y hy => (hφiD _ (hH₀'D y hy)).1
  have hkk' : ∀ y ∈ Cp, k (k' y) = y := fun y hy => by
    simp only [hk, hk', (hφiD _ (hH₀'D y hy)).2, hH₀H₀' _ (hzC y hy), restrictFirst_zeroExt]
  have hk'k : ∀ x ∈ Cp, k' (k x) = x := fun x hx => by
    simp only [hk, hk', hH₀φ x hx, hH₀'H₀ _ (hφm hx), hφiφ x hx]
  have hkS : ∀ x ∈ Cp, k x ∈ sphere (0 : Fin p → ℝ) 1 ↔ x ∈ sphere (0 : Fin p → ℝ) 1 :=
    fun x hx => by
      rw [← zeroExt_mem_sphere_iff hpq, show zeroExt hpq (k x) = H₀ (φ x) from hH₀φ x hx,
        hH₀S _ (hφm hx), hφb x hx]
  have hk'S : ∀ y ∈ Cp, k' y ∈ sphere (0 : Fin p → ℝ) 1 ↔ y ∈ sphere (0 : Fin p → ℝ) 1 :=
    fun y hy => by
      rw [← hkS _ (hk'C y hy), hkk' y hy]
  have hkc : TauCeti.IsPLOn k Cp :=
    (isPLOn_continuousAffineMap (restrictFirst hpq).toContinuousAffineMap univ).comp
      (hH₀pl.comp hφ.isPLOn fun x hx => hφm hx) fun _ _ => mem_univ _
  have hk'c : TauCeti.IsPLOn k' Cp :=
    hφi.comp (hH₀'pl.comp (isPLOn_continuousAffineMap (zeroExt hpq).toContinuousAffineMap _)
      fun y hy => hzC y hy) fun y hy => hH₀'D y hy
  -- the corrected homeomorphism
  refine ⟨fun z => blockMap hpq k' (H₀ z), fun w => H₀' (blockMap hpq k w), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact ((isPLOn_blockMap hpq hk'c).comp hH₀pl fun z hz =>
      restrictFirst_mem_closedBall hpq (hH₀B z hz)).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
      (isCompact_closedBall _ _)
  · exact (hH₀'pl.comp ((isPLOn_blockMap hpq hkc).mono fun w hw =>
      restrictFirst_mem_closedBall hpq hw) fun w hw =>
        blockMap_mem_closedBall hpq hw (hkC _ (restrictFirst_mem_closedBall hpq hw))
      ).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional (isCompact_closedBall _ _)
  · intro z hz
    have hw := hH₀B z hz
    exact blockMap_mem_closedBall hpq hw (hk'C _ (restrictFirst_mem_closedBall hpq hw))
  · intro w hw
    exact hH₀'B _ (blockMap_mem_closedBall hpq hw (hkC _ (restrictFirst_mem_closedBall hpq hw)))
  · intro z hz
    have hw := hH₀B z hz
    simp only
    rw [blockMap_blockMap hpq (hkk' _ (restrictFirst_mem_closedBall hpq hw)), hH₀'H₀ z hz]
  · intro w hw
    simp only
    have hb := blockMap_mem_closedBall hpq hw (hkC _ (restrictFirst_mem_closedBall hpq hw))
    rw [hH₀H₀' _ hb, blockMap_blockMap hpq (hk'k _ (restrictFirst_mem_closedBall hpq hw))]
  · intro z hz
    have hw := hH₀B z hz
    have hr := restrictFirst_mem_closedBall hpq hw
    rw [blockMap_mem_sphere_iff hpq hw (hk'C _ hr) (hk'S _ hr), hH₀S z hz]
  · intro x hx
    simp only
    rw [← hH₀φ x hx, blockMap_zeroExt, hk'k x hx]

/-- **E2, unknotting in the cube (U1)** (`ZeemanU1Stmt`):
the homeomorphism form of `exists_cubeUnknotPL`. -/
theorem exists_cubeUnknot {p c : ℕ} (hP : UnknotBallStmt p) (hc : 3 ≤ c)
    {φ : (Fin p → ℝ) → Fin (p + c) → ℝ}
    (hφm : MapsTo φ (closedBall 0 1) (closedBall 0 1))
    (hφb : ∀ u ∈ closedBall (0 : Fin p → ℝ) 1,
      φ u ∈ sphere (0 : Fin (p + c) → ℝ) 1 ↔ u ∈ sphere (0 : Fin p → ℝ) 1)
    (hφ : IsPiecewiseAffineOn φ (closedBall 0 1)) (hinj : InjOn φ (closedBall 0 1)) :
    ∃ H H' : (Fin (p + c) → ℝ) → Fin (p + c) → ℝ,
      ContinuousOn H (closedBall 0 1) ∧ ContinuousOn H' (closedBall 0 1) ∧
      MapsTo H (closedBall 0 1) (closedBall 0 1) ∧ MapsTo H' (closedBall 0 1) (closedBall 0 1) ∧
      LeftInvOn H' H (closedBall 0 1) ∧ LeftInvOn H H' (closedBall 0 1) ∧
      (∀ y ∈ closedBall (0 : Fin (p + c) → ℝ) 1,
        H y ∈ sphere (0 : Fin (p + c) → ℝ) 1 ↔ y ∈ sphere (0 : Fin (p + c) → ℝ) 1) ∧
      ∀ x ∈ closedBall (0 : Fin p → ℝ) 1, H (φ x) = zeroExt (Nat.le_add_right p c) x := by
  obtain ⟨H, H', h1, h2, h3⟩ := exists_cubeUnknotPL hP hc hφm hφb hφ hinj
  exact ⟨H, H', h1.continuousOn, h2.continuousOn, h3⟩

/-! ### The Alexander trick on the cube (topological) -/

section Radial

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The **radial extension** `v ↦ ‖v‖ • g (v / ‖v‖)` of a self-map `g` of the unit sphere
(`0 ↦ 0`). -/
def radialExt (g : V → V) (v : V) : V :=
  ‖v‖ • g (‖v‖⁻¹ • v)

theorem radialExt_zero (g : V → V) : radialExt g 0 = 0 := by
  simp [radialExt]

theorem norm_radialExt {g : V → V} (hg : MapsTo g (sphere 0 1) (sphere 0 1)) {v : V}
    (hv : v ≠ 0) : ‖radialExt g v‖ = ‖v‖ := by
  have hu : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  rw [radialExt, norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 (hg hu), mul_one]

theorem norm_radialExt' {g : V → V} (hg : MapsTo g (sphere 0 1) (sphere 0 1)) (v : V) :
    ‖radialExt g v‖ = ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [radialExt_zero]
  · exact norm_radialExt hg hv

theorem radialExt_of_mem_sphere {g : V → V} {v : V} (hv : v ∈ sphere (0 : V) 1) :
    radialExt g v = g v := by
  rw [radialExt, mem_sphere_zero_iff_norm.1 hv, inv_one, one_smul, one_smul]

/-- `radialExt g'` inverts `radialExt g` when `g'` inverts `g` on the sphere. -/
theorem radialExt_radialExt {g g' : V → V} (hg : MapsTo g (sphere 0 1) (sphere 0 1))
    (hgg : LeftInvOn g' g (sphere 0 1)) (v : V) : radialExt g' (radialExt g v) = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [radialExt_zero]
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have hu : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    rw [radialExt, norm_radialExt hg hv, radialExt, smul_smul, inv_mul_cancel₀ hn, one_smul,
      hgg hu, smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem continuous_radialExt {g : V → V} (hg : MapsTo g (sphere 0 1) (sphere 0 1))
    (hgc : ContinuousOn g (sphere 0 1)) : Continuous (radialExt g) := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · rw [ContinuousAt, radialExt_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_radialExt' hg]
    exact tendsto_norm_zero
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have hN : ContinuousAt (fun w : V => ‖w‖⁻¹ • w) v :=
      (continuous_norm.continuousAt.inv₀ hn).smul continuousAt_id
    have hS : ∀ᶠ w in 𝓝 v, ‖w‖⁻¹ • w ∈ sphere (0 : V) 1 := by
      filter_upwards [isOpen_ne.mem_nhds hv] with w hw
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
    have hu : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := hS.self_of_nhds
    have hgN : Tendsto (fun w : V => g (‖w‖⁻¹ • w)) (𝓝 v) (𝓝 (g (‖v‖⁻¹ • v))) :=
      (hgc _ hu).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hN, hS⟩)
    exact continuous_norm.continuousAt.smul hgN

theorem radialExt_mem_closedBall {g : V → V} (hg : MapsTo g (sphere 0 1) (sphere 0 1)) {v : V}
    (hv : v ∈ closedBall (0 : V) 1) : radialExt g v ∈ closedBall (0 : V) 1 := by
  rw [mem_closedBall_zero_iff, norm_radialExt' hg]
  exact mem_closedBall_zero_iff.1 hv

theorem radialExt_mem_sphere_iff {g : V → V} (hg : MapsTo g (sphere 0 1) (sphere 0 1)) {v : V} :
    radialExt g v ∈ sphere (0 : V) 1 ↔ v ∈ sphere (0 : V) 1 := by
  rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, norm_radialExt' hg]

/-- The radial extension fixes the cone on a fixed subset of the sphere. -/
theorem radialExt_eq_self {g : V → V} {v : V} (hfix : ∀ u ∈ sphere (0 : V) 1,
    (∃ t : ℝ, 0 < t ∧ t • u = v) → g u = u) : radialExt g v = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact radialExt_zero g
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have hu : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    rw [radialExt, hfix _ hu ⟨‖v‖, norm_pos_iff.2 hv, by rw [smul_smul, mul_inv_cancel₀ hn,
      one_smul]⟩, smul_smul, mul_inv_cancel₀ hn, one_smul]

end Radial

/-! ### E3: U2, the relative pointwise form -/

/-- **E3, relative unknotting in the cube (U2, pointwise).** Assume `Pₚ`. Two proper, injective, PL
maps `φ, ψ : [-1,1]^p → [-1,1]^{p+c}`, `c ≥ 3`, that agree on `∂[-1,1]^p` are related by a
homeomorphism `H` of the cube `[-1,1]^{p+c}` (given with its inverse) that is the identity on the
boundary sphere: `H ∘ φ = ψ`. -/
theorem exists_cubeUnknot_rel {p c : ℕ} (hP : UnknotBallStmt p) (hc : 3 ≤ c)
    {φ ψ : (Fin p → ℝ) → Fin (p + c) → ℝ}
    (hφm : MapsTo φ (closedBall 0 1) (closedBall 0 1))
    (hφb : ∀ u ∈ closedBall (0 : Fin p → ℝ) 1,
      φ u ∈ sphere (0 : Fin (p + c) → ℝ) 1 ↔ u ∈ sphere (0 : Fin p → ℝ) 1)
    (hφ : IsPiecewiseAffineOn φ (closedBall 0 1)) (hφi : InjOn φ (closedBall 0 1))
    (hψm : MapsTo ψ (closedBall 0 1) (closedBall 0 1))
    (hψb : ∀ u ∈ closedBall (0 : Fin p → ℝ) 1,
      ψ u ∈ sphere (0 : Fin (p + c) → ℝ) 1 ↔ u ∈ sphere (0 : Fin p → ℝ) 1)
    (hψ : IsPiecewiseAffineOn ψ (closedBall 0 1)) (hψi : InjOn ψ (closedBall 0 1))
    (hφψ : EqOn φ ψ (sphere 0 1)) :
    ∃ H H' : (Fin (p + c) → ℝ) → Fin (p + c) → ℝ,
      ContinuousOn H (closedBall 0 1) ∧ ContinuousOn H' (closedBall 0 1) ∧
      MapsTo H (closedBall 0 1) (closedBall 0 1) ∧ MapsTo H' (closedBall 0 1) (closedBall 0 1) ∧
      LeftInvOn H' H (closedBall 0 1) ∧ LeftInvOn H H' (closedBall 0 1) ∧
      EqOn H id (sphere 0 1) ∧ ∀ x ∈ closedBall (0 : Fin p → ℝ) 1, H (φ x) = ψ x := by
  have hpq : p ≤ p + c := Nat.le_add_right p c
  obtain ⟨A, A', hAc, hA'c, hAm, hA'm, hA'A, hAA', hAs, hAφ⟩ :=
    exists_cubeUnknot hP hc hφm hφb hφ hφi
  obtain ⟨B, B', hBc, hB'c, hBm, hB'm, hB'B, hBB', hBs, hBψ⟩ :=
    exists_cubeUnknot hP hc hψm hψb hψ hψi
  set S := sphere (0 : Fin (p + c) → ℝ) 1
  have hSB : S ⊆ closedBall 0 1 := sphere_subset_closedBall
  -- `A'` and `B'` preserve the sphere
  have hA's : ∀ w ∈ closedBall (0 : Fin (p + c) → ℝ) 1, A' w ∈ S ↔ w ∈ S := fun w hw => by
    rw [← hAs _ (hA'm hw), hAA' hw]
  have hB's : ∀ w ∈ closedBall (0 : Fin (p + c) → ℝ) 1, B' w ∈ S ↔ w ∈ S := fun w hw => by
    rw [← hBs _ (hB'm hw), hBB' hw]
  -- the sphere map `g = B ∘ A'` and its inverse `g' = A ∘ B'`
  set g := fun w => B (A' w)
  set g' := fun w => A (B' w)
  have hgS : MapsTo g S S := fun w hw => (hBs _ (hA'm (hSB hw))).2 ((hA's w (hSB hw)).2 hw)
  have hg'S : MapsTo g' S S := fun w hw => (hAs _ (hB'm (hSB hw))).2 ((hB's w (hSB hw)).2 hw)
  have hgg' : LeftInvOn g' g S := fun w hw => by
    simp only [g, g', hB'B (hA'm (hSB hw)), hAA' (hSB hw)]
  have hg'g : LeftInvOn g g' S := fun w hw => by
    simp only [g, g', hA'A (hB'm (hSB hw)), hBB' (hSB hw)]
  have hgc : ContinuousOn g S := (hBc.comp hA'c hA'm).mono hSB
  have hg'c : ContinuousOn g' S := (hAc.comp hB'c hB'm).mono hSB
  -- `g` fixes `∂[-1,1]^p × 0`, hence `G = radialExt g` fixes `[-1,1]^p × 0`
  have hgfix : ∀ x ∈ sphere (0 : Fin p → ℝ) 1, g (zeroExt hpq x) = zeroExt hpq x := fun x hx => by
    have hxC := sphere_subset_closedBall hx
    calc B (A' (zeroExt hpq x)) = B (A' (A (φ x))) := by rw [hAφ x hxC]
      _ = B (ψ x) := by rw [hA'A (hφm hxC), hφψ hx]
      _ = zeroExt hpq x := hBψ x hxC
  have hGfix : ∀ x ∈ closedBall (0 : Fin p → ℝ) 1,
      radialExt g (zeroExt hpq x) = zeroExt hpq x := by
    intro x _
    refine radialExt_eq_self fun u hu ⟨t, ht, htu⟩ => ?_
    have hu' : u ∈ coordSub (p + c) p := by
      have := smul_mem_coordSub t⁻¹ (zeroExt_mem_coordSub hpq x)
      rwa [← htu, smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
    rw [← zeroExt_restrictFirst hpq hu'] at hu ⊢
    exact hgfix _ ((zeroExt_mem_sphere_iff hpq).1 hu)
  refine ⟨fun z => B' (radialExt g (A z)), fun w => A' (radialExt g' (B w)), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact hB'c.comp ((continuous_radialExt hgS hgc).comp_continuousOn hAc)
      fun z hz => radialExt_mem_closedBall hgS (hAm hz)
  · exact hA'c.comp ((continuous_radialExt hg'S hg'c).comp_continuousOn hBc)
      fun w hw => radialExt_mem_closedBall hg'S (hBm hw)
  · exact fun z hz => hB'm (radialExt_mem_closedBall hgS (hAm hz))
  · exact fun w hw => hA'm (radialExt_mem_closedBall hg'S (hBm hw))
  · intro z hz
    simp only
    rw [hBB' (radialExt_mem_closedBall hgS (hAm hz)), radialExt_radialExt hgS hgg', hA'A hz]
  · intro w hw
    simp only
    rw [hAA' (radialExt_mem_closedBall hg'S (hBm hw)), radialExt_radialExt hg'S hg'g, hB'B hw]
  · intro z hz
    have hAz : A z ∈ S := (hAs z (hSB hz)).2 hz
    show B' (radialExt g (A z)) = z
    rw [radialExt_of_mem_sphere hAz]
    show B' (B (A' (A z))) = z
    rw [hA'A (hSB hz), hB'B (hSB hz)]
  · intro x hx
    simp only
    rw [hAφ x hx, hGfix x hx, ← hBψ x hx, hB'B (hψm hx)]

end TopComb
