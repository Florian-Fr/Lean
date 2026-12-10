module

public import AdmissiblePrescribable.RegNbhd.Wedge

@[expose] public section

/-!
# Cone moves (C3(b))

Let `Q` be a box and `c, c'` points of its interior. Every point of `Q` lies on a segment from `c`
to the frontier of `Q`; the *cone move* slides `c` to `c'` and maps each segment `[c, y]`
(`y ∈ frontier Q`) affinely onto `[c', y]`, fixing everything outside the interior of `Q`. In
terms of the gauge `μ` of `Q` about `c`, it is the PL map
`x ↦ x + max (0, 1 - μ x) • (c' - c)`,
and its inverse is the cone move from `c'` back to `c`.

We first treat the cube `[-1,1]^m` (`cubeGauge`, `coneMoveCube`), then transport by an affine
equivalence `G` (`coneMove`). The results are collected in `IsSuppMove`: PL bijections of `ℝ^m`
with PL inverses that are the identity off a compact subset of a given open set.
-/

noncomputable section

open Set Filter Topology

namespace AdmissiblePrescribable.RegNbhd

variable {m : ℕ}

/-! ### PL bijections supported in an open set -/

/-- `Θ` is a PL bijection of `ℝ^m` with PL inverse `Θ'`, the identity off a compact subset of
`U`. -/
structure IsSuppMove (U : Set (Fin m → ℝ)) (Θ Θ' : (Fin m → ℝ) → Fin m → ℝ) : Prop where
  pl : TauCeti.IsPiecewiseAffineOn Θ univ
  pl' : TauCeti.IsPiecewiseAffineOn Θ' univ
  left : ∀ x, Θ' (Θ x) = x
  right : ∀ x, Θ (Θ' x) = x
  supp : ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x, x ∉ K → Θ x = x

theorem isSuppMove_id (U : Set (Fin m → ℝ)) : IsSuppMove U id id :=
  ⟨TauCeti.isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ _) _,
    TauCeti.isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ _) _,
    fun _ => rfl, fun _ => rfl, ⟨∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩⟩

theorem IsSuppMove.comp {U : Set (Fin m → ℝ)} {Θ₁ Θ₁' Θ₂ Θ₂' : (Fin m → ℝ) → Fin m → ℝ}
    (h₁ : IsSuppMove U Θ₁ Θ₁') (h₂ : IsSuppMove U Θ₂ Θ₂') :
    IsSuppMove U (Θ₂ ∘ Θ₁) (Θ₁' ∘ Θ₂') := by
  obtain ⟨K₁, hK₁, hK₁U, hf₁⟩ := h₁.supp
  obtain ⟨K₂, hK₂, hK₂U, hf₂⟩ := h₂.supp
  refine ⟨h₂.pl.comp h₁.pl (mapsTo_univ _ _), h₁.pl'.comp h₂.pl' (mapsTo_univ _ _),
    fun x => by simp [h₂.left, h₁.left], fun x => by simp [h₁.right, h₂.right],
    ⟨K₁ ∪ K₂, hK₁.union hK₂, union_subset hK₁U hK₂U, fun x hx => ?_⟩⟩
  simp only [mem_union, not_or] at hx
  simp [hf₁ x hx.1, hf₂ x hx.2]

theorem IsSuppMove.injective {U : Set (Fin m → ℝ)} {Θ Θ' : (Fin m → ℝ) → Fin m → ℝ}
    (h : IsSuppMove U Θ Θ') : Function.Injective Θ :=
  Function.LeftInverse.injective h.left

/-- A supported move maps `U` into itself. -/
theorem IsSuppMove.mapsTo {U : Set (Fin m → ℝ)} {Θ Θ' : (Fin m → ℝ) → Fin m → ℝ}
    (h : IsSuppMove U Θ Θ') : MapsTo Θ U U := by
  obtain ⟨K, -, hKU, hf⟩ := h.supp
  intro x hx
  by_cases hxK : x ∈ K
  · by_contra hΘ
    have hΘK : Θ x ∉ K := fun h' => hΘ (hKU h')
    have := h.injective (hf _ hΘK)
    rw [this] at hΘK
    exact hΘK hxK
  · rw [hf x hxK]
    exact hx

/-- A supported move preserves every set `P ⊇ U`. -/
theorem IsSuppMove.mapsTo_of_subset {U P : Set (Fin m → ℝ)} {Θ Θ' : (Fin m → ℝ) → Fin m → ℝ}
    (h : IsSuppMove U Θ Θ') (hUP : U ⊆ P) : MapsTo Θ P P := by
  obtain ⟨K, -, hKU, hf⟩ := h.supp
  intro x hx
  by_cases hxK : x ∈ K
  · exact hUP (h.mapsTo (hKU hxK))
  · rw [hf x hxK]
    exact hx

theorem IsSuppMove.symm {U : Set (Fin m → ℝ)} {Θ Θ' : (Fin m → ℝ) → Fin m → ℝ}
    (h : IsSuppMove U Θ Θ') : IsSuppMove U Θ' Θ := by
  obtain ⟨K, hK, hKU, hf⟩ := h.supp
  refine ⟨h.pl', h.pl, h.right, h.left, ⟨K, hK, hKU, fun x hx => ?_⟩⟩
  conv_lhs => rw [← hf x hx]
  exact h.left x

/-! ### The cube -/

/-- The gauge of the cube `[-1,1]^m` about an interior point `c`. -/
def cubeGauge (c x : Fin m → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin m)).fold max 0
    fun i => max ((x i - c i) / (1 - c i)) ((c i - x i) / (1 + c i))

section Cube

variable {c : Fin m → ℝ} (hc : ∀ i, -1 < c i ∧ c i < 1)
include hc

omit hc in
theorem cubeGauge_nonneg (x : Fin m → ℝ) : 0 ≤ cubeGauge c x :=
  (Finset.le_fold_max 0).2 (Or.inl le_rfl)

omit hc in
theorem cubeGauge_add_smul {s : ℝ} (hs : 0 ≤ s) (v : Fin m → ℝ) :
    cubeGauge c (c + s • v) = s * cubeGauge c (c + v) := by
  unfold cubeGauge
  rw [← fold_max_mul hs]
  congr 1
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, sub_add_cancel_left]
  rw [mul_max_of_nonneg _ _ hs]
  congr 1 <;> ring

theorem cubeGauge_le_one_iff (x : Fin m → ℝ) :
    cubeGauge c x ≤ 1 ↔ ∀ i, -1 ≤ x i ∧ x i ≤ 1 := by
  simp only [cubeGauge, Finset.fold_max_le, zero_le_one, true_and, Finset.mem_univ,
    true_implies, max_le_iff]
  refine forall_congr' fun i => ?_
  have h1 : 0 < 1 - c i := by linarith [(hc i).2]
  have h2 : 0 < 1 + c i := by linarith [(hc i).1]
  rw [div_le_one h1, div_le_one h2]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem cubeGauge_lt_one_iff (x : Fin m → ℝ) :
    cubeGauge c x < 1 ↔ ∀ i, -1 < x i ∧ x i < 1 := by
  simp only [cubeGauge, Finset.fold_max_lt, zero_lt_one, true_and, Finset.mem_univ,
    true_implies, max_lt_iff]
  refine forall_congr' fun i => ?_
  have h1 : 0 < 1 - c i := by linarith [(hc i).2]
  have h2 : 0 < 1 + c i := by linarith [(hc i).1]
  rw [div_lt_one h1, div_lt_one h2]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem cubeGauge_eq_zero_iff (x : Fin m → ℝ) : cubeGauge c x = 0 ↔ x = c := by
  constructor
  · intro h
    have h' := h.le
    simp only [cubeGauge, Finset.fold_max_le, le_refl, true_and, Finset.mem_univ,
      true_implies, max_le_iff] at h'
    funext i
    have h1 : 0 < 1 - c i := by linarith [(hc i).2]
    have h2 : 0 < 1 + c i := by linarith [(hc i).1]
    obtain ⟨ha, hb⟩ := h' i
    rw [div_nonpos_iff] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> linarith [ha.1, ha.2, hb.1, hb.2]
  · rintro rfl
    refine le_antisymm ?_ (cubeGauge_nonneg _)
    simp [cubeGauge, Finset.fold_max_le]

omit hc in
theorem isPiecewiseAffineOn_cubeGauge (V : Set (Fin m → ℝ)) :
    TauCeti.IsPiecewiseAffineOn (cubeGauge c) V := by
  have hcoord : ∀ i, TauCeti.IsPiecewiseAffineOn (fun x : Fin m → ℝ => x i) V := fun i =>
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).toContinuousAffineMap V
  have hterm : ∀ i, TauCeti.IsPiecewiseAffineOn
      (fun x : Fin m → ℝ => max ((x i - c i) / (1 - c i)) ((c i - x i) / (1 + c i))) V :=
    fun i => (isPiecewiseAffineOn_div_const ((hcoord i).sub (TauCeti.isPiecewiseAffineOn_const _ _))
      _).max (isPiecewiseAffineOn_div_const ((TauCeti.isPiecewiseAffineOn_const _ _).sub
        (hcoord i)) _)
  exact isPiecewiseAffineOn_fold_max _ V hterm

end Cube

/-- The cone move of the cube from `c` to `c'`. -/
def coneMoveCube (c c' x : Fin m → ℝ) : Fin m → ℝ :=
  x + max 0 (1 - cubeGauge c x) • (c' - c)

section ConeMoveCube

variable {c c' : Fin m → ℝ} (hc : ∀ i, -1 < c i ∧ c i < 1) (hc' : ∀ i, -1 < c' i ∧ c' i < 1)

include hc in
theorem coneMoveCube_of_not_lt {x : Fin m → ℝ} (hx : ¬ ∀ i, -1 < x i ∧ x i < 1) :
    coneMoveCube c c' x = x := by
  rw [← cubeGauge_lt_one_iff hc, not_lt] at hx
  simp [coneMoveCube, max_eq_left (by linarith : 1 - cubeGauge c x ≤ 0)]

/-- On the segment from `c` to a frontier point `y`, the cone move is the affine map onto the
segment from `c'` to `y`. -/
theorem coneMoveCube_lineMap {y : Fin m → ℝ} (hy : cubeGauge c y = 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    coneMoveCube c c' (AffineMap.lineMap c y t) = AffineMap.lineMap c' y t := by
  have hg : cubeGauge c (AffineMap.lineMap c y t) = t := by
    rw [AffineMap.lineMap_apply_module', add_comm, cubeGauge_add_smul ht.1,
      show c + (y - c) = y by abel, hy, mul_one]
  rw [coneMoveCube, hg, max_eq_right (by linarith [ht.2]), AffineMap.lineMap_apply_module',
    AffineMap.lineMap_apply_module']
  module

include hc hc' in
theorem cubeGauge_eq_one_iff (y : Fin m → ℝ) : cubeGauge c y = 1 ↔ cubeGauge c' y = 1 := by
  have key : ∀ {c c' : Fin m → ℝ}, (∀ i, -1 < c i ∧ c i < 1) → (∀ i, -1 < c' i ∧ c' i < 1) →
      cubeGauge c y = 1 → cubeGauge c' y = 1 := by
    intro c c' hc hc' h
    have h1 := (cubeGauge_le_one_iff hc y).1 h.le
    have h2 : ¬ ∀ i, -1 < y i ∧ y i < 1 := fun h' => by
      have := (cubeGauge_lt_one_iff hc y).2 h'
      linarith
    exact le_antisymm ((cubeGauge_le_one_iff hc' y).2 h1)
      (not_lt.1 fun h3 => h2 ((cubeGauge_lt_one_iff hc' y).1 h3))
  exact ⟨key hc hc', key hc' hc⟩

include hc hc' in
/-- The cone move from `c'` back to `c` inverts the cone move from `c` to `c'`. -/
theorem coneMoveCube_coneMoveCube (x : Fin m → ℝ) :
    coneMoveCube c' c (coneMoveCube c c' x) = x := by
  by_cases hx : ∀ i, -1 < x i ∧ x i < 1
  · set t := cubeGauge c x with ht
    have ht1 : t < 1 := (cubeGauge_lt_one_iff hc x).2 hx
    have ht0 : 0 ≤ t := cubeGauge_nonneg x
    rcases lt_or_eq_of_le ht0 with htp | ht0
    · -- `x` lies on the segment from `c` to the frontier point `y`
      set y := c + t⁻¹ • (x - c)
      have hy : cubeGauge c y = 1 := by
        rw [cubeGauge_add_smul (inv_nonneg.2 htp.le), show c + (x - c) = x by abel, ← ht,
          inv_mul_cancel₀ htp.ne']
      have hxy : x = AffineMap.lineMap c y t := by
        rw [AffineMap.lineMap_apply_module']
        simp only [y, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ htp.ne', one_smul]
        abel
      rw [hxy, coneMoveCube_lineMap hy ⟨htp.le, ht1.le⟩,
        coneMoveCube_lineMap ((cubeGauge_eq_one_iff hc hc' y).1 hy) ⟨htp.le, ht1.le⟩]
    · have hxc : x = c := (cubeGauge_eq_zero_iff hc x).1 ht0.symm
      subst hxc
      have h1 : coneMoveCube x c' x = c' := by
        simp [coneMoveCube, (cubeGauge_eq_zero_iff hc x).2 rfl]
      have h2 : coneMoveCube c' x c' = x := by
        simp [coneMoveCube, (cubeGauge_eq_zero_iff hc' c').2 rfl]
      rw [h1, h2]
  · rw [coneMoveCube_of_not_lt hc hx, coneMoveCube_of_not_lt hc' hx]

theorem isPiecewiseAffineOn_coneMoveCube (V : Set (Fin m → ℝ)) : TauCeti.IsPiecewiseAffineOn (coneMoveCube c c') V := by
  have hs : TauCeti.IsPiecewiseAffineOn (fun x => max 0 (1 - cubeGauge c x)) V :=
    (TauCeti.isPiecewiseAffineOn_const 0 V).max
      ((TauCeti.isPiecewiseAffineOn_const 1 V).sub (isPiecewiseAffineOn_cubeGauge V))
  -- `x ↦ x + s x • v` for a PL scalar function `s`
  have h := (TauCeti.isPiecewiseAffineOn_continuousAffineMap
    (ContinuousAffineMap.id ℝ (Fin m → ℝ)) V).prodMk hs
  have hadd : TauCeti.IsPiecewiseAffineOn
      (fun p : (Fin m → ℝ) × ℝ => p.1 + p.2 • (c' - c)) univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ +
        (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ).smulRight (c' - c)).toContinuousAffineMap) univ
  exact hadd.comp h (mapsTo_univ _ _)

include hc in
theorem cubeGauge_eq_one_of {y : Fin m → ℝ} (hy : ∀ i, -1 ≤ y i ∧ y i ≤ 1)
    (hy' : ∃ i, y i = -1 ∨ y i = 1) : cubeGauge c y = 1 := by
  refine le_antisymm ((cubeGauge_le_one_iff hc y).2 hy) (not_lt.1 fun h => ?_)
  obtain ⟨i, hi⟩ := hy'
  have := (cubeGauge_lt_one_iff hc y).1 h i
  rcases hi with hi | hi <;> rw [hi] at this <;> linarith [this.1, this.2]

end ConeMoveCube

/-! ### Boxes -/

/-- The cone move of the box `G([-1,1]^m)` from `G c` to `G c'`. -/
def coneMove (G : (Fin m → ℝ) ≃ᴬ[ℝ] (Fin m → ℝ)) (c c' : Fin m → ℝ) (x : Fin m → ℝ) :
    Fin m → ℝ :=
  G (coneMoveCube c c' (G.symm x))

/-- The open cube `(-1,1)^m`. -/
def openCube (m : ℕ) : Set (Fin m → ℝ) := {y | ∀ i, -1 < y i ∧ y i < 1}

variable {c c' : Fin m → ℝ}

/-- **Cone moves are supported moves.** -/
theorem isSuppMove_coneMove (G : (Fin m → ℝ) ≃ᴬ[ℝ] (Fin m → ℝ)) (hc : c ∈ openCube m)
    (hc' : c' ∈ openCube m) {U : Set (Fin m → ℝ)} (hU : G '' Icc (-1) 1 ⊆ U) :
    IsSuppMove U (coneMove G c c') (coneMove G c' c) := by
  have hG := TauCeti.isPiecewiseAffineOn_continuousAffineMap G.toContinuousAffineMap univ
  have hGs := TauCeti.isPiecewiseAffineOn_continuousAffineMap G.symm.toContinuousAffineMap univ
  have hpl : ∀ {c c'}, TauCeti.IsPiecewiseAffineOn (coneMove G c c') univ := fun {c c'} =>
    hG.comp ((isPiecewiseAffineOn_coneMoveCube univ).comp hGs (mapsTo_univ _ _))
      (mapsTo_univ _ _)
  refine ⟨hpl, hpl, fun x => ?_, fun x => ?_, ⟨G '' Icc (-1) 1,
    isCompact_Icc.image G.toHomeomorph.continuous, hU, fun x hx => ?_⟩⟩
  · simp only [coneMove, ContinuousAffineEquiv.symm_apply_apply]
    rw [coneMoveCube_coneMoveCube hc hc', ContinuousAffineEquiv.apply_symm_apply]
  · simp only [coneMove, ContinuousAffineEquiv.symm_apply_apply]
    rw [coneMoveCube_coneMoveCube hc' hc, ContinuousAffineEquiv.apply_symm_apply]
  · have hx' : G.symm x ∉ Icc (-1) 1 := fun h => hx ⟨_, h, G.apply_symm_apply x⟩
    have : ¬ ∀ i, -1 < G.symm x i ∧ G.symm x i < 1 := fun h =>
      hx' ⟨fun i => (h i).1.le, fun i => (h i).2.le⟩
    rw [coneMove, coneMoveCube_of_not_lt hc this, G.apply_symm_apply]

/-- **The cone move on a segment**: it fixes a set `S` off the open box, and maps the segment
from `G c` to a frontier point `G y` onto the segment from `G c'` to `G y`. -/
theorem coneMove_image (G : (Fin m → ℝ) ≃ᴬ[ℝ] (Fin m → ℝ)) (hc : c ∈ openCube m)
    {y : Fin m → ℝ} (hy : cubeGauge c y = 1) (S : Set (Fin m → ℝ))
    (hS : ∀ x ∈ S, G.symm x ∉ openCube m) :
    coneMove G c c' '' (S ∪ segment ℝ (G c) (G y)) = S ∪ segment ℝ (G c') (G y) := by
  rw [image_union]
  congr 1
  · refine (Set.EqOn.image_eq_self fun x hx => ?_)
    rw [coneMove, coneMoveCube_of_not_lt hc (hS x hx), G.apply_symm_apply]
    rfl
  · rw [segment_eq_image_lineMap, segment_eq_image_lineMap, ← image_comp]
    refine Set.EqOn.image_eq fun t ht => ?_
    simp only [Function.comp_apply, coneMove]
    have h1 : AffineMap.lineMap (G c) (G y) t = G (AffineMap.lineMap c y t) :=
      (AffineMap.apply_lineMap G.toAffineEquiv.toAffineMap c y t).symm
    have h2 : AffineMap.lineMap (G c') (G y) t = G (AffineMap.lineMap c' y t) :=
      (AffineMap.apply_lineMap G.toAffineEquiv.toAffineMap c' y t).symm
    rw [h1, h2, G.symm_apply_apply, coneMoveCube_lineMap hy ht]

end AdmissiblePrescribable.RegNbhd
