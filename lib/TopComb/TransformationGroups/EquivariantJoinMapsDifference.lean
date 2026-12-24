module

public import TopComb.TransformationGroups.EquivariantJoinMapsBall

@[expose] public section

/-!
# The difference class of two maps on `D(n) × I`

Let `Φ` and `Φ'` be maps `D(n) × I → M` with the values `x` at the time `0` and `y` at the time `1`,
which agree on `S(n) × I`. A map `H` on `D(n) × [-1, 1] × I` *connects* `Φ` and `Φ'`
(`TopComb.Connects`) if it is `Φ` for `r = -1`, `Φ'` for `r = 1`, is independent of `r` on `S(n)`
and has the value `y` at the time `1`. Such a map exists, and the class in `π_{2n+1}(M, x)` of its
bottom map `(v, r) ↦ H(v, r, 0)` depends only on `Φ` and `Φ'`: it is the difference class of the
obstruction theory.

* `TopComb.exists_connects`: the existence.
* `TopComb.Connects.cls_eq`: the class is well defined.
* `TopComb.Connects.cls_mul`: the class is additive.
* `TopComb.Connects.smul`: the class is compatible with the action of a group `G` which acts on
  `D(n)` by scalars and on `M` with the fixed point `x`.
* `TopComb.Connects.cls_eq_cyclicProd`: if `Φ` is equivariant on `S(n) × I`, then the difference
  class `o` of `Φ` and of its transform by `g` satisfies `(g^{p-1} o) ⋯ (g o) o = 1` if `g^p = 1`.

This is used in the proof of G. E. Bredon, *Introduction to Compact Transformation Groups*, Theorem
VI.10.2 (p. 355), for `G = ℤ_p`.
-/

noncomputable section

open Metric Set Topology unitInterval

namespace TopComb

/-- The unit ball of `ℂⁿ × ℝ` for the maximum norm, that is, `D(n) × [-1, 1]`. -/
abbrev DiskCylinder (n : ℕ) : Type := closedBall (0 : EuclideanSpace ℂ (Fin n) × ℝ) 1

/-- The projection `D(n) × [-1, 1] → D(n)`. -/
def cylinderFst (n : ℕ) : C(DiskCylinder n, CDisk n) :=
  ⟨fun z => ⟨z.1.1, mem_closedBall_zero_iff.2
    ((norm_fst_le z.1).trans (mem_closedBall_zero_iff.1 z.2))⟩, by fun_prop⟩

theorem coe_cylinderFst {n : ℕ} (z : DiskCylinder n) :
    (cylinderFst n z : EuclideanSpace ℂ (Fin n)) = z.1.1 := rfl

theorem abs_cylinderSnd_le {n : ℕ} (z : DiskCylinder n) : |z.1.2| ≤ 1 :=
  (norm_snd_le z.1).trans (mem_closedBall_zero_iff.1 z.2)

theorem norm_cylinderFst_le {n : ℕ} (z : DiskCylinder n) : ‖z.1.1‖ ≤ 1 :=
  (norm_fst_le z.1).trans (mem_closedBall_zero_iff.1 z.2)

/-- A point of the boundary of `D(n) × [-1, 1]` lies on one of the two ends or on the side. -/
theorem cylinder_cases {n : ℕ} {z : EuclideanSpace ℂ (Fin n) × ℝ} (hz : ‖z‖ = 1) :
    z.2 = 1 ∨ z.2 = -1 ∨ ‖z.1‖ = 1 := by
  have h : max ‖z.1‖ |z.2| = 1 := hz
  rcases max_choice ‖z.1‖ |z.2| with h2 | h2
  · exact .inr (.inr (h2.symm.trans h))
  · exact ((abs_eq zero_le_one).1 (h2.symm.trans h)).imp id .inl

section Connects

variable {M : Type} [TopologicalSpace M] {n : ℕ} {x y : M}

/-- The map `H` on `D(n) × [-1, 1] × I` connects the maps `Φ` and `Φ'` on `D(n) × I`, relative to
the sides and to the value `y` at the time `1`. -/
structure Connects (y : M) (Φ Φ' : C(CDisk n × I, M)) (H : C(DiskCylinder n × I, M)) : Prop where
  left : ∀ z t, z.1.2 = -1 → H (z, t) = Φ (cylinderFst n z, t)
  right : ∀ z t, z.1.2 = 1 → H (z, t) = Φ' (cylinderFst n z, t)
  side : ∀ z t, ‖z.1.1‖ = 1 → H (z, t) = Φ (cylinderFst n z, t)
  one : ∀ z, H (z, 1) = y

/-- The conditions on maps on `D(n) × I` which are to be compared. -/
structure SameSides (x y : M) (Φ Φ' : C(CDisk n × I, M)) : Prop where
  zero : ∀ v, Φ (v, 0) = x
  one : ∀ v, Φ (v, 1) = y
  zero' : ∀ v, Φ' (v, 0) = x
  one' : ∀ v, Φ' (v, 1) = y
  side : ∀ (v : CDisk n) t, ‖(v : EuclideanSpace ℂ (Fin n))‖ = 1 → Φ (v, t) = Φ' (v, t)

/-- The product of the boundary of `D(n) × [-1, 1]` with the interval. -/
abbrev CylinderSides (n : ℕ) : Type := sphere (0 : EuclideanSpace ℂ (Fin n) × ℝ) 1 × I

/-- Two maps with the same sides are connected. -/
theorem exists_connects {Φ Φ' : C(CDisk n × I, M)} (h : SameSides x y Φ Φ') :
    ∃ H, Connects y Φ Φ' H := by
  classical
  let q : CylinderSides n → CDisk n × I := fun p =>
    (cylinderFst n ⟨p.1.1, sphere_subset_closedBall p.1.2⟩, p.2)
  have hq : Continuous q := by fun_prop
  let e : CylinderSides n → M := fun p => if p.1.1.2 = 1 then Φ' (q p) else Φ (q p)
  have he1 : ∀ p : CylinderSides n, p.1.1.2 = 1 → e p = Φ' (q p) := fun p hp => ite_eq_left hp
  have he2 : ∀ p : CylinderSides n, p.1.1.2 ≠ 1 → e p = Φ (q p) := fun p hp => ite_eq_right hp
  have he : Continuous e := by
    let A : Set (CylinderSides n) := {p | p.1.1.2 = 1}
    let B : Set (CylinderSides n) := {p | p.1.1.2 = -1} ∪ {p | ‖p.1.1.1‖ = 1}
    have hA : IsClosed A := isClosed_eq (by fun_prop) continuous_const
    have hB : IsClosed B :=
      (isClosed_eq (by fun_prop) continuous_const).union
        (isClosed_eq (by fun_prop) continuous_const)
    have hAB : A ∪ B = univ := eq_univ_of_forall fun p =>
      cylinder_cases (mem_sphere_zero_iff_norm.1 p.1.2)
    rw [← continuousOn_univ, ← hAB]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
    · exact (Φ'.continuous.comp hq).continuousOn.congr he1
    · refine (Φ.continuous.comp hq).continuousOn.congr fun p hp => ?_
      by_cases h1 : p.1.1.2 = 1
      · refine (he1 p h1).trans (h.side _ _ ?_).symm
        refine hp.resolve_left fun h2 => ?_
        have h3 : (1 : ℝ) = -1 := h1.symm.trans h2
        norm_num at h3
      · exact he2 p h1
  clear_value e
  let E : C(sphere (0 : EuclideanSpace ℂ (Fin n) × ℝ) 1 × I, M) := ⟨e, he⟩
  have hE : ∀ w, E (w, 1) = y := fun w => by
    by_cases hw : w.1.2 = 1
    · exact (he1 (w, 1) hw).trans (h.one' _)
    · exact (he2 (w, 1) hw).trans (h.one _)
  obtain ⟨H, hH, hH1⟩ := exists_ball_extension E hE
  have hn : ∀ z : DiskCylinder n, 1 ≤ ‖z.1.1‖ ∨ 1 ≤ |z.1.2| → ‖z.1‖ = 1 := fun z hz =>
    le_antisymm (mem_closedBall_zero_iff.1 z.2) (le_max_iff.2 hz)
  refine ⟨H, fun z t hz => ?_, fun z t hz => ?_, fun z t hz => ?_, hH1⟩
  · have h1 : z.1.2 ≠ 1 := by rw [hz]; norm_num
    exact (hH z (hn z (.inr (by rw [hz]; norm_num))) t).trans (he2 (⟨z.1, _⟩, t) h1)
  · exact (hH z (hn z (.inr (by rw [hz]; norm_num))) t).trans (he1 (⟨z.1, _⟩, t) hz)
  · refine (hH z (hn z (.inl hz.ge)) t).trans ?_
    by_cases h1 : z.1.2 = 1
    · exact (he1 (⟨z.1, _⟩, t) h1).trans (h.side (cylinderFst n z) t hz).symm
    · exact he2 (⟨z.1, _⟩, t) h1

variable {Φ Φ' Φ'' : C(CDisk n × I, M)} {H H' H'' : C(DiskCylinder n × I, M)}

theorem Connects.nullOutside (hH : Connects y Φ Φ' H) (h : SameSides x y Φ Φ') :
    NullOutside x (bottomMap H) := nullOutside_bottomMap fun z hz => by
  rcases cylinder_cases hz with h1 | h1 | h1
  · rw [hH.right z 0 h1, h.zero']
  · rw [hH.left z 0 h1, h.zero]
  · rw [hH.side z 0 h1, h.zero]

/-- **The difference class is well defined.** -/
theorem Connects.cls_eq (hH : Connects y Φ Φ' H) (hH' : Connects y Φ Φ' H')
    (h : SameSides x y Φ Φ') :
    (complexRealCoord n).cls _ (hH.nullOutside h) =
      (complexRealCoord n).cls _ (hH'.nullOutside h) := by
  refine (complexRealCoord n).cls_eq_of_nullHomotopic _ _
    (nullHomotopic_bottomMap (fun z hz => ?_) (fun z hz t => ?_) fun z => ?_)
  · rcases cylinder_cases hz with h1 | h1 | h1
    · rw [hH.right z 0 h1, h.zero']
    · rw [hH.left z 0 h1, h.zero]
    · rw [hH.side z 0 h1, h.zero]
  · rcases cylinder_cases hz with h1 | h1 | h1
    · rw [hH.right z t h1, hH'.right z t h1]
    · rw [hH.left z t h1, hH'.left z t h1]
    · rw [hH.side z t h1, hH'.side z t h1]
  · rw [hH.one, hH'.one]

theorem bottomMap_mk (H : C(DiskCylinder n × I, M)) {z : EuclideanSpace ℂ (Fin n) × ℝ}
    (hz : ‖z‖ ≤ 1) : bottomMap H z = H (⟨z, mem_closedBall_zero_iff.2 hz⟩, 0) :=
  bottomMap_coe H ⟨z, _⟩

/-- **The difference class is additive.** -/
theorem Connects.cls_mul (hH : Connects y Φ Φ' H) (hH' : Connects y Φ' Φ'' H')
    (hH'' : Connects y Φ Φ'' H'') (h : SameSides x y Φ Φ') (h' : SameSides x y Φ' Φ'')
    (h'' : SameSides x y Φ Φ'') : (complexRealCoord n).cls _ (hH''.nullOutside h'') =
      (complexRealCoord n).cls _ (hH'.nullOutside h') *
        (complexRealCoord n).cls _ (hH.nullOutside h) := by
  classical
  set κ := complexRealCoord n
  -- the two halves
  let c : ℝ → DiskCylinder n → ℝ := fun s z => max (-1) (min 1 (2 * z.1.2 + s))
  let e : ℝ → C(DiskCylinder n, DiskCylinder n) := fun s =>
    ⟨fun z => ⟨(z.1.1, c s z), mem_closedBall_zero_iff.2 (max_le (norm_cylinderFst_le z)
      (abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩))⟩, by fun_prop⟩
  have he1 : ∀ z : DiskCylinder n, 0 ≤ z.1.2 → (e 1 z).1.2 = 1 := fun z hz => by
    change max (-1) (min 1 (2 * z.1.2 + 1)) = 1
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  have he2 : ∀ z : DiskCylinder n, z.1.2 ≤ 0 → (e (-1) z).1.2 = -1 := fun z hz => by
    change max (-1) (min 1 (2 * z.1.2 + -1)) = -1
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have he1' : ∀ z : DiskCylinder n, z.1.2 ≤ 0 → (e 1 z).1.2 = 2 * z.1.2 + 1 := fun z hz => by
    change max (-1) (min 1 (2 * z.1.2 + 1)) = _
    rw [min_eq_right (by linarith),
      max_eq_right (by linarith [(abs_le.1 (abs_cylinderSnd_le z)).1])]
  have he2' : ∀ z : DiskCylinder n, 0 ≤ z.1.2 → (e (-1) z).1.2 = 2 * z.1.2 - 1 := fun z hz => by
    change max (-1) (min 1 (2 * z.1.2 + -1)) = _
    rw [min_eq_right (by linarith [(abs_le.1 (abs_cylinderSnd_le z)).2]),
      max_eq_right (by linarith)]
    ring
  have hef : ∀ s z, cylinderFst n (e s z) = cylinderFst n z := fun _ _ => rfl
  let k : DiskCylinder n × I → M := fun p =>
    if p.1.1.2 ≤ 0 then H (e 1 p.1, p.2) else H' (e (-1) p.1, p.2)
  have hk : Continuous k := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
      fun p hp => ?_
    rw [hH.right _ _ (he1 _ hp.ge), hH'.left _ _ (he2 _ hp.le), hef, hef]
  have hk1 : ∀ z t, z.1.2 ≤ 0 → k (z, t) = H (e 1 z, t) := fun z t hz => ite_eq_left hz
  have hk2 : ∀ z t, 0 ≤ z.1.2 → k (z, t) = H' (e (-1) z, t) := fun z t hz => by
    rcases hz.eq_or_lt with h0 | h0
    · rw [hk1 z t h0.ge, hH.right _ _ (he1 _ hz), hH'.left _ _ (he2 _ h0.ge), hef, hef]
    · exact ite_eq_right (not_le.2 h0)
  let K : C(DiskCylinder n × I, M) := ⟨k, hk⟩
  have hK : Connects y Φ Φ'' K := by
    refine ⟨fun z t hz => ?_, fun z t hz => ?_, fun z t hz => ?_, fun z => ?_⟩
    · refine (hk1 z t (by rw [hz]; norm_num)).trans ?_
      rw [hH.left _ _ ((he1' z (by rw [hz]; norm_num)).trans (by rw [hz]; norm_num)), hef]
    · refine (hk2 z t (by rw [hz]; norm_num)).trans ?_
      rw [hH'.right _ _ ((he2' z (by rw [hz]; norm_num)).trans (by rw [hz]; norm_num)), hef]
    · rcases le_total z.1.2 0 with h1 | h1
      · refine (hk1 z t h1).trans ?_
        rw [hH.side (e 1 z) t hz, hef]
      · refine (hk2 z t h1).trans ?_
        rw [hH'.side (e (-1) z) t hz, hef, h.side (cylinderFst n z) t hz]
    · rcases le_total z.1.2 0 with h1 | h1
      · exact (hk1 z 1 h1).trans (hH.one _)
      · exact (hk2 z 1 h1).trans (hH'.one _)
  rw [hH''.cls_eq hK h'']
  -- the bottom map of the union
  let a : ℝ → C(EuclideanSpace ℂ (Fin n) × ℝ, EuclideanSpace ℂ (Fin n) × ℝ) := fun s =>
    ⟨fun z => (z.1, 2 * z.2 + s), by fun_prop⟩
  let l₁ : C(EuclideanSpace ℂ (Fin n) × ℝ, M) := (bottomMap H).comp (a 1)
  let l₂ : C(EuclideanSpace ℂ (Fin n) × ℝ, M) := (bottomMap H').comp (a (-1))
  have hb := hH.nullOutside h
  have hb' := hH'.nullOutside h'
  have hK0 := hK.nullOutside h''
  have hA : ∀ s : ℝ, |s| = 1 → ∀ (t : I) (z : EuclideanSpace ℂ (Fin n) × ℝ), 1 ≤ ‖z‖ →
      1 ≤ ‖((z.1, z.2 + (t : ℝ) * (z.2 + s)) : EuclideanSpace ℂ (Fin n) × ℝ)‖ :=
    fun s hs t z hz => by
      rcases le_max_iff.1 hz with h1 | h1
      · exact le_max_iff.2 (.inl h1)
      · refine le_max_iff.2 (.inr (le_abs.2 ?_))
        rcases (abs_eq zero_le_one).1 hs with rfl | rfl <;> rcases le_abs.1 h1 with h2 | h2
        · exact .inl (by nlinarith [t.2.1])
        · exact .inr (by nlinarith [t.2.1])
        · exact .inl (by nlinarith [t.2.1])
        · exact .inr (by nlinarith [t.2.1])
  have hhom : ∀ (s : ℝ) (_ : |s| = 1) (l : C(EuclideanSpace ℂ (Fin n) × ℝ, M)),
      NullOutside x l → NullHomotopic x l (l.comp (a s)) := fun s hs l hl => by
    refine nullHomotopic_comp l ⟨fun p => (p.2.1, p.2.2 + (p.1 : ℝ) * (p.2.2 + s)), by fun_prop⟩
      (fun t z hz => hl _ (hA s hs t z hz)) (fun z => ?_) fun z => ?_
    · change _ = l (z.1, z.2 + ((0 : I) : ℝ) * (z.2 + s))
      rw [Icc.coe_zero, zero_mul, add_zero]
    · change l (z.1, 2 * z.2 + s) = l (z.1, z.2 + ((1 : I) : ℝ) * (z.2 + s))
      rw [Icc.coe_one, one_mul, two_mul, add_assoc]
  have hl₁ : NullOutside x l₁ := by
    obtain ⟨L, -, hL1, hL⟩ := hhom 1 (by norm_num) _ hb
    exact fun z hz => (hL1 z).symm.trans (hL 1 z hz)
  have hl₂ : NullOutside x l₂ := by
    obtain ⟨L, -, hL1, hL⟩ := hhom (-1) (by norm_num) _ hb'
    exact fun z hz => (hL1 z).symm.trans (hL 1 z hz)
  rw [κ.cls_eq_of_nullHomotopic hb hl₁ (hhom 1 (by norm_num) _ hb),
    κ.cls_eq_of_nullHomotopic hb' hl₂ (hhom (-1) (by norm_num) _ hb')]
  refine κ.cls_union hK0 hl₁ hl₂ 0 (c := 0) (by norm_num) (by norm_num) (fun z hz => ?_)
    (fun z hz => ?_) (fun z hz => ?_) fun z hz => ?_
  · replace hz : z.2 ≤ 0 := hz
    rcases le_total ‖z‖ 1 with h1 | h1
    · rw [bottomMap_mk K h1]
      refine (hk1 _ 0 hz).trans ?_
      refine (bottomMap_coe H (e 1 ⟨z, mem_closedBall_zero_iff.2 h1⟩)).symm.trans ?_
      exact congrArg (bottomMap H) (Prod.ext rfl (he1' ⟨z, mem_closedBall_zero_iff.2 h1⟩ hz))
    · rw [hK0 z h1, hl₁ z h1]
  · replace hz : 0 ≤ z.2 := hz
    rcases le_total ‖z‖ 1 with h1 | h1
    · rw [bottomMap_mk K h1]
      refine (hk2 _ 0 hz).trans ?_
      refine (bottomMap_coe H' (e (-1) ⟨z, mem_closedBall_zero_iff.2 h1⟩)).symm.trans ?_
      refine congrArg (bottomMap H') (Prod.ext rfl ?_)
      exact (he2' ⟨z, mem_closedBall_zero_iff.2 h1⟩ hz).trans (sub_eq_add_neg _ _)
    · rw [hK0 z h1, hl₂ z h1]
  · replace hz : 0 ≤ z.2 := hz
    refine hb _ (le_max_iff.2 (.inr (le_abs.2 (.inl ?_))))
    change 1 ≤ 2 * z.2 + 1
    linarith
  · replace hz : z.2 ≤ 0 := hz
    refine hb' _ (le_max_iff.2 (.inr (le_abs.2 (.inr ?_))))
    change 1 ≤ -(2 * z.2 + -1)
    linarith

end Connects

/-! ### The action of a group -/

section Action

variable {G M : Type} [Group G] [TopologicalSpace M] [MulAction G M] [ContinuousConstSMul G M]
  {n : ℕ} {x y : M} {Φ Φ' : C(CDisk n × I, M)} {H : C(DiskCylinder n × I, M)}

/-- The transform `(v, t) ↦ g Φ(u(g)⁻¹ v, t)` of a map on `D(n) × I`. -/
def gTwist (u : G →* UnitC) (g : G) (Φ : C(CDisk n × I, M)) : C(CDisk n × I, M) :=
  ⟨fun p => g • Φ (u g⁻¹ • p.1, p.2), (Φ.continuous.comp (by fun_prop)).const_smul g⟩

theorem gTwist_apply (u : G →* UnitC) (g : G) (Φ : C(CDisk n × I, M)) (v : CDisk n) (t : I) :
    gTwist u g Φ (v, t) = g • Φ (u g⁻¹ • v, t) := rfl

theorem gTwist_one (u : G →* UnitC) (Φ : C(CDisk n × I, M)) : gTwist u 1 Φ = Φ := by
  ext ⟨v, t⟩
  rw [gTwist_apply, one_smul, inv_one, map_one, one_smul]

theorem gTwist_mul (u : G →* UnitC) (g h : G) (Φ : C(CDisk n × I, M)) :
    gTwist u (g * h) Φ = gTwist u g (gTwist u h Φ) := by
  ext ⟨v, t⟩
  rw [gTwist_apply, gTwist_apply, gTwist_apply, mul_smul, smul_smul_disk, ← map_mul, mul_inv_rev]

/-- The transforms of a map which is equivariant on the sides have the same sides. -/
theorem sameSides_gTwist {u : G →* UnitC} (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y)
    (h0 : ∀ v, Φ (v, 0) = x) (h1 : ∀ v, Φ (v, 1) = y)
    (hΦ : ∀ (g : G) (v : CDisk n) t, ‖(v : EuclideanSpace ℂ (Fin n))‖ = 1 →
      Φ (u g • v, t) = g • Φ (v, t)) (g h : G) : SameSides x y (gTwist u g Φ) (gTwist u h Φ) := by
  have h2 : ∀ (g : G) (v : CDisk n) t, ‖(v : EuclideanSpace ℂ (Fin n))‖ = 1 →
      gTwist u g Φ (v, t) = Φ (v, t) := fun g v t hv => by
    rw [gTwist_apply, hΦ _ _ _ hv, smul_inv_smul]
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_, fun v t hv => ?_⟩
  · rw [gTwist_apply, h0, hx]
  · rw [gTwist_apply, h1, hy]
  · rw [gTwist_apply, h0, hx]
  · rw [gTwist_apply, h1, hy]
  · rw [h2 g v t hv, h2 h v t hv]

/-- **The difference class is compatible with the action.** -/
theorem Connects.smul (hH : Connects y Φ Φ' H) (h : SameSides x y Φ Φ') (u : G →* UnitC)
    (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) (g : G)
    (h' : SameSides x y (gTwist u g Φ) (gTwist u g Φ')) :
    ∃ (H' : C(DiskCylinder n × I, M)) (hH' : Connects y (gTwist u g Φ) (gTwist u g Φ') H'),
      (complexRealCoord n).cls _ (hH'.nullOutside h') =
        smulHom _ hx g ((complexRealCoord n).cls _ (hH.nullOutside h)) := by
  set κ := complexRealCoord n
  have hn : ∀ v : EuclideanSpace ℂ (Fin n), ‖((u g⁻¹ : UnitC) : ℂ) • v‖ = ‖v‖ := fun v => by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 (u g⁻¹).2, one_mul]
  have hn2 : ∀ z : EuclideanSpace ℂ (Fin n) × ℝ,
      ‖((((u g⁻¹ : UnitC) : ℂ) • z.1, z.2) : EuclideanSpace ℂ (Fin n) × ℝ)‖ = ‖z‖ := fun z =>
    congrArg (max · ‖z.2‖) (hn z.1)
  let ρ : C(DiskCylinder n, DiskCylinder n) :=
    ⟨fun z => ⟨(((u g⁻¹ : UnitC) : ℂ) • z.1.1, z.1.2), mem_closedBall_zero_iff.2
      ((hn2 z.1).trans_le (mem_closedBall_zero_iff.1 z.2))⟩, by fun_prop⟩
  let H' : C(DiskCylinder n × I, M) :=
    ⟨fun p => g • H (ρ p.1, p.2), (H.continuous.comp (by fun_prop)).const_smul g⟩
  have hH' : Connects y (gTwist u g Φ) (gTwist u g Φ') H' :=
    ⟨fun z t hz => congrArg (g • ·) (hH.left (ρ z) t hz),
      fun z t hz => congrArg (g • ·) (hH.right (ρ z) t hz),
      fun z t hz => congrArg (g • ·) (hH.side (ρ z) t ((hn _).trans hz)),
      fun z => (congrArg (g • ·) (hH.one _)).trans (hy g)⟩
  refine ⟨H', hH', ?_⟩
  have hb := hH.nullOutside h
  let gb : C(EuclideanSpace ℂ (Fin n) × ℝ, M) :=
    ⟨fun v => g • bottomMap H v, (bottomMap H).continuous.const_smul g⟩
  have hgb : NullOutside x gb := fun v hv => (congrArg (g • ·) (hb v hv)).trans (hx g)
  have h2 : NullHomotopic x gb (bottomMap H') := by
    refine hgb.nullHomotopic_rotate_fst (u g⁻¹) fun v r => ?_
    change g • H (ρ (ballRetraction _ (v, r)), 0) = g • H (ballRetraction _ _, 0)
    refine congrArg (fun z => g • H (z, 0)) (Subtype.ext ?_)
    rw [coe_ballRetraction, hn2 (v, r)]
    exact Prod.ext (smul_comm _ _ _) rfl
  rw [← κ.cls_eq_of_nullHomotopic hgb (hH'.nullOutside h') h2]
  exact κ.mapHom_cls ⟨fun z => g • z, continuous_const_smul g⟩ (hx g) hb hgb fun _ => rfl

/-- The element `(φ^{l-1} a) ⋯ (φ a) a`, for an endomorphism `φ` of a group. -/
def cyclicProd {A : Type*} [Group A] (φ : Monoid.End A) (a : A) : ℕ → A
  | 0 => 1
  | l + 1 => (φ ^ l) a * cyclicProd φ a l

/-- **The cocycle condition**: let `Φ` be equivariant on the sides, `g ∈ G`, and let `o` be the
difference class of `Φ` and its transform by `g`. The difference class of `Φ` and its transform by
`gˡ` is `(g^{l-1} o) ⋯ (g o) o`. -/
theorem Connects.cls_eq_cyclicProd {u : G →* UnitC} (hx : ∀ g : G, g • x = x)
    (hy : ∀ g : G, g • y = y) (h0 : ∀ v, Φ (v, 0) = x) (h1 : ∀ v, Φ (v, 1) = y)
    (hΦ : ∀ (g : G) (v : CDisk n) t, ‖(v : EuclideanSpace ℂ (Fin n))‖ = 1 →
      Φ (u g • v, t) = g • Φ (v, t)) (g : G)
    (hH : Connects y (gTwist u 1 Φ) (gTwist u g Φ) H) (l : ℕ) :
    ∀ (H' : C(DiskCylinder n × I, M)) (hH' : Connects y (gTwist u 1 Φ) (gTwist u (g ^ l) Φ) H'),
      (complexRealCoord n).cls _ (hH'.nullOutside (sameSides_gTwist hx hy h0 h1 hΦ 1 (g ^ l))) =
        cyclicProd (smulMonoidHom _ hx g)
          ((complexRealCoord n).cls _ (hH.nullOutside
            (sameSides_gTwist hx hy h0 h1 hΦ 1 g))) l := by
  have hS := sameSides_gTwist hx hy h0 h1 hΦ
  induction l with
  | zero =>
    intro H' hH'
    have h2 : ∀ (g' : G) (_ : g' = 1) (hH' : Connects y (gTwist u 1 Φ) (gTwist u g' Φ) H'),
        (complexRealCoord n).cls _ (hH'.nullOutside (hS 1 g')) = 1 := by
      rintro g' rfl hH'
      exact mul_eq_left.1 (hH'.cls_mul hH' hH' (hS _ _) (hS _ _) (hS _ _)).symm
    exact h2 _ (pow_zero g) hH'
  | succ l ih =>
    intro H' hH'
    obtain ⟨L, hL⟩ := exists_connects (hS 1 (g ^ l))
    have h2 : ∀ (g₁ g₂ : G) (e₁ : g₁ = g ^ l * 1) (e₂ : g₂ = g ^ l * g)
        (hL : Connects y (gTwist u 1 Φ) (gTwist u g₁ Φ) L)
        (hH' : Connects y (gTwist u 1 Φ) (gTwist u g₂ Φ) H'),
        (complexRealCoord n).cls _ (hH'.nullOutside (hS 1 g₂)) =
          smulHom _ hx (g ^ l) ((complexRealCoord n).cls _ (hH.nullOutside (hS 1 g))) *
            (complexRealCoord n).cls _ (hL.nullOutside (hS 1 g₁)) := by
      rintro g₁ g₂ rfl rfl hL hH'
      have h3 : SameSides x y (gTwist u (g ^ l) (gTwist u 1 Φ))
          (gTwist u (g ^ l) (gTwist u g Φ)) := by
        rw [← gTwist_mul, ← gTwist_mul]
        exact hS _ _
      obtain ⟨K, hK, hK'⟩ := hH.smul (hS 1 g) u hx hy (g ^ l) h3
      rw [← hK']
      have h4 : ∀ (A B : C(CDisk n × I, M)) (_ : A = gTwist u (g ^ l * 1) Φ)
          (_ : B = gTwist u (g ^ l * g) Φ) (h5 : SameSides x y A B) (hK : Connects y A B K),
          (complexRealCoord n).cls _ (hH'.nullOutside (hS 1 (g ^ l * g))) =
            (complexRealCoord n).cls _ (hK.nullOutside h5) *
              (complexRealCoord n).cls _ (hL.nullOutside (hS 1 (g ^ l * 1))) := by
        rintro A B rfl rfl h5 hK
        exact hL.cls_mul hK hH' (hS _ _) h5 (hS _ _)
      exact h4 _ _ (gTwist_mul u _ _ Φ).symm (gTwist_mul u _ _ Φ).symm h3 hK
    rw [h2 _ _ (mul_one _).symm (pow_succ g l) hL hH', ih L hL]
    change _ = ((smulMonoidHom _ hx g) ^ l) _ * _
    rw [← map_pow]
    rfl

end Action

end TopComb
