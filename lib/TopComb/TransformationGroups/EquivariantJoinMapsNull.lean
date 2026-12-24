module

public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Homotopy groups by maps which are constant outside the unit ball

Let `V` be a real normed space of dimension `m` and `x` a point of a space `M`. The elements of
`π_m(M, x)` are described by the maps `l : V → M` with `l(v) = x` for `‖v‖ ≥ 1`
(`TopComb.NullOutside`), up to homotopies through such maps (`TopComb.NullHomotopic`). The
identification depends on linear coordinates `κ : V ≃ ℝ^ι` with `‖κ v‖ ≤ ‖v‖` for the maximum norm
of `ℝ^ι` (`TopComb.CubeCoord`), and the class of `l` is `TopComb.CubeCoord.cls`.

* `TopComb.CubeCoord.cls_eq_iff`: two maps have the same class if and only if they are homotopic
  through maps which are constant outside the unit ball.
* `TopComb.CubeCoord.exists_cls_eq`: each element of the homotopy group is the class of a map.
* `TopComb.CubeCoord.cls_union`: if a hyperplane `κ_j = c` separates the supports of `l₁` and `l₂`,
  then the class of their union is the product of their classes.
* `TopComb.CubeCoord.cls_reflect`: the reflection in a coordinate hyperplane gives the inverse.

These are elementary facts on homotopy groups, used in the construction of equivariant maps in
G. E. Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.10.2 (p. 355).
-/

noncomputable section

open Set Topology unitInterval

namespace TopComb

variable {V M : Type*} [NormedAddCommGroup V] [TopologicalSpace M]

/-- The map `l` is constant with value `x` outside the open unit ball. -/
def NullOutside (x : M) (l : C(V, M)) : Prop := ∀ v, 1 ≤ ‖v‖ → l v = x

/-- Two maps are homotopic through maps which are constant with value `x` outside the open unit
ball. -/
def NullHomotopic (x : M) (l l' : C(V, M)) : Prop :=
  ∃ K : C(I × V, M), (∀ v, K (0, v) = l v) ∧ (∀ v, K (1, v) = l' v) ∧
    ∀ t v, 1 ≤ ‖v‖ → K (t, v) = x

section Homotopic

variable {x : M} {l l' l'' : C(V, M)}

theorem NullHomotopic.symm (h : NullHomotopic x l l') : NullHomotopic x l' l := by
  obtain ⟨K, h0, h1, h2⟩ := h
  exact ⟨K.comp ⟨fun p => (σ p.1, p.2), by fun_prop⟩,
    fun v => (congrArg (fun t => K (t, v)) symm_zero).trans (h1 v),
    fun v => (congrArg (fun t => K (t, v)) symm_one).trans (h0 v), fun t v hv => h2 _ v hv⟩

theorem NullHomotopic.trans (h : NullHomotopic x l l') (h' : NullHomotopic x l' l'') :
    NullHomotopic x l l'' := by
  obtain ⟨K, h0, h1, h2⟩ := h
  obtain ⟨K', h0', h1', h2'⟩ := h'
  let H : l.Homotopy l' := ⟨K, h0, h1⟩
  let H' : l'.Homotopy l'' := ⟨K', h0', h1'⟩
  refine ⟨(H.trans H').toContinuousMap, (H.trans H').map_zero_left, (H.trans H').map_one_left,
    fun t v hv => ?_⟩
  refine ((H.trans_apply H' (t, v)).trans ?_)
  split_ifs
  · exact h2 _ v hv
  · exact h2' _ v hv

/-- Composition with a homotopy of maps of `V`. -/
theorem nullHomotopic_comp (l : C(V, M)) (A : C(I × V, V))
    (hA : ∀ t v, 1 ≤ ‖v‖ → l (A (t, v)) = x) {l₀ l₁ : C(V, M)} (h0 : ∀ v, l₀ v = l (A (0, v)))
    (h1 : ∀ v, l₁ v = l (A (1, v))) : NullHomotopic x l₀ l₁ :=
  ⟨l.comp A, fun v => (h0 v).symm, fun v => (h1 v).symm, hA⟩

/-- A map which is constant outside the unit ball may be shrunk to a smaller ball. -/
theorem NullOutside.nullHomotopic_scale [NormedSpace ℝ V] (hl : NullOutside x l) {R : ℝ}
    (hR : 1 ≤ R) {l₁ : C(V, M)} (h1 : ∀ v, l₁ v = l (R • v)) : NullHomotopic x l l₁ := by
  refine nullHomotopic_comp l ⟨fun p => (1 + (p.1 : ℝ) * (R - 1)) • p.2, by fun_prop⟩
    (fun t v hv => hl _ ?_) (fun v => ?_) fun v => ?_
  · change 1 ≤ ‖(1 + (t : ℝ) * (R - 1)) • v‖
    have h2 : 0 ≤ (t : ℝ) * (R - 1) := mul_nonneg t.2.1 (by linarith)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    nlinarith
  · change l v = l ((1 + ((0 : I) : ℝ) * (R - 1)) • v)
    rw [Icc.coe_zero, zero_mul, add_zero, one_smul]
  · change l₁ v = l ((1 + ((1 : I) : ℝ) * (R - 1)) • v)
    rw [h1, Icc.coe_one, one_mul, add_sub_cancel]

end Homotopic

/-- Linear coordinates of a real normed space with coordinate functions of norm at most one. -/
structure CubeCoord (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (ι : Type*)
    [Fintype ι] where
  /-- The coordinate isomorphism. -/
  equiv : V ≃L[ℝ] (ι → ℝ)
  /-- The coordinates are bounded by the norm. -/
  norm_le : ∀ v, ‖equiv v‖ ≤ ‖v‖

/-! ### The space `ℝ^ι` -/

section Cube

variable {ι : Type*} [Fintype ι] {x : M}

/-- The map of the cube `[0, 1]^ι` onto the cube `[-1, 1]^ι`. -/
def cubeToBall : C(ι → I, ι → ℝ) := ⟨fun t i => 2 * (t i : ℝ) - 1, by fun_prop⟩

/-- The map of `ℝ^ι` onto the cube `[0, 1]^ι` which is inverse to `cubeToBall` on `[-1, 1]^ι`. -/
def ballToCube : C(ι → ℝ, ι → I) :=
  ⟨fun v i => projIcc 0 1 zero_le_one ((v i + 1) / 2),
    continuous_pi fun _ => continuous_projIcc.comp (by fun_prop)⟩

theorem cubeToBall_ballToCube {v : ι → ℝ} (hv : ‖v‖ ≤ 1) : cubeToBall (ballToCube v) = v := by
  funext i
  have h := abs_le.1 ((norm_le_pi_norm v i).trans hv)
  change 2 * (projIcc (0 : ℝ) 1 zero_le_one ((v i + 1) / 2) : ℝ) - 1 = v i
  rw [projIcc_of_mem zero_le_one ⟨by linarith [h.1], by linarith [h.2]⟩]
  ring

omit [Fintype ι] in
theorem ballToCube_cubeToBall (t : ι → I) : ballToCube (cubeToBall t) = t := by
  funext i
  change projIcc (0 : ℝ) 1 zero_le_one ((2 * (t i : ℝ) - 1 + 1) / 2) = t i
  rw [show (2 * (t i : ℝ) - 1 + 1) / 2 = t i by ring]
  exact projIcc_val _ _

theorem one_le_norm_cubeToBall {t : ι → I} (ht : t ∈ Cube.boundary ι) : 1 ≤ ‖cubeToBall t‖ := by
  obtain ⟨i, hi⟩ := ht
  refine le_trans ?_ (norm_le_pi_norm (cubeToBall t) i)
  change 1 ≤ |2 * (t i : ℝ) - 1|
  rcases hi with hi | hi <;> rw [hi] <;> norm_num

theorem exists_one_le_abs {v : ι → ℝ} (hv : 1 ≤ ‖v‖) : ∃ i, 1 ≤ |v i| := by
  by_contra! h
  exact absurd hv (not_le.2 ((pi_norm_lt_iff zero_lt_one).2 h))

theorem ballToCube_mem_boundary {v : ι → ℝ} (hv : 1 ≤ ‖v‖) :
    ballToCube v ∈ Cube.boundary ι := by
  obtain ⟨i, hi⟩ := exists_one_le_abs hv
  refine ⟨i, ?_⟩
  change projIcc (0 : ℝ) 1 zero_le_one ((v i + 1) / 2) = 0 ∨
    projIcc (0 : ℝ) 1 zero_le_one ((v i + 1) / 2) = 1
  rcases le_abs.1 hi with h | h
  · exact .inr (projIcc_of_right_le _ (by linarith))
  · exact .inl (projIcc_of_le_left _ (by linarith))

/-- The generalized loop given by a map on `ℝ^ι` which is constant outside the unit ball. -/
def nullLoop (l : C(ι → ℝ, M)) (hl : NullOutside x l) : GenLoop ι M x :=
  ⟨l.comp cubeToBall, fun _ ht => hl _ (one_le_norm_cubeToBall ht)⟩

theorem nullLoop_apply (l : C(ι → ℝ, M)) (hl : NullOutside x l) (t : ι → I) :
    nullLoop l hl t = l (cubeToBall t) := rfl

theorem nullLoop_homotopic_iff {l l' : C(ι → ℝ, M)} (hl : NullOutside x l)
    (hl' : NullOutside x l') :
    GenLoop.Homotopic (nullLoop l hl) (nullLoop l' hl') ↔ NullHomotopic x l l' := by
  constructor
  · rintro ⟨H⟩
    have h : ∀ (l : C(ι → ℝ, M)) (hl : NullOutside x l) v,
        nullLoop l hl (ballToCube v) = l v := fun l hl v => by
      rcases le_total ‖v‖ 1 with hv | hv
      · rw [nullLoop_apply, cubeToBall_ballToCube hv]
      · rw [hl v hv]
        exact (nullLoop l hl).2 _ (ballToCube_mem_boundary hv)
    refine ⟨H.toContinuousMap.comp ⟨fun p => (p.1, ballToCube p.2), by fun_prop⟩,
      fun v => (H.apply_zero _).trans (h l hl v), fun v => (H.apply_one _).trans (h l' hl' v),
      fun t v hv => ?_⟩
    exact (H.eq_fst t (ballToCube_mem_boundary hv)).trans
      ((nullLoop l hl).2 _ (ballToCube_mem_boundary hv))
  · rintro ⟨K, h0, h1, h2⟩
    exact ⟨⟨⟨K.comp ⟨fun p => (p.1, cubeToBall p.2), by fun_prop⟩, fun t => h0 _, fun t => h1 _⟩,
      fun t s hs => (h2 t _ (one_le_norm_cubeToBall hs)).trans
        (hl _ (one_le_norm_cubeToBall hs)).symm⟩⟩

theorem exists_nullLoop_eq (f : GenLoop ι M x) :
    ∃ (l : C(ι → ℝ, M)) (hl : NullOutside x l), nullLoop l hl = f := by
  refine ⟨f.1.comp ballToCube, fun v hv => f.2 _ (ballToCube_mem_boundary hv),
    GenLoop.ext _ _ fun t => ?_⟩
  exact congrArg f (ballToCube_cubeToBall t)

variable [DecidableEq ι]

theorem symmAt_nullLoop {l l' : C(ι → ℝ, M)} (hl : NullOutside x l) (hl' : NullOutside x l') (j : ι)
    (h : ∀ v, l' v = l (Function.update v j (-v j))) :
    GenLoop.symmAt j (nullLoop l hl) = nullLoop l' hl' := by
  refine GenLoop.ext _ _ fun t => ?_
  rw [nullLoop_apply, h]
  refine congrArg l (funext fun i => ?_)
  change 2 * ((if i = j then σ (t j) else t i : I) : ℝ) - 1 =
    Function.update (cubeToBall t) j (-(2 * (t j : ℝ) - 1)) i
  by_cases hi : i = j
  · subst hi
    rw [ite_eq_left rfl, Function.update_self, coe_symm_eq]
    ring
  · rw [ite_eq_right hi, Function.update_of_ne hi]
    rfl

theorem nullLoop_union {U l₁ l₂ : C(ι → ℝ, M)} (hU : NullOutside x U) (h₁ : NullOutside x l₁)
    (h₂ : NullOutside x l₂) (j : ι) {c : ℝ} (hc : -1 ≤ c) (hc' : c ≤ 1)
    (hU₁ : ∀ v, v j ≤ c → U v = l₁ v) (hU₂ : ∀ v, c ≤ v j → U v = l₂ v)
    (hl₁ : ∀ v, c ≤ v j → l₁ v = x) (hl₂ : ∀ v, v j ≤ c → l₂ v = x) :
    GenLoop.Homotopic (nullLoop U hU) (GenLoop.transAt j (nullLoop l₁ h₁) (nullLoop l₂ h₂)) := by
  let k (p : I × (ι → ℝ)) : M := if p.2 j ≤ (1 - p.1) * c then
    l₁ (Function.update p.2 j (p.2 j + p.1 * (p.2 j + 1))) else
    l₂ (Function.update p.2 j (p.2 j + p.1 * (p.2 j - 1)))
  have hk : Continuous k := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_
    rintro ⟨s, v⟩ h
    replace h : v j = (1 - s) * c := h
    have hs := s.2.1
    have hs' := s.2.2
    have h3 : (0 : ℝ) ≤ 1 - s * c := by nlinarith
    have h4 : (0 : ℝ) ≤ 1 + s * c := by nlinarith
    change l₁ (Function.update v j (v j + s * (v j + 1))) =
      l₂ (Function.update v j (v j + s * (v j - 1)))
    rw [hl₁, hl₂]
    · rw [Function.update_self, h]
      nlinarith [mul_nonneg hs h4]
    · rw [Function.update_self, h]
      nlinarith [mul_nonneg hs h3]
  have hK : ∀ s v, 1 ≤ ‖v‖ → k (s, v) = x := fun s v hv => by
    obtain ⟨i, hi⟩ := exists_one_le_abs hv
    have hs := s.2.1
    have hs' := s.2.2
    have key : ∀ e : ℝ, (i = j → 1 ≤ |e|) → 1 ≤ ‖Function.update v j e‖ := fun e he => by
      refine le_trans ?_ (norm_le_pi_norm (Function.update v j e) i)
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self]
        exact he rfl
      · rw [Function.update_of_ne hij]
        exact hi
    change (if v j ≤ (1 - s) * c then _ else _) = x
    split_ifs with h
    · by_cases hij : i = j
      · subst hij
        rcases le_abs.1 hi with h1 | h1
        · refine hl₁ _ ?_
          rw [Function.update_self]
          nlinarith
        · refine h₁ _ (key _ fun _ => le_abs.2 (.inr ?_))
          nlinarith
      · exact h₁ _ (key _ fun h => absurd h hij)
    · by_cases hij : i = j
      · subst hij
        rcases le_abs.1 hi with h1 | h1
        · refine h₂ _ (key _ fun _ => le_abs.2 (.inl ?_))
          nlinarith
        · refine absurd ?_ h
          nlinarith
      · exact h₂ _ (key _ fun h => absurd h hij)
  have h0 : ∀ v, k (0, v) = U v := fun v => by
    change (if v j ≤ (1 - ((0 : I) : ℝ)) * c then _ else _) = _
    rw [Icc.coe_zero, sub_zero, one_mul]
    split_ifs with h
    · simp only [zero_mul, add_zero, Function.update_eq_self]
      exact (hU₁ v h).symm
    · simp only [zero_mul, add_zero, Function.update_eq_self]
      exact (hU₂ v (le_of_not_ge h)).symm
  have hu : ∀ (t : ι → I) (e : I), cubeToBall (Function.update t j e) =
      Function.update (cubeToBall t) j (2 * (e : ℝ) - 1) := fun t e => by
    funext i
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self]
      change 2 * ((Function.update t i e i : I) : ℝ) - 1 = _
      rw [Function.update_self]
    · rw [Function.update_of_ne hij]
      change 2 * ((Function.update t j e i : I) : ℝ) - 1 = _
      rw [Function.update_of_ne hij]
      rfl
  have h1 : ∀ t, k (1, cubeToBall t) =
      GenLoop.transAt j (nullLoop l₁ h₁) (nullLoop l₂ h₂) t := fun t => by
    have ht : cubeToBall t j = 2 * (t j : ℝ) - 1 := rfl
    have ht0 := (t j).2.1
    have ht1 := (t j).2.2
    change (if cubeToBall t j ≤ (1 - ((1 : I) : ℝ)) * c then _ else _) =
      if (t j : ℝ) ≤ 1 / 2 then _ else _
    rw [Icc.coe_one, sub_self, zero_mul, ht]
    by_cases h : (t j : ℝ) ≤ 1 / 2
    · rw [ite_eq_left h, ite_eq_left (by linarith), nullLoop_apply, hu,
        projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
      simp only
      congr 2
      rw [ht]
      ring
    · rw [ite_eq_right h, ite_eq_right (by linarith), nullLoop_apply, hu,
        projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
      simp only
      congr 2
      rw [ht]
      ring
  exact ⟨⟨⟨⟨fun p => k (p.1, cubeToBall p.2), by fun_prop⟩, fun t => h0 _, h1⟩,
    fun s t ht => (hK s _ (one_le_norm_cubeToBall ht)).trans ((nullLoop U hU).2 t ht).symm⟩⟩

end Cube

/-! ### Normed spaces with coordinates -/

namespace CubeCoord

variable [NormedSpace ℝ V] {ι : Type*} [Fintype ι] (κ : CubeCoord V ι) {x : M}

/-- The map on `ℝ^ι` given by a map on `V`. -/
def transport (l : C(V, M)) : C(ι → ℝ, M) := l.comp ⟨κ.equiv.symm, κ.equiv.symm.continuous⟩

theorem one_le_norm_symm {w : ι → ℝ} (hw : 1 ≤ ‖w‖) : 1 ≤ ‖κ.equiv.symm w‖ := by
  have h := κ.norm_le (κ.equiv.symm w)
  rw [κ.equiv.apply_symm_apply] at h
  exact hw.trans h

theorem nullOutside_transport {l : C(V, M)} (hl : NullOutside x l) :
    NullOutside x (κ.transport l) := fun _ hw => hl _ (κ.one_le_norm_symm hw)

/-- The class in the homotopy group of a map which is constant outside the unit ball. -/
def cls (l : C(V, M)) (hl : NullOutside x l) : HomotopyGroup ι M x :=
  Quotient.mk _ (nullLoop (κ.transport l) (κ.nullOutside_transport hl))

theorem exists_norm_le : ∃ R : ℝ, 1 ≤ R ∧ ∀ v, ‖v‖ ≤ R * ‖κ.equiv v‖ := by
  refine ⟨max 1 ‖(κ.equiv.symm : (ι → ℝ) →L[ℝ] V)‖, le_max_left _ _, fun v => ?_⟩
  have h := (κ.equiv.symm : (ι → ℝ) →L[ℝ] V).le_opNorm (κ.equiv v)
  rw [ContinuousLinearEquiv.coe_coe, κ.equiv.symm_apply_apply] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- **Two maps have the same class if and only if they are homotopic** through maps which are
constant outside the unit ball. -/
theorem cls_eq_iff {l l' : C(V, M)} (hl : NullOutside x l) (hl' : NullOutside x l') :
    κ.cls l hl = κ.cls l' hl' ↔ NullHomotopic x l l' := by
  refine Quotient.eq.trans ((nullLoop_homotopic_iff _ _).trans ⟨?_, ?_⟩)
  · rintro ⟨K, h0, h1, h2⟩
    obtain ⟨R, hR, hκ⟩ := κ.exists_norm_le
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    let e : C(V, M) → C(V, M) := fun l => l.comp ⟨fun v => R • v, by fun_prop⟩
    have h3 : NullHomotopic x (e l) (e l') := by
      refine ⟨K.comp ⟨fun p => (p.1, κ.equiv (R • p.2)), by fun_prop⟩, fun v => ?_, fun v => ?_,
        fun t v hv => h2 _ _ ?_⟩
      · refine (h0 _).trans ?_
        exact congrArg l (κ.equiv.symm_apply_apply _)
      · refine (h1 _).trans ?_
        exact congrArg l' (κ.equiv.symm_apply_apply _)
      · change 1 ≤ ‖κ.equiv (R • v)‖
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hR0]
        exact hv.trans (hκ v)
    exact ((hl.nullHomotopic_scale hR fun _ => rfl).trans h3).trans
      (hl'.nullHomotopic_scale hR fun _ => rfl).symm
  · rintro ⟨K, h0, h1, h2⟩
    exact ⟨K.comp ⟨fun p => (p.1, κ.equiv.symm p.2), by fun_prop⟩, fun v => h0 _, fun v => h1 _,
      fun t v hv => h2 _ _ (κ.one_le_norm_symm hv)⟩

theorem cls_eq_of_nullHomotopic {l l' : C(V, M)} (hl : NullOutside x l) (hl' : NullOutside x l')
    (h : NullHomotopic x l l') : κ.cls l hl = κ.cls l' hl' := (κ.cls_eq_iff hl hl').2 h

/-- Every element of the homotopy group is the class of a map on `V`. -/
theorem exists_cls_eq (a : HomotopyGroup ι M x) :
    ∃ (l : C(V, M)) (hl : NullOutside x l), κ.cls l hl = a := by
  induction a using Quotient.inductionOn with | h f => ?_
  obtain ⟨l, hl, rfl⟩ := exists_nullLoop_eq f
  obtain ⟨R, hR, hκ⟩ := κ.exists_norm_le
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  refine ⟨l.comp ⟨fun v => κ.equiv (R • v), by fun_prop⟩, fun v hv => hl _ ?_, ?_⟩
  · change 1 ≤ ‖κ.equiv (R • v)‖
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hR0]
    exact hv.trans (hκ v)
  · refine Quotient.sound ((nullLoop_homotopic_iff _ _).2 (hl.nullHomotopic_scale hR
      fun v => ?_).symm)
    change l (κ.equiv (R • κ.equiv.symm v)) = _
    rw [map_smul, κ.equiv.apply_symm_apply]

variable [Nonempty ι] [DecidableEq ι]

theorem cls_const (h : NullOutside (V := V) x (.const V x)) : κ.cls (.const V x) h = 1 := rfl

/-- **The class of a union.** If the hyperplane `κ_j = c` separates the supports of `l₁` and `l₂`,
then the class of the union of `l₁` and `l₂` is the product of their classes. -/
theorem cls_union {U l₁ l₂ : C(V, M)} (hU : NullOutside x U) (h₁ : NullOutside x l₁)
    (h₂ : NullOutside x l₂) (j : ι) {c : ℝ} (hc : -1 ≤ c) (hc' : c ≤ 1)
    (hU₁ : ∀ v, κ.equiv v j ≤ c → U v = l₁ v) (hU₂ : ∀ v, c ≤ κ.equiv v j → U v = l₂ v)
    (hl₁ : ∀ v, c ≤ κ.equiv v j → l₁ v = x) (hl₂ : ∀ v, κ.equiv v j ≤ c → l₂ v = x) :
    κ.cls U hU = κ.cls l₂ h₂ * κ.cls l₁ h₁ := by
  have e : ∀ w, κ.equiv (κ.equiv.symm w) j = w j := fun w => by rw [κ.equiv.apply_symm_apply]
  refine (Quotient.sound (nullLoop_union _ (κ.nullOutside_transport h₁)
    (κ.nullOutside_transport h₂) j hc hc' (fun w hw => hU₁ _ ?_) (fun w hw => hU₂ _ ?_)
    (fun w hw => hl₁ _ ?_) fun w hw => hl₂ _ ?_)).trans HomotopyGroup.mul_spec.symm
  · exact (e w).trans_le hw
  · exact hw.trans_eq (e w).symm
  · exact hw.trans_eq (e w).symm
  · exact (e w).trans_le hw

/-- **The class of a reflected map** is the inverse class. -/
theorem cls_reflect {l l' : C(V, M)} (hl : NullOutside x l) (hl' : NullOutside x l') (j : ι)
    (h : ∀ w, l' (κ.equiv.symm w) = l (κ.equiv.symm (Function.update w j (-w j)))) :
    κ.cls l' hl' = (κ.cls l hl)⁻¹ :=
  (congrArg _ (symmAt_nullLoop (κ.nullOutside_transport hl) (κ.nullOutside_transport hl') j
    h).symm).trans HomotopyGroup.inv_spec.symm

/-- The class of the composition with a map of `M` which fixes `x`. -/
theorem mapHom_cls (f : C(M, M)) (hf : f x = x) {l l' : C(V, M)} (hl : NullOutside x l)
    (hl' : NullOutside x l') (h : ∀ v, l' v = f (l v)) :
    κ.cls l' hl' = HomotopyGroup.mapHom f hf (κ.cls l hl) := by
  obtain rfl : l' = f.comp l := ContinuousMap.ext h
  rw [HomotopyGroup.mapHom_apply]
  refine Eq.trans ?_ (HomotopyGroup.map_mk f hf _).symm
  exact congrArg _ (GenLoop.ext _ _ fun t =>
    (GenLoop.map_apply f hf (nullLoop (κ.transport l) (κ.nullOutside_transport hl)) t).symm)

end CubeCoord

end TopComb
