module

public import TopComb.EquivariantHomotopy.TorusRepInfinite.JoinLifting
public import TopComb.EquivariantHomotopy.TorusRepInfinite.TameSpaces

/-!
# The join of a tame space with a circle

Let `T` be a compact abelian group, `W` a tame `T`-space in the sense of
`TopComb.EquivariantHomotopy.TorusRepInfinite.TameSpaces`, and `S` the unit circle of a character
`χ` onto the circle. The join `W * S` is tame (`TopComb.TorusRep.IsTame.join`). For `H ⊆ ker χ` the
fixed set of `H` is `W^H * S`, and otherwise it is `W^H`; in both cases the deformation of `W`
into `W^H` is combined with a change of the weight in the join.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open scoped unitInterval

namespace TopComb.TorusRep

universe u

section Weights

variable {W S : Type*} [TopologicalSpace W] [TopologicalSpace S]

/-- The function `t · a(y)` on the join. -/
def scaledWeight (a : C(W, I)) (p : PairJoin W S) : ℝ :=
  open Classical in if h : 0 < p.wt then p.wt * a (p.fst h) else 0

omit [TopologicalSpace S] in
/-- The value outside the second factor. -/
theorem scaledWeight_of_pos (a : C(W, I)) {p : PairJoin W S} (h : 0 < p.wt) :
    scaledWeight a p = p.wt * a (p.fst h) := dite_eq_left h

omit [TopologicalSpace S] in
/-- The value on the second factor. -/
theorem scaledWeight_of_eq_zero (a : C(W, I)) {p : PairJoin W S} (h : p.wt = 0) :
    scaledWeight a p = 0 := dite_eq_right fun h' : 0 < p.wt => h'.ne' h

omit [TopologicalSpace S] in
/-- The function `t · a(y)` is not negative. -/
theorem scaledWeight_nonneg (a : C(W, I)) (p : PairJoin W S) : 0 ≤ scaledWeight a p := by
  by_cases h : 0 < p.wt
  · rw [scaledWeight_of_pos a h]
    exact mul_nonneg p.wt.2.1 (a _).2.1
  · exact (show scaledWeight a p = 0 from dite_eq_right h).ge

omit [TopologicalSpace S] in
/-- The function `t · a(y)` is bounded by `t`. -/
theorem scaledWeight_le (a : C(W, I)) (p : PairJoin W S) : scaledWeight a p ≤ p.wt := by
  by_cases h : 0 < p.wt
  · rw [scaledWeight_of_pos a h]
    exact mul_le_of_le_one_right p.wt.2.1 (a _).2.2
  · exact (show scaledWeight a p = 0 from dite_eq_right h).le.trans p.wt.2.1

/-- The function `t · a(y)` is continuous on the join. -/
theorem continuous_scaledWeight (a : C(W, I)) : Continuous (scaledWeight a : PairJoin W S → ℝ) := by
  have hw : Continuous fun p : PairJoin W S => (p.wt : ℝ) :=
    continuous_subtype_val.comp PairJoin.continuous_wt
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases h : 0 < p.wt
  · have ho : IsOpen {p : PairJoin W S | 0 < p.wt} :=
      isOpen_lt continuous_const PairJoin.continuous_wt
    refine ContinuousOn.continuousAt (s := {p | 0 < p.wt}) ?_ (ho.mem_nhds h)
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun p : {p : PairJoin W S // 0 < p.wt} =>
      (p.1.wt : ℝ) * a (p.1.fst p.2)) ?_ fun p => (scaledWeight_of_pos a p.2).symm
    exact (hw.comp continuous_subtype_val).mul (continuous_subtype_val.comp
      (a.continuous.comp PairJoin.continuous_fst))
  · have h0 : p.wt = 0 := le_antisymm (not_lt.mp h) unitInterval.nonneg'
    change Filter.Tendsto _ _ _
    rw [scaledWeight_of_eq_zero a h0]
    have h1 := hw.tendsto p
    rw [h0] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (scaledWeight_nonneg a)
      (scaledWeight_le a)

/-- A deformation of the first factor of the join combined with a change of the weight. -/
def moveJoin (R : C(I × W, W)) (w : C(I × PairJoin W S, I))
    (h₀ : ∀ p, 0 < w p → 0 < p.2.wt) (h₁ : ∀ p, w p < 1 → p.2.wt < 1) :
    C(I × PairJoin W S, PairJoin W S) where
  toFun p := ⟨w p, fun h => R (p.1, p.2.fst (h₀ p h)), fun h => p.2.snd (h₁ p h)⟩
  continuous_toFun := by
    have hc {P : I × PairJoin W S → Prop} : Continuous fun p : {p // P p} => p.1.2 :=
      continuous_snd.comp continuous_subtype_val
    have hr {P : I × PairJoin W S → Prop} : Continuous fun p : {p // P p} => p.1.1 :=
      continuous_fst.comp continuous_subtype_val
    exact PairJoin.continuous_of w.continuous
      (R.continuous.comp (hr.prodMk (PairJoin.fst_comp hc fun p => h₀ p.1 p.2)))
      (PairJoin.snd_comp hc fun p => h₁ p.1 p.2)

end Weights

variable {T : Type u} [CommGroup T] [TopologicalSpace T] {W : Type u} [TopologicalSpace W]
  [MulAction T W] {χ : Fin 1 → T →ₜ* Circle} {H : Subgroup T}

omit [TopologicalSpace T] [TopologicalSpace W] in
/-- The points of a join fixed by a subgroup. -/
theorem mem_fixedPoints_join {S : Type*} [MulAction T S] {p : PairJoin W S} :
    p ∈ fixedPoints H (PairJoin W S) ↔
      (∀ h, p.fst h ∈ fixedPoints H W) ∧ ∀ h, p.snd h ∈ fixedPoints H S := by
  constructor
  · exact fun hp => ⟨fun h g => (PairJoin.smul_eq_iff.mp (hp g)).1 h,
      fun h g => (PairJoin.smul_eq_iff.mp (hp g)).2 h⟩
  · exact fun hp g => PairJoin.smul_eq_iff.mpr ⟨fun h => hp.1 h g, fun h => hp.2 h g⟩

omit [MulAction T W] [TopologicalSpace W] in
/-- The unit circle of a character is fixed by the subgroups of its kernel. -/
theorem mem_fixedPoints_circle (z : PolySphere χ) :
    z ∈ fixedPoints H (PolySphere χ) ↔ H ≤ (χ 0).toMonoidHom.ker :=
  ⟨fun h g hg => (smul_eq_iff_mem_ker g z).mp (h ⟨g, hg⟩),
    fun h g => (smul_eq_iff_mem_ker g.1 z).mpr (h g.2)⟩

omit [TopologicalSpace T] in
/-- The function `min(1, u)`. -/
private theorem exists_height {u : C(W, ℝ)} (hu0 : ∀ x, 0 ≤ u x)
    (hu : ∀ (g : T) x, u (g • x) = u x) : ∃ a : C(W, I), (∀ (g : T) x, a (g • x) = a x) ∧
      (∀ x, a x = 0 ↔ u x = 0) ∧ ∀ x, a x ≠ 1 → u x < 1 := by
  refine ⟨⟨fun x => ⟨min 1 (u x), le_min zero_le_one (hu0 x), min_le_left _ _⟩, by fun_prop⟩,
    fun g x => Subtype.ext (by change min 1 (u (g • x)) = _; rw [hu]; rfl), fun x => ?_,
    fun x h => ?_⟩
  · rw [Subtype.ext_iff]
    change min 1 (u x) = 0 ↔ _
    constructor
    · intro h
      rcases min_choice 1 (u x) with h' | h' <;> rw [h'] at h
      · exact (one_ne_zero h).elim
      · exact h
    · rintro h
      rw [h, min_eq_right zero_le_one]
  · by_contra h'
    exact h (Subtype.ext (min_eq_left (not_lt.mp h')))

/-- The fixed set of a subgroup of the kernel of the character is an equivariant neighborhood
deformation retract. -/
theorem IsNeighborhoodRetract.join_of_le (h : IsNeighborhoodRetract T (fixedPoints H W))
    (hH : H ≤ (χ 0).toMonoidHom.ker) :
    IsNeighborhoodRetract T (fixedPoints H (PairJoin W (PolySphere χ))) := by
  obtain ⟨u, R, hu, hu0, hA, hRG, hR0, hRA, hR1⟩ := h
  obtain ⟨a, haG, ha0, ha1⟩ := exists_height hu0 hu
  have hA' (p : PairJoin W (PolySphere χ)) :
      p ∈ fixedPoints H (PairJoin W (PolySphere χ)) ↔ scaledWeight a p = 0 := by
    rw [mem_fixedPoints_join, and_iff_left fun h => (mem_fixedPoints_circle _).mpr hH]
    by_cases hp : 0 < p.wt
    · rw [scaledWeight_of_pos a hp, mul_eq_zero, or_iff_right (show (p.wt : ℝ) ≠ 0 from
        (show (0 : ℝ) < p.wt from hp).ne'), forall_prop_of_true hp, hA, ← ha0]
      exact Subtype.ext_iff
    · rw [scaledWeight_of_eq_zero a (le_antisymm (not_lt.mp hp) unitInterval.nonneg')]
      exact iff_of_true (fun h => (hp h).elim) rfl
  have hwG (g : T) (p : PairJoin W (PolySphere χ)) : scaledWeight a (g • p) = scaledWeight a p := by
    by_cases hp : 0 < p.wt
    · rw [scaledWeight_of_pos a hp, scaledWeight_of_pos a (p := g • p) hp]
      exact congrArg (fun z : I => (p.wt : ℝ) * z) (haG g _)
    · have h0 : p.wt = 0 := le_antisymm (not_lt.mp hp) unitInterval.nonneg'
      rw [scaledWeight_of_eq_zero a h0, scaledWeight_of_eq_zero a (p := g • p) h0]
  have hcw : Continuous fun p : I × PairJoin W (PolySphere χ) => scaledWeight a p.2 :=
    (continuous_scaledWeight a).comp continuous_snd
  have hct : Continuous fun p : I × PairJoin W (PolySphere χ) => (p.2.wt : ℝ) :=
    continuous_subtype_val.comp (PairJoin.continuous_wt.comp continuous_snd)
  let w : C(I × PairJoin W (PolySphere χ), I) := ⟨fun p => ⟨(p.2.wt : ℝ) -
      p.1 * min 1 (2 * (1 - (p.2.wt : ℝ))) * scaledWeight a p.2, by
    have h1 := scaledWeight_nonneg a p.2
    have h2 := scaledWeight_le a p.2
    have h3 : 0 ≤ min 1 (2 * (1 - (p.2.wt : ℝ))) :=
      le_min zero_le_one (mul_nonneg zero_le_two (sub_nonneg.mpr p.2.wt.2.2))
    have h4 : (p.1 : ℝ) * min 1 (2 * (1 - (p.2.wt : ℝ))) ≤ 1 :=
      (mul_le_of_le_one_left h3 p.1.2.2).trans (min_le_left _ _)
    have h5 : 0 ≤ (p.1 : ℝ) * min 1 (2 * (1 - (p.2.wt : ℝ))) := mul_nonneg p.1.2.1 h3
    constructor
    · nlinarith
    · nlinarith [p.2.wt.2.2, mul_nonneg h5 h1]⟩, by
    refine Continuous.subtype_mk ?_ _
    fun_prop⟩
  have hw (p : I × PairJoin W (PolySphere χ)) : (w p : ℝ) =
      p.2.wt - p.1 * min 1 (2 * (1 - (p.2.wt : ℝ))) * scaledWeight a p.2 := rfl
  have h₀ (p : I × PairJoin W (PolySphere χ)) (h : 0 < w p) : 0 < p.2.wt := by
    by_contra hp
    have h0 : p.2.wt = 0 := le_antisymm (not_lt.mp hp) unitInterval.nonneg'
    have h1 := hw p
    rw [scaledWeight_of_eq_zero a h0, h0, mul_zero, sub_zero] at h1
    exact h.ne' (Subtype.ext h1)
  have h₁ (p : I × PairJoin W (PolySphere χ)) (h : w p < 1) : p.2.wt < 1 := by
    by_contra hp
    have h0 : p.2.wt = 1 := le_antisymm unitInterval.le_one' (not_lt.mp hp)
    have h1 := hw p
    rw [h0, Set.Icc.coe_one, sub_self, mul_zero, min_eq_right zero_le_one, mul_zero, zero_mul,
      sub_zero] at h1
    exact h.ne (Subtype.ext h1)
  refine ⟨⟨fun p => 2 * scaledWeight a p, by
      have := continuous_scaledWeight (S := PolySphere χ) a; fun_prop⟩,
    moveJoin R w h₀ h₁, fun g p => congrArg (2 * ·) (hwG g p),
    fun p => mul_nonneg zero_le_two (scaledWeight_nonneg a p), fun p => ?_, fun t g p => ?_,
    fun p => ?_, fun t p hp => ?_, fun p hp => ?_⟩
  · rw [hA']
    exact (mul_eq_zero.trans (or_iff_right two_ne_zero)).symm
  · refine PairJoin.ext (Subtype.ext ?_) (fun _ _ => hRG _ _ _) fun _ _ => rfl
    change (w (t, g • p) : ℝ) = w (t, p)
    rw [hw, hw, hwG]
    rfl
  · refine PairJoin.ext (Subtype.ext ?_) (fun _ _ => hR0 _) fun _ _ => rfl
    change (w (0, p) : ℝ) = _
    rw [hw, Set.Icc.coe_zero, zero_mul, zero_mul, sub_zero]
  · refine PairJoin.ext (Subtype.ext ?_) (fun _ h => hRA _ _ ((mem_fixedPoints_join.mp hp).1 h))
      fun _ _ => rfl
    change (w (t, p) : ℝ) = _
    rw [hw, (hA' p).mp hp, mul_zero, sub_zero]
  · refine mem_fixedPoints_join.mpr ⟨fun h => ?_, fun h => (mem_fixedPoints_circle _).mpr hH⟩
    change 0 < w (1, p) at h
    have hp' : 0 < p.wt := h₀ _ h
    refine hR1 _ (ha1 _ fun h1 => ?_)
    have h2 := scaledWeight_of_pos a hp'
    rw [h1, Set.Icc.coe_one, mul_one] at h2
    change 2 * scaledWeight a p < 1 at hp
    have h3 := hw (1, p)
    rw [Set.Icc.coe_one, h2, min_eq_left (by change (1 : ℝ) ≤ 2 * (1 - p.wt); linarith), one_mul,
      one_mul, sub_self] at h3
    exact h.ne' (Subtype.ext h3)

/-- The fixed set of a subgroup on which the character is not trivial is an equivariant neighborhood
deformation retract. -/
theorem IsNeighborhoodRetract.join_of_not_le (h : IsNeighborhoodRetract T (fixedPoints H W))
    (hH : ¬ H ≤ (χ 0).toMonoidHom.ker) :
    IsNeighborhoodRetract T (fixedPoints H (PairJoin W (PolySphere χ))) := by
  obtain ⟨u, R, hu, hu0, hA, hRG, hR0, hRA, hR1⟩ := h
  obtain ⟨a', haG', ha0', ha1'⟩ := exists_height hu0 hu
  let a : C(W, I) := (⟨σ, unitInterval.continuous_symm⟩ : C(I, I)).comp a'
  have haG (g : T) (x : W) : a (g • x) = a x := congrArg σ (haG' g x)
  have ha1 (x : W) : a x = 1 ↔ x ∈ fixedPoints H W := by
    rw [hA, ← ha0']
    exact unitInterval.symm_eq_one
  have hwG (g : T) (p : PairJoin W (PolySphere χ)) : scaledWeight a (g • p) = scaledWeight a p := by
    by_cases hp : 0 < p.wt
    · rw [scaledWeight_of_pos a hp, scaledWeight_of_pos a (p := g • p) hp]
      exact congrArg (fun z : I => (p.wt : ℝ) * z) (haG g _)
    · have h0 : p.wt = 0 := le_antisymm (not_lt.mp hp) unitInterval.nonneg'
      rw [scaledWeight_of_eq_zero a h0, scaledWeight_of_eq_zero a (p := g • p) h0]
  have hle (p : PairJoin W (PolySphere χ)) : scaledWeight a p ≤ 1 :=
    (scaledWeight_le a p).trans p.wt.2.2
  have hA' (p : PairJoin W (PolySphere χ)) :
      p ∈ fixedPoints H (PairJoin W (PolySphere χ)) ↔ scaledWeight a p = 1 := by
    rw [mem_fixedPoints_join]
    constructor
    · rintro ⟨hp, hp'⟩
      have h1 : p.wt = 1 := by
        by_contra h
        exact hH ((mem_fixedPoints_circle _).mp (hp' (lt_of_le_of_ne unitInterval.le_one' h)))
      have h2 : 0 < p.wt := h1 ▸ zero_lt_one
      rw [scaledWeight_of_pos a h2, (ha1 _).mpr (hp h2), h1, Set.Icc.coe_one, mul_one]
    · intro hp
      have h1 : p.wt = 1 := Subtype.ext (le_antisymm p.wt.2.2
        (hp.symm.le.trans (scaledWeight_le a p)))
      refine ⟨fun h => (ha1 _).mp (Subtype.ext ?_), fun h => (h.ne h1).elim⟩
      rwa [scaledWeight_of_pos a h, h1, Set.Icc.coe_one, one_mul] at hp
  have hcw : Continuous fun p : I × PairJoin W (PolySphere χ) => scaledWeight a p.2 :=
    (continuous_scaledWeight a).comp continuous_snd
  have hct : Continuous fun p : I × PairJoin W (PolySphere χ) => (p.2.wt : ℝ) :=
    continuous_subtype_val.comp (PairJoin.continuous_wt.comp continuous_snd)
  have hb (p : I × PairJoin W (PolySphere χ)) : 0 ≤ (p.1 : ℝ) * min 1 (2 * scaledWeight a p.2) ∧
      (p.1 : ℝ) * min 1 (2 * scaledWeight a p.2) ≤ 1 := by
    have h3 : 0 ≤ min 1 (2 * scaledWeight a p.2) :=
      le_min zero_le_one (mul_nonneg zero_le_two (scaledWeight_nonneg a p.2))
    exact ⟨mul_nonneg p.1.2.1 h3, (mul_le_of_le_one_left h3 p.1.2.2).trans (min_le_left _ _)⟩
  let w : C(I × PairJoin W (PolySphere χ), I) := ⟨fun p =>
    ⟨1 - (1 - p.2.wt) * (1 - p.1 * min 1 (2 * scaledWeight a p.2)), by
    obtain ⟨h1, h2⟩ := hb p
    have h3 := p.2.wt.2.1
    have h4 := p.2.wt.2.2
    constructor
    · nlinarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr h2)]⟩, by
    refine Continuous.subtype_mk ?_ _
    fun_prop⟩
  have hw (p : I × PairJoin W (PolySphere χ)) : (w p : ℝ) =
    1 - (1 - p.2.wt) * (1 - p.1 * min 1 (2 * scaledWeight a p.2)) := rfl
  have h₀ (p : I × PairJoin W (PolySphere χ)) (h : 0 < w p) : 0 < p.2.wt := by
    by_contra hp
    have h0 : p.2.wt = 0 := le_antisymm (not_lt.mp hp) unitInterval.nonneg'
    have h1 := hw p
    rw [scaledWeight_of_eq_zero a h0, h0, mul_zero, min_eq_right zero_le_one, mul_zero, sub_zero,
      mul_one, Set.Icc.coe_zero, sub_zero, sub_self] at h1
    exact h.ne' (Subtype.ext h1)
  have h₁ (p : I × PairJoin W (PolySphere χ)) (h : w p < 1) : p.2.wt < 1 := by
    by_contra hp
    have h0 : p.2.wt = 1 := le_antisymm unitInterval.le_one' (not_lt.mp hp)
    have h1 := hw p
    rw [h0, Set.Icc.coe_one, sub_self, zero_mul, sub_zero] at h1
    exact h.ne (Subtype.ext h1)
  refine ⟨⟨fun p => 2 * (1 - scaledWeight a p), by
      have := continuous_scaledWeight (S := PolySphere χ) a; fun_prop⟩,
    moveJoin R w h₀ h₁, fun g p => congrArg (fun z => 2 * (1 - z)) (hwG g p),
    fun p => mul_nonneg zero_le_two (sub_nonneg.mpr (hle p)), fun p => ?_, fun t g p => ?_,
    fun p => ?_, fun t p hp => ?_, fun p hp => ?_⟩
  · rw [hA']
    refine Iff.trans ?_ (mul_eq_zero.trans (or_iff_right two_ne_zero)).symm
    rw [sub_eq_zero, eq_comm]
  · refine PairJoin.ext (Subtype.ext ?_) (fun _ _ => hRG _ _ _) fun _ _ => rfl
    change (w (t, g • p) : ℝ) = w (t, p)
    rw [hw, hw, hwG]
    rfl
  · refine PairJoin.ext (Subtype.ext ?_) (fun _ _ => hR0 _) fun _ _ => rfl
    change (w (0, p) : ℝ) = _
    rw [hw, Set.Icc.coe_zero, zero_mul, sub_zero, mul_one, sub_sub_cancel]
  · refine PairJoin.ext (Subtype.ext ?_) (fun _ h => hRA _ _ ((mem_fixedPoints_join.mp hp).1 h))
      fun _ _ => rfl
    change (w (t, p) : ℝ) = p.wt
    have h1 : (p.wt : ℝ) = 1 := le_antisymm p.wt.2.2 ((hA' p).mp hp ▸ scaledWeight_le a p)
    rw [hw, h1, sub_self, zero_mul, sub_zero]
  · change 2 * (1 - scaledWeight a p) < 1 at hp
    have h1 : w (1, p) = 1 := by
      refine Subtype.ext ?_
      rw [hw, Set.Icc.coe_one, min_eq_left (by change (1 : ℝ) ≤ 2 * scaledWeight a p; linarith),
        one_mul, sub_self, mul_zero, sub_zero]
    refine mem_fixedPoints_join.mpr ⟨fun h => ?_, fun h => ?_⟩
    · change 0 < w (1, p) at h
      have hp' : 0 < p.wt := h₀ _ h
      refine hR1 _ (ha1' _ fun h2 => ?_)
      have h3 := scaledWeight_of_pos a hp'
      rw [show a (p.fst hp') = 0 from (congrArg σ h2).trans unitInterval.symm_one,
        Set.Icc.coe_zero, mul_zero] at h3
      rw [h3] at hp
      norm_num at hp
    · change w (1, p) < 1 at h
      exact (h.ne h1).elim

/-- The tubes of `W` give tubes in the join. -/
private theorem tube_join {S : Type*} [TopologicalSpace S] [MulAction T S] {U : Set W}
    {K : Subgroup T} {φ : W → T ⧸ K} (hU : IsOpen U) (hφ : ContinuousOn φ U)
    (hφG : ∀ g : T, ∀ x ∈ U, g • x ∈ U ∧ φ (g • x) = g • φ x) :
    IsOpen {p : PairJoin W S | ∃ h : 0 < p.wt, p.fst h ∈ U} ∧ ∃ ψ : PairJoin W S → T ⧸ K,
      ContinuousOn ψ {p | ∃ h : 0 < p.wt, p.fst h ∈ U} ∧
        ∀ g : T, ∀ p ∈ {p : PairJoin W S | ∃ h : 0 < p.wt, p.fst h ∈ U},
          g • p ∈ {p : PairJoin W S | ∃ h : 0 < p.wt, p.fst h ∈ U} ∧ ψ (g • p) = g • ψ p := by
  classical
  let ψ : PairJoin W S → T ⧸ K := fun p => if h : 0 < p.wt then φ (p.fst h) else ((1 : T) : T ⧸ K)
  have hψ (p : PairJoin W S) (h : 0 < p.wt) : ψ p = φ (p.fst h) := dite_eq_left h
  refine ⟨PairJoin.isOpen_fst hU, ψ, ?_, fun g p ⟨h, hp⟩ => ⟨⟨h, (hφG g _ hp).1⟩, ?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun p : {p : PairJoin W S | ∃ h : 0 < p.wt, p.fst h ∈ U} =>
      φ (p.1.fst p.2.1)) ?_ fun p => (hψ p.1 p.2.1).symm
    exact hφ.comp_continuous (PairJoin.fst_comp continuous_subtype_val fun p => p.2.1)
      fun p => p.2.2
  · rw [hψ p h, hψ (g • p) h]
    exact (hφG g _ hp).2

/-- **The join of a tame space with the circle of a character is tame.** -/
theorem IsTame.join [IsTopologicalGroup T] [CompactSpace T] (hW : IsTame T W)
    (hχ : Function.Surjective (χ 0)) : IsTame T (PairJoin W (PolySphere χ)) where
  retract H hH := by
    by_cases h : H ≤ (χ 0).toMonoidHom.ker
    · exact (hW.retract H hH).join_of_le h
    · exact (hW.retract H hH).join_of_not_le h
  cover H hH := by
    classical
    obtain ⟨ι, _, U, K, hU, hUc⟩ := hW.cover H hH
    choose hUo hK hHK φ hφ hφG using hU
    by_cases h : H ≤ (χ 0).toMonoidHom.ker
    · refine ⟨ι, inferInstance, fun j => {p | ∃ h : 0 < p.wt, p.fst h ∈ U j}, K, fun j =>
        ⟨(tube_join (hUo j) (hφ j) (hφG j)).1, hK j, hHK j,
          (tube_join (hUo j) (hφ j) (hφG j)).2⟩, fun p hp => ?_⟩
      by_contra! hn
      refine hp (mem_fixedPoints_join.mpr ⟨fun h' => ?_, fun _ => (mem_fixedPoints_circle _).mpr h⟩)
      by_contra h2
      obtain ⟨j, hj⟩ := hUc _ h2
      exact hn j ⟨h', hj⟩
    · let z₀ : PolySphere χ := ⟨fun _ => ray 1, 0, norm_ray 1⟩
      let L : Subgroup T := (χ 0).toMonoidHom.ker
      obtain ⟨s, -⟩ := exists_circle_map hχ z₀ ((1 : T) : T ⧸ L) fun g hg => by
        change ((g * 1 : T) : T ⧸ L) = ((1 : T) : T ⧸ L)
        rw [QuotientGroup.eq, mul_one, mul_one]
        exact inv_mem hg
      let ψ : PairJoin W (PolySphere χ) → T ⧸ L := fun p =>
        if h : p.wt < 1 then s.1 (p.snd h) else ((1 : T) : T ⧸ L)
      have hψ (p : PairJoin W (PolySphere χ)) (h : p.wt < 1) : ψ p = s.1 (p.snd h) := dite_eq_left h
      let U' : Option ι → Set (PairJoin W (PolySphere χ)) := fun j =>
        j.elim {p | p.wt < 1} fun j => {p | ∃ h : 0 < p.wt, p.fst h ∈ U j}
      refine ⟨Option ι, inferInstance, U', fun j => j.elim L K, fun j => ?_, fun p hp => ?_⟩
      · cases j with
        | none =>
          refine ⟨isOpen_lt PairJoin.continuous_wt continuous_const,
            isClosed_singleton.preimage (χ 0).continuous, h, ψ, ?_, fun g p hp => ⟨hp, ?_⟩⟩
          · change ContinuousOn ψ {p | p.wt < 1}
            rw [continuousOn_iff_continuous_domRestrict]
            exact (s.1.continuous.comp PairJoin.continuous_snd).congr fun p => (hψ p.1 p.2).symm
          · exact (hψ (g • p) hp).trans ((s.2 g _).trans (congrArg (g • ·) (hψ p hp).symm))
        | some j =>
          exact ⟨(tube_join (hUo j) (hφ j) (hφG j)).1, hK j, hHK j,
            (tube_join (hUo j) (hφ j) (hφG j)).2⟩
      · by_cases h1 : p.wt < 1
        · exact ⟨none, h1⟩
        by_contra! hn
        refine hp (mem_fixedPoints_join.mpr ⟨fun h' => ?_, fun h' => (h1 h').elim⟩)
        by_contra h2
        obtain ⟨j, hj⟩ := hUc _ h2
        exact hn (some j) ⟨h', hj⟩

end TopComb.TorusRep
