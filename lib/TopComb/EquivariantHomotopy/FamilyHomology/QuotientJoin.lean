module

public import TopComb.EquivariantHomotopy.FamilyHomology.JoinRetraction

/-!
# Two topologies on the join of two `G`-spaces

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section II.7, p. 153 and (7.8),
Exercise 4. The join `A * B` carries Milnor's topology, the coarsest topology for which the
coordinates are continuous. `MilnorQuotientJoin A B` is the same set with the quotient topology of
the surjection `A × I × B → A * B`, `(a, t, b) ↦ ((1 - t) a, t b)`. The identity
`MilnorQuotientJoin A B → A * B` is a `G`-homotopy equivalence with an inverse which is the identity
on `A` and `B` (`quotientJoinEquiv`).
-/

@[expose] public section

noncomputable section

open Set Function unitInterval Topology

namespace TopComb

universe u w

/-- The function `ℝ → [0, 1]` which is `0` for `s ≤ 1/4`, `1` for `s ≥ 3/4` and affine in
between. -/
def joinRamp (s : ℝ) : ℝ :=
  projIcc (0 : ℝ) 1 zero_le_one (2 * s - 1 / 2)

theorem continuous_joinRamp : Continuous joinRamp :=
  continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))

theorem joinRamp_nonneg (s : ℝ) : 0 ≤ joinRamp s :=
  (projIcc (0 : ℝ) 1 zero_le_one (2 * s - 1 / 2)).2.1

theorem joinRamp_le_one (s : ℝ) : joinRamp s ≤ 1 :=
  (projIcc (0 : ℝ) 1 zero_le_one (2 * s - 1 / 2)).2.2

theorem joinRamp_eq_zero {s : ℝ} (h : s ≤ 1 / 4) : joinRamp s = 0 :=
  congrArg Subtype.val (projIcc_of_le_left zero_le_one (by linarith))

theorem joinRamp_eq_one {s : ℝ} (h : 3 / 4 ≤ s) : joinRamp s = 1 :=
  congrArg Subtype.val (projIcc_of_right_le zero_le_one (by linarith))

/-- The weight `(1 - τ) s + τ ρ(s)`, where `ρ` is `joinRamp`. -/
def rampWeight (τ : I) (s : ℝ) : ℝ :=
  (1 - τ) * s + τ * joinRamp s

theorem rampWeight_mem {τ : I} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : rampWeight τ s ∈ Icc (0 : ℝ) 1 :=
  (convex_Icc (0 : ℝ) 1) ⟨h0, h1⟩ ⟨joinRamp_nonneg s, joinRamp_le_one s⟩ (sub_nonneg.2 τ.2.2) τ.2.1
    (sub_add_cancel _ _)

theorem pos_of_rampWeight {τ : I} {s : ℝ} (h0 : 0 ≤ s) (h : 0 < rampWeight τ s) : 0 < s := by
  refine h0.lt_of_ne fun hs => h.ne' ?_
  rw [rampWeight, ← hs, joinRamp_eq_zero (by norm_num)]
  simp

theorem lt_one_of_rampWeight {τ : I} {s : ℝ} (h1 : s ≤ 1) (h : 0 < 1 - rampWeight τ s) :
    0 < 1 - s := by
  refine sub_pos.2 (h1.lt_of_ne fun hs => (sub_pos.1 h).ne ?_)
  rw [rampWeight, hs, joinRamp_eq_one (by norm_num)]
  simp

section Join

variable {A : Type u} {B : Type w}

/-- The point of `A * B` with the coordinates of `z = ((1 - s) a, s b)` and the weight
`rampWeight τ s` in place of `s`. -/
def rampJoin (τ : I) (z : MilnorJoinPair A B) : MilnorJoinPair A B :=
  MilnorJoinPair.pair (rampWeight τ (z.weight true))
    (rampWeight_mem (z.nonneg true) (z.weight_le_one true)).1
    (rampWeight_mem (z.nonneg true) (z.weight_le_one true)).2
    (fun h => z.fst (lt_one_of_rampWeight (z.weight_le_one true) h))
    fun h => z.snd (pos_of_rampWeight (z.nonneg true) h)

theorem rampJoin_zero (z : MilnorJoinPair A B) : rampJoin 0 z = z :=
  MilnorJoinPair.ext' (show rampWeight 0 (z.weight true) = _ by simp [rampWeight])
    (fun _ _ => rfl) fun _ _ => rfl

theorem rampJoin_eq_self (τ : I) (z : MilnorJoinPair A B)
    (h : z.weight true = 0 ∨ z.weight true = 1) : rampJoin τ z = z := by
  refine MilnorJoinPair.ext' ?_ (fun _ _ => rfl) fun _ _ => rfl
  change rampWeight τ (z.weight true) = _
  rcases h with h | h
  · rw [h, rampWeight, joinRamp_eq_zero (by norm_num)]
    simp
  · rw [h, rampWeight, joinRamp_eq_one (by norm_num)]
    simp

theorem rampJoin_smul {G : Type*} [Group G] [MulAction G A] [MulAction G B] (τ : I) (g : G)
    (z : MilnorJoinPair A B) : rampJoin τ (g • z) = g • rampJoin τ z :=
  MilnorJoinPair.ext' rfl (fun _ _ => rfl) fun _ _ => rfl

/-- The point `((1 - t) a, t b)` of the join, as a function on `A × I × B`. -/
def joinPoint (p : A × I × B) : MilnorJoinPair A B :=
  MilnorJoinPair.pair p.2.1 p.2.1.2.1 p.2.1.2.2 (fun _ => p.1) fun _ => p.2.2

theorem rampJoin_joinPoint (τ : I) (a : A) (t : I) (b : B) : rampJoin τ (joinPoint (a, t, b)) =
    joinPoint (a, ⟨rampWeight τ t, rampWeight_mem t.2.1 t.2.2⟩, b) :=
  MilnorJoinPair.ext' rfl (fun _ _ => rfl) fun _ _ => rfl

theorem joinPoint_eq (z : MilnorJoinPair A B) {a : A} {b : B} (ha : ∀ h, z.fst h = a)
    (hb : ∀ h, z.snd h = b) {t : I} (ht : (t : ℝ) = z.weight true) : joinPoint (a, t, b) = z :=
  MilnorJoinPair.ext' ht (fun _ h => (ha h).symm) fun _ h => (hb h).symm

theorem joinPoint_surjective [Nonempty A] [Nonempty B] :
    Surjective (joinPoint : A × I × B → MilnorJoinPair A B) := by
  classical
  intro z
  let a : A := if h : 0 < 1 - z.weight true then z.fst h else Classical.arbitrary A
  let b : B := if h : 0 < z.weight true then z.snd h else Classical.arbitrary B
  exact ⟨(a, ⟨z.weight true, z.nonneg true, z.weight_le_one true⟩, b),
    joinPoint_eq z (fun h => (dite_eq_left h).symm) (fun h => (dite_eq_left h).symm) rfl⟩

variable (A B) in
/-- The join `A *₁ B`: the set `A * B` with the quotient topology of the map
`A × I × B → A * B`, `(a, t, b) ↦ ((1 - t) a, t b)`. -/
def MilnorQuotientJoin : Type (max u w) :=
  MilnorJoinPair A B

instance {G : Type*} [Group G] [MulAction G A] [MulAction G B] :
    MulAction G (MilnorQuotientJoin A B) :=
  inferInstanceAs (MulAction G (MilnorJoinPair A B))

/-- The identity map from the join `A * B` to the same set `A *₁ B`. -/
def toQuotientJoin (z : MilnorJoinPair A B) : MilnorQuotientJoin A B :=
  z

/-- The identity map from `A *₁ B` to the same set `A * B`. -/
def ofQuotientJoin (z : MilnorQuotientJoin A B) : MilnorJoinPair A B :=
  z

variable [TopologicalSpace A] [TopologicalSpace B]

instance : TopologicalSpace (MilnorQuotientJoin A B) :=
  TopologicalSpace.coinduced (joinPoint : A × I × B → MilnorJoinPair A B) inferInstance

theorem continuous_joinPoint : Continuous (joinPoint : A × I × B → MilnorJoinPair A B) :=
  MilnorJoinPair.continuous_pair (by fun_prop) (by fun_prop) (by fun_prop)

/-- The map `A × I × B → A *₁ B` as a function to the join with the quotient topology. -/
def quotientJoinPoint (p : A × I × B) : MilnorQuotientJoin A B :=
  joinPoint p

theorem isQuotientMap_quotientJoinPoint [Nonempty A] [Nonempty B] :
    IsQuotientMap (quotientJoinPoint : A × I × B → MilnorQuotientJoin A B) :=
  ⟨⟨rfl⟩, joinPoint_surjective⟩

theorem continuous_rampJoin :
    Continuous fun p : I × MilnorJoinPair A B => rampJoin p.1 p.2 := by
  have hw : Continuous fun p : I × MilnorJoinPair A B => p.2.weight true :=
    (IndexedMilnorJoin.continuous_weight true).comp continuous_snd
  refine MilnorJoinPair.continuous_pair (t := fun p : I × MilnorJoinPair A B =>
    rampWeight p.1 (p.2.weight true)) ?_ ?_ ?_
  · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul hw).add
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_joinRamp.comp hw))
  · have h (p : {p : I × MilnorJoinPair A B // 0 < 1 - rampWeight p.1 (p.2.weight true)}) :
        0 < 1 - p.1.2.weight true := lt_one_of_rampWeight (p.1.2.weight_le_one true) p.2
    exact MilnorJoinPair.continuous_fst.comp
      ((continuous_snd.comp continuous_subtype_val).subtype_mk h)
  · have h (p : {p : I × MilnorJoinPair A B // 0 < rampWeight p.1 (p.2.weight true)}) :
        0 < p.1.2.weight true := pos_of_rampWeight (p.1.2.nonneg true) p.2
    exact MilnorJoinPair.continuous_snd.comp
      ((continuous_snd.comp continuous_subtype_val).subtype_mk h)

variable [Nonempty A] [Nonempty B]

theorem continuous_rampJoin_quotientJoin :
    Continuous fun p : I × MilnorQuotientJoin A B =>
      toQuotientJoin (rampJoin p.1 (ofQuotientJoin p.2)) := by
  refine (isQuotientMap_quotientJoinPoint (A := A) (B := B)).continuous_lift_prod_right ?_
  have h : (fun p : I × A × I × B => toQuotientJoin (rampJoin p.1 (joinPoint p.2))) =
      quotientJoinPoint ∘ fun p : I × A × I × B => (p.2.1,
        (⟨rampWeight p.1 p.2.2.1, rampWeight_mem p.2.2.1.2.1 p.2.2.1.2.2⟩ : I), p.2.2.2) :=
    funext fun p => rampJoin_joinPoint p.1 p.2.1 p.2.2.1 p.2.2.2
  change Continuous fun p : I × A × I × B => toQuotientJoin (rampJoin p.1 (joinPoint p.2))
  rw [h]
  refine isQuotientMap_quotientJoinPoint.continuous.comp ?_
  refine (by fun_prop : Continuous fun p : I × A × I × B => p.2.1).prodMk
    (Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop))
  have h1 := continuous_joinRamp
  exact ((continuous_const.sub (by fun_prop)).mul (by fun_prop)).add
    ((by fun_prop : Continuous fun p : I × A × I × B => (p.1 : ℝ)).mul
      (h1.comp (by fun_prop)))

/-- The map `A * B → A *₁ B`, `((1 - s) a, s b) ↦ ((1 - ρ(s)) a, ρ(s) b)`, is continuous. -/
theorem continuous_rampJoin_toQuotientJoin :
    Continuous fun z : MilnorJoinPair A B => toQuotientJoin (rampJoin 1 z) := by
  have hw : Continuous fun z : MilnorJoinPair A B => z.weight true :=
    IndexedMilnorJoin.continuous_weight true
  have hr (z : MilnorJoinPair A B) : rampWeight 1 (z.weight true) = joinRamp (z.weight true) := by
    simp [rampWeight]
  have hq := (isQuotientMap_quotientJoinPoint (A := A) (B := B)).continuous
  let a₀ := Classical.arbitrary A
  let b₀ := Classical.arbitrary B
  let ρ (z : MilnorJoinPair A B) : I :=
    ⟨joinRamp (z.weight true), joinRamp_nonneg _, joinRamp_le_one _⟩
  have hρ : Continuous ρ := (continuous_joinRamp.comp hw).subtype_mk _
  have h1 : ∀ (z : MilnorJoinPair A B) (h : z.weight true < 1 / 4),
      quotientJoinPoint (z.fst (by linarith), 0, b₀) = toQuotientJoin (rampJoin 1 z) :=
    fun z h => by
      have h0 : (rampJoin 1 z).weight true = 0 := (hr z).trans (joinRamp_eq_zero h.le)
      exact joinPoint_eq (rampJoin 1 z) (fun _ => rfl) (fun h' => absurd h0 h'.ne') h0.symm
  have h2 : ∀ (z : MilnorJoinPair A B) (h : 0 < z.weight true ∧ z.weight true < 1),
      quotientJoinPoint (z.fst (sub_pos.2 h.2), ρ z, z.snd h.1) =
        toQuotientJoin (rampJoin 1 z) := fun z h =>
    joinPoint_eq (rampJoin 1 z) (fun _ => rfl) (fun _ => rfl) (hr z).symm
  have h3 : ∀ (z : MilnorJoinPair A B) (h : 3 / 4 < z.weight true),
      quotientJoinPoint (a₀, 1, z.snd (by linarith)) = toQuotientJoin (rampJoin 1 z) :=
    fun z h => by
      have h0 : (rampJoin 1 z).weight true = 1 := (hr z).trans (joinRamp_eq_one h.le)
      exact joinPoint_eq (rampJoin 1 z) (fun h' => absurd h' (by rw [h0]; norm_num))
        (fun _ => rfl) h0.symm
  obtain ⟨F, hF1, hF2, hF3⟩ := exists_continuousMap_glue₃ (Z := MilnorJoinPair A B)
    (Y := MilnorQuotientJoin A B) (p := fun z => z.weight true < 1 / 4)
    (q := fun z => 0 < z.weight true ∧ z.weight true < 1) (r := fun z => 3 / 4 < z.weight true)
    (isOpen_lt hw continuous_const)
    ((isOpen_lt continuous_const hw).inter (isOpen_lt hw continuous_const))
    (isOpen_lt continuous_const hw)
    (fun z => by
      by_cases ha : z.weight true < 1 / 4
      · exact .inl ha
      by_cases hb : 3 / 4 < z.weight true
      · exact .inr (.inr hb)
      · exact .inr (.inl ⟨by linarith, by linarith⟩))
    (fun z h => quotientJoinPoint (z.fst (by linarith), 0, b₀))
    (fun z h => quotientJoinPoint (z.fst (sub_pos.2 h.2), ρ z, z.snd h.1))
    (fun z h => quotientJoinPoint (a₀, 1, z.snd (by linarith)))
    (hq.comp ((MilnorJoinPair.continuous_fst.comp (f := fun z :
      {z : MilnorJoinPair A B // z.weight true < 1 / 4} => (⟨z.1, by linarith [z.2]⟩ :
        {z : MilnorJoinPair A B // 0 < 1 - z.weight true})) (by fun_prop)).prodMk (by fun_prop)))
    (hq.comp ((MilnorJoinPair.continuous_fst.comp (f := fun z :
      {z : MilnorJoinPair A B // 0 < z.weight true ∧ z.weight true < 1} =>
        (⟨z.1, sub_pos.2 z.2.2⟩ : {z : MilnorJoinPair A B // 0 < 1 - z.weight true}))
        (by fun_prop)).prodMk ((hρ.comp continuous_subtype_val).prodMk
      (MilnorJoinPair.continuous_snd.comp (f := fun z :
        {z : MilnorJoinPair A B // 0 < z.weight true ∧ z.weight true < 1} =>
          (⟨z.1, z.2.1⟩ : {z : MilnorJoinPair A B // 0 < z.weight true})) (by fun_prop)))))
    (hq.comp ((by fun_prop : Continuous fun _ => a₀).prodMk ((by fun_prop :
      Continuous fun _ => (1 : I)).prodMk (MilnorJoinPair.continuous_snd.comp (f := fun z :
        {z : MilnorJoinPair A B // 3 / 4 < z.weight true} => (⟨z.1, by linarith [z.2]⟩ :
          {z : MilnorJoinPair A B // 0 < z.weight true})) (by fun_prop)))))
    (fun z h h' => (h1 z h).trans (h2 z h').symm) (fun z h h' => absurd h (by linarith))
    fun z h h' => (h2 z h).trans (h3 z h').symm
  refine F.continuous.congr fun z => ?_
  by_cases ha : z.weight true < 1 / 4
  · exact (hF1 z ha).trans (h1 z ha)
  by_cases hb : 3 / 4 < z.weight true
  · exact (hF3 z hb).trans (h3 z hb)
  · have h : 0 < z.weight true ∧ z.weight true < 1 := ⟨by linarith, by linarith⟩
    exact (hF2 z h).trans (h2 z h)

variable (A B) in
/-- **The two topologies on the join.** For nonempty `G`-spaces `A` and `B` the identity
`A *₁ B → A * B` is a `G`-homotopy equivalence. Its inverse moves the weights by `joinRamp`; it is
the identity on `A` and on `B`. -/
def quotientJoinEquiv (G : Type*) [Group G] [MulAction G A] [MulAction G B] :
    EquivariantHomotopyEquiv G (MilnorQuotientJoin A B) (MilnorJoinPair A B) where
  toFun := ⟨⟨ofQuotientJoin, isQuotientMap_quotientJoinPoint.continuous_iff.2 continuous_joinPoint⟩,
    fun _ _ => rfl⟩
  invFun := ⟨⟨fun z => toQuotientJoin (rampJoin 1 z), continuous_rampJoin_toQuotientJoin⟩,
    fun g z => rampJoin_smul 1 g z⟩
  left_inv := (EquivariantHomotopic.of_continuousMap
    (f := EquivariantMap.id G (MilnorQuotientJoin A B)) ⟨_, continuous_rampJoin_quotientJoin⟩
    (fun g t z => rampJoin_smul t g z) (fun z => rampJoin_zero (ofQuotientJoin z))
      fun _ => rfl).symm
  right_inv := (EquivariantHomotopic.of_continuousMap
    (f := EquivariantMap.id G (MilnorJoinPair A B)) ⟨_, continuous_rampJoin⟩
    (fun g t z => rampJoin_smul t g z) rampJoin_zero fun _ => rfl).symm

end Join

end TopComb
