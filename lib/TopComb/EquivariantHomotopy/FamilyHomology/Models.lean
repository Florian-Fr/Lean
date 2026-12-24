module

public import TopComb.EquivariantHomotopy.FamilyHomology.Halo
public import TopComb.TransformationGroups.FamilyJoin.Classifying
public import TopComb.GCW.Adjunction

/-!
# Classifying spaces of families and of pairs of families

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section II.7, p. 150. For families
`𝔉₂ ⊆ 𝔉₁` of subgroups of a topological group `G` one chooses classifying spaces `E𝔉₂ ⊆ E𝔉₁` such
that the inclusion is a closed `G`-cofibration.

* `IsFamilyClassifying 𝔉 E`: the `G`-space `E` is `G`-homotopy equivalent to the classifying space
  `E(𝔉)`; then every `𝔉`-numerable `G`-space has a `G`-map to `E`, and any two `G`-maps to `E` are
  `G`-homotopic;
* `exists_extension_of_halo`: a `G`-map to `E` defined on an open set `{v < 1}` can be extended
  from `{v ≤ 1/2}` to an `𝔉`-numerable `G`-space;
* `IsFamilyPair 𝔉₁ 𝔉₂ E`: the pair `E = (E₁, E₂)` consists of classifying spaces for `𝔉₁` and `𝔉₂`
  and `E₂` is a halo retract of `E₁`; by `IsFamilyPair.of_isGCofibration` this holds for closed
  `G`-cofibrations;
* `IsFamilyPair.nonempty_hom`, `IsFamilyPair.gHomotopic`: a pair `D` of an `𝔉₁`-numerable and an
  `𝔉₂`-numerable `G`-space which is a halo retract has a `G`-map of pairs to `E`, and it is unique
  up to homotopy of maps of pairs. Hence the pair `(E𝔉₁, E𝔉₂)` is unique up to a `G`-homotopy
  equivalence of pairs which is unique up to homotopy.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function unitInterval Topology

namespace TopComb

universe v u

variable {G : Type u} [Group G] [TopologicalSpace G]

/-! ### Classifying spaces -/

/-- The `G`-space `E` is a **classifying space for the family `𝔉`**: it is `G`-homotopy equivalent
to `E(𝔉)`. -/
def IsFamilyClassifying (𝔉 : Set (Subgroup G)) (E : Type u) [TopologicalSpace E] [MulAction G E] :
    Prop :=
  Nonempty (EquivariantHomotopyEquiv G E (FamilyClassifyingSpace 𝔉))

theorem isFamilyClassifying_familyClassifyingSpace (𝔉 : Set (Subgroup G)) :
    IsFamilyClassifying 𝔉 (FamilyClassifyingSpace 𝔉) :=
  ⟨.refl G _⟩

namespace IsFamilyClassifying

variable {𝔉 : Set (Subgroup G)} {E : Type u} [TopologicalSpace E] [MulAction G E]

theorem isFamilyNumerable (hE : IsFamilyClassifying 𝔉 E) : IsFamilyNumerable 𝔉 E :=
  (isFamilyNumerable_familyClassifyingSpace 𝔉).comap hE.some.toFun

theorem of_equiv {E' : Type u} [TopologicalSpace E'] [MulAction G E']
    (hE : IsFamilyClassifying 𝔉 E) (e : EquivariantHomotopyEquiv G E' E) :
    IsFamilyClassifying 𝔉 E' :=
  ⟨e.trans hE.some⟩

/-- An `𝔉`-numerable `G`-space has a `G`-map to `E`. -/
theorem nonempty_map (hE : IsFamilyClassifying 𝔉 E) {X : Type*} [TopologicalSpace X]
    [MulAction G X] (hX : IsFamilyNumerable 𝔉 X) : Nonempty (EquivariantMap G X E) :=
  ⟨hE.some.invFun.comp hX.classifyingMap⟩

/-- Any two `G`-maps to `E` are `G`-homotopic. -/
theorem equivariantHomotopic (hE : IsFamilyClassifying 𝔉 E) {X : Type*} [TopologicalSpace X]
    [MulAction G X] (f g : EquivariantMap G X E) : EquivariantHomotopic f g := by
  let e := hE.some
  have h (f : EquivariantMap G X E) :
      EquivariantHomotopic ((e.invFun.comp e.toFun).comp f) f :=
    e.left_inv.comp_right f
  exact (h f).symm.trans (((equivariantHomotopic_of_milnorJoin (e.toFun.comp f)
    (e.toFun.comp g)).comp_left e.invFun).trans (h g))

end IsFamilyClassifying

/-! ### Extension from a halo -/

/-- The function `s ↦ 3 - 4 s`, cut off to `[0, 1]`: it is `1` for `s ≤ 1/2` and `0` for
`s ≥ 3/4`. -/
def haloCut (s : ℝ) : I :=
  projIcc 0 1 zero_le_one (3 - 4 * s)

theorem continuous_haloCut : Continuous haloCut :=
  continuous_projIcc.comp (by fun_prop)

theorem haloCut_eq_one {s : ℝ} (hs : s ≤ 1 / 2) : haloCut s = 1 :=
  projIcc_of_right_le _ (by linarith)

theorem haloCut_eq_zero {s : ℝ} (hs : 3 / 4 ≤ s) : haloCut s = 0 :=
  projIcc_of_le_left _ (by linarith)

/-- **Extension from a halo.** Let `E` be a classifying space for `𝔉`, let `X` be an `𝔉`-numerable
`G`-space with an invariant continuous function `v`, and let `f` be a `G`-map to `E` on the open
set `{v < 1}`. There is a `G`-map `X → E` which agrees with `f` on `{v ≤ 1/2}`. -/
theorem IsFamilyClassifying.exists_extension_of_halo {𝔉 : Set (Subgroup G)} {E : Type u}
    [TopologicalSpace E] [MulAction G E] (hE : IsFamilyClassifying 𝔉 E) {X : Type*}
    [TopologicalSpace X] [MulAction G X] (hX : IsFamilyNumerable 𝔉 X) {v : X → ℝ}
    (hvc : Continuous v) (hv : ∀ (g : G) x, v (g • x) = v x) (f : X → E)
    (hfc : ∀ x, v x < 1 → ContinuousAt f x) (hf : ∀ (g : G) x, v x < 1 → f (g • x) = g • f x) :
    ∃ F : EquivariantMap G X E, ∀ x, v x ≤ 1 / 2 → F x = f x := by
  obtain ⟨c⟩ := hE.nonempty_map hX
  let O : SubMulAction G X :=
    { carrier := {x | v x < 1}
      smul_mem' := fun g x hx => by
        change v (g • x) < 1
        rw [hv]
        exact hx }
  have hO : IsOpen (O : Set X) := isOpen_lt hvc continuous_const
  let f' : EquivariantMap G O E :=
    { toFun := fun x => f x.1
      continuous_toFun := continuous_iff_continuousAt.2 fun x =>
        (hfc x.1 x.2).comp continuous_subtype_val.continuousAt
      map_smul' := fun g x => hf g x.1 x.2 }
  obtain ⟨N⟩ := hE.equivariantHomotopic
    (c.comp ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ => rfl⟩) f'
  classical
  let F : X → E := fun x => if h : v x < 1 then N (haloCut (v x), ⟨x, h⟩) else c x
  have hF : ∀ x (h : v x < 1), F x = N (haloCut (v x), ⟨x, h⟩) := fun x h => dite_eq_left h
  have hFc : ∀ x, 3 / 4 ≤ v x → F x = c x := fun x h => by
    by_cases h' : v x < 1
    · rw [hF x h', haloCut_eq_zero h]
      exact N.apply_zero _
    · exact dite_eq_right h'
  refine ⟨⟨⟨F, continuous_iff_continuousAt.2 fun x => ?_⟩, fun g x => ?_⟩, fun x hx => ?_⟩
  · rcases lt_or_ge (v x) 1 with h | h
    · refine (hO.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, h⟩)).1 ?_
      have : Continuous fun y : O => N (haloCut (v y.1), y) :=
        N.continuous.comp ((continuous_haloCut.comp (hvc.comp continuous_subtype_val)).prodMk
          continuous_id)
      exact this.continuousAt.congr (Filter.Eventually.of_forall fun y => (hF y.1 y.2).symm)
    · refine c.continuous.continuousAt.congr ?_
      filter_upwards [(isOpen_lt continuous_const hvc).mem_nhds
        (show (3 / 4 : ℝ) < v x by linarith)] with y hy
      exact (hFc y (le_of_lt hy)).symm
  · by_cases h : v x < 1
    · change F (g • x) = g • F x
      rw [hF x h, hF (g • x) (by rwa [hv])]
      simp only [hv]
      exact N.map_smul _ g ⟨x, h⟩
    · change F (g • x) = g • F x
      rw [show F x = c x from dite_eq_right h,
        show F (g • x) = c (g • x) from dite_eq_right (by rwa [hv])]
      exact c.map_smul g x
  · change F x = f x
    rw [hF x (by linarith), haloCut_eq_one hx]
    exact N.apply_one _

/-! ### Closed `G`-cofibrations are halo retracts -/

/-- A closed `G`-cofibration `A ⊆ X` is a halo retract: the homotopy extension property gives a
retraction of `I × X` onto `{0} × X ∪ I × A`. -/
theorem IsGCofibration.isGHaloRetract {X : Type u} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] {A : SubMulAction G X} (hA : IsGCofibration G (A : Set X)) :
    IsGHaloRetract A := by
  obtain ⟨-, -, hext⟩ := hA
  let act : MulAction G I :=
    { smul := fun _ t => t, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have hact : ∀ (g : G) (t : I), g • t = t := fun _ _ => rfl
  have : ContinuousSMul G I := ⟨continuous_snd⟩
  let Z : SubMulAction G (I × X) :=
    { carrier := {p | p.1 = 0 ∨ p.2 ∈ A}
      smul_mem' := fun g p hp => hp.imp id fun h => A.smul_mem g h }
  classical
  let φ : I × X → Z := fun p => if h : p.2 ∈ A then ⟨p, Or.inr h⟩ else ⟨(0, p.2), Or.inl rfl⟩
  have hφ : ∀ t x, x ∈ A → (φ (t, x)).1 = (t, x) := fun t x h => by
    change (dite _ _ _ : Z).1 = _
    rw [dite_eq_left h]
  have hφc : ContinuousOn φ (univ ×ˢ (A : Set X)) := by
    have : ContinuousOn (fun p : I × X => p) (univ ×ˢ (A : Set X)) := continuousOn_id
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact this.congr fun p hp => hφ p.1 p.2 hp.2
  have hφG : ∀ (g : G) t, ∀ a ∈ A, φ (t, g • a) = g • φ (t, a) := fun g t a ha => by
    refine Subtype.ext ?_
    rw [hφ t _ (A.smul_mem g ha), show (g • φ (t, a)).1 = g • (φ (t, a)).1 from rfl, hφ t a ha]
    rfl
  obtain ⟨Φ, hΦG, hΦ0, hΦA⟩ := hext Z ⟨fun x => ⟨(0, x), Or.inl rfl⟩, by fun_prop⟩ φ
    (fun g x => rfl) hφc hφG fun a ha => Subtype.ext (hφ 0 a ha)
  · refine ⟨⟨fun x => 1 - ((Φ (1, x)).1.1 : ℝ), by fun_prop⟩, ⟨fun p => (Φ p).1.2, by fun_prop⟩,
      fun g x => ?_, fun x hx => ?_, fun t g x => ?_, fun x => ?_, fun t x hx => ?_,
      fun x hx => ?_⟩
    · change 1 - ((Φ (1, g • x)).1.1 : ℝ) = _
      rw [hΦG]
      rfl
    · change 1 - ((Φ (1, x)).1.1 : ℝ) = 0
      rw [hΦA 1 x hx, hφ 1 x hx]
      simp
    · change (Φ (t, g • x)).1.2 = _
      rw [hΦG]
      rfl
    · change (Φ (0, x)).1.2 = _
      rw [hΦ0]
      rfl
    · change (Φ (t, x)).1.2 ∈ A
      rw [hΦA t x hx, hφ t x hx]
      exact hx
    · refine (Φ (1, x)).2.resolve_left fun h => ?_
      have hx : 1 - ((Φ (1, x)).1.1 : ℝ) < 1 := hx
      rw [h] at hx
      simp at hx

/-! ### Pairs of classifying spaces -/

theorem GTopPair.GHomotopic.trans {P Q : GTopPair G} {f₀ f₁ f₂ : P ⟶ Q}
    (h₁ : GTopPair.GHomotopic f₀ f₁) (h₂ : GTopPair.GHomotopic f₁ f₂) :
    GTopPair.GHomotopic f₀ f₂ := by
  obtain ⟨F, hF0, hF1, hFG, hFs⟩ := h₁
  obtain ⟨F', hF'0, hF'1, hF'G, hF's⟩ := h₂
  let H : ContinuousMap.Homotopy f₀.toMap.toContinuousMap f₁.toMap.toContinuousMap := ⟨F, hF0, hF1⟩
  let H' : ContinuousMap.Homotopy f₁.toMap.toContinuousMap f₂.toMap.toContinuousMap :=
    ⟨F', hF'0, hF'1⟩
  have key : ∀ t x, (∃ s, (H.trans H') (t, x) = F (s, x) ∧
      ∀ y, (H.trans H') (t, y) = F (s, y)) ∨
      ∃ s, (H.trans H') (t, x) = F' (s, x) ∧ ∀ y, (H.trans H') (t, y) = F' (s, y) := by
    intro t x
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · refine Or.inl ⟨⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩, ?_, ?_⟩
      · rw [ContinuousMap.Homotopy.trans_apply, dite_eq_left ht]
        rfl
      · intro y
        rw [ContinuousMap.Homotopy.trans_apply, dite_eq_left ht]
        rfl
    · refine Or.inr ⟨⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2
        ⟨(not_le.1 ht).le, t.2.2⟩⟩, ?_, ?_⟩
      · rw [ContinuousMap.Homotopy.trans_apply, dite_eq_right ht]
        rfl
      · intro y
        rw [ContinuousMap.Homotopy.trans_apply, dite_eq_right ht]
        rfl
  refine ⟨(H.trans H').toContinuousMap, (H.trans H').map_zero_left, (H.trans H').map_one_left,
    fun t g x => ?_, fun t x hx => ?_⟩
  · rcases key t x with ⟨s, h1, h2⟩ | ⟨s, h1, h2⟩
    · exact (h2 _).trans ((hFG s g x).trans (congrArg _ h1.symm))
    · exact (h2 _).trans ((hF'G s g x).trans (congrArg _ h1.symm))
  · rcases key t x with ⟨s, h1, -⟩ | ⟨s, h1, -⟩
    · exact h1 ▸ hFs s x hx
    · exact h1 ▸ hF's s x hx

/-- The pair `E = (E₁, E₂)` is a **pair of classifying spaces `(E𝔉₁, E𝔉₂)`**: `E₁` is a classifying
space for `𝔉₁`, `E₂` is one for `𝔉₂`, and `E₂` is a halo retract of `E₁`. -/
structure IsFamilyPair (𝔉₁ 𝔉₂ : Set (Subgroup G)) (E : GTopPair G) : Prop where
  space : IsFamilyClassifying 𝔉₁ E.carrier
  sub : IsFamilyClassifying 𝔉₂ E.sub
  halo : IsGHaloRetract E.sub

theorem IsFamilyPair.of_isGCofibration {𝔉₁ 𝔉₂ : Set (Subgroup G)} {E : GTopPair G}
    (h₁ : IsFamilyClassifying 𝔉₁ E.carrier) (h₂ : IsFamilyClassifying 𝔉₂ E.sub)
    (h : IsGCofibration G (E.sub : Set E.carrier)) : IsFamilyPair 𝔉₁ 𝔉₂ E :=
  ⟨h₁, h₂, h.isGHaloRetract⟩

namespace IsFamilyPair

variable {𝔉₁ 𝔉₂ : Set (Subgroup G)} {E D : GTopPair G}

/-- A pair of an `𝔉₁`-numerable `G`-space and an `𝔉₂`-numerable halo retract has a `G`-map of pairs
to `(E𝔉₁, E𝔉₂)`. -/
theorem nonempty_hom (hE : IsFamilyPair 𝔉₁ 𝔉₂ E) (h₁ : IsFamilyNumerable 𝔉₁ D.carrier)
    (h₂ : IsFamilyNumerable 𝔉₂ D.sub) (hD : IsGHaloRetract D.sub) : Nonempty (D ⟶ E) := by
  obtain ⟨u, R, hu, hu0, hRG, hR0, hRA, hR1⟩ := hD
  obtain ⟨f₂⟩ := hE.sub.nonempty_map h₂
  obtain ⟨c⟩ := hE.space.nonempty_map h₁
  classical
  let f : D.carrier → E.carrier := fun x =>
    if h : R (1, x) ∈ D.sub then (f₂ ⟨R (1, x), h⟩).1 else c x
  have hf : ∀ x (h : R (1, x) ∈ D.sub), f x = (f₂ ⟨R (1, x), h⟩).1 := fun x h => dite_eq_left h
  have hfc : ∀ x, u x < 1 → ContinuousAt f x := fun x hx => by
    have hO : IsOpen {x | u x < 1} := isOpen_lt u.continuous continuous_const
    refine (hO.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, hx⟩)).1 ?_
    have : Continuous fun y : {x | u x < 1} => (f₂ ⟨R (1, y.1), hR1 y.1 y.2⟩).1 :=
      continuous_subtype_val.comp (f₂.continuous.comp ((by fun_prop :
        Continuous fun y : {x | u x < 1} => R (1, y.1)).subtype_mk _))
    exact this.continuousAt.congr
      (Filter.Eventually.of_forall fun y => (hf y.1 (hR1 y.1 y.2)).symm)
  have hfG : ∀ (g : G) x, u x < 1 → f (g • x) = g • f x := fun g x hx => by
    have h1 := hR1 x hx
    have h2 : R (1, g • x) ∈ D.sub := by
      rw [hRG]
      exact D.sub.smul_mem g h1
    rw [hf x h1, hf _ h2, show (⟨R (1, g • x), h2⟩ : D.sub) = g • ⟨R (1, x), h1⟩ from
      Subtype.ext (hRG 1 g x), f₂.map_smul]
    rfl
  obtain ⟨F, hF⟩ := hE.space.exists_extension_of_halo h₁ u.continuous hu f hfc hfG
  refine ⟨⟨F, fun x hx => ?_⟩⟩
  rw [hF x (by rw [hu0 x hx]; norm_num), hf x (hRA 1 x hx)]
  exact (f₂ _).2

/-- Any two `G`-maps of pairs from a halo retract to `(E𝔉₁, E𝔉₂)` are homotopic as maps of
pairs. -/
theorem gHomotopic (hE : IsFamilyPair 𝔉₁ 𝔉₂ E) (hD : IsGHaloRetract D.sub) (f g : D ⟶ E) :
    GTopPair.GHomotopic f g := by
  obtain ⟨u, R, hu, hu0, hRG, hR0, hRA, hR1⟩ := hD
  let r : D ⟶ D := ⟨⟨⟨fun x => R (1, x), by fun_prop⟩, hRG 1⟩, hRA 1⟩
  -- every map of pairs is homotopic to its composite with `R₁`
  have hr : ∀ f : D ⟶ E, GTopPair.GHomotopic f (r ≫ f) := fun f =>
    ⟨⟨fun p => f.toMap (R p), f.toMap.continuous.comp R.continuous⟩,
      fun x => congrArg _ (hR0 x), fun _ => rfl,
      fun t a x => (congrArg _ (hRG t a x)).trans (f.toMap.map_smul a _),
      fun t x hx => f.mapsTo _ (hRA t x hx)⟩
  refine (hr f).trans (GTopPair.GHomotopic.trans ?_ (hr g).symm)
  obtain ⟨K⟩ := hE.sub.equivariantHomotopic (GTopPair.subMap f) (GTopPair.subMap g)
  let act : MulAction G I :=
    { smul := fun _ t => t, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have hact : ∀ (g : G) (t : I), g • t = t := fun _ _ => rfl
  let w : I → I := fun t => projIcc 0 1 zero_le_one (3 * (t : ℝ) - 1)
  have hwc : Continuous w := continuous_projIcc.comp (by fun_prop)
  let v : I × D.carrier → ℝ := fun p => min (u p.2) (min (3 * (p.1 : ℝ)) (3 * (1 - (p.1 : ℝ))))
  have hvc : Continuous v := by fun_prop
  classical
  let H : I × D.carrier → E.carrier := fun p =>
    if h : R (1, p.2) ∈ D.sub then (K (w p.1, ⟨R (1, p.2), h⟩)).1
    else if (p.1 : ℝ) ≤ 1 / 2 then f.toMap (R (1, p.2)) else g.toMap (R (1, p.2))
  have hH1 : ∀ t x (h : R (1, x) ∈ D.sub), H (t, x) = (K (w t, ⟨R (1, x), h⟩)).1 :=
    fun t x h => dite_eq_left h
  have hH2 : ∀ (t : I) x, (t : ℝ) ≤ 1 / 3 → H (t, x) = f.toMap (R (1, x)) := fun t x ht => by
    by_cases h : R (1, x) ∈ D.sub
    · rw [hH1 t x h, show w t = 0 from projIcc_of_le_left _ (by linarith)]
      exact congrArg Subtype.val (K.apply_zero _)
    · exact (dite_eq_right h).trans (ite_eq_left (by linarith))
  have hH3 : ∀ (t : I) x, 2 / 3 ≤ (t : ℝ) → H (t, x) = g.toMap (R (1, x)) := fun t x ht => by
    by_cases h : R (1, x) ∈ D.sub
    · rw [hH1 t x h, show w t = 1 from projIcc_of_right_le _ (by linarith)]
      exact congrArg Subtype.val (K.apply_one _)
    · exact (dite_eq_right h).trans (ite_eq_right (by linarith))
  have hRmem : ∀ (a : G) x, R (1, a • x) ∈ D.sub ↔ R (1, x) ∈ D.sub := fun a x => by
    rw [hRG]
    exact SubMulAction.smul_mem_iff' _ a
  have hnum : IsFamilyNumerable 𝔉₁ (I × D.carrier) :=
    hE.space.isFamilyNumerable.comap
      (f.toMap.comp ⟨⟨Prod.snd, continuous_snd⟩, fun _ _ => rfl⟩)
  have hHc : ∀ p, v p < 1 → ContinuousAt H p := fun ⟨t, x⟩ hp => by
    have hf' : Continuous fun p : I × D.carrier => f.toMap (R (1, p.2)) :=
      f.toMap.continuous.comp (by fun_prop)
    have hg' : Continuous fun p : I × D.carrier => g.toMap (R (1, p.2)) :=
      g.toMap.continuous.comp (by fun_prop)
    rcases min_lt_iff.1 hp with h | h
    · have hO : IsOpen {p : I × D.carrier | u p.2 < 1} :=
        isOpen_lt (by fun_prop) continuous_const
      refine (hO.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨(t, x), h⟩)).1 ?_
      have : Continuous fun y : {p : I × D.carrier | u p.2 < 1} =>
          (K (w y.1.1, ⟨R (1, y.1.2), hR1 _ y.2⟩)).1 :=
        continuous_subtype_val.comp (K.continuous.comp ((hwc.comp (by fun_prop)).prodMk
          ((by fun_prop : Continuous fun y : {p : I × D.carrier | u p.2 < 1} =>
            R (1, y.1.2)).subtype_mk _)))
      exact this.continuousAt.congr
        (Filter.Eventually.of_forall fun y => (hH1 y.1.1 y.1.2 (hR1 _ y.2)).symm)
    · rcases min_lt_iff.1 h with h | h
      · refine hf'.continuousAt.congr ?_
        have hO : IsOpen {p : I × D.carrier | 3 * (p.1 : ℝ) < 1} :=
          isOpen_lt (by fun_prop) continuous_const
        filter_upwards [hO.mem_nhds h] with p hp
        have hp : 3 * (p.1 : ℝ) < 1 := hp
        exact (hH2 p.1 p.2 (by linarith)).symm
      · refine hg'.continuousAt.congr ?_
        have hO : IsOpen {p : I × D.carrier | 3 * (1 - (p.1 : ℝ)) < 1} :=
          isOpen_lt (by fun_prop) continuous_const
        filter_upwards [hO.mem_nhds h] with p hp
        have hp : 3 * (1 - (p.1 : ℝ)) < 1 := hp
        exact (hH3 p.1 p.2 (by linarith)).symm
  have hHG : ∀ (a : G) p, v p < 1 → H (a • p) = a • H p := fun a ⟨t, x⟩ _ => by
    change H (t, a • x) = a • H (t, x)
    by_cases h : R (1, x) ∈ D.sub
    · have h' := (hRmem a x).2 h
      rw [hH1 t x h, hH1 t _ h', show (⟨R (1, a • x), h'⟩ : D.sub) = a • ⟨R (1, x), h⟩ from
        Subtype.ext (hRG 1 a x), K.map_smul]
      rfl
    · have h' := mt (hRmem a x).1 h
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · rw [show H (t, x) = _ from (dite_eq_right h).trans (ite_eq_left ht),
          show H (t, a • x) = _ from (dite_eq_right h').trans (ite_eq_left ht)]
        change f.toMap (R (1, a • x)) = a • f.toMap (R (1, x))
        rw [hRG, f.toMap.map_smul]
      · rw [show H (t, x) = _ from (dite_eq_right h).trans (ite_eq_right ht),
          show H (t, a • x) = _ from (dite_eq_right h').trans (ite_eq_right ht)]
        change g.toMap (R (1, a • x)) = a • g.toMap (R (1, x))
        rw [hRG, g.toMap.map_smul]
  obtain ⟨F, hF⟩ := hE.space.exists_extension_of_halo hnum hvc
    (fun a p => by simp only [v, Prod.smul_fst, Prod.smul_snd, hact, hu]) H hHc hHG
  have hv0 : ∀ x, v (0, x) ≤ 1 / 2 := fun x =>
    (min_le_right _ _).trans ((min_le_left _ _).trans (by simp))
  have hv1 : ∀ x, v (1, x) ≤ 1 / 2 := fun x =>
    (min_le_right _ _).trans ((min_le_right _ _).trans (by simp))
  refine ⟨F.toContinuousMap, fun x => ?_, fun x => ?_, fun t a x => F.map_smul a (t, x),
    fun t x hx => ?_⟩
  · exact (hF _ (hv0 x)).trans (hH2 0 x (by norm_num))
  · exact (hF _ (hv1 x)).trans (hH3 1 x (by norm_num))
  · have h1 : F (t, x) = H (t, x) := hF _ ((min_le_left _ _).trans (by
      change u x ≤ _
      rw [hu0 x hx]
      norm_num))
    change F (t, x) ∈ E.sub
    rw [h1, hH1 t x (hRA 1 x hx)]
    exact (K _).2

/-- **Uniqueness of the pair `(E𝔉₁, E𝔉₂)`** (tom Dieck, *Transformation Groups*, p. 150): for two
pairs of classifying spaces there is a `G`-map of pairs `E → E'`, it is unique up to homotopy of
maps of pairs, and it is a `G`-homotopy equivalence of pairs. -/
theorem exists_equivalence {E' : GTopPair G} (hE : IsFamilyPair 𝔉₁ 𝔉₂ E)
    (hE' : IsFamilyPair 𝔉₁ 𝔉₂ E') :
    ∃ (f : E ⟶ E') (f' : E' ⟶ E), GTopPair.GHomotopic (f ≫ f') (𝟙 E) ∧
      GTopPair.GHomotopic (f' ≫ f) (𝟙 E') ∧ ∀ g : E ⟶ E', GTopPair.GHomotopic g f := by
  obtain ⟨f⟩ := hE'.nonempty_hom hE.space.isFamilyNumerable hE.sub.isFamilyNumerable hE.halo
  obtain ⟨f'⟩ := hE.nonempty_hom hE'.space.isFamilyNumerable hE'.sub.isFamilyNumerable hE'.halo
  exact ⟨f, f', hE.gHomotopic hE.halo _ _, hE'.gHomotopic hE'.halo _ _,
    fun g => hE'.gHomotopic hE.halo _ _⟩

end IsFamilyPair

end TopComb
