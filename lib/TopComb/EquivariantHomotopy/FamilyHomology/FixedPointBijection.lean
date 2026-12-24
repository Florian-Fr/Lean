module

public import TopComb.EquivariantHomotopy.FamilyHomology.Detection
public import TopComb.EquivariantHomotopy.FamilyHomology.FixedPointExtension
public import TopComb.EquivariantHomotopy.FamilyHomology.SmashContraction
public import TopComb.TransformationGroups.ParacompactOrbit

/-!
# Restriction of pointed `G`-maps to the `H`-fixed points

Let `H` be a closed subgroup of the compact Lie group `G` and `WH = NH/H`.

* `fixedPointsClass H`: the restriction `[X, Q]^0_G → [X^H, Q^H]^0_{WH}` on pointed homotopy
  classes;
* `fixedPointsClass_bijective`: let `𝔉₂ ⊆ 𝔉₁` be families with `𝔉₁ ∖ 𝔉₂ ⊆ (H)` such that no group
  in `𝔉₂` contains a conjugate of `H`. The restriction is bijective if the isotropy groups of
  `X ∖ {x₀}` belong to `𝔉₁`, `X` satisfies the paracompactness and retraction hypotheses of
  Proposition II.(7.4) of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), p. 152, and `Q`
  has a contraction with parameters in `E𝔉₂`.
-/

@[expose] public section

noncomputable section

open Set Function unitInterval Topology MulAction

namespace TopComb

universe u v

section GlueClosed

variable {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]

/-- Two continuous functions on closed sets which cover `Z`, agreeing on the intersection, define a
continuous function on `Z`. -/
theorem exists_continuousMap_glue_closed {p q : Z → Prop} (hp : IsClosed {z | p z})
    (hq : IsClosed {z | q z}) (hpq : ∀ z, p z ∨ q z) (f : ∀ z, p z → Y) (g : ∀ z, q z → Y)
    (hf : Continuous fun z : {z // p z} => f z.1 z.2)
    (hg : Continuous fun z : {z // q z} => g z.1 z.2) (hfg : ∀ z h h', f z h = g z h') :
    ∃ F : C(Z, Y), (∀ z h, F z = f z h) ∧ ∀ z h, F z = g z h := by
  classical
  let F : Z → Y := fun z => if h : p z then f z h else g z ((hpq z).resolve_left h)
  have h1 : ∀ z h, F z = f z h := fun z h => dite_eq_left h
  have h2 : ∀ z h, F z = g z h := fun z h => by
    by_cases h' : p z
    · rw [h1 z h', hfg]
    · exact dite_eq_right h'
  refine ⟨⟨F, continuous_iff_isClosed.2 fun C hC => ?_⟩, h1, h2⟩
  have h3 := (hp.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage hf)).union
    (hq.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage hg))
  convert h3 using 1
  ext z
  constructor
  · intro hz
    rcases hpq z with h | h
    · exact .inl ⟨⟨z, h⟩, show f z h ∈ C from h1 z h ▸ hz, rfl⟩
    · exact .inr ⟨⟨z, h⟩, show g z h ∈ C from h2 z h ▸ hz, rfl⟩
  · rintro (⟨⟨z, h⟩, hz, rfl⟩ | ⟨⟨z, h⟩, hz, rfl⟩)
    · change F z ∈ C
      rw [h1 z h]
      exact hz
    · change F z ∈ C
      rw [h2 z h]
      exact hz

end GlueClosed

variable {G : Type v} [Group G]

section Restriction

variable (H : Subgroup G) {X Q : Type*} [TopologicalSpace X] [TopologicalSpace Q] [MulAction G X]
  [MulAction G Q]

/-- The restriction `f^H : X^H → Q^H` of a `G`-map to the `H`-fixed points, a `WH`-map. -/
def weylFixedPointsMap (f : EquivariantMap G X Q) :
    EquivariantMap (NormalizerQuotient H) (MulAction.fixedPoints H X)
      (MulAction.fixedPoints H Q) where
  toFun x := ⟨f x, fun h => (f.map_smul (h : G) x).symm.trans (congrArg f (x.2 h))⟩
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
  map_smul' w x := by
    induction w using QuotientGroup.induction_on with
    | H n => exact Subtype.ext (f.map_smul (n : G) x)

@[simp]
theorem weylFixedPointsMap_coe (f : EquivariantMap G X Q) (x : MulAction.fixedPoints H X) :
    (weylFixedPointsMap H f x : Q) = f x :=
  rfl

variable {x₀ : X} {q₀ : Q} (hx₀ : ∀ g : G, g • x₀ = x₀) (hq₀ : ∀ g : G, g • q₀ = q₀)

/-- **The restriction to fixed points** `[X, Q]^0_G → [X^H, Q^H]^0_{WH}`, `[f] ↦ [f^H]`. -/
def fixedPointsClass : PointedEquivariantHomotopyClasses G X Q x₀ q₀ →
    PointedEquivariantHomotopyClasses (NormalizerQuotient H) (MulAction.fixedPoints H X)
      (MulAction.fixedPoints H Q) ⟨x₀, fun h => hx₀ h⟩ ⟨q₀, fun h => hq₀ h⟩ :=
  Quotient.lift (fun f => .mk ⟨weylFixedPointsMap H f.1, Subtype.ext f.2⟩) fun f g ⟨K, hK⟩ => by
    refine PointedEquivariantHomotopyClasses.mk_eq_mk_iff.2 ⟨⟨⟨⟨fun p => ⟨K (p.1, p.2), fun h =>
      (K.map_smul p.1 (h : G) p.2).symm.trans (congrArg (fun x => K (p.1, x)) (p.2.2 h))⟩,
        (K.continuous.comp (by fun_prop)).subtype_mk _⟩, fun x => Subtype.ext (K.apply_zero x),
          fun x => Subtype.ext (K.apply_one x)⟩, fun t w x => ?_⟩, fun t => Subtype.ext (hK t)⟩
    induction w using QuotientGroup.induction_on with
    | H n => exact Subtype.ext (K.map_smul t (n : G) x)

theorem fixedPointsClass_mk (f : PointedEquivariantMap G X Q x₀ q₀) :
    fixedPointsClass H hx₀ hq₀ (.mk f) = .mk ⟨weylFixedPointsMap H f.1, Subtype.ext f.2⟩ :=
  rfl

end Restriction

/-- The trivial action on the unit interval. -/
@[instance_reducible]
def trivialIntervalAction (G : Type*) [Group G] : MulAction G I where
  smul _ t := t
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] trivialIntervalAction

/-- The `G`-subspace `I × G X^H ∪ {0, 1} × X` of `I × X`, where `G` acts trivially on `I`. -/
def cylinderSaturation (H : Subgroup G) (X : Type u) [MulAction G X] : SubMulAction G (I × X) where
  carrier := {p | p.2 ∈ fixedSaturation H X ∨ p.1 = 0 ∨ p.1 = 1}
  smul_mem' g _ hp := hp.imp_left fun h => (fixedSaturation H X).smul_mem g h

section Bijective

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

instance continuousSMul_trivialInterval : ContinuousSMul G I :=
  ⟨continuous_snd⟩

omit [IsTopologicalGroup G] in
/-- A closed subgroup `H` of a compact Lie group which is contained in the conjugate `g⁻¹ H g` is
equal to it. -/
theorem conjPreimage_eq_of_le (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) {g : G} (h : H ≤ conjPreimage g H) : conjPreimage g H = H := by
  have h1 : conjPreimage g⁻¹ H ≤ H := fun m hm => by
    have := h (mem_conjPreimage.1 hm)
    simpa [mul_assoc] using mem_conjPreimage.1 this
  have h2 : conjPreimage g⁻¹ H = H := by
    by_contra hne
    exact not_conj_lt_self hG g⁻¹ hH (lt_of_le_of_ne h1 hne)
  refine le_antisymm (fun m hm => ?_) h
  have h3 : g * m * g⁻¹ ∈ conjPreimage g⁻¹ H := h2.symm ▸ mem_conjPreimage.1 hm
  simpa [mul_assoc] using mem_conjPreimage.1 h3

variable {H : Subgroup G} {𝔉₁ 𝔉₂ : Set (Subgroup G)} {X : Type u} [TopologicalSpace X]
  [MulAction G X] {x₀ : X} {Q : Type u} [TopologicalSpace Q] [MulAction G Q] {q₀ : Q}

omit [IsTopologicalGroup G] [TopologicalSpace X] in
/-- The isotropy group of a point of `X^H` other than the base point is `H`. -/
theorem stabilizer_eq_of_mem_fixedPoints_family (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (h₁ : ∀ L ∈ 𝔉₁, L ∉ 𝔉₂ → ∃ g : G, L = conjPreimage g H)
    (h₂ : ∀ L ∈ 𝔉₂, ∀ g : G, ¬ conjPreimage g H ≤ L) {x : X} (hx : stabilizer G x ∈ 𝔉₁)
    (hxH : x ∈ MulAction.fixedPoints H X) : stabilizer G x = H := by
  have hle : H ≤ stabilizer G x := fun h hh => hxH ⟨h, hh⟩
  obtain ⟨g, hg⟩ := h₁ _ hx fun h => h₂ _ h 1 fun m hm => hle (by
    simpa using mem_conjPreimage.1 hm)
  rw [hg]
  exact conjPreimage_eq_of_le hG hH (hg ▸ hle)

omit [IsTopologicalGroup G] [TopologicalSpace X] in
/-- If `x` and `g x` belong to `X^H` and `x` is not the base point, then `g` normalizes `H`. -/
theorem mem_normalizer_of_mem_fixedPoints (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (h₁ : ∀ L ∈ 𝔉₁, L ∉ 𝔉₂ → ∃ g : G, L = conjPreimage g H)
    (h₂ : ∀ L ∈ 𝔉₂, ∀ g : G, ¬ conjPreimage g H ≤ L) (hx₀ : ∀ g : G, g • x₀ = x₀)
    (hX : ∀ x : X, x ≠ x₀ → stabilizer G x ∈ 𝔉₁) {x : X} (hx : x ≠ x₀)
    (hxH : x ∈ MulAction.fixedPoints H X) {g : G} (hgx : g • x ∈ MulAction.fixedPoints H X) :
    g ∈ Subgroup.normalizer (H : Set G) := by
  have hgx₀ : g • x ≠ x₀ := fun h => hx (by rw [← inv_smul_smul g x, h, hx₀])
  have e1 := stabilizer_eq_of_mem_fixedPoints_family hG hH h₁ h₂ (hX x hx) hxH
  have e2 := stabilizer_eq_of_mem_fixedPoints_family hG hH h₁ h₂ (hX _ hgx₀) hgx
  refine Subgroup.mem_normalizer_iff.2 fun h => ?_
  nth_rewrite 1 [← e1]
  rw [← e2, mem_stabilizer_iff, mem_stabilizer_iff, mul_smul, inv_smul_smul, mul_smul,
    smul_left_cancel_iff]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X] in
/-- The points of `X` outside `G X^H` have isotropy groups in `𝔉₂`. -/
theorem stabilizer_mem_of_notMem_fixedSaturation
    (h₁ : ∀ L ∈ 𝔉₁, L ∉ 𝔉₂ → ∃ g : G, L = conjPreimage g H) (hx₀ : ∀ g : G, g • x₀ = x₀)
    (hX : ∀ x : X, x ≠ x₀ → stabilizer G x ∈ 𝔉₁) {x : X} (hx : x ∉ fixedSaturation H X) :
    stabilizer G x ∈ 𝔉₂ := by
  have hne : x ≠ x₀ := fun h => hx (fixedPoints_subset_fixedSaturation fun a => by
    rw [h]
    exact hx₀ a)
  by_contra h
  obtain ⟨g, hg⟩ := h₁ _ (hX x hne) h
  refine hx ⟨g, fun a => ?_⟩
  have : g⁻¹ * a * g ∈ stabilizer G x := by
    rw [hg, mem_conjPreimage]
    simp [mul_assoc]
  have h3 := congrArg (g • ·) (mem_stabilizer_iff.1 this)
  simp only [smul_smul, mul_assoc, mul_inv_cancel_left] at h3
  exact (mul_smul (a : G) g x).symm.trans h3

variable [ContinuousSMul G X] [T2Space X] [ContinuousSMul G Q]

/-- **Restriction to the fixed points is bijective.** Let `H` be a closed subgroup of the compact
Lie group `G`, and let `𝔉₂ ⊆ 𝔉₁` be families such that the groups in `𝔉₁ ∖ 𝔉₂` are conjugate to `H`
and no group in `𝔉₂` contains a conjugate of `H`. Let `X` be a pointed `G`-space whose isotropy
groups apart from the base point belong to `𝔉₁`, such that the open subsets of `X` and `I × X` are
paracompact and `G X^H ⊆ X` and `I × G X^H ∪ {0, 1} × X ⊆ I × X` are `G`-neighbourhood retracts.
Let `Q` be a pointed `G`-space with a contraction with parameters in `E𝔉₂`. Then
`[X, Q]^0_G → [X^H, Q^H]^0_{WH}` is bijective. -/
theorem fixedPointsClass_bijective (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (h₁ : ∀ L ∈ 𝔉₁, L ∉ 𝔉₂ → ∃ g : G, L = conjPreimage g H)
    (h₂ : ∀ L ∈ 𝔉₂, ∀ g : G, ¬ conjPreimage g H ≤ L) (hx₀ : ∀ g : G, g • x₀ = x₀)
    (hq₀ : ∀ g : G, g • q₀ = q₀) (hX : ∀ x : X, x ≠ x₀ → stabilizer G x ∈ 𝔉₁)
    (hXp : HereditarilyParacompact X) (hXIp : HereditarilyParacompact (I × X))
    (hr : IsGNeighborhoodRetract (fixedSaturation H X))
    (hrI : IsGNeighborhoodRetract (cylinderSaturation H X))
    (Φ : ParametricContraction G (FamilyClassifyingSpace 𝔉₂) Q) :
    Bijective (fixedPointsClass H (X := X) (Q := Q) hx₀ hq₀) := by
  have : Nonempty Q := ⟨q₀⟩
  have : ParacompactSpace X := hXp.paracompactSpace
  have : ParacompactSpace (I × X) := hXIp.paracompactSpace
  have : ContinuousSMul G (I × X) := inferInstance
  have hsat : IsClosed (fixedSaturation H X : Set X) := isClosed_fixedSaturation
  -- a pointed `WH`-map on `X^H` satisfies the compatibility condition for all of `G`
  have hcomp : ∀ f : EquivariantMap (NormalizerQuotient H) (MulAction.fixedPoints H X)
      (MulAction.fixedPoints H Q),
      (∀ x : MulAction.fixedPoints H X, (x : X) = x₀ → (f x : Q) = q₀) →
      ∀ (x x' : MulAction.fixedPoints H X) (g : G), g • (x : X) = x' →
        (f x' : Q) = g • (f x : Q) := fun f hf x x' g hg => by
    by_cases hx : (x : X) = x₀
    · rw [hf x hx, hq₀, hf x' (by rw [← hg, hx, hx₀])]
    · have hn := mem_normalizer_of_mem_fixedPoints hG hH h₁ h₂ hx₀ hX hx x.2
        (g := g) (hg.symm ▸ x'.2)
      have h3 := f.map_smul (((⟨g, hn⟩ : Subgroup.normalizer (H : Set G)) :
        NormalizerQuotient H)) x
      have h4 : ((⟨g, hn⟩ : Subgroup.normalizer (H : Set G)) : NormalizerQuotient H) • x = x' :=
        Subtype.ext hg
      rw [h4] at h3
      exact congrArg Subtype.val h3
  constructor
  · -- injectivity
    intro a b hab
    induction a using Quotient.inductionOn with | h f =>
    induction b using Quotient.inductionOn with | h f' =>
    obtain ⟨K, hK⟩ := PointedEquivariantHomotopyClasses.mk_eq_mk_iff.1 hab
    obtain ⟨L, hLG, hL⟩ := exists_saturation_extension (H := H) (X := X) (Q := Q)
      ⟨fun p => (K p : Q), continuous_subtype_val.comp K.continuous⟩ fun t x x' g hg =>
        hcomp ⟨⟨fun x => K (t, x), K.continuous.comp (by fun_prop)⟩, fun w x => K.map_smul t w x⟩
          (fun x hx => by
            obtain rfl : x = ⟨x₀, fun h => hx₀ h⟩ := Subtype.ext hx
            exact congrArg Subtype.val (hK t)) x x' g hg
    -- at the ends the extension is given by `f` and `f'`
    have hend : ∀ (t : I) (k : EquivariantMap G X Q),
        (∀ x : MulAction.fixedPoints H X, (K (t, x) : Q) = k x) →
          ∀ y : fixedSaturation H X, L (t, y) = k y := fun t k hk y => by
      obtain ⟨g, hg⟩ := y.2
      have h1 : g • y = ⟨g • (y : X), fixedPoints_subset_fixedSaturation hg⟩ := rfl
      have h2 : g • L (t, y) = g • k y := by
        rw [← hLG, h1]
        exact (hL t ⟨g • (y : X), hg⟩).trans ((hk _).trans (k.map_smul g y))
      exact smul_left_cancel g h2
    have hL0 := hend 0 f.1 fun x => congrArg Subtype.val (K.apply_zero x)
    have hL1 := hend 1 f'.1 fun x => congrArg Subtype.val (K.apply_one x)
    let D := cylinderSaturation H X
    obtain ⟨e, he0, he1⟩ := exists_continuousMap_glue_closed
      (Z := {p : I × X // p.1 = 0 ∨ p.1 = 1}) (Y := Q) (p := fun p => p.1.1 = 0)
      (q := fun p => p.1.1 = 1) (isClosed_eq (by fun_prop) continuous_const)
      (isClosed_eq (by fun_prop) continuous_const) (fun p => p.2) (fun p _ => f.1 p.1.2)
      (fun p _ => f'.1 p.1.2) (f.1.continuous.comp (by fun_prop))
      (f'.1.continuous.comp (by fun_prop)) fun p h h' => absurd (h.symm.trans h') zero_ne_one
    obtain ⟨d, hd1, hd2⟩ := exists_continuousMap_glue_closed (Z := D) (Y := Q)
      (p := fun p => p.1.2 ∈ fixedSaturation H X) (q := fun p => p.1.1 = 0 ∨ p.1.1 = 1)
      (hsat.preimage (by fun_prop)) ((isClosed_eq (by fun_prop) continuous_const).union
        (isClosed_eq (by fun_prop) continuous_const)) (fun p => p.2)
      (fun p h => L (p.1.1, ⟨p.1.2, h⟩)) (fun p h => e ⟨p.1, h⟩)
      (L.continuous.comp (by fun_prop)) (e.continuous.comp (by fun_prop)) fun p h h' => by
        rcases h' with h0 | h0
        · rw [he0 _ h0]
          exact (congrArg (fun t => L (t, ⟨p.1.2, h⟩)) h0).trans (hL0 _)
        · rw [he1 _ h0]
          exact (congrArg (fun t => L (t, ⟨p.1.2, h⟩)) h0).trans (hL1 _)
    have hd0 (x : X) : d ⟨(0, x), .inr (.inl rfl)⟩ = f.1 x :=
      (hd2 _ (.inl rfl)).trans (he0 _ rfl)
    have hd1' (x : X) : d ⟨(1, x), .inr (.inr rfl)⟩ = f'.1 x :=
      (hd2 _ (.inr rfl)).trans (he1 _ rfl)
    have hdG : ∀ (g : G) (p : D), d (g • p) = g • d p := by
      rintro g ⟨⟨t, x⟩, hp⟩
      by_cases hx : x ∈ fixedSaturation H X
      · have h1 := hd1 ⟨(t, x), hp⟩ hx
        have h2 := hd1 (g • ⟨(t, x), hp⟩) ((fixedSaturation H X).smul_mem g hx)
        exact h2.trans ((hLG t g ⟨x, hx⟩).trans (congrArg (g • ·) h1.symm))
      · obtain rfl | rfl : t = 0 ∨ t = 1 := hp.resolve_left hx
        · exact (hd0 (g • x)).trans ((f.1.map_smul g x).trans (congrArg _ (hd0 x).symm))
        · exact (hd1' (g • x)).trans ((f'.1.map_smul g x).trans (congrArg _ (hd1' x).symm))
    have hDc : IsClosed (D : Set (I × X)) := (hsat.preimage continuous_snd).union
      ((isClosed_eq continuous_fst continuous_const).union
        (isClosed_eq continuous_fst continuous_const))
    have hnum : IsFamilyNumerable 𝔉₂ (complSub D) := by
      have : ParacompactSpace (complSub D) := hXIp _ hDc.isOpen_compl
      refine isFamilyNumerable_of_paracompactSpace hG fun p => ?_
      have h3 : stabilizer G p = stabilizer G p.1.2 := by
        ext g
        exact ⟨fun h => congrArg (fun q : complSub D => q.1.2) h,
          fun h => Subtype.ext (Prod.ext rfl h)⟩
      rw [h3]
      exact stabilizer_mem_of_notMem_fixedSaturation h₁ hx₀ hX fun h => p.2 (.inl h)
    obtain ⟨F, hF⟩ := exists_extension_of_neighborhoodRetract Φ hDc hrI hnum.classifyingMap
      ⟨d, hdG⟩
    refine PointedEquivariantHomotopyClasses.mk_eq_mk_iff.2
      ⟨⟨⟨F.toContinuousMap, fun x => ?_, fun x => ?_⟩, fun t g x => F.map_smul g (t, x)⟩,
        fun t => ?_⟩
    · exact (hF ⟨(0, x), .inr (.inl rfl)⟩).trans (hd0 x)
    · exact (hF ⟨(1, x), .inr (.inr rfl)⟩).trans (hd1' x)
    · have hx : x₀ ∈ MulAction.fixedPoints H X := fun h => hx₀ h
      refine (hF ⟨(t, x₀), .inl (fixedPoints_subset_fixedSaturation hx)⟩).trans ?_
      refine (hd1 _ (fixedPoints_subset_fixedSaturation hx)).trans ?_
      exact (hL t ⟨x₀, hx⟩).trans (congrArg Subtype.val (hK t))
  · -- surjectivity
    intro b
    induction b using Quotient.inductionOn with | h f =>
    have hx : x₀ ∈ MulAction.fixedPoints H X := fun h => hx₀ h
    obtain ⟨L, hLG, hL⟩ := exists_saturation_extension (H := H) (X := X) (Q := Q)
      ⟨fun p => (f.1 p.2 : Q), continuous_subtype_val.comp (f.1.continuous.comp continuous_snd)⟩
        fun t x x' g hg => hcomp f.1 (fun x hx => by
            obtain rfl : x = ⟨x₀, fun h => hx₀ h⟩ := Subtype.ext hx
            exact congrArg Subtype.val f.2) x x' g hg
    have hnum : IsFamilyNumerable 𝔉₂ (complSub (fixedSaturation H X)) := by
      have : ParacompactSpace (complSub (fixedSaturation H X)) := hXp _ hsat.isOpen_compl
      refine isFamilyNumerable_of_paracompactSpace hG fun p => ?_
      have h3 : stabilizer G p = stabilizer G p.1 := by
        ext g
        exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
      rw [h3]
      exact stabilizer_mem_of_notMem_fixedSaturation h₁ hx₀ hX p.2
    obtain ⟨F, hF⟩ := exists_extension_of_neighborhoodRetract Φ hsat hr hnum.classifyingMap
      ⟨⟨fun x => L (0, x), by fun_prop⟩, fun g x => hLG 0 g x⟩
    have hFf (x : MulAction.fixedPoints H X) : F x = f.1 x :=
      (hF ⟨x, fixedPoints_subset_fixedSaturation x.2⟩).trans (hL 0 x)
    refine ⟨.mk ⟨F, (hFf ⟨x₀, hx⟩).trans (congrArg Subtype.val f.2)⟩, ?_⟩
    exact congrArg PointedEquivariantHomotopyClasses.mk
      (Subtype.ext (EquivariantMap.ext fun x => Subtype.ext (hFf x)))

end Bijective

end TopComb
