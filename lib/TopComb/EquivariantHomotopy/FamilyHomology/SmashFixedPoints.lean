module

public import TopComb.EquivariantHomotopy.FamilyHomology.FixedPointBijection

/-!
# The fixed points of `E₁/E₂ ∧ Y`

Let `(E₁, E₂)` be a pair of Hausdorff `G`-spaces with `E₂` closed and `E₂^H = ∅`, and let `Y` be a
pointed Hausdorff `G`-space. Then `(E₁/E₂ ∧ Y)^H` is `WH`-homeomorphic to `(E₁^H)₊ ∧ Y^H`
(`smashFixedPointsHomeomorph`); compare T. tom Dieck, *Transformation Groups* (de Gruyter, 1987),
(II.7.2), (II.7.3). Composing the restriction `[f] ↦ [f^H]` with this homeomorphism gives the map
`smashFixedPointsClass : [X, E₁/E₂ ∧ Y]^0_G → [X^H, (E₁^H)₊ ∧ Y^H]^0_{WH}`.
-/

@[expose] public section

noncomputable section

open Set Function unitInterval Topology MulAction

namespace TopComb

universe u

variable {G : Type u} [Group G]

section Congr

variable {K X Q Q' : Type*} [Group K] [TopologicalSpace X] [TopologicalSpace Q]
  [TopologicalSpace Q'] [MulAction K X] [MulAction K Q] [MulAction K Q'] {x₀ : X} {q₀ : Q}
  {q₀' : Q'}

/-- Composition with a pointed `K`-homeomorphism `Q ≅ Q'` is a bijection
`[X, Q]^0_K ≅ [X, Q']^0_K`. -/
def pointedClassesCongr (e : EquivariantHomeomorph K Q Q') (he : e.toHomeomorph q₀ = q₀') :
    PointedEquivariantHomotopyClasses K X Q x₀ q₀ ≃
      PointedEquivariantHomotopyClasses K X Q' x₀ q₀' where
  toFun := Quotient.lift (fun f => .mk ⟨e.toEquivariantMap.comp f.1,
    (congrArg e.toHomeomorph f.2).trans he⟩) fun f g ⟨L, hL⟩ =>
      PointedEquivariantHomotopyClasses.mk_eq_mk_iff.2 ⟨⟨⟨⟨fun p => e.toHomeomorph (L p),
        e.toHomeomorph.continuous.comp L.continuous⟩, fun x => congrArg e.toHomeomorph
          (L.apply_zero x), fun x => congrArg e.toHomeomorph (L.apply_one x)⟩, fun t a x =>
            (congrArg e.toHomeomorph (L.map_smul t a x)).trans (e.map_smul' a _)⟩,
              fun t => (congrArg e.toHomeomorph (hL t)).trans he⟩
  invFun := Quotient.lift (fun f => .mk ⟨e.symm.toEquivariantMap.comp f.1,
    (congrArg e.symm.toHomeomorph f.2).trans (e.toHomeomorph.symm_apply_eq.2 he.symm)⟩)
      fun f g ⟨L, hL⟩ =>
      PointedEquivariantHomotopyClasses.mk_eq_mk_iff.2 ⟨⟨⟨⟨fun p => e.symm.toHomeomorph (L p),
        e.symm.toHomeomorph.continuous.comp L.continuous⟩, fun x => congrArg e.symm.toHomeomorph
          (L.apply_zero x), fun x => congrArg e.symm.toHomeomorph (L.apply_one x)⟩, fun t a x =>
            (congrArg e.symm.toHomeomorph (L.map_smul t a x)).trans (e.symm.map_smul' a _)⟩,
              fun t => (congrArg e.symm.toHomeomorph (hL t)).trans
                (e.toHomeomorph.symm_apply_eq.2 he.symm)⟩
  left_inv a := by
    induction a using Quotient.inductionOn with
    | h f => exact congrArg PointedEquivariantHomotopyClasses.mk (Subtype.ext
        (EquivariantMap.ext fun x => e.toHomeomorph.symm_apply_apply (f.1 x)))
  right_inv a := by
    induction a using Quotient.inductionOn with
    | h f => exact congrArg PointedEquivariantHomotopyClasses.mk (Subtype.ext
        (EquivariantMap.ext fun x => e.toHomeomorph.apply_symm_apply (f.1 x)))

end Congr

section FixedPoints

variable [TopologicalSpace G] (H : Subgroup G) (E : GTopPair G)
  {Y : Type u} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀)

/-- The base point of `Y^H`. -/
abbrev fixedBasepoint : MulAction.fixedPoints H Y :=
  ⟨y₀, fun h => hy₀ h⟩

omit [TopologicalSpace G] [TopologicalSpace Y] in
theorem smul_fixedBasepoint (w : NormalizerQuotient H) :
    w • fixedBasepoint H hy₀ = fixedBasepoint H hy₀ := by
  induction w using QuotientGroup.induction_on with
  | H n => exact Subtype.ext (hy₀ n)

/-- The smash product `(E₁^H)₊ ∧ Y^H`, a pointed `WH`-space. -/
abbrev FixedSmash : Type u :=
  Smash (G := NormalizerQuotient H) (X := AddBasepoint (MulAction.fixedPoints H E.carrier))
    (Y := MulAction.fixedPoints H Y) (x₀ := Sum.inr ()) AddBasepoint.smul_base
      (smul_fixedBasepoint H hy₀)

/-- The class of `(e, y)` in `E₁/E₂ ∧ Y`, for `e ∈ E₁^H` and `y ∈ Y^H`. -/
def smashFixedInclFun :
    AddBasepoint (MulAction.fixedPoints H E.carrier) × MulAction.fixedPoints H Y → PairSmash E hy₀
  | (.inl e, y) => Smash.mk (.mk E.sub (e : E.carrier)) (y : Y)
  | (.inr _, _) => Smash.base

theorem continuous_smashFixedInclFun : Continuous (smashFixedInclFun H E hy₀) := by
  have h : smashFixedInclFun H E hy₀ = Sum.elim
      (fun p : MulAction.fixedPoints H E.carrier × MulAction.fixedPoints H Y =>
        (Smash.mk (.mk E.sub (p.1 : E.carrier)) (p.2 : Y) : PairSmash E hy₀))
      (fun _ => Smash.base) ∘ Homeomorph.sumProdDistrib := by
    funext ⟨e, y⟩
    cases e <;> rfl
  rw [h]
  refine ((Collapse.continuous_mk.comp ?_).sumElim continuous_const).comp (Homeomorph.continuous _)
  exact (Collapse.continuous_mk.comp (by fun_prop)).prodMk (by fun_prop)

omit [TopologicalSpace Y] in
theorem smashFixedInclFun_mem (p) : smashFixedInclFun H E hy₀ p ∈
    MulAction.fixedPoints H (PairSmash E hy₀) := by
  obtain ⟨e | _, y⟩ := p
  · intro h
    exact congrArg (Collapse.mk _) (Prod.ext (congrArg (Collapse.mk _) (e.2 h)) (y.2 h))
  · exact fun h => Smash.smul_base (h : G)

/-- The `WH`-map `(E₁^H)₊ ∧ Y^H → (E₁/E₂ ∧ Y)^H`. -/
def smashFixedMap : EquivariantMap (NormalizerQuotient H) (FixedSmash H E hy₀)
    (MulAction.fixedPoints H (PairSmash E hy₀)) :=
  Collapse.descendEquivariant (y₀ := fixedBasepoint H (Y := PairSmash E hy₀) Smash.smul_base)
    ⟨⟨fun p => ⟨smashFixedInclFun H E hy₀ p, smashFixedInclFun_mem H E hy₀ p⟩,
      (continuous_smashFixedInclFun H E hy₀).subtype_mk _⟩, fun w p => by
        induction w using QuotientGroup.induction_on with
        | H n => obtain ⟨e | _, y⟩ := p <;> rfl⟩
    (smul_fixedBasepoint H _) (by
      rintro ⟨e | _, y⟩ hp
      · have hy : y = fixedBasepoint H hy₀ := hp.resolve_left (by simp)
        exact Subtype.ext (by rw [hy]; exact Smash.mk_right _)
      · rfl)

variable {H E} [ContinuousSMul G E.carrier] [ContinuousSMul G Y] [T2Space E.carrier] [T2Space Y]

omit [ContinuousSMul G E.carrier] [ContinuousSMul G Y] [T2Space E.carrier] [T2Space Y] in
theorem smashFixedMap_bijective (hsub : ∀ x ∈ E.sub, x ∉ MulAction.fixedPoints H E.carrier) :
    Bijective (smashFixedMap H E hy₀) := by
  have hmk : ∀ (e : MulAction.fixedPoints H E.carrier) (y : MulAction.fixedPoints H Y),
      (e : E.carrier) ∉ E.sub := fun e _ he => hsub _ he e.2
  have hinl : ∀ (e : MulAction.fixedPoints H E.carrier) (y : MulAction.fixedPoints H Y),
      (y : Y) ≠ y₀ → ((Collapse.mk E.sub (e : E.carrier), (y : Y)) :
        Collapse E.sub × Y) ∉ wedgeSubMulAction (G := G) (x₀ := Collapse.pt E.sub)
          Collapse.smul_pt hy₀ := fun e y hy h =>
    h.elim (fun h => hmk e y (Collapse.mk_eq_pt_iff.1 h)) hy
  constructor
  · intro a b hab
    have hab := congrArg Subtype.val hab
    -- a point other than the base point
    have key : ∀ (e : MulAction.fixedPoints H E.carrier) (y : MulAction.fixedPoints H Y),
        (y : Y) ≠ y₀ → ∀ b : FixedSmash H E hy₀,
        (Smash.mk (.mk E.sub (e : E.carrier)) (y : Y) : PairSmash E hy₀) =
          (smashFixedMap H E hy₀ b : PairSmash E hy₀) →
            (Smash.mk (Sum.inl e) y : FixedSmash H E hy₀) = b := by
      intro e y hy b hb
      induction b using Collapse.induction with
      | hmk p =>
        obtain ⟨e' | _, y'⟩ := p
        · have h1 := (Collapse.mk_eq_mk_iff (hinl e y hy)).1 hb
          have h2 : (Collapse.mk E.sub (e : E.carrier)) = Collapse.mk E.sub (e' : E.carrier) :=
            congrArg Prod.fst h1
          have h3 := (Collapse.mk_eq_mk_iff (hmk e y)).1 h2
          obtain rfl : e = e' := Subtype.ext h3
          obtain rfl : y = y' := Subtype.ext (congrArg Prod.snd h1)
          rfl
        · exact absurd (Collapse.mk_eq_pt_iff.1 hb) (hinl e y hy)
      | hpt => exact absurd (Collapse.mk_eq_pt_iff.1 hb) (hinl e y hy)
    have base : ∀ b : FixedSmash H E hy₀, b = Smash.base ∨
        ∃ (e : MulAction.fixedPoints H E.carrier) (y : MulAction.fixedPoints H Y),
          (y : Y) ≠ y₀ ∧ b = (Smash.mk (Sum.inl e) y : FixedSmash H E hy₀) := by
      intro b
      induction b using Collapse.induction with
      | hmk p =>
        obtain ⟨e | _, y⟩ := p
        · by_cases hy : (y : Y) = y₀
          · obtain rfl : y = fixedBasepoint H hy₀ := Subtype.ext hy
            exact .inl (Smash.mk_right _)
          · exact .inr ⟨e, y, hy, rfl⟩
        · exact .inl (Smash.mk_left _)
      | hpt => exact .inl rfl
    rcases base a with rfl | ⟨e, y, hy, rfl⟩
    · rcases base b with rfl | ⟨e, y, hy, rfl⟩
      · rfl
      · exact (key e y hy _ hab.symm).symm
    · exact key e y hy b hab
  · rintro ⟨q, hq⟩
    induction q using Collapse.induction with
    | hmk p =>
      obtain ⟨x, y⟩ := p
      by_cases hw : ((x, y) : Collapse E.sub × Y) ∈ wedgeSubMulAction (G := G)
          (x₀ := Collapse.pt E.sub) Collapse.smul_pt hy₀
      · exact ⟨Smash.base, Subtype.ext (Collapse.mk_of_mem hw).symm⟩
      have hfix (h : H) : (h : G) • ((x, y) : Collapse E.sub × Y) = (x, y) :=
        ((Collapse.mk_eq_mk_iff hw).1 (hq h).symm).symm
      induction x using Collapse.induction with
      | hmk x =>
        have hx : x ∉ E.sub := fun hx => hw (.inl (Collapse.mk_of_mem hx))
        have hxf : x ∈ MulAction.fixedPoints H E.carrier := fun h =>
          ((Collapse.mk_eq_mk_iff hx).1 (congrArg Prod.fst (hfix h)).symm).symm
        exact ⟨Smash.mk (Sum.inl ⟨x, hxf⟩) ⟨y, fun h => congrArg Prod.snd (hfix h)⟩, rfl⟩
      | hpt => exact absurd (.inl rfl) hw
    | hpt => exact ⟨Smash.base, rfl⟩

theorem isClosedMap_smashFixedMap (hE : IsClosed (E.sub : Set E.carrier))
    (hsub : ∀ x ∈ E.sub, x ∉ MulAction.fixedPoints H E.carrier) :
    IsClosedMap (smashFixedMap H E hy₀) := by
  have hpt : IsClosed ({Collapse.pt E.sub} : Set (Collapse E.sub)) := by
    rw [Collapse.isClosed_iff]
    convert hE using 1
    ext x
    exact Collapse.mk_eq_pt_iff
  have hwedge : IsClosed ((wedgeSubMulAction (G := G) (x₀ := Collapse.pt E.sub)
      Collapse.smul_pt hy₀ : SubMulAction G (Collapse E.sub × Y)) : Set (Collapse E.sub × Y)) :=
    (hpt.preimage continuous_fst).union (isClosed_singleton.preimage continuous_snd)
  have hbase : IsClosed ({Smash.base} : Set (PairSmash E hy₀)) := by
    rw [Collapse.isClosed_iff]
    convert hwedge using 1
    ext x
    exact Collapse.mk_eq_pt_iff
  -- `E₁^H × Y^H → E₁/E₂ × Y` is a closed map
  have h1 : IsClosedEmbedding fun e : MulAction.fixedPoints H E.carrier =>
      Collapse.mk E.sub (e : E.carrier) := by
    refine .of_continuous_injective_isClosedMap (Collapse.continuous_mk.comp continuous_subtype_val)
      (fun e e' h => Subtype.ext ((Collapse.mk_eq_mk_iff fun he => hsub _ he e.2).1 h))
      fun C hC => ?_
    rw [Collapse.isClosed_iff]
    convert (isClosed_fixedPoints_of_subgroup H).isClosedEmbedding_subtypeVal.isClosedMap C hC
      using 1
    ext x
    constructor
    · rintro ⟨e, he, hex⟩
      exact ⟨e, he, (Collapse.mk_eq_mk_iff fun he => hsub _ he e.2).1 hex⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨e, he, rfl⟩
  have h2 : IsClosedEmbedding fun p :
      MulAction.fixedPoints H E.carrier × MulAction.fixedPoints H Y =>
      (Collapse.mk E.sub (p.1 : E.carrier), (p.2 : Y)) :=
    h1.prodMap (isClosed_fixedPoints_of_subgroup (G := G) (X := Y) H).isClosedEmbedding_subtypeVal
  intro C hC
  rw [isClosed_induced_iff]
  let C' : Set (MulAction.fixedPoints H E.carrier × MulAction.fixedPoints H Y) :=
    {p | (Smash.mk (Sum.inl p.1) p.2 : FixedSmash H E hy₀) ∈ C}
  have hC' : IsClosed C' := hC.preimage (Collapse.continuous_mk.comp (by fun_prop))
  let q : Collapse E.sub × Y → PairSmash E hy₀ := Collapse.mk _
  let S : Set (Collapse E.sub × Y) := (fun p : MulAction.fixedPoints H E.carrier ×
    MulAction.fixedPoints H Y => (Collapse.mk E.sub (p.1 : E.carrier), (p.2 : Y))) '' C'
  have hS : IsClosed (q '' S ∪ {Smash.base}) := by
    rw [Collapse.isClosed_iff]
    convert (h2.isClosedMap C' hC').union hwedge using 1
    ext x
    constructor
    · rintro (⟨s, hs, hsx⟩ | hx)
      · by_cases hx : x ∈ wedgeSubMulAction (G := G) (x₀ := Collapse.pt E.sub) Collapse.smul_pt hy₀
        · exact .inr hx
        · exact .inl ((Collapse.mk_eq_mk_iff hx).1 hsx.symm ▸ hs)
      · exact .inr (Collapse.mk_eq_pt_iff.1 hx)
    · rintro (hx | hx)
      · exact .inl ⟨x, hx, rfl⟩
      · exact .inr (Collapse.mk_of_mem hx)
  by_cases hb : (Smash.base : FixedSmash H E hy₀) ∈ C
  · refine ⟨_, hS, ?_⟩
    ext ⟨z, hz⟩
    constructor
    · rintro (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hz')
      · exact ⟨_, hp, rfl⟩
      · exact ⟨_, hb, Subtype.ext (Eq.symm hz')⟩
    · rintro ⟨c, hc, hcz⟩
      have hcz := congrArg Subtype.val hcz
      induction c using Collapse.induction with
      | hmk p =>
        obtain ⟨e | _, y⟩ := p
        · exact .inl ⟨_, ⟨(e, y), hc, rfl⟩, hcz⟩
        · exact .inr hcz.symm
      | hpt => exact .inr hcz.symm
  · -- the base point does not belong to the image
    have hSw : ∀ s ∈ S, s ∉ wedgeSubMulAction (G := G) (x₀ := Collapse.pt E.sub)
        Collapse.smul_pt hy₀ := by
      rintro _ ⟨⟨e, y⟩, hp, rfl⟩ (h | h)
      · exact hsub _ (Collapse.mk_eq_pt_iff.1 h) e.2
      · obtain rfl : y = fixedBasepoint H hy₀ := Subtype.ext h
        have hp : (Smash.mk (Sum.inl e) (fixedBasepoint H hy₀) : FixedSmash H E hy₀) ∈ C := hp
        rw [Smash.mk_right] at hp
        exact hb hp
    have hS' : IsClosed (q '' S) := by
      rw [Collapse.isClosed_iff]
      convert h2.isClosedMap C' hC' using 1
      ext x
      constructor
      · rintro ⟨s, hs, hsx⟩
        exact (Collapse.mk_eq_mk_iff (hSw s hs)).1 hsx ▸ hs
      · exact fun hx => ⟨x, hx, rfl⟩
    refine ⟨_, hS', ?_⟩
    ext ⟨z, hz⟩
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨_, hp, rfl⟩
    · rintro ⟨c, hc, hcz⟩
      have hcz := congrArg Subtype.val hcz
      induction c using Collapse.induction with
      | hmk p =>
        obtain ⟨e | _, y⟩ := p
        · exact ⟨_, ⟨(e, y), hc, rfl⟩, hcz⟩
        · have h1 : (Smash.mk (Sum.inr ()) y : FixedSmash H E hy₀) = Smash.base := Smash.mk_left y
          exact absurd (h1 ▸ hc) hb
      | hpt => exact absurd hc hb

/-- **The fixed points of `E₁/E₂ ∧ Y`.** Let `(E₁, E₂)` be a pair of Hausdorff `G`-spaces with `E₂`
closed and `E₂^H = ∅`, and `Y` a pointed Hausdorff `G`-space. Then `(E₁^H)₊ ∧ Y^H` is
`WH`-homeomorphic to `(E₁/E₂ ∧ Y)^H`. -/
def smashFixedPointsHomeomorph (hE : IsClosed (E.sub : Set E.carrier))
    (hsub : ∀ x ∈ E.sub, x ∉ MulAction.fixedPoints H E.carrier) :
    EquivariantHomeomorph (NormalizerQuotient H) (FixedSmash H E hy₀)
      (MulAction.fixedPoints H (PairSmash E hy₀)) where
  toHomeomorph := (Equiv.ofBijective (smashFixedMap H E hy₀)
    (smashFixedMap_bijective hy₀ hsub)).toHomeomorphOfContinuousClosed
      (smashFixedMap H E hy₀).continuous (isClosedMap_smashFixedMap hy₀ hE hsub)
  map_smul' := (smashFixedMap H E hy₀).map_smul

variable {X : Type u} [TopologicalSpace X] [MulAction G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)

/-- The map `b : [X, E₁/E₂ ∧ Y]^0_G → [X^H, (E₁^H)₊ ∧ Y^H]^0_{WH}`, the restriction to the `H`-fixed
points followed by the identification `(E₁/E₂ ∧ Y)^H ≅ (E₁^H)₊ ∧ Y^H`. -/
def smashFixedPointsClass (hE : IsClosed (E.sub : Set E.carrier))
    (hsub : ∀ x ∈ E.sub, x ∉ MulAction.fixedPoints H E.carrier) :
    PointedEquivariantHomotopyClasses G X (PairSmash E hy₀) x₀ Smash.base →
      PointedEquivariantHomotopyClasses (NormalizerQuotient H) (MulAction.fixedPoints H X)
        (FixedSmash H E hy₀) ⟨x₀, fun h => hx₀ h⟩ Smash.base :=
  (pointedClassesCongr (smashFixedPointsHomeomorph hy₀ hE hsub) rfl).symm ∘
    fixedPointsClass H hx₀ Smash.smul_base

end FixedPoints

end TopComb
