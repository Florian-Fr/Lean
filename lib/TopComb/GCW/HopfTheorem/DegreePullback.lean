module

public import TopComb.GCW.HopfTheorem.DegreeImage

/-!
# Restriction to the singular part and the degree modulo `|G|`

Let `G ≠ 1` be a finite group, `A` a pointed `G`-complex and `A_s` its singular part: the subspace
of the points with nontrivial isotropy group, which contains the base point. Then `ΣA_s` is the
singular part of `X = ΣA`. Suppose that the assumptions `TopComb.SuspensionHopf` hold for `ΣA` and
`Y`, and that the trivial group belongs to `φ(G, X, Y)`. T. tom Dieck, *Transformation Groups*,
p. 130.

* `TopComb.singularSubspace`, `TopComb.singularIncl`: the singular part and its inclusion.
* `TopComb.SuspensionHopf.surjective_restrict`: the restriction `r : [ΣA, Y]⁰_G → [ΣA_s, Y]⁰_G` is
  surjective.
* `TopComb.SuspensionHopf.exists_degree_pullback`: the degree `d(f)` modulo `|G|` depends only on
  `r(f)`, and `[ΣA, Y]⁰_G` is the pull-back of `ℤ → ℤ/|G| ← [ΣA_s, Y]⁰_G` (II(4.17)).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

open RelGCWComplex (isotropyIn)
open scoped GSuspension

/-- A map on `T × B` extends to a function on `T × X` along an embedding `j : B → X`, continuous on
`T × j(B)`. -/
theorem exists_extend_of_isEmbedding {T B X Y : Type} [TopologicalSpace T] [TopologicalSpace B]
    [TopologicalSpace X] [TopologicalSpace Y] {j : B → X} (hj : IsEmbedding j) (F : C(T × B, Y))
    (y₀ : Y) :
    ∃ h : T × X → Y, ContinuousOn h (univ ×ˢ range j) ∧ ∀ t b, h (t, j b) = F (t, b) := by
  classical
  have hv (t : T) (b : B) : Function.extend (Prod.map id j) F (fun _ ↦ y₀) (t, j b) =
      F (t, b) :=
    (Function.injective_id.prodMap hj.injective).extend_apply F (fun _ ↦ y₀) (t, b)
  refine ⟨Function.extend (Prod.map id j) F fun _ ↦ y₀, ?_, hv⟩
  rw [continuousOn_iff_continuous_domRestrict]
  let e := hj.toHomeomorph
  refine (F.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
    (e.symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk
      fun p : (univ ×ˢ range j : Set (T × X)) ↦ p.2.2)))).congr ?_
  rintro ⟨⟨t, x⟩, ht, hx⟩
  obtain ⟨b, hb⟩ := hx
  change j b = x at hb
  subst hb
  have hb : e.symm ⟨j b, b, rfl⟩ = b := e.symm_apply_apply b
  exact (congrArg (fun b ↦ F (t, b)) hb).trans (hv t b).symm

variable {G : Type} [Group G] {A : Type} [MulAction G A] {a₀ : A}

/-- The **singular part** of a pointed `G`-space: the points with nontrivial isotropy group, and
the base point. -/
def singularSubspace (ha : ∀ g : G, g • a₀ = a₀) : SubMulAction G A where
  carrier := {a | MulAction.stabilizer G a ≠ ⊥ ∨ a = a₀}
  smul_mem' g a h := by
    rcases h with h | rfl
    · refine .inl fun h' ↦ h ?_
      rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj] at h'
      exact (Subgroup.map_eq_bot_iff_of_injective _ (MulAut.conj g).injective).1 h'
    · exact .inr (ha g)

variable (ha : ∀ g : G, g • a₀ = a₀)

/-- The base point of the singular part. -/
abbrev singularPt : singularSubspace ha := ⟨a₀, .inr rfl⟩

theorem smul_singularPt (g : G) : g • singularPt ha = singularPt ha := Subtype.ext (ha g)

variable [TopologicalSpace A]

/-- The inclusion of the singular part. -/
def singularIncl : GMap G (singularSubspace ha) A :=
  ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ ↦ rfl⟩

variable [T2Space A] [ContinuousConstSMul G A] [Finite G]

theorem isClosed_singularSubspace : IsClosed (singularSubspace ha : Set A) := by
  have h : (singularSubspace ha : Set A) =
      (⋃ g ∈ {g : G | g ≠ 1}, {a | g • a = a}) ∪ {a₀} := by
    ext a
    refine or_congr ?_ Iff.rfl
    rw [ne_eq, Subgroup.eq_bot_iff_forall, mem_iUnion₂]
    push Not
    exact ⟨fun ⟨g, h1, h2⟩ ↦ ⟨g, h2, h1⟩, fun ⟨g, h1, h2⟩ ↦ ⟨g, h2, h1⟩⟩
  rw [h]
  exact ((toFinite _).isClosed_biUnion fun g _ ↦
    isClosed_eq (continuous_const_smul g) continuous_id).union isClosed_singleton

/-- The inclusion `ΣA_s → ΣA`. -/
abbrev singularMap : GMap G (GSuspension (smul_singularPt ha)) (GSuspension ha) :=
  GSuspension.map ha (smul_singularPt ha) (singularIncl ha) rfl

theorem isClosedEmbedding_singularMap : IsClosedEmbedding (singularMap ha).1 :=
  GSuspension.isClosedEmbedding_map ha (smul_singularPt ha) (singularIncl ha) rfl
    (isClosed_singularSubspace ha).isClosedEmbedding_subtypeVal isClosed_singleton

omit [T2Space A] [ContinuousConstSMul G A] [Finite G] in
/-- `ΣA_s` is the singular part of `ΣA`, for `G ≠ 1`. -/
theorem range_singularMap [Nontrivial G] : range (singularMap ha).1 =
    isotropyIn (X := GSuspension ha) {L : Subgroup G | L ≠ ⊥} := by
  ext z
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨t, ⟨a, h | h⟩, rfl⟩ := GSuspension.exists_q _ z
    · intro h'
      refine h (eq_bot_iff.2 fun g hg ↦ h'.le ?_)
      exact congrArg (GSuspension.q ha t) (show g • a = a from hg)
    · intro h'
      obtain ⟨g, hg⟩ := exists_ne (1 : G)
      refine hg (h'.le ?_)
      change GSuspension.q ha t (g • a) = GSuspension.q ha t a
      obtain rfl : a = a₀ := h
      rw [ha]
  · intro hz
    obtain ⟨t, a, rfl⟩ := GSuspension.exists_q ha z
    by_cases h : GSuspension.q ha t a = GSuspension.pt ha
    · exact ⟨GSuspension.pt _, h.symm⟩
    · refine ⟨GSuspension.q _ t ⟨a, .inl fun h' ↦ hz (eq_bot_iff.2 fun g hg ↦ h'.le ?_)⟩, rfl⟩
      have h1 : GSuspension.q ha t (g • a) = GSuspension.q ha t a := hg
      exact congrArg Prod.snd
        (GSuspension.q_injOn ha (p := (t, a)) (p' := (t, g • a)) h1.symm h).symm

omit [Finite G] in
theorem isClosedFamily_ne_bot : IsClosedFamily {L : Subgroup G | L ≠ ⊥} where
  conj _ hL g h := hL ((Subgroup.map_eq_bot_iff_of_injective _ (MulAut.conj g).injective).1 h)
  mono _ hL _ hLL h := hL (eq_bot_iff.2 (hLL.trans h.le))

omit [Finite G] in
theorem card_normalizerQuotient_bot :
    Nat.card (NormalizerQuotient (⊥ : Subgroup G)) = Nat.card G := by
  have h : Subgroup.normalizer ((⊥ : Subgroup G) : Set G) = ⊤ := Subgroup.normalizer_eq_top _
  change ((⊥ : Subgroup G).subgroupOf (Subgroup.normalizer ((⊥ : Subgroup G) : Set G))).index = _
  rw [Subgroup.bot_subgroupOf, Subgroup.index_bot, h]
  exact Nat.card_congr Subgroup.topEquiv.toEquiv

namespace SuspensionHopf

variable [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G A] {ha}
  {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}
  {K : RelGCWComplex.{0, 0} G (univ : Set A) {a₀}} {n : Subgroup G → ℕ} {R : Set (Subgroup G)}

variable (y₀) in
/-- The restriction of pointed `G`-maps `ΣA → Y` to `ΣA_s`. -/
abbrev restrictMap (f : PointedGMap G (GSuspension.pt ha) y₀) :
    PointedGMap G (GSuspension.pt (smul_singularPt ha)) y₀ :=
  GSuspension.restrict ha (smul_singularPt ha) (singularIncl ha) rfl f

variable (ha y₀) in
/-- The restriction `r : [ΣA, Y]⁰_G → [ΣA_s, Y]⁰_G`. -/
def restrict : PointedGHomotopySet G (GSuspension.pt ha) y₀ →
    PointedGHomotopySet G (GSuspension.pt (smul_singularPt ha)) y₀ :=
  Quotient.map (restrictMap y₀) fun _ _ h ↦ h.comp_right (singularMap ha) rfl

omit [T2Space A] [ContinuousConstSMul G A] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [ContinuousSMul G A] [ContinuousSMul G Y] in
theorem restrict_add (v w : PointedGHomotopySet G (GSuspension.pt ha) y₀) :
    restrict ha y₀ (v + w) = restrict ha y₀ v + restrict ha y₀ w := by
  obtain ⟨f, rfl⟩ := PointedGHomotopySet.mk_surjective v
  obtain ⟨f', rfl⟩ := PointedGHomotopySet.mk_surjective w
  exact congrArg (PointedGHomotopySet.mk G)
    (GSuspension.restrict_add ha _ (singularIncl ha) rfl f f')

variable (P : SuspensionHopf ha y₀ K n R) [Nontrivial G]
include P

/-- Every pointed `G`-map `ΣA_s → Y` extends to `ΣA`. -/
theorem exists_extension (g : PointedGMap G (GSuspension.pt (smul_singularPt ha)) y₀) :
    ∃ f : PointedGMap G (GSuspension.pt ha) y₀, restrictMap y₀ f = g := by
  obtain ⟨h, hc, hh⟩ := exists_extend_of_isEmbedding (T := Unit)
    (isClosedEmbedding_singularMap ha).isEmbedding (g.1.comp ContinuousMap.snd) y₀
  rw [range_singularMap] at hc
  obtain ⟨f, hf⟩ := P.assumptions.exists_extension (𝔉 := {L : Subgroup G | L ≠ ⊥})
    isClosedFamily_ne_bot (fun z ↦ h ((), z)) (hc.comp (by fun_prop) fun z hz ↦ ⟨mem_univ _, hz⟩)
    fun γ z hz ↦ by
      rw [← range_singularMap] at hz
      obtain ⟨b, rfl⟩ := hz
      rw [← (singularMap ha).2, hh, hh]
      exact g.2.1 γ b
  have hfg (b) : f.1 ((singularMap ha).1 b) = g.1 b :=
    (hf _ ((range_singularMap ha).le ⟨b, rfl⟩)).trans (hh () b)
  exact ⟨f.toPointed ((hfg (GSuspension.pt _)).trans g.2.2),
    Subtype.ext (ContinuousMap.ext hfg)⟩

/-- The restriction `[ΣA, Y]⁰_G → [ΣA_s, Y]⁰_G` is surjective. -/
theorem surjective_restrict : Function.Surjective (restrict ha y₀) := by
  intro u
  obtain ⟨g, rfl⟩ := PointedGHomotopySet.mk_surjective u
  obtain ⟨f, hf⟩ := P.exists_extension g
  exact ⟨.mk G f, congrArg (PointedGHomotopySet.mk G) hf⟩

/-- **The group `[ΣA_s, Y]⁰_G`.** The sum of maps makes the set of pointed `G`-homotopy classes an
abelian group. Under the assumptions of this section the group laws follow from those of
`[ΣA, Y]⁰_G`, as the restriction is surjective. -/
@[implicit_reducible]
def singularAddCommGroup :
    AddCommGroup (PointedGHomotopySet G (GSuspension.pt (smul_singularPt ha)) y₀) :=
  let := P.addCommGroup
  let : Zero (PointedGHomotopySet G (GSuspension.pt (smul_singularPt ha)) y₀) :=
    ⟨restrict ha y₀ 0⟩
  have hr := P.surjective_restrict
  { AddGroup.ofLeftAxioms
      (hr.forall₃.2 fun u v w ↦ by
        simp only [← restrict_add]
        exact congrArg _ (add_assoc u v w))
      (hr.forall.2 fun v ↦ (restrict_add 0 v).symm.trans (congrArg _ (zero_add v)))
      (hr.forall.2 fun v ↦ by
        have h : -restrict ha y₀ v = restrict ha y₀ (-v) := by
          obtain ⟨f, rfl⟩ := PointedGHomotopySet.mk_surjective v
          exact congrArg (PointedGHomotopySet.mk G)
            (GSuspension.restrict_neg ha _ (singularIncl ha) rfl f).symm
        rw [h]
        exact (restrict_add (-v) v).symm.trans (congrArg _ (neg_add_cancel v))) with
    add_comm := hr.forall₂.2 fun v w ↦
      (restrict_add v w).symm.trans ((congrArg _ (add_comm v w)).trans (restrict_add w v)) }

omit P [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G A] [ContinuousSMul G Y] in
/-- A homotopy between the restrictions to `ΣA_s` is a homotopy on the singular part of `ΣA`. -/
theorem exists_isGHomotopyOn_of_restrict {f f' : PointedGMap G (GSuspension.pt ha) y₀}
    (h : IsPointedGHomotopic G (GSuspension.pt _) y₀ (restrictMap y₀ f).1 (restrictMap y₀ f').1) :
    ∃ h, IsGHomotopyOn f.toGMap f'.toGMap {L : Subgroup G | L ≠ ⊥} h := by
  obtain ⟨F, hG, -, h0, h1⟩ := h
  obtain ⟨h, hc, hh⟩ := exists_extend_of_isEmbedding
    (isClosedEmbedding_singularMap ha).isEmbedding F y₀
  rw [range_singularMap] at hc
  refine ⟨h, hc, fun g t z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩ <;>
    rw [← range_singularMap] at hz <;> obtain ⟨b, rfl⟩ := hz
  · rw [← (singularMap ha).2, hh, hh]
    exact hG g t b
  · exact (hh 0 b).trans (h0 b)
  · exact (hh 1 b).trans (h1 b)

variable (h1 : (⊥ : Subgroup G) ∈ hopfSupport (GSuspension ha) Y n)

/-- The degree `d(f)` of a pointed `G`-homotopy class of maps `ΣA → Y`. -/
def degree (v : PointedGHomotopySet G (GSuspension.pt ha) y₀) : ℤ :=
  Quotient.lift (fun f : PointedGMap G (GSuspension.pt ha) y₀ ↦
      P.orientation.degree h1 (P.dim_above _ h1).1 f.toGMap)
    (fun f f' (h : IsPointedGHomotopic G _ y₀ f.1 f'.1) ↦
      h.isGHomotopic.mapDegree_fixed_eq (f := f.toGMap) (f' := f'.toGMap) ⊥ _ _) v

omit [Nontrivial G] [T2Space A] [ContinuousConstSMul G A] in
theorem degree_mk (f : PointedGMap G (GSuspension.pt ha) y₀) :
    P.degree h1 (.mk G f) = P.orientation.degree h1 (P.dim_above _ h1).1 f.toGMap := rfl

omit [Nontrivial G] [T2Space A] [ContinuousConstSMul G A] in
theorem degree_add (v w : PointedGHomotopySet G (GSuspension.pt ha) y₀) :
    P.degree h1 (v + w) = P.degree h1 v + P.degree h1 w := by
  obtain ⟨f, rfl⟩ := PointedGHomotopySet.mk_surjective v
  obtain ⟨f', rfl⟩ := PointedGHomotopySet.mk_surjective w
  exact GSuspension.mapDegree_add ha (GSuspension.isGCofibration ha K) (P.dim_above _ h1).1
    P.base_fixed _ _ f f'

/-- The degree modulo `|G|` depends only on the restriction to `ΣA_s`. -/
theorem degree_modEq_of_restrict {v w : PointedGHomotopySet G (GSuspension.pt ha) y₀}
    (h : restrict ha y₀ v = restrict ha y₀ w) :
    P.degree h1 v ≡ P.degree h1 w [ZMOD Nat.card G] := by
  obtain ⟨f, rfl⟩ := PointedGHomotopySet.mk_surjective v
  obtain ⟨f', rfl⟩ := PointedGHomotopySet.mk_surjective w
  obtain ⟨k, hk⟩ := exists_isGHomotopyOn_of_restrict (PointedGHomotopySet.mk_eq_mk_iff.1 h)
  rw [← card_normalizerQuotient_bot (G := G)]
  exact P.assumptions.degree_modEq_of_isGHomotopyOn P.orientation h1 (by
    have := P.dim_above _ h1
    have := P.dim_ne_one _ h1
    omega) isClosedFamily_ne_bot (fun L hL ↦ hL.ne') hk

/-- A class is determined by its restriction to `ΣA_s` and its degree. -/
theorem eq_of_restrict_eq {v w : PointedGHomotopySet G (GSuspension.pt ha) y₀}
    (h : restrict ha y₀ v = restrict ha y₀ w) (hd : P.degree h1 v = P.degree h1 w) : v = w := by
  have := P.simplyConnected
  obtain ⟨f, rfl⟩ := PointedGHomotopySet.mk_surjective v
  obtain ⟨f', rfl⟩ := PointedGHomotopySet.mk_surjective w
  obtain ⟨k, hk⟩ := exists_isGHomotopyOn_of_restrict (PointedGHomotopySet.mk_eq_mk_iff.1 h)
  refine PointedGHomotopySet.mk_eq_mk_iff.2 (IsGHomotopic.isPointedGHomotopic
    (GSuspension.isGCofibration ha K) ?_ f.2.2 f'.2.2)
  refine (P.assumptions.isGHomotopic_iff P.orientation P.dim_above P.dim_ne_one f.toGMap
    f'.toGMap).2 fun L hL ↦ ?_
  by_cases hL1 : L = ⊥
  · subst hL1
    exact hd
  · have hx (x : MulAction.fixedPoints L (GSuspension ha)) : (x : GSuspension ha) ∈
        isotropyIn (X := GSuspension ha) {L : Subgroup G | L ≠ ⊥} :=
      isClosedFamily_ne_bot.mono L hL1 _ fun l hl ↦ x.2 ⟨l, hl⟩
    refine mapDegree_eq_of_homotopic _ _ ⟨?_⟩
    exact
      { toFun := fun p ↦ ⟨k (p.1, p.2), hk.mem_fixedPoints p.1 (hx p.2) p.2.2⟩
        continuous_toFun := (hk.continuousOn.comp_continuous
          (by fun_prop : Continuous fun p : I × MulAction.fixedPoints L (GSuspension ha) ↦
            (p.1, (p.2 : GSuspension ha))) fun p ↦ ⟨mem_univ _, hx p.2⟩).subtype_mk _
        map_zero_left := fun x ↦ Subtype.ext (hk.map_zero x (hx x))
        map_one_left := fun x ↦ Subtype.ext (hk.map_one x (hx x)) }

omit [ContinuousConstSMul G A] in
/-- All integers congruent to `d(v)` modulo `|G|` are degrees of classes with the same restriction
to `ΣA_s`. -/
theorem exists_degree_eq (v : PointedGHomotopySet G (GSuspension.pt ha) y₀) {d : ℤ}
    (hd : d ≡ P.degree h1 v [ZMOD Nat.card G]) :
    ∃ w, restrict ha y₀ w = restrict ha y₀ v ∧ P.degree h1 w = d := by
  obtain ⟨f, rfl⟩ := PointedGHomotopySet.mk_surjective v
  have h2 := P.dim_above _ h1
  have h3 := P.dim_ne_one _ h1
  obtain ⟨f', hf', hff⟩ := P.assumptions.exists_degree_eq_of_family P.orientation h1 (by omega)
    (h2.2.trans ((GSuspension.complex ha K).skeletonLT_mono (Nat.sub_le _ _)))
    isClosedFamily_ne_bot (fun h ↦ h rfl) (fun L hL ↦ hL.ne') f.toGMap (d := d) (by
      rwa [card_normalizerQuotient_bot])
  have hr (b) : f'.1 ((singularMap ha).1 b) = f.1 ((singularMap ha).1 b) :=
    hff _ ((range_singularMap ha).le ⟨b, rfl⟩)
  refine ⟨.mk G (f'.toPointed ((hr (GSuspension.pt _)).trans f.2.2)), ?_, hf'⟩
  exact congrArg (PointedGHomotopySet.mk G)
    (Subtype.ext (ContinuousMap.ext hr))

/-- **tom Dieck II(4.17).** The degree modulo `|G|` factors through an additive map
`α : [ΣA_s, Y]⁰_G → ℤ/|G|`, and the resulting square is a pull-back: a class in `[ΣA, Y]⁰_G` is
the same as a class `u` in `[ΣA_s, Y]⁰_G` and an integer `d` with `α(u) = d` in `ℤ/|G|`. -/
theorem exists_degree_pullback :
    ∃ α : PointedGHomotopySet G (GSuspension.pt (smul_singularPt ha)) y₀ → ZMod (Nat.card G),
      (∀ u u', α (u + u') = α u + α u') ∧
      (∀ v, α (restrict ha y₀ v) = (P.degree h1 v : ZMod (Nat.card G))) ∧
      ∀ u (d : ℤ), α u = (d : ZMod (Nat.card G)) →
        ∃! v, restrict ha y₀ v = u ∧ P.degree h1 v = d := by
  let s := Function.surjInv P.surjective_restrict
  have hs (u) : restrict ha y₀ (s u) = u := Function.surjInv_eq P.surjective_restrict u
  have hα (v) : (P.degree h1 (s (restrict ha y₀ v)) : ZMod (Nat.card G)) = P.degree h1 v :=
    (ZMod.intCast_eq_intCast_iff _ _ _).2 (P.degree_modEq_of_restrict h1 (hs _))
  refine ⟨fun u ↦ P.degree h1 (s u), fun u u' ↦ ?_, hα, fun u d hd ↦ ?_⟩
  · have h := hα (s u + s u')
    rw [restrict_add, hs, hs] at h
    exact h.trans ((congrArg Int.cast (P.degree_add h1 _ _)).trans (Int.cast_add _ _))
  · obtain ⟨w, hw, hwd⟩ := P.exists_degree_eq h1 (s u) (d := d)
      ((ZMod.intCast_eq_intCast_iff _ _ _).1 hd.symm)
    refine ⟨w, ⟨hw.trans (hs u), hwd⟩, ?_⟩
    rintro w' ⟨h, h'⟩
    exact P.eq_of_restrict_eq h1 (h.trans (hw.trans (hs u)).symm) (h'.trans hwd.symm)

end SuspensionHopf

end TopComb
