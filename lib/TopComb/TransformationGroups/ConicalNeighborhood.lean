module

public import TopComb.TransformationGroups.ConicalOrbit
public import TopComb.TransformationGroups.CoveringHomotopy

/-!
# Conical neighborhoods

Theorem II.8.3 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Chapter II, Section 8 (p. 103): an invariant open neighborhood `U` of a closed invariant
set `A` is equivalent to the whole `G`-space `X`, by an equivalence that is the identity near
`A`, when the orbit structures of `(U/A)/G` and `(X/A)/G` are conical with vertex `{A}*`.

The quotient `(X/A)/G` is read through `X/G`: it is the space `X/G` with the image `A/G` of `A`
collapsed to a point, and a conical structure on it is a map `c : X/G → C°B`
(`IsConicalCollapse`) that is a quotient map, sends exactly `A/G` to the vertex, is injective off
`A/G`, and carries the orbit structure to the labels `tB` along the rays. This is equivalent to a
homeomorphism `C°B ≅ (X/G)/(A/G)` taking the vertex to the collapsed point `{A}*`
(`isConicalCollapse_iff_exists_homeomorph`).

* `OpenCone.ray`, `OpenCone.continuousOn_ray`: the ray coordinate off the vertex;
* `IsConicalCollapse`: the conical structure of `(X/A)/G` with vertex `{A}*`;
* `collapseSetoid`, `isConicalCollapse_iff_exists_homeomorph`: the space `(X/G)/(A/G)` and the
  equivalence of `IsConicalCollapse` with a homeomorphism `(X/G)/(A/G) ≃ₜ C°B`;
* `exists_isLevelMove_Icc_of_isConicalCollapse`: over each band `B × [a, b]`, `0 < a < b`, of the
  cone, a `G`-space with a conical orbit structure is a product (Theorem II.7.1);
* `exists_isLevelMove_Ici`: product structures over the bands `[a + n, a + n + 1]` glue to one
  over `[a, ∞)`;
* `exists_equivariantHomeomorph_of_isLevelMove`: two `G`-spaces that agree below level `1` and
  are products above it are equivalent;
* `exists_equivariantHomeomorph_of_isConicalCollapse`: Theorem II.8.3, for an equivariant open
  embedding `ι : Z → X` in place of the inclusion `U ⊆ X`.

## Proof

Theorem II.8.2 for the open cones (`OpenCone.exists_homeomorph_eqOn_of_isOpenEmbedding`) gives a
label preserving homeomorphism `g : C°D ≅ C°B` agreeing near the vertex with the open embedding
`C°D → C°B` induced by `ι`; after a radial reparametrization, `g` agrees with it on `D × [*, 1]`.
Through `g`, both `Z` and `X` get conical coordinates over the same cone `C°D`, which agree on the
parts of cone parameter at most `1`. The book lifts the homeomorphism `X/G ≅ U/G` by
iterating the covering homotopy theorem (Theorem II.7.3) along the cone parameter. That would apply
Theorem II.7.3 to `G`-spaces with orbit space `D × [a, b]`, whose hereditary paracompactness does
not follow from that of `D`; here the argument applies Theorem II.7.1, whose base is `D` itself,
to the parts of `Z` and of `X` over the bands `D × [n, n + 1]` (each as a pull-back `G`-space over
`D × I`). Glued along the bands, these give product structures of the parts over `D × [1, ∞)`,
and the equivalence `Z ≅ X` is `ι` below level `1` and moves along the product structures above
it: down to level `1` in `Z`, then up in `X`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MulAction Function
open scoped NNReal

namespace TopComb

/-! ### The ray coordinate of an open cone -/

namespace OpenCone

variable {B : Type*}

/-- The ray coordinate `[b, s] ↦ b` off the vertex (an arbitrary point of `B` at the vertex). -/
def ray [Nonempty B] : OpenCone B → B :=
  lift (fun b s => if s = 0 then Classical.arbitrary B else b) fun _ _ => by simp

theorem ray_mk_of_ne_zero [Nonempty B] (b : B) {s : ℝ≥0} (hs : s ≠ 0) : ray (mk b s) = b := by
  simp [ray, hs]

theorem mk_ray_radius [Nonempty B] (x : OpenCone B) : mk (ray x) (radius x) = x := by
  obtain ⟨b, s, rfl⟩ := exists_eq_mk x
  by_cases hs : s = 0
  · subst hs
    exact mk_zero_eq _ _
  · rw [ray_mk_of_ne_zero b hs, radius_mk]

variable [TopologicalSpace B]

theorem isOpen_radius_ne_zero : IsOpen {x : OpenCone B | radius x ≠ 0} :=
  isOpen_ne_fun continuous_radius continuous_const

/-- The ray coordinate is continuous off the vertex. -/
theorem continuousOn_ray [Nonempty B] : ContinuousOn ray {x : OpenCone B | radius x ≠ 0} := by
  have hq := isQuotientMap_mk.restrictPreimage_isOpen (isOpen_radius_ne_zero (B := B))
  rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
  have : {x : OpenCone B | radius x ≠ 0}.domRestrict ray ∘
      {x : OpenCone B | radius x ≠ 0}.restrictPreimage (fun p : B × ℝ≥0 => mk p.1 p.2) =
      fun p => p.1.1 := by
    funext p
    exact ray_mk_of_ne_zero p.1.1 p.2
  rw [this]
  exact continuous_fst.comp continuous_subtype_val

end OpenCone

open OpenCone

/-! ### Conical structures of collapsed orbit spaces -/

section Collapse

variable (G : Type*) {X B : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
  [TopologicalSpace B]

/-- **The orbit structure of `(X/A)/G` is conical with vertex `{A}*`** and base `(B, tB)`, read
through `X/G` (Bredon, *Introduction to Compact Transformation Groups*, Theorem II.8.3 (p. 103)).
The map `c : X/G → C°B` is a quotient map, sends exactly the image `A/G` of `A` to the vertex
(the points of radius `0`), is injective off `A/G`, and the orbit type of `x ∉ A` is the label
`tB b` of the ray `[b, s]` through `c(G x)`. Such a `c` induces a homeomorphism of the space
`(X/G)/(A/G) = (X/A)/G` onto `C°B` taking `{A}*` to the vertex. -/
structure IsConicalCollapse (A : Set X) (tB : B → OrbitType G)
    (c : orbitRel.Quotient G X → OpenCone B) : Prop where
  isQuotientMap : IsQuotientMap c
  radius_eq_zero_iff : ∀ x, radius (c (Quotient.mk _ x)) = 0 ↔ x ∈ A
  injective : ∀ q q', c q = c q' → radius (c q) ≠ 0 → q = q'
  label_eq : ∀ x, x ∉ A → label tB (c (Quotient.mk _ x)) = some (orbitTypeOf G x)

variable {G} {A : Set X} {tB : B → OrbitType G} {c : orbitRel.Quotient G X → OpenCone B}

namespace IsConicalCollapse

theorem continuous (hc : IsConicalCollapse G A tB c) : Continuous c :=
  hc.isQuotientMap.continuous

theorem surjective (hc : IsConicalCollapse G A tB c) : Surjective c :=
  hc.isQuotientMap.surjective

theorem label_eq_some (hc : IsConicalCollapse G A tB c) {x : X}
    (hx : radius (c (Quotient.mk _ x)) ≠ 0) :
    label tB (c (Quotient.mk _ x)) = some (orbitTypeOf G x) :=
  hc.label_eq x fun h => hx ((hc.radius_eq_zero_iff x).2 h)

/-- Composing with a label preserving homeomorphism of cones keeps a conical structure. -/
theorem comp_homeomorph {D : Type*} [TopologicalSpace D] {tD : D → OrbitType G}
    (hc : IsConicalCollapse G A tB c) (e : OpenCone B ≃ₜ OpenCone D)
    (he : ∀ y, label tD (e y) = label tB y) : IsConicalCollapse G A tD (e ∘ c) := by
  have hrad : ∀ y, radius (e y) = 0 ↔ radius y = 0 := fun y => by
    rw [← label_eq_none_iff tD, he, label_eq_none_iff]
  refine ⟨e.isQuotientMap.comp hc.isQuotientMap, fun x => ?_, fun q q' h hq => ?_, fun x hx => ?_⟩
  · rw [comp_apply, hrad]
    exact hc.radius_eq_zero_iff x
  · exact hc.injective q q' (e.injective h) fun h' => hq ((hrad _).2 h')
  · rw [comp_apply, he]
    exact hc.label_eq x hx

end IsConicalCollapse

omit [TopologicalSpace B] in
/-- Two points of radius `0` of an open cone are equal: both are the vertex. -/
theorem OpenCone.eq_of_radius_eq_zero {y y' : OpenCone B} (hy : radius y = 0)
    (hy' : radius y' = 0) : y = y' := by
  obtain ⟨b, -, -⟩ := exists_eq_mk y
  rw [eq_mk_zero_of_radius_eq_zero hy b, eq_mk_zero_of_radius_eq_zero hy' b]

variable (G) in
/-- The equivalence relation on `X/G` collapsing the image `A/G` of `A` to one point. Its quotient
is `(X/G)/(A/G)`, the orbit space `(X/A)/G` of Theorem II.8.3 of Bredon, *Introduction to Compact
Transformation Groups*. -/
def collapseSetoid (A : Set X) : Setoid (orbitRel.Quotient G X) where
  r q q' := q = q' ∨ (q ∈ Quotient.mk _ '' A ∧ q' ∈ Quotient.mk _ '' A)
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, fun h => ?_, fun h h' => ?_⟩
    · rcases h with rfl | ⟨h₁, h₂⟩
      exacts [Or.inl rfl, Or.inr ⟨h₂, h₁⟩]
    · rcases h with rfl | ⟨h₁, h₂⟩
      · exact h'
      · rcases h' with rfl | ⟨-, h₃⟩
        exacts [Or.inr ⟨h₁, h₂⟩, Or.inr ⟨h₁, h₃⟩]

/-- **The conical structure of `(X/A)/G` as a homeomorphism.** A map `c : X/G → C°B` is a conical
structure of `(X/A)/G` with vertex `{A}*` (`IsConicalCollapse`) exactly when it factors as the
collapse `X/G → (X/G)/(A/G)` followed by a homeomorphism `e : (X/G)/(A/G) ≃ₜ C°B` taking exactly
the collapsed point `{A}*` to the vertex (the points of radius `0`), with the orbit type of each
`x ∉ A` the label of the ray through `e({G x})`. -/
theorem isConicalCollapse_iff_exists_homeomorph :
    IsConicalCollapse G A tB c ↔
      ∃ e : Quotient (collapseSetoid G A) ≃ₜ OpenCone B,
        (∀ q, c q = e (Quotient.mk _ q)) ∧
        (∀ x, radius (e (Quotient.mk _ (Quotient.mk _ x))) = 0 ↔ x ∈ A) ∧
        ∀ x, x ∉ A →
          label tB (e (Quotient.mk _ (Quotient.mk _ x))) = some (orbitTypeOf G x) := by
  constructor
  · intro hc
    have hrel : ∀ q q', (collapseSetoid G A).r q q' → c q = c q' := by
      rintro q q' (rfl | ⟨⟨x, hx, rfl⟩, ⟨x', hx', rfl⟩⟩)
      · rfl
      · exact OpenCone.eq_of_radius_eq_zero ((hc.radius_eq_zero_iff x).2 hx)
          ((hc.radius_eq_zero_iff x').2 hx')
    let f : Quotient (collapseSetoid G A) → OpenCone B := Quotient.lift c hrel
    have hfc : Continuous f := hc.continuous.quotient_lift hrel
    have hfq : IsQuotientMap f := IsQuotientMap.of_comp continuous_quotient_mk' hfc hc.isQuotientMap
    have hinj : Injective f := by
      rintro ⟨q⟩ ⟨q'⟩ h
      change c q = c q' at h
      apply Quotient.sound
      by_cases hq : radius (c q) = 0
      · obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
        obtain ⟨x', rfl⟩ := Quotient.mk_surjective q'
        exact Or.inr ⟨⟨x, (hc.radius_eq_zero_iff x).1 hq, rfl⟩,
          ⟨x', (hc.radius_eq_zero_iff x').1 (h ▸ hq), rfl⟩⟩
      · exact Or.inl (hc.injective q q' h hq)
    refine ⟨(Equiv.ofBijective f ⟨hinj, hfq.surjective⟩).toHomeomorphOfContinuousOpen hfc
      (hfq.isCoinducing.isOpenMap_of_injective hinj), fun _ => rfl, hc.radius_eq_zero_iff,
      hc.label_eq⟩
  · rintro ⟨e, hce, hrad, hlab⟩
    have hc : c = e ∘ Quotient.mk _ := funext hce
    subst hc
    refine ⟨e.isQuotientMap.comp isQuotientMap_quotient_mk', hrad, fun q q' h hq => ?_, hlab⟩
    rcases Quotient.exact (e.injective h) with h' | ⟨⟨x, hx, rfl⟩, -⟩
    · exact h'
    · exact absurd ((hrad x).2 hx) hq

end Collapse

/-! ### Product structures over the bands of the cone -/

section Bands

variable {G Z D : Type*} [Group G] [MulAction G Z]

/-- The cone parameter of the point of `C°D` over which `z` lies, for `c : Z/G → C°D`. -/
def coneLevel [TopologicalSpace D] (c : orbitRel.Quotient G Z → OpenCone D) (z : Z) : ℝ :=
  (radius (c (Quotient.mk _ z)) : ℝ)

/-- The ray of the point of `C°D` over which `z` lies, for `c : Z/G → C°D`. -/
def coneRay [Nonempty D] (c : orbitRel.Quotient G Z → OpenCone D) (z : Z) : D :=
  ray (c (Quotient.mk _ z))

theorem coneLevel_smul [TopologicalSpace D] (c : orbitRel.Quotient G Z → OpenCone D) (g : G)
    (z : Z) :
    coneLevel c (g • z) = coneLevel c z := by
  rw [coneLevel, coneLevel, quotient_mk_orbitRel_smul]

theorem coneRay_smul [Nonempty D] (c : orbitRel.Quotient G Z → OpenCone D) (g : G) (z : Z) :
    coneRay c (g • z) = coneRay c z := by
  rw [coneRay, coneRay, quotient_mk_orbitRel_smul]

theorem continuous_coneLevel [TopologicalSpace Z] [TopologicalSpace D]
    {c : orbitRel.Quotient G Z → OpenCone D} (hc : Continuous c) :
    Continuous (coneLevel c) :=
  NNReal.continuous_coe.comp (continuous_radius.comp (hc.comp continuous_quotient_mk'))

variable [TopologicalSpace G] [TopologicalSpace Z] [TopologicalSpace D]

/-- Off the vertex, a quotient map `c : Q → C°D` injective off the vertex is a homeomorphism. -/
def offVertexHomeomorph {Q : Type*} [TopologicalSpace Q] (c : Q → OpenCone D)
    (hc : IsQuotientMap c) (hinj : ∀ q q', c q = c q' → radius (c q) ≠ 0 → q = q') :
    c ⁻¹' {y | radius y ≠ 0} ≃ₜ {y : OpenCone D | radius y ≠ 0} :=
  have hi : Injective ({y : OpenCone D | radius y ≠ 0}.restrictPreimage c) := fun x y hxy =>
    Subtype.ext (hinj x y (congrArg Subtype.val hxy) x.2)
  (Equiv.ofBijective _ ⟨hi, hc.surjective.restrictPreimage _⟩).toHomeomorphOfContinuousOpen
    hc.continuous.restrictPreimage
    ((hc.restrictPreimage_isOpen isOpen_radius_ne_zero).isCoinducing.isOpenMap_of_injective hi)

theorem apply_offVertexHomeomorph_symm {Q : Type*} [TopologicalSpace Q] {c : Q → OpenCone D}
    (hc : IsQuotientMap c) (hinj : ∀ q q', c q = c q' → radius (c q) ≠ 0 → q = q')
    (y : {y : OpenCone D | radius y ≠ 0}) :
    c ((offVertexHomeomorph c hc hinj).symm y : Q) = y := by
  conv_rhs => rw [← (offVertexHomeomorph c hc hinj).apply_symm_apply y]
  rfl

theorem band_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) (t : unitInterval) :
    0 < a + (t : ℝ) * (b - a) := by
  nlinarith [t.2.1]

/-- The point `[d, a + t (b - a)]` of the band `D × [a, b]` of the cone. -/
def bandPoint {a b : ℝ} (ha : 0 < a) (hab : a < b) (p : D × unitInterval) :
    {y : OpenCone D | radius y ≠ 0} :=
  ⟨mk p.1 (a + p.2 * (b - a)).toNNReal, by
    change radius _ ≠ 0
    rw [radius_mk]
    exact (Real.toNNReal_pos.2 (band_pos ha hab p.2)).ne'⟩

theorem continuous_bandPoint {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Continuous (bandPoint (D := D) ha hab) :=
  Continuous.subtype_mk (continuous_mk.comp (continuous_fst.prodMk
    (continuous_real_toNNReal.comp (continuous_const.add
      ((continuous_subtype_val.comp continuous_snd).mul continuous_const))))) _

/-- The map `D × I → Q`, `(d, t) ↦ c⁻¹[d, a + t (b - a)]`, along the band `D × [a, b]` of the
cone. -/
def bandMap {Q : Type*} [TopologicalSpace Q] {c : Q → OpenCone D}
    (e : c ⁻¹' {y | radius y ≠ 0} ≃ₜ {y : OpenCone D | radius y ≠ 0}) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) : C(D × unitInterval, Q) :=
  ⟨fun p => (e.symm (bandPoint ha hab p) : Q),
    continuous_subtype_val.comp (e.symm.continuous.comp (continuous_bandPoint ha hab))⟩

/-- **Product structure over a band of the cone** (Theorem II.7.1 of Bredon, *Introduction to
Compact Transformation Groups*, applied to a band). Let `G` be a compact Lie group, `Z` a
`G`-space and `c : Z/G → C°D` a conical structure with a Hausdorff hereditarily paracompact base
`D`. Then for `0 < a < b` there is an equivariant product structure of the part of `Z` over the
band `D × [a, b]` of the cone, moving along the rays. The part of `Z/G` over the band is
`D × [a, b]`, and Theorem II.7.1 is applied to the pull-back of `Z` along `D × I ≅ D × [a, b]`,
whose orbit space is `D × I`. -/
theorem exists_isLevelMove_Icc_of_isConicalCollapse [CompactSpace G] [ContinuousSMul G Z]
    [T2Space Z] [T2Space D] [Nonempty D] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hD : HereditarilyParacompact D) {A : Set Z} {tD : D → OrbitType G}
    {c : orbitRel.Quotient G Z → OpenCone D} (hc : IsConicalCollapse G A tD c) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ∃ m : ℝ → Z → Z, IsLevelMove (coneRay c) (coneLevel c) univ (Icc a b) m ∧
      LevelMoveCommutes G (coneRay c) (coneLevel c) univ (Icc a b) m := by
  have := hG.isTopologicalGroup
  have hba : 0 < b - a := sub_pos.2 hab
  set e := offVertexHomeomorph c hc.isQuotientMap hc.injective
  set h := bandMap e ha hab
  set E := Pullback.orbitHomeomorph h
  -- the image of a point of the pull-back in the cone
  have hch : ∀ p : Pullback h, c (Quotient.mk _ (Pullback.snd h p)) =
      mk (Pullback.fst h p).1 (a + (Pullback.fst h p).2 * (b - a)).toNNReal := fun p => by
    rw [← Pullback.apply_fst]
    exact apply_offVertexHomeomorph_symm hc.isQuotientMap hc.injective _
  have hpos : ∀ t : unitInterval, 0 < a + (t : ℝ) * (b - a) := band_pos ha hab
  have hlev : ∀ p : Pullback h, coneLevel c (Pullback.snd h p) =
      a + (Pullback.fst h p).2 * (b - a) := fun p => by
    rw [coneLevel, hch, radius_mk, Real.coe_toNNReal _ (hpos _).le]
  have hray : ∀ p : Pullback h, coneRay c (Pullback.snd h p) = (Pullback.fst h p).1 := fun p => by
    rw [coneRay, hch, ray_mk_of_ne_zero _ ((Real.toNNReal_pos.2 (hpos _)).ne')]
  -- the orbit types are constant along the lines `{d} × I`
  have key : ∀ p : Pullback h, orbitTypeOf G p = tD (productBase E p) := fun p => by
    have hl := hc.label_eq_some (x := Pullback.snd h p) (by
      rw [hch, radius_mk]
      exact (Real.toNNReal_pos.2 (hpos _)).ne')
    rw [hch, label_mk_of_ne_zero _ _ ((Real.toNNReal_pos.2 (hpos _)).ne'), Option.some_inj] at hl
    rw [orbitTypeOf, Pullback.stabilizer_eq]
    exact hl.symm
  obtain ⟨m, hm, hmG⟩ := hasLevelMoves hG (Pullback h) D hD E fun p p' hpp' => by
    rw [key, key, hpp']
  have hE : ∀ p : Pullback h, productBase E p = (Pullback.fst h p).1 := fun _ => rfl
  have hE' : ∀ p : Pullback h, productLevel E p = (Pullback.fst h p).2 := fun _ => rfl
  have hI : ∀ p : Pullback h, productLevel E p ∈ Icc (0 : ℝ) 1 := productLevel_mem E
  -- the point of the pull-back over a point of `Z` in the band
  set lvl : Z → ℝ := fun z => (coneLevel c z - a) / (b - a)
  have hlvl : ∀ {z}, coneLevel c z ∈ Icc a b → lvl z ∈ Icc (0 : ℝ) 1 := fun hz =>
    ⟨div_nonneg (by linarith [hz.1]) hba.le, (div_le_one hba).2 (by linarith [hz.2])⟩
  have hrad : ∀ {z}, coneLevel c z ∈ Icc a b → radius (c (Quotient.mk _ z)) ≠ 0 :=
    fun {z} hz h0 => by
    have : coneLevel c z = 0 := by rw [coneLevel, h0, NNReal.coe_zero]
    linarith [hz.1]
  have hlift : ∀ z (hz : coneLevel c z ∈ Icc a b),
      h (coneRay c z, ⟨lvl z, hlvl hz⟩) = Quotient.mk _ z := fun z hz => by
    change ((e.symm (bandPoint ha hab (coneRay c z, ⟨lvl z, hlvl hz⟩)) : c ⁻¹' _) :
      orbitRel.Quotient G Z) = _
    have he : e ⟨Quotient.mk _ z, hrad hz⟩ = bandPoint ha hab (coneRay c z, ⟨lvl z, hlvl hz⟩) := by
      apply Subtype.ext
      show c (Quotient.mk _ z) = mk (coneRay c z) (a + lvl z * (b - a)).toNNReal
      have : a + lvl z * (b - a) = coneLevel c z := by
        simp only [lvl]
        field_simp
        ring
      rw [this, coneLevel, Real.toNNReal_coe, coneRay, mk_ray_radius]
    rw [← he, Homeomorph.symm_apply_apply]
  let lift : ∀ z, coneLevel c z ∈ Icc a b → Pullback h := fun z hz =>
    Pullback.mk (coneRay c z, ⟨lvl z, hlvl hz⟩) z (hlift z hz)
  have hlift_snd : ∀ p (hp : coneLevel c (Pullback.snd h p) ∈ Icc a b),
      lift (Pullback.snd h p) hp = p := fun p hp => by
    refine Pullback.ext (Prod.ext (hray p) (Subtype.ext ?_)) rfl
    change lvl (Pullback.snd h p) = _
    simp only [lvl, hlev]
    field_simp
    ring
  -- the product structure on `Z`
  let M : ℝ → Z → Z := fun t z =>
    if hz : coneLevel c z ∈ Icc a b then Pullback.snd h (m ((t - a) / (b - a)) (lift z hz)) else z
  have hM : ∀ t z (hz : coneLevel c z ∈ Icc a b),
      M t z = Pullback.snd h (m ((t - a) / (b - a)) (lift z hz)) := fun t z hz => dite_eq_left hz
  have hs : ∀ {t}, t ∈ Icc a b → (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 := fun ht =>
    ⟨div_nonneg (by linarith [ht.1]) hba.le, (div_le_one hba).2 (by linarith [ht.2])⟩
  have hmfst : ∀ {s} (hs : s ∈ Icc (0 : ℝ) 1) p,
      Pullback.fst h (m s p) = ((Pullback.fst h p).1, ⟨s, hs⟩) := fun hs p =>
    Prod.ext (hm.base_eq _ hs p trivial (hI p)) (Subtype.ext (hm.level_eq _ hs p trivial (hI p)))
  have hlevM : ∀ t ∈ Icc a b, ∀ z (hz : coneLevel c z ∈ Icc a b), coneLevel c (M t z) = t :=
    fun t ht z hz => by
      rw [hM t z hz, hlev, hmfst (hs ht)]
      change a + (t - a) / (b - a) * (b - a) = t
      field_simp
      ring
  refine ⟨M, ⟨?_, fun t ht z _ hz => ?_, fun t ht z _ hz => hlevM t ht z hz,
    fun t ht s hs' z _ hz => ?_, fun z _ hz => ?_⟩, fun g t ht z _ hz => ?_⟩
  · -- continuity
    rw [continuousOn_iff_continuous_domRestrict]
    set S := Icc a b ×ˢ {z | coneRay c z ∈ univ ∧ coneLevel c z ∈ Icc a b}
    have hcz : Continuous fun p : S => c (Quotient.mk _ (p : ℝ × Z).2) :=
      hc.continuous.comp (continuous_quotient_mk'.comp (continuous_snd.comp continuous_subtype_val))
    have hliftc : Continuous fun p : S => lift (p : ℝ × Z).2 p.2.2.2 := by
      refine Continuous.subtype_mk (Continuous.prodMk (Continuous.prodMk ?_ ?_)
        (continuous_snd.comp continuous_subtype_val)) _
      · exact continuousOn_ray.comp_continuous hcz fun p => hrad p.2.2.2
      · exact Continuous.subtype_mk (((continuous_coneLevel hc.continuous).comp
          (continuous_snd.comp continuous_subtype_val)).sub continuous_const |>.div_const _) _
    have : S.domRestrict (fun p : ℝ × Z => M p.1 p.2) = fun p : S =>
        Pullback.snd h (m (((p : ℝ × Z).1 - a) / (b - a)) (lift (p : ℝ × Z).2 p.2.2.2)) := by
      funext p
      exact hM _ _ p.2.2.2
    rw [this]
    refine (Pullback.snd h).continuous.comp (hm.continuousOn.comp_continuous
      ((((continuous_fst.comp continuous_subtype_val).sub continuous_const).div_const _).prodMk
        hliftc) fun p => ⟨hs p.2.1, trivial, hI _⟩)
  · rw [hM t z hz, hray, hmfst (hs ht)]
    rfl
  · have hz' : coneLevel c (M s z) ∈ Icc a b := by rw [hlevM s hs' z hz]; exact hs'
    have hgen : ∀ w (hw : coneLevel c w ∈ Icc a b) p, w = Pullback.snd h p → lift w hw = p := by
      rintro w hw p rfl
      exact hlift_snd p hw
    rw [hM t _ hz', hgen _ hz' _ (hM s z hz), hm.move_move _ (hs ht) _ (hs hs') _ trivial (hI _),
      hM t z hz]
  · rw [hM _ z hz]
    have : (coneLevel c z - a) / (b - a) = productLevel E (lift z hz) := rfl
    rw [this, hm.move_self _ trivial (hI _)]
    rfl
  · have hgz : coneLevel c (g • z) ∈ Icc a b := by rwa [coneLevel_smul]
    have hlg : lift (g • z) hgz = g • lift z hz := Pullback.ext (by
      rw [Pullback.fst_smul]
      refine Prod.ext ?_ (Subtype.ext ?_)
      · change coneRay c (g • z) = coneRay c z
        rw [coneRay, coneRay, quotient_mk_orbitRel_smul]
      · change lvl (g • z) = lvl z
        simp only [lvl, coneLevel_smul]) rfl
    rw [hM t _ hgz, hM t z hz, hlg, hmG g _ (hs ht) _ trivial (hI _), Pullback.snd_smul]

end Bands

end TopComb

/-! ### Gluing product structures along the bands `[a + n, a + n + 1]` -/

namespace TopComb

section Ici

variable {W Y : Type*} [TopologicalSpace W] {q : W → Y} {τ : W → ℝ} {V : Set Y}

/-- The product structure over `[a, a + n + 1]` glued from structures `m k` over the bands
`[a + k, a + k + 1]`, `k ≤ n`. -/
def glueBands (τ : W → ℝ) (a : ℝ) (m : ℕ → ℝ → W → W) : ℕ → ℝ → W → W
  | 0 => m 0
  | n + 1 => glueInterval τ (a + ((n : ℝ) + 1)) (glueBands τ a m n) (m (n + 1))

variable {a : ℝ} {m : ℕ → ℝ → W → W}

theorem isLevelMove_glueBands (hτc : Continuous τ)
    (hm : ∀ n : ℕ, IsLevelMove q τ V (Icc (a + n) (a + ((n : ℝ) + 1))) (m n)) (n : ℕ) :
    IsLevelMove q τ V (Icc a (a + ((n : ℝ) + 1))) (glueBands τ a m n) := by
  induction n with
  | zero =>
    have := hm 0
    simp only [Nat.cast_zero, add_zero] at this ⊢
    exact this
  | succ n ih =>
    have h1 := hm (n + 1)
    push_cast at h1 ⊢
    exact ih.glueInterval hτc h1 (by linarith [n.cast_nonneg (α := ℝ)]) (by linarith)

theorem levelMoveCommutes_glueBands {G : Type*} [SMul G W] (hτc : Continuous τ)
    (hτG : ∀ (g : G) w, τ (g • w) = τ w)
    (hm : ∀ n : ℕ, IsLevelMove q τ V (Icc (a + n) (a + ((n : ℝ) + 1))) (m n))
    (hmG : ∀ n : ℕ, LevelMoveCommutes G q τ V (Icc (a + n) (a + ((n : ℝ) + 1))) (m n)) (n : ℕ) :
    LevelMoveCommutes G q τ V (Icc a (a + ((n : ℝ) + 1))) (glueBands τ a m n) := by
  induction n with
  | zero =>
    have := hmG 0
    simp only [Nat.cast_zero, add_zero] at this ⊢
    exact this
  | succ n ih =>
    have h1 := hm (n + 1)
    have h1G := hmG (n + 1)
    push_cast at h1 h1G ⊢
    exact LevelMoveCommutes.glueInterval hτG (isLevelMove_glueBands hτc hm n) h1
      (by linarith [n.cast_nonneg (α := ℝ)]) (by linarith) ih h1G

/-- The glued structures over `[a, a + n + 1]` extend one another. -/
theorem glueBands_succ (hτc : Continuous τ)
    (hm : ∀ n : ℕ, IsLevelMove q τ V (Icc (a + n) (a + ((n : ℝ) + 1))) (m n)) (n : ℕ)
    {t : ℝ} {w : W}
    (hw : q w ∈ V) (ht : t ∈ Icc a (a + ((n : ℝ) + 1)))
    (hτ : τ w ∈ Icc a (a + ((n : ℝ) + 1))) :
    glueBands τ a m (n + 1) t w = glueBands τ a m n t w := by
  have h := isLevelMove_glueBands hτc hm n
  have hb : a + ((n : ℝ) + 1) ∈ Icc a (a + ((n : ℝ) + 1)) :=
    ⟨by linarith [n.cast_nonneg (α := ℝ)], le_rfl⟩
  change glueInterval τ (a + ((n : ℝ) + 1)) _ _ t w = _
  rw [glueInterval, ite_eq_left ht.2, glueMid, ite_eq_left hτ.2, h.move_move _ ht _ hb _ hw hτ]

theorem glueBands_of_le (hτc : Continuous τ)
    (hm : ∀ n : ℕ, IsLevelMove q τ V (Icc (a + n) (a + ((n : ℝ) + 1))) (m n)) {n k : ℕ}
    (hnk : n ≤ k)
    {t : ℝ} {w : W} (hw : q w ∈ V) (ht : t ∈ Icc a (a + ((n : ℝ) + 1)))
    (hτ : τ w ∈ Icc a (a + ((n : ℝ) + 1))) :
    glueBands τ a m k t w = glueBands τ a m n t w := by
  induction k, hnk using Nat.le_induction with
  | base => rfl
  | succ k hnk ih =>
    have hsub : Icc a (a + ((n : ℝ) + 1)) ⊆ Icc a (a + ((k : ℝ) + 1)) :=
      Icc_subset_Icc le_rfl (by
        have : (n : ℝ) ≤ k := by exact_mod_cast hnk
        linarith)
    rw [glueBands_succ hτc hm k hw (hsub ht) (hsub hτ), ih]

theorem mem_Icc_ceil {x : ℝ} (hx : a ≤ x) {y : ℝ} (hxy : x ≤ y) :
    x ∈ Icc a (a + ((⌈y - a⌉₊ : ℕ) + 1 : ℝ)) :=
  ⟨hx, by linarith [Nat.le_ceil (y - a)]⟩

/-- **Product structure over `[a, ∞)`.** Equivariant product structures over the bands
`[a + n, a + n + 1]` glue to one over `[a, ∞)`. -/
theorem exists_isLevelMove_Ici {G : Type*} [SMul G W] (hτc : Continuous τ)
    (hqG : ∀ (g : G) w, q (g • w) = q w) (hτG : ∀ (g : G) w, τ (g • w) = τ w)
    (hm : ∀ n : ℕ, IsLevelMove q τ V (Icc (a + n) (a + ((n : ℝ) + 1))) (m n))
    (hmG : ∀ n : ℕ, LevelMoveCommutes G q τ V (Icc (a + n) (a + ((n : ℝ) + 1))) (m n)) :
    ∃ M : ℝ → W → W, IsLevelMove q τ V (Ici a) M ∧ LevelMoveCommutes G q τ V (Ici a) M := by
  set N : ℝ → W → ℕ := fun t w => ⌈max t (τ w) - a⌉₊
  set M : ℝ → W → W := fun t w => glueBands τ a m (N t w) t w
  have hM : ∀ (n : ℕ) {t : ℝ} {w : W}, q w ∈ V → t ∈ Icc a (a + ((n : ℝ) + 1)) →
      τ w ∈ Icc a (a + ((n : ℝ) + 1)) → M t w = glueBands τ a m n t w := by
    intro n t w hw ht hτ
    have hN : ∀ x, a ≤ x → x ≤ max t (τ w) → x ∈ Icc a (a + ((N t w : ℝ) + 1)) :=
      fun x hx hxy => mem_Icc_ceil hx hxy
    change glueBands τ a m (N t w) t w = _
    rw [← glueBands_of_le hτc hm (le_max_left (N t w) n) hw (hN t ht.1 (le_max_left _ _))
      (hN _ hτ.1 (le_max_right _ _)), glueBands_of_le hτc hm (le_max_right (N t w) n) hw ht hτ]
  -- a band containing finitely many levels
  have hband : ∀ x y : ℝ, a ≤ x → a ≤ y → ∃ n : ℕ, x ∈ Icc a (a + ((n : ℝ) + 1)) ∧
      y ∈ Icc a (a + ((n : ℝ) + 1)) :=
    fun x y hx hy => ⟨_, mem_Icc_ceil hx (le_max_left x y), mem_Icc_ceil hy (le_max_right x y)⟩
  refine ⟨M, ⟨?_, fun t ht w hw hτ => ?_, fun t ht w hw hτ => ?_, fun t ht s hs w hw hτ => ?_,
    fun w hw hτ => ?_⟩, fun g t ht w hw hτ => ?_⟩
  · refine continuousOn_of_locally_continuousOn fun p hp => ?_
    obtain ⟨n, hn1, hn2⟩ := hband p.1 (τ p.2) hp.1 hp.2.2
    refine ⟨{p' : ℝ × W | p'.1 < a + ((n : ℝ) + 1 + 1) ∧ τ p'.2 < a + ((n : ℝ) + 1 + 1)},
      (isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt (hτc.comp continuous_snd) continuous_const),
      ⟨by linarith [hn1.2], by linarith [hn2.2]⟩, ?_⟩
    have hsub : ∀ p' ∈ Ici a ×ˢ {w | q w ∈ V ∧ τ w ∈ Ici a} ∩
        {p' : ℝ × W | p'.1 < a + ((n : ℝ) + 1 + 1) ∧ τ p'.2 < a + ((n : ℝ) + 1 + 1)},
        p'.1 ∈ Icc a (a + (((n + 1 : ℕ) : ℝ) + 1)) ∧ q p'.2 ∈ V ∧
          τ p'.2 ∈ Icc a (a + (((n + 1 : ℕ) : ℝ) + 1)) := by
      rintro p' ⟨⟨h1, h2, h3⟩, h4, h5⟩
      push_cast
      exact ⟨⟨h1, by linarith⟩, h2, h3, by linarith⟩
    refine ((isLevelMove_glueBands hτc hm (n + 1)).continuousOn.mono fun p' hp' =>
      ⟨(hsub p' hp').1, (hsub p' hp').2⟩).congr fun p' hp' => ?_
    exact hM (n + 1) (hsub p' hp').2.1 (hsub p' hp').1 (hsub p' hp').2.2
  · obtain ⟨n, hn1, hn2⟩ := hband t (τ w) ht hτ
    rw [hM n hw hn1 hn2]
    exact (isLevelMove_glueBands hτc hm n).base_eq t hn1 w hw hn2
  · obtain ⟨n, hn1, hn2⟩ := hband t (τ w) ht hτ
    rw [hM n hw hn1 hn2]
    exact (isLevelMove_glueBands hτc hm n).level_eq t hn1 w hw hn2
  · obtain ⟨n, hn1, hn2⟩ := hband (max t s) (τ w) (ht.trans (le_max_left _ _)) hτ
    have hnt : t ∈ Icc a (a + ((n : ℝ) + 1)) := ⟨ht, (le_max_left t s).trans hn1.2⟩
    have hns : s ∈ Icc a (a + ((n : ℝ) + 1)) := ⟨hs, (le_max_right t s).trans hn1.2⟩
    have h := isLevelMove_glueBands hτc hm n
    rw [hM n hw hns hn2]
    rw [hM n (by rw [h.base_eq s hns w hw hn2]; exact hw) hnt
      (by rw [h.level_eq s hns w hw hn2]; exact hns), h.move_move t hnt s hns w hw hn2,
      hM n hw hnt hn2]
  · obtain ⟨n, hn1, -⟩ := hband (τ w) (τ w) hτ hτ
    rw [hM n hw hn1 hn1]
    exact (isLevelMove_glueBands hτc hm n).move_self w hw hn1
  · obtain ⟨n, hn1, hn2⟩ := hband t (τ w) ht hτ
    rw [hM n (by rwa [hqG]) hn1 (by rwa [hτG]), hM n hw hn1 hn2]
    exact levelMoveCommutes_glueBands hτc hτG hm hmG n g t hn1 w hw hn2

end Ici

/-! ### Two `G`-spaces agreeing below level `1` and products above it -/

section Assembly

variable {G Z X Y₁ Y₂ : Type*} [Group G] [TopologicalSpace Z] [TopologicalSpace X]
  [MulAction G Z] [MulAction G X] {q₁ : Z → Y₁} {τ₁ : Z → ℝ} {q₂ : X → Y₂} {τ₂ : X → ℝ}
  {M₁ : ℝ → Z → Z} {M₂ : ℝ → X → X}

/-- **Equivalence from product structures above level `1`.** Let `ι : Z → X` be an equivariant
open embedding of `G`-spaces with invariant level functions `τ₁`, `τ₂`, such that `ι` keeps the
level of the points of level at most `1` (in `Z` or in `X`) and every point of `X` of level at
most `1` is in the image of `ι`. If the parts of level at least `1` of `Z` and `X` have
equivariant product structures `M₁`, `M₂` over `[1, ∞)`, then `Z` and `X` are equivalent by an
equivalence equal to `ι` on the points of level at most `1`: above level `1` it moves a point of
`Z` down to level `1` along `M₁`, then up to its level along `M₂`. -/
theorem exists_equivariantHomeomorph_of_isLevelMove [Nonempty Z] (hτ₁ : Continuous τ₁)
    (hτ₂ : Continuous τ₂) (hτ₁G : ∀ (g : G) z, τ₁ (g • z) = τ₁ z)
    (hM₁ : IsLevelMove q₁ τ₁ univ (Ici 1) M₁)
    (hM₁G : LevelMoveCommutes G q₁ τ₁ univ (Ici 1) M₁) (hM₂ : IsLevelMove q₂ τ₂ univ (Ici 1) M₂)
    (hM₂G : LevelMoveCommutes G q₂ τ₂ univ (Ici 1) M₂) {ι : Z → X} (hι : IsOpenEmbedding ι)
    (hιG : ∀ (g : G) z, ι (g • z) = g • ι z)
    (hlev : ∀ z, τ₁ z ≤ 1 ∨ τ₂ (ι z) ≤ 1 → τ₂ (ι z) = τ₁ z)
    (hrange : ∀ x, τ₂ x ≤ 1 → x ∈ range ι) :
    ∃ Φ : EquivariantHomeomorph G Z X, ∀ z, τ₁ z ≤ 1 → Φ z = ι z := by
  set e := hι.toOpenPartialHomeomorph ι
  have he : ∀ z, e.symm (ι z) = z := fun z => hι.toOpenPartialHomeomorph_left_inv ι
  have he' : ∀ x ∈ range ι, ι (e.symm x) = x := fun x hx =>
    hι.toOpenPartialHomeomorph_right_inv ι hx
  have hec : ContinuousOn e.symm (range ι) := by
    have := e.continuousOn_symm
    rwa [IsOpenEmbedding.toOpenPartialHomeomorph_target] at this
  have h1 : (1 : ℝ) ∈ Ici (1 : ℝ) := le_rfl
  -- the points of level `1` over which the moves pass
  have hA : ∀ z, 1 ≤ τ₁ z → τ₁ (M₁ 1 z) = 1 ∧ τ₂ (ι (M₁ 1 z)) = 1 := fun z hz => by
    have h := hM₁.level_eq 1 h1 z trivial hz
    exact ⟨h, (hlev _ (Or.inl h.le)).trans h⟩
  have hB : ∀ x, 1 ≤ τ₂ x → ι (e.symm (M₂ 1 x)) = M₂ 1 x ∧ τ₁ (e.symm (M₂ 1 x)) = 1 :=
    fun x hx => by
      have h := hM₂.level_eq 1 h1 x trivial hx
      have hr := he' _ (hrange _ h.le)
      refine ⟨hr, ?_⟩
      rw [← hlev _ (Or.inr (by rw [hr, h])), hr, h]
  set Φ : Z → X := fun z => if τ₁ z ≤ 1 then ι z else M₂ (τ₁ z) (ι (M₁ 1 z))
  set Ψ : X → Z := fun x => if τ₂ x ≤ 1 then e.symm x else M₁ (τ₂ x) (e.symm (M₂ 1 x))
  have hΦ₁ : ∀ z, τ₁ z ≤ 1 → Φ z = ι z := fun z hz => ite_eq_left hz
  have hΦ₂ : ∀ z, ¬τ₁ z ≤ 1 → Φ z = M₂ (τ₁ z) (ι (M₁ 1 z)) := fun z hz => ite_eq_right hz
  have hΨ₁ : ∀ x, τ₂ x ≤ 1 → Ψ x = e.symm x := fun x hx => ite_eq_left hx
  have hΨ₂ : ∀ x, ¬τ₂ x ≤ 1 → Ψ x = M₁ (τ₂ x) (e.symm (M₂ 1 x)) := fun x hx => ite_eq_right hx
  have hleft : LeftInverse Ψ Φ := fun z => by
    by_cases hz : τ₁ z ≤ 1
    · rw [hΦ₁ z hz, hΨ₁ _ ((hlev z (Or.inl hz)).trans_le hz), he]
    · have hz' : 1 ≤ τ₁ z := (not_le.1 hz).le
      obtain ⟨hA₁, hA₂⟩ := hA z hz'
      have hlx := hM₂.level_eq _ hz' _ trivial (hA₂.symm ▸ h1 : τ₂ (ι (M₁ 1 z)) ∈ Ici 1)
      rw [hΦ₂ z hz, hΨ₂ _ (by rw [hlx]; exact hz), hlx,
        hM₂.move_move _ h1 _ hz' _ trivial (hA₂.symm ▸ h1 : τ₂ (ι (M₁ 1 z)) ∈ Ici 1),
        hM₂.move_eq_self trivial (hA₂.symm ▸ h1) hA₂, he,
        hM₁.move_move _ hz' _ h1 _ trivial hz', hM₁.move_eq_self trivial hz' rfl]
  have hright : RightInverse Ψ Φ := fun x => by
    by_cases hx : τ₂ x ≤ 1
    · have hr := he' x (hrange x hx)
      have hl : τ₁ (e.symm x) ≤ 1 := by
        rw [← hlev _ (Or.inr (by rw [hr]; exact hx)), hr]
        exact hx
      rw [hΨ₁ x hx, hΦ₁ _ hl, hr]
    · have hx' : 1 ≤ τ₂ x := (not_le.1 hx).le
      obtain ⟨hB₁, hB₂⟩ := hB x hx'
      have hly := hM₁.level_eq _ hx' _ trivial (hB₂.symm ▸ h1 : τ₁ (e.symm (M₂ 1 x)) ∈ Ici 1)
      rw [hΨ₂ x hx, hΦ₂ _ (by rw [hly]; exact hx), hly,
        hM₁.move_move _ h1 _ hx' _ trivial (hB₂.symm ▸ h1 : τ₁ (e.symm (M₂ 1 x)) ∈ Ici 1),
        hM₁.move_eq_self trivial (hB₂.symm ▸ h1) hB₂, hB₁,
        hM₂.move_move _ hx' _ h1 _ trivial hx', hM₂.move_eq_self trivial hx' rfl]
  have hΦc : Continuous Φ := by
    refine continuousOn_univ.1 (continuousOn_if_le hτ₁ hι.continuous.continuousOn ?_ ?_)
    · have hc₁ : ContinuousOn (fun z => M₁ 1 z) (univ ∩ {z | 1 ≤ τ₁ z}) :=
        hM₁.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun z hz =>
          ⟨h1, trivial, hz.2⟩
      exact hM₂.continuousOn.comp (hτ₁.continuousOn.prodMk (hι.continuous.comp_continuousOn hc₁))
        fun z hz => ⟨hz.2, trivial, (hA z hz.2).2.symm ▸ h1⟩
    · intro z _ hz
      have h2 := hlev z (Or.inl hz.le)
      rw [hM₁.move_eq_self trivial hz.ge hz, hM₂.move_eq_self trivial (h2.trans hz).ge h2]
  have hΨc : Continuous Ψ := by
    refine continuousOn_univ.1 (continuousOn_if_le hτ₂ (hec.mono fun x hx => hrange x hx.2) ?_ ?_)
    · have hc₂ : ContinuousOn (fun x => e.symm (M₂ 1 x)) (univ ∩ {x | 1 ≤ τ₂ x}) :=
        hec.comp (hM₂.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun x hx =>
          ⟨h1, trivial, hx.2⟩) fun x hx =>
            hrange _ (hM₂.level_eq 1 h1 x trivial hx.2).le
      exact hM₁.continuousOn.comp (hτ₂.continuousOn.prodMk hc₂)
        fun x hx => ⟨hx.2, trivial, (hB x hx.2).2.symm ▸ h1⟩
    · intro x _ hx
      have hr := he' x (hrange x hx.le)
      have h2 : τ₁ (e.symm x) = τ₂ x := by
        rw [← hlev _ (Or.inr (by rw [hr]; exact hx.le)), hr]
      rw [hM₂.move_eq_self trivial hx.ge hx, hM₁.move_eq_self trivial (h2.trans hx).ge h2]
  refine ⟨⟨⟨⟨Φ, Ψ, hleft, hright⟩, hΦc, hΨc⟩, fun g z => ?_⟩, hΦ₁⟩
  change Φ (g • z) = g • Φ z
  by_cases hz : τ₁ z ≤ 1
  · rw [hΦ₁ _ (by rwa [hτ₁G]), hΦ₁ z hz, hιG]
  · have hz' : 1 ≤ τ₁ z := (not_le.1 hz).le
    rw [hΦ₂ _ (by rwa [hτ₁G]), hΦ₂ z hz, hτ₁G, hM₁G g 1 h1 z trivial hz', hιG,
      hM₂G g _ hz' _ trivial ((hA z hz').2.symm ▸ h1)]

end Assembly

/-- **Product structure above level `1`.** A `G`-space with a conical structure over a Hausdorff
hereditarily paracompact base `D` (`G` a compact Lie group) has an equivariant product structure
over the part `D × [1, ∞)` of the cone, moving along the rays. -/
theorem exists_isLevelMove_Ici_of_isConicalCollapse {G Y D : Type*} [Group G]
    [TopologicalSpace G] [CompactSpace G] [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] [T2Space Y] [TopologicalSpace D] [T2Space D] [Nonempty D]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hD : HereditarilyParacompact D)
    {AY : Set Y} {tD : D → OrbitType G} {cY : orbitRel.Quotient G Y → OpenCone D}
    (hcY : IsConicalCollapse G AY tD cY) :
    ∃ M : ℝ → Y → Y, IsLevelMove (coneRay cY) (coneLevel cY) univ (Ici 1) M ∧
      LevelMoveCommutes G (coneRay cY) (coneLevel cY) univ (Ici 1) M := by
  have hm := fun n : ℕ => exists_isLevelMove_Icc_of_isConicalCollapse hG hD hcY
    (a := 1 + n) (b := 1 + ((n : ℝ) + 1)) (by positivity) (by linarith)
  choose m hm hmG using hm
  exact exists_isLevelMove_Ici (continuous_coneLevel hcY.continuous) (coneRay_smul cY)
    (coneLevel_smul cY) hm hmG

/-! ### Theorem II.8.3 -/

section Main

open OpenCone

variable {G X Z B D : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] [T2Space Z]
  [TopologicalSpace B] [TopologicalSpace D]

omit [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X] [ContinuousSMul G X] [T2Space X]
  [TopologicalSpace Z] [ContinuousSMul G Z] [T2Space Z] in
/-- An injective equivariant map keeps orbit types. -/
theorem orbitTypeOf_apply_of_injective {ι : Z → X} (hinj : Injective ι)
    (hιG : ∀ (g : G) z, ι (g • z) = g • ι z) (z : Z) : orbitTypeOf G (ι z) = orbitTypeOf G z := by
  rw [orbitTypeOf, orbitTypeOf]
  congr 1
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hιG]
  exact hinj.eq_iff

/-- **Theorem II.8.3** (Bredon, *Introduction to Compact Transformation Groups*, p. 103), for an
equivariant open embedding `ι : Z → X` in place of the inclusion of an invariant open set
`U ⊆ X`. Let `G` be a compact Lie group, `X` and `Z` `G`-spaces, `A ⊆ X` with `A ⊆ ι(Z)`, and
let the orbit structures of `(X/A)/G` and of `(Z/ι⁻¹(A))/G` be conical with vertex `{A}*`, with a
paracompact Hausdorff base `B` and a Hausdorff hereditarily paracompact base `D`
(`IsConicalCollapse`). Then `Z` and `X` are equivalent by an equivariant homeomorphism equal to
`ι` on an open neighborhood of `ι⁻¹(A)`. -/
theorem exists_equivariantHomeomorph_of_isConicalCollapse
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [ParacompactSpace B] [T2Space B]
    [T2Space D] (hD : HereditarilyParacompact D) {A : Set X} {tB : B → OrbitType G}
    {c : orbitRel.Quotient G X → OpenCone B} (hc : IsConicalCollapse G A tB c) {ι : Z → X}
    (hι : IsOpenEmbedding ι) (hιG : ∀ (g : G) z, ι (g • z) = g • ι z) (hAι : A ⊆ range ι)
    {tD : D → OrbitType G} {cZ : orbitRel.Quotient G Z → OpenCone D}
    (hcZ : IsConicalCollapse G (ι ⁻¹' A) tD cZ) :
    ∃ Φ : EquivariantHomeomorph G Z X, ∃ V : Set Z, IsOpen V ∧ ι ⁻¹' A ⊆ V ∧
      ∀ z ∈ V, Φ z = ι z := by
  have := hG.isTopologicalGroup
  -- the radius `0` part of `X` is `A`, that of `Z` is `ι⁻¹(A)`
  have hzero : ∀ z, radius (c (Quotient.mk _ (ι z))) = 0 ↔ radius (cZ (Quotient.mk _ z)) = 0 :=
    fun z => by rw [hc.radius_eq_zero_iff, hcZ.radius_eq_zero_iff, mem_preimage]
  rcases isEmpty_or_nonempty Z with hZ | hZ
  · -- `Z` is empty, hence so is `X`
    have : IsEmpty X := by
      refine ⟨fun x => ?_⟩
      have hx : x ∉ A := fun hx => by
        obtain ⟨z, -⟩ := hAι hx
        exact isEmptyElim z
      obtain ⟨b, s, hbs⟩ := exists_eq_mk (c (Quotient.mk _ x))
      obtain ⟨q, hq⟩ := hc.surjective (mk b 0)
      induction q using Quotient.inductionOn with
      | h x' =>
      have := (hc.radius_eq_zero_iff x').1 (by rw [hq, radius_mk])
      obtain ⟨z, -⟩ := hAι this
      exact isEmptyElim z
    exact ⟨⟨Homeomorph.empty, fun _ z => isEmptyElim z⟩, univ, isOpen_univ, subset_univ _,
      fun z => isEmptyElim z⟩
  obtain ⟨z₀⟩ := id hZ
  obtain ⟨d₀, -, -⟩ := exists_eq_mk (cZ (Quotient.mk _ z₀))
  have : Nonempty D := ⟨d₀⟩
  have : ParacompactSpace D := hD.paracompactSpace
  -- the open embedding `C°D → C°B` induced by `ι`
  set ιq := orbitSpaceMap ι hιG
  have hιorb : ∀ z z', Quotient.mk (orbitRel G X) (ι z) = Quotient.mk _ (ι z') →
      Quotient.mk (orbitRel G Z) z = Quotient.mk _ z' := fun z z' h => by
    obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact h))
    rw [← hιG] at hg
    rw [← hι.injective hg]
    exact quotient_mk_orbitRel_smul g z'
  set ι' : OpenCone D → OpenCone B := fun y => c (ιq (surjInv hcZ.surjective y))
  have hι' : ∀ z, ι' (cZ (Quotient.mk _ z)) = c (Quotient.mk _ (ι z)) := fun z => by
    obtain ⟨z', hz'⟩ := Quotient.mk_surjective (surjInv hcZ.surjective (cZ (Quotient.mk _ z)))
    have h := surjInv_eq hcZ.surjective (cZ (Quotient.mk _ z))
    change c (ιq _) = _
    rw [← hz'] at h ⊢
    change c (Quotient.mk _ (ι z')) = _
    by_cases h0 : radius (cZ (Quotient.mk _ z)) = 0
    · exact OpenCone.eq_of_radius_eq_zero ((hzero z').2 (by rw [h, h0])) ((hzero z).2 h0)
    · change c (ιq (Quotient.mk _ z')) = c (ιq (Quotient.mk _ z))
      rw [hcZ.injective _ _ h (by rwa [h])]
  have hι'c : Continuous ι' := by
    refine hcZ.isQuotientMap.continuous_iff.2 ?_
    have : ι' ∘ cZ = c ∘ ιq := funext fun q => Quotient.inductionOn q hι'
    rw [this]
    exact hc.continuous.comp (continuous_orbitSpaceMap hι.continuous hιG)
  have hι'inj : Injective ι' := fun y y' hyy' => by
    obtain ⟨q, rfl⟩ := hcZ.surjective y
    obtain ⟨q', rfl⟩ := hcZ.surjective y'
    induction q using Quotient.inductionOn with
    | h z =>
    induction q' using Quotient.inductionOn with
    | h z' =>
    rw [hι', hι'] at hyy'
    by_cases h0 : radius (c (Quotient.mk _ (ι z))) = 0
    · exact OpenCone.eq_of_radius_eq_zero ((hzero z).1 h0) ((hzero z').1 (by rwa [← hyy']))
    · rw [hιorb _ _ (hc.injective _ _ hyy' h0)]
  have hι'open : IsOpenMap ι' := fun V hV => by
    have hq : IsQuotientMap (Quotient.mk (orbitRel G X)) := isQuotientMap_quotient_mk'
    rw [← hc.isQuotientMap.isOpen_preimage, ← hq.isOpen_preimage]
    have : Quotient.mk (orbitRel G X) ⁻¹' (c ⁻¹' (ι' '' V)) =
        ι '' {z | cZ (Quotient.mk _ z) ∈ V} := by
      ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        obtain ⟨q, rfl⟩ := hcZ.surjective y
        induction q using Quotient.inductionOn with
        | h z =>
        rw [hι'] at hxy
        by_cases h0 : radius (c (Quotient.mk _ x)) = 0
        · obtain ⟨z', rfl⟩ := hAι ((hc.radius_eq_zero_iff x).1 h0)
          refine ⟨z', ?_, rfl⟩
          rw [mem_ofPred_eq, OpenCone.eq_of_radius_eq_zero ((hzero z').1 h0)
            ((hzero z).1 (by rwa [hxy]))]
          exact hy
        · obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1
            (Quotient.exact (hc.injective _ _ hxy.symm h0)))
          refine ⟨g • z, ?_, by rw [hιG, hg]⟩
          rw [mem_ofPred_eq, quotient_mk_orbitRel_smul]
          exact hy
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, hz, hι' z⟩
    rw [this]
    exact hι.isOpenMap _ (hV.preimage (hcZ.continuous.comp continuous_quotient_mk'))
  have hι'emb : IsOpenEmbedding ι' :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hι'c hι'inj hι'open
  have hι'lab : ∀ y, label tB (ι' y) = label tD y := fun y => by
    obtain ⟨q, rfl⟩ := hcZ.surjective y
    induction q using Quotient.inductionOn with
    | h z =>
    rw [hι']
    by_cases hz : z ∈ ι ⁻¹' A
    · rw [(label_eq_none_iff _ _).2 ((hc.radius_eq_zero_iff _).2 hz),
        (label_eq_none_iff _ _).2 ((hcZ.radius_eq_zero_iff _).2 hz)]
    · rw [hc.label_eq _ hz, hcZ.label_eq _ hz, orbitTypeOf_apply_of_injective hι.injective hιG]
  -- Theorem II.8.2 for the cones, and a reparametrization
  obtain ⟨g, hgl, V, hV, hV0, hVeq⟩ := exists_homeomorph_eqOn_of_isOpenEmbedding hι'emb hι'lab
  obtain ⟨α, hα, hαV⟩ := exists_atMost_subset hV hV0
  set α' : C(D, ℝ) := ⟨fun d => α d + 1, α.continuous.add continuous_const⟩
  set R := plData α (.const D 1) α' (.const D 2) hα (fun d => lt_add_one (α d))
    (fun _ => one_pos) (fun _ => one_lt_two)
  have hR : ∀ y, radius (R.map y) ≤ 1 → y ∈ V := fun y hy => by
    refine hαV ?_
    obtain ⟨d, s, rfl⟩ := exists_eq_mk y
    rw [mk_mem_atMost fun d => (hα d).le]
    have hfw : R.fwd d (α d) = 1 := plData_fwd_left d
    have h1 : R.fwd d s ≤ R.fwd d (α d) := by
      rw [hfw, ← RadialData.coe_radius_map_mk]
      exact_mod_cast hy
    exact (R.fwd_le_fwd_iff d s.2 (hα d).le).1 h1
  have hgl' : ∀ y, label tD (R.toHomeomorph (g.symm y)) = label tB y := fun y => by
    change label tD (R.map _) = _
    rw [RadialData.label_map, ← hgl, g.apply_symm_apply]
  have hc₁ := hcZ.comp_homeomorph R.toHomeomorph (fun y => R.label_map tD y)
  have hc₂ := hc.comp_homeomorph (g.symm.trans R.toHomeomorph) hgl'
  set c₁ := R.toHomeomorph ∘ cZ
  set c₂ := (g.symm.trans R.toHomeomorph) ∘ c
  -- the two conical coordinates agree on the points of level at most `1`
  have hagree : ∀ z, coneLevel c₁ z ≤ 1 ∨ coneLevel c₂ (ι z) ≤ 1 →
      c₂ (Quotient.mk _ (ι z)) = c₁ (Quotient.mk _ z) := by
    intro z hz
    change R.map (g.symm (c (Quotient.mk _ (ι z)))) = R.map (cZ (Quotient.mk _ z))
    congr 1
    rcases hz with hz | hz
    · have hmem := hR _ (show radius (R.map (cZ (Quotient.mk _ z))) ≤ 1 by exact_mod_cast hz)
      rw [Homeomorph.symm_apply_eq, hVeq hmem, hι']
    · have hmem := hR _ (show radius (R.map (g.symm (c (Quotient.mk _ (ι z))))) ≤ 1 by
        exact_mod_cast hz)
      apply hι'inj
      rw [← hVeq hmem, g.apply_symm_apply, hι']
  have hrange : ∀ x, coneLevel c₂ x ≤ 1 → x ∈ range ι := by
    intro x hx
    have hmem := hR _ (show radius (R.map (g.symm (c (Quotient.mk _ x)))) ≤ 1 by
      exact_mod_cast hx)
    have h := hVeq hmem
    rw [g.apply_symm_apply] at h
    obtain ⟨q, hq⟩ := hcZ.surjective (g.symm (c (Quotient.mk _ x)))
    induction q using Quotient.inductionOn with
    | h z =>
    rw [← hq, hι'] at h
    by_cases h0 : radius (c (Quotient.mk _ x)) = 0
    · exact hAι ((hc.radius_eq_zero_iff x).1 h0)
    · obtain ⟨k, hk⟩ := mem_orbit_iff.1 (orbitRel_apply.1
        (Quotient.exact (hc.injective _ _ h h0)))
      exact ⟨k • z, by rw [hιG, hk]⟩
  -- product structures above level `1`
  obtain ⟨M₁, hM₁, hM₁G⟩ := exists_isLevelMove_Ici_of_isConicalCollapse hG hD hc₁
  obtain ⟨M₂, hM₂, hM₂G⟩ := exists_isLevelMove_Ici_of_isConicalCollapse hG hD hc₂
  obtain ⟨Φ, hΦ⟩ := exists_equivariantHomeomorph_of_isLevelMove
    (continuous_coneLevel hc₁.continuous) (continuous_coneLevel hc₂.continuous)
    (coneLevel_smul c₁) hM₁ hM₁G hM₂ hM₂G hι hιG
    (fun z hz => by rw [coneLevel, coneLevel, hagree z hz]) hrange
  refine ⟨Φ, {z | coneLevel c₁ z < 1}, isOpen_lt (continuous_coneLevel hc₁.continuous)
    continuous_const, fun z hz => ?_, fun z hz => hΦ z (le_of_lt hz)⟩
  change coneLevel c₁ z < 1
  rw [coneLevel, (hc₁.radius_eq_zero_iff z).2 hz]
  exact zero_lt_one

end Main

end TopComb
