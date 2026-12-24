module

public import TopComb.BurnsideRingLie.Restriction.MappingConeInvariants
public import TopComb.AdditiveInvariant.GComplex.Cone
public import TopComb.GCW.BorelCofibration
public import TopComb.TransformationGroups.OrbitTypeSets

/-!
# Orbit type parts of pointed `G`-spaces

T. tom Dieck, *Transformation Groups*, IV(1.34), Exercise 8. Let `U` be an upper set of orbit types:
with `(H)` it contains `(K)` for `H ≤ K`. For a pointed `G`-space `X` let `X_U ⊆ X` be the subspace
of the base point and of the points of a type in `U` (`PointedGSpace.part U X`), and `X/X_U` the
quotient (`PointedGSpace.cut U X`). Both are functors which preserve homotopies and mapping cones
(`PointedGSpace.partConeIso`, `PointedGSpace.cutConeIso`). For a `G`-complex `X` the maps
`X_U → X → X/X_U` form a cofibration sequence (`PointedGSpace.isCofibrationSequence_part`).

The functor `ρ_H(X) = GX^H/GX^{>H}` is `PointedGSpace.orbitPart (H)`: the space `GX^H` consists of
the points of a type `≥ (H)`, and `GX^{>H}` of those of a type `> (H)`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval

universe u v

namespace TopComb

namespace PointedGSpace

variable {G : Type v} [Group G] {X Y Z : PointedGSpace.{u} G}

/-! ### The parts -/

/-- An equivariant map does not decrease orbit types. -/
theorem orbitTypeOf_le_map (f : X ⟶ Y) (x : X) :
    orbitTypeOf G x ≤ orbitTypeOf G ((map f).1 x) :=
  orbitType_mk_le_mk_iff.2 ⟨1, by
    rintro _ ⟨g, hg, rfl⟩
    have h : g • (map f).1 x = (map f).1 x :=
      ((map f).1.map_smul g x).symm.trans (congrArg (map f).1 hg)
    simpa using h⟩

/-- The set of the base point and of the points of a type in `U`. -/
def partSet (U : UpperSet (OrbitType G)) (X : PointedGSpace.{u} G) : SubMulAction G X where
  carrier := {x | x = X.pt ∨ orbitTypeOf G x ∈ U}
  smul_mem' g x h := h.imp (fun h => (congrArg (g • ·) h).trans (X.smul_pt g))
    fun h => (orbitTypeOf_smul G g x).symm ▸ h

variable (U : UpperSet (OrbitType G))

theorem map_mem_partSet (f : X ⟶ Y) {x : X} (hx : x ∈ partSet U X) :
    (map f).1 x ∈ partSet U Y :=
  hx.imp (fun h => (congrArg (map f).1 h).trans (map f).2) (U.upper (orbitTypeOf_le_map f x))

/-- **The part `X_U` of `X`**: the base point and the points of a type in `U`. -/
def part (X : PointedGSpace.{u} G) : PointedGSpace.{u} G :=
  ⟨partSet U X, ⟨X.pt, .inl rfl⟩, fun g => Subtype.ext (X.smul_pt g)⟩

/-- The inclusion `X_U → X`. -/
def partIncl (X : PointedGSpace.{u} G) : part U X ⟶ X :=
  ⟨⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ => rfl⟩, rfl⟩

/-- The functor `X ↦ X_U`. -/
def partFunctor : PointedGSpace.{u} G ⥤ PointedGSpace.{u} G where
  obj := part U
  map f := ⟨⟨⟨fun x => ⟨(map f).1 x.1, map_mem_partSet U f x.2⟩,
    ((map f).1.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    fun g x => Subtype.ext ((map f).1.map_smul g x.1)⟩, Subtype.ext (map f).2⟩

theorem Homotopic.part {f f' : X ⟶ Y} (h : Homotopic f f') :
    Homotopic ((partFunctor U).map f) ((partFunctor U).map f') := by
  obtain ⟨K, hK⟩ := h
  have hs : ∀ t, ∃ k : X ⟶ Y, ∀ x, (map k).1 x = K (t, x) := fun t =>
    ⟨⟨⟨⟨fun x => K (t, x), K.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun g x => K.map_smul t g x⟩, hK t⟩, fun _ => rfl⟩
  refine homotopic_mk (X := PointedGSpace.part U X) (Y := PointedGSpace.part U Y)
    (fun p => ⟨K (p.1, p.2.1), ?_⟩) ?_ (fun x => Subtype.ext (K.apply_zero x.1))
    (fun x => Subtype.ext (K.apply_one x.1)) (fun t g x => Subtype.ext (K.map_smul t g x.1))
    fun t => Subtype.ext (hK t)
  · obtain ⟨k, hk⟩ := hs p.1
    exact hk p.2.1 ▸ map_mem_partSet U k p.2.2
  · exact (K.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-! ### The quotients -/

/-- **The quotient `X/X_U`.** -/
def cut (X : PointedGSpace.{u} G) : PointedGSpace.{u} G :=
  ⟨Collapse (partSet U X), Collapse.pt _, fun _ => rfl⟩

/-- The quotient map `X → X/X_U`. -/
def cutMk (X : PointedGSpace.{u} G) : X ⟶ cut U X :=
  ⟨⟨⟨Collapse.mk _, Collapse.continuous_mk⟩, fun _ _ => rfl⟩, Collapse.mk_of_mem (.inl rfl)⟩

variable {U}

theorem cutMk_eq_pt {x : X} (hx : x ∈ partSet U X) : (map (cutMk U X)).1 x = (cut U X).pt :=
  Collapse.mk_of_mem hx

theorem cut_cases (z : cut U X) : (∃ x, (map (cutMk U X)).1 x = z) ∨ z = (cut U X).pt :=
  Collapse.mk_or_pt z

theorem cutMk_surjective (z : cut U X) : ∃ x, (map (cutMk U X)).1 x = z :=
  (cut_cases z).elim id fun h => ⟨X.pt, (map (cutMk U X)).2.trans h.symm⟩

theorem cut_hom_ext {f f' : cut U X ⟶ Y} (h : cutMk U X ≫ f = cutMk U X ≫ f') : f = f' :=
  hom_ext_apply fun z => by
    obtain ⟨x, rfl⟩ := cutMk_surjective z
    exact congrArg (fun k : X ⟶ Y => (map k).1 x) h

/-- The map `X/X_U → Y` of a map `X → Y` which is trivial on `X_U`. -/
def cutDesc (f : X ⟶ Y) (h : ∀ x ∈ partSet U X, (map f).1 x = Y.pt) : cut U X ⟶ Y :=
  ⟨Collapse.descendEquivariant (map f).1 Y.smul_pt h, rfl⟩

theorem cutMk_cutDesc (f : X ⟶ Y) (h : ∀ x ∈ partSet U X, (map f).1 x = Y.pt) :
    cutMk U X ≫ cutDesc f h = f := rfl

variable (U) in
/-- The functor `X ↦ X/X_U`. -/
def cutFunctor : PointedGSpace.{u} G ⥤ PointedGSpace.{u} G where
  obj := cut U
  map f := cutDesc (f ≫ cutMk U _) fun _ hx => cutMk_eq_pt (map_mem_partSet U f hx)
  map_id _ := cut_hom_ext rfl
  map_comp _ _ := cut_hom_ext rfl

/-- A homotopy of maps on `X` which is trivial on `X_U` gives a homotopy on `X/X_U`. -/
theorem homotopic_cut {f f' : cut U X ⟶ Y} (K : C(I × X, Y))
    (h0 : ∀ x, K (0, x) = (map f).1 ((map (cutMk U X)).1 x))
    (h1 : ∀ x, K (1, x) = (map f').1 ((map (cutMk U X)).1 x))
    (hG : ∀ t (g : G) x, K (t, g • x) = g • K (t, x))
    (hK : ∀ t, ∀ x ∈ partSet U X, K (t, x) = Y.pt) : Homotopic f f' := by
  obtain ⟨H, hH, hp⟩ := Collapse.exists_descend K Y.pt hK
  refine homotopic_mk (X := cut U X) H H.continuous (fun z => ?_) (fun z => ?_)
    (fun t g z => ?_) hp
  · obtain ⟨x, rfl⟩ := cutMk_surjective z
    exact (hH 0 x).trans (h0 x)
  · obtain ⟨x, rfl⟩ := cutMk_surjective z
    exact (hH 1 x).trans (h1 x)
  · obtain ⟨x, rfl⟩ := cutMk_surjective z
    exact (hH t (g • x)).trans ((hG t g x).trans (congrArg (g • ·) (hH t x).symm))

variable (U) in
theorem Homotopic.cut {f f' : X ⟶ Y} (h : Homotopic f f') :
    Homotopic ((cutFunctor U).map f) ((cutFunctor U).map f') := by
  obtain ⟨K, hK⟩ := h
  refine homotopic_cut (Y := PointedGSpace.cut U Y)
    ⟨fun p => (map (cutMk U Y)).1 (K p), (map (cutMk U Y)).1.continuous.comp K.continuous⟩
    (fun x => congrArg (map (cutMk U Y)).1 (K.apply_zero x))
    (fun x => congrArg (map (cutMk U Y)).1 (K.apply_one x))
    (fun t g x => congrArg (map (cutMk U Y)).1 (K.map_smul t g x)) fun t x hx => ?_
  let k : X ⟶ Y := ⟨⟨⟨fun x => K (t, x), K.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun g x => K.map_smul t g x⟩, hK t⟩
  exact cutMk_eq_pt (map_mem_partSet U k hx)

/-! ### Mapping cones -/

/-- An equivariant continuous closed bijection is an isomorphism. -/
def isoOfIsClosedMap (f : X ⟶ Y) (hf : Function.Bijective (map f).1)
    (hc : IsClosedMap (map f).1) : X ≅ Y :=
  let e : X ≃ₜ Y := (Equiv.ofBijective _ hf).toHomeomorphOfContinuousClosed
    (map f).1.continuous hc
  { hom := f
    inv := ⟨⟨⟨e.symm, e.symm.continuous⟩, fun g y => e.injective (by
      refine (e.apply_symm_apply _).trans (Eq.symm ?_)
      exact ((map f).1.map_smul g _).trans (congrArg (g • ·) (e.apply_symm_apply y)))⟩,
      e.injective ((e.apply_symm_apply _).trans (map f).2.symm)⟩
    hom_inv_id := hom_ext_apply e.symm_apply_apply
    inv_hom_id := hom_ext_apply e.apply_symm_apply }

theorem isClosedMap_of_val {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {S : Set B}
    {g : A → S} (h : IsClosedMap fun a => (g a).1) : IsClosedMap g := fun T hT => by
  have h' : g '' T = Subtype.val ⁻¹' ((fun a => (g a).1) '' T) := by
    rw [show (fun a => (g a).1) '' T = Subtype.val '' (g '' T) from (image_image _ _ _).symm]
    exact (Subtype.val_injective.preimage_image _).symm
  exact h' ▸ (h T hT).preimage continuous_subtype_val

/-- **Mapping cones of subspaces**: closed embeddings `i : X' → X` and `j : Y' → Y` with
`f i = j f'` induce an injective closed map `C(f') → C(f)`. The groups which act on the spaces may
be different. -/
theorem cone_isClosedEmbedding {G' : Type*} [Group G'] {X' Y' : PointedGSpace G'} (f' : X' ⟶ Y')
    (f : X ⟶ Y) {i : X' → X} {j : Y' → Y} (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j)
    (hip : i X'.pt = X.pt) {φ : cone f' → cone f}
    (h₁ : ∀ x t, φ (conePoint f' x t) = conePoint f (i x) t)
    (h₂ : ∀ y, φ ((map (coneIncl f')).1 y) = (map (coneIncl f)).1 (j y)) :
    Function.Injective φ ∧ IsClosedMap φ := by
  have hends : ∀ {x : X'} {t : I}, ¬(x = X'.pt ∨ t = 0 ∨ t = 1) →
      ¬(i x = X.pt ∨ t = 0 ∨ t = 1) :=
    fun h h' => h (h'.imp (fun h => hi.injective (h.trans hip.symm)) id)
  have hφ : Function.Injective φ := by
    intro z z' hz
    obtain ⟨y, rfl⟩ | ⟨x, t, h, rfl⟩ := cone_cases z <;>
      obtain ⟨y', rfl⟩ | ⟨x', t', h', rfl⟩ := cone_cases z'
    · rw [h₂, h₂] at hz
      exact congrArg _ (hj.injective (coneIncl_injective f hz))
    · rw [h₂, h₁] at hz
      exact (conePoint_ne_coneIncl f (hends h') _ hz.symm).elim
    · rw [h₂, h₁] at hz
      exact (conePoint_ne_coneIncl f (hends h) _ hz).elim
    · rw [h₁, h₁] at hz
      obtain ⟨h₃, rfl⟩ := conePoint_inj f (hends h) hz
      exact congrArg (conePoint _ · t) (hi.injective h₃)
  refine ⟨hφ, fun S hS => ?_⟩
  let P : Set Y := j '' {y | (map (coneIncl f')).1 y ∈ S}
  have hP : IsClosed P := hj.isClosedMap _ (hS.preimage (map (coneIncl f')).1.continuous)
  have hP' : ∀ y, (map (coneIncl f)).1 y ∈ φ '' S ↔ y ∈ P := by
    refine fun y => ⟨?_, ?_⟩
    · rintro ⟨s, hs, h⟩
      obtain ⟨y', rfl⟩ | ⟨x, t, hx, rfl⟩ := cone_cases s
      · exact ⟨y', hs, coneIncl_injective f ((h₂ y').symm.trans h)⟩
      · exact (conePoint_ne_coneIncl f (hends hx) _ ((h₁ x t).symm.trans h)).elim
    · rintro ⟨y', hs, rfl⟩
      exact ⟨_, hs, h₂ y'⟩
  let Q : Set (X × I) := (Prod.map i id) '' {p : X' × I | conePoint f' p.1 p.2 ∈ S}
  have hQ : IsClosed Q := (hi.prodMap .id).isClosedMap _ (hS.preimage (continuous_conePoint _))
  have hQ' : ∀ p : X × I, conePoint f p.1 p.2 ∈ φ '' S ↔
      p ∈ Q ∪ ({p | p.2 = 0 ∧ Y.pt ∈ P} ∪ {p | p.2 = 1 ∧ (map f).1 p.1 ∈ P}) := by
    rintro ⟨x, t⟩
    constructor
    · intro hp
      by_cases h0 : t = 0
      · refine .inr (.inl ⟨h0, (hP' _).1 ?_⟩)
        subst h0
        exact ((conePoint_zero f x).trans (map (coneIncl f)).2.symm) ▸ hp
      by_cases h1 : t = 1
      · refine .inr (.inr ⟨h1, (hP' _).1 ?_⟩)
        subst h1
        exact conePoint_one f x ▸ hp
      obtain ⟨s, hs, h⟩ := hp
      by_cases hx : x = X.pt
      · have : s = conePoint f' X'.pt t := hφ (h.trans ((h₁ _ _).trans
          (congrArg (conePoint f · t) (hip.trans hx.symm))).symm)
        exact .inl ⟨(X'.pt, t), (congrArg (· ∈ S) this).mp hs, Prod.ext (hip.trans hx.symm) rfl⟩
      · have hxt : ¬(x = X.pt ∨ t = 0 ∨ t = 1) := by tauto
        obtain ⟨y', rfl⟩ | ⟨x', t', hx', rfl⟩ := cone_cases s
        · exact (conePoint_ne_coneIncl f hxt _ (h.symm.trans (h₂ y'))).elim
        · obtain ⟨h₃, rfl⟩ := conePoint_inj f (hends hx') ((h₁ x' t').symm.trans h)
          exact .inl ⟨(x', t'), hs, Prod.ext h₃ rfl⟩
    · rintro (⟨⟨x', t'⟩, hs, h⟩ | ⟨h0, h⟩ | ⟨h1, h⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
        exact ⟨_, hs, h₁ x' t'⟩
      · obtain rfl : t = 0 := h0
        exact ((conePoint_zero f x).trans (map (coneIncl f)).2.symm) ▸ (hP' _).2 h
      · obtain rfl : t = 1 := h1
        exact conePoint_one f x ▸ (hP' _).2 h
  refine AdjunctionSpace.isClosed_iff.2 ⟨(congrArg IsClosed (Set.ext hQ')).mpr ?_,
    (congrArg IsClosed (Set.ext hP')).mpr hP⟩
  refine hQ.union (.union ?_ ?_)
  · exact (isClosed_eq continuous_snd continuous_const).inter isClosed_const
  · exact (isClosed_eq continuous_snd continuous_const).inter
      (hP.preimage ((map f).1.continuous.comp continuous_fst))

variable (U) in
/-- The map `C(f_U) → C(f)_U`. -/
def partConeHom (f : X ⟶ Y) : cone ((partFunctor U).map f) ⟶ part U (cone f) :=
  MappingCone.desc (part U X).smul_pt (map ((partFunctor U).map f))
    (fun x t => ⟨conePoint f x.1 t, map_mem_partSet U (conePointHom f t) x.2⟩)
    (fun y => ⟨(map (coneIncl f)).1 y.1, map_mem_partSet U (coneIncl f) y.2⟩)
    (fun x => Subtype.ext ((conePoint_zero f x.1).trans (map (coneIncl f)).2.symm))
    (fun t => Subtype.ext ((conePoint_pt f t).trans (map (coneIncl f)).2.symm))
    (fun x => Subtype.ext (conePoint_one f x.1))
    (((continuous_conePoint f).comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)).subtype_mk _)
    (((map (coneIncl f)).1.continuous.comp continuous_subtype_val).subtype_mk _)
    (fun _ _ _ => rfl) (fun _ _ => rfl) (Subtype.ext (map (coneIncl f)).2)

theorem orbitTypeOf_coneIncl (f : X ⟶ Y) (y : Y) :
    orbitTypeOf G ((map (coneIncl f)).1 y) = orbitTypeOf G y :=
  congrArg OrbitType.mk (Subgroup.ext fun g =>
    ⟨fun h => coneIncl_injective f (((map (coneIncl f)).1.map_smul g y).trans h),
      fun h => ((map (coneIncl f)).1.map_smul g y).symm.trans (congrArg (map (coneIncl f)).1 h)⟩)

theorem orbitTypeOf_conePoint (f : X ⟶ Y) {x : X} {t : I} (h : ¬(x = X.pt ∨ t = 0 ∨ t = 1)) :
    orbitTypeOf G (conePoint f x t) = orbitTypeOf G x :=
  congrArg OrbitType.mk (Subgroup.ext fun _ =>
    ⟨fun h' => (conePoint_inj f h h'.symm).1.symm, fun h' => congrArg (conePoint f · t) h'⟩)

theorem coneIncl_mem_partSet {f : X ⟶ Y} {y : Y} :
    (map (coneIncl f)).1 y ∈ partSet U (cone f) ↔ y ∈ partSet U Y :=
  ⟨Or.imp (fun h => coneIncl_injective f (h.trans (map (coneIncl f)).2.symm))
    fun h => orbitTypeOf_coneIncl f y ▸ h, map_mem_partSet U (coneIncl f)⟩

theorem conePoint_mem_partSet {f : X ⟶ Y} {x : X} {t : I} (h : ¬(x = X.pt ∨ t = 0 ∨ t = 1))
    (hx : conePoint f x t ∈ partSet U (cone f)) : x ∈ partSet U X :=
  hx.elim (fun h' => (conePoint_ne_coneIncl f h Y.pt (h'.trans (map (coneIncl f)).2.symm)).elim)
    fun h' => .inr (orbitTypeOf_conePoint f h ▸ h')

theorem partConeHom_conePoint (f : X ⟶ Y) (x : part U X) (t : I) :
    ((map (partConeHom U f)).1 (conePoint ((partFunctor U).map f) x t)).1 =
      conePoint f x.1 t := rfl

theorem partConeHom_coneIncl (f : X ⟶ Y) (y : part U Y) :
    ((map (partConeHom U f)).1 ((map (coneIncl ((partFunctor U).map f))).1 y)).1 =
      (map (coneIncl f)).1 y.1 := rfl

theorem partConeHom_bijective (f : X ⟶ Y) (hX : IsClosed (partSet U X : Set X))
    (hY : IsClosed (partSet U Y : Set Y)) :
    Function.Bijective (map (partConeHom U f)).1 ∧ IsClosedMap (map (partConeHom U f)).1 := by
  obtain ⟨h₁, h₂⟩ := cone_isClosedEmbedding ((partFunctor U).map f) f
    hX.isClosedEmbedding_subtypeVal hY.isClosedEmbedding_subtypeVal rfl
    (φ := fun z => ((map (partConeHom U f)).1 z).1) (fun _ _ => rfl) fun _ => rfl
  refine ⟨⟨fun _ _ h => h₁ (congrArg Subtype.val h), ?_⟩, isClosedMap_of_val h₂⟩
  rintro ⟨w, hw⟩
  obtain ⟨y, rfl⟩ | ⟨x, t, h, rfl⟩ := cone_cases w
  · exact ⟨(map (coneIncl ((partFunctor U).map f))).1 ⟨y, coneIncl_mem_partSet.1 hw⟩, rfl⟩
  · exact ⟨conePoint ((partFunctor U).map f) ⟨x, conePoint_mem_partSet h hw⟩ t, rfl⟩

variable (U) in
/-- **`C(f_U) ≅ C(f)_U`** for a map `f : X → Y`, if `X_U` and `Y_U` are closed. -/
def partConeIso (f : X ⟶ Y) (hX : IsClosed (partSet U X : Set X))
    (hY : IsClosed (partSet U Y : Set Y)) :
    cone ((partFunctor U).map f) ≅ part U (cone f) :=
  isoOfIsClosedMap (partConeHom U f) (partConeHom_bijective f hX hY).1
    (partConeHom_bijective f hX hY).2

/-- The functor `X ↦ X_U` preserves the sequences `X → Y → C(f)`. -/
theorem isCofibrationSequence_partFunctor (f : X ⟶ Y) (hX : IsClosed (partSet U X : Set X))
    (hY : IsClosed (partSet U Y : Set Y)) :
    IsCofibrationSequence ((partFunctor U).map f) ((partFunctor U).map (coneIncl f)) :=
  ⟨(partConeIso U f hX hY).hom, isHomotopyEquivalence_of_iso _,
    .of_eq (hom_ext_apply fun _ => rfl)⟩

variable (U) in
/-- The map `C(f)/C(f)_U → C(f/U)`. -/
def cutConeHom (f : X ⟶ Y) : cut U (cone f) ⟶ cone ((cutFunctor U).map f) :=
  cutDesc (coneMap f ((cutFunctor U).map f) (cutMk U X) (cutMk U Y) rfl) fun z hz => by
    obtain ⟨y, rfl⟩ | ⟨x, t, h, rfl⟩ := cone_cases z
    · exact (congrArg (map (coneIncl _)).1 (cutMk_eq_pt (coneIncl_mem_partSet.1 hz))).trans
        (map (coneIncl _)).2
    · exact (congrArg (conePoint _ · t) (cutMk_eq_pt (conePoint_mem_partSet h hz))).trans
        (conePoint_pt _ t)

variable (U) in
/-- The map `C(f/U) → C(f)/C(f)_U`. -/
def coneCutHom (f : X ⟶ Y) : cone ((cutFunctor U).map f) ⟶ cut U (cone f) :=
  MappingCone.desc (cut U X).smul_pt (map ((cutFunctor U).map f))
    (fun u t => (map ((cutFunctor U).map (conePointHom f t))).1 u)
    (map ((cutFunctor U).map (coneIncl f))).1
    (fun u => by
      obtain ⟨x, rfl⟩ := cutMk_surjective u
      exact (congrArg (map (cutMk U _)).1 (conePoint_zero f x)).trans ((map (cutMk U _)).2.trans
        (map ((cutFunctor U).map (coneIncl f))).2.symm))
    (fun t => (map ((cutFunctor U).map (conePointHom f t))).2.trans
      (map ((cutFunctor U).map (coneIncl f))).2.symm)
    (fun u => by
      obtain ⟨x, rfl⟩ := cutMk_surjective u
      exact congrArg (map (cutMk U _)).1 (conePoint_one f x))
    (by
      have h : Continuous fun p : I × cut U X =>
          (map ((cutFunctor U).map (conePointHom f p.1))).1 p.2 :=
        AdjunctionSpace.continuous_prod_iff.2 ⟨(map (cutMk U _)).1.continuous.comp
          ((continuous_conePoint f).comp continuous_swap), continuous_const⟩
      exact h.comp continuous_swap)
    (map ((cutFunctor U).map (coneIncl f))).1.continuous
    (fun g u t => (map ((cutFunctor U).map (conePointHom f t))).1.map_smul g u)
    (map ((cutFunctor U).map (coneIncl f))).1.map_smul
    (map ((cutFunctor U).map (coneIncl f))).2

variable (U) in
/-- **`C(f)/C(f)_U ≅ C(f/U)`** for a map `f : X → Y`. -/
def cutConeIso (f : X ⟶ Y) : cut U (cone f) ≅ cone ((cutFunctor U).map f) where
  hom := cutConeHom U f
  inv := coneCutHom U f
  hom_inv_id := cut_hom_ext (cone_hom_ext f (fun _ _ => rfl) fun _ => rfl)
  inv_hom_id := cone_hom_ext _
    (fun u t => by
      obtain ⟨x, rfl⟩ := cutMk_surjective u
      rfl)
    fun u => by
      obtain ⟨y, rfl⟩ := cutMk_surjective u
      rfl

/-- The functor `X ↦ X/X_U` preserves the sequences `X → Y → C(f)`. -/
theorem isCofibrationSequence_cutFunctor (f : X ⟶ Y) :
    IsCofibrationSequence ((cutFunctor U).map f) ((cutFunctor U).map (coneIncl f)) :=
  ⟨(cutConeIso U f).inv, isHomotopyEquivalence_of_iso (cutConeIso U f).symm,
    .of_eq (hom_ext_apply fun _ => rfl)⟩

/-! ### The cofibration sequence `X_U → X → X/X_U` -/

/-- **`X_U → X → X/X_U` is a cofibration sequence** if `X_U ⊆ X` is a `G`-cofibration, for a
locally compact group `G`. -/
theorem isCofibrationSequence_part [TopologicalSpace G] [LocallyCompactSpace G]
    [ContinuousSMul G X] (h : IsGCofibration G (partSet U X : Set X)) :
    IsCofibrationSequence (partIncl U X) (cutMk U X) := by
  classical
  let i := partIncl U X
  have : ContinuousSMul G (part U X) := ⟨(continuous_smul.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have : ContinuousSMul G (ConeCylinder (part U X)) := ⟨(continuous_smul.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)⟩
  have : ContinuousSMul G (cone i) := AdjunctionSpace.continuousSMul
    (ConeCylinder.isEquivariantGluing (map i) (part U X).smul_pt)
  let φ : I × X → cone i := fun p =>
    if hp : p.2 ∈ partSet U X then conePoint i ⟨p.2, hp⟩ (σ p.1) else (cone i).pt
  have hφ : ∀ (t : I) (a : part U X), φ (t, a.1) = conePoint i a (σ t) := fun t a =>
    dite_eq_left a.2
  obtain ⟨Φ, hΦG, hΦ0, hΦA⟩ := h.2.2 (cone i) (map (coneIncl i)).1 φ
    (map (coneIncl i)).1.map_smul
    (by
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous fun p : (univ ×ˢ (partSet U X : Set X) : Set (I × X)) =>
          conePoint i ⟨p.1.2, p.2.2⟩ (σ p.1.1) := (continuous_conePoint i).comp
        (((continuous_snd.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_symm.comp (continuous_fst.comp continuous_subtype_val)))
      exact hc.congr fun p => (hφ p.1.1 ⟨p.1.2, p.2.2⟩).symm)
    (fun g t a ha => (hφ t (g • (⟨a, ha⟩ : part U X))).trans
      (congrArg (g • ·) (hφ t ⟨a, ha⟩).symm))
    (fun a ha => (hφ 0 ⟨a, ha⟩).trans ((congrArg (conePoint i _) symm_zero).trans
      (conePoint_one i _)))
  have hΦ : ∀ (t : I) (a : part U X), Φ (t, a.1) = conePoint i a (σ t) := fun t a =>
    (hΦA t a.1 a.2).trans (hφ t a)
  have hΦ1 : ∀ a ∈ partSet U X, Φ (1, a) = (cone i).pt := fun a ha =>
    (hΦ 1 ⟨a, ha⟩).trans ((congrArg (conePoint i _) symm_one).trans (conePoint_zero i _))
  let e : cone i ⟶ cut U X := MappingCone.desc (part U X).smul_pt (map i) (fun _ _ => (cut U X).pt)
    (map (cutMk U X)).1 (fun _ => (map (cutMk U X)).2.symm) (fun _ => (map (cutMk U X)).2.symm)
    (fun a => (cutMk_eq_pt a.2).symm) continuous_const (map (cutMk U X)).1.continuous
    (fun _ _ _ => rfl) (map (cutMk U X)).1.map_smul (map (cutMk U X)).2
  let r : cut U X ⟶ cone i := cutDesc ⟨⟨⟨fun x => Φ (1, x), Φ.continuous.comp
    (continuous_const.prodMk continuous_id)⟩, fun g x => hΦG g 1 x⟩, hΦ1 _ (.inl rfl)⟩ hΦ1
  refine ⟨e, ⟨r, .symm ?_, .symm ?_⟩, .of_eq rfl⟩
  · refine cone_homotopic_of i (fun s a t => conePoint i a (t * σ s)) (fun s x => Φ (s, x))
      ((continuous_conePoint i).comp ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).mul (continuous_symm.comp continuous_fst))))
      Φ.continuous (fun _ _ _ _ => rfl) (fun g s x => hΦG g s x)
      (fun s => (hΦ s (part U X).pt).trans (conePoint_pt i _))
      (fun s a => (congrArg (conePoint i a) (zero_mul _)).trans (conePoint_zero i a))
      (fun s t => conePoint_pt i _)
      (fun s a => (congrArg (conePoint i a) (one_mul _)).trans (hΦ s a).symm)
      (fun a t => congrArg (conePoint i a) (by rw [symm_zero, mul_one]))
      (fun a t => (congrArg (conePoint i a) (by rw [symm_one, mul_zero])).trans
        (conePoint_zero i a)) hΦ0 fun _ => rfl
  · refine homotopic_cut ⟨fun p => (map e).1 (Φ p), (map e).1.continuous.comp Φ.continuous⟩
      (fun x => congrArg (map e).1 (hΦ0 x)) (fun _ => rfl)
      (fun t g x => (congrArg (map e).1 (hΦG g t x)).trans ((map e).1.map_smul g _))
      fun t a ha => congrArg (map e).1 (hΦ t ⟨a, ha⟩)

/-! ### The functors `ρ_H` -/

/-- **The functor `ρ_H`**, `ρ_H(X) = GX^H/GX^{>H}`, for an orbit type `c = (H)`: the points of a
type `≥ c`, modulo those of a type `> c`. -/
def orbitPart (c : OrbitType G) : PointedGSpace.{u} G ⥤ PointedGSpace.{u} G :=
  partFunctor (.Ici c) ⋙ cutFunctor (.Ioi c)

/-- `GX^H` consists of the points of a type `≥ (H)`. -/
theorem mk_le_orbitTypeOf_iff {H : Subgroup G} {x : X} :
    OrbitType.mk H ≤ orbitTypeOf G x ↔ ∃ (g : G) (y : X), (∀ h ∈ H, h • y = y) ∧ g • y = x := by
  refine orbitType_mk_le_mk_iff.trans ⟨?_, ?_⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, a⁻¹ • x, fun h hh => ?_, smul_inv_smul a x⟩
    have h' : (a * h * a⁻¹) • x = x := ha ⟨h, hh, rfl⟩
    rw [smul_smul, eq_inv_smul_iff, smul_smul, ← mul_assoc, h']
  · rintro ⟨a, y, hy, rfl⟩
    refine ⟨a, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    change (a * h * a⁻¹) • a • y = a • y
    rw [smul_smul, inv_mul_cancel_right, mul_smul, hy h hh]

end PointedGSpace

end TopComb
