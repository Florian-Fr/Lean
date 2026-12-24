module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.ConeSequence
public import TopComb.EquivariantHomotopy.PairTheories.ConeModels
public import TopComb.KTheory.EquivariantDegrees.DegreeGroups
public import TopComb.KTheory.EquivariantPairs.CollapseExactness

/-!
# Exactness of equivariant K-theory for mapping cones

Let `G` be a finite group.

* `TopComb.exact_reducedKMap_collapse`: for a closed subspace `A` of a compact Hausdorff pointed
  `G`-space `Y` the sequence `K̃_G(Y/A) → K̃_G(Y) → K̃_G(A)` is exact.
* `TopComb.exact_coneIncl`: for a pointed `G`-map `f : X → Y` of compact Hausdorff spaces the
  sequence `K̃_G(C(f)) → K̃_G(Y) → K̃_G(X)` is exact. The mapping cylinder `Z` of `f` contains the
  closed subspace `X × {0} ∪ {*} × [0, 1]`, and `C(f)` is the quotient. The projection `Z → Y`
  factors on this subspace through `f`; hence the pullback to `Z` of an element of the kernel of
  `f^*` comes from `K̃_G(C(f))`.

Compare G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §2.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Set unitInterval

universe u v

namespace TopComb

open BurnsideRing PointedGSpace

variable {G : Type u} [Group G]

namespace PointedGSpace

/-! ### Compact Hausdorff `G`-spaces -/

/-- The pointed `G`-space `Y` is a compact Hausdorff space on which `G` acts by continuous maps. -/
structure IsCompactT2 (Y : PointedGSpace.{v} G) : Prop where
  compactSpace : CompactSpace Y
  t2Space : T2Space Y
  continuousConstSMul : ContinuousConstSMul G Y

namespace IsCompactT2

variable {X Y : PointedGSpace.{v} G}

protected theorem cone (hX : IsCompactT2 X) (hY : IsCompactT2 Y) (f : X ⟶ Y) :
    IsCompactT2 (cone f) where
  compactSpace :=
    have := hX.compactSpace
    have := hY.compactSpace
    MappingCone.compactSpace X.smul_pt (map f)
  t2Space :=
    have := hX.t2Space
    have := hY.t2Space
    MappingCone.t2Space X.smul_pt (map f)
  continuousConstSMul := ⟨fun g ↦ by
    have := hX.continuousConstSMul
    have := hY.continuousConstSMul
    have h : Continuous fun p : Unit × cone f ↦ g • p.2 :=
      (MappingCone.continuous_prod_iff X.smul_pt (map f)).2
        ⟨(continuous_conePoint f).comp (((continuous_const_smul g).comp
          (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)),
        (map (coneIncl f)).1.continuous.comp ((continuous_const_smul g).comp continuous_snd)⟩
    exact h.comp (continuous_const.prodMk continuous_id : Continuous fun z ↦ ((), z))⟩

protected theorem suspension (hY : IsCompactT2 Y) (n : ℕ) :
    IsCompactT2 ((suspension (TrivialRep G n)).obj Y) where
  compactSpace :=
    have := hY.compactSpace
    compactSpace_repSuspension (TrivialRep G n) Y.smul_pt
  t2Space :=
    have := hY.t2Space
    Smash.t2Space _ _
  continuousConstSMul := ⟨fun g ↦ by
    have := hY.continuousConstSMul
    have h : Continuous fun p : Unit × (suspension (TrivialRep G n)).obj Y ↦ g • p.2 := by
      refine Smash.continuous_prod ?_
      have h1 : Continuous fun p : OnePoint (TrivialRep G n) × Y ↦ (p.1, g • p.2) :=
        continuous_fst.prodMk ((continuous_const_smul g).comp continuous_snd)
      refine ((Collapse.continuous_mk.comp h1).comp continuous_snd).congr fun p ↦ ?_
      refine congrArg (Smash.mk · (g • p.2.2)) ?_
      cases p.2.1 <;> rfl
    exact h.comp (continuous_const.prodMk continuous_id : Continuous fun z ↦ ((), z))⟩

end IsCompactT2

/-! ### Points of suspensions and mapping cones -/

section Points

variable {V : Type} [NormedAddCommGroup V] [DistribMulAction G V] {X Y : PointedGSpace.{v} G}

theorem smash_mk_eq_pt_iff {s : OnePoint V} {x : X} :
    (Smash.mk s x : (suspension V).obj X) = ((suspension V).obj X).pt ↔
      s = OnePoint.infty ∨ x = X.pt := Collapse.mk_eq_pt_iff

theorem smash_mk_eq_iff {s s' : OnePoint V} {x x' : X} (hs : s ≠ OnePoint.infty) (hx : x ≠ X.pt) :
    (Smash.mk s x : (suspension V).obj X) = Smash.mk s' x' ↔ s = s' ∧ x = x' :=
  (Collapse.mk_eq_mk_iff fun h ↦ Or.elim h hs hx).trans Prod.mk_inj

omit [Group G] in
theorem lineCoord_inj {t t' : I} (h0 : t ≠ 0) (h1 : t ≠ 1) (h : lineCoord G t = lineCoord G t') :
    t = t' := by
  rcases (isCollapse_lineCoord G).eq_of_map_eq t t' h with h | ⟨h3, -⟩
  · exact h
  · exact absurd (lineCoord_eq_infty_iff.1 ((isCollapse_lineCoord G).map_eq t h3))
      (not_or.2 ⟨h0, h1⟩)

omit [Group G] in
theorem lineCoord_ne_infty {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    lineCoord G t ≠ OnePoint.infty := fun h ↦ (lineCoord_eq_infty_iff.1 h).elim h0 h1

theorem injective_map_coneIncl (f : X ⟶ Y) : Function.Injective (map (coneIncl f)).1 :=
  AdjunctionSpace.inr_injective

/-- The points `[x, t]` with `x ≠ *` and `0 < t < 1` and the points of `Y`. -/
theorem conePoint_or_coneIncl (f : X ⟶ Y) (z : cone f) :
    (∃ x t, x ≠ X.pt ∧ t ≠ 0 ∧ t ≠ 1 ∧ conePoint f x t = z) ∨ ∃ y, (map (coneIncl f)).1 y = z :=
  MappingCone.cone_or_incl X.smul_pt (map f) z

theorem conePoint_inj_of_ne (f : X ⟶ Y) {x x' : X} {t t' : I} (hx : x ≠ X.pt) (h0 : t ≠ 0)
    (h1 : t ≠ 1)
    (h : conePoint f x t = conePoint f x' t') : x = x' ∧ t = t' := by
  have h2 := congrArg (map (coneToLine f)).1 h
  rw [coneToLine_conePoint, coneToLine_conePoint] at h2
  obtain ⟨h3, h4⟩ := (smash_mk_eq_iff (lineCoord_ne_infty h0 h1) hx).1 h2
  exact ⟨h4, lineCoord_inj h0 h1 h3⟩

theorem conePoint_ne_coneIncl_of_ne (f : X ⟶ Y) {x : X} {t : I} (hx : x ≠ X.pt) (h0 : t ≠ 0)
    (h1 : t ≠ 1) (y : Y) : conePoint f x t ≠ (map (coneIncl f)).1 y := fun h ↦ by
  have h2 := congrArg (map (coneToLine f)).1 h
  exact (smash_mk_eq_pt_iff.1 h2).elim (lineCoord_ne_infty h0 h1) hx

/-- Recognition of maps of compact Hausdorff spaces which collapse a subset. -/
theorem isCollapse_of_compact {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z]
    [CompactSpace P] [T2Space Z] {q : P → Z} {A : Set P} {z₀ : Z} (hq : Continuous q)
    (hs : Function.Surjective q) (hA : ∀ p ∈ A, q p = z₀)
    (h : ∀ p p', q p = q p' → p ∉ A → p = p') : IsCollapse q A z₀ where
  isQuotientMap := hq.isClosedMap.isQuotientMap hq hs
  map_eq := hA
  eq_of_map_eq p p' hp := by
    by_cases h1 : p ∈ A
    · by_cases h2 : p' ∈ A
      · exact .inr ⟨h1, h2⟩
      · exact .inl (h p' p hp.symm h2).symm
    · exact .inl (h p p' hp h1)

end Points

end PointedGSpace

/-! ### Exactness for collapsed subspaces -/

section Exactness

variable {A Y Q : PointedGSpace.{v} G}

theorem reducedKMap_constHom (A Y : PointedGSpace.{v} G) : reducedKMap (constHom A Y) = 0 := by
  refine LinearMap.ext fun y ↦ Subtype.ext ?_
  let p : A →[G] PUnit.{1} := ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩
  refine (pullContinuousK_comp p continuous_const (baseMap Y) continuous_const y.1).trans ?_
  rw [mem_reducedContinuousK.1 y.2, map_zero]
  rfl

variable [Finite G]

/-- **Exactness of `K̃_G(Y/A) → K̃_G(Y) → K̃_G(A)`** for a closed subspace `A` of the compact
Hausdorff space `Y`. -/
theorem exact_reducedKMap_collapse (hY : IsCompactT2 Y) {j : A ⟶ Y} {c : Y ⟶ Q}
    (hj : IsClosedEmbedding (map j).1) (hc : IsCollapse (map c).1 (range (map j).1) Q.pt) :
    Function.Exact (reducedKMap c) (reducedKMap j) := by
  intro y
  constructor
  · intro h
    have := hY.compactSpace
    have := hY.t2Space
    have := hY.continuousConstSMul
    have : Nonempty A := ⟨A.pt⟩
    obtain ⟨z, h1, h2⟩ := exists_pull_collapse_eq (i := underlyingHom j) (q := underlyingHom c)
      hj hc (congrArg Subtype.val h)
    exact ⟨⟨z, mem_reducedContinuousK.2 (h2 (baseMap Q) continuous_const fun _ ↦ rfl)⟩,
      Subtype.ext h1⟩
  · rintro ⟨z, rfl⟩
    have h : j ≫ c = constHom A Q := hom_ext_apply fun a ↦ hc.map_eq _ ⟨a, rfl⟩
    rw [← LinearMap.comp_apply, ← reducedKMap_comp, h, reducedKMap_constHom]
    rfl

end Exactness

/-! ### The mapping cylinder -/

section Cylinder

variable {X Y : PointedGSpace.{v} G} (f : X ⟶ Y)

/-- The subspace `X × {1}` of `X × [0, 1]`. -/
def coneCylinderTop (X : PointedGSpace.{v} G) : Set (ConeCylinder X) := {p | p.2 = 1}

/-- The gluing map of the mapping cylinder. -/
def coneCylinderGlue (p : coneCylinderTop X) : Y := (map f).1 p.1.1

theorem isEquivariantGluing_cylinder :
    AdjunctionSpace.IsEquivariantGluing G (coneCylinderTop X) (coneCylinderGlue f) where
  smul_mem _ _ h := h
  map_smul g p := (map f).1.map_smul g p.1.1

/-- **The mapping cylinder** of `f : X → Y`, the union of `Y` and `X × [0, 1]` with
`(x, 1) = f(x)`. -/
def Cylinder : Type v := AdjunctionSpace (coneCylinderTop X) (coneCylinderGlue f)

namespace Cylinder

instance : TopologicalSpace (Cylinder f) :=
  inferInstanceAs (TopologicalSpace (AdjunctionSpace _ (coneCylinderGlue f)))

instance : MulAction G (Cylinder f) :=
  AdjunctionSpace.mulAction (isEquivariantGluing_cylinder f)

theorem continuous_coneCylinderGlue : Continuous (coneCylinderGlue f) :=
  (map f).1.continuous.comp (continuous_fst.comp continuous_subtype_val)

theorem compactSpace [CompactSpace X] [CompactSpace Y] : CompactSpace (Cylinder f) :=
  have : CompactSpace (ConeCylinder X) := inferInstanceAs (CompactSpace (X × I))
  inferInstanceAs (CompactSpace (AdjunctionSpace _ (coneCylinderGlue f)))

theorem t2Space [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] :
    T2Space (Cylinder f) :=
  have : CompactSpace (ConeCylinder X) := inferInstanceAs (CompactSpace (X × I))
  have : T2Space (ConeCylinder X) := inferInstanceAs (T2Space (X × I))
  AdjunctionSpace.t2Space (isClosed_singleton.preimage continuous_snd)
    (continuous_coneCylinderGlue f)

theorem continuousConstSMul [ContinuousConstSMul G X] [ContinuousConstSMul G Y] :
    ContinuousConstSMul G (Cylinder f) := ⟨fun g ↦ by
  have h : Continuous fun p : Unit × Cylinder f ↦ g • p.2 :=
    AdjunctionSpace.continuous_prod_iff.2
      ⟨AdjunctionSpace.continuous_inl.comp (((continuous_const_smul g).comp
        (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd) :
          Continuous fun p : Unit × (X × I) ↦ (g • p.2.1, p.2.2)),
      AdjunctionSpace.continuous_inr.comp ((continuous_const_smul g).comp continuous_snd)⟩
  exact h.comp (continuous_const.prodMk continuous_id : Continuous fun z ↦ ((), z))⟩

/-- The inclusion `Y → Z(f)`. -/
def incl : Y →[G] Cylinder f := ⟨fun y ↦ AdjunctionSpace.inr y, fun _ _ ↦ rfl⟩

theorem continuous_incl : Continuous (incl f) := AdjunctionSpace.continuous_inr

/-- The point `[x, t]` of the mapping cylinder. -/
def pt (x : X) (t : I) : Cylinder f := AdjunctionSpace.inl ((x, t) : X × I)

theorem pt_one (x : X) : pt f x 1 = incl f ((map f).1 x) :=
  AdjunctionSpace.inl_eq_inr_of_mem (A := coneCylinderTop X) (f := coneCylinderGlue f)
    (x := (x, 1)) rfl

theorem pt_or_incl (z : Cylinder f) : (∃ x t, t ≠ 1 ∧ pt f x t = z) ∨ ∃ y, incl f y = z := by
  rcases AdjunctionSpace.inl_or_inr_compl z with ⟨⟨x, t⟩, h, rfl⟩ | ⟨y, rfl⟩
  · exact .inl ⟨x, t, h, rfl⟩
  · exact .inr ⟨y, rfl⟩

/-- The projection `Z(f) → Y`. -/
def proj : Cylinder f →[G] Y :=
  ⟨AdjunctionSpace.desc ⟨fun p : X × I ↦ (map f).1 p.1, (map f).1.continuous.comp continuous_fst⟩
    (ContinuousMap.id Y) fun _ ↦ rfl, fun g z ↦ by
    rcases AdjunctionSpace.inl_or_inr z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact (map f).1.map_smul g x.1
    · rfl⟩

theorem continuous_proj : Continuous (proj f) :=
  (AdjunctionSpace.desc (X := ConeCylinder X) ⟨fun p : X × I ↦ (map f).1 p.1,
    (map f).1.continuous.comp continuous_fst⟩ (ContinuousMap.id Y) fun _ ↦ rfl).continuous

/-- The map `Z(f) → C(f)`. -/
def toCone : Cylinder f →[G] cone f :=
  ⟨AdjunctionSpace.desc ⟨fun p : X × I ↦ conePoint f p.1 p.2, continuous_conePoint f⟩
    ⟨fun y ↦ (map (coneIncl f)).1 y, (map (coneIncl f)).1.continuous⟩
      (by rintro ⟨⟨x, t⟩, rfl : t = 1⟩; exact conePoint_one f x), fun g z ↦ by
    rcases AdjunctionSpace.inl_or_inr z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rfl
    · rfl⟩

theorem continuous_toCone : Continuous (toCone f) :=
  (AdjunctionSpace.desc (X := ConeCylinder X)
    ⟨fun p : X × I ↦ conePoint f p.1 p.2, continuous_conePoint f⟩
    ⟨fun y ↦ (map (coneIncl f)).1 y, (map (coneIncl f)).1.continuous⟩
      (by rintro ⟨⟨x, t⟩, rfl : t = 1⟩; exact conePoint_one f x)).continuous

variable (X) in
/-- The subspace `X × {0} ∪ {*} × [0, 1]` of `X × [0, 1]`. -/
def bottom : SubMulAction G (ConeCylinder X) :=
  ⟨{p | p.2 = 0 ∨ p.1 = X.pt}, fun g _ hp ↦
    hp.imp id fun h ↦ (congrArg (g • ·) h).trans (X.smul_pt g)⟩

/-- The inclusion of `X × {0} ∪ {*} × [0, 1]` into the mapping cylinder. -/
def bottomIncl : bottom X →[G] Cylinder f := ⟨fun p ↦ pt f p.1.1 p.1.2, fun _ _ ↦ rfl⟩

theorem continuous_bottomIncl : Continuous (bottomIncl f) :=
  AdjunctionSpace.continuous_inl.comp continuous_subtype_val

theorem isClosedEmbedding_bottomIncl [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] :
    IsClosedEmbedding (bottomIncl f) := by
  have : CompactSpace (ConeCylinder X) := inferInstanceAs (CompactSpace (X × I))
  have := t2Space f
  have h1 : IsClosed {p : ConeCylinder X | p.2 = 0 ∨ p.1 = X.pt} :=
    (isClosed_singleton.preimage continuous_snd).union (isClosed_singleton.preimage continuous_fst)
  have : CompactSpace (bottom X) := isCompact_iff_compactSpace.1 h1.isCompact
  refine (continuous_bottomIncl f).isClosedEmbedding ?_
  rintro ⟨⟨x, t⟩, h⟩ ⟨⟨x', t'⟩, h'⟩ hp
  refine Subtype.ext ?_
  change pt f x t = pt f x' t' at hp
  by_cases h2 : t = 1
  · by_cases h3 : t' = 1
    · subst h2 h3
      have h4 : x = X.pt := h.resolve_left one_ne_zero
      have h5 : x' = X.pt := h'.resolve_left one_ne_zero
      exact congrArg (fun a ↦ ((a, 1) : X × I)) (h4.trans h5.symm)
    · exact ((AdjunctionSpace.inl_eq_inl_iff (A := coneCylinderTop X) h3).1 hp.symm).symm
  · exact (AdjunctionSpace.inl_eq_inl_iff (A := coneCylinderTop X) h2).1 hp

/-- The mapping cone is the quotient of the mapping cylinder by `X × {0} ∪ {*} × [0, 1]`. -/
theorem isCollapse_toCone [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] :
    IsCollapse (toCone f) (range (bottomIncl f)) (cone f).pt := by
  have := compactSpace f
  have : T2Space (cone f) := MappingCone.t2Space X.smul_pt (map f)
  have h0 {x : X} {t : I} (h : pt f x t ∉ range (bottomIncl f)) : x ≠ X.pt ∧ t ≠ 0 :=
    ⟨fun h1 ↦ h ⟨⟨(x, t), .inr h1⟩, rfl⟩, fun h1 ↦ h ⟨⟨(x, t), .inl h1⟩, rfl⟩⟩
  have hpt : incl f Y.pt ∈ range (bottomIncl f) :=
    ⟨⟨(X.pt, 1), .inr rfl⟩, (pt_one f X.pt).trans (congrArg _ (map f).2)⟩
  have hA : ∀ p ∈ range (bottomIncl f), toCone f p = (cone f).pt := by
    rintro _ ⟨⟨⟨x, t⟩, h | h⟩, rfl⟩
    · exact (congrArg (conePoint f x) h).trans (conePoint_zero f x)
    · exact (congrArg (conePoint f · t) h).trans (conePoint_pt f t)
  refine isCollapse_of_compact (continuous_toCone f) (fun z ↦ ?_) hA fun p p' h hp ↦ ?_
  · rcases conePoint_or_coneIncl f z with ⟨x, t, -, -, -, rfl⟩ | ⟨y, rfl⟩
    exacts [⟨pt f x t, rfl⟩, ⟨incl f y, rfl⟩]
  · rcases pt_or_incl f p with ⟨x, t, ht, rfl⟩ | ⟨y, rfl⟩
    · obtain ⟨hx, ht'⟩ := h0 hp
      rcases pt_or_incl f p' with ⟨x', t', -, rfl⟩ | ⟨y', rfl⟩
      · obtain ⟨rfl, rfl⟩ := conePoint_inj_of_ne f hx ht' ht h
        rfl
      · exact absurd h (conePoint_ne_coneIncl_of_ne f hx ht' ht y')
    · by_cases hp' : p' ∈ range (bottomIncl f)
      · have h1 : y = Y.pt := injective_map_coneIncl f (h.trans (hA _ hp'))
        exact absurd (h1 ▸ hpt) hp
      · rcases pt_or_incl f p' with ⟨x', t', ht, rfl⟩ | ⟨y', rfl⟩
        · obtain ⟨hx, ht'⟩ := h0 hp'
          exact absurd h.symm (conePoint_ne_coneIncl_of_ne f hx ht' ht y)
        · exact congrArg _ (injective_map_coneIncl f h)

end Cylinder

variable [Finite G]

/-- **Exactness of `K̃_G(C(f)) → K̃_G(Y) → K̃_G(X)`** for a pointed `G`-map `f : X → Y` of compact
Hausdorff spaces. -/
theorem exact_coneIncl (hX : IsCompactT2 X) (hY : IsCompactT2 Y) :
    Function.Exact (reducedKMap (coneIncl f)) (reducedKMap f) := by
  have := hX.compactSpace
  have := hX.t2Space
  have := hX.continuousConstSMul
  have := hY.compactSpace
  have := hY.t2Space
  have := hY.continuousConstSMul
  have := Cylinder.compactSpace f
  have := Cylinder.t2Space f
  have := Cylinder.continuousConstSMul f
  have : Nonempty (Cylinder.bottom X) := ⟨⟨(X.pt, 0), .inl rfl⟩⟩
  intro y
  constructor
  · intro h
    let e : Cylinder.bottom X →[G] X := ⟨fun p ↦ p.1.1, fun _ _ ↦ rfl⟩
    have he : Continuous e := continuous_fst.comp continuous_subtype_val
    have h1 : pullContinuousK (Cylinder.bottomIncl f)
        (Cylinder.isClosedEmbedding_bottomIncl f).continuous
          (pullContinuousK (Cylinder.proj f) (Cylinder.continuous_proj f) y.1) = 0 := by
      refine (pullContinuousK_comp _ _ _ _ _).symm.trans ?_
      refine (pullContinuousK_comp e he (underlyingHom f) (continuous_underlyingHom f) y.1).trans ?_
      exact (congrArg _ (congrArg Subtype.val h)).trans (map_zero _)
    obtain ⟨z, h2, h3⟩ := exists_pull_collapse_eq (Cylinder.isClosedEmbedding_bottomIncl f)
      (Cylinder.isCollapse_toCone f) h1
    refine ⟨⟨z, mem_reducedContinuousK.2 (h3 (baseMap (cone f)) continuous_const fun _ ↦ rfl)⟩,
      Subtype.ext ?_⟩
    refine (pullContinuousK_comp (Cylinder.incl f) (Cylinder.continuous_incl f) (Cylinder.toCone f)
      (Cylinder.continuous_toCone f) z).trans ?_
    have h4 := congrArg (pullContinuousK (Cylinder.incl f) (Cylinder.continuous_incl f)) h2
    refine h4.trans ((pullContinuousK_comp _ _ _ _ _).symm.trans ?_)
    exact pullContinuousK_id y.1
  · rintro ⟨z, rfl⟩
    have h : Homotopic (f ≫ coneIncl f) (constHom X (cone f)) :=
      MappingCone.incl_comp_homotopic X.smul_pt (map f)
    rw [← LinearMap.comp_apply, ← reducedKMap_comp, reducedKMap_homotopic h, reducedKMap_constHom]
    rfl

end Cylinder

end TopComb
