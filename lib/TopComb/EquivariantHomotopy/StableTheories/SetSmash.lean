module

public import TopComb.EquivariantHomotopy.StableTheories.SplitSum

/-!
# Smash products with finite `G`-sets

For a `G`-set `S` and a pointed `G`-space `X` let `S⁺ ∧ X` be the smash product of `X` with the
discrete space `S` and a disjoint base point (`PointedGSpace.setSmash`). It is the wedge of the
spaces `{s}⁺ ∧ X`, with the action of `G` by `g (s ∧ x) = g s ∧ g x`.

* `SetSmash.map f`: the map `S⁺ ∧ X → T⁺ ∧ X` of a `G`-map `f : S → T`.
* `SetSmash.proj f`: the map `T⁺ ∧ X → S⁺ ∧ X` of an injective `G`-map `f : S → T`, which collapses
  the complement of the image.
* `IsHalfExact.map_proj_add_map_proj`: if `T` is the disjoint union of the images of two injective
  maps, then the identity of `F(T⁺ ∧ X)` is the sum of the two composites of projection and
  inclusion, for each half exact homotopy functor `F`.
* `IsTransferStable C`: the conditions on a class of pointed `G`-spaces which are used for transfer
  maps.

The functors `X ↦ h(S⁺ ∧ X)` are used in T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
II.9, p. 163.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set unitInterval

universe u v w

namespace TopComb

open PointedGSpace

/-- A `G`-set, considered as a discrete `G`-space. -/
def DiscreteSet (S : Type u) : Type u := S

namespace DiscreteSet

instance (S : Type u) : TopologicalSpace (DiscreteSet S) := ⊥

instance (S : Type u) : DiscreteTopology (DiscreteSet S) := ⟨rfl⟩

instance (S : Type u) [Finite S] : Finite (DiscreteSet S) := inferInstanceAs (Finite S)

variable {G : Type u} [Group G]

instance (S : Type u) [MulAction G S] : MulAction G (DiscreteSet S) :=
  inferInstanceAs (MulAction G S)

instance [TopologicalSpace G] [DiscreteTopology G] (S : Type u) [MulAction G S] :
    ContinuousSMul G (DiscreteSet S) := ⟨continuous_of_discreteTopology⟩

/-- A map of `G`-sets as a map of discrete `G`-spaces. -/
def map {S T : Type u} [MulAction G S] [MulAction G T] (f : S →[G] T) :
    EquivariantMap G (DiscreteSet S) (DiscreteSet T) :=
  ⟨⟨f, continuous_of_discreteTopology⟩, f.map_smul⟩

end DiscreteSet

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- **The smash product `S⁺ ∧ X`** of a `G`-set `S` with an additional base point and a pointed
`G`-space `X`. -/
abbrev PointedGSpace.setSmash (S : Type u) [MulAction G S] (X : PointedGSpace.{u} G) :
    PointedGSpace.{u} G :=
  relSmash (GTopPair.ofSpace (DiscreteSet S)) X

namespace SetSmash

variable {S T U : Type u} [MulAction G S] [MulAction G T] [MulAction G U]
  {X Y B : PointedGSpace.{u} G}

/-- The point `s ∧ x` of `S⁺ ∧ X`. -/
def mk (X : PointedGSpace.{u} G) (s : S) (x : X) : setSmash S X :=
  RelSmash.mk (GTopPair.ofSpace (DiscreteSet S)) X s x

theorem mk_pt (s : S) : mk X s X.pt = (setSmash S X).pt := RelSmash.mk_pt _

theorem smul_mk (g : G) (s : S) (x : X) : g • mk X s x = mk X (g • s) (g • x) := rfl

theorem continuous_mk (s : S) : Continuous (mk X s) :=
  (continuous_const (y := (show DiscreteSet S from s))).relSmash_mk continuous_id

/-- Two morphisms on `S⁺ ∧ X` which agree on the points `s ∧ x` are equal. -/
theorem hom_ext {f₀ f₁ : setSmash S X ⟶ B}
    (h : ∀ s x, (PointedGSpace.map f₀).1 (mk X s x) = (PointedGSpace.map f₁).1 (mk X s x)) :
    f₀ = f₁ := RelSmash.hom_ext h

/-- The pointed `G`-map `S⁺ ∧ X → B`, `s ∧ x ↦ F(s, x)`. -/
def desc (F : S → X → B) (hF : ∀ s, Continuous (F s))
    (hG : ∀ (g : G) s x, F (g • s) (g • x) = g • F s x) (hx : ∀ s, F s X.pt = B.pt) :
    setSmash S X ⟶ B :=
  RelSmash.desc (E := GTopPair.ofSpace (DiscreteSet S)) F
    (continuous_prod_of_discrete_left.2 hF) hG (fun _ h ↦ h.elim) hx

@[simp]
theorem desc_mk (F : S → X → B) (hF hG hx) (s : S) (x : X) :
    (PointedGSpace.map (desc F hF hG hx)).1 (mk X s x) = F s x := rfl

/-- Homotopies on `S⁺ ∧ X`. -/
theorem homotopic_of {f₀ f₁ : setSmash S X ⟶ B} (F : I → S → X → B)
    (hF : ∀ s, Continuous fun p : I × X ↦ F p.1 s p.2)
    (hG : ∀ (g : G) t s x, F t (g • s) (g • x) = g • F t s x) (hx : ∀ t s, F t s X.pt = B.pt)
    (h0 : ∀ s x, F 0 s x = (PointedGSpace.map f₀).1 (mk X s x))
    (h1 : ∀ s x, F 1 s x = (PointedGSpace.map f₁).1 (mk X s x)) : Homotopic f₀ f₁ :=
  RelSmash.homotopic_of (E := GTopPair.ofSpace (DiscreteSet S)) F
    ((continuous_prod_of_discrete_left (f := fun q : DiscreteSet S × (I × X) ↦
      F q.2.1 q.1 q.2.2)).2 hF |>.comp (by fun_prop :
        Continuous fun p : I × (DiscreteSet S × X) ↦ (p.2.1, (p.1, p.2.2)))) hG
    (fun _ _ h ↦ h.elim) hx h0 h1

/-- **The map `S⁺ ∧ X → T⁺ ∧ X`** of a `G`-map `S → T`. -/
def map (f : S →[G] T) (X : PointedGSpace.{u} G) : setSmash S X ⟶ setSmash T X :=
  desc (fun s x ↦ mk X (f s) x) (fun s ↦ continuous_mk (f s))
    (fun g s x ↦ by rw [f.map_smul, smul_mk]) fun s ↦ mk_pt (f s)

@[simp]
theorem map_mk (f : S →[G] T) (s : S) (x : X) :
    (PointedGSpace.map (map f X)).1 (mk X s x) = mk X (f s) x := rfl

/-- **The map `S⁺ ∧ X → S⁺ ∧ Y`** of a pointed `G`-map `X → Y`. -/
def mapRight (S : Type u) [MulAction G S] (f : X ⟶ Y) : setSmash S X ⟶ setSmash S Y :=
  RelSmash.map (𝟙 (GTopPair.ofSpace (DiscreteSet S))) f

@[simp]
theorem mapRight_mk (f : X ⟶ Y) (s : S) (x : X) :
    (PointedGSpace.map (mapRight S f)).1 (mk X s x) = mk Y s ((PointedGSpace.map f).1 x) := rfl

theorem map_naturality (f : S →[G] T) (k : X ⟶ Y) :
    map f X ≫ mapRight T k = mapRight S k ≫ map f Y := hom_ext fun _ _ ↦ rfl

theorem map_comp (f : S →[G] T) (f' : T →[G] U) (X : PointedGSpace.{u} G) :
    map (f'.comp f) X = map f X ≫ map f' X := hom_ext fun _ _ ↦ rfl

theorem map_id (S : Type u) [MulAction G S] (X : PointedGSpace.{u} G) :
    map (MulActionHom.id G) X = 𝟙 (setSmash S X) := hom_ext fun _ _ ↦ rfl

/-! ### The projection to a subset -/

section Proj

variable (f : S →[G] T)

open Classical in
/-- The underlying function of the projection `T⁺ ∧ X → S⁺ ∧ X`. -/
def projFun (X : PointedGSpace.{u} G) (t : T) (x : X) : setSmash S X :=
  if h : ∃ s, f s = t then mk X h.choose x else (setSmash S X).pt

variable {f}

theorem projFun_of_eq (hf : Function.Injective f) {s : S} {t : T} (h : f s = t) (x : X) :
    projFun f X t x = mk X s x := by
  have h1 : ∃ s, f s = t := ⟨s, h⟩
  rw [projFun, dite_eq_left h1, hf (h1.choose_spec.trans h.symm)]

theorem projFun_of_forall_ne {t : T} (h : ∀ s, f s ≠ t) (x : X) :
    projFun f X t x = (setSmash S X).pt := dite_eq_right fun ⟨s, hs⟩ ↦ h s hs

/-- **The map `T⁺ ∧ X → S⁺ ∧ X`** of an injective `G`-map `S → T`, which collapses the complement of
the image. -/
def proj (hf : Function.Injective f) (X : PointedGSpace.{u} G) : setSmash T X ⟶ setSmash S X :=
  desc (projFun f X)
    (fun t ↦ by
      by_cases h : ∃ s, f s = t
      · obtain ⟨s, h⟩ := h
        exact (continuous_mk s).congr fun x ↦ (projFun_of_eq hf h x).symm
      · exact continuous_const.congr fun x ↦ (projFun_of_forall_ne (not_exists.1 h) x).symm)
    (fun g t x ↦ by
      by_cases h : ∃ s, f s = t
      · obtain ⟨s, h⟩ := h
        rw [projFun_of_eq hf h, projFun_of_eq hf (s := g • s) (by rw [f.map_smul, h]), smul_mk]
      · rw [projFun_of_forall_ne (not_exists.1 h), (setSmash S X).smul_pt]
        exact projFun_of_forall_ne (fun s hs ↦ h ⟨g⁻¹ • s, by
          rw [f.map_smul, hs, inv_smul_smul]⟩) _)
    fun t ↦ by
      by_cases h : ∃ s, f s = t
      · obtain ⟨s, h⟩ := h
        exact (projFun_of_eq hf h _).trans (mk_pt s)
      · exact projFun_of_forall_ne (not_exists.1 h) _

theorem proj_mk (hf : Function.Injective f) (t : T) (x : X) :
    (PointedGSpace.map (proj hf X)).1 (mk X t x) = projFun f X t x := rfl

theorem proj_mk_apply (hf : Function.Injective f) (s : S) (x : X) :
    (PointedGSpace.map (proj hf X)).1 (mk X (f s) x) = mk X s x := projFun_of_eq hf rfl x

theorem proj_mk_of_forall_ne (hf : Function.Injective f) {t : T} (h : ∀ s, f s ≠ t) (x : X) :
    (PointedGSpace.map (proj hf X)).1 (mk X t x) = (setSmash S X).pt := projFun_of_forall_ne h x

theorem map_comp_proj (hf : Function.Injective f) (X : PointedGSpace.{u} G) :
    map f X ≫ proj hf X = 𝟙 _ := hom_ext fun s x ↦ proj_mk_apply hf s x

/-- The composite of the inclusion of a subset and the projection to a disjoint subset is
constant. -/
theorem map_comp_proj_of_ne (hf : Function.Injective f) {f' : U →[G] T} (h : ∀ s u, f s ≠ f' u)
    (X : PointedGSpace.{u} G) : map f' X ≫ proj hf X = constHom _ _ :=
  hom_ext fun u x ↦ proj_mk_of_forall_ne hf (fun s ↦ h s u) x

end Proj

/-! ### The inclusion at a fixed point and the fold map -/

/-- The projection `S⁺ ∧ X → X`, `s ∧ x ↦ x`. -/
def fold (S : Type u) [MulAction G S] (X : PointedGSpace.{u} G) : setSmash S X ⟶ X :=
  desc (fun _ x ↦ x) (fun _ ↦ continuous_id) (fun _ _ _ ↦ rfl) fun _ ↦ rfl

/-- The map `X → S⁺ ∧ X`, `x ↦ s ∧ x`, of a fixed point `s ∈ S`. -/
def point (s : S) (hs : ∀ g : G, g • s = s) (X : PointedGSpace.{u} G) : X ⟶ setSmash S X :=
  RelSmash.point (GTopPair.ofSpace (DiscreteSet S)) s hs X

theorem point_comp_fold (s : S) (hs : ∀ g : G, g • s = s) (X : PointedGSpace.{u} G) :
    point s hs X ≫ fold S X = 𝟙 _ := hom_ext_apply fun _ ↦ rfl

end SetSmash

/-! ### Conditions on the class of spaces -/

/-- **Classes of pointed `G`-spaces with transfer maps.** The class `C` is closed under suspensions
with complex representations and with the line, under the products `X ↦ S⁺ ∧ X` with finite `G`-sets
`S` and under mapping cones, and it contains the one-point spaces. -/
structure IsTransferStable (C : ObjectProperty (PointedGSpace.{u} G)) : Prop where
  suspension : IsSuspensionStable C
  line : ∀ X, C X → C ((PointedGSpace.suspension (TrivialRep G 1)).obj X)
  smash : ∀ (S : Type u) [MulAction G S] [Finite S] (X : PointedGSpace.{u} G), C X →
    C (setSmash S X)
  cone : ∀ {X Y : PointedGSpace.{u} G} (f : X ⟶ Y), C X → C Y → C (PointedGSpace.cone f)
  point : ContainsPoints C

/-- The conditions for transfer maps hold for the classes on which homology with families is
defined. -/
theorem IsFamilyStable.isTransferStable {C : ObjectProperty (PointedGSpace.{u} G)}
    (hC : IsFamilyStable C) : IsTransferStable C :=
  ⟨hC.suspension, hC.line, fun _ _ _ X hX ↦ hC.relSmash _ X (isGCofibration_bot G) hX, hC.cone,
    hC.point⟩

/-- The class of all pointed `G`-spaces satisfies the conditions for transfer maps. -/
theorem isTransferStable_top : IsTransferStable (⊤ : ObjectProperty (PointedGSpace.{u} G)) :=
  isFamilyStable_top.isTransferStable

namespace IsTransferStable

variable {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsTransferStable C)
  {S T U : Type u} [MulAction G S] [MulAction G T] [MulAction G U] [Finite S] [Finite T] [Finite U]

/-- The object `S⁺ ∧ X` of `C`. -/
abbrev obj (S : Type u) [MulAction G S] [Finite S] (X : C.FullSubcategory) : C.FullSubcategory :=
  ⟨setSmash S X.obj, hC.smash S X.obj X.property⟩

/-- The map `S⁺ ∧ X → T⁺ ∧ X` as a morphism of `C`. -/
abbrev mapHom (f : S →[G] T) (X : C.FullSubcategory) : hC.obj S X ⟶ hC.obj T X :=
  ObjectProperty.homMk (SetSmash.map f X.obj)

/-- The map `S⁺ ∧ X → S⁺ ∧ Y` as a morphism of `C`. -/
abbrev mapRightHom (S : Type u) [MulAction G S] [Finite S] {X Y : C.FullSubcategory} (f : X ⟶ Y) :
    hC.obj S X ⟶ hC.obj S Y :=
  ObjectProperty.homMk (SetSmash.mapRight S f.hom)

/-- The projection `T⁺ ∧ X → S⁺ ∧ X` as a morphism of `C`. -/
abbrev projHom {f : S →[G] T} (hf : Function.Injective f) (X : C.FullSubcategory) :
    hC.obj T X ⟶ hC.obj S X :=
  ObjectProperty.homMk (SetSmash.proj hf X.obj)

end IsTransferStable

/-- **Additivity for disjoint unions of `G`-sets.** If `T` is the disjoint union of the images of
the injective maps `f` and `f'`, then the identity of `F(T⁺ ∧ X)` is the sum of the endomorphisms
given by the projections to the two parts. -/
theorem IsHalfExact.map_proj_add_map_proj {C : ObjectProperty (PointedGSpace.{u} G)}
    (hC : IsTransferStable C) {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟]
    {F : C.FullSubcategory ⥤ 𝒟} (hF : IsHalfExact F) {S S' T : Type u} [MulAction G S]
    [MulAction G S'] [MulAction G T] [Finite S] [Finite S'] [Finite T] {f : S →[G] T}
    {f' : S' →[G] T} (hf : Function.Injective f) (hf' : Function.Injective f')
    (h : IsCompl (range f) (range f')) (X : C.FullSubcategory) :
    F.map (hC.projHom hf X ≫ hC.mapHom f X) + F.map (hC.projHom hf' X ≫ hC.mapHom f' X) =
      𝟙 _ := by
  have hne : ∀ s s', f s ≠ f' s' := fun s s' ↦
    disjoint_iff_forall_ne.1 h.disjoint ⟨s, rfl⟩ ⟨s', rfl⟩
  have hcov : ∀ t, (∃ s, f s = t) ∨ ∃ s', f' s' = t := fun t ↦
    (h.sup_eq_top.symm ▸ mem_univ t : t ∈ range f ∪ range f')
  let i := hC.mapHom f X
  have h1 := hF.map_eq_add i (hC.projHom hf X) (hC.cone i.hom (hC.obj S X).property
    (hC.obj T X).property) (ObjectProperty.hom_ext _ (SetSmash.map_comp_proj hf X.obj))
    (hC.projHom hf' X ≫ hC.mapHom f' X) (𝟙 _) (.of_eq ?_) (Category.id_comp _) ?_
  · rw [← F.map_id, h1, add_comm]
  · change (SetSmash.proj hf' X.obj ≫ SetSmash.map f' X.obj) ≫ SetSmash.proj hf X.obj = _
    rw [Category.assoc, SetSmash.map_comp_proj_of_ne hf hne]
    exact hom_ext_apply fun _ ↦ rfl
  · -- The homotopy contracts the first summand in the cone and is constant on the second one.
    refine .trans ?_ (Homotopic.of_eq (Category.id_comp (coneIncl i.hom)).symm)
    classical
    let H : unitInterval → T → X.obj → PointedGSpace.cone i.hom := fun t z x ↦
      if z ∈ range f then conePoint i.hom (SetSmash.projFun f X.obj z x) t
        else (PointedGSpace.map (coneIncl i.hom)).1 (SetSmash.mk X.obj z x)
    have H1 : ∀ t s x, H t (f s) x = conePoint i.hom (SetSmash.mk X.obj s x) t := fun t s x ↦ by
      rw [← SetSmash.projFun_of_eq hf rfl]
      exact ite_eq_left (mem_range_self s)
    have H2 : ∀ t s' x, H t (f' s') x =
        (PointedGSpace.map (coneIncl i.hom)).1 (SetSmash.mk X.obj (f' s') x) := fun t s' x ↦
      ite_eq_right fun ⟨s, hs⟩ ↦ hne s s' hs
    refine SetSmash.homotopic_of H (fun z ↦ ?_) (fun g t z x ↦ ?_) (fun t z ↦ ?_) (fun z x ↦ ?_)
      fun z x ↦ ?_
    · obtain ⟨s, rfl⟩ | ⟨s', rfl⟩ := hcov z
      · exact ((continuous_conePoint i.hom).comp (((SetSmash.continuous_mk s).comp
          continuous_snd).prodMk continuous_fst)).congr fun p ↦ (H1 p.1 s p.2).symm
      · exact ((PointedGSpace.map (coneIncl i.hom)).1.continuous.comp
          ((SetSmash.continuous_mk (f' s')).comp continuous_snd)).congr
            fun p ↦ (H2 p.1 s' p.2).symm
    · obtain ⟨s, rfl⟩ | ⟨s', rfl⟩ := hcov z
      · rw [← f.map_smul, H1, H1, ← SetSmash.smul_mk]
        rfl
      · rw [← f'.map_smul, H2, H2, f'.map_smul, ← SetSmash.smul_mk]
        exact (PointedGSpace.map (coneIncl i.hom)).1.map_smul g _
    · obtain ⟨s, rfl⟩ | ⟨s', rfl⟩ := hcov z
      · rw [H1, SetSmash.mk_pt]
        exact conePoint_pt i.hom t
      · rw [H2, SetSmash.mk_pt]
        exact (PointedGSpace.map (coneIncl i.hom)).2
    · obtain ⟨s, rfl⟩ | ⟨s', rfl⟩ := hcov z
      · rw [H1, conePoint_zero]
        refine Eq.symm ((congrArg (PointedGSpace.map (SetSmash.map f' X.obj ≫ coneIncl i.hom)).1
          (SetSmash.proj_mk_of_forall_ne hf' (fun s' ↦ (hne s s').symm) x)).trans
            (PointedGSpace.map (SetSmash.map f' X.obj ≫ coneIncl i.hom)).2)
      · rw [H2]
        exact Eq.symm (congrArg (PointedGSpace.map (SetSmash.map f' X.obj ≫ coneIncl i.hom)).1
          (SetSmash.proj_mk_apply hf' s' x))
    · obtain ⟨s, rfl⟩ | ⟨s', rfl⟩ := hcov z
      · rw [H1, conePoint_one]
        rfl
      · rw [H2]

end TopComb
