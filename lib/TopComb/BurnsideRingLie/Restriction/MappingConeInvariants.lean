module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.ConeSequence
public import TopComb.EquivariantHomotopy.StableLocalization.TotalGroups
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Logic.Small.Basic

/-!
# Additive invariants for categories of pointed `G`-spaces with mapping cones

T. tom Dieck, *Transformation Groups*, IV(1.34), Exercise 7. Let `C` be a class of pointed
`G`-spaces.

* `PointedGSpace.IsCofibrationSequence f p`: the maps `X → Y → Z` are, up to a homotopy equivalence
  `C(f) ≃ Z` under `Y`, the sequence `X → Y → C(f)` of the mapping cone.
* `PointedGSpace.IsConeClass C`: `C` contains the point, and with `f : X → Y` the mapping cone.
* `MappingConeInvariant C A`: an additive invariant for `C` with values in `A`, a function `k` on
  `C` which is invariant under `G`-homotopy equivalence and satisfies `k(X) - k(Y) + k(Z) = 0` for
  cofibration sequences `X → Y → Z`.
* `ConeGroup C`: the universal additive invariant (`ConeGroup.existsUnique_lift`). It is small if
  the homotopy types in `C` form a small set (`ConeGroup.small`).
* `PointedGSpace.coneSusp`: the suspension `X ↦ C(X → *)`, with `k(ΣX) = -k(X)`
  (`MappingConeInvariant.k_susp`) and `ΣC(f) ≅ C(Σf)` (`PointedGSpace.suspCone`).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval

universe u v w

namespace TopComb

namespace PointedGSpace

variable {G : Type v} [Group G] {X Y Z : PointedGSpace.{u} G}

/-! ### Points of mapping cones -/

/-- The map `X → C(f)`, `x ↦ [x, t]`, for `t ∈ [0, 1]`. -/
def conePointHom (f : X ⟶ Y) (t : I) : X ⟶ cone f :=
  ⟨⟨⟨fun x => conePoint f x t, (continuous_conePoint f).comp
    (continuous_id.prodMk continuous_const)⟩, fun _ _ => rfl⟩, conePoint_pt f t⟩

theorem coneIncl_injective (f : X ⟶ Y) : Function.Injective (map (coneIncl f)).1 :=
  AdjunctionSpace.inr_injective

/-- The points of the open cylinder in `C(f)` are not in the image of `Y`. -/
theorem conePoint_ne_coneIncl (f : X ⟶ Y) {x : X} {t : I} (h : ¬(x = X.pt ∨ t = 0 ∨ t = 1))
    (y : Y) : conePoint f x t ≠ (map (coneIncl f)).1 y :=
  AdjunctionSpace.inl_ne_inr (A := ConeCylinder.ends X.pt) (x := (x, t)) h y

/-- The points of the open cylinder in `C(f)` are pairwise distinct. -/
theorem conePoint_inj (f : X ⟶ Y) {x x' : X} {t t' : I} (h : ¬(x = X.pt ∨ t = 0 ∨ t = 1))
    (h' : conePoint f x t = conePoint f x' t') : x = x' ∧ t = t' :=
  Prod.ext_iff.1 ((AdjunctionSpace.inl_eq_inl_iff (A := ConeCylinder.ends X.pt)
    (x := (x, t)) (x' := (x', t')) h).1 h')

/-- A point of `C(f)` lies in `Y` or in the open cylinder. -/
theorem cone_cases {f : X ⟶ Y} (z : cone f) : (∃ y, (map (coneIncl f)).1 y = z) ∨
    ∃ x t, ¬(x = X.pt ∨ t = 0 ∨ t = 1) ∧ conePoint f x t = z := by
  induction z using MappingCone.induction with
  | hcone x t =>
    by_cases h : x = X.pt ∨ t = 0 ∨ t = 1
    · exact .inl ⟨_, (MappingCone.cone_eq_of_mem _ _ h).symm⟩
    · exact .inr ⟨x, t, h, rfl⟩
  | hincl y => exact .inl ⟨y, rfl⟩

/-! ### Homotopy equivalences and cofibration sequences -/

/-- A pointed `G`-homotopy equivalence. -/
def IsHomotopyEquivalence (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, Homotopic (f ≫ g) (𝟙 X) ∧ Homotopic (g ≫ f) (𝟙 Y)

/-- `X` and `Y` have the same pointed `G`-homotopy type. -/
def HomotopyEquivalent (X Y : PointedGSpace.{u} G) : Prop :=
  ∃ f : X ⟶ Y, IsHomotopyEquivalence f

theorem isHomotopyEquivalence_of_iso (e : X ≅ Y) : IsHomotopyEquivalence e.hom :=
  ⟨e.inv, .of_eq e.hom_inv_id, .of_eq e.inv_hom_id⟩

theorem IsHomotopyEquivalence.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsHomotopyEquivalence f)
    (hg : IsHomotopyEquivalence g) : IsHomotopyEquivalence (f ≫ g) := by
  obtain ⟨f', hf₁, hf₂⟩ := hf
  obtain ⟨g', hg₁, hg₂⟩ := hg
  refine ⟨g' ≫ f', ?_, ?_⟩
  · have h := ((Homotopic.rfl' (f := f)).comp hg₁).comp (Homotopic.rfl' (f := f'))
    rw [Category.comp_id] at h
    simpa only [Category.assoc] using h.trans hf₁
  · have h := ((Homotopic.rfl' (f := g')).comp hf₂).comp (Homotopic.rfl' (f := g))
    rw [Category.comp_id] at h
    simpa only [Category.assoc] using h.trans hg₂

theorem HomotopyEquivalent.of_iso (e : X ≅ Y) : HomotopyEquivalent X Y :=
  ⟨e.hom, isHomotopyEquivalence_of_iso e⟩

theorem HomotopyEquivalent.refl (X : PointedGSpace.{u} G) : HomotopyEquivalent X X :=
  .of_iso (Iso.refl X)

theorem HomotopyEquivalent.symm (h : HomotopyEquivalent X Y) : HomotopyEquivalent Y X := by
  obtain ⟨f, g, h₁, h₂⟩ := h
  exact ⟨g, f, h₂, h₁⟩

theorem HomotopyEquivalent.trans (h : HomotopyEquivalent X Y) (h' : HomotopyEquivalent Y Z) :
    HomotopyEquivalent X Z := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨f ≫ g, hf.comp hg⟩

/-- **A cofibration sequence** `X → Y → Z`: there is a homotopy equivalence `C(f) → Z` whose
composition with `P(f) : Y → C(f)` is homotopic to `p`. -/
def IsCofibrationSequence (f : X ⟶ Y) (p : Y ⟶ Z) : Prop :=
  ∃ e : cone f ⟶ Z, IsHomotopyEquivalence e ∧ Homotopic (coneIncl f ≫ e) p

theorem isCofibrationSequence_coneIncl (f : X ⟶ Y) : IsCofibrationSequence f (coneIncl f) :=
  ⟨𝟙 _, isHomotopyEquivalence_of_iso (Iso.refl _), .of_eq (Category.comp_id _)⟩

/-! ### The point and the suspension -/

theorem HomotopyEquivalent.of_subsingleton (X Y : PointedGSpace.{u} G) [Subsingleton X]
    [Subsingleton Y] : HomotopyEquivalent X Y :=
  .of_iso ⟨constHom X Y, constHom Y X, hom_ext_apply fun _ => Subsingleton.elim (α := X) _ _,
    hom_ext_apply fun _ => Subsingleton.elim (α := Y) _ _⟩

/-- **The suspension** `ΣX = C(X → *)`. -/
def coneSusp : PointedGSpace.{u} G ⥤ PointedGSpace.{u} G where
  obj X := cone (constHom X (point G))
  map a := coneMap _ _ a (𝟙 _) rfl
  map_id _ := cone_hom_ext _ (fun _ _ => rfl) fun _ => rfl
  map_comp _ _ := cone_hom_ext _ (fun _ _ => rfl) fun _ => rfl

/-- The point `[x, t]` of the suspension `ΣX`. -/
def suspPt (X : PointedGSpace.{u} G) (x : X) (t : I) : coneSusp.obj X :=
  conePoint (constHom X (point G)) x t

theorem suspPt_eq_pt {x : X} {t : I} (h : x = X.pt ∨ t = 0 ∨ t = 1) :
    suspPt X x t = (coneSusp.obj X).pt := by
  rcases h with rfl | rfl | rfl
  · exact conePoint_pt _ _
  · exact conePoint_zero _ _
  · exact conePoint_one _ _

theorem continuous_suspPt : Continuous fun p : X × I => suspPt X p.1 p.2 :=
  continuous_conePoint _

theorem suspPt_surjective (z : coneSusp.obj X) : ∃ x t, suspPt X x t = z := by
  refine MappingCone.induction (hx₀ := X.smul_pt) (f := map (constHom X (point G)))
    (p := fun z => ∃ x t, suspPt X x t = z) (fun x t => ⟨x, t, rfl⟩) (fun _ => ?_) z
  exact ⟨X.pt, 0, suspPt_eq_pt (.inl rfl)⟩

theorem map_susp_suspPt (f : X ⟶ Y) (x : X) (t : I) :
    (map (coneSusp.map f)).1 (suspPt X x t) = suspPt Y ((map f).1 x) t := rfl

/-- Pointed `G`-maps out of the suspension. -/
def suspDesc (F : X → I → Y) (hF : Continuous fun p : X × I => F p.1 p.2)
    (hG : ∀ (g : G) x t, F (g • x) t = g • F x t)
    (h : ∀ x t, x = X.pt ∨ t = 0 ∨ t = 1 → F x t = Y.pt) : coneSusp.obj X ⟶ Y :=
  MappingCone.desc X.smul_pt (map (constHom X (point G))) F (fun _ => Y.pt)
    (fun _ => h _ _ (.inr (.inl rfl))) (fun _ => h _ _ (.inl rfl))
    (fun _ => h _ _ (.inr (.inr rfl))) hF continuous_const hG (fun g _ => (Y.smul_pt g).symm) rfl

theorem suspDesc_suspPt (F : X → I → Y) (hF : Continuous fun p : X × I => F p.1 p.2)
    (hG : ∀ (g : G) x t, F (g • x) t = g • F x t)
    (h : ∀ x t, x = X.pt ∨ t = 0 ∨ t = 1 → F x t = Y.pt) (x : X) (t : I) :
    (map (suspDesc F hF hG h)).1 (suspPt X x t) = F x t := rfl

/-- Morphisms on a suspension are equal if they agree on the points `[x, t]`. -/
theorem susp_hom_ext {f f' : coneSusp.obj X ⟶ Y}
    (h : ∀ x t, (map f).1 (suspPt X x t) = (map f').1 (suspPt X x t)) : f = f' :=
  hom_ext_apply fun z => by
    obtain ⟨x, t, rfl⟩ := suspPt_surjective z
    exact h x t

/-- The suspensions of homotopic maps are homotopic. -/
theorem Homotopic.susp {f f' : X ⟶ Y} (h : Homotopic f f') :
    Homotopic (coneSusp.map f) (coneSusp.map f') := by
  obtain ⟨K, hK⟩ := h
  refine cone_homotopic_of (constHom X (point G)) (B := PointedGSpace.coneSusp.obj Y)
    (fun s x t => suspPt Y (K (s, x)) t) (fun _ _ => (PointedGSpace.coneSusp.obj Y).pt) ?_
    continuous_const (fun g s x t => congrArg (suspPt Y · t) (K.map_smul s g x))
    (fun g _ _ => ((PointedGSpace.coneSusp.obj Y).smul_pt g).symm) (fun _ => rfl)
    (fun _ _ => suspPt_eq_pt (.inr (.inl rfl))) (fun s _ => suspPt_eq_pt (.inl (hK s)))
    (fun _ _ => suspPt_eq_pt (.inr (.inr rfl)))
    (fun x t => congrArg (suspPt Y · t) (K.apply_zero x))
    (fun x t => congrArg (suspPt Y · t) (K.apply_one x)) (fun _ => rfl) (fun _ => rfl)
  exact continuous_suspPt.comp ((K.continuous.comp (continuous_fst.prodMk
    (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))

theorem IsHomotopyEquivalence.susp {f : X ⟶ Y} (h : IsHomotopyEquivalence f) :
    IsHomotopyEquivalence (coneSusp.map f) := by
  obtain ⟨g, h₁, h₂⟩ := h
  refine ⟨PointedGSpace.coneSusp.map g, ?_, ?_⟩
  · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact h₁.susp
  · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact h₂.susp

theorem HomotopyEquivalent.susp (h : HomotopyEquivalent X Y) :
    HomotopyEquivalent (coneSusp.obj X) (coneSusp.obj Y) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨_, hf.susp⟩

/-! ### The suspension of a mapping cone -/

/-- The map `C(f) → C(Σf)`, `[x, s] ↦ [[x, t], s]`, `y ↦ [y, t]`, for `t ∈ [0, 1]`. -/
def coneToSuspCone (f : X ⟶ Y) (t : I) : cone f ⟶ cone (coneSusp.map f) :=
  have h : ∀ y, y = Y.pt → (map (coneIncl (coneSusp.map f))).1 (suspPt Y y t) =
      (cone (coneSusp.map f)).pt := fun _ hy =>
    (congrArg (map (coneIncl (coneSusp.map f))).1 (suspPt_eq_pt (.inl hy))).trans
      (map (coneIncl (coneSusp.map f))).2
  MappingCone.desc X.smul_pt (map f) (fun x s => conePoint (coneSusp.map f) (suspPt X x t) s)
    (fun y => (map (coneIncl (coneSusp.map f))).1 (suspPt Y y t))
    (fun _ => (conePoint_zero _ _).trans (h _ rfl).symm)
    (fun s => (congrArg (conePoint (coneSusp.map f) · s) (suspPt_eq_pt (.inl rfl))).trans
      ((conePoint_pt _ _).trans (h _ rfl).symm))
    (fun _ => conePoint_one _ _)
    ((continuous_conePoint _).comp ((continuous_suspPt.comp
      (continuous_fst.prodMk continuous_const)).prodMk continuous_snd))
    ((map (coneIncl (coneSusp.map f))).1.continuous.comp
      (continuous_suspPt.comp (continuous_id.prodMk continuous_const)))
    (fun _ _ _ => rfl) (fun _ _ => rfl) (h _ rfl)

/-- The map `ΣC(f) → C(Σf)`, `[[x, s], t] ↦ [[x, t], s]`, `[y, t] ↦ [y, t]`. -/
def suspConeHom (f : X ⟶ Y) : coneSusp.obj (cone f) ⟶ cone (coneSusp.map f) :=
  suspDesc (fun z t => (map (coneToSuspCone f t)).1 z)
    (by
      have h : Continuous fun p : I × cone f => (map (coneToSuspCone f p.1)).1 p.2 := by
        refine (MappingCone.continuous_prod_iff _ _).2 ⟨?_, ?_⟩
        · exact (continuous_conePoint _).comp ((continuous_suspPt.comp
            ((continuous_fst.comp continuous_snd).prodMk continuous_fst)).prodMk
              (continuous_snd.comp continuous_snd))
        · exact (map (coneIncl (coneSusp.map f))).1.continuous.comp
            (continuous_suspPt.comp continuous_swap)
      exact h.comp continuous_swap)
    (fun g z t => (map (coneToSuspCone f t)).1.map_smul g z)
    (by
      rintro z t (rfl | ht)
      · exact (map (coneToSuspCone f t)).2
      · refine congrArg (fun k : cone f ⟶ cone (coneSusp.map f) => (map k).1 z)
          (cone_hom_ext f (f₀ := coneToSuspCone f t) (f₁ := constHom _ _) (fun x s => ?_)
            fun y => ?_)
        · exact (congrArg (conePoint (coneSusp.map f) · s) (suspPt_eq_pt (.inr ht))).trans
            (conePoint_pt _ _)
        · exact (congrArg (map (coneIncl (coneSusp.map f))).1 (suspPt_eq_pt (.inr ht))).trans
            (map (coneIncl (coneSusp.map f))).2)

/-- The map `ΣX → ΣC(f)`, `[x, t] ↦ [[x, s], t]`, for `s ∈ [0, 1]`. -/
def suspToSuspCone (f : X ⟶ Y) (s : I) : coneSusp.obj X ⟶ coneSusp.obj (cone f) :=
  suspDesc (fun x t => suspPt (cone f) (conePoint f x s) t)
    (continuous_suspPt.comp (((continuous_conePoint f).comp
      (continuous_fst.prodMk continuous_const)).prodMk continuous_snd))
    (fun _ _ _ => rfl) fun _ _ h =>
      suspPt_eq_pt (h.imp (fun h => (congrArg (conePoint f · s) h).trans (conePoint_pt f s)) id)

/-- The map `C(Σf) → ΣC(f)`, `[[x, t], s] ↦ [[x, s], t]`, `[y, t] ↦ [y, t]`. -/
def coneSuspHom (f : X ⟶ Y) : cone (coneSusp.map f) ⟶ coneSusp.obj (cone f) :=
  MappingCone.desc (coneSusp.obj X).smul_pt (map (coneSusp.map f))
    (fun u s => (map (suspToSuspCone f s)).1 u) (map (coneSusp.map (coneIncl f))).1
    (fun u => by
      obtain ⟨x, t, rfl⟩ := suspPt_surjective u
      exact (suspPt_eq_pt (.inl (conePoint_zero f x))).trans
        (map (coneSusp.map (coneIncl f))).2.symm)
    (fun s => (map (suspToSuspCone f s)).2.trans (map (coneSusp.map (coneIncl f))).2.symm)
    (fun u => by
      obtain ⟨x, t, rfl⟩ := suspPt_surjective u
      exact congrArg (suspPt (cone f) · t) (conePoint_one f x))
    (by
      have h : Continuous fun p : I × coneSusp.obj X => (map (suspToSuspCone f p.1)).1 p.2 := by
        refine (MappingCone.continuous_prod_iff _ _).2 ⟨?_, continuous_const⟩
        exact continuous_suspPt.comp (((continuous_conePoint f).comp
          ((continuous_fst.comp continuous_snd).prodMk continuous_fst)).prodMk
            (continuous_snd.comp continuous_snd))
      exact h.comp continuous_swap)
    (map (coneSusp.map (coneIncl f))).1.continuous
    (fun g u s => (map (suspToSuspCone f s)).1.map_smul g u)
    (map (coneSusp.map (coneIncl f))).1.map_smul (map (coneSusp.map (coneIncl f))).2

/-- **The suspension of a mapping cone**: `ΣC(f) ≅ C(Σf)`. -/
def suspCone (f : X ⟶ Y) : coneSusp.obj (cone f) ≅ cone (coneSusp.map f) where
  hom := suspConeHom f
  inv := coneSuspHom f
  hom_inv_id := susp_hom_ext fun z t => by
    induction z using MappingCone.induction <;> rfl
  inv_hom_id := cone_hom_ext _
    (fun u s => by
      obtain ⟨x, t, rfl⟩ := suspPt_surjective u
      rfl)
    fun u => by
      obtain ⟨y, t, rfl⟩ := suspPt_surjective u
      rfl

/-- The suspension of a cofibration sequence is a cofibration sequence. -/
theorem IsCofibrationSequence.susp {f : X ⟶ Y} {p : Y ⟶ Z} (h : IsCofibrationSequence f p) :
    IsCofibrationSequence (coneSusp.map f) (coneSusp.map p) := by
  obtain ⟨e, he, hp⟩ := h
  refine ⟨(suspCone f).inv ≫ PointedGSpace.coneSusp.map e,
    (isHomotopyEquivalence_of_iso (suspCone f).symm).comp he.susp, ?_⟩
  rw [← Category.assoc]
  have h : coneIncl (PointedGSpace.coneSusp.map f) ≫ (suspCone f).inv =
      PointedGSpace.coneSusp.map (coneIncl f) := hom_ext_apply fun _ => rfl
  rw [h, ← Functor.map_comp]
  exact hp.susp

end PointedGSpace

open PointedGSpace

/-! ### Additive invariants -/

variable {G : Type v} [Group G]

/-- **A class of pointed `G`-spaces with mapping cones** (tom Dieck IV(1.34), Exercise 7): it
contains the one-point space, and with a pointed `G`-map `f : X → Y` between its objects the mapping
cone `C(f)`. -/
structure PointedGSpace.IsConeClass (C : ObjectProperty (PointedGSpace.{u} G)) : Prop where
  point : C (PointedGSpace.point G)
  cone : ∀ {X Y : PointedGSpace.{u} G} (f : X ⟶ Y), C X → C Y → C (PointedGSpace.cone f)

/-- The suspension of an object of `C` belongs to `C`. -/
theorem PointedGSpace.IsConeClass.susp {C : ObjectProperty (PointedGSpace.{u} G)}
    (hC : IsConeClass C) {X : PointedGSpace.{u} G} (hX : C X) : C (coneSusp.obj X) :=
  hC.cone _ hX hC.point

/-- **An additive invariant** for a class `C` of pointed `G`-spaces with values in the abelian group
`A` (tom Dieck IV(1.34), Exercise 7): (i) `k(X) = k(Y)` if `X` and `Y` are `G`-homotopy equivalent,
(ii) `k(X) - k(Y) + k(Z) = 0` for every cofibration sequence `X → Y → Z`. -/
structure MappingConeInvariant (C : ObjectProperty (PointedGSpace.{u} G)) (A : Type w)
    [AddCommGroup A] where
  /-- The invariant. -/
  k : C.FullSubcategory → A
  k_congr : ∀ {X Y : C.FullSubcategory}, HomotopyEquivalent X.obj Y.obj → k X = k Y
  k_sequence : ∀ {X Y Z : C.FullSubcategory} (f : X.obj ⟶ Y.obj) (p : Y.obj ⟶ Z.obj),
    IsCofibrationSequence f p → k X - k Y + k Z = 0

namespace MappingConeInvariant

variable {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type w} [AddCommGroup A]
  (K : MappingConeInvariant C A)

/-- The restriction of an invariant to a smaller class. -/
def restrict {C' : ObjectProperty (PointedGSpace.{u} G)} (h : ∀ X, C' X → C X) :
    MappingConeInvariant C' A where
  k X := K.k ⟨X.obj, h _ X.property⟩
  k_congr hXY := K.k_congr hXY
  k_sequence f p h := K.k_sequence f p h

/-- The composition with a homomorphism of groups. -/
def comp {B : Type*} [AddCommGroup B] (φ : A →+ B) : MappingConeInvariant C B where
  k X := φ (K.k X)
  k_congr h := congrArg φ (K.k_congr h)
  k_sequence f p h := by rw [← map_sub, ← map_add, K.k_sequence f p h, map_zero]

/-- One-point spaces have the invariant `0`. -/
theorem k_of_subsingleton (X : C.FullSubcategory) [Subsingleton X.obj] : K.k X = 0 := by
  have h := K.k_sequence (X := X) (Y := X) (Z := X) (𝟙 _) (𝟙 _) (by
    have := subsingleton_cone (𝟙 X.obj)
    obtain ⟨e, he⟩ := HomotopyEquivalent.of_subsingleton (cone (𝟙 X.obj)) X.obj
    exact ⟨e, he, .of_eq (hom_ext_apply fun _ => Subsingleton.elim (α := X.obj) _ _)⟩)
  rwa [sub_self, zero_add] at h

/-- **`k(ΣX) = -k(X)`.** -/
theorem k_susp (hC : IsConeClass C) (X : C.FullSubcategory) :
    K.k ⟨coneSusp.obj X.obj, hC.susp X.property⟩ = -K.k X := by
  have h := K.k_sequence (X := X) (Y := ⟨point G, hC.point⟩) (Z := ⟨_, hC.susp X.property⟩)
    _ _ (isCofibrationSequence_coneIncl (constHom X.obj (point G)))
  have : Subsingleton (point.{u} G) := inferInstance
  rw [K.k_of_subsingleton ⟨point G, hC.point⟩, sub_zero] at h
  exact (neg_eq_of_add_eq_zero_right h).symm

end MappingConeInvariant

/-! ### The universal additive invariant -/

/-- The relations between the generators `[X]`, `X ∈ C`, of the group `K(C)`. -/
def coneRelations (C : ObjectProperty (PointedGSpace.{u} G)) :
    Set (FreeAbelianGroup C.FullSubcategory) :=
  {r | (∃ X Y : C.FullSubcategory, HomotopyEquivalent X.obj Y.obj ∧ r = .of X - .of Y) ∨
    ∃ (X Y Z : C.FullSubcategory) (f : X.obj ⟶ Y.obj) (p : Y.obj ⟶ Z.obj),
      IsCofibrationSequence f p ∧ r = .of X - .of Y + .of Z}

/-- **The group `K(C)`** of the universal additive invariant of a class `C` of pointed
`G`-spaces. -/
def ConeGroup (C : ObjectProperty (PointedGSpace.{u} G)) : Type max v (u + 1) :=
  FreeAbelianGroup C.FullSubcategory ⧸ AddSubgroup.closure (coneRelations C)

namespace ConeGroup

variable (C : ObjectProperty (PointedGSpace.{u} G)) {A : Type w} [AddCommGroup A]

instance : AddCommGroup (ConeGroup C) :=
  inferInstanceAs (AddCommGroup (FreeAbelianGroup C.FullSubcategory ⧸ _))

/-- **The universal additive invariant** `k : C → K(C)`. -/
def univ : MappingConeInvariant C (ConeGroup C) where
  k X := QuotientAddGroup.mk (.of X)
  k_congr {X Y} h := by
    refine sub_eq_zero.1 ?_
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (.inl ⟨X, Y, h, rfl⟩))
  k_sequence {X Y Z} f p h := (QuotientAddGroup.eq_zero_iff _).2
    (AddSubgroup.subset_closure (.inr ⟨X, Y, Z, f, p, h, rfl⟩))

variable {C}

/-- Homomorphisms on `K(C)` are determined by the values on the classes `k(X)`. -/
theorem hom_ext {φ ψ : ConeGroup C →+ A} (h : ∀ X, φ ((univ C).k X) = ψ ((univ C).k X)) :
    φ = ψ :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ h)

/-- The homomorphism `K(C) → A`, `k(X) ↦ a(X)`, of an additive invariant `a`. -/
def lift (K : MappingConeInvariant C A) : ConeGroup C →+ A :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift K.k) ((AddSubgroup.closure_le _).2 (by
    rintro _ (⟨X, Y, h, rfl⟩ | ⟨X, Y, Z, f, p, h, rfl⟩)
    · change FreeAbelianGroup.lift K.k _ = 0
      rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, K.k_congr h,
        sub_self]
    · change FreeAbelianGroup.lift K.k _ = 0
      rw [map_add, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of, K.k_sequence f p h]))

@[simp]
theorem lift_univ (K : MappingConeInvariant C A) (X : C.FullSubcategory) :
    lift K ((univ C).k X) = K.k X := FreeAbelianGroup.lift_apply_of _ _

/-- **The universal property** of `(K(C), k)`: every additive invariant for `C` is `φ ∘ k` for a
unique homomorphism `φ : K(C) → A`. -/
theorem existsUnique_lift (K : MappingConeInvariant C A) :
    ∃! φ : ConeGroup C →+ A, ∀ X, φ ((univ C).k X) = K.k X :=
  ⟨lift K, lift_univ K, fun _ h => hom_ext fun X => (h X).trans (lift_univ K X).symm⟩

/-- The homomorphism `K(C') → K(C)` of an inclusion of classes, `k(X) ↦ k(X)`. -/
def inclusion {C' : ObjectProperty (PointedGSpace.{u} G)} (h : ∀ X, C' X → C X) :
    ConeGroup C' →+ ConeGroup C := lift ((univ C).restrict h)

theorem inclusion_univ {C' : ObjectProperty (PointedGSpace.{u} G)} (h : ∀ X, C' X → C X)
    (X : C'.FullSubcategory) :
    inclusion h ((univ C').k X) = (univ C).k ⟨X.obj, h _ X.property⟩ := lift_univ _ X

variable (C) in
/-- The pointed `G`-homotopy types of the objects of `C`. -/
def homotopyTypeSetoid : Setoid C.FullSubcategory where
  r X Y := HomotopyEquivalent X.obj Y.obj
  iseqv := ⟨fun X => .refl X.obj, .symm, .trans⟩

/-- **If the homotopy types of the objects of `C` form a set, so does `K(C)`**: for a small set
(in the universe `w`) of homotopy types the group `K(C)` is small. -/
theorem small [Small.{w} (Quotient (homotopyTypeSetoid C))] : Small.{w} (ConeGroup C) := by
  let Q := Shrink.{w} (Quotient (homotopyTypeSetoid C))
  let φ : FreeAbelianGroup Q →+ ConeGroup C := FreeAbelianGroup.lift fun q =>
    (univ C).k ((equivShrink _).symm q).out
  refine small_of_surjective (f := φ) ?_
  rw [← AddMonoidHom.range_eq_top, ← top_le_iff]
  have h : ∀ X, (univ C).k X ∈ φ.range := fun X =>
    ⟨.of (equivShrink _ (Quotient.mk (homotopyTypeSetoid C) X)), by
      rw [FreeAbelianGroup.lift_apply_of, Equiv.symm_apply_apply]
      exact (univ C).k_congr (Quotient.exact (s := homotopyTypeSetoid C) (Quotient.out_eq _))⟩
  rintro x -
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  induction y using FreeAbelianGroup.induction_on with
  | zero => exact φ.range.zero_mem
  | of X => exact h X
  | neg X _ => exact φ.range.neg_mem (h X)
  | add y z hy hz => exact φ.range.add_mem hy hz

end ConeGroup

end TopComb
