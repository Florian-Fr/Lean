module

public import TopComb.BurnsideRingLie.Restriction.MappingConeInvariants
public import Mathlib.Algebra.Ring.Defs

/-!
# The smash product on the universal additive invariant

T. tom Dieck, *Transformation Groups*, IV(1.34), Exercise 7. Let `C` be a class of locally compact
pointed `G`-spaces with mapping cones which contains `S⁰` and is closed under the smash product
(`PointedGSpace.IsSmashClass C`). Then `k(X) k(Y) = k(X ∧ Y)` is a well-defined product on `K(C)`
which turns `K(C)` into a commutative ring (`ConeGroup.commRing`, `ConeGroup.univ_mul_univ`).

The smash product is the quotient `X × Y / X ∨ Y` in the category of topological spaces. For locally
compact spaces it is associative (`PointedGSpace.smashAssoc`), and `S ∧ C(f) ≅ C(S ∧ f)`
(`PointedGSpace.smashConeIso`).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval

universe u v

namespace TopComb

namespace PointedGSpace

variable {G : Type v} [Group G] {X X' Y Y' Z W : PointedGSpace.{u} G}

/-! ### The smash product -/

/-- The smash product `X ∧ Y = X × Y / X ∨ Y`. -/
def smashProd (X Y : PointedGSpace.{u} G) : PointedGSpace.{u} G :=
  ⟨Smash X.smul_pt Y.smul_pt, Smash.base, Smash.smul_base⟩

/-- The point `x ∧ y`. -/
def smashPt (x : X) (y : Y) : smashProd X Y := Smash.mk (hx₀ := X.smul_pt) (hy₀ := Y.smul_pt) x y

theorem smashPt_eq_pt {x : X} {y : Y} (h : x = X.pt ∨ y = Y.pt) :
    smashPt x y = (smashProd X Y).pt := Collapse.mk_of_mem h

theorem continuous_smashPt : Continuous fun p : X × Y => smashPt p.1 p.2 := Collapse.continuous_mk

theorem smashPt_surjective (z : smashProd X Y) : ∃ x y, smashPt x y = z := by
  rcases Collapse.mk_or_pt z with ⟨p, h⟩ | h
  · exact ⟨p.1, p.2, h⟩
  · exact ⟨X.pt, Y.pt, (smashPt_eq_pt (.inl rfl)).trans h.symm⟩

/-- Pointed `G`-maps out of a smash product. -/
def smashDesc (F : X → Y → Z) (hF : Continuous fun p : X × Y => F p.1 p.2)
    (hG : ∀ (g : G) x y, F (g • x) (g • y) = g • F x y)
    (h : ∀ x y, x = X.pt ∨ y = Y.pt → F x y = Z.pt) : smashProd X Y ⟶ Z :=
  Smash.desc X.smul_pt Y.smul_pt Z.smul_pt F hF hG (fun _ => h _ _ (.inl rfl))
    fun _ => h _ _ (.inr rfl)

theorem smashDesc_smashPt (F : X → Y → Z) (hF : Continuous fun p : X × Y => F p.1 p.2)
    (hG : ∀ (g : G) x y, F (g • x) (g • y) = g • F x y)
    (h : ∀ x y, x = X.pt ∨ y = Y.pt → F x y = Z.pt) (x : X) (y : Y) :
    (map (smashDesc F hF hG h)).1 (smashPt x y) = F x y := rfl

theorem smash_hom_ext {f f' : smashProd X Y ⟶ Z}
    (h : ∀ x y, (map f).1 (smashPt x y) = (map f').1 (smashPt x y)) : f = f' :=
  Smash.map_ext (hs₀ := X.smul_pt) (hx₀ := Y.smul_pt) h

/-- A function on `W × (X ∧ Y)` is continuous if it is continuous on `W × (X × Y)`, for a locally
compact space `W`. -/
theorem continuous_prod_smash {W T : Type*} [TopologicalSpace W] [LocallyCompactSpace W]
    [TopologicalSpace T] {F : W × smashProd X Y → T}
    (h : Continuous fun p : W × (X × Y) => F (p.1, smashPt p.2.1 p.2.2)) : Continuous F :=
  AdjunctionSpace.continuous_prod_iff.2 ⟨h, by
    have h' : Continuous fun p : W × PUnit.{u + 1} => F (p.1, smashPt X.pt Y.pt) :=
      h.comp (continuous_fst.prodMk (continuous_const (y := (X.pt, Y.pt))))
    rw [smashPt_eq_pt (.inl rfl)] at h'
    exact h'⟩

/-- The map `a ∧ b`. -/
def smashMor (a : X ⟶ X') (b : Y ⟶ Y') : smashProd X Y ⟶ smashProd X' Y' :=
  smashDesc (fun x y => smashPt ((map a).1 x) ((map b).1 y))
    (continuous_smashPt.comp (((map a).1.continuous.comp continuous_fst).prodMk
      ((map b).1.continuous.comp continuous_snd)))
    (fun g x y => congrArg₂ smashPt ((map a).1.map_smul g x) ((map b).1.map_smul g y))
    fun _ _ h => smashPt_eq_pt (h.imp (fun h => (congrArg (map a).1 h).trans (map a).2)
      fun h => (congrArg (map b).1 h).trans (map b).2)

theorem smashMor_id : smashMor (𝟙 X) (𝟙 Y) = 𝟙 (smashProd X Y) := smash_hom_ext fun _ _ => rfl

theorem smashMor_comp {X'' Y'' : PointedGSpace.{u} G} (a : X ⟶ X') (a' : X' ⟶ X'') (b : Y ⟶ Y')
    (b' : Y' ⟶ Y'') : smashMor (a ≫ a') (b ≫ b') = smashMor a b ≫ smashMor a' b' :=
  smash_hom_ext fun _ _ => rfl

theorem Homotopic.smashMor {a a' : X ⟶ X'} {b b' : Y ⟶ Y'} (h : Homotopic a a')
    (h' : Homotopic b b') : Homotopic (smashMor a b) (smashMor a' b') := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨L, hL⟩ := h'
  refine Smash.homotopic_of (hs₀ := X.smul_pt) (hx₀ := Y.smul_pt)
    (PointedGSpace.smashProd X' Y').smul_pt (fun t x y => smashPt (K (t, x)) (L (t, y))) ?_
    (fun g t x y => congrArg₂ smashPt (K.map_smul t g x) (L.map_smul t g y))
    (fun t _ => smashPt_eq_pt (.inl (hK t))) (fun t _ => smashPt_eq_pt (.inr (hL t)))
    (fun x y => congrArg₂ smashPt (K.apply_zero x) (L.apply_zero y))
    fun x y => congrArg₂ smashPt (K.apply_one x) (L.apply_one y)
  exact continuous_smashPt.comp ((K.continuous.comp (continuous_fst.prodMk
    (continuous_fst.comp continuous_snd))).prodMk (L.continuous.comp (continuous_fst.prodMk
      (continuous_snd.comp continuous_snd))))

theorem IsHomotopyEquivalence.smashMor {a : X ⟶ X'} {b : Y ⟶ Y'} (ha : IsHomotopyEquivalence a)
    (hb : IsHomotopyEquivalence b) : IsHomotopyEquivalence (smashMor a b) := by
  obtain ⟨a', h₁, h₂⟩ := ha
  obtain ⟨b', h₃, h₄⟩ := hb
  refine ⟨PointedGSpace.smashMor a' b', ?_, ?_⟩
  · rw [← smashMor_comp, ← smashMor_id]
    exact h₁.smashMor h₃
  · rw [← smashMor_comp, ← smashMor_id]
    exact h₂.smashMor h₄

theorem HomotopyEquivalent.smash (h : HomotopyEquivalent X X') (h' : HomotopyEquivalent Y Y') :
    HomotopyEquivalent (smashProd X Y) (smashProd X' Y') := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨_, hf.smashMor hg⟩

/-- `X ∧ Y ≅ Y ∧ X`. -/
def smashComm (X Y : PointedGSpace.{u} G) : smashProd X Y ≅ smashProd Y X where
  hom := smashDesc (fun x y => smashPt y x) (continuous_smashPt.comp continuous_swap)
    (fun _ _ _ => rfl) fun _ _ h => smashPt_eq_pt h.symm
  inv := smashDesc (fun y x => smashPt x y) (continuous_smashPt.comp continuous_swap)
    (fun _ _ _ => rfl) fun _ _ h => smashPt_eq_pt h.symm
  hom_inv_id := smash_hom_ext fun _ _ => rfl
  inv_hom_id := smash_hom_ext fun _ _ => rfl

/-- The function `(x ∧ y, z) ↦ x ∧ (y ∧ z)`, for a fixed point `z`. -/
def smashAssocFun (z : Z) : smashProd X Y → smashProd X (smashProd Y Z) :=
  Quot.lift (Sum.elim (fun p : X × Y => smashPt p.1 (smashPt p.2 z))
    fun _ => (smashProd X (smashProd Y Z)).pt) (by
      rintro _ _ ⟨⟨⟨x, y⟩, h⟩⟩
      exact smashPt_eq_pt (h.imp id fun h => smashPt_eq_pt (.inl h)))

theorem smashAssocFun_smashPt (z : Z) (x : X) (y : Y) :
    smashAssocFun z (smashPt x y) = smashPt x (smashPt y z) := rfl

/-- The map `(X ∧ Y) ∧ Z → X ∧ (Y ∧ Z)`, for a locally compact space `Z`. -/
def smashAssocHom (X Y Z : PointedGSpace.{u} G) [LocallyCompactSpace Z] :
    smashProd (smashProd X Y) Z ⟶ smashProd X (smashProd Y Z) :=
  smashDesc (fun u z => smashAssocFun z u)
    (by
      have h : Continuous fun p : Z × smashProd X Y => smashAssocFun p.1 p.2 :=
        continuous_prod_smash (continuous_smashPt.comp ((continuous_fst.comp continuous_snd).prodMk
          (continuous_smashPt.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst))))
      exact h.comp continuous_swap)
    (fun g u z => by
      obtain ⟨x, y, rfl⟩ := smashPt_surjective u
      rfl)
    (by
      rintro u z (rfl | rfl)
      · rfl
      · obtain ⟨x, y, rfl⟩ := smashPt_surjective u
        exact smashPt_eq_pt (.inr (smashPt_eq_pt (.inr rfl))))

/-- **Associativity**: `(X ∧ Y) ∧ Z ≅ X ∧ (Y ∧ Z)` for locally compact spaces `X` and `Z`. -/
def smashAssoc (X Y Z : PointedGSpace.{u} G) [LocallyCompactSpace X] [LocallyCompactSpace Z] :
    smashProd (smashProd X Y) Z ≅ smashProd X (smashProd Y Z) where
  hom := smashAssocHom X Y Z
  inv := (smashComm X (smashProd Y Z)).hom ≫ smashMor (smashComm Y Z).hom (𝟙 X) ≫
    smashAssocHom Z Y X ≫ (smashComm Z (smashProd Y X)).hom ≫ smashMor (smashComm Y X).hom (𝟙 Z)
  hom_inv_id := smash_hom_ext fun u z => by
    obtain ⟨x, y, rfl⟩ := smashPt_surjective u
    rfl
  inv_hom_id := smash_hom_ext fun x u => by
    obtain ⟨y, z, rfl⟩ := smashPt_surjective u
    rfl

variable (G) in
/-- The sphere `S⁰`: two fixed points. -/
def sphereZero : PointedGSpace.{u} G where
  carrier := PUnit.{u + 1} ⊕ PUnit.{u + 1}
  mulAction := { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  pt := .inr PUnit.unit
  smul_pt _ := rfl

/-- `S⁰ ∧ X ≅ X`. -/
def sphereZeroSmash (X : PointedGSpace.{u} G) : smashProd (sphereZero G) X ≅ X where
  hom := smashDesc (X := sphereZero G) (Sum.elim (fun _ x => x) fun _ _ => X.pt)
    (by
      have h : Continuous fun p : X × (PUnit.{u + 1} ⊕ PUnit.{u + 1}) =>
          (Sum.elim (fun _ x => x) fun _ _ => X.pt : PUnit.{u + 1} ⊕ PUnit.{u + 1} → X → X)
            p.2 p.1 := continuous_prod_sum_iff.2 ⟨continuous_fst, continuous_const⟩
      exact h.comp continuous_swap)
    (by
      rintro g (_ | _) x
      · rfl
      · exact (X.smul_pt g).symm)
    (by
      rintro (_ | _) x (h | h)
      · cases h
      · exact h
      · rfl
      · rfl)
  inv := ⟨⟨⟨fun x => smashPt (X := sphereZero G) (.inl PUnit.unit) x,
    continuous_smashPt.comp (continuous_const.prodMk continuous_id)⟩, fun _ _ => rfl⟩,
    smashPt_eq_pt (.inr rfl)⟩
  hom_inv_id := smash_hom_ext (X := sphereZero G) (by
    rintro (_ | _) x
    · rfl
    · exact (smashPt_eq_pt (.inr rfl)).trans (smashPt_eq_pt (X := sphereZero G) (.inl rfl)).symm)
  inv_hom_id := hom_ext_apply fun _ => rfl

/-! ### Smash products and mapping cones -/

/-- The map `C(S ∧ f) → S ∧ C(f)`, `[s ∧ x, t] ↦ s ∧ [x, t]`. -/
def coneSmashHom (S : PointedGSpace.{u} G) (f : X ⟶ Y) :
    cone (smashMor (𝟙 S) f) ⟶ smashProd S (cone f) :=
  MappingCone.desc (smashProd S X).smul_pt (map (smashMor (𝟙 S) f))
    (fun u t => (map (smashMor (𝟙 S) (conePointHom f t))).1 u)
    (map (smashMor (𝟙 S) (coneIncl f))).1
    (fun u => by
      obtain ⟨s, x, rfl⟩ := smashPt_surjective u
      exact (smashPt_eq_pt (.inr (conePoint_zero f x))).trans
        (map (smashMor (𝟙 S) (coneIncl f))).2.symm)
    (fun t => (map (smashMor (𝟙 S) (conePointHom f t))).2.trans
      (map (smashMor (𝟙 S) (coneIncl f))).2.symm)
    (fun u => by
      obtain ⟨s, x, rfl⟩ := smashPt_surjective u
      exact congrArg (smashPt s) (conePoint_one f x))
    (by
      have h : Continuous fun p : I × smashProd S X =>
          (map (smashMor (𝟙 S) (conePointHom f p.1))).1 p.2 :=
        continuous_prod_smash (continuous_smashPt.comp ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_conePoint f).comp ((continuous_snd.comp continuous_snd).prodMk
            continuous_fst))))
      exact h.comp continuous_swap)
    (map (smashMor (𝟙 S) (coneIncl f))).1.continuous
    (fun g u t => (map (smashMor (𝟙 S) (conePointHom f t))).1.map_smul g u)
    (map (smashMor (𝟙 S) (coneIncl f))).1.map_smul (map (smashMor (𝟙 S) (coneIncl f))).2

/-- **`S ∧ C(f) ≅ C(S ∧ f)`** for a locally compact space `S`. -/
def smashConeIso (S : PointedGSpace.{u} G) [LocallyCompactSpace S] (f : X ⟶ Y) :
    smashProd S (cone f) ≅ cone (smashMor (𝟙 S) f) where
  hom := MappingCone.smashCone X.smul_pt (map f) S.smul_pt Y.smul_pt
  inv := coneSmashHom S f
  hom_inv_id := smash_hom_ext fun s z => by
    induction z using MappingCone.induction <;> rfl
  inv_hom_id := cone_hom_ext _
    (fun u t => by
      obtain ⟨s, x, rfl⟩ := smashPt_surjective u
      rfl)
    fun u => by
      obtain ⟨s, y, rfl⟩ := smashPt_surjective u
      rfl

/-- The smash product of a locally compact space and a cofibration sequence is a cofibration
sequence. -/
theorem IsCofibrationSequence.smash (S : PointedGSpace.{u} G) [LocallyCompactSpace S] {f : X ⟶ Y}
    {p : Y ⟶ Z} (h : IsCofibrationSequence f p) :
    IsCofibrationSequence (smashMor (𝟙 S) f) (smashMor (𝟙 S) p) := by
  obtain ⟨e, he, hp⟩ := h
  refine ⟨(smashConeIso S f).inv ≫ smashMor (𝟙 S) e,
    (isHomotopyEquivalence_of_iso (smashConeIso S f).symm).comp
      ((isHomotopyEquivalence_of_iso (Iso.refl S)).smashMor he), ?_⟩
  rw [← Category.assoc]
  have h : coneIncl (smashMor (𝟙 S) f) ≫ (smashConeIso S f).inv = smashMor (𝟙 S) (coneIncl f) :=
    hom_ext_apply fun _ => rfl
  rw [h, ← smashMor_comp, Category.comp_id]
  exact Homotopic.smashMor .rfl' hp

/-- **A class of locally compact pointed `G`-spaces with smash products**: it contains `S⁰` and with
`X` and `Y` the smash product `X ∧ Y`. -/
structure IsSmashClass (C : ObjectProperty (PointedGSpace.{u} G)) : Prop where
  locallyCompact : ∀ {X : PointedGSpace.{u} G}, C X → LocallyCompactSpace X
  sphereZero : C (PointedGSpace.sphereZero G)
  smash : ∀ {X Y : PointedGSpace.{u} G}, C X → C Y → C (PointedGSpace.smashProd X Y)

end PointedGSpace

open PointedGSpace

namespace ConeGroup

variable {G : Type v} [Group G] {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsSmashClass C)

/-- The additive invariant `Y ↦ k(X ∧ Y)`. -/
def smashInvariant (X : C.FullSubcategory) : MappingConeInvariant C (ConeGroup C) where
  k Y := (univ C).k ⟨_, hC.smash X.property Y.property⟩
  k_congr h := (univ C).k_congr ((HomotopyEquivalent.refl _).smash h)
  k_sequence _ _ h :=
    have := hC.locallyCompact X.property
    (univ C).k_sequence _ _ (h.smash X.obj)

/-- The product `K(C) × K(C) → K(C)`, `(k(X), k(Y)) ↦ k(X ∧ Y)`. -/
def mulHom : ConeGroup C →+ ConeGroup C →+ ConeGroup C :=
  lift (A := ConeGroup C →+ ConeGroup C)
    { k := fun X => lift (smashInvariant hC X)
      k_congr := fun {X X'} h => hom_ext fun Y => by
        rw [lift_univ, lift_univ]
        exact (univ C).k_congr (h.smash (.refl _))
      k_sequence := fun {X X' X''} f p h => hom_ext fun Y => by
        have := hC.locallyCompact Y.property
        have key : ∀ X : C.FullSubcategory, lift (smashInvariant hC X) ((univ C).k Y) =
            (univ C).k ⟨_, hC.smash Y.property X.property⟩ := fun X => by
          rw [lift_univ]
          exact (univ C).k_congr (.of_iso (smashComm X.obj Y.obj))
        rw [AddMonoidHom.add_apply, AddMonoidHom.sub_apply, key, key, key]
        exact (univ C).k_sequence _ _ (h.smash Y.obj) }

theorem mulHom_univ (X Y : C.FullSubcategory) : mulHom hC ((univ C).k X) ((univ C).k Y) =
    (univ C).k ⟨_, hC.smash X.property Y.property⟩ := by
  rw [mulHom, lift_univ, lift_univ]
  rfl

theorem mulHom_comm (a b : ConeGroup C) : mulHom hC a b = mulHom hC b a := by
  have h : mulHom hC = (mulHom hC).flip := hom_ext fun X => hom_ext fun Y => by
    rw [AddMonoidHom.flip_apply, mulHom_univ, mulHom_univ]
    exact (univ C).k_congr (.of_iso (smashComm X.obj Y.obj))
  exact DFunLike.congr_fun (DFunLike.congr_fun h a) b

theorem mulHom_assoc (a b c : ConeGroup C) :
    mulHom hC (mulHom hC a b) c = mulHom hC a (mulHom hC b c) := by
  let L : ConeGroup C →+ ConeGroup C →+ ConeGroup C →+ ConeGroup C :=
    (AddMonoidHom.compHom (mulHom hC)).comp (mulHom hC)
  let R : ConeGroup C →+ ConeGroup C →+ ConeGroup C →+ ConeGroup C :=
    (AddMonoidHom.compHom.flip (mulHom hC)).comp (AddMonoidHom.compHom.comp (mulHom hC))
  have h : L = R := hom_ext fun X => hom_ext fun Y => hom_ext fun Z => by
    have := hC.locallyCompact X.property
    have := hC.locallyCompact Z.property
    change mulHom hC (mulHom hC ((univ C).k X) ((univ C).k Y)) ((univ C).k Z) =
      mulHom hC ((univ C).k X) (mulHom hC ((univ C).k Y) ((univ C).k Z))
    rw [mulHom_univ, mulHom_univ, mulHom_univ, mulHom_univ]
    exact (univ C).k_congr (.of_iso (smashAssoc X.obj Y.obj Z.obj))
  exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h a) b) c

theorem mulHom_one (a : ConeGroup C) : mulHom hC ((univ C).k ⟨_, hC.sphereZero⟩) a = a := by
  have h : mulHom hC ((univ C).k ⟨_, hC.sphereZero⟩) = AddMonoidHom.id _ := hom_ext fun X => by
    rw [mulHom_univ]
    exact (univ C).k_congr (.of_iso (sphereZeroSmash X.obj))
  exact DFunLike.congr_fun h a

/-- **The commutative ring `K(C)`** (tom Dieck IV(1.34), Exercise 7) with the product
`k(X) k(Y) = k(X ∧ Y)` and the unit `k(S⁰)`, for a class `C` of locally compact pointed `G`-spaces
which contains `S⁰` and is closed under smash products. -/
abbrev commRing : CommRing (ConeGroup C) :=
  { (inferInstance : AddCommGroup (ConeGroup C)) with
    mul := fun a b => mulHom hC a b
    one := (univ C).k ⟨_, hC.sphereZero⟩
    left_distrib := fun a => map_add (mulHom hC a)
    right_distrib := fun a b c => DFunLike.congr_fun (map_add (mulHom hC) a b) c
    zero_mul := fun a => DFunLike.congr_fun (map_zero (mulHom hC)) a
    mul_zero := fun a => map_zero (mulHom hC a)
    mul_assoc := mulHom_assoc hC
    one_mul := mulHom_one hC
    mul_one := fun a => (mulHom_comm hC a _).trans (mulHom_one hC a)
    mul_comm := mulHom_comm hC }

/-- `k(X) k(Y) = k(X ∧ Y)`. -/
theorem univ_mul_univ (X Y : C.FullSubcategory) :
    letI := commRing hC
    (univ C).k X * (univ C).k Y = (univ C).k ⟨_, hC.smash X.property Y.property⟩ :=
  mulHom_univ hC X Y

end ConeGroup

end TopComb
