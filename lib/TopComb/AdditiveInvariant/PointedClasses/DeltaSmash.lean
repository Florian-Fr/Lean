module

public import TopComb.AdditiveInvariant.PointedClasses.DeltaProduct
public import TopComb.BurnsideRingLie.Restriction.SmashInvariants

/-!
# The smash product of delta-generated `G`-spaces and the ring `K(C)`

The smash product `X ∧ Y` is formed here in the category of delta-generated spaces, as the quotient
of `X ×_Δ Y` by the wedge `X ∨ Y`. It is associative, commutative and has the unit `S⁰`, and
`S ∧ C(f) ≅ C(S ∧ f)`, for all delta-generated spaces. Hence, if a class `C` of delta-generated
pointed `G`-spaces contains `S⁰` and is closed under this smash product, then
`k(X) k(Y) = k(X ∧ Y)` is a well-defined product on the group `K(C)` of the universal additive
invariant, and `K(C)` becomes a commutative ring (T. tom Dieck, *Transformation Groups*, IV (1.34),
Exercise 7). For locally compact spaces see `ConeGroup.commRing`.

* `PointedGSpace.deltaSmash X Y`: the smash product; `deltaSmashComm`, `deltaSmashAssoc`,
  `sphereZeroDeltaSmash`, `deltaSmashConeIso`;
* `PointedGSpace.IsDeltaSmashClass C`: the condition on the class;
* `ConeGroup.deltaCommRing`: the commutative ring `K(C)`, with `ConeGroup.univ_deltaMul_univ`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory
open scoped unitInterval

universe u v

namespace TopComb

namespace PointedGSpace

variable {G : Type v} [Group G] {X X' Y Y' Z W : PointedGSpace.{u} G}

/-! ### The smash product -/

/-- The wedge `X ∨ Y ⊆ X ×_Δ Y`. -/
def deltaWedge (X Y : PointedGSpace.{u} G) : SubMulAction G (DeltaProd X Y) where
  carrier := {p | p.1 = X.pt ∨ p.2 = Y.pt}
  smul_mem' g _ hp := hp.imp (fun h ↦ (congrArg (g • ·) h).trans (X.smul_pt g))
    fun h ↦ (congrArg (g • ·) h).trans (Y.smul_pt g)

/-- **The smash product** `X ∧ Y = X ×_Δ Y / X ∨ Y` in the category of delta-generated spaces. -/
def deltaSmash (X Y : PointedGSpace.{u} G) : PointedGSpace.{u} G :=
  ⟨Collapse (deltaWedge X Y), Collapse.pt _, Collapse.smul_pt⟩

/-- The point `x ∧ y`. -/
def deltaSmashPt (x : X) (y : Y) : deltaSmash X Y :=
  Collapse.mk (deltaWedge X Y) (show DeltaProd X Y from (x, y))

theorem deltaSmashPt_eq_pt {x : X} {y : Y} (h : x = X.pt ∨ y = Y.pt) :
    deltaSmashPt x y = (deltaSmash X Y).pt := Collapse.mk_of_mem h

theorem deltaSmashPt_eq_pt_iff {x : X} {y : Y} :
    deltaSmashPt x y = (deltaSmash X Y).pt ↔ x = X.pt ∨ y = Y.pt := Collapse.mk_eq_pt_iff

theorem continuous_deltaSmashPt :
    Continuous fun p : DeltaProd X Y ↦ deltaSmashPt p.1 p.2 := Collapse.continuous_mk

/-- The point `f(z) ∧ g(z)` depends continuously on `z`, for a delta-generated space. -/
theorem _root_.Continuous.deltaSmashPt {T : Type*} [TopologicalSpace T] [DeltaGeneratedSpace T]
    {f : T → X} {g : T → Y} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t ↦ PointedGSpace.deltaSmashPt (f t) (g t) :=
  continuous_deltaSmashPt.comp (DeltaProd.continuous_mk hf hg)

theorem deltaSmashPt_surjective (z : deltaSmash X Y) : ∃ x y, deltaSmashPt x y = z := by
  rcases Collapse.mk_or_pt z with ⟨p, h⟩ | h
  · exact ⟨p.1, p.2, h⟩
  · exact ⟨X.pt, Y.pt, (deltaSmashPt_eq_pt (.inl rfl)).trans h.symm⟩

instance : DeltaGeneratedSpace (deltaSmash X Y) :=
  inferInstanceAs (DeltaGeneratedSpace (Quot _))

/-- Pointed `G`-maps out of a smash product. -/
def deltaSmashDesc (F : X → Y → Z) (hF : Continuous fun p : DeltaProd X Y ↦ F p.1 p.2)
    (hG : ∀ (g : G) x y, F (g • x) (g • y) = g • F x y)
    (h : ∀ x y, x = X.pt ∨ y = Y.pt → F x y = Z.pt) : deltaSmash X Y ⟶ Z :=
  ⟨Collapse.descendEquivariant (E := deltaWedge X Y)
    ⟨⟨fun p ↦ F p.1 p.2, hF⟩, fun g p ↦ hG g p.1 p.2⟩ Z.smul_pt fun p hp ↦ h p.1 p.2 hp, rfl⟩

theorem deltaSmashDesc_apply (F : X → Y → Z) (hF : Continuous fun p : DeltaProd X Y ↦ F p.1 p.2)
    (hG : ∀ (g : G) x y, F (g • x) (g • y) = g • F x y)
    (h : ∀ x y, x = X.pt ∨ y = Y.pt → F x y = Z.pt) (x : X) (y : Y) :
    (map (deltaSmashDesc F hF hG h)).1 (deltaSmashPt x y) = F x y := rfl

theorem deltaSmash_hom_ext {f f' : deltaSmash X Y ⟶ Z}
    (h : ∀ x y, (map f).1 (deltaSmashPt x y) = (map f').1 (deltaSmashPt x y)) : f = f' :=
  hom_ext_apply fun z ↦ by
    obtain ⟨x, y, rfl⟩ := deltaSmashPt_surjective z
    exact h x y

/-- A function on `W × (X ∧ Y)` is continuous if it is continuous on `W × (X ×_Δ Y)`, for a locally
compact space `W`. -/
theorem continuous_prod_deltaSmash {W T : Type*} [TopologicalSpace W] [LocallyCompactSpace W]
    [TopologicalSpace T] {F : W × deltaSmash X Y → T}
    (h : Continuous fun p : W × DeltaProd X Y ↦ F (p.1, deltaSmashPt p.2.1 p.2.2)) :
    Continuous F :=
  AdjunctionSpace.continuous_prod_iff.2 ⟨h, by
    have h' : Continuous fun p : W × PUnit.{u + 1} ↦ F (p.1, deltaSmashPt X.pt Y.pt) :=
      h.comp (continuous_fst.prodMk (continuous_const (y := show DeltaProd X Y from (X.pt, Y.pt))))
    rw [deltaSmashPt_eq_pt (.inl rfl)] at h'
    exact h'⟩

/-- The map `a ∧ b`. -/
def deltaSmashMor (a : X ⟶ X') (b : Y ⟶ Y') : deltaSmash X Y ⟶ deltaSmash X' Y' :=
  deltaSmashDesc (fun x y ↦ deltaSmashPt ((map a).1 x) ((map b).1 y))
    (((map a).1.continuous.comp DeltaProd.continuous_fst).deltaSmashPt
      ((map b).1.continuous.comp DeltaProd.continuous_snd))
    (fun g x y ↦ congrArg₂ deltaSmashPt ((map a).1.map_smul g x) ((map b).1.map_smul g y))
    fun _ _ h ↦ deltaSmashPt_eq_pt (h.imp (fun h ↦ (congrArg (map a).1 h).trans (map a).2)
      fun h ↦ (congrArg (map b).1 h).trans (map b).2)

theorem deltaSmashMor_id : deltaSmashMor (𝟙 X) (𝟙 Y) = 𝟙 (deltaSmash X Y) :=
  deltaSmash_hom_ext fun _ _ ↦ rfl

theorem deltaSmashMor_comp {X'' Y'' : PointedGSpace.{u} G} (a : X ⟶ X') (a' : X' ⟶ X'')
    (b : Y ⟶ Y') (b' : Y' ⟶ Y'') :
    deltaSmashMor (a ≫ a') (b ≫ b') = deltaSmashMor a b ≫ deltaSmashMor a' b' :=
  deltaSmash_hom_ext fun _ _ ↦ rfl

instance : DeltaGeneratedSpace I :=
  have : DeltaGeneratedSpace ℝ :=
    (Homeomorph.funUnique (Fin 1) ℝ).isQuotientMap.isGeneratedBy
  (isQuotientMap_projIcc (h := zero_le_one)).isGeneratedBy

theorem Homotopic.deltaSmashMor {a a' : X ⟶ X'} {b b' : Y ⟶ Y'} (h : Homotopic a a')
    (h' : Homotopic b b') :
    Homotopic (PointedGSpace.deltaSmashMor a b) (PointedGSpace.deltaSmashMor a' b') := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨L, hL⟩ := h'
  have hpt : ∀ (t : I) x y, x = X.pt ∨ y = Y.pt →
      PointedGSpace.deltaSmashPt (K (t, x)) (L (t, y)) = (deltaSmash X' Y').pt := fun t x y h ↦
    deltaSmashPt_eq_pt (h.imp (fun h ↦ (congrArg (fun x ↦ K (t, x)) h).trans (hK t))
      fun h ↦ (congrArg (fun y ↦ L (t, y)) h).trans (hL t))
  let F (t : I) : deltaSmash X Y ⟶ deltaSmash X' Y' :=
    deltaSmashDesc (fun x y ↦ PointedGSpace.deltaSmashPt (K (t, x)) (L (t, y)))
      ((K.continuous.comp (continuous_const.prodMk DeltaProd.continuous_fst)).deltaSmashPt
        (L.continuous.comp (continuous_const.prodMk DeltaProd.continuous_snd)))
      (fun g x y ↦ congrArg₂ PointedGSpace.deltaSmashPt (K.map_smul t g x) (L.map_smul t g y))
      (hpt t)
  have := DeltaGeneratedSpace.prod (X := DeltaProd X Y) (K := I)
  have hc : Continuous fun p : I × deltaSmash X Y ↦ (map (F p.1)).1 p.2 := by
    refine continuous_prod_deltaSmash ?_
    have h : Continuous fun p : DeltaProd X Y × I ↦
        PointedGSpace.deltaSmashPt (K (p.2, p.1.1)) (L (p.2, p.1.2)) :=
      (K.continuous.comp (continuous_snd.prodMk
        (DeltaProd.continuous_fst.comp continuous_fst))).deltaSmashPt
        (L.continuous.comp (continuous_snd.prodMk (DeltaProd.continuous_snd.comp continuous_fst)))
    exact h.comp continuous_swap
  refine ⟨⟨⟨⟨fun p ↦ (map (F p.1)).1 p.2, hc⟩, fun z ↦ ?_, fun z ↦ ?_⟩,
    fun t g z ↦ (map (F t)).1.map_smul g z⟩, fun t ↦ (map (F t)).2⟩
  · obtain ⟨x, y, rfl⟩ := deltaSmashPt_surjective z
    exact congrArg₂ PointedGSpace.deltaSmashPt (K.apply_zero x) (L.apply_zero y)
  · obtain ⟨x, y, rfl⟩ := deltaSmashPt_surjective z
    exact congrArg₂ PointedGSpace.deltaSmashPt (K.apply_one x) (L.apply_one y)

theorem IsHomotopyEquivalence.deltaSmashMor {a : X ⟶ X'} {b : Y ⟶ Y'}
    (ha : IsHomotopyEquivalence a) (hb : IsHomotopyEquivalence b) :
    IsHomotopyEquivalence (deltaSmashMor a b) := by
  obtain ⟨a', h₁, h₂⟩ := ha
  obtain ⟨b', h₃, h₄⟩ := hb
  refine ⟨PointedGSpace.deltaSmashMor a' b', ?_, ?_⟩
  · rw [← deltaSmashMor_comp, ← deltaSmashMor_id]
    exact h₁.deltaSmashMor h₃
  · rw [← deltaSmashMor_comp, ← deltaSmashMor_id]
    exact h₂.deltaSmashMor h₄

theorem HomotopyEquivalent.deltaSmash (h : HomotopyEquivalent X X')
    (h' : HomotopyEquivalent Y Y') :
    HomotopyEquivalent (deltaSmash X Y) (deltaSmash X' Y') := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨_, hf.deltaSmashMor hg⟩

/-- `X ∧ Y ≅ Y ∧ X`. -/
def deltaSmashComm (X Y : PointedGSpace.{u} G) : deltaSmash X Y ≅ deltaSmash Y X where
  hom := deltaSmashDesc (fun x y ↦ deltaSmashPt y x)
    (DeltaProd.continuous_snd.deltaSmashPt DeltaProd.continuous_fst)
    (fun _ _ _ ↦ rfl) fun _ _ h ↦ deltaSmashPt_eq_pt h.symm
  inv := deltaSmashDesc (fun y x ↦ deltaSmashPt x y)
    (DeltaProd.continuous_snd.deltaSmashPt DeltaProd.continuous_fst)
    (fun _ _ _ ↦ rfl) fun _ _ h ↦ deltaSmashPt_eq_pt h.symm
  hom_inv_id := deltaSmash_hom_ext fun _ _ ↦ rfl
  inv_hom_id := deltaSmash_hom_ext fun _ _ ↦ rfl

/-- The function `(x ∧ y, z) ↦ x ∧ (y ∧ z)`, for a fixed point `z`. -/
def deltaSmashAssocFun (z : Z) : deltaSmash X Y → deltaSmash X (deltaSmash Y Z) :=
  Quot.lift (Sum.elim (fun p : DeltaProd X Y ↦ deltaSmashPt p.1 (deltaSmashPt p.2 z))
    fun _ ↦ (deltaSmash X (deltaSmash Y Z)).pt) (by
      rintro _ _ ⟨⟨⟨x, y⟩, h⟩⟩
      exact deltaSmashPt_eq_pt (h.imp id fun h ↦ deltaSmashPt_eq_pt (.inl h)))

theorem deltaSmashAssocFun_deltaSmashPt (z : Z) (x : X) (y : Y) :
    deltaSmashAssocFun z (deltaSmashPt x y) = deltaSmashPt x (deltaSmashPt y z) := rfl

/-- The map `(X ∧ Y) ∧ Z → X ∧ (Y ∧ Z)`. -/
def deltaSmashAssocHom (X Y Z : PointedGSpace.{u} G) :
    deltaSmash (deltaSmash X Y) Z ⟶ deltaSmash X (deltaSmash Y Z) :=
  deltaSmashDesc (fun u z ↦ deltaSmashAssocFun z u)
    (DeltaProd.continuous_of fun n z ↦ by
      have h : Continuous fun p : (Fin n → ℝ) × deltaSmash X Y ↦
          deltaSmashAssocFun (z p.1) p.2 := by
        refine continuous_prod_deltaSmash ?_
        have h : Continuous fun p : DeltaProd X Y × (Fin n → ℝ) ↦
            deltaSmashPt p.1.1 (deltaSmashPt p.1.2 (z p.2)) :=
          (DeltaProd.continuous_fst.comp continuous_fst).deltaSmashPt
            ((DeltaProd.continuous_snd.comp continuous_fst).deltaSmashPt
              (z.continuous.comp continuous_snd))
        exact h.comp continuous_swap
      exact h.comp continuous_swap)
    (fun g u z ↦ by
      obtain ⟨x, y, rfl⟩ := deltaSmashPt_surjective u
      rfl)
    (by
      rintro u z (rfl | rfl)
      · rfl
      · obtain ⟨x, y, rfl⟩ := deltaSmashPt_surjective u
        exact deltaSmashPt_eq_pt (.inr (deltaSmashPt_eq_pt (.inr rfl))))

/-- **Associativity**: `(X ∧ Y) ∧ Z ≅ X ∧ (Y ∧ Z)`. -/
def deltaSmashAssoc (X Y Z : PointedGSpace.{u} G) :
    deltaSmash (deltaSmash X Y) Z ≅ deltaSmash X (deltaSmash Y Z) where
  hom := deltaSmashAssocHom X Y Z
  inv := (deltaSmashComm X (deltaSmash Y Z)).hom ≫ deltaSmashMor (deltaSmashComm Y Z).hom (𝟙 X) ≫
    deltaSmashAssocHom Z Y X ≫ (deltaSmashComm Z (deltaSmash Y X)).hom ≫
      deltaSmashMor (deltaSmashComm Y X).hom (𝟙 Z)
  hom_inv_id := deltaSmash_hom_ext fun u z ↦ by
    obtain ⟨x, y, rfl⟩ := deltaSmashPt_surjective u
    rfl
  inv_hom_id := deltaSmash_hom_ext fun x u ↦ by
    obtain ⟨y, z, rfl⟩ := deltaSmashPt_surjective u
    rfl

instance : DeltaGeneratedSpace (sphereZero.{u} G) :=
  inferInstanceAs (DeltaGeneratedSpace (PUnit.{u + 1} ⊕ PUnit.{u + 1}))

/-- `S⁰ ∧ X ≅ X`, for a delta-generated space `X`. -/
def sphereZeroDeltaSmash (X : PointedGSpace.{u} G) [DeltaGeneratedSpace X] :
    deltaSmash (sphereZero G) X ≅ X where
  hom := deltaSmashDesc (X := sphereZero G) (Sum.elim (fun _ x ↦ x) fun _ _ ↦ X.pt)
    (by
      have h : Continuous fun p : X × (PUnit.{u + 1} ⊕ PUnit.{u + 1}) ↦
          (Sum.elim (fun _ x ↦ x) fun _ _ ↦ X.pt : PUnit.{u + 1} ⊕ PUnit.{u + 1} → X → X)
            p.2 p.1 := continuous_prod_sum_iff.2 ⟨continuous_fst, continuous_const⟩
      exact h.comp (continuous_swap.comp DeltaProd.continuous_toProd))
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
  inv := ⟨⟨⟨fun x ↦ deltaSmashPt (X := sphereZero G) (.inl PUnit.unit) x,
    continuous_const.deltaSmashPt continuous_id⟩, fun _ _ ↦ rfl⟩,
    deltaSmashPt_eq_pt (.inr rfl)⟩
  hom_inv_id := deltaSmash_hom_ext (X := sphereZero G) (by
    rintro (_ | _) x
    · rfl
    · exact (deltaSmashPt_eq_pt (.inr rfl)).trans
        (deltaSmashPt_eq_pt (X := sphereZero G) (.inl rfl)).symm)
  inv_hom_id := hom_ext_apply fun _ ↦ rfl

/-! ### Smash products and mapping cones -/

/-- The map `C(S ∧ f) → S ∧ C(f)`, `[s ∧ x, t] ↦ s ∧ [x, t]`. -/
def coneDeltaSmashHom (S : PointedGSpace.{u} G) (f : X ⟶ Y) :
    cone (deltaSmashMor (𝟙 S) f) ⟶ deltaSmash S (cone f) :=
  MappingCone.desc (deltaSmash S X).smul_pt (map (deltaSmashMor (𝟙 S) f))
    (fun u t ↦ (map (deltaSmashMor (𝟙 S) (conePointHom f t))).1 u)
    (map (deltaSmashMor (𝟙 S) (coneIncl f))).1
    (fun u ↦ by
      obtain ⟨s, x, rfl⟩ := deltaSmashPt_surjective u
      exact (deltaSmashPt_eq_pt (.inr (conePoint_zero f x))).trans
        (map (deltaSmashMor (𝟙 S) (coneIncl f))).2.symm)
    (fun t ↦ (map (deltaSmashMor (𝟙 S) (conePointHom f t))).2.trans
      (map (deltaSmashMor (𝟙 S) (coneIncl f))).2.symm)
    (fun u ↦ by
      obtain ⟨s, x, rfl⟩ := deltaSmashPt_surjective u
      exact congrArg (deltaSmashPt s) (conePoint_one f x))
    (by
      have h : Continuous fun p : I × deltaSmash S X ↦
          (map (deltaSmashMor (𝟙 S) (conePointHom f p.1))).1 p.2 := by
        refine continuous_prod_deltaSmash ?_
        have h : Continuous fun p : DeltaProd S X × I ↦
            deltaSmashPt p.1.1 (conePoint f p.1.2 p.2) :=
          (DeltaProd.continuous_fst.comp continuous_fst).deltaSmashPt
            ((continuous_conePoint f).comp ((DeltaProd.continuous_snd.comp continuous_fst).prodMk
              continuous_snd))
        exact h.comp continuous_swap
      exact h.comp continuous_swap)
    (map (deltaSmashMor (𝟙 S) (coneIncl f))).1.continuous
    (fun g u t ↦ (map (deltaSmashMor (𝟙 S) (conePointHom f t))).1.map_smul g u)
    (map (deltaSmashMor (𝟙 S) (coneIncl f))).1.map_smul (map (deltaSmashMor (𝟙 S) (coneIncl f))).2

theorem coneIncl_deltaSmashPt_pt (S : PointedGSpace.{u} G) (f : X ⟶ Y) (s : S) :
    (map (coneIncl (deltaSmashMor (𝟙 S) f))).1 (deltaSmashPt s Y.pt) =
      (cone (deltaSmashMor (𝟙 S) f)).pt :=
  (congrArg (map (coneIncl _)).1 (deltaSmashPt_eq_pt (.inr rfl))).trans (map (coneIncl _)).2

/-- The function `C(f) → C(S ∧ f)`, `[x, t] ↦ [s ∧ x, t]`, for a point `s` of `S`. -/
def deltaSmashConeFun (S : PointedGSpace.{u} G) (f : X ⟶ Y) (s : S) :
    cone f → cone (deltaSmashMor (𝟙 S) f) :=
  MappingCone.lift X.smul_pt (map f)
    (fun x t ↦ conePoint (deltaSmashMor (𝟙 S) f) (deltaSmashPt s x) t)
    (fun y ↦ (map (coneIncl (deltaSmashMor (𝟙 S) f))).1 (deltaSmashPt s y))
    (fun _ ↦ (conePoint_zero _ _).trans (coneIncl_deltaSmashPt_pt S f s).symm)
    (fun t ↦ (congrArg (conePoint (deltaSmashMor (𝟙 S) f) · t)
      (deltaSmashPt_eq_pt (.inr rfl))).trans
        ((conePoint_pt _ t).trans (coneIncl_deltaSmashPt_pt S f s).symm))
    fun _ ↦ conePoint_one _ _

theorem smul_deltaSmashConeFun (S : PointedGSpace.{u} G) (f : X ⟶ Y) (g : G) (s : S)
    (z : cone f) : deltaSmashConeFun S f (g • s) (g • z) = g • deltaSmashConeFun S f s z := by
  rcases AdjunctionSpace.inl_or_inr z with ⟨p, rfl⟩ | ⟨y, rfl⟩ <;> rfl

theorem deltaSmashConeFun_eq_pt (S : PointedGSpace.{u} G) (f : X ⟶ Y) (s : S) (z : cone f)
    (h : s = S.pt ∨ z = (cone f).pt) :
    deltaSmashConeFun S f s z = (cone (deltaSmashMor (𝟙 S) f)).pt := by
  rcases h with rfl | rfl
  · rcases AdjunctionSpace.inl_or_inr z with ⟨p, rfl⟩ | ⟨y, rfl⟩
    · exact (congrArg (conePoint (deltaSmashMor (𝟙 S) f) · p.2)
        (deltaSmashPt_eq_pt (.inl rfl))).trans (conePoint_pt _ _)
    · exact (congrArg (map (coneIncl (deltaSmashMor (𝟙 S) f))).1
        (deltaSmashPt_eq_pt (.inl rfl))).trans (map (coneIncl _)).2
  · exact coneIncl_deltaSmashPt_pt S f s

theorem continuous_deltaSmashConeFun (S : PointedGSpace.{u} G) (f : X ⟶ Y)
    [DeltaGeneratedSpace X] [DeltaGeneratedSpace Y] :
    Continuous fun p : DeltaProd S (cone f) ↦ deltaSmashConeFun S f p.1 p.2 := by
  refine DeltaProd.continuous_of' fun n s ↦
    (MappingCone.continuous_prod_iff X.smul_pt (map f)).2 ⟨?_, ?_⟩
  · exact (continuous_conePoint (deltaSmashMor (𝟙 S) f)).comp
      (((s.continuous.comp continuous_fst).deltaSmashPt
        (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))
  · exact (map (coneIncl (deltaSmashMor (𝟙 S) f))).1.continuous.comp
      ((s.continuous.comp continuous_fst).deltaSmashPt continuous_snd)

/-- The map `S ∧ C(f) → C(S ∧ f)`, `s ∧ [x, t] ↦ [s ∧ x, t]`. -/
def deltaSmashConeHom (S : PointedGSpace.{u} G) (f : X ⟶ Y) [DeltaGeneratedSpace X]
    [DeltaGeneratedSpace Y] : deltaSmash S (cone f) ⟶ cone (deltaSmashMor (𝟙 S) f) :=
  deltaSmashDesc (deltaSmashConeFun S f) (continuous_deltaSmashConeFun S f)
    (smul_deltaSmashConeFun S f) (deltaSmashConeFun_eq_pt S f)

/-- **`S ∧ C(f) ≅ C(S ∧ f)`** for a pointed `G`-map `f` between delta-generated spaces. -/
def deltaSmashConeIso (S : PointedGSpace.{u} G) (f : X ⟶ Y) [DeltaGeneratedSpace X]
    [DeltaGeneratedSpace Y] : deltaSmash S (cone f) ≅ cone (deltaSmashMor (𝟙 S) f) where
  hom := deltaSmashConeHom S f
  inv := coneDeltaSmashHom S f
  hom_inv_id := deltaSmash_hom_ext fun s z ↦ by
    induction z using MappingCone.induction <;> rfl
  inv_hom_id := cone_hom_ext _
    (fun u t ↦ by
      obtain ⟨s, x, rfl⟩ := deltaSmashPt_surjective u
      rfl)
    fun u ↦ by
      obtain ⟨s, y, rfl⟩ := deltaSmashPt_surjective u
      rfl

/-- The smash product of a space and a cofibration sequence of delta-generated spaces is a
cofibration sequence. -/
theorem IsCofibrationSequence.deltaSmash (S : PointedGSpace.{u} G) {f : X ⟶ Y} {p : Y ⟶ Z}
    [DeltaGeneratedSpace X] [DeltaGeneratedSpace Y] (h : IsCofibrationSequence f p) :
    IsCofibrationSequence (deltaSmashMor (𝟙 S) f) (deltaSmashMor (𝟙 S) p) := by
  obtain ⟨e, he, hp⟩ := h
  refine ⟨(deltaSmashConeIso S f).inv ≫ deltaSmashMor (𝟙 S) e,
    (isHomotopyEquivalence_of_iso (deltaSmashConeIso S f).symm).comp
      ((isHomotopyEquivalence_of_iso (Iso.refl S)).deltaSmashMor he), ?_⟩
  rw [← Category.assoc]
  have h : coneIncl (deltaSmashMor (𝟙 S) f) ≫ (deltaSmashConeIso S f).inv =
      deltaSmashMor (𝟙 S) (coneIncl f) := hom_ext_apply fun _ ↦ rfl
  rw [h, ← deltaSmashMor_comp, Category.comp_id]
  exact Homotopic.deltaSmashMor .rfl' hp

/-- **A class of delta-generated pointed `G`-spaces with smash products**: it contains `S⁰` and with
`X` and `Y` the smash product `X ∧ Y`. -/
structure IsDeltaSmashClass (C : ObjectProperty (PointedGSpace.{u} G)) : Prop where
  deltaGenerated : ∀ {X : PointedGSpace.{u} G}, C X → DeltaGeneratedSpace X
  sphereZero : C (PointedGSpace.sphereZero G)
  smash : ∀ {X Y : PointedGSpace.{u} G}, C X → C Y → C (deltaSmash X Y)

end PointedGSpace

open PointedGSpace

namespace ConeGroup

variable {G : Type v} [Group G] {C : ObjectProperty (PointedGSpace.{u} G)}
  (hC : IsDeltaSmashClass C)

/-- The additive invariant `Y ↦ k(X ∧ Y)`. -/
def deltaSmashInvariant (X : C.FullSubcategory) : MappingConeInvariant C (ConeGroup C) where
  k Y := (univ C).k ⟨_, hC.smash X.property Y.property⟩
  k_congr h := (univ C).k_congr ((HomotopyEquivalent.refl _).deltaSmash h)
  k_sequence {Y Y' _} _ _ h :=
    have := hC.deltaGenerated Y.property
    have := hC.deltaGenerated Y'.property
    (univ C).k_sequence _ _ (h.deltaSmash X.obj)

/-- The product `K(C) × K(C) → K(C)`, `(k(X), k(Y)) ↦ k(X ∧ Y)`. -/
def deltaMulHom : ConeGroup C →+ ConeGroup C →+ ConeGroup C :=
  lift (A := ConeGroup C →+ ConeGroup C)
    { k := fun X ↦ lift (deltaSmashInvariant hC X)
      k_congr := fun {X X'} h ↦ hom_ext fun Y ↦ by
        rw [lift_univ, lift_univ]
        exact (univ C).k_congr (h.deltaSmash (.refl _))
      k_sequence := fun {X X' X''} f p h ↦ hom_ext fun Y ↦ by
        have := hC.deltaGenerated X.property
        have := hC.deltaGenerated X'.property
        have key : ∀ X : C.FullSubcategory, lift (deltaSmashInvariant hC X) ((univ C).k Y) =
            (univ C).k ⟨_, hC.smash Y.property X.property⟩ := fun X ↦ by
          rw [lift_univ]
          exact (univ C).k_congr (.of_iso (deltaSmashComm X.obj Y.obj))
        rw [AddMonoidHom.add_apply, AddMonoidHom.sub_apply, key, key, key]
        exact (univ C).k_sequence _ _ (h.deltaSmash Y.obj) }

theorem deltaMulHom_univ (X Y : C.FullSubcategory) :
    deltaMulHom hC ((univ C).k X) ((univ C).k Y) =
      (univ C).k ⟨_, hC.smash X.property Y.property⟩ := by
  rw [deltaMulHom, lift_univ, lift_univ]
  rfl

theorem deltaMulHom_comm (a b : ConeGroup C) : deltaMulHom hC a b = deltaMulHom hC b a := by
  have h : deltaMulHom hC = (deltaMulHom hC).flip := hom_ext fun X ↦ hom_ext fun Y ↦ by
    rw [AddMonoidHom.flip_apply, deltaMulHom_univ, deltaMulHom_univ]
    exact (univ C).k_congr (.of_iso (deltaSmashComm X.obj Y.obj))
  exact DFunLike.congr_fun (DFunLike.congr_fun h a) b

theorem deltaMulHom_assoc (a b c : ConeGroup C) :
    deltaMulHom hC (deltaMulHom hC a b) c = deltaMulHom hC a (deltaMulHom hC b c) := by
  let L : ConeGroup C →+ ConeGroup C →+ ConeGroup C →+ ConeGroup C :=
    (AddMonoidHom.compHom (deltaMulHom hC)).comp (deltaMulHom hC)
  let R : ConeGroup C →+ ConeGroup C →+ ConeGroup C →+ ConeGroup C :=
    (AddMonoidHom.compHom.flip (deltaMulHom hC)).comp
      (AddMonoidHom.compHom.comp (deltaMulHom hC))
  have h : L = R := hom_ext fun X ↦ hom_ext fun Y ↦ hom_ext fun Z ↦ by
    change deltaMulHom hC (deltaMulHom hC ((univ C).k X) ((univ C).k Y)) ((univ C).k Z) =
      deltaMulHom hC ((univ C).k X) (deltaMulHom hC ((univ C).k Y) ((univ C).k Z))
    rw [deltaMulHom_univ, deltaMulHom_univ, deltaMulHom_univ, deltaMulHom_univ]
    exact (univ C).k_congr (.of_iso (deltaSmashAssoc X.obj Y.obj Z.obj))
  exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h a) b) c

theorem deltaMulHom_one (a : ConeGroup C) :
    deltaMulHom hC ((univ C).k ⟨_, hC.sphereZero⟩) a = a := by
  have h : deltaMulHom hC ((univ C).k ⟨_, hC.sphereZero⟩) = AddMonoidHom.id _ :=
    hom_ext fun X ↦ by
      have := hC.deltaGenerated X.property
      rw [deltaMulHom_univ]
      exact (univ C).k_congr (.of_iso (sphereZeroDeltaSmash X.obj))
  exact DFunLike.congr_fun h a

/-- **The commutative ring `K(C)`** (tom Dieck IV (1.34), Exercise 7) with the product
`k(X) k(Y) = k(X ∧ Y)` and the unit `k(S⁰)`, for a class `C` of delta-generated pointed `G`-spaces
which contains `S⁰` and is closed under the smash product of delta-generated spaces. -/
abbrev deltaCommRing : CommRing (ConeGroup C) :=
  { (inferInstance : AddCommGroup (ConeGroup C)) with
    mul := fun a b ↦ deltaMulHom hC a b
    one := (univ C).k ⟨_, hC.sphereZero⟩
    left_distrib := fun a ↦ map_add (deltaMulHom hC a)
    right_distrib := fun a b c ↦ DFunLike.congr_fun (map_add (deltaMulHom hC) a b) c
    zero_mul := fun a ↦ DFunLike.congr_fun (map_zero (deltaMulHom hC)) a
    mul_zero := fun a ↦ map_zero (deltaMulHom hC a)
    mul_assoc := deltaMulHom_assoc hC
    one_mul := deltaMulHom_one hC
    mul_one := fun a ↦ (deltaMulHom_comm hC a _).trans (deltaMulHom_one hC a)
    mul_comm := deltaMulHom_comm hC }

/-- `k(X) k(Y) = k(X ∧ Y)`. -/
theorem univ_deltaMul_univ (X Y : C.FullSubcategory) :
    letI := deltaCommRing hC
    (univ C).k X * (univ C).k Y = (univ C).k ⟨_, hC.smash X.property Y.property⟩ :=
  deltaMulHom_univ hC X Y

end ConeGroup

end TopComb
