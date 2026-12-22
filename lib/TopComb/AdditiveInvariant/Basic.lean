module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Tactic.Abel

/-!
# Functorial additive invariants (Lück)

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV (1.28)–(1.33), pp. 237–239, after
W. Lück. The results are formal; they are stated for a small category `C` with

* a relation `Homotopic f g` on parallel morphisms, reflexive and compatible with composition on
  both sides,
* a class of morphisms `IsHomotopyEquiv f` containing the identities,
* a class of commutative squares `X₁ ← X₀ → X₂`, `X₁ → X ← X₂` (the pushouts along a
  cofibration of (1.29)(ii)), and
* an object `empty` (the empty space of (1.28)(iii)).

This is `AdditiveStructure C`. For a full subcategory of `G`-spaces these are `G`-homotopy,
`G`-homotopy equivalences, pushouts along `G`-cofibrations and `∅`
(`TopComb.GSpaceCat.Admissible.additiveStructure`).

* `FunctorialAdditiveInvariant S`: a functor `B : C ⥤ Ab` with elements `b X ∈ B(X)` satisfying
  (1.29); `IsUniversal`: every functorial additive invariant receives a unique natural
  transformation sending `b` to `b`.
* `AdditiveInvariant S`: the special case of a constant functor (an abelian group `A` with
  elements `a X`).
* `FunctorialAdditiveInvariant.toAdditiveInvariant`, `isUniversal_toAdditiveInvariant` (1.30):
  `(B(P), B(p_X) b(X))` for a terminal object `P`, universal when `(B, b)` is.
* `AdditiveStructure.universal`, `AdditiveStructure.isUniversal_universal` (1.31): the
  Grothendieck construction `U(Y) = F(Y)/R(Y)` on the maps `f : X → Y`.
* `FunctorialAdditiveInvariant.comp`: a functor preserving the structure carries functorial
  additive invariants back; `exists_unique_restriction` (the restriction formula, p. 239).
* `exists_unique_pairing` (1.32), (1.33): the natural pairing `U₁(Y₁) ⊗ U₂(Y₂) → U(Y₁ × Y₂)`
  for a bifunctor `C₁ × C₂ → C` preserving the structure in each variable, as a natural
  transformation from `U₂` to `Y₂ ↦ Hom(U₁, U(− × Y₂))`.
-/

@[expose] public section

open CategoryTheory Limits

namespace TopComb

universe u

/-- The structure on a small category used by functorial additive invariants (tom Dieck IV
(1.28), (1.29)): homotopy, homotopy equivalences, the distinguished pushout squares (pushouts
along cofibrations) and the empty object. -/
structure AdditiveStructure (C : Type u) [SmallCategory C] where
  /-- Homotopy of parallel morphisms. -/
  Homotopic : ∀ {X Y : C}, (X ⟶ Y) → (X ⟶ Y) → Prop
  /-- Homotopy equivalences. -/
  IsHomotopyEquiv : ∀ {X Y : C}, (X ⟶ Y) → Prop
  /-- The distinguished squares `X₁ ←k─ X₀ ─l→ X₂`, `j₁ : X₁ → X`, `j₂ : X₂ → X`. -/
  IsSquare : ∀ {X₀ X₁ X₂ X : C}, (X₀ ⟶ X₁) → (X₀ ⟶ X₂) → (X₁ ⟶ X) → (X₂ ⟶ X) → Prop
  /-- The empty object. -/
  empty : C
  homotopic_refl : ∀ {X Y : C} (f : X ⟶ Y), Homotopic f f
  homotopic_comp_left : ∀ {X Y Z : C} (k : X ⟶ Y) {f g : Y ⟶ Z}, Homotopic f g →
    Homotopic (k ≫ f) (k ≫ g)
  homotopic_comp_right : ∀ {X Y Z : C} {f g : X ⟶ Y} (k : Y ⟶ Z), Homotopic f g →
    Homotopic (f ≫ k) (g ≫ k)
  isHomotopyEquiv_id : ∀ X : C, IsHomotopyEquiv (𝟙 X)

variable {C : Type u} [SmallCategory C]

lemma map_comp_apply (B : C ⥤ AddCommGrpCat.{u}) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : B.obj X) : (B.map (f ≫ g)).hom x = (B.map g).hom ((B.map f).hom x) := by
  simp

lemma map_id_apply (B : C ⥤ AddCommGrpCat.{u}) (X : C) (x : B.obj X) :
    (B.map (𝟙 X)).hom x = x := by
  simp

/-- **tom Dieck IV (1.29)**: a functorial additive invariant `(B, b)`: a functor `B` into abelian
groups with elements `b(X) ∈ B(X)` such that (i) `B(f) b(X) = b(Y)` for a homotopy equivalence
`f : X → Y` and `B(f) = B(g)` for homotopic `f`, `g`; (ii) for a distinguished square,
`b(X) = B(j₁) b(X₁) + B(j₂) b(X₂) - B(j₀) b(X₀)`, `j₀ = j₁ ∘ k`; (iii) `b(∅) = 0`. -/
structure FunctorialAdditiveInvariant (S : AdditiveStructure C) where
  /-- The functor into abelian groups. -/
  B : C ⥤ AddCommGrpCat.{u}
  /-- The invariant `b(X) ∈ B(X)`. -/
  b : ∀ X : C, B.obj X
  map_b : ∀ {X Y : C} (f : X ⟶ Y), S.IsHomotopyEquiv f → (B.map f).hom (b X) = b Y
  map_eq : ∀ {X Y : C} {f g : X ⟶ Y}, S.Homotopic f g → B.map f = B.map g
  b_square : ∀ {X₀ X₁ X₂ X : C} {k : X₀ ⟶ X₁} {l : X₀ ⟶ X₂} {j₁ : X₁ ⟶ X} {j₂ : X₂ ⟶ X},
    S.IsSquare k l j₁ j₂ →
      b X = (B.map j₁).hom (b X₁) + (B.map j₂).hom (b X₂) - (B.map (k ≫ j₁)).hom (b X₀)
  b_empty : b S.empty = 0

/-- **tom Dieck IV (1.29)**, the special case of a constant functor: an additive invariant
`(A, a)` with values in one abelian group. -/
structure AdditiveInvariant (S : AdditiveStructure C) where
  /-- The value group. -/
  A : AddCommGrpCat.{u}
  /-- The invariant. -/
  a : C → A
  a_eq : ∀ {X Y : C} (f : X ⟶ Y), S.IsHomotopyEquiv f → a X = a Y
  a_square : ∀ {X₀ X₁ X₂ X : C} {k : X₀ ⟶ X₁} {l : X₀ ⟶ X₂} {j₁ : X₁ ⟶ X} {j₂ : X₂ ⟶ X},
    S.IsSquare k l j₁ j₂ → a X = a X₁ + a X₂ - a X₀
  a_empty : a S.empty = 0

variable {S : AdditiveStructure C}

namespace FunctorialAdditiveInvariant

/-- `(U, u)` is universal: for every `(B, b)` there is a unique natural transformation
`F : U → B` with `F(X) u(X) = b(X)`. -/
def IsUniversal (U : FunctorialAdditiveInvariant S) : Prop :=
  ∀ V : FunctorialAdditiveInvariant S, ∃! F : U.B ⟶ V.B, ∀ X, (F.app X).hom (U.b X) = V.b X

/-- An additive invariant as a functorial one with constant functor. -/
def ofAdditiveInvariant (I : AdditiveInvariant S) : FunctorialAdditiveInvariant S where
  B := (Functor.const C).obj I.A
  b := I.a
  map_b f hf := by simpa using I.a_eq f hf
  map_eq _ := rfl
  b_square h := by simpa using I.a_square h
  b_empty := I.a_empty

/-- **tom Dieck IV (1.30)**, the construction: for a terminal object `P` (the point), the additive
invariant `A = B(P)`, `a(X) = B(p_X) b(X)`. -/
def toAdditiveInvariant (V : FunctorialAdditiveInvariant S) {P : C} (hP : IsTerminal P) :
    AdditiveInvariant S where
  A := V.B.obj P
  a X := (V.B.map (hP.from X)).hom (V.b X)
  a_eq {X Y} f hf := by
    rw [← V.map_b f hf, ← map_comp_apply, hP.hom_ext (f ≫ hP.from Y) (hP.from X)]
  a_square {X₀ X₁ X₂ X k l j₁ j₂} h := by
    rw [V.b_square h]
    simp only [map_add, map_sub]
    rw [← map_comp_apply, ← map_comp_apply, ← map_comp_apply,
      hP.hom_ext (j₁ ≫ hP.from X) (hP.from X₁), hP.hom_ext (j₂ ≫ hP.from X) (hP.from X₂),
      hP.hom_ext ((k ≫ j₁) ≫ hP.from X) (hP.from X₀)]
  a_empty := by rw [V.b_empty, map_zero]

end FunctorialAdditiveInvariant

namespace AdditiveInvariant

/-- `(A, a)` is universal: every additive invariant `(K, k)` is `φ ∘ a` for a unique
homomorphism `φ : A → K`. -/
def IsUniversal (I : AdditiveInvariant S) : Prop :=
  ∀ J : AdditiveInvariant S, ∃! φ : I.A ⟶ J.A, ∀ X, φ.hom (I.a X) = J.a X

end AdditiveInvariant

namespace FunctorialAdditiveInvariant

/-- **tom Dieck IV (1.30)**: if `(B, b)` is universal and `P` is terminal, then the additive
invariant `(B(P), B(p_X) b(X))` is universal. -/
theorem isUniversal_toAdditiveInvariant {V : FunctorialAdditiveInvariant S} (hV : V.IsUniversal)
    {P : C} (hP : IsTerminal P) : (V.toAdditiveInvariant hP).IsUniversal := by
  intro J
  obtain ⟨F, hF, hFu⟩ := hV (ofAdditiveInvariant J)
  have hnat : ∀ {X Y : C} (f : X ⟶ Y) (x : V.B.obj X),
      @Eq (J.A : Type u) ((F.app Y).hom ((V.B.map f).hom x)) ((F.app X).hom x) :=
    fun f x => congrArg (fun φ => φ.hom x) (F.naturality f)
  refine ⟨(F.app P : V.B.obj P ⟶ J.A), fun X => (hnat (hP.from X) (V.b X)).trans (hF X),
    fun φ hφ => ?_⟩
  let φ' : V.B.obj P ⟶ J.A := φ
  let F' : V.B ⟶ (ofAdditiveInvariant J).B :=
    { app := fun Y => V.B.map (hP.from Y) ≫ φ'
      naturality := fun Y Z f => by
        change V.B.map f ≫ V.B.map (hP.from Z) ≫ φ' = (V.B.map (hP.from Y) ≫ φ') ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
          hP.hom_ext (f ≫ hP.from Z) (hP.from Y)] }
  have h := hFu F' fun X => hφ X
  have hP' : F'.app P = φ' := by
    change V.B.map (hP.from P) ≫ φ' = φ'
    rw [hP.hom_ext (hP.from P) (𝟙 P), CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← h]
  exact hP'.symm

end FunctorialAdditiveInvariant

/-! ### The Grothendieck construction (1.31) -/

namespace AdditiveStructure

variable (S : AdditiveStructure C)

/-- The generators of `F(Y)`: the maps `f : X → Y` in `C`. -/
abbrev Gen (Y : C) : Type u := Σ X : C, X ⟶ Y

/-- The relations `R(Y)` of (1.31): (i) `[f₁] - [f₂]` if `f₂ ≃ f₁ ∘ h` for a homotopy
equivalence `h`; (ii) `[f] - [f j₁] - [f j₂] + [f j₀]` for a distinguished square and
`f : X → Y`; (iii) `[∅ → Y]`. -/
def relations (Y : C) : Set (FreeAbelianGroup (Gen Y)) :=
  {r | (∃ (X₁ X₂ : C) (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) (h : X₂ ⟶ X₁), S.IsHomotopyEquiv h ∧
      S.Homotopic f₂ (h ≫ f₁) ∧ r = .of ⟨X₁, f₁⟩ - .of ⟨X₂, f₂⟩) ∨
    (∃ (X₀ X₁ X₂ X : C) (k : X₀ ⟶ X₁) (l : X₀ ⟶ X₂) (j₁ : X₁ ⟶ X) (j₂ : X₂ ⟶ X) (f : X ⟶ Y),
      S.IsSquare k l j₁ j₂ ∧
        r = .of ⟨X, f⟩ - .of ⟨X₁, j₁ ≫ f⟩ - .of ⟨X₂, j₂ ≫ f⟩ + .of ⟨X₀, (k ≫ j₁) ≫ f⟩) ∨
    (∃ e : S.empty ⟶ Y, r = .of ⟨S.empty, e⟩)}

/-- The subgroup `R(Y)` generated by the relations. -/
def relSubgroup (Y : C) : AddSubgroup (FreeAbelianGroup (Gen Y)) :=
  AddSubgroup.closure (S.relations Y)

/-- `F(Y) → F(Z)`, composition with `h : Y → Z`. -/
def genMap {Y Z : C} (h : Y ⟶ Z) : FreeAbelianGroup (Gen Y) →+ FreeAbelianGroup (Gen Z) :=
  FreeAbelianGroup.map fun g => ⟨g.1, g.2 ≫ h⟩

@[simp] lemma genMap_of {Y Z : C} (h : Y ⟶ Z) (g : Gen Y) :
    genMap h (.of g) = .of ⟨g.1, g.2 ≫ h⟩ := by
  simp [genMap]

lemma relSubgroup_le_comap {Y Z : C} (h : Y ⟶ Z) :
    S.relSubgroup Y ≤ (S.relSubgroup Z).comap (genMap h) := by
  refine (AddSubgroup.closure_le _).mpr fun r hr => ?_
  refine AddSubgroup.subset_closure ?_
  rcases hr with ⟨X₁, X₂, f₁, f₂, k, hk, hf, rfl⟩ | ⟨X₀, X₁, X₂, X, k, l, j₁, j₂, f, hs, rfl⟩ |
    ⟨e, rfl⟩
  · refine Or.inl ⟨X₁, X₂, f₁ ≫ h, f₂ ≫ h, k, hk, ?_, ?_⟩
    · rw [← Category.assoc]
      exact S.homotopic_comp_right h hf
    · simp
  · refine Or.inr (Or.inl ⟨X₀, X₁, X₂, X, k, l, j₁, j₂, f ≫ h, hs, ?_⟩)
    simp [Category.assoc]
  · exact Or.inr (Or.inr ⟨e ≫ h, by simp⟩)

/-- The group `U(Y) = F(Y)/R(Y)`. -/
abbrev univObj (Y : C) : Type u := FreeAbelianGroup (Gen Y) ⧸ S.relSubgroup Y

/-- `U(h) : U(Y) → U(Z)`, induced by composition with `h`. -/
def univMap {Y Z : C} (h : Y ⟶ Z) : S.univObj Y →+ S.univObj Z :=
  QuotientAddGroup.map _ _ (genMap h) (S.relSubgroup_le_comap h)

@[simp] lemma univMap_mk {Y Z : C} (h : Y ⟶ Z) (g : Gen Y) :
    S.univMap h (QuotientAddGroup.mk (.of g)) = QuotientAddGroup.mk (.of ⟨g.1, g.2 ≫ h⟩) := by
  simp [univMap]

lemma univObj_hom_ext {Y : C} {A : Type*} [AddCommGroup A] {φ ψ : S.univObj Y →+ A}
    (h : ∀ g : Gen Y, φ (QuotientAddGroup.mk (.of g)) = ψ (QuotientAddGroup.mk (.of g))) :
    φ = ψ :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ fun g => h g)

/-- The functor `U` of (1.31). -/
def univFunctor : C ⥤ AddCommGrpCat.{u} where
  obj Y := AddCommGrpCat.of (S.univObj Y)
  map h := AddCommGrpCat.ofHom (S.univMap h)
  map_id Y := by
    ext1
    refine S.univObj_hom_ext fun g => ?_
    simp
  map_comp f g := by
    ext1
    refine S.univObj_hom_ext fun x => ?_
    simp [Category.assoc]

/-- The universal functorial additive invariant of (1.31): `U(Y) = F(Y)/R(Y)`, `u(Y) = [id]`. -/
def universal : FunctorialAdditiveInvariant S where
  B := S.univFunctor
  b Y := (QuotientAddGroup.mk (.of ⟨Y, 𝟙 Y⟩) : S.univObj Y)
  map_b {X Y} f hf := by
    change S.univMap f (QuotientAddGroup.mk (.of ⟨X, 𝟙 X⟩)) = QuotientAddGroup.mk (.of ⟨Y, 𝟙 Y⟩)
    rw [univMap_mk, Category.id_comp, eq_comm, QuotientAddGroup.eq_iff_sub_mem]
    refine AddSubgroup.subset_closure (Or.inl ⟨Y, X, 𝟙 Y, f, f, hf, ?_, rfl⟩)
    rw [Category.comp_id]
    exact S.homotopic_refl f
  map_eq {X Y} f g hfg := by
    ext1
    refine S.univObj_hom_ext fun x => ?_
    change S.univMap f _ = S.univMap g _
    rw [univMap_mk, univMap_mk, QuotientAddGroup.eq_iff_sub_mem, ← neg_sub]
    refine AddSubgroup.neg_mem _ (AddSubgroup.subset_closure (Or.inl ⟨x.1, x.1, x.2 ≫ g,
      x.2 ≫ f, 𝟙 _, S.isHomotopyEquiv_id _, ?_, rfl⟩))
    rw [Category.id_comp]
    exact S.homotopic_comp_left x.2 hfg
  b_square {X₀ X₁ X₂ X k l j₁ j₂} h := by
    change (QuotientAddGroup.mk (.of ⟨X, 𝟙 X⟩) : S.univObj X) =
      S.univMap j₁ (QuotientAddGroup.mk (.of ⟨X₁, 𝟙 X₁⟩)) +
        S.univMap j₂ (QuotientAddGroup.mk (.of ⟨X₂, 𝟙 X₂⟩)) -
        S.univMap (k ≫ j₁) (QuotientAddGroup.mk (.of ⟨X₀, 𝟙 X₀⟩))
    simp only [univMap_mk, Category.id_comp]
    rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub, eq_comm,
      QuotientAddGroup.eq_iff_sub_mem]
    have hr : (.of ⟨X, 𝟙 X⟩ - .of ⟨X₁, j₁⟩ - .of ⟨X₂, j₂⟩ + .of ⟨X₀, k ≫ j₁⟩ :
        FreeAbelianGroup (Gen X)) ∈ S.relSubgroup X :=
      AddSubgroup.subset_closure (Or.inr (Or.inl ⟨X₀, X₁, X₂, X, k, l, j₁, j₂, 𝟙 X, h,
        by simp only [Category.comp_id]⟩))
    have := AddSubgroup.neg_mem _ hr
    convert this using 1
    abel
  b_empty := by
    change (QuotientAddGroup.mk (.of ⟨S.empty, 𝟙 S.empty⟩) : S.univObj S.empty) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.subset_closure (Or.inr (Or.inr ⟨𝟙 _, rfl⟩))

variable {S}

/-- The homomorphism `F(Y) → B(Y)`, `[f : X → Y] ↦ B(f) b(X)`. -/
def liftGen (V : FunctorialAdditiveInvariant S) (Y : C) :
    FreeAbelianGroup (Gen Y) →+ V.B.obj Y :=
  FreeAbelianGroup.lift fun g => (V.B.map g.2).hom (V.b g.1)

lemma relSubgroup_le_ker (V : FunctorialAdditiveInvariant S) (Y : C) :
    S.relSubgroup Y ≤ (liftGen V Y).ker := by
  refine (AddSubgroup.closure_le _).mpr fun r hr => ?_
  rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
  rcases hr with ⟨X₁, X₂, f₁, f₂, k, hk, hf, rfl⟩ | ⟨X₀, X₁, X₂, X, k, l, j₁, j₂, f, hs, rfl⟩ |
    ⟨e, rfl⟩
  · simp only [liftGen, map_sub, FreeAbelianGroup.lift_apply_of]
    rw [V.map_eq hf, map_comp_apply, V.map_b k hk, sub_self]
  · simp only [liftGen, map_sub, map_add, FreeAbelianGroup.lift_apply_of]
    rw [map_comp_apply, map_comp_apply, map_comp_apply, V.b_square hs]
    simp only [map_sub, map_add]
    abel
  · rw [liftGen, FreeAbelianGroup.lift_apply_of, V.b_empty, map_zero]

/-- The natural transformation `U → B` of the universal property. -/
def univLift (V : FunctorialAdditiveInvariant S) : S.univFunctor ⟶ V.B where
  app Y := AddCommGrpCat.ofHom (QuotientAddGroup.lift _ (liftGen V Y) (relSubgroup_le_ker V Y))
  naturality Y Z h := by
    ext1
    refine S.univObj_hom_ext fun g => ?_
    change QuotientAddGroup.lift (S.relSubgroup Z) (liftGen V Z) (relSubgroup_le_ker V Z)
        (S.univMap h (QuotientAddGroup.mk (.of g))) =
      (V.B.map h).hom (QuotientAddGroup.lift (S.relSubgroup Y) (liftGen V Y)
        (relSubgroup_le_ker V Y) (QuotientAddGroup.mk (.of g)))
    rw [univMap_mk, QuotientAddGroup.lift_mk, QuotientAddGroup.lift_mk, liftGen, liftGen,
      FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, map_comp_apply]

/-- **tom Dieck IV (1.31)**: the Grothendieck construction is a universal functorial additive
invariant. -/
theorem isUniversal_universal (S : AdditiveStructure C) : S.universal.IsUniversal := by
  intro V
  refine ⟨(univLift V : S.universal.B ⟶ V.B), fun X => ?_, fun F hF => ?_⟩
  · change QuotientAddGroup.lift (S.relSubgroup X) (liftGen V X) (relSubgroup_le_ker V X)
      (QuotientAddGroup.mk (.of ⟨X, 𝟙 X⟩)) = V.b X
    rw [QuotientAddGroup.lift_mk, liftGen, FreeAbelianGroup.lift_apply_of, map_id_apply]
  · refine NatTrans.ext (funext fun Y => AddCommGrpCat.hom_ext
      (S.univObj_hom_ext (A := V.B.obj Y) fun g => ?_))
    have hn := congrArg (fun φ => φ.hom (S.universal.b g.1)) (F.naturality g.2)
    change (F.app Y).hom (QuotientAddGroup.mk (.of g)) =
      QuotientAddGroup.lift (S.relSubgroup Y) (liftGen V Y) (relSubgroup_le_ker V Y)
        (QuotientAddGroup.mk (.of g))
    rw [QuotientAddGroup.lift_mk, liftGen, FreeAbelianGroup.lift_apply_of, ← hF g.1]
    refine Eq.trans ?_ hn
    change _ = (F.app Y).hom (S.univMap g.2 (QuotientAddGroup.mk (.of ⟨g.1, 𝟙 g.1⟩)))
    rw [univMap_mk, Category.id_comp]

end AdditiveStructure

/-- **tom Dieck IV (1.31)**: a universal functorial additive invariant exists. -/
theorem exists_isUniversal (S : AdditiveStructure C) :
    ∃ U : FunctorialAdditiveInvariant S, U.IsUniversal :=
  ⟨S.universal, S.isUniversal_universal⟩

/-! ### Restriction and product formulas (1.32), (1.33) -/

section Formulas

variable {D : Type u} [SmallCategory D]

/-- A functor `R : C ⥤ D` preserves the additive structure: homotopies, homotopy equivalences
and distinguished squares go to the same, and `R(∅)` receives a homotopy equivalence from `∅`. -/
structure AdditiveStructure.Preserves (S : AdditiveStructure C) (T : AdditiveStructure D)
    (R : C ⥤ D) : Prop where
  homotopic : ∀ {X Y : C} {f g : X ⟶ Y}, S.Homotopic f g → T.Homotopic (R.map f) (R.map g)
  isHomotopyEquiv : ∀ {X Y : C} {f : X ⟶ Y}, S.IsHomotopyEquiv f → T.IsHomotopyEquiv (R.map f)
  isSquare : ∀ {X₀ X₁ X₂ X : C} {k : X₀ ⟶ X₁} {l : X₀ ⟶ X₂} {j₁ : X₁ ⟶ X} {j₂ : X₂ ⟶ X},
    S.IsSquare k l j₁ j₂ → T.IsSquare (R.map k) (R.map l) (R.map j₁) (R.map j₂)
  empty : ∃ e : T.empty ⟶ R.obj S.empty, T.IsHomotopyEquiv e

namespace FunctorialAdditiveInvariant

variable {T : AdditiveStructure D}

/-- A functorial additive invariant for `D` pulled back along a functor preserving the additive
structure: `(V ∘ R, v ∘ R)`. -/
def comp (V : FunctorialAdditiveInvariant T) {R : C ⥤ D} (hR : S.Preserves T R) :
    FunctorialAdditiveInvariant S where
  B := R ⋙ V.B
  b X := V.b (R.obj X)
  map_b f hf := V.map_b (R.map f) (hR.isHomotopyEquiv hf)
  map_eq h := V.map_eq (hR.homotopic h)
  b_square {X₀ X₁ X₂ X k l j₁ j₂} h := by
    have := V.b_square (hR.isSquare h)
    rw [← R.map_comp] at this
    exact this
  b_empty := by
    obtain ⟨e, he⟩ := hR.empty
    change V.b (R.obj S.empty) = 0
    rw [← V.map_b e he, V.b_empty, map_zero]

/-- **The restriction formula** (tom Dieck IV, p. 239): for a functor `res : C ⥤ D` preserving
the additive structure, a universal `(U, u)` for `C` and any `(V, v)` for `D`, there is a unique
natural transformation `R : U → V ∘ res` with `R(u(Y)) = v(res Y)`. -/
theorem exists_unique_restriction {U : FunctorialAdditiveInvariant S} (hU : U.IsUniversal)
    (V : FunctorialAdditiveInvariant T) {R : C ⥤ D} (hR : S.Preserves T R) :
    ∃! F : U.B ⟶ R ⋙ V.B, ∀ X, (F.app X).hom (U.b X) = V.b (R.obj X) :=
  hU (V.comp hR)

end FunctorialAdditiveInvariant

variable {C₁ C₂ : Type u} [SmallCategory C₁] [SmallCategory C₂]
  {S₁ : AdditiveStructure C₁} {S₂ : AdditiveStructure C₂}

namespace FunctorialAdditiveInvariant

/-- The target of the pairing (1.32): `T(Y₂)` is the group of natural transformations
`U₁(?) → U(? × Y₂)`, a morphism `f` acting by composition with `U(id × f)`. -/
def pairingTarget (μ : C₁ ⥤ C₂ ⥤ C) (U₁ : FunctorialAdditiveInvariant S₁)
    (U : FunctorialAdditiveInvariant S) : C₂ ⥤ AddCommGrpCat.{u} :=
  μ.flip ⋙ (Functor.whiskeringRight C₁ C AddCommGrpCat.{u}).obj U.B ⋙
    preadditiveCoyoneda.obj (Opposite.op U₁.B)

lemma pairingTarget_obj (μ : C₁ ⥤ C₂ ⥤ C) (U₁ : FunctorialAdditiveInvariant S₁)
    (U : FunctorialAdditiveInvariant S) (Y₂ : C₂) :
    ((pairingTarget μ U₁ U).obj Y₂ : Type u) = (U₁.B ⟶ μ.flip.obj Y₂ ⋙ U.B) := rfl

lemma pairingTarget_map_app (μ : C₁ ⥤ C₂ ⥤ C) (U₁ : FunctorialAdditiveInvariant S₁)
    (U : FunctorialAdditiveInvariant S) {Y₂ Y₂' : C₂} (f : Y₂ ⟶ Y₂')
    (α : U₁.B ⟶ μ.flip.obj Y₂ ⋙ U.B) (Y₁ : C₁) (x : U₁.B.obj Y₁) :
    ((((pairingTarget μ U₁ U).map f).hom α : U₁.B ⟶ μ.flip.obj Y₂' ⋙ U.B).app Y₁).hom x =
      (U.B.map ((μ.obj Y₁).map f)).hom ((α.app Y₁).hom x) := rfl

/-- Evaluation of `α ∈ T(Y₂)` at `Y₁`: `α(Y₁) : U₁(Y₁) → U(Y₁ × Y₂)`. -/
def evalT (μ : C₁ ⥤ C₂ ⥤ C) (U₁ : FunctorialAdditiveInvariant S₁)
    (U : FunctorialAdditiveInvariant S) (Y₂ : C₂) (Y₁ : C₁) :
    (pairingTarget μ U₁ U).obj Y₂ →+ (U₁.B.obj Y₁ →+ U.B.obj ((μ.obj Y₁).obj Y₂)) where
  toFun α := ((α : U₁.B ⟶ μ.flip.obj Y₂ ⋙ U.B).app Y₁).hom
  map_zero' := rfl
  map_add' _ _ := rfl

lemma evalT_map (μ : C₁ ⥤ C₂ ⥤ C) (U₁ : FunctorialAdditiveInvariant S₁)
    (U : FunctorialAdditiveInvariant S) {Y₂ Y₂' : C₂} (f : Y₂ ⟶ Y₂')
    (α : (pairingTarget μ U₁ U).obj Y₂) (Y₁ : C₁) (x : U₁.B.obj Y₁) :
    evalT μ U₁ U Y₂' Y₁ (((pairingTarget μ U₁ U).map f).hom α) x =
      (U.B.map ((μ.obj Y₁).map f)).hom (evalT μ U₁ U Y₂ Y₁ α x) := rfl

/-- The natural pairing `P(Y₁, Y₂) : U₁(Y₁) ⊗ U₂(Y₂) → U(Y₁ × Y₂)` of a natural transformation
`F : U₂ → T`, as a biadditive map: `P(x₁, x₂) = F(Y₂)(x₂)(Y₁)(x₁)`. -/
def pairing {μ : C₁ ⥤ C₂ ⥤ C} {U₁ : FunctorialAdditiveInvariant S₁}
    {U : FunctorialAdditiveInvariant S} {U₂ : FunctorialAdditiveInvariant S₂}
    (F : U₂.B ⟶ pairingTarget μ U₁ U) (Y₁ : C₁) (Y₂ : C₂) :
    U₁.B.obj Y₁ →+ U₂.B.obj Y₂ →+ U.B.obj ((μ.obj Y₁).obj Y₂) :=
  ((evalT μ U₁ U Y₂ Y₁).comp (F.app Y₂).hom).flip

variable {μ : C₁ ⥤ C₂ ⥤ C} {U₁ : FunctorialAdditiveInvariant S₁}

/-- The natural transformation `t(Y₂) : U₁(?) → U(? × Y₂)` with `u₁(Y₁) ↦ u(Y₁ × Y₂)`. -/
lemma existsUnique_pairingElem (hU₁ : U₁.IsUniversal) (U : FunctorialAdditiveInvariant S)
    (h₁ : ∀ Y₂, S₁.Preserves S (μ.flip.obj Y₂)) (Y₂ : C₂) :
    ∃! α : (pairingTarget μ U₁ U).obj Y₂,
      ∀ Y₁, evalT μ U₁ U Y₂ Y₁ α (U₁.b Y₁) = U.b ((μ.obj Y₁).obj Y₂) :=
  hU₁ (U.comp (h₁ Y₂))

/-- The element `t(Y₂)` of `T(Y₂)`. -/
noncomputable def pairingElem (hU₁ : U₁.IsUniversal) (U : FunctorialAdditiveInvariant S)
    (h₁ : ∀ Y₂, S₁.Preserves S (μ.flip.obj Y₂)) (Y₂ : C₂) : (pairingTarget μ U₁ U).obj Y₂ :=
  (existsUnique_pairingElem hU₁ U h₁ Y₂).exists.choose

lemma pairingElem_spec (hU₁ : U₁.IsUniversal) (U : FunctorialAdditiveInvariant S)
    (h₁ : ∀ Y₂, S₁.Preserves S (μ.flip.obj Y₂)) (Y₂ : C₂) (Y₁ : C₁) :
    evalT μ U₁ U Y₂ Y₁ (pairingElem hU₁ U h₁ Y₂) (U₁.b Y₁) = U.b ((μ.obj Y₁).obj Y₂) :=
  (existsUnique_pairingElem hU₁ U h₁ Y₂).exists.choose_spec Y₁

lemma eq_pairingElem (hU₁ : U₁.IsUniversal) (U : FunctorialAdditiveInvariant S)
    (h₁ : ∀ Y₂, S₁.Preserves S (μ.flip.obj Y₂)) {Y₂ : C₂} {α : (pairingTarget μ U₁ U).obj Y₂}
    (hα : ∀ Y₁, evalT μ U₁ U Y₂ Y₁ α (U₁.b Y₁) = U.b ((μ.obj Y₁).obj Y₂)) :
    α = pairingElem hU₁ U h₁ Y₂ :=
  (existsUnique_pairingElem hU₁ U h₁ Y₂).unique hα (pairingElem_spec hU₁ U h₁ Y₂)

lemma evalT_pairingElem (hU₁ : U₁.IsUniversal) (U : FunctorialAdditiveInvariant S)
    (h₁ : ∀ Y₂, S₁.Preserves S (μ.flip.obj Y₂)) (Y₂ : C₂) (Y₁ : C₁) :
    evalT μ U₁ U Y₂ Y₁ (pairingElem hU₁ U h₁ Y₂) (U₁.b Y₁) = U.b ((μ.obj Y₁).obj Y₂) :=
  pairingElem_spec hU₁ U h₁ Y₂ Y₁

/-- `(T, t)` is a functorial additive invariant for `C₂` (tom Dieck p. 238). -/
noncomputable def pairingInvariant (hU₁ : U₁.IsUniversal) (U : FunctorialAdditiveInvariant S)
    (h₁ : ∀ Y₂, S₁.Preserves S (μ.flip.obj Y₂)) (h₂ : ∀ Y₁, S₂.Preserves S (μ.obj Y₁)) :
    FunctorialAdditiveInvariant S₂ where
  B := pairingTarget μ U₁ U
  b Y₂ := pairingElem hU₁ U h₁ Y₂
  map_b {Y₂ Y₂'} f hf := by
    refine (eq_pairingElem hU₁ U h₁ fun Y₁ => ?_)
    rw [evalT_map, evalT_pairingElem]
    exact U.map_b _ ((h₂ Y₁).isHomotopyEquiv hf)
  map_eq {Y₂ Y₂'} f g hfg := by
    apply AddCommGrpCat.hom_ext
    refine AddMonoidHom.ext fun α => NatTrans.ext (funext fun Y₁ =>
      AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_))
    change (U.B.map ((μ.obj Y₁).map f)).hom ((α.app Y₁).hom x) =
      (U.B.map ((μ.obj Y₁).map g)).hom ((α.app Y₁).hom x)
    rw [U.map_eq ((h₂ Y₁).homotopic hfg)]
  b_square {X₀ X₁ X₂ X k l j₁ j₂} h := by
    refine (eq_pairingElem hU₁ U h₁ fun Y₁ => ?_).symm
    simp only [map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, evalT_map,
      evalT_pairingElem]
    rw [U.b_square ((h₂ Y₁).isSquare h), (μ.obj Y₁).map_comp]
  b_empty := by
    refine (eq_pairingElem hU₁ U h₁ fun Y₁ => ?_).symm
    obtain ⟨e, he⟩ := (h₂ Y₁).empty
    rw [map_zero, AddMonoidHom.zero_apply, ← U.map_b e he, U.b_empty, map_zero]

/-- **tom Dieck IV (1.32)**, the external product formula: let `μ : C₁ × C₂ → C` (as a curried
bifunctor `(Y₁, Y₂) ↦ Y₁ × Y₂`) preserve the additive structure in each variable, let `(U₁, u₁)`,
`(U₂, u₂)` be universal and `(U, u)` a functorial additive invariant for `C`. There is a unique
natural pairing `P(Y₁, Y₂) : U₁(Y₁) ⊗ U₂(Y₂) → U(Y₁ × Y₂)` with `u₁(Y₁) ⊗ u₂(Y₂) ↦ u(Y₁ × Y₂)`.
Here a natural pairing is a natural transformation `F : U₂ → T`,
`T(Y₂) = Hom(U₁(?), U(? × Y₂))`, and `P(Y₁, Y₂)(x₁ ⊗ x₂) = F(Y₂)(x₂)(Y₁)(x₁)`. -/
theorem exists_unique_pairing (hU₁ : U₁.IsUniversal) (U : FunctorialAdditiveInvariant S)
    (h₁ : ∀ Y₂, S₁.Preserves S (μ.flip.obj Y₂)) (h₂ : ∀ Y₁, S₂.Preserves S (μ.obj Y₁))
    {U₂ : FunctorialAdditiveInvariant S₂} (hU₂ : U₂.IsUniversal) :
    ∃! F : U₂.B ⟶ pairingTarget μ U₁ U, ∀ (Y₁ : C₁) (Y₂ : C₂),
      pairing F Y₁ Y₂ (U₁.b Y₁) (U₂.b Y₂) = U.b ((μ.obj Y₁).obj Y₂) := by
  obtain ⟨F, hF, hFu⟩ := hU₂ (pairingInvariant hU₁ U h₁ h₂)
  refine ⟨(F : U₂.B ⟶ pairingTarget μ U₁ U), fun Y₁ Y₂ => ?_, fun F' hF' => hFu F' fun Y₂ => ?_⟩
  · change evalT μ U₁ U Y₂ Y₁ ((F.app Y₂).hom (U₂.b Y₂)) (U₁.b Y₁) = _
    rw [show (F.app Y₂).hom (U₂.b Y₂) = pairingElem hU₁ U h₁ Y₂ from hF Y₂]
    exact evalT_pairingElem hU₁ U h₁ Y₂ Y₁
  · exact eq_pairingElem hU₁ U h₁ fun Y₁ => hF' Y₁ Y₂

end FunctorialAdditiveInvariant

end Formulas

end TopComb
