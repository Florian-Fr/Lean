module

public import TopComb.EquivariantHomotopy.PairTheories.PairQuotients
public import TopComb.EquivariantHomotopy.StableTheories.CohomologyMackeyStructure
public import TopComb.EquivariantHomotopy.StableTheories.WedgeSupport

/-!
# Products of pairs with finite `G`-sets

For a finite `G`-set `S` and a pair `(X, A)` of `G`-spaces let `S × (X, A) = (S × X, S × A)`
(`TopComb.GTopPair.setProd`). There are isomorphisms, natural in `S` and `(X, A)`:

* `TopComb.SetSmash.plusIso`: `(S × X)⁺ ≅ S⁺ ∧ X⁺`;
* `TopComb.GTopPair.coneIso`: `C((S × A)⁺ → (S × X)⁺) ≅ S⁺ ∧ C(A⁺ → X⁺)`. It is compatible with the
  collapse maps to `S¹ ∧ (S × A)⁺ ≅ S⁺ ∧ (S¹ ∧ A⁺)` (`coneIso_comp_coneToLine`).
* `TopComb.SetSmash.wedgeIso`: `⋁ (S⁺ ∧ X_j) ≅ S⁺ ∧ ⋁ X_j`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set unitInterval

universe u v

namespace TopComb

open PointedGSpace SetSmash

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]

namespace SetSmash

section Plus

variable (S : Type u) [MulAction G S] (X : Type u) [TopologicalSpace X] [MulAction G X]

theorem continuous_plus_mk : Continuous fun p : DiscreteSet S × X ↦
    (mk (addBasepoint X : PointedGSpace.{u} G) (show S from p.1) (Sum.inl p.2) :
      setSmash S (addBasepoint X)) :=
  continuous_prod_of_discrete_left.2 fun s ↦
    (continuous_mk (X := (addBasepoint X : PointedGSpace.{u} G)) (show S from s)).comp
      continuous_inl

/-- The map `S⁺ ∧ X⁺ → (S × X)⁺`. -/
def plusInv : setSmash S (addBasepoint X : PointedGSpace.{u} G) ⟶
    addBasepoint (DiscreteSet S × X) :=
  desc (fun s x ↦ Sum.map (fun x ↦ ((show DiscreteSet S from s), x)) id x)
    (fun s ↦ (Continuous.prodMk_right (show DiscreteSet S from s)).sumMap continuous_id)
    (fun g s x ↦ by rcases x with x | x <;> rfl) fun _ ↦ rfl

/-- **The isomorphism `(S × X)⁺ ≅ S⁺ ∧ X⁺`.** -/
def plusIso : (addBasepoint (DiscreteSet S × X) : PointedGSpace.{u} G) ≅
    setSmash S (addBasepoint X) where
  hom := ⟨⟨⟨Sum.elim (fun p ↦ mk (addBasepoint X : PointedGSpace.{u} G) (show S from p.1)
    (Sum.inl p.2)) fun _ ↦ (setSmash S (addBasepoint X : PointedGSpace.{u} G)).pt,
      (continuous_plus_mk S X).sumElim continuous_const⟩, fun g p ↦ by
    rcases p with p | p
    exacts [rfl, ((setSmash S (addBasepoint X : PointedGSpace.{u} G)).smul_pt g).symm]⟩, rfl⟩
  inv := plusInv S X
  hom_inv_id := hom_ext_apply fun p ↦ by
    rcases p with p | p
    exacts [rfl, (PointedGSpace.map (plusInv S X (G := G))).2]
  inv_hom_id := hom_ext fun s x ↦ by
    rcases x with x | x
    exacts [rfl, (mk_pt (X := (addBasepoint X : PointedGSpace.{u} G)) s).symm]

end Plus

/-! ### Wedges -/

section Wedge

variable (S : Type u) [MulAction G S] {J : Type u} (X : J → PointedGSpace.{u} G)

/-- The function `⋁ X_j → ⋁ (S⁺ ∧ X_j)` for `s ∈ S`. -/
def wedgeFun (s : S) : C(wedge X, wedge fun j ↦ setSmash S (X j)) :=
  AdjunctionSpace.desc (A := (wedgePoints X : Set (Σ j, X j))) (f := fun _ ↦ PUnit.unit.{u + 1})
    ⟨fun p : Σ j, X j ↦ (PointedGSpace.map (wedgeIncl (fun j ↦ setSmash S (X j)) p.1)).1
      (mk (X p.1) s p.2), continuous_sigma fun j ↦ (PointedGSpace.map (wedgeIncl
        (fun j ↦ setSmash S (X j)) j)).1.continuous.comp (continuous_mk s)⟩
    ⟨fun _ ↦ (wedge fun j ↦ setSmash S (X j)).pt, continuous_const⟩ (by
      rintro ⟨⟨j, x⟩, hx⟩
      obtain rfl : x = (X j).pt := hx
      exact (congrArg (PointedGSpace.map (wedgeIncl (fun j ↦ setSmash S (X j)) j)).1
        (mk_pt (X := X j) s)).trans (PointedGSpace.map (wedgeIncl _ j)).2)

/-- **The isomorphism `⋁ (S⁺ ∧ X_j) ≅ S⁺ ∧ ⋁ X_j`.** -/
def wedgeIso : (wedge fun j ↦ setSmash S (X j)) ≅ setSmash S (wedge X) where
  hom := wedgeDesc fun j ↦ mapRight S (wedgeIncl X j)
  inv := desc (fun s ↦ wedgeFun S X s) (fun s ↦ (wedgeFun S X s).continuous) (fun g s y ↦ by
    rcases Collapse.mk_or_pt y with ⟨⟨j, x⟩, rfl⟩ | rfl
    · rfl
    · exact ((wedge fun j ↦ setSmash S (X j)).smul_pt g).symm) fun _ ↦ rfl
  hom_inv_id := wedge_hom_ext fun j ↦ hom_ext fun s x ↦ rfl
  inv_hom_id := hom_ext fun s y ↦ by
    rcases Collapse.mk_or_pt y with ⟨⟨j, x⟩, rfl⟩ | rfl
    · rfl
    · exact (mk_pt (X := wedge X) s).symm

theorem wedgeIncl_comp_wedgeIso (j : J) :
    wedgeIncl (fun j ↦ setSmash S (X j)) j ≫ (wedgeIso S X).hom = mapRight S (wedgeIncl X j) :=
  wedgeIncl_comp_wedgeDesc _ j

end Wedge

end SetSmash

namespace GTopPair

/-- **The pair `S × (X, A) = (S × X, S × A)`.** -/
abbrev setProd (S : Type u) [MulAction G S] (P : GTopPair G) : GTopPair G where
  carrier := DiscreteSet S × P.carrier
  sub :=
    { carrier := {p | p.2 ∈ P.sub}
      smul_mem' := fun g _ h ↦ P.sub.smul_mem g h }

/-- The map `S × (X, A) → S × (Y, B)`. -/
def setProdMap (S : Type u) [MulAction G S] {P Q : GTopPair G} (f : P ⟶ Q) :
    setProd S P ⟶ setProd S Q where
  toMap := ⟨⟨fun p ↦ (p.1, f.toMap p.2), continuous_fst.prodMk
    (f.toMap.continuous.comp continuous_snd)⟩, fun g p ↦ Prod.ext rfl (f.toMap.map_smul g p.2)⟩
  mapsTo p hp := f.mapsTo p.2 hp

/-- The map `S × (X, A) → T × (X, A)` of a map `S → T` of `G`-sets. -/
def setProdPush {S T : Type u} [MulAction G S] [MulAction G T] (φ : S →[G] T) (P : GTopPair G) :
    setProd S P ⟶ setProd T P where
  toMap := ⟨⟨fun p ↦ ((show DiscreteSet T from φ p.1), p.2),
    ((continuous_of_discreteTopology (f := fun s : DiscreteSet S ↦
      (show DiscreteSet T from φ s))).comp continuous_fst).prodMk continuous_snd⟩,
        fun g p ↦ Prod.ext (φ.map_smul g p.1) rfl⟩
  mapsTo _ hp := hp

/-! ### The mapping cone of `S × (X, A)` -/

section Cone

variable (S : Type u) [MulAction G S] (P : GTopPair G)

/-- The isomorphism `(S × A)⁺ ≅ S⁺ ∧ A⁺` for the subspace of a pair. -/
def subIso : (addBasepoint (setProd S P).sub : PointedGSpace.{u} G) ≅
    setSmash S (addBasepoint P.sub) :=
  Iso.trans
    { hom := plusHom (X := (setProd S P).sub) (Y := DiscreteSet S × P.sub)
        ⟨⟨fun p ↦ (p.1.1, ⟨p.1.2, p.2⟩), (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)⟩, fun _ _ ↦ rfl⟩
      inv := plusHom (X := DiscreteSet S × P.sub) (Y := (setProd S P).sub)
        ⟨⟨fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩, (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩, fun _ _ ↦ rfl⟩
      hom_inv_id := hom_ext_apply fun x ↦ by rcases x with x | x <;> rfl
      inv_hom_id := hom_ext_apply fun x ↦ by rcases x with x | x <;> rfl }
    (plusIso S P.sub)

/-- The isomorphism `(S × X)⁺ ≅ S⁺ ∧ X⁺` for the space of a pair. -/
def spaceIso : (addBasepoint (setProd S P).carrier : PointedGSpace.{u} G) ≅
    setSmash S (addBasepoint P.carrier) := plusIso S P.carrier

theorem subIso_comp : (subIso S P).hom ≫ mapRight S P.plusIncl =
    (setProd S P).plusIncl ≫ (spaceIso S P).hom :=
  hom_ext_apply fun x ↦ by
    rcases x with x | x
    exacts [rfl, (PointedGSpace.map (mapRight S P.plusIncl)).2]

theorem subIso_inv_comp : (subIso S P).inv ≫ (setProd S P).plusIncl =
    mapRight S P.plusIncl ≫ (spaceIso S P).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, subIso_comp, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- **The isomorphism `C((S × A)⁺ → (S × X)⁺) ≅ S⁺ ∧ C(A⁺ → X⁺)`.** -/
def coneIso : (setProd S P).coneSpace ≅ setSmash S P.coneSpace where
  hom := coneMap _ _ _ _ (subIso_comp S P) ≫ ofCone S P.plusIncl
  inv := toCone S P.plusIncl ≫ coneMap _ _ _ _ (subIso_inv_comp S P)
  hom_inv_id := cone_hom_ext _ (fun x t ↦ by
      rcases x with x | x
      · rfl
      · refine Eq.trans ?_ (conePoint_pt (setProd S P).plusIncl t).symm
        exact (congrArg (PointedGSpace.map ((coneMap _ _ _ _ (subIso_comp S P) ≫
          ofCone S P.plusIncl) ≫ toCone S P.plusIncl ≫ coneMap _ _ _ _
            (subIso_inv_comp S P))).1 (conePoint_pt (setProd S P).plusIncl t)).trans
              (PointedGSpace.map _).2) fun y ↦ by
    rcases y with y | y
    · rfl
    · exact (PointedGSpace.map ((coneMap _ _ _ _ (subIso_comp S P) ≫
        ofCone S P.plusIncl) ≫ toCone S P.plusIncl ≫ coneMap _ _ _ _ (subIso_inv_comp S P))).2
  inv_hom_id := SetSmash.hom_ext fun s z ↦ MappingCone.induction
    (hx₀ := (addBasepoint P.sub : PointedGSpace.{u} G).smul_pt) (f := PointedGSpace.map P.plusIncl)
    (p := fun z ↦ (PointedGSpace.map ((toCone S P.plusIncl ≫ coneMap _ _ _ _
      (subIso_inv_comp S P)) ≫ coneMap _ _ _ _ (subIso_comp S P) ≫ ofCone S P.plusIncl)).1
        (SetSmash.mk P.coneSpace s z) = SetSmash.mk P.coneSpace s z)
    (fun x t ↦ by
      rcases x with x | x
      · rfl
      · refine Eq.trans ?_ ((congrArg (SetSmash.mk P.coneSpace s) (conePoint_pt P.plusIncl t)).trans
          (SetSmash.mk_pt s)).symm
        exact (congrArg (fun z ↦ (PointedGSpace.map ((toCone S P.plusIncl ≫ coneMap _ _ _ _
          (subIso_inv_comp S P)) ≫ coneMap _ _ _ _ (subIso_comp S P) ≫ ofCone S P.plusIncl)).1 z)
            ((congrArg (SetSmash.mk P.coneSpace s) (conePoint_pt P.plusIncl t)).trans
              (SetSmash.mk_pt s))).trans
              (PointedGSpace.map _).2) (fun y ↦ by
      rcases y with y | y
      · rfl
      · exact ((congrArg (fun z ↦ (PointedGSpace.map ((toCone S P.plusIncl ≫ coneMap _ _ _ _
          (subIso_inv_comp S P)) ≫ coneMap _ _ _ _ (subIso_comp S P) ≫ ofCone S P.plusIncl)).1 z)
            (SetSmash.mk_pt (X := P.coneSpace) s)).trans (PointedGSpace.map _).2).trans
              (SetSmash.mk_pt s).symm) z

variable {S P}

/-- The isomorphism is natural in the pair. -/
theorem coneIso_naturality {Q : GTopPair G} (f : P ⟶ Q) :
    coneSpaceMap (setProdMap S f) ≫ (coneIso S Q).hom =
      (coneIso S P).hom ≫ mapRight S (coneSpaceMap f) :=
  cone_hom_ext _ (fun x t ↦ by
    rcases x with x | x
    · rfl
    · have h : ∀ {B : PointedGSpace.{u} G} (k : (setProd S P).coneSpace ⟶ B),
          (PointedGSpace.map k).1 (conePoint (setProd S P).plusIncl (Sum.inr x) t) = B.pt :=
        fun k ↦ (congrArg (PointedGSpace.map k).1
          (conePoint_pt (setProd S P).plusIncl t)).trans (PointedGSpace.map k).2
      exact (h _).trans (h _).symm) fun y ↦ by
    rcases y with y | y
    · rfl
    · exact (PointedGSpace.map (coneSpaceMap (setProdMap S f) ≫ (coneIso S Q).hom)).2.trans
        (PointedGSpace.map ((coneIso S P).hom ≫ mapRight S (coneSpaceMap f))).2.symm

/-- The isomorphism is natural in the `G`-set. -/
theorem coneIso_push {S' : Type u} [MulAction G S'] (φ : S →[G] S') :
    coneSpaceMap (setProdPush φ P) ≫ (coneIso S' P).hom =
      (coneIso S P).hom ≫ SetSmash.map φ P.coneSpace :=
  cone_hom_ext _ (fun x t ↦ by
    rcases x with x | x
    · rfl
    · have h : ∀ {B : PointedGSpace.{u} G} (k : (setProd S P).coneSpace ⟶ B),
          (PointedGSpace.map k).1 (conePoint (setProd S P).plusIncl (Sum.inr x) t) = B.pt :=
        fun k ↦ (congrArg (PointedGSpace.map k).1
          (conePoint_pt (setProd S P).plusIncl t)).trans (PointedGSpace.map k).2
      exact (h _).trans (h _).symm) fun y ↦ by
    rcases y with y | y
    · rfl
    · exact (PointedGSpace.map (coneSpaceMap (setProdPush φ P) ≫ (coneIso S' P).hom)).2.trans
        (PointedGSpace.map ((coneIso S P).hom ≫ SetSmash.map φ P.coneSpace)).2.symm

variable (S P)

/-- **The isomorphism is compatible with the maps to the suspensions** `S¹ ∧ (S × A)⁺` and
`S⁺ ∧ (S¹ ∧ A⁺)`. -/
theorem coneIso_comp_coneToLine :
    (coneIso S P).hom ≫ mapRight S (coneToLine P.plusIncl) =
      coneToLine (setProd S P).plusIncl ≫
        (suspension (TrivialRep G 1)).map (subIso S P).hom ≫
          exchange (TrivialRep G 1) S (addBasepoint P.sub) :=
  cone_hom_ext _ (fun x t ↦ by
    rcases x with x | x
    · exact (exchange_mk (TrivialRep G 1) S (addBasepoint P.sub) _ x.1.1
        (Sum.inl ⟨x.1.2, x.2⟩)).symm
    · have h : ∀ {B : PointedGSpace.{u} G} (k : (setProd S P).coneSpace ⟶ B),
          (PointedGSpace.map k).1 (conePoint (setProd S P).plusIncl (Sum.inr x) t) = B.pt :=
        fun k ↦ (congrArg (PointedGSpace.map k).1
          (conePoint_pt (setProd S P).plusIncl t)).trans (PointedGSpace.map k).2
      exact (h _).trans (h _).symm) fun y ↦ by
    rcases y with y | y
    · exact (SetSmash.mk_pt (X := (suspension (TrivialRep G 1)).obj (addBasepoint P.sub)) y.1).trans
        (PointedGSpace.map ((suspension (TrivialRep G 1)).map (subIso S P).hom ≫
          exchange (TrivialRep G 1) S (addBasepoint P.sub))).2.symm
    · exact (PointedGSpace.map ((coneIso S P).hom ≫ mapRight S (coneToLine P.plusIncl))).2.trans
        (PointedGSpace.map (coneToLine (setProd S P).plusIncl ≫
          (suspension (TrivialRep G 1)).map (subIso S P).hom ≫
            exchange (TrivialRep G 1) S (addBasepoint P.sub))).2.symm

end Cone

end GTopPair

end TopComb
