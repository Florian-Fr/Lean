module

public import TopComb.TransformationGroups.FundamentalOrbit

/-!
# The ordinary fundamental groupoid inside the equivariant category

Use the free homogeneous orbit. An equivariant map out of that orbit is
determined by an arbitrary point, and the arrows lying over the identity
are precisely the ordinary fundamental groupoid morphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace TopComb.FundamentalOrbit

variable (G X : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T1Space G]

/-- The free orbit. -/
def freeOrbit : OrbitCat G := ⟨⊥, isClosed_singleton⟩

def freePoint : X ≃ₜ EquivariantMap G (G ⧸ (freeOrbit G).sub) X := by
  let e : X ≃ₜ {a : X // ∀ h ∈ (⊥ : Subgroup G), h • a = a} :=
    { toFun := fun a => ⟨a, fun h hh => by rw [show h = 1 from hh, one_smul]⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  exact e.trans (fixedPointHomeomorph (⊥ : Subgroup G)).symm

/-- The ordinary fundamental groupoid acts by paths over the free orbit. -/
def ofSpace : FundamentalGroupoid X ⥤ FundamentalOrbit G X :=
  FundamentalGroupoid.map ⟨freePoint G X, (freePoint G X).continuous⟩ ⋙
    ofGroupoid G X (freeOrbit G)

instance : (ofSpace G X).Faithful where
  map_injective {a b} p q h := by
    let e := freePoint G X
    let c : C(X, EquivariantMap G (G ⧸ (freeOrbit G).sub) X) := ⟨e, e.continuous⟩
    let d : C(EquivariantMap G (G ⧸ (freeOrbit G).sub) X, X) := ⟨e.symm, e.symm.continuous⟩
    have he := (ofGroupoid G X (freeOrbit G)).map_injective h
    have hh : p.map c = q.map c := he
    have hr (r : Path.Homotopic.Quotient a.as b.as) : HEq ((r.map c).map d) r := by
      obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective r
      exact Path.Homotopic.hpath_hext (p₁ := (r.map c.continuous).map d.continuous)
        (p₂ := r) (fun t => e.symm_apply_apply _)
    exact eq_of_heq ((hr p).symm.trans ((heq_of_eq (congrArg (fun r => r.map d) hh)).trans (hr q)))

/-- In the trivial-group case there is only one orbit map. -/
instance [Subsingleton G] : (ofSpace G X).Full where
  map_surjective {a b} f := by
    let e := freePoint G X
    let c : C(X, EquivariantMap G (G ⧸ (freeOrbit G).sub) X) := ⟨e, e.continuous⟩
    let d : C(EquivariantMap G (G ⧸ (freeOrbit G).sub) X, X) := ⟨e.symm, e.symm.continuous⟩
    obtain ⟨p, hp⟩ := (ofGroupoid_range (G := G) (X := X) (freeOrbit G)
      (a := FundamentalGroupoid.mk (e a.as)) (b := FundamentalGroupoid.mk (e b.as)) f).mpr
        (EquivariantMap.ext fun _ => by
          let h : Subsingleton (G ⧸ (freeOrbit G).sub) :=
            (QuotientGroup.mk_surjective : Function.Surjective
              (QuotientGroup.mk : G → G ⧸ (freeOrbit G).sub)).subsingleton
          exact h.elim _ _)
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    let r : Path a.as b.as := (p.map d.continuous).cast
      (e.symm_apply_apply _).symm (e.symm_apply_apply _).symm
    have he : r.map c.continuous = p := Path.ext (funext fun _ => e.apply_symm_apply _)
    refine ⟨Path.Homotopic.Quotient.mk r, Eq.trans ?_ hp⟩
    exact congrArg ((ofGroupoid G X (freeOrbit G)).map)
      (congrArg Path.Homotopic.Quotient.mk he)

instance [Subsingleton G] : (ofSpace G X).EssSurj where
  mem_essImage y := by
    obtain ⟨⟨K, hK, m⟩⟩ := y
    have h : K = ⊥ := Subgroup.eq_bot_iff_forall K |>.mpr fun _ _ => Subsingleton.elim _ _
    subst K
    obtain ⟨a, ha⟩ := (freePoint G X).surjective m
    change freePoint G X a = m at ha
    subst m
    exact ⟨FundamentalGroupoid.mk a, ⟨Iso.refl _⟩⟩

instance [Subsingleton G] : (ofSpace G X).IsEquivalence where

end TopComb.FundamentalOrbit
