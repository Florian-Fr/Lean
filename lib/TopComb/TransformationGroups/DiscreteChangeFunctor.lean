module

public import TopComb.TransformationGroups.DiscreteChange

/-!
# Equivalence with the intrinsic subgroup fundamental category

The extension of orbit maps and the homeomorphism on equivariant maps to the
space transport paths and the change-of-endpoint relation. Path lifting for
orbit maps gives faithfulness after dividing out by this relation.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology MulAction
open scoped unitInterval

universe u

namespace TopComb.DiscreteSubgroup

open DiscreteFundamental

local notation "Q" => Path.Homotopic.Quotient

section Path

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]

theorem qBijection (e : A ≃ₜ B) {a a' : A} {b b' : B}
    (h : b = e a) (h' : b' = e a') :
    Function.Bijective (fun p : Q a a' => (p.map (⟨e, e.continuous⟩ : C(A,B))).cast h h') := by
  subst b b'
  let f (p : Q a a') := (p.map (⟨e, e.continuous⟩ : C(A,B))).cast rfl rfl
  let g (p : Q (e a) (e a')) := (p.map (⟨e.symm, e.symm.continuous⟩ : C(B,A))).cast
    (e.symm_apply_apply a).symm (e.symm_apply_apply a').symm
  have hl : Function.LeftInverse g f := by
    intro p
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    exact congrArg Path.Homotopic.Quotient.mk
      (Path.ext (funext fun t => e.symm_apply_apply (p t)))
  have hr : Function.RightInverse g f := by
    intro p
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    exact congrArg Path.Homotopic.Quotient.mk
      (Path.ext (funext fun t => e.apply_symm_apply (p t)))
  exact ⟨hl.injective, hr.surjective⟩

end Path

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Subgroup G} [IsClosed (H : Set G)] [CompactSpace H]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {x y z : DiscreteFundamental H X}

/-- Extend both the orbit map and the path. -/
def indArrow (f : Arrow x y) : Arrow (indObj x).obj (indObj y).obj :=
  ⟨baseExpand x y f.base, (f.path.map ⟨expand x.sub, (expand x.sub).continuous⟩).cast
    rfl (expand_comp x y f.base y.map)⟩

theorem pathBijection (a : EquivariantMap H x.Orb y.Orb) :
    Function.Bijective (β := Q (indObj x).obj.map ((indObj y).obj.map.comp (baseExpand x y a)))
      (fun p : Q x.map (y.map.comp a) => (indArrow (x := x) (y := y) ⟨a, p⟩).path) :=
  qBijection (expand x.sub) rfl (expand_comp x y a y.map)

variable [CompactSpace G]

theorem indArrow_trans (f : Arrow x y) {b : EquivariantMap H x.Orb y.Orb}
    (p : Path f.base b) :
    (indArrow (x := x) (y := y) ⟨b, f.path.trans
      (Path.Homotopic.Quotient.mk (p.map (eqPost y.map).continuous))⟩).path =
    (indArrow f).path.trans (Path.Homotopic.Quotient.mk
      ((p.map (baseExpand x y).continuous).map (eqPost (indObj y).obj.map).continuous)) := by
  obtain ⟨a, r⟩ := f
  obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective r
  change Path.Homotopic.Quotient.mk
    (((r.trans (p.map (eqPost y.map).continuous)).map (expand x.sub).continuous).cast
      rfl (expand_comp x y b y.map)) =
    Path.Homotopic.Quotient.mk (((r.map (expand x.sub).continuous).cast rfl
      (expand_comp x y a y.map)).trans ((p.map (baseExpand x y).continuous).map
        (eqPost (indObj y).obj.map).continuous))
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext s
  change expand x.sub ((r.trans (p.map (eqPost y.map).continuous)) s) = _
  erw [Path.trans_apply, Path.trans_apply]
  split
  · rfl
  · exact (expand_comp x y _ y.map).symm

variable [Finite (G ⧸ H)]

theorem indArrow_rel (f g : Arrow x y) : (indArrow f).Rel (indArrow g) ↔ f.Rel g := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨q, rfl⟩ := baseExpand_path x y f.base g.base p
    refine ⟨q, (pathBijection (x := x) (y := y) g.base).1 ?_⟩
    exact (indArrow_trans f q).trans hp
  · rintro ⟨p, hp⟩
    refine ⟨p.map (baseExpand x y).continuous, (indArrow_trans f p).symm.trans ?_⟩
    rw [hp]


omit [Finite (G ⧸ H)] [CompactSpace G] in
theorem indArrow_id (x : DiscreteFundamental H X) :
    indArrow (Arrow.identity x) = Arrow.identity (indObj x).obj := by
  apply (Arrow.mk.injEq ..).mpr
  exact ⟨baseExpand_id x, Path.Homotopic.hpath_hext
    (p₁ := ((Path.refl x.map).map (expand x.sub).continuous).cast rfl
      (expand_comp x x (EquivariantMap.id _ _) x.map))
    (p₂ := Path.refl (indObj x).obj.map) (fun _ => rfl)⟩

omit [Finite (G ⧸ H)] in
theorem indArrow_comp (f : Arrow x y) (g : Arrow y z) :
    indArrow (f.comp g) = (indArrow f).comp (indArrow g) := by
  obtain ⟨a, r⟩ := f
  obtain ⟨b, s⟩ := g
  obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective r
  obtain ⟨s, rfl⟩ := Path.Homotopic.Quotient.mk_surjective s
  apply (Arrow.mk.injEq ..).mpr
  refine ⟨baseExpand_comp x y z a b, Path.Homotopic.hpath_hext
    (p₁ := ((r.trans (s.map (eqPre a).continuous)).map (expand x.sub).continuous).cast rfl
      (expand_comp x z (b.comp a) z.map))
    (p₂ := ((r.map (expand x.sub).continuous).cast rfl (expand_comp x y a y.map)).trans
      (((s.map (expand y.sub).continuous).cast rfl (expand_comp y z b z.map)).map
        (eqPre (baseExpand x y a)).continuous)) ?_⟩
  intro t
  change expand x.sub ((r.trans (s.map (eqPre a).continuous)) t) = _
  erw [Path.trans_apply, Path.trans_apply]
  split
  · rfl
  · exact (expand_comp x y a _).symm

variable (H X) in
/-- The coordinate change functor. -/
def induced : DiscreteFundamental H X ⥤ DiscreteSubgroup X H where
  obj := indObj
  map {x y} u := ⟨Quotient.map indArrow (fun a b h => (indArrow_rel a b).mpr h) u, by
    obtain ⟨f, rfl⟩ := arrow_surjective u
    exact (piece_eq H).mpr (baseExpand_mem x y f.base)⟩
  map_id x := Subtype.ext (congrArg arrow (indArrow_id x))
  map_comp u v := by
    obtain ⟨f, rfl⟩ := arrow_surjective u
    obtain ⟨g, rfl⟩ := arrow_surjective v
    exact Subtype.ext (congrArg arrow (indArrow_comp f g))


instance : (induced X H).Faithful where
  map_injective := by
    intro x y u v h
    obtain ⟨f, rfl⟩ := arrow_surjective u
    obtain ⟨g, rfl⟩ := arrow_surjective v
    exact arrow_eq.mpr ((indArrow_rel f g).mp (arrow_eq.mp (congrArg Subtype.val h)))

instance : (induced X H).Full where
  map_surjective := by
    rintro x y ⟨u, hu⟩
    obtain ⟨⟨a, p⟩, rfl⟩ := arrow_surjective u
    obtain ⟨a, rfl⟩ := baseExpand_surjective x y a ((piece_eq H).mp hu)
    obtain ⟨q, hq⟩ := (pathBijection (x := x) (y := y) a).2 p
    refine ⟨arrow ⟨a, q⟩, Subtype.ext ?_⟩
    exact congrArg arrow (congrArg (Arrow.mk _) hq)

instance : (induced X H).EssSurj where
  mem_essImage y := by
    obtain ⟨x, rfl⟩ := indObj_surjective y
    exact ⟨x, ⟨Iso.refl _⟩⟩

instance : (induced X H).IsEquivalence where

end TopComb.DiscreteSubgroup
