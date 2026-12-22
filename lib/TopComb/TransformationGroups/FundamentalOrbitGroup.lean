module

public import TopComb.TransformationGroups.FundamentalOrbitTopology

/-!
# Continuity of multiplication and inversion in the automorphism extension

Concatenation gives multiplication on representatives. Inversion reverses
the path and pulls it back by the inverse orbit map. The open quotient of
representatives permits descent of both continuity statements, including
joint continuity for the product.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology TauCeti
open scoped unitInterval

universe u

namespace TopComb.FundamentalOrbit

open DiscreteFundamental

local notation "Q" => Path.Homotopic.Quotient

private theorem trans_cast_heq {A : Type u} [TopologicalSpace A] {a b c d : A}
    (p : Q a b) (q : Q b c) (h : d = c) :
    HEq (p.trans (q.cast rfl h)) (p.trans q) := by
  subst c
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (x : FundamentalOrbit G X)

/-- A path representing the product of two fundamental automorphisms. -/
def productPath (p : x.Representative × x.Representative) :
    Path x.point.map (x.lift (x.forgetPath p.1 * x.forgetPath p.2)).proj :=
  (x.repPath p.2).trans ((x.repPath p.1).map
    (eqPre (data (x.forgetPath p.2).asIso.hom).base).continuous)

theorem productPath_mk (p : x.Representative × x.Representative) :
    UniversalCover.ofBasedPath x.point.map (BasedPath.ofPath (x.productPath p)) =
      x.lift (x.forgetPath p.1 * x.forgetPath p.2) := by
  rw [UniversalCover.ofBasedPath_ofPath]
  refine UniversalCover.ext rfl (heq_of_eq ?_)
  unfold productPath
  erw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_map,
    repPath_mk, repPath_mk]
  rfl

theorem productPath_continuous :
    Continuous (fun p : x.Representative × x.Representative =>
      BasedPath.ofPath (x.productPath p)) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  let T := x.Representative × x.Representative
  have h₂ : Continuous (fun p : T × I => x.repPath p.1.2 p.2) :=
    x.repPath_continuous.comp (continuous_snd.prodMap continuous_id)
  have h₁ : Continuous (fun p : T × I => x.repPath p.1.1 p.2) :=
    x.repPath_continuous.comp (continuous_fst.prodMap continuous_id)
  have ha : Continuous (fun p : T × I => (data (x.forgetPath p.1.2).asIso.hom).base) :=
    x.continuous_base.comp (x.continuous_forgetPath.comp (continuous_snd.comp continuous_fst))
  exact Path.trans_continuous_family (a := fun _ : T => x.point.map)
    (b := fun p => x.point.map.comp (data (x.forgetPath p.2).asIso.hom).base)
    (c := fun p => (x.lift (x.forgetPath p.1 * x.forgetPath p.2)).proj)
    (fun p => x.repPath p.2) h₂
    (fun p => (x.repPath p.1).map (eqPre (data (x.forgetPath p.2).asIso.hom).base).continuous)
    (continuous_eqcomp.comp (ha.prodMk h₁))

omit [ContinuousSMul G X] in
theorem inverse_endpoint (a : Aut x) :
    x.point.map = (eqPre (data a.asIso.inv).base)
      (x.point.map.comp (data a.asIso.hom).base) := by
  have he : (data a.asIso.hom).base.comp (data a.asIso.inv).base =
      EquivariantMap.id G _ := congrArg (fun f => (data f).base) a.asIso.inv_hom_id
  change x.point.map = x.point.map.comp ((data a.asIso.hom).base.comp (data a.asIso.inv).base)
  rw [he]
  rfl

/-- A path representing the inverse automorphism. -/
def inversePath (u : x.Representative) :
    Path x.point.map (x.lift (x.forgetPath u)⁻¹).proj :=
  ((x.repPath u).symm.map (eqPre (data (x.forgetPath u).asIso.inv).base).continuous).cast
    (x.inverse_endpoint _) rfl

theorem inversePath_mk (u : x.Representative) :
    UniversalCover.ofBasedPath x.point.map (BasedPath.ofPath (x.inversePath u)) =
      x.lift (x.forgetPath u)⁻¹ := by
  rw [UniversalCover.ofBasedPath_ofPath]
  refine UniversalCover.ext rfl (heq_of_eq ?_)
  let a := x.forgetPath u
  let s := (data a.asIso.inv).path
  let r := (data a.asIso.hom).path.map (eqPre (data a.asIso.inv).base)
  let q := r.cast rfl (x.inverse_endpoint a)
  have h : s.trans q = Path.Homotopic.Quotient.refl x.point.map :=
    eq_of_heq ((trans_cast_heq s r (x.inverse_endpoint a)).trans
      (Arrow.mk.inj a.asIso.inv_hom_id).2)
  have hq : Path.Homotopic.Quotient.mk (x.inversePath u) = q.symm := by
    unfold q r a
    rw [← x.repPath_mk u]
    rfl
  change Path.Homotopic.Quotient.mk (x.inversePath u) = s
  rw [hq]
  exact (Path.Homotopic.Quotient.refl_trans q.symm).symm.trans (by
    erw [← h, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl])

theorem inversePath_continuous :
    Continuous (fun u : x.Representative => BasedPath.ofPath (x.inversePath u)) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h : Continuous fun p : x.Representative × I => (x.repPath p.1).symm p.2 :=
    x.repPath_continuous.comp (continuous_id.prodMap unitInterval.continuous_symm)
  have ha : Continuous (fun p : x.Representative × I =>
      (data (x.forgetPath p.1).asIso.inv).base) :=
    x.continuous_inverse_base.comp (x.continuous_forgetPath.comp continuous_fst)
  exact continuous_eqcomp.comp (ha.prodMk h)

variable [LocallyPathConnectedSpace x.Space] [SemilocallySimplyConnectedSpace x.Space]

/-- The automorphism group has the topological group structure of (10.8). -/
instance : IsTopologicalGroup (Aut x) where
  continuous_mul := by
    apply (x.aut_continuous_iff).mpr
    constructor
    · exact ((x.continuous_componentHom.comp continuous_fst).mul
        (x.continuous_componentHom.comp continuous_snd)).congr fun p =>
          (map_mul _ p.1 p.2).symm
    · have ho := x.open_forgetPath.prodMap x.open_forgetPath
      have hc := x.continuous_forgetPath.prodMap x.continuous_forgetPath
      have hs := x.forgetPath_surjective.prodMap x.forgetPath_surjective
      apply (ho.isQuotientMap hc hs).continuous_iff.mpr
      exact ((UniversalCover.continuous_ofBasedPath _).comp x.productPath_continuous).congr
        x.productPath_mk
  continuous_inv := by
    apply (x.aut_continuous_iff).mpr
    constructor
    · exact x.continuous_componentHom.inv.congr fun a => (map_inv _ a).symm
    · apply (x.open_forgetPath.isQuotientMap x.continuous_forgetPath
        x.forgetPath_surjective).continuous_iff.mpr
      exact ((UniversalCover.continuous_ofBasedPath _).comp x.inversePath_continuous).congr
        x.inversePath_mk

end TopComb.FundamentalOrbit
