module

public import TopComb.TransformationGroups.BundleExercises.PrincipalSubgroups
public import TopComb.ClassifyingSpaces.Circle.TorusModel

/-!
# Maps of classifying spaces of principal bundles

For a continuous homomorphism `ρ : G → A` the map `Bρ : BG → BA` is determined up to homotopy by the
property that it is covered by a map of total spaces which is equivariant along `ρ`. This is the
case of a trivial acting group in (8.22), Exercise 11, of Chapter I of T. tom Dieck, *Transformation
Groups* (de Gruyter, 1987).

* `MilnorJoin.homotopicWith_of_semilinear`: two maps `X → EA` equivariant along `ρ` are homotopic
  through such maps;
* `IsUniversalPrincipal.homotopic_of_semilinear`: the uniqueness of `Bρ` for any universal
  principal `A`-space;
* `homotopic_classifyingMap_of_semilinear`: a map `BG → BA` of the Milnor models which is covered by
  a map equivariant along `ρ` is homotopic to `Bρ`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function TauCeti

namespace TopComb

open MilnorJoin

variable {G A : Type*} [Group G] [Group A] [TopologicalSpace A]

/-- Two maps from a `G`-space to `EA` which are equivariant along a homomorphism `ρ : G → A` are
homotopic through maps equivariant along `ρ`. -/
theorem MilnorJoin.homotopicWith_of_semilinear (ρ : G →* A) {X : Type*} [TopologicalSpace X]
    [MulAction G X] {f f' : C(X, MilnorJoin A)} (hf : ∀ (g : G) x, f (g • x) = ρ g • f x)
    (hf' : ∀ (g : G) x, f' (g • x) = ρ g • f' x) :
    f.HomotopicWith f' fun F => ∀ (g : G) x, F (g • x) = ρ g • F x := by
  let := MulAction.compHom A ρ
  exact equivariant_homotopy (K := G) hf hf'

/-- **Uniqueness of `Bρ`** (tom Dieck, *Transformation Groups*, (8.22), Exercise 11). Let `E → B` be
a principal `G`-bundle and `E'` a universal principal `A`-space. Two maps `B → E'/A` which are
covered by maps `E → E'` equivariant along `ρ : G → A` are homotopic. -/
theorem IsUniversalPrincipal.homotopic_of_semilinear [IsTopologicalGroup A] [TopologicalSpace G]
    {E' : Type*} [TopologicalSpace E'] [MulAction A E'] [ContinuousSMul A E']
    (hE' : IsUniversalPrincipal A E') {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [MulAction G E] {p : E → B} (hp : HasEquivariantCharts G p) (ρ : G →* A) {F F' : C(E, E')}
    (hF : ∀ (g : G) x, F (g • x) = ρ g • F x) (hF' : ∀ (g : G) x, F' (g • x) = ρ g • F' x)
    {f f' : C(B, orbitRel.Quotient A E')} (hf : ∀ x, f (p x) = Quotient.mk _ (F x))
    (hf' : ∀ x, f' (p x) = Quotient.mk _ (F' x)) : f.Homotopic f' := by
  obtain ⟨e⟩ := hE'.nonempty_equiv isUniversalPrincipal_milnorJoin
  have hFF : F.HomotopicWith F' fun K => ∀ (g : G) x, K (g • x) = ρ g • K x := by
    have key (K : C(E, E')) (hK : ∀ (g : G) x, K (g • x) = ρ g • K x) :
        ((e.invFun.comp e.toFun).toContinuousMap.comp K).HomotopicWith K
          fun K => ∀ (g : G) x, K (g • x) = ρ g • K x := by
      obtain ⟨H⟩ := e.left_inv
      refine ⟨⟨H.toHomotopy.comp (.refl K), fun t g x => ?_⟩⟩
      exact (congrArg (fun y => H (t, y)) (hK g x)).trans (H.prop' t (ρ g) (K x))
    obtain ⟨H⟩ := homotopicWith_of_semilinear ρ
      (f := e.toFun.toContinuousMap.comp F)
      (f' := e.toFun.toContinuousMap.comp F')
      (fun g x => (congrArg e.toFun (hF g x)).trans (e.toFun.map_smul _ _))
      fun g x => (congrArg e.toFun (hF' g x)).trans (e.toFun.map_smul _ _)
    refine (key F hF).symm.trans (.trans ⟨⟨(ContinuousMap.Homotopy.refl
      e.invFun.toContinuousMap).comp H.toHomotopy, fun t g x => ?_⟩⟩ (key F' hF'))
    exact (congrArg e.invFun (H.prop' t g x)).trans
      (e.invFun.map_smul _ _)
  obtain ⟨H⟩ := hFF
  let Q : C(unitInterval × E, unitInterval × B) :=
    (ContinuousMap.id _).prodMap ⟨p, hp.continuous_proj⟩
  have hQ : IsQuotientMap Q := (IsOpenQuotientMap.id.prodMap hp.isOpenQuotientMap).isQuotientMap
  let q : C(E', orbitRel.Quotient A E') := ⟨Quotient.mk _, continuous_quotient_mk'⟩
  have hc : FactorsThrough (q.comp H.toContinuousMap) Q := by
    rintro ⟨t, x⟩ ⟨s, y⟩ hxy
    obtain rfl : t = s := congrArg Prod.fst hxy
    obtain ⟨g, rfl⟩ := hp.exists_smul_eq (congrArg Prod.snd hxy)
    exact ((congrArg q (H.prop' t g _)).trans (Quotient.sound (mem_orbit _ (ρ g)))).symm
  have hl (t : unitInterval) (x : E) : hQ.lift _ hc (t, p x) = q (H (t, x)) :=
    ContinuousMap.congr_fun (hQ.lift_comp _ hc) (t, x)
  refine ⟨⟨hQ.lift _ hc, fun b => ?_, fun b => ?_⟩⟩
  all_goals obtain ⟨x, rfl⟩ := hp.isOpenQuotientMap.surjective b
  · exact ((hl 0 x).trans (congrArg q (H.apply_zero x))).trans (hf x).symm
  · exact ((hl 1 x).trans (congrArg q (H.apply_one x))).trans (hf' x).symm

/-- A map `BG → BA` of the Milnor models which is covered by a map `EG → EA` equivariant along the
continuous homomorphism `ρ` is homotopic to `Bρ`. -/
theorem homotopic_classifyingMap_of_semilinear [TopologicalSpace G] [IsTopologicalGroup G]
    [IsTopologicalGroup A] (ρ : G →ₜ* A) {F : C(MilnorJoin G, MilnorJoin A)}
    (hF : ∀ (g : G) x, F (g • x) = ρ g • F x) {f : C(Base G, Base A)}
    (hf : ∀ x, f (proj G x) = proj A (F x)) : f.Homotopic (classifyingMap ρ) :=
  isUniversalPrincipal_milnorJoin.homotopic_of_semilinear
    (hasEquivariantCharts_of_numerable isNumerablePrincipal_milnorJoin) ρ.toMonoidHom hF
    (mapHom_smul ρ) hf fun _ => rfl

end TopComb
