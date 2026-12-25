module

public import TopComb.TransformationGroups.SemifreeDisks.VanKampenRemoval
public import TopComb.ClassifyingSpaces.OrbitDimension.OrbitTriples
public import TopComb.ClassifyingSpaces.FiniteSkeleta.RelativeGysin

/-!
# Orbit spaces after the removal of a product tube

Let a group `G` act on a space `X` that is covered by two open invariant subsets `O` and `U`, and
let `U ≅ Z × T` equivariantly, where `G` acts trivially on `T`, such that `O ∩ U` corresponds to
`Z' × T`. If `X/G`, `Z/G` and `Z'/G` are simply connected, then `O/G` is simply connected
(`simplyConnectedSpace_orbit_of_tube`). In the applications `U` is a tube about a fixed point set
and `O` is the complement of the fixed point set.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open TopComb.RelativeDouble (orbitSet mk_mem_orbitSet)

namespace TopComb.SemifreeDisks

variable {G : Type} [Group G]

section Homeomorphisms

variable {X Y : Type} [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y]

/-- An equivariant homeomorphism induces a homeomorphism of the orbit spaces. -/
def orbitCongr (e : X ≃ₜ Y) (he : ∀ (g : G) x, e (g • x) = g • e x) :
    orbitRel.Quotient G X ≃ₜ orbitRel.Quotient G Y where
  toFun := MilnorJoin.onOrbits (e : C(X, Y)) he
  invFun := MilnorJoin.onOrbits (e.symm : C(Y, X)) fun g y =>
    e.injective (by
      change e (e.symm (g • y)) = e (g • e.symm y)
      rw [he, e.apply_symm_apply, e.apply_symm_apply])
  left_inv q := by
    induction q using Quotient.inductionOn with | _ x
    exact congrArg (Quotient.mk (orbitRel G X)) (e.symm_apply_apply x)
  right_inv q := by
    induction q using Quotient.inductionOn with | _ y
    exact congrArg (Quotient.mk (orbitRel G Y)) (e.apply_symm_apply y)
  continuous_toFun := map_continuous _
  continuous_invFun := map_continuous _

@[simp] theorem orbitCongr_mk (e : X ≃ₜ Y) (he : ∀ (g : G) x, e (g • x) = g • e x) (x : X) :
    orbitCongr e he (Quotient.mk (orbitRel G X) x) = Quotient.mk (orbitRel G Y) (e x) := rfl

/-- The points of the invariant subset `L` that lie in the invariant subset `O`. -/
def restrictSub (O L : SubMulAction G X) : SubMulAction G L where
  carrier := {x | (x : X) ∈ O}
  smul_mem' g _ hx := O.smul_mem g hx

omit [TopologicalSpace X] in
@[simp] theorem mem_restrictSub {O L : SubMulAction G X} {x : L} :
    x ∈ restrictSub O L ↔ (x : X) ∈ O := Iff.rfl

/-- The orbit space of an invariant subset, as a subspace of the orbit space. -/
def orbitHomeo [ContinuousConstSMul G X] (S : SubMulAction G X) :
    orbitRel.Quotient G S ≃ₜ ↥(orbitSet S) :=
  (OrbitPairs.isEmbedding_onOrbits (G := G) (E := S) (P := X)
    ⟨Subtype.val, continuous_subtype_val⟩ (fun _ _ => rfl)
    IsEmbedding.subtypeVal).toHomeomorph.trans (Homeomorph.setCongr (by
    ext q
    induction q using Quotient.inductionOn with | _ x
    refine ⟨?_, fun hx => ⟨Quotient.mk _ ⟨x, (mk_mem_orbitSet S).1 hx⟩, rfl⟩⟩
    rintro ⟨y, hy⟩
    induction y using Quotient.inductionOn with | _ y
    rw [← hy]
    exact (mk_mem_orbitSet S).2 y.2))

@[simp] theorem orbitHomeo_mk [ContinuousConstSMul G X] (S : SubMulAction G X) (x : S) :
    (orbitHomeo S (Quotient.mk _ x) : orbitRel.Quotient G X) = Quotient.mk _ (x : X) := rfl

/-- The orbit space of a space `X ≅ Z × T`, where the group acts trivially on the factor `T`, is
the product of `T` and the orbit space of `Z`. -/
def orbitProd {Z T : Type} [TopologicalSpace Z] [MulAction G Z] [ContinuousConstSMul G Z]
    [TopologicalSpace T] (e : X ≃ₜ Z × T) (he : ∀ (g : G) x, e (g • x) = (g • (e x).1, (e x).2)) :
    orbitRel.Quotient G X ≃ₜ T × orbitRel.Quotient G Z where
  toFun := Quotient.lift (fun x => ((e x).2, Quotient.mk (orbitRel G Z) (e x).1)) fun a b hab => by
    obtain ⟨g, rfl⟩ := hab
    change ((e (g • b)).2, Quotient.mk (orbitRel G Z) (e (g • b)).1) = _
    rw [he]
    exact Prod.ext rfl (Quotient.sound ⟨g, rfl⟩)
  invFun x := Quotient.liftOn x.2 (fun z => Quotient.mk (orbitRel G X) (e.symm (z, x.1)))
    fun a b hab => by
      obtain ⟨g, rfl⟩ := hab
      refine Quotient.sound ⟨g, e.injective ?_⟩
      change e (g • e.symm (b, x.1)) = e (e.symm (g • b, x.1))
      rw [he, e.apply_symm_apply, e.apply_symm_apply]
  left_inv q := by
    induction q using Quotient.inductionOn with | _ x
    exact congrArg (Quotient.mk (orbitRel G X)) (e.symm_apply_apply x)
  right_inv := by
    rintro ⟨t, q⟩
    induction q using Quotient.inductionOn with | _ z
    change ((e (e.symm (z, t))).2, Quotient.mk (orbitRel G Z) (e (e.symm (z, t))).1) = _
    rw [e.apply_symm_apply]
  continuous_toFun := by
    refine Continuous.quotient_lift ?_ _
    exact (continuous_snd.comp e.continuous).prodMk
      (continuous_quotient_mk'.comp (continuous_fst.comp e.continuous))
  continuous_invFun := by
    have hq : IsOpenQuotientMap (Prod.map (id : T → T) (Quotient.mk (orbitRel G Z))) :=
      IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_quotientMk (Γ := G) (T := Z))
    exact hq.isQuotientMap.continuous_iff.2
      (continuous_quotient_mk'.comp (e.symm.continuous.comp continuous_swap))

@[simp] theorem orbitProd_mk_fst {Z T : Type} [TopologicalSpace Z] [MulAction G Z]
    [ContinuousConstSMul G Z] [TopologicalSpace T] (e : X ≃ₜ Z × T)
    (he : ∀ (g : G) x, e (g • x) = (g • (e x).1, (e x).2)) (x : X) :
    (orbitProd e he (Quotient.mk _ x)).1 = (e x).2 := rfl

end Homeomorphisms

variable {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {Z T : Type} [TopologicalSpace Z] [MulAction G Z] [ContinuousConstSMul G Z] [TopologicalSpace T]

/-- **Removing a product tube from an orbit space.** Let `X` be covered by the open invariant sets
`O` and `U`, and let `e : U ≅ Z × T` be equivariant for the trivial action on `T` and carry `O ∩ U`
to `Z' × T`. If `X/G`, `Z/G` and `Z'/G` are simply connected, so is `O/G`. -/
theorem simplyConnectedSpace_orbit_of_tube (O U : SubMulAction G X) (hO : IsOpen (O : Set X))
    (hU : IsOpen (U : Set X)) (hOU : (O : Set X) ∪ U = univ) (Z' : SubMulAction G Z)
    (e : U ≃ₜ Z × T) (he : ∀ (g : G) x, e (g • x) = (g • (e x).1, (e x).2))
    (heO : ∀ x : U, (x : X) ∈ O ↔ (e x).1 ∈ Z')
    [SimplyConnectedSpace (orbitRel.Quotient G X)] [SimplyConnectedSpace (orbitRel.Quotient G Z)]
    [SimplyConnectedSpace (orbitRel.Quotient G Z')] :
    SimplyConnectedSpace (orbitRel.Quotient G O) := by
  have hq : IsOpenQuotientMap (Quotient.mk (orbitRel G X)) := isOpenQuotientMap_quotientMk
  let A : Set (orbitRel.Quotient G X) := orbitSet O
  let B : Set (orbitRel.Quotient G X) := orbitSet U
  have hA : IsOpen A := hq.isOpenMap _ hO
  have hB : IsOpen B := hq.isOpenMap _ hU
  have hAB : A ∩ B = orbitSet (O ⊓ U) := by
    ext q
    induction q using Quotient.inductionOn with | _ x
    change Quotient.mk _ x ∈ orbitSet O ∧ Quotient.mk _ x ∈ orbitSet U ↔ _
    rw [mk_mem_orbitSet, mk_mem_orbitSet, mk_mem_orbitSet]
    rfl
  let eV : ↥(O ⊓ U) ≃ₜ Z' × T :=
    { toFun := fun x => (⟨(e ⟨x.1, x.2.2⟩).1, (heO _).1 x.2.1⟩, (e ⟨x.1, x.2.2⟩).2)
      invFun := fun y => ⟨(e.symm (y.1.1, y.2)).1, (heO _).2 (by
        rw [e.apply_symm_apply]; exact y.1.2), (e.symm (y.1.1, y.2)).2⟩
      left_inv := fun x => Subtype.ext
        (show (e.symm (e ⟨x.1, x.2.2⟩)).1 = x.1 by rw [e.symm_apply_apply])
      right_inv := fun y => Prod.ext
        (Subtype.ext (show (e (e.symm (y.1.1, y.2))).1 = y.1.1 by rw [e.apply_symm_apply]))
        (show (e (e.symm (y.1.1, y.2))).2 = y.2 by rw [e.apply_symm_apply])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have heV : ∀ (g : G) x, eV (g • x) = (g • (eV x).1, (eV x).2) := fun g x =>
    Prod.ext (Subtype.ext (show (e (g • ⟨x.1, x.2.2⟩)).1 = g • (e ⟨x.1, x.2.2⟩).1 by rw [he]))
      (show (e (g • ⟨x.1, x.2.2⟩)).2 = (e ⟨x.1, x.2.2⟩).2 by rw [he])
  let eB : ↥B ≃ₜ T × orbitRel.Quotient G Z := (orbitHomeo U).symm.trans (orbitProd e he)
  let h₀ : ↥(A ∩ B) ≃ₜ orbitRel.Quotient G ↥(O ⊓ U) :=
    (Homeomorph.setCongr hAB).trans (orbitHomeo (O ⊓ U)).symm
  let eAB : ↥(A ∩ B) ≃ₜ T × orbitRel.Quotient G Z' := h₀.trans (orbitProd eV heV)
  have hcomp : ∀ x : ↥(A ∩ B), (eB ⟨x, x.2.2⟩).1 = (eAB x).1 := by
    intro x
    obtain ⟨y, rfl⟩ := h₀.symm.surjective x
    induction y using Quotient.inductionOn with | _ y
    have h₁ : eAB (h₀.symm (Quotient.mk _ y)) = orbitProd eV heV (Quotient.mk _ y) :=
      congrArg (orbitProd eV heV) (h₀.apply_symm_apply _)
    have h₂ : (⟨h₀.symm (Quotient.mk _ y), (h₀.symm (Quotient.mk _ y)).2.2⟩ : ↥B) =
        orbitHomeo U (Quotient.mk _ ⟨y.1, y.2.2⟩) := rfl
    rw [h₁, h₂]
    change (orbitProd e he ((orbitHomeo U).symm (orbitHomeo U _))).1 = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  obtain ⟨hfull, hfaith⟩ := fullyFaithful_of_fst eB eAB hcomp
  have hcov : A ∪ B = univ := by
    refine eq_univ_of_forall fun q => ?_
    induction q using Quotient.inductionOn with | _ x
    have hx : x ∈ (O : Set X) ∪ U := hOU ▸ mem_univ x
    exact hx.imp (mk_mem_orbitSet O).2 (mk_mem_orbitSet U).2
  have hjoin : ∀ x : B, ∃ y : ↥(A ∩ B), Joined x ⟨y, y.2.2⟩ := by
    intro x
    obtain ⟨p⟩ : Nonempty (orbitRel.Quotient G Z') := inferInstance
    let y := eAB.symm ((eB x).1, p)
    refine ⟨y, ?_⟩
    have h1 : (eB ⟨y, y.2.2⟩).1 = (eB x).1 := by
      rw [hcomp]
      exact congrArg Prod.fst (eAB.apply_symm_apply _)
    have h2 : Joined (eB x) (eB ⟨y, y.2.2⟩) := by
      obtain ⟨c⟩ := PathConnectedSpace.joined (eB x).2 (eB ⟨y, y.2.2⟩).2
      exact ⟨((Path.refl (eB x).1).prod c).cast rfl (Prod.ext h1 rfl)⟩
    have h3 := h2.map eB.symm.continuous
    rwa [eB.symm_apply_apply, eB.symm_apply_apply] at h3
  have hne : A.Nonempty := by
    obtain ⟨q⟩ : Nonempty (orbitRel.Quotient G X) := inferInstance
    rcases (hcov ▸ mem_univ q : q ∈ A ∪ B) with h | h
    · exact ⟨q, h⟩
    · obtain ⟨y, -⟩ := hjoin ⟨q, h⟩
      exact ⟨y, y.2.1⟩
  have := simplyConnectedSpace_of_interior_cover (A := A) (B := B)
    (by rw [hA.interior_eq, hB.interior_eq, hcov]) hne hjoin
  exact (orbitHomeo O).toHomotopyEquiv.simplyConnectedSpace

end TopComb.SemifreeDisks
