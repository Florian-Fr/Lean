module

public import TopComb.Cech.Acyclic
public import TopComb.Cech.Finitistic
public import TopComb.Cech.SemifreeThom
public import TopComb.TransformationGroups.OrbitSpace
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Toral actions through the coordinate circles

Bredon, *Introduction to Compact Transformation Groups*, p. 164 and Corollaries III.10.10 and
III.10.14 (pp. 164, 166). The torus `Tᵏ = Fin k → Circle` acts continuously on a paracompact
Hausdorff space `X`.

* **`Tᵏ`-finitistic spaces** (`TopComb.Cech.TorusFinitistic`, Bredon, p. 164): the orbit spaces
  `X/S` of all subtori `S`, the closed connected subgroups of `Tᵏ` (the trivial one included),
  are finitistic. Then `X` itself (`TopComb.Cech.TorusFinitistic.finitistic`) and the orbit spaces
  of the coordinate circles `Cᵢ = {Pi.mulSingle i z}` (`TopComb.Cech.coordCircle`,
  `TopComb.Cech.TorusFinitistic.finitistic_coordCircle`) are finitistic.
* **The coordinate circles one at a time** (`TopComb.Cech.torusPart`): the closed invariant sets
  `X_s = {x | Cᵢ fixes x for all i ∈ s}`, `s ⊆ Fin k`, with `X_∅ = X`, `X_{Fin k} = X^{Tᵏ}`
  (`TopComb.Cech.torusPartFixedHomeomorph`) and `X_{s ∪ {i}} = (X_s)^{Cᵢ}`
  (`TopComb.Cech.torusPartInsertHomeomorph`). The circle `Cᵢ` acts on `X_s`
  (`TopComb.Cech.torusPartAction`) with finitely many orbit types if `Tᵏ` has finitely many
  (`TopComb.Cech.finite_range_stabilizer_of_coord`) and with orbit space a closed subspace of
  `X/Cᵢ` (`TopComb.Cech.finitistic_orbit_of_coord`).
* **The iteration** (`TopComb.Cech.torus_fixed_induction`,
  `TopComb.Cech.torus_fixed_induction_of_torusFinitistic`): a property of pairs `(Y, B)`,
  invariant under homeomorphisms and passing from `(Y, B)` to `(Y^T, B^T)` for every continuous
  circle action on a paracompact Hausdorff finitistic `Y` with finitistic orbit space, finitely
  many orbit types and `B` closed and invariant, passes from `(X, A)` to `(X^{Tᵏ}, A^{Tᵏ})` for
  every `Tᵏ`-finitistic `X` with finitely many orbit types.
-/

@[expose] public section

noncomputable section

open Set MulAction Topology
open scoped Pointwise

namespace TopComb.Cech

universe u

section Circles

variable (k : ℕ)

/-- **The `i`-th coordinate circle** `{Pi.mulSingle i z | z ∈ T}` of `Tᵏ = Fin k → Circle`. -/
def coordCircle (i : Fin k) : Subgroup (Fin k → Circle) :=
  (MonoidHom.mulSingle (fun _ : Fin k => Circle) i).range

variable {k}

theorem continuous_mulSingle_coord (i : Fin k) :
    Continuous fun z : Circle => (Pi.mulSingle i z : Fin k → Circle) :=
  continuous_mulSingle (A := fun _ : Fin k => Circle) i

theorem mulSingle_mem_coordCircle (i : Fin k) (z : Circle) :
    (Pi.mulSingle i z : Fin k → Circle) ∈ coordCircle k i :=
  ⟨z, by simp⟩

theorem coe_coordCircle (i : Fin k) :
    (coordCircle k i : Set (Fin k → Circle)) =
      range (fun z : Circle => (Pi.mulSingle i z : Fin k → Circle)) :=
  MonoidHom.coe_range _

theorem isCompact_coordCircle (i : Fin k) : IsCompact (coordCircle k i : Set (Fin k → Circle)) := by
  rw [coe_coordCircle]
  exact isCompact_range (continuous_mulSingle_coord i)

/-- **The coordinate circles are subtori**: closed and connected. -/
theorem isClosed_coordCircle (i : Fin k) : IsClosed (coordCircle k i : Set (Fin k → Circle)) :=
  (isCompact_coordCircle i).isClosed

theorem isConnected_coordCircle (i : Fin k) :
    IsConnected (coordCircle k i : Set (Fin k → Circle)) := by
  rw [coe_coordCircle]
  exact isConnected_range (continuous_mulSingle_coord i)

instance (i : Fin k) : CompactSpace (coordCircle k i) :=
  isCompact_iff_compactSpace.mp (isCompact_coordCircle i)

end Circles

section TorusFinitistic

variable (k : ℕ) (X : Type u) [TopologicalSpace X] [MulAction (Fin k → Circle) X]

/-- `X` is **`Tᵏ`-finitistic** (Bredon, p. 164): the orbit spaces `X/S` of all subtori `S` of
`Tᵏ`, the closed connected subgroups (the trivial subgroup included), are finitistic. -/
def TorusFinitistic : Prop :=
  ∀ S : Subgroup (Fin k → Circle), IsClosed (S : Set (Fin k → Circle)) →
    IsConnected (S : Set (Fin k → Circle)) → Finitistic (orbitRel.Quotient S X)

variable {k X}

/-- **A `Tᵏ`-finitistic space is finitistic**: its orbit space under the trivial subtorus is. -/
theorem TorusFinitistic.finitistic (h : TorusFinitistic k X) : Finitistic X := by
  have hX := h ⊥ (by rw [Subgroup.coe_bot]; exact isClosed_singleton)
    (by rw [Subgroup.coe_bot]; exact isConnected_singleton)
  exact Finitistic.of_homeomorph
    (quotientHomeomorphOfSubsingleton (⊥ : Subgroup (Fin k → Circle)) X).symm hX

/-- **The orbit spaces of the coordinate circles of a `Tᵏ`-finitistic space are finitistic.** -/
theorem TorusFinitistic.finitistic_coordCircle (h : TorusFinitistic k X) (i : Fin k) :
    Finitistic (orbitRel.Quotient (coordCircle k i) X) :=
  h _ (isClosed_coordCircle i) (isConnected_coordCircle i)

end TorusFinitistic

section Parts

variable {k : ℕ} {X : Type u} [TopologicalSpace X] [MulAction (Fin k → Circle) X]

variable (X) in
/-- **The part of `X` fixed by the coordinate circles `Cᵢ`, `i ∈ s`.** -/
def torusPart (s : Finset (Fin k)) : Set X :=
  {x | ∀ i ∈ s, ∀ z : Circle, (Pi.mulSingle i z : Fin k → Circle) • x = x}

omit [TopologicalSpace X] in
/-- **`X_s` is invariant**, `Tᵏ` being commutative. -/
theorem smul_mem_torusPart {s : Finset (Fin k)} (g : Fin k → Circle) {x : X}
    (hx : x ∈ torusPart X s) : g • x ∈ torusPart X s := fun i hi z => by
  rw [smul_smul, mul_comm, ← smul_smul, hx i hi z]

theorem isClosed_torusPart [T2Space X] [ContinuousConstSMul (Fin k → Circle) X]
    (s : Finset (Fin k)) : IsClosed (torusPart X s) := by
  have : torusPart X s =
      ⋂ i ∈ s, ⋂ z : Circle, {x : X | (Pi.mulSingle i z : Fin k → Circle) • x = x} := by
    ext x
    simp [torusPart]
  rw [this]
  exact isClosed_biInter fun i _ => isClosed_iInter fun z =>
    isClosed_eq (continuous_const_smul _) continuous_id

/-- **The action of the coordinate circle `Cᵢ` on `X_s`**, `z • x = Pi.mulSingle i z • x`. -/
abbrev torusPartAction (s : Finset (Fin k)) (i : Fin k) : MulAction Circle (torusPart X s) where
  smul z x := ⟨(Pi.mulSingle i z : Fin k → Circle) • x.1, smul_mem_torusPart _ x.2⟩
  one_smul x := Subtype.ext (by
    change (Pi.mulSingle i (1 : Circle) : Fin k → Circle) • x.1 = x.1
    rw [Pi.mulSingle_one, one_smul])
  mul_smul z w x := Subtype.ext (by
    change (Pi.mulSingle i (z * w) : Fin k → Circle) • x.1 =
      (Pi.mulSingle i z : Fin k → Circle) • (Pi.mulSingle i w : Fin k → Circle) • x.1
    rw [Pi.mulSingle_mul, mul_smul])

/-- **`X_∅ = X`.** -/
def torusPartEmptyHomeomorph : X ≃ₜ torusPart X (∅ : Finset (Fin k)) where
  toFun x := ⟨x, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id.subtype_mk _
  continuous_invFun := continuous_subtype_val

/-- **`X_{Fin k} = X^{Tᵏ}`**: the coordinate circles generate `Tᵏ`. -/
def torusPartFixedHomeomorph :
    torusPart X (Finset.univ : Finset (Fin k)) ≃ₜ fixedPoints (Fin k → Circle) X where
  toFun x := ⟨x.1, fun g => by
    rw [← Finset.univ_prod_mulSingle g]
    exact mem_stabilizer_iff.mp (Subgroup.prod_mem (stabilizer (Fin k → Circle) x.1)
      fun i _ => mem_stabilizer_iff.mpr (x.2 i (Finset.mem_univ i) (g i)))⟩
  invFun x := ⟨x.1, fun i _ z => x.2 _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

variable {s : Finset (Fin k)} {i : Fin k} [MulAction Circle (torusPart X s)]
  (hsmul : ∀ (z : Circle) (x : torusPart X s), ((z • x : torusPart X s) : X) =
    (Pi.mulSingle i z : Fin k → Circle) • (x : X))
include hsmul

/-- **`X_{s ∪ {i}} = (X_s)^{Cᵢ}`.** -/
def torusPartInsertHomeomorph :
    fixedPoints Circle (torusPart X s) ≃ₜ torusPart X (insert i s) where
  toFun y := ⟨y.1.1, fun j hj z => by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (hsmul z y.1).symm.trans (congrArg Subtype.val (y.2 z))
    · exact y.1.2 j hj z⟩
  invFun x := ⟨⟨x.1, fun j hj z => x.2 j (Finset.mem_insert_of_mem hj) z⟩, fun z =>
    Subtype.ext ((hsmul z _).trans (x.2 i (Finset.mem_insert_self i s) z))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

omit [TopologicalSpace X] in
/-- **The stabilizers of `Cᵢ` on `X_s`** are the preimages of those of `Tᵏ`. -/
theorem stabilizer_coord (x : torusPart X s) :
    stabilizer Circle x =
      (stabilizer (Fin k → Circle) (x : X)).comap (MonoidHom.mulSingle (fun _ => Circle) i) := by
  ext z
  rw [mem_stabilizer_iff, Subgroup.mem_comap, mem_stabilizer_iff, Subtype.ext_iff, hsmul]
  rfl

omit [TopologicalSpace X] in
/-- **`Cᵢ` acts on `X_s` with finitely many orbit types** if `Tᵏ` acts on `X` with finitely
many. -/
theorem finite_range_stabilizer_of_coord
    (hfin : (range fun x : X => stabilizer (Fin k → Circle) x).Finite) :
    (range fun x : torusPart X s => stabilizer Circle x).Finite := by
  refine (hfin.image fun H => H.comap (MonoidHom.mulSingle (fun _ => Circle) i)).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨_, ⟨x.1, rfl⟩, (stabilizer_coord hsmul x).symm⟩

/-- **The action of `Cᵢ` on `X_s` is continuous.** -/
theorem continuousSMul_of_coord [ContinuousSMul (Fin k → Circle) X] :
    ContinuousSMul Circle (torusPart X s) := by
  refine ⟨continuous_induced_rng.mpr ?_⟩
  have : (Subtype.val ∘ fun p : Circle × torusPart X s => p.1 • p.2) =
      fun p => (Pi.mulSingle i p.1 : Fin k → Circle) • (p.2 : X) := funext fun p => hsmul p.1 p.2
  rw [this]
  exact ((continuous_mulSingle_coord i).comp continuous_fst).smul
    (continuous_subtype_val.comp (continuous_snd (X := Circle) (Y := torusPart X s)))

/-- **The map `X_s/Cᵢ → X/Cᵢ`** induced by the inclusion. -/
def orbitCoordMap :
    orbitRel.Quotient Circle (torusPart X s) → orbitRel.Quotient (coordCircle k i) X :=
  Quotient.lift (fun x => Quotient.mk (orbitRel (coordCircle k i) X) x.1) fun a b hab => by
    obtain ⟨z, hz⟩ := mem_orbit_iff.mp (orbitRel_apply.mp hab)
    refine Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr
      ⟨⟨_, mulSingle_mem_coordCircle i z⟩, ?_⟩))
    change (Pi.mulSingle i z : Fin k → Circle) • b.1 = a.1
    rw [← hsmul, hz]

theorem continuous_orbitCoordMap : Continuous (orbitCoordMap hsmul) :=
  Continuous.quotient_lift (continuous_quotient_mk'.comp continuous_subtype_val) _

omit [TopologicalSpace X] in
theorem injective_orbitCoordMap : Function.Injective (orbitCoordMap hsmul) := by
  intro a b hab
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b =>
      obtain ⟨⟨c, z, rfl⟩, hc⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact hab))
      refine Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨z, Subtype.ext ?_⟩))
      rw [hsmul]
      exact hc

theorem isClosedMap_orbitCoordMap [ContinuousSMul (Fin k → Circle) X]
    (hY : IsClosed (torusPart X s)) : IsClosedMap (orbitCoordMap hsmul) := by
  intro K hK
  have he : orbitCoordMap hsmul '' K =
      (Quotient.mk (orbitRel (coordCircle k i) X) ∘ Subtype.val) ''
        (Quotient.mk (orbitRel Circle (torusPart X s)) ⁻¹' K) := by
    conv_lhs => rw [← image_preimage_eq K (Quotient.mk_surjective (s := orbitRel Circle _))]
    rw [image_image]
    rfl
  rw [he, image_comp]
  exact isClosedMap_orbitRel_mk _ (hY.isClosedMap_subtype_val _
    (hK.preimage continuous_quotient_mk'))

/-- **The orbit space `X_s/Cᵢ` is finitistic** if `X/Cᵢ` is: it is a closed subspace. -/
theorem finitistic_orbit_of_coord [ContinuousSMul (Fin k → Circle) X]
    (hY : IsClosed (torusPart X s)) (hXi : Finitistic (orbitRel.Quotient (coordCircle k i) X)) :
    Finitistic (orbitRel.Quotient Circle (torusPart X s)) := by
  have hemb := IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_orbitCoordMap hsmul) (injective_orbitCoordMap hsmul)
    (isClosedMap_orbitCoordMap hsmul hY)
  exact Finitistic.of_homeomorph hemb.isEmbedding.toHomeomorph.symm
    (hXi.subtype_of_isClosed hemb.isClosed_range)

end Parts

section Induction

variable (P : ∀ (Y : Type u) [TopologicalSpace Y], Set Y → Prop)
  (hP : ∀ (Y Z : Type u) [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₜ Z) (B : Set Z),
    P Y (e ⁻¹' B) → P Z B)
  (step : ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]
    [MulAction Circle Y] [ContinuousSMul Circle Y], Finitistic Y →
      Finitistic (orbitRel.Quotient Circle Y) →
      (range fun y : Y => stabilizer Circle y).Finite →
      ∀ B : Set Y, IsClosed B → (∀ g : Circle, g • B ⊆ B) → P Y B →
        P (fixedPoints Circle Y) (Subtype.val ⁻¹' B))
  {k : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [MulAction (Fin k → Circle) X] [ContinuousSMul (Fin k → Circle) X]

include hP step in
/-- **The iteration over the coordinate circles** (Bredon, proofs of Corollaries III.10.10 and
III.10.14, pp. 164, 166): if a property `P` of pairs `(Y, B)` is invariant under homeomorphisms
and passes from `(Y, B)` to `(Y^T, B^T)` for every continuous action of the circle on a
paracompact Hausdorff finitistic space `Y` with finitistic orbit space and finitely many orbit
types, `B` closed and invariant, then it passes from `(X, A)` to `(X^{Tᵏ}, A^{Tᵏ})` for every
action of `Tᵏ` on a paracompact Hausdorff finitistic space `X` with finitistic orbit spaces of the
coordinate circles and finitely many orbit types, `A` closed and invariant. -/
theorem torus_fixed_induction (hX : Finitistic X)
    (hXi : ∀ i, Finitistic (orbitRel.Quotient (coordCircle k i) X))
    (hfin : (range fun x : X => stabilizer (Fin k → Circle) x).Finite) {A : Set X}
    (hAc : IsClosed A) (hA : ∀ g : Fin k → Circle, g • A ⊆ A) (hPA : P X A) :
    P (fixedPoints (Fin k → Circle) X) (Subtype.val ⁻¹' A) := by
  classical
  have key : ∀ s : Finset (Fin k), P (torusPart X s) (Subtype.val ⁻¹' A) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact hP X _ torusPartEmptyHomeomorph _ hPA
    | insert i s _ ih =>
      let := torusPartAction (X := X) s i
      have hsmul : ∀ (z : Circle) (x : torusPart X s), ((z • x : torusPart X s) : X) =
          (Pi.mulSingle i z : Fin k → Circle) • (x : X) := fun _ _ => rfl
      have hY := isClosed_torusPart (X := X) s
      have : ParacompactSpace (torusPart X s) := hY.isClosedEmbedding_subtypeVal.paracompactSpace
      have := continuousSMul_of_coord hsmul
      have hB : ∀ g : Circle, g • (Subtype.val ⁻¹' A : Set (torusPart X s)) ⊆
          Subtype.val ⁻¹' A := by
        rintro g _ ⟨x, hx, rfl⟩
        show ((g • x : torusPart X s) : X) ∈ A
        rw [hsmul]
        exact hA _ (smul_mem_smul_set hx)
      have h := step (torusPart X s) (hX.subtype_of_isClosed hY)
        (finitistic_orbit_of_coord hsmul hY (hXi i)) (finite_range_stabilizer_of_coord hsmul hfin)
        _ (hAc.preimage continuous_subtype_val) hB ih
      exact hP _ _ (torusPartInsertHomeomorph hsmul) _ h
  exact hP _ _ torusPartFixedHomeomorph _ (key Finset.univ)

include hP step in
/-- **The iteration over the coordinate circles, `Tᵏ`-finitistic form** (Bredon, p. 164): the
conclusion of `TopComb.Cech.torus_fixed_induction` for every `Tᵏ`-finitistic `X` with finitely
many orbit types. -/
theorem torus_fixed_induction_of_torusFinitistic (hX : TorusFinitistic k X)
    (hfin : (range fun x : X => stabilizer (Fin k → Circle) x).Finite) {A : Set X}
    (hAc : IsClosed A) (hA : ∀ g : Fin k → Circle, g • A ⊆ A) (hPA : P X A) :
    P (fixedPoints (Fin k → Circle) X) (Subtype.val ⁻¹' A) :=
  torus_fixed_induction P hP step hX.finitistic hX.finitistic_coordCircle hfin hAc hA hPA

end Induction

end TopComb.Cech
