module

public import TopComb.TransformationGroups.SemifreeDisks.CircleOrbitHomology
public import TopComb.TransformationGroups.SemifreeDisks.OrbitRemoval

/-!
# Strips of circle spaces and their fixed point sets

Let `X` be a space with a circle action and an invariant function `ψ : X → [a, b]`, and let `U` be
an open invariant tube `U ≅ Z × (S × [a, b])` about the fixed point set `F`, where `ψ` is the last
coordinate and `F` corresponds to the complement of `Z' × (S × [a, b])`. The complement `O` of `F`
has the following properties.

* If `X/S¹`, `Z/S¹` and `Z'/S¹` are simply connected, so is `O/S¹`; the same holds for the levels
  of `ψ` (`simplyConnectedSpace_orbit_strip`, `simplyConnectedSpace_orbit_level`).
* If the integral homology of `(X, ψ⁻¹(a))` vanishes, so does the homology of the pair of orbit
  spaces of `O` and `O ∩ ψ⁻¹(a)` (`relHomologyVanishes_orbit_strip`).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open scoped ContinuousMap unitInterval
open TopComb.RelativeDouble (orbitSet mk_mem_orbitSet)
open DifferentialGeometry.Topology

namespace TopComb.SemifreeDisks

/-- The homology of a cylinder `A × [a, b]` relative to its lower end vanishes. -/
theorem relHomologyVanishes_cylinder (A : Type) [TopologicalSpace A] {a b : ℝ} (hab : a ≤ b) :
    relHomologyVanishes (A × Icc a b) {p | (p.2 : ℝ) = a} := by
  let B : Set (A × Icc a b) := {p | (p.2 : ℝ) = a}
  have h : isHomotopyEquivInclusion B (univ : Set (A × Icc a b)) := by
    let a' : Icc a b := ⟨a, le_rfl, hab⟩
    let j : C(B, (univ : Set (A × Icc a b))) := ⟨fun x => ⟨x.1, mem_univ _⟩, by fun_prop⟩
    let r : C((univ : Set (A × Icc a b)), B) := ⟨fun x => ⟨(x.1.1, a'), rfl⟩, by fun_prop⟩
    have hrj : r.comp j = ContinuousMap.id B := by
      ext x : 2
      exact Prod.ext rfl (Subtype.ext x.2.symm)
    let H : C(I × (univ : Set (A × Icc a b)), (univ : Set (A × Icc a b))) :=
      ⟨fun x => ⟨(x.2.1.1, ⟨(1 - (x.1 : ℝ)) * a + x.1 * x.2.1.2,
        by nlinarith [x.1.2.1, x.1.2.2, x.2.1.2.2.1],
        by nlinarith [x.1.2.1, x.1.2.2, x.2.1.2.2.2]⟩), mem_univ _⟩, by fun_prop⟩
    refine ⟨⟨j, r, by rw [hrj], ⟨⟨H, fun x => ?_, fun x => ?_⟩⟩⟩, fun x => rfl⟩
    · refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
      change (1 - (0 : ℝ)) * a + 0 * _ = a
      ring
    · refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
      change (1 - (1 : ℝ)) * a + 1 * (x.1.2 : ℝ) = x.1.2
      ring
  exact relHomologyVanishes_of_homeomorph (Homeomorph.Set.univ _).symm (fun x => Iff.rfl)
    h.relHomologyVanishes

variable {X Z S : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [TopologicalSpace Z] [MulAction Circle Z] [ContinuousSMul Circle Z] [TopologicalSpace S]
  {a b : ℝ}

/-- An invariant tube `U ≅ Z × (S × [a, b])` in a circle space `X` over the interval `[a, b]`,
whose complement of `Z' × (S × [a, b])` is the complement of the open invariant subset `O`. -/
structure StripTube (O : SubMulAction Circle X) (ψ : X → ℝ) (Z' : SubMulAction Circle Z)
    (S : Type) [TopologicalSpace S] (a b : ℝ) where
  /-- The tube. -/
  U : SubMulAction Circle X
  isOpen_compl : IsOpen (O : Set X)
  isOpen_tube : IsOpen (U : Set X)
  cover : (O : Set X) ∪ U = univ
  /-- The product structure of the tube. -/
  e : U ≃ₜ Z × (S × Icc a b)
  smul : ∀ (g : Circle) x, e (g • x) = (g • (e x).1, (e x).2)
  height : ∀ x : U, ((e x).2.2 : ℝ) = ψ x
  mem_iff : ∀ x : U, (x : X) ∈ O ↔ (e x).1 ∈ Z'

namespace StripTube

variable {O : SubMulAction Circle X} {ψ : X → ℝ} {Z' : SubMulAction Circle Z}
  (T : StripTube O ψ Z' S a b)

include T

/-- The orbit space of the complement of the core of the tube is simply connected. -/
theorem simplyConnectedSpace_orbit_strip [SimplyConnectedSpace (orbitRel.Quotient Circle X)]
    [SimplyConnectedSpace (orbitRel.Quotient Circle Z)]
    [SimplyConnectedSpace (orbitRel.Quotient Circle Z')] :
    SimplyConnectedSpace (orbitRel.Quotient Circle O) :=
  simplyConnectedSpace_orbit_of_tube O T.U T.isOpen_compl T.isOpen_tube T.cover Z' T.e T.smul
    T.mem_iff

/-- The same statement for a level of the height function. -/
theorem simplyConnectedSpace_orbit_level {c : ℝ} (hc : c ∈ Icc a b) (L : SubMulAction Circle X)
    (hL : ∀ x, x ∈ L ↔ ψ x = c) [SimplyConnectedSpace (orbitRel.Quotient Circle L)]
    [SimplyConnectedSpace (orbitRel.Quotient Circle Z)]
    [SimplyConnectedSpace (orbitRel.Quotient Circle Z')] :
    SimplyConnectedSpace (orbitRel.Quotient Circle (restrictSub O L)) := by
  let e : ↥(restrictSub T.U L) ≃ₜ Z × S :=
    { toFun := fun x => ((T.e ⟨x.1.1, x.2⟩).1, (T.e ⟨x.1.1, x.2⟩).2.1)
      invFun := fun y => ⟨⟨(T.e.symm (y.1, (y.2, ⟨c, hc⟩))).1, (hL _).2 (by
        rw [← T.height, T.e.apply_symm_apply])⟩, (T.e.symm (y.1, (y.2, ⟨c, hc⟩))).2⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (by
        have h : ((T.e ⟨x.1.1, x.2⟩).1, ((T.e ⟨x.1.1, x.2⟩).2.1, (⟨c, hc⟩ : Icc a b))) =
            T.e ⟨x.1.1, x.2⟩ :=
          Prod.ext rfl (Prod.ext rfl (Subtype.ext
            (((T.height ⟨x.1.1, x.2⟩).trans ((hL _).1 x.1.2)).symm)))
        change (T.e.symm ((T.e ⟨x.1.1, x.2⟩).1, ((T.e ⟨x.1.1, x.2⟩).2.1, ⟨c, hc⟩))).1 = x.1.1
        rw [h, T.e.symm_apply_apply]))
      right_inv := fun y => by
        change ((T.e (T.e.symm (y.1, (y.2, ⟨c, hc⟩)))).1,
          (T.e (T.e.symm (y.1, (y.2, ⟨c, hc⟩)))).2.1) = y
        rw [T.e.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine simplyConnectedSpace_orbit_of_tube (X := L) (restrictSub O L) (restrictSub T.U L)
    (T.isOpen_compl.preimage continuous_subtype_val)
    (T.isOpen_tube.preimage continuous_subtype_val) ?_ Z' e (fun g x => ?_)
    (fun x => T.mem_iff ⟨x.1.1, x.2⟩)
  · refine eq_univ_of_forall fun x => ?_
    exact (T.cover ▸ mem_univ x.1 : x.1 ∈ (O : Set X) ∪ T.U)
  · have h := T.smul g ⟨x.1.1, x.2⟩
    have h₁ : (T.e (g • ⟨x.1.1, x.2⟩)).1 = g • (T.e ⟨x.1.1, x.2⟩).1 := congrArg Prod.fst h
    have h₂ : (T.e (g • ⟨x.1.1, x.2⟩)).2.1 = (T.e ⟨x.1.1, x.2⟩).2.1 :=
      congrArg (fun p => p.2.1) h
    exact Prod.ext h₁ h₂

omit [ContinuousSMul Circle Z] in
/-- **The homology of the strip of orbit spaces.** If the homology of `X` relative to the lower
level vanishes and the action on `O` is principal, the homology of `O/S¹` relative to its lower
level vanishes. -/
theorem relHomologyVanishes_orbit_strip (hab : a ≤ b) (L : SubMulAction Circle O)
    (hL : ∀ x : O, x ∈ L ↔ ψ x = a) (l : C(O, MilnorJoin Circle))
    (hl : ∀ (g : Circle) x, l (g • x) = g • l x) (h : relHomologyVanishes X {x | ψ x = a}) :
    relHomologyVanishes (orbitRel.Quotient Circle O) (orbitSet L) := by
  refine relHomologyVanishes_orbitSet l hl L ?_
  have h₁ : relHomologyVanishes ↥((O : Set X)ᶜᶜ) (Subtype.val ⁻¹' {x | ψ x = a}) := by
    refine relHomologyVanishes_compl T.isOpen_compl.isClosed_compl T.isOpen_tube
      (fun x hx => ((T.cover ▸ mem_univ x : x ∈ (O : Set X) ∪ T.U)).resolve_left hx) h ?_
    refine relHomologyVanishes_of_homeomorph (B := {p | (p.2 : ℝ) = a})
      (Y := (Z' × S) × Icc a b)
      { toFun := fun x => ((⟨(T.e ⟨x.1, x.2.2⟩).1, (T.mem_iff _).1 (not_not.1 x.2.1)⟩,
          (T.e ⟨x.1, x.2.2⟩).2.1), (T.e ⟨x.1, x.2.2⟩).2.2)
        invFun := fun y => ⟨(T.e.symm (y.1.1.1, (y.1.2, y.2))).1, not_not.2 ((T.mem_iff _).2 (by
          rw [T.e.apply_symm_apply]; exact y.1.1.2)), (T.e.symm (y.1.1.1, (y.1.2, y.2))).2⟩
        left_inv := fun x => Subtype.ext
          (show (T.e.symm (T.e ⟨x.1, x.2.2⟩)).1 = x.1 by rw [T.e.symm_apply_apply])
        right_inv := fun y => by
          have hy := T.e.apply_symm_apply (y.1.1.1, (y.1.2, y.2))
          exact Prod.ext (Prod.ext (Subtype.ext (congrArg Prod.fst hy))
            (congrArg (fun p => p.2.1) hy)) (congrArg (fun p => p.2.2) hy)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop } (fun x => ?_) (relHomologyVanishes_cylinder _ hab)
    change ψ x.1 = a ↔ ((T.e ⟨x.1, x.2.2⟩).2.2 : ℝ) = a
    rw [T.height]
  exact relHomologyVanishes_of_homeomorph
    (Homeomorph.setCongr (compl_compl (O : Set X))).symm (fun x => hL x) h₁

end StripTube

end TopComb.SemifreeDisks
