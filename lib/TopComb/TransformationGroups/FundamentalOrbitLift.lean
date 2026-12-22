module

public import TopComb.TransformationGroups.FundamentalOrbitGroup
public import TopComb.TransformationGroups.UniversalTwistedLift
public import TopComb.TransformationGroups.TwistedJoinHomotopy

/-!
# Paths in a principal orbit quotient

Lifting a loop in a principal orbit quotient gives a path ending in the
orbit of the starting point. Two such paths represent the same loop class
precisely when one may append a path within the final fibre. The proof
lifts a square and uses the continuous division function twice to fix
the initial endpoint and the lift on the final edge.
-/

@[expose] public section

noncomputable section

open Topology TauCeti MulAction
open scoped unitInterval

universe u

namespace TopComb.OrbitLoops

local notation "Q" => Path.Homotopic.Quotient

variable {Z : Type u} [TopologicalSpace Z]

/-- The two boundary paths around a square have equal relative classes. -/
theorem square {z u v : Z} (p : Path z u) (q : Path z v) (r : Path u v)
    (H : C(I × I,Z)) (h₀ : ∀ s, H (0,s) = p s) (h₁ : ∀ s, H (1,s) = q s)
    (hl : ∀ t, H (t,0) = z) (hr : ∀ t, H (t,1) = r t) :
    (Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk r) =
      Path.Homotopic.Quotient.mk q := by
  let K : ContinuousMap.Homotopy p.toContinuousMap q.toContinuousMap :=
    ⟨H, h₀, h₁⟩
  let d : Path (0 : I) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
  have e := Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt K d)
  have hleft : HEq (Path.Homotopic.Quotient.mk (p.trans r))
      (Path.Homotopic.Quotient.mk ((d.map p.continuous).trans (K.evalAt 1))) := by
    apply Path.Homotopic.hpath_hext
    intro t
    erw [Path.trans_apply, Path.trans_apply]
    split
    · rfl
    · exact (hr _).symm
  have hright : HEq (Path.Homotopic.Quotient.mk ((K.evalAt 0).trans (d.map q.continuous)))
      (Path.Homotopic.Quotient.mk ((Path.refl z).trans q)) := by
    apply Path.Homotopic.hpath_hext
    intro t
    erw [Path.trans_apply, Path.trans_apply]
    split
    · exact hl _
    · rfl
  exact (eq_of_heq (hleft.trans ((heq_of_eq e).trans hright))).trans
    (Path.Homotopic.Quotient.refl_trans (Path.Homotopic.Quotient.mk q))

variable (W : Type u) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  [MulAction W Z] [ContinuousSMul W Z]

/-- The orbit projection. -/
def proj : C(Z, orbitRel.Quotient W Z) := ⟨Quotient.mk _, continuous_quotient_mk'⟩

omit [TopologicalSpace W] [IsTopologicalGroup W] [ContinuousSMul W Z] in
theorem proj_smul (g : W) (a : Z) : proj W (g • a) = proj W a :=
  Quotient.sound (mem_orbit a g)

variable {W} {z u v : Z}

/-- Turn a path ending in the initial fibre into a loop downstairs. -/
def descend (hu : proj W u = proj W z) (p : Q z u) :
    FundamentalGroup _ (proj W z) :=
  FundamentalGroup.fromPath ((p.map (proj W)).cast rfl hu.symm)

variable (l : C(Z, MilnorJoin W)) (hl : ∀ (g : W) a, l (g • a) = g • l a)
include l hl

/-- A loop lifts to a path whose endpoints lie in a common orbit. -/
theorem lift_loop (α : FundamentalGroup _ (proj W z)) :
    ∃ (u : Z) (hu : proj W u = proj W z) (p : Q z u), descend hu p = α := by
  obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective α.toPath
  let H : C(I × Unit, orbitRel.Quotient W Z) := a.toContinuousMap.comp ContinuousMap.fst
  obtain ⟨P, hP, h0⟩ := (MilnorJoin.orbit_fibration l hl).hasHomotopyLiftingProperty Unit
    (ContinuousMap.const _ z) H (fun _ => a.source)
  let p : Path z (P (1, ())) :=
    ⟨⟨fun s => P (s, ()), P.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      h0 (), rfl⟩
  have hp (s) : proj W (p s) = a s := congrFun hP (s, ())
  refine ⟨_, (hp 1).trans a.target, Path.Homotopic.Quotient.mk p, CategoryTheory.End.ext ?_⟩
  exact (congrArg Path.Homotopic.Quotient.mk
    (Path.ext (funext hp))).trans ha

/-- Lift a based homotopy of projected paths, correcting the lift on three sides. -/
theorem lift_square (hu : proj W u = proj W z) (hv : proj W v = proj W z)
    (p : Path z u) (q : Path z v)
    (he : descend hu (Path.Homotopic.Quotient.mk p) =
      descend hv (Path.Homotopic.Quotient.mk q)) :
    ∃ H : C(I × I, Z), (∀ s, H (0,s) = p s) ∧ (∀ s, H (1,s) = q s) ∧
      (∀ t, H (t,0) = z) ∧ ∀ t, proj W (H (t,1)) = proj W z := by
  let a : Path (proj W z) (proj W z) := (p.map (proj W).continuous).cast rfl hu.symm
  let b : Path (proj W z) (proj W z) := (q.map (proj W).continuous).cast rfl hv.symm
  obtain ⟨K⟩ : a.Homotopic b :=
    Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath he)
  obtain ⟨P, hP, h0⟩ := (MilnorJoin.orbit_fibration l hl).hasHomotopyLiftingProperty I
    p.toContinuousMap K.toHomotopy.toContinuousMap (fun s => K.toHomotopy.map_zero_left s)
  have hproj (t s : I) : proj W (P (t,s)) = K (t,s) := congrFun hP (t,s)
  obtain ⟨d, hd, hd0⟩ := MilnorJoin.division (MilnorJoin.principal l hl)
  let c (t : I) := d ⟨(z,P (t,0)), ((hproj t 0).trans (K.source t)).symm⟩
  have hc : Continuous c := d.continuous.comp
    ((continuous_const.prodMk (P.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _)
  have c0 : c 0 = 1 := by
    apply Eq.trans _ (hd0 z)
    exact congrArg d (Subtype.ext (Prod.ext rfl ((h0 0).trans p.source)))
  let L (w : I × I) := c w.1 • P w
  have hL : Continuous L := (hc.comp continuous_fst).smul P.continuous
  have hL0 (t) : L (t,0) = z := hd _
  have hLq (s) : proj W (L (1,s)) = proj W (q s) :=
    (proj_smul W _ _).trans ((hproj 1 s).trans (K.toHomotopy.map_one_left s))
  let e (s : I) := d ⟨(q s,L (1,s)), (hLq s).symm⟩
  have he' : Continuous e := d.continuous.comp
    ((q.continuous.prodMk (hL.comp (continuous_const.prodMk continuous_id))).subtype_mk _)
  have e0 : e 0 = 1 := (congrArg d (Subtype.ext (Prod.ext q.source (hL0 1)))).trans (hd0 z)
  refine ⟨⟨fun w => e (w.1 * w.2) • L w, (he'.comp continuous_mul).smul hL⟩, ?_, ?_, ?_, ?_⟩
  · intro s
    change e (0 * s) • c 0 • P (0,s) = _
    rw [zero_mul, e0, c0, one_smul, one_smul]
    exact h0 s
  · intro s
    change e (1 * s) • L (1,s) = _
    rw [one_mul]
    exact hd _
  · intro t
    change e (t * 0) • L (t,0) = _
    rw [mul_zero, e0, one_smul, hL0]
  · intro t
    exact (proj_smul W _ _).trans ((proj_smul W _ _).trans ((hproj t 1).trans (K.target t)))


/-- Equality of projected path classes amounts to moving the endpoint
by a path in the acting group. -/
theorem descend_eq {a b : W} (p : Q z (a • z)) (q : Q z (b • z))
    (he : descend (proj_smul W a z) p = descend (proj_smul W b z) q) :
    ∃ r : Path a b, p.trans (Path.Homotopic.Quotient.mk
      (r.map (continuous_id.smul (continuous_const (y := z))))) = q := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  obtain ⟨H, h0, h1, hl', hr⟩ := lift_square l hl _ _ p q he
  have hc := MilnorJoin.principal l hl
  obtain ⟨d, hd, _⟩ := MilnorJoin.division hc
  let k (t : I) := d ⟨(H (t,1),z), hr t⟩
  have hk : Continuous k := d.continuous.comp
    (((H.continuous.comp (continuous_id.prodMk continuous_const)).prodMk continuous_const).subtype_mk _)
  have hks (t : I) : k t • z = H (t,1) := hd _
  have hf (s t : W) (e : s • z = t • z) : s = t := inv_mul_eq_one.mp
    (hc.eq_one_of_smul_eq (x := z) (by rw [mul_smul, ← e, inv_smul_smul]))
  let r : Path a b := ⟨⟨k, hk⟩, hf _ _ ((hks 0).trans ((h0 1).trans p.target)),
    hf _ _ ((hks 1).trans ((h1 1).trans q.target))⟩
  exact ⟨r, square p q _ H h0 h1 hl' (fun t => (hks t).symm)⟩

end TopComb.OrbitLoops
