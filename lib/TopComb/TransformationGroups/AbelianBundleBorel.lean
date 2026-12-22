module

public import TopComb.TransformationGroups.AbelianBundlePoints
public import TopComb.TransformationGroups.UniversalTwistedLift

/-!
# Passage to the Borel construction

The orbit projection `EG × X → EG ×_G X` is principal. Choose one representative of
each orbit and correct the representatives locally to continuous lifts. A corrected
lift transports the chosen point of the fibre by the group action. Consequently its
new chart coordinate is the product of an old chart coordinate and the action cocycle.
This construction preserves multiplication before passing to classes.
-/

@[expose] public section

noncomputable section

open Filter Topology TauCeti MulAction

namespace TopComb.AbelianBundle

variable (G X A : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]

/-- The Borel construction, using the Milnor join model of the universal bundle. -/
abbrev Borel := BalancedProduct G (MilnorJoin G) X

/-- Representatives of diagonal orbits in `EG × X`, with local continuous corrections. -/
def lifts : Points G (Quotient.mk (orbitRel G (MilnorJoin G × X))) :=
  points (MilnorJoin.principal ContinuousMap.fst (fun _ _ => rfl))

namespace Borel

variable {G X A}

/-- The base point in `X` determined by a representative. -/
abbrev base (b : Borel G X) := ((lifts G X).point b).2

/-- Projection to `X` of the lift corrected in the chart about `b`. -/
abbrev localBase (b z : Borel G X) := (lifts G X).k b z • base z

@[simp] theorem localBase_self (b : Borel G X) : localBase b b = base b := by
  unfold localBase
  rw [Points.diag, one_smul]

theorem smooth (b : Borel G X) : ∀ᶠ z in 𝓝 b, ContinuousAt (localBase b) z := by
  filter_upwards [(lifts G X).smooth b] with z hz
  exact hz.snd

theorem change (b : Borel G X) :
    ∀ᶠ z in 𝓝 b, ContinuousAt (fun w => (lifts G X).k b w / (lifts G X).k z w) z :=
  (lifts G X).overlap (MilnorJoin.principal ContinuousMap.fst (fun _ _ => rfl)) b

/-- Chart coordinate on the associated bundle over the Borel construction. -/
def coord (d : Data G X A) (b z : Borel G X) : A :=
  d.frame (base b) (localBase b z) * d.act ((lifts G X).k b z, base z)

theorem overlap (d : Data G X A) (b : Borel G X) :
    ∀ᶠ z in 𝓝 b, ContinuousAt (fun w => coord d b w / coord d z w) z := by
  have hc : ContinuousAt (localBase b) b := (smooth b).self_of_nhds
  have ho := d.overlap (base b)
  rw [← localBase_self b] at ho
  filter_upwards [smooth b, change b, hc.eventually ho] with z hz hδ hframe
  let δ (w : Borel G X) := (lifts G X).k b w / (lifts G X).k z w
  have he (w : Borel G X) : δ w • localBase z w = localBase b w := by
    unfold δ localBase
    rw [← mul_smul, div_mul_cancel]
  have hδ' : ContinuousAt δ z := hδ
  have hq := hδ'.prodMk (smooth z).self_of_nhds
  have ha := (d.action (δ z, localBase z z)).comp
    (f := fun w => (δ w, localBase z w)) hq
  refine ((hframe.comp hz).mul ha).congr (Eventually.of_forall fun w => ?_)
  have hr : d.act ((lifts G X).k b w, base w) =
      d.act (δ w, localBase z w) * d.act ((lifts G X).k z w, base w) := by
    have hr := d.law (δ w) ((lifts G X).k z w) (base w)
    unfold δ at hr
    rw [div_mul_cancel] at hr
    exact hr
  simp only [Pi.mul_apply, Function.comp_apply, he, localBase_self, coord, hr]
  have hm := he z
  rw [localBase_self] at hm
  rw [hm, ← mul_div_assoc, ← mul_assoc, ← mul_assoc, div_mul_cancel,
    div_mul_eq_div_div_swap, mul_div_cancel_right]

end Borel

/-- Pass from equivariant bundle coordinates to ordinary bundle coordinates. The
trivial group records the absence of a residual group action. -/
def changeOfBase : Data G X A →* Data Unit (Borel G X) A where
  toFun d := ⟨(1, Borel.coord d), by
    refine ⟨fun _ _ _ => by simp, Borel.overlap d, fun p => ?_⟩
    refine (continuousAt_const (y := (1 : A))).congr (Eventually.of_forall fun z => ?_)
    change 1 = Borel.coord d p.2 z.2 * 1 / Borel.coord d p.2 z.2
    simp⟩
  map_one' := by
    refine Subtype.ext (Prod.ext rfl (funext fun b => funext fun z => ?_))
    change Borel.coord (1 : Data G X A) b z = 1
    simp [Borel.coord, Data.frame, Data.act]
  map_mul' d e := by
    refine Subtype.ext (Prod.ext (funext fun _ => (one_mul _).symm)
      (funext fun b => funext fun z => ?_))
    change Borel.coord (d * e) b z = Borel.coord d b z * Borel.coord e b z
    unfold Borel.coord
    exact mul_mul_mul_comm _ _ _ _

theorem changeOfBase_gauge :
    gauge G X A ≤ (gauge Unit (Borel G X) A).comap (changeOfBase G X A) := by
  rintro d ⟨u, hu, hc⟩
  refine ⟨fun z => u (Borel.base z), fun g z => ?_, fun b => ?_⟩
  · change 1 = u (Borel.base z) / u (Borel.base z)
    rw [div_self']
  · have hs := (Borel.smooth b).self_of_nhds
    have h := (hc (Borel.base b)).comp_of_eq hs (Borel.localBase_self b)
    refine h.congr (Eventually.of_forall fun z => ?_)
    change d.frame (Borel.base b) (Borel.localBase b z) / u (Borel.localBase b z) =
      Borel.coord d b z / u (Borel.base z)
    unfold Borel.coord Borel.localBase
    rw [hu]
    rw [← mul_div_assoc, div_div, mul_comm (u (_ • _)), ← div_div, mul_div_cancel_right]

/-- **Tom Dieck I (8.20).** Passage from equivariant principal bundles to
ordinary bundles on the Borel construction is a homomorphism. -/
def alpha : Classes G X A →* Classes Unit (Borel G X) A :=
  QuotientGroup.map _ _ (changeOfBase G X A) (changeOfBase_gauge G X A)

theorem alpha_classOf (d : Data G X A) :
    alpha G X A (classOf d) = classOf (changeOfBase G X A d) :=
  QuotientGroup.map_mk _ _ _ _ d

end TopComb.AbelianBundle
