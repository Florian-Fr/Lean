module

public import TopComb.TransformationGroups.AbelianBundleBorel

/-!
# A criterion for equality of Borel bundle classes

Compare the two bundles after passing to `EG × X`. A function `u` giving the
change of the chosen points in the fibres has to account for the action on the
first bundle. Its continuity is tested in the two systems of local charts.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MulAction TauCeti

namespace TopComb.Lashof

open AbelianBundle

variable {G A X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]

/-- Projection onto the diagonal orbit space. -/
def orbitMap (G X : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] : C(MilnorJoin G × X, Borel G X) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
@[simp] theorem orbitMap_smul (g : G) (z : MilnorJoin G × X) :
    orbitMap G X (g • z) = orbitMap G X z := Quotient.sound (mem_orbit _ g)

omit [TopologicalSpace A] [IsTopologicalGroup A] in
private theorem comparison_div (a b c d e f : A) :
    a * b / c / d / (a * (b * e) / f) = f / c / (d * e) := by
  apply Additive.ofMul.injective
  simp only [ofMul_div, ofMul_mul]
  abel

omit [TopologicalSpace A] [IsTopologicalGroup A] in
private theorem reverse_div (a b c d : A) :
    a / b / d = a * (c / d) / b / c := by
  apply Additive.ofMul.injective
  simp only [ofMul_div, ofMul_mul]
  abel

/-- A comparison with the Borel bundle in coordinates. -/
theorem alpha_eq_iff (d : Data G X A) (b : Data Unit (Borel G X) A) :
    alpha G X A (classOf d) = classOf b ↔
    ∃ u : MilnorJoin G × X → A,
      (∀ (g : G) z, d.act (g, z.2) = u z / u (g • z)) ∧
      ∀ w, ContinuousAt (fun z => d.frame w.2 z.2 /
        b.frame (orbitMap G X w) (orbitMap G X z) / u z) w := by
  let q := orbitMap G X
  let S := lifts G X
  rw [alpha_classOf, classOf_eq_iff]
  constructor
  · rintro ⟨v, -, hv⟩
    have hP : HasEquivariantCharts G (Quotient.mk (orbitRel G (MilnorJoin G × X))) :=
      MilnorJoin.principal ContinuousMap.fst (fun _ _ => rfl)
    choose r hr using fun z => hP.exists_smul_eq (x := z) (S.over (q z)).symm
    have hs (g : G) (z : MilnorJoin G × X) : r (g • z) * g = r z := by
      apply ratio_unique (fun _ _ hh => hP.eq_one_of_smul_eq hh) (z := z)
      rw [mul_smul, hr, hr, show q (g • z) = q z from orbitMap_smul _ _]
    let u (z : MilnorJoin G × X) := v (q z) * d.act (r z, z.2)
    refine ⟨u, fun g z => ?_, fun w => ?_⟩
    · unfold u
      have hh := d.law (r (g • z)) g z.2
      rw [hs] at hh
      rw [show q (g • z) = q z from orbitMap_smul _ _, hh]
      change _ = _ / (v _ * d.act (_, g • z.2))
      rw [← mul_assoc, mul_div_cancel_left]
    · let δ (z : MilnorJoin G × X) := S.k (q w) (q z) * r z
      have hδ : ContinuousAt δ w := continuousAt_ratio hP
        ((S.continuousAt_center (q w)).comp (f := q) q.continuous.continuousAt)
        continuousAt_id δ (fun z => by simp [δ, mul_smul, hr])
      have he (z : MilnorJoin G × X) :
          δ z • z.2 = Borel.localBase (q w) (q z) := by
        unfold δ
        rw [mul_smul, show r z • z.2 = Borel.base (q z) from congrArg Prod.snd (hr z)]
      have hd := (d.action _).comp (hδ.prodMk continuous_snd.continuousAt)
      have hb := (hv (q w)).comp (f := q) q.continuous.continuousAt
      refine (hb.div' hd).congr (Eventually.of_forall fun z => ?_)
      change Borel.coord d (q w) (q z) / b.frame (q w) (q z) / v (q z) /
        (d.frame (δ w • w.2) (δ z • z.2) * d.act (δ z, z.2) / d.frame w.2 z.2) =
        d.frame w.2 z.2 / b.frame (q w) (q z) / (v (q z) * d.act (r z, z.2))
      rw [he, he, Borel.localBase_self, show d.act (δ z, z.2) =
        d.act (S.k (q w) (q z), Borel.base (q z)) * d.act (r z, z.2) by
          unfold δ
          rw [d.law, show r z • z.2 = Borel.base (q z) from congrArg Prod.snd (hr z)]]
      exact comparison_div _ _ _ _ _ _
  · rintro ⟨u, hu, hc⟩
    refine ⟨fun z => u (S.point z), fun g z => ?_, fun w => ?_⟩
    · rw [Subsingleton.elim g 1, Data.act_one, Data.act_one, one_smul, div_self', div_self']
    · let s (z : Borel G X) := S.k w z • S.point z
      have hs : s w = S.point w := by unfold s; rw [Points.diag, one_smul]
      have hh (z : Borel G X) : q (s z) = z :=
        (orbitMap_smul _ _).trans (S.over z)
      have ht := (hc (S.point w)).comp_of_eq (f := s) (S.continuousAt_center w) hs
      refine ht.congr (Eventually.of_forall fun z => ?_)
      change d.frame (Borel.base w) (Borel.localBase w z) /
        b.frame (q (S.point w)) (q (s z)) / u (s z) =
        Borel.coord d w z / b.frame w z / u (S.point z)
      rw [show q (S.point w) = w from S.over w, hh]
      unfold Borel.coord
      rw [show d.act ((lifts G X).k w z, Borel.base z) =
        u (S.point z) / u (s z) from hu _ (S.point z)]
      exact reverse_div _ _ _ _

end TopComb.Lashof
