module

public import TopComb.MetricThickening.CriticalSphere.CriticalDisks
public import TopComb.Spaces.QuotientJoinTopology
public import TauCeti.Topology.Homotopy.Extension.Ball
public import TauCeti.Topology.Homotopy.Extension.Prod
public import TauCeti.Topology.Homotopy.Extension.Pushout

@[expose] public section

/-!
# Attaching a ball times a parameter space along the boundary projection

This is part of the proof of Theorem 5.4 of M. Adamaszek, H. Adams, F. Frick, *Metric
reconstruction via optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open TopComb TopComb.Discontinuity Real Set Topology unitInterval CategoryTheory
open CategoryTheory.Limits
open scoped Classical ContinuousMap

namespace TopComb.CriticalSphere

universe u

variable {E M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M]

def sphereToBall (x : AngSphere E) : CriticalBall E :=
  ⟨x, Metric.mem_closedBall.mpr (by rw [dist_zero_right, AngSphere.coe_norm])⟩

theorem continuous_sphereToBall : Continuous (sphereToBall (E := E)) :=
  AngSphere.continuous_coe.subtype_mk _

def sphereProdToBall : C(AngSphere E × M, CriticalBall E × M) :=
  ⟨fun p => (sphereToBall p.1, p.2),
    (continuous_sphereToBall.comp continuous_fst).prodMk continuous_snd⟩

theorem isEmbedding_sphereProdToBall : IsEmbedding (sphereProdToBall (E := E) (M := M)) := by
  have h : IsEmbedding (sphereToBall (E := E)) := by
    exact IsEmbedding.of_comp (f := sphereToBall) (g := Subtype.val) continuous_sphereToBall
      continuous_subtype_val
      (show IsEmbedding ((Subtype.val : CriticalBall E → E) ∘ sphereToBall) from
        (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : Metric.sphere (0 : E) 1 → E)).comp
          (AngSphere.homeomorph (E := E)).isEmbedding)
  exact h.prodMap (Homeomorph.refl M).isEmbedding

theorem range_sphereProdToBall :
    range (sphereProdToBall (E := E) (M := M)) =
      ((Subtype.val ⁻¹' Metric.sphere (0:E) 1) : Set (CriticalBall E)) ×ˢ (univ : Set M) := by
  ext p
  constructor
  · rintro ⟨⟨x,m⟩, rfl⟩
    exact ⟨Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact x.coe_norm), trivial⟩
  · rintro ⟨hp, _⟩
    exact ⟨(AngSphere.ofSphere ⟨p.1, hp⟩, p.2), rfl⟩

theorem hep_sphereProdToBall :
    TauCeti.HasHomotopyExtensionProperty (range (sphereProdToBall (E := E) (M := M))) := by
  rw [range_sphereProdToBall]
  simpa using TauCeti.hasHomotopyExtensionProperty_sphere_closedBall.prod_univ_union_univ_prod
    (Metric.isClosed_sphere.preimage continuous_subtype_val)
    (TauCeti.hasHomotopyExtensionProperty_empty (X := M)) isClosed_empty

def polarToBall : C(AngSphere E × M × I, CriticalBall E × M) :=
  ⟨fun p => (⟨(p.2.2 : ℝ) • (p.1 : E), Metric.mem_closedBall.mpr (by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg p.2.2.2.1, AngSphere.coe_norm, mul_one]
    exact p.2.2.2.2)⟩, p.2.1),
    (((continuous_subtype_val.comp continuous_snd.snd).smul
      (AngSphere.continuous_coe.comp continuous_fst)).subtype_mk _).prodMk continuous_snd.fst⟩

theorem polarToBall_surjective [Nonempty (AngSphere E)] :
    Function.Surjective (polarToBall (E := E) (M := M)) := by
  rintro ⟨v,m⟩
  by_cases h : (v : E) = 0
  · exact ⟨(Classical.choice inferInstance, m, 0), Prod.ext (Subtype.ext (by
      change (0:ℝ) • _ = _
      rw [zero_smul, h])) rfl⟩
  · let t : I := ⟨‖(v : E)‖, norm_nonneg _, norm_criticalBall_le v⟩
    exact ⟨(AngSphere.normalize (v : E) h, m, t), Prod.ext (Subtype.ext (by
      change ‖(v : E)‖ • (AngSphere.normalize (v : E) h : E) = v
      rw [AngSphere.coe_normalize, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]))
      rfl⟩

theorem polarToBall_eq (p q : AngSphere E × M × I)
    (h : polarToBall p = polarToBall q) : QuotientJoin.mk p = QuotientJoin.mk q := by
  have ht : p.2.2 = q.2.2 := by
    apply Subtype.ext
    have hn := congrArg (fun v : CriticalBall E × M => ‖(v.1 : E)‖) h
    change ‖(p.2.2 : ℝ) • (p.1 : E)‖ = ‖(q.2.2 : ℝ) • (q.1 : E)‖ at hn
    simpa [norm_smul, Real.norm_of_nonneg (unitInterval.nonneg _)] using hn
  have hm : p.2.1 = q.2.1 := congrArg Prod.snd h
  by_cases hz : p.2.2 = 0
  · exact QuotientJoin.mk_eq_mk_iff.mpr (Or.inr (Or.inl ⟨hz, ht.symm.trans hz, hm⟩))
  · have hv := congrArg (fun v : CriticalBall E × M => (v.1 : E)) h
    change (p.2.2 : ℝ) • (p.1 : E) = (q.2.2 : ℝ) • (q.1 : E) at hv
    rw [← ht] at hv
    have hh : (p.2.2 : ℝ) ≠ 0 := fun h' => hz (Subtype.ext h')
    exact congrArg QuotientJoin.mk (Prod.ext
      (AngSphere.ext (smul_right_injective E hh hv)) (Prod.ext hm ht))

variable [FiniteDimensional ℝ E]

/-- The product of the ball with the parameter space maps to the join in polar coordinates. -/
def ballJoinMap [Nonempty (AngSphere E)] [CompactSpace M] [T2Space M] :
    C(CriticalBall E × M, QuotientJoin (AngSphere E) M) := by
  have : CompactSpace (AngSphere E) := by
    have : ProperSpace E := FiniteDimensional.proper ℝ E
    have := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
    exact (AngSphere.homeomorph (E := E)).symm.compactSpace
  let P := polarToBall (E := E) (M := M)
  have hs := polarToBall_surjective (E := E) (M := M)
  let f (p : CriticalBall E × M) := QuotientJoin.mk (hs p).choose
  have hf (p : AngSphere E × M × I) : f (P p) = QuotientJoin.mk p :=
    polarToBall_eq _ _ (hs (P p)).choose_spec
  refine ⟨f, (IsQuotientMap.of_surjective_continuous hs P.continuous).continuous_iff.mpr ?_⟩
  change Continuous (fun p => f (P p))
  rw [funext hf]
  exact QuotientJoin.continuous_mk

@[simp] theorem ballJoinMap_polar [Nonempty (AngSphere E)] [CompactSpace M] [T2Space M]
    (p : AngSphere E × M × I) : ballJoinMap (polarToBall p) = QuotientJoin.mk p :=
  polarToBall_eq _ _ (polarToBall_surjective (polarToBall p)).choose_spec

omit [FiniteDimensional ℝ E] in
theorem polarToBall_one (x : AngSphere E) (m : M) :
    polarToBall (x, m, (1 : I)) = sphereProdToBall (x, m) :=
  Prod.ext (Subtype.ext (one_smul ℝ (x : E))) rfl


/-- The join is the pushout of the boundary inclusion along the projection to the sphere. -/
theorem isPushout_diskJoin [Nonempty (AngSphere E)] [CompactSpace M] [T2Space M]
    [Nonempty M] (m₀ : M) :
    IsPushout (TopCat.ofHom (sphereProdToBall (E := E) (M := M)))
      (TopCat.ofHom (ContinuousMap.fst : C(AngSphere E × M, AngSphere E)))
      (TopCat.ofHom (ballJoinMap (E := E) (M := M))) (TopCat.ofHom (QuotientJoin.inX m₀)) := by
  let j := TopCat.ofHom (ballJoinMap (E := E) (M := M))
  let k := TopCat.ofHom (QuotientJoin.inX (X := AngSphere E) m₀)
  let i := TopCat.ofHom (sphereProdToBall (E := E) (M := M))
  let a := TopCat.ofHom (ContinuousMap.fst : C(AngSphere E × M, AngSphere E))
  have hw : i ≫ j = a ≫ k := by
    ext p
    change ballJoinMap (sphereProdToBall p) = QuotientJoin.mk (p.1, m₀, (1 : I))
    rw [← polarToBall_one p.1 p.2, ballJoinMap_polar, QuotientJoin.mk_one]
  let desc (s : PushoutCocone i a) : TopCat.of (QuotientJoin (AngSphere E) M) ⟶ s.pt :=
    TopCat.ofHom (QuotientJoin.lift (s.inl.hom.comp polarToBall) (by
      intro p q hh
      rcases QuotientJoin.mk_eq_mk_iff.mp hh with rfl | ⟨hp,hq,hm⟩ | ⟨hp,hq,hx⟩
      · rfl
      · apply congrArg s.inl
        apply Prod.ext _ hm
        apply Subtype.ext
        change (p.2.2 : ℝ) • (p.1 : E) = (q.2.2 : ℝ) • (q.1 : E)
        rw [hp, hq]
        simp
      · have hb (v : AngSphere E × M × I) (ht : v.2.2 = 1) :
            s.inl (polarToBall v) = s.inr v.1 := by
          obtain ⟨x,m,t⟩ := v
          change t = 1 at ht
          subst t
          rw [polarToBall_one]
          exact ConcreteCategory.congr_hom s.condition (x,m)
        change s.inl (polarToBall p) = s.inl (polarToBall q)
        rw [hb p hp, hb q hq, hx]))
  have hl (s : PushoutCocone i a) : ∀ p, desc s (j p) = s.inl p := by
    intro p
    obtain ⟨t, rfl⟩ := polarToBall_surjective p
    change desc s (ballJoinMap (polarToBall t)) = _
    rw [ballJoinMap_polar]
    rfl
  have hk (s : PushoutCocone i a) : ∀ x, desc s (k x) = s.inr x := by
    intro x
    change s.inl (polarToBall (x,m₀,1)) = s.inr x
    rw [polarToBall_one]
    exact ConcreteCategory.congr_hom s.condition (x,m₀)
  refine IsPushout.of_isColimit' ⟨hw⟩ (PushoutCocone.IsColimit.mk hw desc
    (fun s => TopCat.hom_ext (ContinuousMap.ext (hl s)))
    (fun s => TopCat.hom_ext (ContinuousMap.ext (hk s))) ?_)
  intro s d hd _
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro z
  obtain ⟨p, rfl⟩ := QuotientJoin.isQuotientMap_mk.surjective z
  rw [← ballJoinMap_polar p]
  exact (ConcreteCategory.congr_hom hd (polarToBall p)).trans (hl s _).symm

end TopComb.CriticalSphere
