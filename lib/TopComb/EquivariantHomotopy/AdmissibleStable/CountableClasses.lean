module

public import TopComb.EquivariantHomotopy.AdmissibleStable.AdmissibleClasses
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.RepresentationTheory.Compact.Averaging
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Countably many continuous representations of a compact group

Let `G` be a compact topological group with a countable basis, for example a compact Lie group. The
set of isomorphism classes of continuous complex representations of `G` of finite dimension is
countable (`TopComb.AdmissibleReps.countable_continuous`).

The proof does not use the theorem of Peter and Weyl. A continuous representation on `ℂⁿ` is an
element of the space `C(G, End ℂⁿ)`, which has a countable basis, and two representations `ρ`, `σ`
which are near to each other are isomorphic: the averaged map `∫ σ(g) ρ(g⁻¹) dg` is an intertwining
operator near to the identity (`TopComb.ContRep.isIsomorphic_of_dist_lt`). Hence the isomorphism
class is a locally constant function on a separable space.
-/

@[expose] public section

noncomputable section

open Set Topology MeasureTheory

universe v

namespace TopComb

open ComplexRep

/-- **Continuous representations of `G` on `ℂⁿ`**: continuous multiplicative maps from `G` to the
algebra of endomorphisms, as a subspace of `C(G, End ℂⁿ)`. -/
abbrev ContRep (G : Type v) [Group G] [TopologicalSpace G] (n : ℕ) : Type v :=
  {F : C(G, EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) //
    F 1 = 1 ∧ ∀ g h, F (g * h) = F g * F h}

namespace ContRep

variable {G : Type v} [Group G] [TopologicalSpace G] {n : ℕ}

/-- The representation on `ℂⁿ` as an element of `TopComb.ComplexRep`. -/
def toRep (F : ContRep G n) : ComplexRep G :=
  letI : DistribMulAction G (EuclideanSpace ℂ (Fin n)) :=
    { smul := fun g x ↦ F.1 g x
      one_smul := fun x ↦ congrArg (fun A : _ →L[ℂ] _ ↦ A x) F.2.1
      mul_smul := fun g h x ↦ congrArg (fun A : _ →L[ℂ] _ ↦ A x) (F.2.2 g h)
      smul_zero := fun g ↦ map_zero (F.1 g)
      smul_add := fun g ↦ map_add (F.1 g) }
  letI : SMulCommClass G ℂ (EuclideanSpace ℂ (Fin n)) := ⟨fun g c x ↦ map_smul (F.1 g) c x⟩
  ⟨EuclideanSpace ℂ (Fin n)⟩

/-- **Each continuous representation is isomorphic to a representation on `ℂⁿ`.** -/
theorem exists_isIsomorphic (V : ComplexRep G) (hV : V ∈ AdmissibleReps.continuous G) :
    ∃ (n : ℕ) (F : ContRep G n), F.toRep.IsIsomorphic V := by
  have := AdmissibleReps.mem_continuous_iff.1 hV
  let n := Module.finrank ℂ V
  let e : EuclideanSpace ℂ (Fin n) ≃L[ℂ] V := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  let A : G → V →L[ℂ] V := fun g ↦
    LinearMap.toContinuousLinearMap (Representation.ofDistribMulAction ℂ G V g)
  have hA : ∀ g v, A g v = g • v := fun _ _ ↦ rfl
  let F : G → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) := fun g ↦
    (e.symm : V →L[ℂ] _).comp ((A g).comp (e : _ →L[ℂ] V))
  have hF : ∀ g x, F g x = e.symm (g • e x) := fun _ _ ↦ rfl
  have hc : Continuous F := continuous_clm_apply.2 fun x ↦ by
    simp only [hF]
    exact e.symm.continuous.comp (continuous_id.smul continuous_const)
  refine ⟨n, ⟨⟨F, hc⟩, ?_, fun g h ↦ ?_⟩, e.toLinearEquiv, fun g x ↦ ?_⟩
  · ext1 x
    change F 1 x = x
    rw [hF, one_smul, e.symm_apply_apply]
  · ext1 x
    change F (g * h) x = F g (F h x)
    rw [hF, hF, hF, e.apply_symm_apply, mul_smul]
  · exact (congrArg e (hF g x)).trans (e.apply_symm_apply _)

variable [IsTopologicalGroup G] [CompactSpace G]

/-- **Near representations are isomorphic**: two continuous representations `ρ` and `σ` of a compact
group on `ℂⁿ` are isomorphic if `d(σ, ρ) (‖ρ‖ + 1) < 1` for the supremum norm. -/
theorem isIsomorphic_of_dist_lt (ρ σ : ContRep G n) (h : dist σ.1 ρ.1 * (‖ρ.1‖ + 1) < 1) :
    ρ.toRep.IsIsomorphic σ.toRep := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let E := EuclideanSpace ℂ (Fin n)
  let f : C(G, E →L[ℂ] E) := ⟨fun g ↦ σ.1 g * ρ.1 g⁻¹,
    σ.1.continuous.mul (ρ.1.continuous.comp continuous_inv)⟩
  let c : C(G, E →L[ℂ] E) := ContinuousMap.const G 1
  have hf : ∀ g, f g = σ.1 g * ρ.1 g⁻¹ := fun _ ↦ rfl
  have hinv : ∀ g, ρ.1 g * ρ.1 g⁻¹ = 1 := fun g ↦ by rw [← ρ.2.2, mul_inv_cancel, ρ.2.1]
  let T : E →L[ℂ] E := TauCeti.haarAverage G (𝕜 := ℂ) f
  -- `T` is near to the identity
  have h1 : ‖f - c‖ ≤ dist σ.1 ρ.1 * ‖ρ.1‖ := by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun g ↦ ?_
    have h2 : (f - c) g = (σ.1 g - ρ.1 g) * ρ.1 g⁻¹ := by
      rw [ContinuousMap.sub_apply, hf, sub_mul, hinv]
      rfl
    rw [h2]
    exact (norm_mul_le _ _).trans (mul_le_mul ((dist_eq_norm _ _).symm.trans_le
      (ContinuousMap.dist_apply_le_dist g)) (ρ.1.norm_coe_le_norm _) (norm_nonneg _) dist_nonneg)
  have h3 : ‖1 - T‖ < 1 := by
    have h4 : T - 1 = TauCeti.haarAverage G (𝕜 := ℂ) (f - c) := by
      rw [map_sub, TauCeti.haarAverage_const]
    rw [norm_sub_rev, h4]
    refine ((TauCeti.norm_haarAverage_apply_le G _).trans h1).trans_lt (lt_of_le_of_lt ?_ h)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) dist_nonneg
  have hT : IsUnit T := by
    have := (Units.oneSub (1 - T) h3).isUnit
    rwa [Units.val_oneSub, sub_sub_cancel] at this
  -- `T` is an intertwining operator
  have hcomm : ∀ g, σ.1 g * T = T * ρ.1 g := fun g ↦ by
    have h5 : ((ContinuousLinearMap.compL ℂ E E E (σ.1 g) : C(E →L[ℂ] E, E →L[ℂ] E)).comp f) =
        (((ContinuousLinearMap.compL ℂ E E E).flip (ρ.1 g) :
          C(E →L[ℂ] E, E →L[ℂ] E)).comp f).comp (ContinuousMap.mulLeft g) := by
      ext1 k
      change σ.1 g * (σ.1 k * ρ.1 k⁻¹) = σ.1 (g * k) * ρ.1 (g * k)⁻¹ * ρ.1 g
      rw [σ.2.2, mul_assoc, mul_assoc, ← ρ.2.2, mul_inv_rev, inv_mul_cancel_right]
    have h6 := congrArg (TauCeti.haarAverage G (𝕜 := ℂ)) h5
    rwa [TauCeti.haarAverage_comp_mulLeft, ContinuousLinearMap.haarAverage_comp_comm,
      ContinuousLinearMap.haarAverage_comp_comm] at h6
  obtain ⟨u, hu⟩ := hT
  refine ⟨(ContinuousLinearEquiv.unitsEquiv ℂ E u).toLinearEquiv, fun g x ↦ ?_⟩
  change (u : E →L[ℂ] E) (ρ.1 g x) = σ.1 g ((u : E →L[ℂ] E) x)
  rw [hu]
  exact congrArg (fun A : E →L[ℂ] E ↦ A x) (hcomm g).symm

/-- The isomorphism class is a locally constant function on the space of continuous representations
on `ℂⁿ`. -/
theorem isLocallyConstant_mk :
    IsLocallyConstant fun F : ContRep G n ↦ ComplexRepClass.mk F.toRep := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun ρ ↦ ?_
  have h : Continuous fun σ : ContRep G n ↦ dist σ.1 ρ.1 * (‖ρ.1‖ + 1) :=
    (continuous_subtype_val.dist continuous_const).mul continuous_const
  have h0 : dist ρ.1 ρ.1 * (‖ρ.1‖ + 1) < 1 := by rw [dist_self, zero_mul]; exact one_pos
  filter_upwards [h.continuousAt.eventually_lt continuousAt_const h0] with σ hσ
  exact (ComplexRepClass.mk_eq_mk_iff.2 (isIsomorphic_of_dist_lt ρ σ hσ)).symm

theorem countable_range_mk [SecondCountableTopology G] :
    (range fun F : ContRep G n ↦ ComplexRepClass.mk F.toRep).Countable := by
  have : ProperSpace (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
    FiniteDimensional.proper ℂ _
  have : SecondCountableTopology (ContRep G n) := 
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨D, hD, hD'⟩ := TopologicalSpace.exists_countable_dense (ContRep G n)
  refine (hD.image fun F ↦ ComplexRepClass.mk F.toRep).mono ?_
  rintro _ ⟨F, rfl⟩
  obtain ⟨F', hF', hFD⟩ := hD'.inter_open_nonempty _
    (isLocallyConstant_mk.isOpen_fiber (ComplexRepClass.mk F.toRep)) ⟨F, rfl⟩
  exact ⟨F', hFD, hF'⟩

end ContRep

namespace AdmissibleReps

variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **The set of isomorphism classes of continuous complex representations** of a compact group with
a countable basis is countable. -/
theorem countable_continuous [SecondCountableTopology G] :
    ((continuous G).toAddSubmonoid : Set (ComplexRepClass G)).Countable := by
  refine (countable_iUnion fun n ↦ ContRep.countable_range_mk (G := G) (n := n)).mono fun s hs ↦ ?_
  induction s using ComplexRepClass.induction with | _ V
  obtain ⟨n, F, hF⟩ := ContRep.exists_isIsomorphic V (mem_iff_mk_mem.2 hs)
  exact mem_iUnion.2 ⟨n, F, ComplexRepClass.mk_eq_mk_iff.2 hF⟩

/-- **The set of isomorphism classes of continuous complex representations of a compact Lie group is
countable.** Only the charts are used: `G` is a compact topological group which is locally
homeomorphic to a space with a countable basis. -/
theorem countable_continuous_of_chartedSpace (M : Type*) [TopologicalSpace M]
    [SecondCountableTopology M] [ChartedSpace M G] :
    ((continuous G).toAddSubmonoid : Set (ComplexRepClass G)).Countable :=
  have := ChartedSpace.secondCountable_of_sigmaCompact M G
  countable_continuous G

end AdmissibleReps

end TopComb
