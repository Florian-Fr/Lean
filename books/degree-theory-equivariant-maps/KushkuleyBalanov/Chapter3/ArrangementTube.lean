module

public import KushkuleyBalanov.Chapter3.StratumProduct
public import TopComb.TransformationGroups.ArrangementDimension
import TopComb.TransformationGroups.OneOrbitType

/-!
# Chapter 3, §3.3. Deformations across intersecting fixed spheres

For a finite orthogonal action the nonprincipal set is a union of fixed
subspheres. The minimum displacement outside the kernel and the projection
to intersections from `ArrangementTube` give an equivariant strong deformation
retraction of arbitrarily small closed neighborhoods. For a subgroup `H`,
use the displacements outside `H` and restrict to the fixed sphere. This
captures the entire higher-isotropy locus in Remark 3.3. The Hausdorff
dimension estimate in Remark 3.2 holds on every time slice, even on subsets
meeting several of the fixed spheres.

This gives Lemma A and Remarks 3.2 and 3.3 in part, on representation spheres
only. The neighborhoods are defined by minimum displacement and need not have
smooth frontier, and the deformation is not the foliation by smooth curves of
Lemma A.
-/

@[expose] public section

noncomputable section

open Metric Set Topology MulAction TopComb TopComb.ArrangementTube
open scoped Classical unitInterval

namespace KushkuleyBalanov

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ρ : G →* E ≃ₗᵢ[ℝ] E) (H : Subgroup G)

local notation "S" => sphere (0 : E) 1

/-- For elements inside the subgroup use the identity operator, whose kernel
misses the sphere. This also handles an empty family of fixed spheres. -/
def outsideDisplacement (g : G) : E →L[ℝ] E :=
  if g ∈ H then ContinuousLinearMap.id ℝ E else displacement ρ g

/-- The normalizer permutes all the defining norms. -/
theorem outsideDisplacement_conj (a : G) (ha : a ∈ Subgroup.normalizer (H : Set G))
    (g : G) (x : E) :
    ‖outsideDisplacement ρ H (MulAut.conj a g) (ρ a x)‖ =
      ‖outsideDisplacement ρ H g x‖ := by
  have hg : MulAut.conj a g ∈ H ↔ g ∈ H := (Subgroup.mem_normalizer_iff.mp ha g).symm
  by_cases h : g ∈ H
  · simp only [outsideDisplacement, ite_eq_left (hg.mpr h), ite_eq_left h,
      ContinuousLinearMap.id_apply, LinearIsometryEquiv.norm_map]
  have he : ρ (MulAut.conj a g) (ρ a x) = ρ a (ρ g x) := by
    change (ρ (MulAut.conj a g) * ρ a) x = (ρ a * ρ g) x
    rw [← map_mul, ← map_mul, MulAut.conj_apply, mul_assoc, inv_mul_cancel, mul_one]
  rw [outsideDisplacement, ite_eq_right (mt hg.mp h), outsideDisplacement, ite_eq_right h,
    displacement_apply, displacement_apply, he, ← map_sub, LinearIsometryEquiv.norm_map]

theorem gauge_outsideDisplacement_zero [Fintype G] (x : S) :
    letI := orthogonalSphereMulAction ρ
    gauge (outsideDisplacement ρ H) x = 0 ↔ ∃ g : G, g ∉ H ∧ g • x = x := by
  let _ := orthogonalSphereMulAction ρ
  rw [gauge_eq_zero_iff]
  constructor
  · rintro ⟨g, hg⟩
    by_cases h : g ∈ H
    · rw [outsideDisplacement, ite_eq_left h] at hg
      exact (ne_zero_of_mem_unit_sphere x hg).elim
    rw [outsideDisplacement, ite_eq_right h, displacement_apply, sub_eq_zero] at hg
    exact ⟨g, h, Subtype.ext hg⟩
  · rintro ⟨g, h, hg⟩
    refine ⟨g, ?_⟩
    rw [outsideDisplacement, ite_eq_right h, displacement_apply, sub_eq_zero]
    exact congrArg Subtype.val hg

variable [Finite G] [FiniteDimensional ℝ E]

/-- An invariant neighborhood retract for any union of fixed spheres indexed
by the elements outside a subgroup. The deformation is equivariant under the
normalizer, and at every positive time it takes the closure into the open set. -/
theorem exists_outsideDisplacement_deformation {A W : Set S}
    (ha : letI := orthogonalSphereMulAction ρ
          ∀ x : S, x ∈ A ↔ ∃ g : G, g ∉ H ∧ g • x = x)
    (ho : IsOpen W) (hw : A ⊆ W) :
    letI := orthogonalSphereMulAction ρ
    ∃ U : Set S, IsOpen U ∧ A ⊆ U ∧ closure U ⊆ W ∧
      (∀ g ∈ Subgroup.normalizer (H : Set G), ∀ x ∈ U, g • x ∈ U) ∧
      ∃ D : C(I × ↥(closure U), ↥(closure U)),
        (∀ x, D (0, x) = x) ∧ (∀ x, (D (1, x)).val ∈ A) ∧
        (∀ t (x : closure U), x.val ∈ A → D (t, x) = x) ∧
        (∀ t : I, 0 < t → ∀ x, (D (t, x)).val ∈ U) ∧
        (∀ t (B : Set (closure U)), dimH ((fun x => D (t, x)) '' B) ≤ dimH B) ∧
        ∀ g ∈ Subgroup.normalizer (H : Set G), ∀ t (x y : closure U),
          g • x.val = y.val → g • (D (t, x)).val = (D (t, y)).val := by
  let _ := orthogonalSphereMulAction ρ
  let _ := Fintype.ofFinite G
  let T := outsideDisplacement ρ H
  have hz (x : S) : gauge T x = 0 ↔ x ∈ A :=
    (gauge_outsideDisplacement_zero ρ H x).trans (ha x).symm
  obtain ⟨r, hr, hb⟩ := exists_small_radius T ho (fun x h => hw ((hz x).mp h))
  have hp (x : S) (hx : gauge T x ≤ r) := (hb x hx).2
  have hl (x : closure (neighborhood T r)) :=
    (mem_closure_neighborhood hr hp x.val).mp x.property
  refine ⟨neighborhood T r, isOpen_neighborhood T r, fun x hx => ((hz x).mpr hx).trans_lt hr,
    fun x hx => (hb x ((mem_closure_neighborhood hr hp x).mp hx)).1, ?_,
    homotopy hr hp, ?_, ?_, ?_, ?_, dimH_image_homotopy_le hr hp, ?_⟩
  · intro g hg x hx
    exact (gauge_map (MulAut.conj g).toEquiv (ρ g) (outsideDisplacement_conj ρ H g hg)
      x).trans_lt hx
  · intro x
    exact Subtype.ext (Subtype.ext (deform_zero T (norm_eq_of_mem_sphere x.val)))
  · intro x
    exact (hz _).mp (gauge_deform_one T x.val)
  · intro t x hx
    exact Subtype.ext (Subtype.ext
      (deform_fixed t (norm_eq_of_mem_sphere x.val) ((hz x.val).mpr hx)))
  · intro t ht x
    have h := hp _ (hl x)
    rcases (hl x).eq_or_lt with he | he
    · exact (gauge_deform_lt ht (norm_eq_of_mem_sphere x.val) h (hr.trans_eq he.symm)).trans_eq he
    · exact (gauge_deform_le t (norm_eq_of_mem_sphere x.val) h).trans_lt he
  · intro g hg t x y he
    apply Subtype.ext
    change ρ g (deform T t x.val) = deform T t y.val
    rw [← show ρ g x.val = (y.val : E) from congrArg Subtype.val he]
    exact (deform_map (MulAut.conj g).toEquiv (ρ g)
      (outsideDisplacement_conj ρ H g hg) t x.val).symm

/-- **Lemma A and Remark 3.2 in part** (p. 60): an equivariant strong
deformation retraction onto the nonprincipal set of an arbitrary
representation sphere, without the smooth frontier or the foliation by smooth
curves of Lemma A. No restriction on the number of orbit types or the
angles between the fixed subspaces is needed. -/
theorem exists_nonprincipal_strong_deformation {W : Set S} (ho : IsOpen W)
    (hw : letI := orthogonalSphereMulAction ρ
          {x : S | ¬ IsPrincipalOrbit G x} ⊆ W) :
    letI := orthogonalSphereMulAction ρ
    let N := {x : S | ¬ IsPrincipalOrbit G x}
    ∃ U : Set S, IsOpen U ∧ N ⊆ U ∧ closure U ⊆ W ∧
      (∀ (g : G), ∀ x ∈ U, g • x ∈ U) ∧
      ∃ D : C(I × ↥(closure U), ↥(closure U)),
        (∀ x, D (0, x) = x) ∧ (∀ x, (D (1, x)).val ∈ N) ∧
        (∀ t (x : closure U), x.val ∈ N → D (t, x) = x) ∧
        (∀ t : I, 0 < t → ∀ x, (D (t, x)).val ∈ U) ∧
        (∀ t (B : Set (closure U)), dimH ((fun x => D (t, x)) '' B) ≤ dimH B) ∧
        ∀ (g : G) t (x y : closure U),
          g • x.val = y.val → g • (D (t, x)).val = (D (t, y)).val := by
  let _ := orthogonalSphereMulAction ρ
  have ha (x : S) : ¬ IsPrincipalOrbit G x ↔ ∃ g : G, g ∉ ρ.ker ∧ g • x = x := by
    rw [isPrincipalOrbit_orthogonalSphere_iff ρ x]
    simp only [MonoidHom.mem_ker, not_forall, exists_prop, and_comm]
  obtain ⟨U, hu, hs, hc, hi, D, h₀, h₁, hfix, ht, hd, he⟩ :=
    exists_outsideDisplacement_deformation ρ ρ.ker ha ho hw
  have hn (g : G) : g ∈ Subgroup.normalizer (ρ.ker : Set G) := by
    rw [Subgroup.normalizer_eq_top_iff.mpr inferInstance]
    exact Subgroup.mem_top _
  exact ⟨U, hu, hs, hc, fun g => hi g (hn g), D, h₀, h₁, hfix, ht, hd, fun g => he g (hn g)⟩

local notation "XH" => orthogonalFixedSphere ρ H

/-- **Remark 3.3 in part** (p. 60): a deformation retraction onto the
higher-isotropy locus inside the H-fixed sphere of a representation sphere,
without the smooth frontier or the foliation by smooth curves. Equivariance
holds for the Weyl group N(H)/H. The locus includes points fixed by elements
outside the normalizer as well. -/
theorem exists_higherIsotropy_strong_deformation {W : Set XH} (ho : IsOpen W)
    (hw : letI := orthogonalSphereMulAction ρ
          {x : XH | H < stabilizer G x.val} ⊆ W) :
    letI := orthogonalSphereMulAction ρ
    let A := {x : XH | H < stabilizer G x.val}
    ∃ U : Set XH, IsOpen U ∧ A ⊆ U ∧ closure U ⊆ W ∧
      (∀ q : NormalizerQuotient H, ∀ x ∈ U, q • x ∈ U) ∧
      ∃ D : C(I × ↥(closure U), ↥(closure U)),
        (∀ x, D (0, x) = x) ∧ (∀ x, (D (1, x)).val ∈ A) ∧
        (∀ t (x : closure U), x.val ∈ A → D (t, x) = x) ∧
        (∀ t : I, 0 < t → ∀ x, (D (t, x)).val ∈ U) ∧
        (∀ t (B : Set (closure U)), dimH ((fun x => D (t, x)) '' B) ≤ dimH B) ∧
        ∀ (q : NormalizerQuotient H) t (x y : closure U),
          q • x.val = y.val → q • (D (t, x)).val = (D (t, y)).val := by
  let _ := orthogonalSphereMulAction ρ
  let B := {x : S | ∃ g : G, g ∉ H ∧ g • x = x}
  have hB (x : XH) : x.val ∈ B ↔ H < stabilizer G x.val := by
    have hle : H ≤ stabilizer G x.val := fun g hg => mem_stabilizer_iff.mpr (x.2 g hg)
    constructor
    · rintro ⟨g, hg, he⟩
      exact lt_of_le_not_ge hle fun h => hg (h (mem_stabilizer_iff.mpr he))
    · intro h
      by_contra hn
      exact h.not_ge (fun g hg => Classical.byContradiction fun hh =>
        hn ⟨g, hh, mem_stabilizer_iff.mp hg⟩)
  have hclosed : IsClosed (fixedSubMulAction H S : Set S) := by
    have he : (fixedSubMulAction H S : Set S) = ⋂ g ∈ H, {x : S | g • x = x} := by
      ext x
      simp [mem_fixedSubMulAction]
    rw [he]
    refine isClosed_biInter fun g _ => isClosed_eq ?_ continuous_id
    exact ((ρ g).continuous.comp continuous_subtype_val).subtype_mk _
  let W' := ((Subtype.val : XH → S) '' Wᶜ)ᶜ
  have ho' : IsOpen W' := (hclosed.isClosedEmbedding_subtypeVal.isClosedMap
    _ ho.isClosed_compl).isOpen_compl
  have hw' : B ⊆ W' := by
    rintro _ hx ⟨x, hnx, rfl⟩
    exact hnx (hw ((hB x).mp hx))
  obtain ⟨V, hv, hb, hc, hi, D, h₀, h₁, hfix, ht, hd, he⟩ :=
    exists_outsideDisplacement_deformation ρ H (A := B) (fun _ => Iff.rfl) ho' hw'
  let U : Set XH := Subtype.val ⁻¹' V
  have hj : closure U ⊆ (Subtype.val : XH → S) ⁻¹' closure V :=
    continuous_subtype_val.closure_preimage_subset V
  let j (x : closure U) : closure V := ⟨x.val.val, hj x.property⟩
  have hjc : Continuous j := continuous_subtype_val.subtype_val.subtype_mk _
  let Y (p : I × ↥(closure U)) : XH :=
    ⟨(D (p.1, j p.2)).val, fun g hg =>
      he g (Subgroup.le_normalizer hg) p.1 (j p.2) (j p.2) (p.2.val.2 g hg)⟩
  have hY : Continuous Y :=
    (D.continuous.comp (continuous_fst.prodMk (hjc.comp continuous_snd))).subtype_val.subtype_mk _
  have hY0 (x : closure U) : Y (0, x) = x.val :=
    Subtype.ext (congrArg (Subtype.val : closure V → S) (h₀ (j x)))
  have hYU (p : I × ↥(closure U)) : Y p ∈ closure U := by
    rcases p with ⟨t, x⟩
    rcases t.property.1.eq_or_lt with h | h
    · have hz : t = 0 := Subtype.ext h.symm
      rw [hz, hY0]
      exact x.property
    · exact subset_closure (show Y (t, x) ∈ U from ht t h (j x))
  refine ⟨U, hv.preimage continuous_subtype_val, fun x hx => hb ((hB x).mpr hx),
    ?_, ?_, ⟨fun p => ⟨Y p, hYU p⟩, hY.subtype_mk hYU⟩,
    fun x => Subtype.ext (hY0 x), fun x => (hB (Y (1, x))).mp (h₁ (j x)), ?_,
    fun t h x => ht t h (j x), ?_, ?_⟩
  · intro x hx
    by_contra hn
    exact hc (hj hx) ⟨x, hn, rfl⟩
  · intro q
    exact QuotientGroup.induction_on q fun a x hx => hi a.val a.2 x.val hx
  · intro t x hx
    exact Subtype.ext (Subtype.ext
      (congrArg (Subtype.val : closure V → S) (hfix t (j x) ((hB x.val).mpr hx))))
  · intro t B
    have hjiso : Isometry j := fun _ _ => rfl
    have hd' := hd t (j '' B)
    rw [image_image, hjiso.dimH_image] at hd'
    rw [← hjiso.dimH_image, image_image]
    exact hd'
  · intro q
    refine QuotientGroup.induction_on q fun a t x y h => ?_
    exact Subtype.ext (he a.val a.2 t (j x) (j y) (congrArg Subtype.val h))

end KushkuleyBalanov
