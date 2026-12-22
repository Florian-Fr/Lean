module

public import GHSpheres.KatzHemisphere
public import GHSpheres.KatzTetra

@[expose] public section

/-!
# The good covers used in Remark 5.7

An open hemisphere intersection retracts from the corresponding convex cone.
For a face of diameter less than `2π/3` spanning zero, the open hemispheres
with poles at its vertices cover the entire sphere. Indeed, a tetrahedron
about zero has positive weights and spans three-space.
-/

noncomputable section
namespace GHSpheres.Katz

open TopComb TopComb.Nerve TopComb.Rips
open scoped RealInnerProductSpace ContinuousMap

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- Every nonempty intersection of a nonempty family of open hemispheres is contractible. -/
theorem cap_good (s : Finset (S 2)) (hs : s.Nonempty) (h : (⋂ v ∈ s, cap v).Nonempty) :
    ContractibleSpace (⋂ v ∈ s, cap v) := by
  let V := ⋂ v ∈ s, cap v
  let W : Set E := ⋂ v ∈ s, {x : E | 0 < ⟪v.val, x⟫}
  have hW : Convex ℝ W := convex_iInter fun v => convex_iInter fun _ =>
    convex_halfSpace_gt (innerₗ E v.val).isLinear _
  have hm (x : V) : x.val.val ∈ W := by
    refine Set.mem_iInter₂.mpr fun v hv => ?_
    change 0 < ⟪v.val, x.val.val⟫
    rw [real_inner_comm]
    exact Set.mem_iInter₂.mp x.property v hv
  let i : C(V, W) := ⟨fun x => ⟨x.val.val, hm x⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨x, hx⟩ := h
  let p : V := ⟨x, hx⟩
  have : ContractibleSpace W := hW.contractibleSpace ⟨_, (i p).property⟩
  have hn (z : W) : z.val ≠ 0 := by
    obtain ⟨v, hv⟩ := hs
    have he : 0 < ⟪v.val, z.val⟫ := Set.mem_iInter₂.mp z.property v hv
    intro hz
    simp [hz] at he
  let n : W → S 2 := fun z =>
    ⟨‖z.val‖⁻¹ • z.val, mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (hn z))⟩
  have hc : Continuous n :=
    ((continuous_subtype_val.norm.inv₀ fun z => norm_ne_zero_iff.mpr (hn z)).smul
      continuous_subtype_val).subtype_mk _
  have nv (z : W) : n z ∈ V := by
    refine Set.mem_iInter₂.mpr fun v hv => ?_
    change 0 < ⟪‖z.val‖⁻¹ • z.val, v.val⟫
    rw [real_inner_smul_left, real_inner_comm]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hn z))) (Set.mem_iInter₂.mp z.property v hv)
  let r : C(W, V) := ⟨fun z => ⟨n z, nv z⟩, hc.subtype_mk nv⟩
  have hi : r.comp i = ContinuousMap.id V := by
    refine ContinuousMap.ext fun y => Subtype.ext (Subtype.ext ?_)
    change ‖y.val.val‖⁻¹ • y.val.val = y.val.val
    rw [Rips.unit, inv_one, one_smul]
  have he := (ContinuousMap.Homotopic.refl r).comp
    (homotopic_of_contractibleSpace i (ContinuousMap.const V (i p)))
  rw [hi] at he
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨r (i p), he⟩

private theorem positive_at_vertex {T : Finset E} (hu : ∀ x ∈ T, ‖x‖ = 1)
    (hp : ∀ x ∈ T, ∀ y ∈ T, -1 / 2 < ⟪x, y⟫)
    (hz : (0 : E) ∈ convexHull ℝ (T : Set E)) (hc : T.card = 4) (x : S 2) :
    ∃ v ∈ T, 0 < ⟪x.val, v⟫ := by
  have hi := tetra_independent hu hp hz hc
  have htop := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [hc])
  have hr : Set.range ((↑) : T → E) = (T : Set E) := by ext; simp
  rw [hr] at htop
  have hsp : x.val ∈ Submodule.span ℝ (T : Set E) :=
    affineSpan_subset_span (show x.val ∈ affineSpan ℝ (T : Set E) by rw [htop]; trivial)
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hsp
  obtain ⟨w, hw, -, he⟩ := tetra_weights hu hp hz hc
  by_contra! h
  have hsum : ∑ v ∈ T, w v * ⟪x.val, v⟫ = 0 := by
    simpa [inner_sum, real_inner_smul_right] using congrArg (fun z : E => ⟪x.val, z⟫) he
  have hnp (v) (hv : v ∈ T) : w v * ⟪x.val, v⟫ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hw v hv).le (h v hv)
  have hv (v) (hv : v ∈ T) : ⟪x.val, v⟫ = 0 :=
    (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonpos hnp).mp hsum v hv)).resolve_left
      (hw v hv).ne'
  have : ⟪x.val, x.val⟫ = 0 := by
    nth_rw 2 [← hf]
    rw [inner_sum]
    exact Finset.sum_eq_zero fun v hvt => by rw [real_inner_smul_right, hv _ hvt, mul_zero]
  rw [real_inner_self_eq_norm_sq, Rips.unit] at this
  norm_num at this

/-- On a face of diameter less than `2π/3` spanning the origin, the open hemispheres
centered at its vertices cover the sphere. -/
theorem cap_cover {s : Finset (S 2)} (hne : s.Nonempty)
    (hd : ∀ a ∈ s, ∀ b ∈ s, -1 / 2 < ⟪a.val, b.val⟫) (h : s ∉ hemi) :
    ⋃ v ∈ s, cap v = Set.univ := by
  classical
  let A : Finset E := s.image Subtype.val
  have hu : ∀ x ∈ A, ‖x‖ = 1 := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    exact Rips.unit a
  have hp : ∀ x ∈ A, ∀ y ∈ A, -1 / 2 < ⟪x, y⟫ := by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact hd a ha b hb
  have hz : (0 : E) ∈ convexHull ℝ (A : Set E) := by
    rw [show (A : Set E) = Subtype.val '' (s : Set (S 2)) from Finset.coe_image]
    exact (notMem_hemi hne).mp h
  obtain ⟨T, ht, hc, he⟩ := exists_tetra hu hp hz
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨v, hv, hpos⟩ := positive_at_vertex (fun v hv => hu v (ht hv))
    (fun v hv u hu => hp v (ht hv) u (ht hu)) he hc x
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (ht hv)
  exact Set.mem_iUnion₂.mpr ⟨a, ha, hpos⟩

end GHSpheres.Katz
