module

public import TopComb.TransformationGroups.SphereInvolutions.Slab
public import TopComb.TransformationGroups.InvolutionCylinder

/-!
# The fixed set of a cylinder is connected

* `TopComb.SphereInvolution.isPreconnected_fixed_of_ends`: the fixed set of a smooth involution of
  `Sⁿ × [0, 1]` with ends `A` and `B` is connected;
* `TopComb.SphereInvolution.Cylinder.isPreconnected_fixed`: the same for the involutions of `Sⁿ × ℝ`
  with product ends.

The proof is Bredon, *Introduction to Compact Transformation Groups*, Lemma VI.8.1 (p. 338).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb.SphereInvolution

variable {n k : ℕ} {A B : SphereInvolution n k}

/-- **The fixed set of an involution of `Sⁿ × [0, 1]` with ends `A` and `B` is connected.** -/
theorem isPreconnected_fixed_of_ends (hk0 : k ≠ 0) (hk : k < n)
    {J : USph n × Icc (0 : ℝ) 1 → USph n × Icc (0 : ℝ) 1} (hJ : ContMDiff (modelC n) (modelC n) ∞ J)
    (hi : Function.Involutive J) (h₀ : ∀ x, J (x, 0) = (A x, 0))
    (h₁ : ∀ x, J (x, 1) = (B x, 1)) : IsPreconnected {z | J z = z} := by
  obtain ⟨x, hx⟩ := A.exists_apply_eq
  have hF : CompactSpace {z | J z = z} := isCompact_iff_compactSpace.1
    (isClosed_eq hJ.continuous continuous_id).isCompact
  rcases involution_sphere_cylinder (hJ.of_le (by simp)) hi (fun x => by rw [h₀])
    (fun x => by rw [h₁]) with h | ⟨-, -, -, h, -⟩
  · exact h.elim ⟨(x, 0), (h₀ x).trans (by rw [hx])⟩
  have hcl : IsClosed {z : {z | J z = z} | z.1.2 = 0} :=
    isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  let e : {x | A x = x} ≃ₜ {z : {z | J z = z} | z.1.2 = 0} :=
    { toFun := fun x => ⟨⟨(x.1, 0), (h₀ _).trans (congrArg (·, 0) x.2)⟩, rfl⟩
      invFun := fun z => ⟨z.1.1.1, by
        have h2 : z.1.1 = (z.1.1.1, 0) := Prod.ext rfl z.2
        have h3 := z.1.2
        rw [mem_ofPred_eq, h2, h₀] at h3
        exact congrArg Prod.fst h3⟩
      left_inv := fun _ => rfl
      right_inv := fun z => Subtype.ext (Subtype.ext (Prod.ext rfl z.2.symm))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h2 := (A.isModCohomologySphere_fixed hk).of_homeomorph e
  have h3 : Cech.IsModCohomologySphere 2 {z | J z = z} k := fun i => (h2 i).symm ▸
    congrArg Cardinal.toENat (LinearEquiv.ofBijective _
      (Cech.bijective_cohomologyRestriction_of_subsingleton _ hcl h i)).rank_eq
  exact isPreconnected_iff_preconnectedSpace.2 (h3.preconnectedSpace hk0)

/-- **The fixed set of a cylinder is connected.** -/
theorem Cylinder.isPreconnected_fixed (hk0 : k ≠ 0) (hk : k < n) (K : Cylinder A B) :
    IsPreconnected {z | K z = z} := by
  obtain ⟨a, c, J, hc, ha, hb, hJs, hi, hJK, hJ₀, hJ₁⟩ := K.exists_slab
  obtain ⟨x, hx⟩ := A.exists_apply_eq
  obtain ⟨y, hy⟩ := B.exists_apply_eq
  have h := (isPreconnected_fixed_of_ends hk0 hk hJs hi hJ₀ hJ₁).image (cylSlab a c)
    contMDiff_slab.continuous.continuousOn
  have hA := (A.isPreconnected_fixed hk0 hk).prod (isPreconnected_Iic (a := a))
  have hB := (B.isPreconnected_fixed hk0 hk).prod (isPreconnected_Ici (a := a + c))
  have h1 := hA.union (x, a) (mk_mem_prod hx self_mem_Iic)
    (⟨(x, 0), (hJ₀ x).trans (by rw [hx]), slab_zero x⟩ : (x, a) ∈ cylSlab a c '' _) h
  have h2 := h1.union (y, a + c) (Or.inr (⟨(y, 1), (hJ₁ y).trans (by rw [hy]), slab_one y⟩ :
    (y, a + c) ∈ cylSlab a c '' _)) (mk_mem_prod hy self_mem_Ici) hB
  convert h2 using 1
  ext ⟨z, s⟩
  refine ⟨fun hz => ?_, ?_⟩
  · rcases le_total s a with hs | hs
    · exact Or.inl (Or.inl ⟨congrArg Prod.fst ((K.eq_lo z s (hs.trans ha.le)).symm.trans hz), hs⟩)
    rcases le_total (a + c) s with hs' | hs'
    · exact Or.inr ⟨congrArg Prod.fst ((K.eq_hi z s (hb.le.trans hs')).symm.trans hz), hs'⟩
    have h3 : cylSlab a c (z, ⟨(s - a) / c, div_nonneg (sub_nonneg.2 hs) hc.le,
        (div_le_one hc).2 (sub_le_iff_le_add'.2 hs')⟩) = (z, s) := Prod.ext rfl (by
      change a + c * ((s - a) / c) = s
      rw [mul_div_cancel₀ _ hc.ne', add_sub_cancel])
    refine Or.inl (Or.inr ⟨_, injective_slab hc (a := a) ?_, h3⟩)
    rw [hJK, h3]
    exact hz
  · rintro ((⟨h3, h4⟩ | ⟨w, hw, h3⟩) | ⟨h3, h4⟩)
    · exact (K.eq_lo z s (le_trans h4 ha.le)).trans (congrArg (·, s) h3)
    · rw [← h3]
      exact (hJK w).symm.trans (congrArg _ hw)
    · exact (K.eq_hi z s (hb.le.trans h4)).trans (congrArg (·, s) h3)

end TopComb.SphereInvolution
