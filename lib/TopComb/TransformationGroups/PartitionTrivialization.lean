module

public import TopComb.TransformationGroups.StructureBundle

/-!
# Trivializations over disjoint open covers

A bundle over a partition into open chart domains admits a global trivialization
which agrees with each chart. This is the gluing assertion of Kushkuley and Balanov,
*Geometric Methods in Degree Theory for Equivariant Maps*, Lemma 1.2 (p. 15).
-/

@[expose] public section

open Set

namespace TopComb.BundleChart

variable {F X B ι : Type*} [TopologicalSpace F] [TopologicalSpace X] [TopologicalSpace B]
  {p : X → B}

/-- Glue the given charts over a partition of the base. The agreement clause allows
additional properties of the charts, such as equivariance, to pass to the result. -/
theorem exists_homeomorph_of_partition (hp : Continuous p) (e : ι → BundleChart F p)
    (hcover : ⋃ i, (e i).base = univ)
    (hdis : Pairwise fun i j => Disjoint (e i).base (e j).base) :
    ∃ φ : F × B ≃ₜ X, (∀ z, p (φ z) = z.2) ∧
      ∀ i (f : F) (b : (e i).base), φ (f, b.val) = e i (f, b) := by
  have h (b : B) : ∃ i, b ∈ (e i).base := mem_iUnion.mp (hcover.symm ▸ mem_univ b)
  choose index hindex using h
  have hi {b : B} {i : ι} (hb : b ∈ (e i).base) : index b = i := by
    by_contra hne
    exact disjoint_left.mp (hdis hne) (hindex b) hb
  let φ : F × B → X := fun z => e (index z.2) (z.1, ⟨z.2, hindex z.2⟩)
  let ψ : X → F × B := fun x => ((e (index (p x))).inv x (hindex (p x)) |>.1, p x)
  have hφ (z : F × B) (i : ι) (hz : z.2 ∈ (e i).base) :
      φ z = e i (z.1, ⟨z.2, hz⟩) := by
    obtain rfl := hi hz
    rfl
  have hψ (x : X) (i : ι) (hx : p x ∈ (e i).base) :
      ψ x = (((e i).inv x hx).1, p x) := by
    obtain rfl := hi hx
    rfl
  have hproj (z : F × B) : p (φ z) = z.2 := (e _).proj_apply _
  have hleft : Function.LeftInverse ψ φ := by
    intro z
    have hm : p (φ z) ∈ (e (index z.2)).base := (hproj z).symm ▸ hindex z.2
    rw [hψ _ _ hm]
    apply Prod.ext
    · have hv := congrArg Prod.fst ((e (index z.2)).inv_apply (z.1, ⟨z.2, hindex z.2⟩) hm)
      exact hv
    · exact hproj z
  have hright : Function.RightInverse ψ φ := by
    intro x
    let i := index (p x)
    have hx : p x ∈ (e i).base := hindex _
    rw [hψ x i hx, hφ _ i hx]
    have he : (⟨p x, hx⟩ : (e i).base) = ((e i).inv x hx).2 :=
      Subtype.ext ((e i).coe_inv_snd x hx).symm
    exact (congrArg (fun b => e i (((e i).inv x hx).1, b)) he).trans ((e i).apply_inv x hx)
  have hcφ : Continuous φ := by
    refine continuous_of_forall_isOpen fun z => ?_
    let i := index z.2
    let U : Set (F × B) := Prod.snd ⁻¹' (e i).base
    refine ⟨U, (e i).isOpen_base.preimage continuous_snd, hindex _, ?_⟩
    have hc : Continuous fun w : U => (w.val.1, (⟨w.val.2, w.property⟩ : (e i).base)) :=
      continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)
    exact ((e i).continuous_apply.comp hc).congr fun w => (hφ w i w.property).symm
  have hcψ : Continuous ψ := by
    refine continuous_of_forall_isOpen fun x => ?_
    let i := index (p x)
    refine ⟨p ⁻¹' (e i).base, (e i).isOpen_base.preimage hp, hindex _, ?_⟩
    exact ((e i).continuous_inv.fst.prodMk (hp.comp continuous_subtype_val)).congr fun y =>
      (hψ y i y.property).symm
  exact ⟨⟨⟨φ, ψ, hleft, hright⟩, hcφ, hcψ⟩, hproj, fun i f b => hφ (f, b) i b.property⟩

end TopComb.BundleChart
