module

public import TopComb.Cohomology.Grassmann.BundleInjectiveProduct

@[expose] public section

/-!
# Induction over a finite cover by projective bundle charts

A property that holds on a product chart and glues across two open sets holds
globally on a compact base. The classes in the charts need only restrict to the
antipodal class on the individual fibres.
-/

noncomputable section
open Set
open TopComb.Height TopComb.Examples
open TopComb.Postnikov (pull pull_comp)

namespace TopComb.Geometry.Bundle

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

/-- A projective product chart respecting the base projection and fibre classes. -/
def Local (f : C(E,B)) (d : ℕ) (w : H E 1) : Prop :=
  ∃ e : (B × RP d) ≃ₜ E, (∀ z, f (e z) = z.1) ∧
    ∀ x : B, pull (⟨fun y : RP d => e (x,y), by fun_prop⟩ : C(RP d,E))
      R 1 w = antipodalClass d

private def Chart (f : C(E,B)) (d : ℕ) (w : H E 1) (U : Set B) : Prop :=
  ∃ e : (↥U × RP d) ≃ₜ ↥(f ⁻¹' U), (∀ z, f (e z).val = z.1.val) ∧
    ∀ x : U, pull (⟨fun y : RP d => (e (x,y)).val, by fun_prop⟩ : C(RP d,E))
      R 1 w = antipodalClass d

private theorem Chart.local_of_subset {f : C(E,B)} {d : ℕ} {w : H E 1} {U V : Set B}
    (h : Chart f d w U) (hVU : V ⊆ U) :
    Local (f.restrictPreimage V) d (pull (ContinuousMap.subtypeVal (f ⁻¹' V)) R 1 w) := by
  obtain ⟨e, he, hw⟩ := h
  let i : C(V,U) := ContinuousMap.inclusion hVU
  let j : C(f ⁻¹' V, f ⁻¹' U) := ContinuousMap.inclusion (preimage_mono hVU)
  let a : (↥V × RP d) ≃ₜ ↥(f ⁻¹' V) :=
    { toFun := fun z => ⟨(e (i z.1, z.2)).val, by
        change f _ ∈ V
        rw [he]
        exact z.1.property⟩
      invFun := fun z => (f.restrictPreimage V z, (e.symm (j z)).2)
      left_inv := by
        intro z
        apply Prod.ext
        · exact Subtype.ext (he (i z.1, z.2))
        · exact congrArg (@Prod.snd ↥U (RP d)) (e.symm_apply_apply (i z.1, z.2))
      right_inv := by
        intro z
        have hf : i (f.restrictPreimage V z) = (e.symm (j z)).1 := by
          apply Subtype.ext
          rw [← he, e.apply_symm_apply]
          rfl
        apply Subtype.ext
        change (e (i (f.restrictPreimage V z), (e.symm (j z)).2)).val = z.val
        rw [hf, Prod.mk.eta, e.apply_symm_apply]
        rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨a, fun z => Subtype.ext (he (i z.1, z.2)), fun x => ?_⟩
  rw [← pull_comp]
  exact hw (i x)

private theorem Chart.restrict {f : C(E,B)} {d : ℕ} {w : H E 1} {U : Set B}
    (h : Chart f d w U) (V : Set B) :
    Chart (f.restrictPreimage V) d (pull (ContinuousMap.subtypeVal (f ⁻¹' V)) R 1 w)
      (Subtype.val ⁻¹' U) := by
  obtain ⟨e, he, hw⟩ := h
  let T : Set V := Subtype.val ⁻¹' U
  let A := (f.restrictPreimage V) ⁻¹' T
  let i : C(T, U) := ⟨fun x => ⟨x.1.1, x.2⟩, by fun_prop⟩
  let j : C(A, f ⁻¹' U) := ⟨fun x => ⟨x.1.1, x.2⟩, by fun_prop⟩
  let a : (↥T × RP d) ≃ₜ ↥A :=
    { toFun := fun z => ⟨⟨(e (i z.1, z.2)).val, by
        change f _ ∈ V
        rw [he]
        exact z.1.1.property⟩, (e (i z.1, z.2)).property⟩
      invFun := fun z => (⟨f.restrictPreimage V z.1, z.2⟩, (e.symm (j z)).2)
      left_inv := by
        intro z
        apply Prod.ext
        · exact Subtype.ext (Subtype.ext (he (i z.1, z.2)))
        · exact congrArg (@Prod.snd ↥U (RP d)) (e.symm_apply_apply (i z.1, z.2))
      right_inv := by
        intro z
        have hf : i ⟨f.restrictPreimage V z.1, z.2⟩ = (e.symm (j z)).1 := by
          apply Subtype.ext
          rw [← he, e.apply_symm_apply]
          rfl
        apply Subtype.ext
        apply Subtype.ext
        change (e (i ⟨f.restrictPreimage V z.1, z.2⟩, (e.symm (j z)).2)).val = z.val.val
        rw [hf, Prod.mk.eta, e.apply_symm_apply]
        rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨a, fun z => Subtype.ext (he (i z.1, z.2)), fun x => ?_⟩
  rw [← pull_comp]
  exact hw (i x)

variable (P : ∀ {E B : Type} [TopologicalSpace E] [TopologicalSpace B], C(E,B) → ℕ → H E 1 → Prop)
  (local_case : ∀ {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (f : C(E,B)) (d) (w), Local f d w → P f d w)
  (step : ∀ {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (f : C(E,B)) (d) (w) (U V : Set B), IsOpen U → IsOpen V → U ∪ V = univ →
      P (f.restrictPreimage U) d (pull (ContinuousMap.subtypeVal (f ⁻¹' U)) R 1 w) →
      P (f.restrictPreimage V) d (pull (ContinuousMap.subtypeVal (f ⁻¹' V)) R 1 w) →
      P (f.restrictPreimage (U ∩ V)) d
        (pull (ContinuousMap.subtypeVal (f ⁻¹' (U ∩ V))) R 1 w) →
      P f d w)

include local_case step in
private theorem finite_cover {ι : Type} (s : Finset ι)
    {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (f : C(E,B)) (d : ℕ) (w : H E 1) (U : ι → Set B)
    (ho : ∀ i, IsOpen (U i)) (h : ∀ i, Chart f d w (U i))
    (hc : univ ⊆ ⋃ i ∈ s, U i) : P f d w := by
  classical
  induction s using Finset.induction_on generalizing E B with
  | empty =>
    have : IsEmpty B := ⟨fun x => by simpa using hc (mem_univ x)⟩
    have : IsEmpty E := ⟨fun x => isEmptyElim (f x)⟩
    exact local_case f d w ⟨Homeomorph.empty, fun z => isEmptyElim z.1, fun x => isEmptyElim x⟩
  | @insert i s _ ih =>
    let V := ⋃ j ∈ s, U j
    have hV : IsOpen V := isOpen_iUnion fun j => isOpen_iUnion fun _ => ho j
    rw [Finset.set_biUnion_insert] at hc
    refine step f d w V (U i) hV (ho i) (by rw [union_comm]; exact eq_univ_of_univ_subset hc)
      ?_ (local_case _ _ _ ((h i).local_of_subset Subset.rfl))
      (local_case _ _ _ ((h i).local_of_subset inter_subset_right))
    refine ih _ _ (fun j => Subtype.val ⁻¹' U j)
      (fun j => (ho j).preimage continuous_subtype_val) (fun j => (h j).restrict V) ?_
    intro x _
    simpa only [← preimage_iUnion] using (show x ∈ Subtype.val ⁻¹' V from x.property)

include local_case step in
/-- Induction on a finite projective-bundle cover of a compact base. -/
theorem cover_induction {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [CompactSpace B]
    (f : C(E,B)) (d : ℕ) (w : H E 1)
    (h : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ e : (↥U × RP d) ≃ₜ ↥(f ⁻¹' U), (∀ z, f (e z).val = z.1.val) ∧
        ∀ x : U, pull (⟨fun y : RP d => (e (x,y)).val, by fun_prop⟩ : C(RP d,E))
          R 1 w = antipodalClass d) : P f d w := by
  choose U ho hb he using h
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x, hb x⟩)
  exact finite_cover P local_case step s f d w U ho he hs

end TopComb.Geometry.Bundle
