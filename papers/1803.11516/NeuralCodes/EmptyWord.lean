module

public import NeuralCodes.Connected

/-!
# Remark 2.5. The empty codeword

Changing the presence of the empty codeword leaves convexity, the good-cover property and
connectedness unchanged. For convex and connected codes take the product of each receptive
field with an open ray. The stimulus space can then be the union of the fields or the ambient
Euclidean space according as the empty word is absent or present. For good covers the claim
follows from the description by mandatory faces.
-/

@[expose] public section

open Set

namespace NeuralCodes

variable {n d : ℕ} {C D : Code n}

private theorem mem_iff_of_erase_eq (h : C.erase ∅ = D.erase ∅)
    {σ : Finset (Fin n)} (hσ : σ.Nonempty) : σ ∈ C ↔ σ ∈ D := by
  have hmem : σ ∈ C.erase ∅ ↔ σ ∈ D.erase ∅ := by rw [h]
  rw [Finset.mem_erase, Finset.mem_erase] at hmem
  exact ⟨fun hc => (hmem.mp ⟨hσ.ne_empty, hc⟩).2, fun hd => (hmem.mpr ⟨hσ.ne_empty, hd⟩).2⟩

/-- Codes with the same nonempty words generate the same complex. -/
theorem Code.complex_eq_of_erase_eq (h : C.erase ∅ = D.erase ∅) :
    C.complex = D.complex := by
  refine SetLike.ext fun σ => ?_
  rw [Code.mem_complex, Code.mem_complex]
  exact and_congr_right fun hσ => exists_congr fun c => and_congr_left fun hsub =>
    mem_iff_of_erase_eq h (hσ.mono hsub)

/-- Local goodness depends only on the nonempty codewords. -/
theorem Code.locallyGood_iff_of_erase_eq (h : C.erase ∅ = D.erase ∅) :
    C.LocallyGood ↔ D.LocallyGood := by
  rw [proposition_2_18, proposition_2_18, ContainsMandatory, ContainsMandatory,
    complex_eq_of_erase_eq h]
  exact forall_congr' fun σ => forall_congr' fun hσ =>
    mem_iff_of_erase_eq h (Code.mem_complex.mp hσ.1).1

/-- Local greatness depends only on the nonempty codewords. -/
theorem Code.locallyGreat_iff_of_erase_eq (h : C.erase ∅ = D.erase ∅) :
    C.LocallyGreat ↔ D.LocallyGreat := by
  rw [LocallyGreat, LocallyGreat, complex_eq_of_erase_eq h]
  exact forall_congr' fun σ => forall_congr' fun hσ => imp_congr_left
    (not_congr (mem_iff_of_erase_eq h (Code.mem_complex.mp hσ).1))

namespace Realization

private def ray : Set (E 1) := {y | 0 < y 0}

private theorem ray_open : IsOpen ray :=
  isOpen_lt continuous_const (by fun_prop)

private theorem ray_convex : Convex ℝ ray :=
  convex_halfSpace_gt (f := fun y : E 1 => y 0) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0

private noncomputable abbrev split (d : ℕ) : E (d + 1) ≃L[ℝ] E d × E 1 :=
  EuclideanSpace.finAddEquivProd

private noncomputable def cylinder (U : Set (E d)) : Set (E (d + 1)) :=
  split d ⁻¹' (U ×ˢ ray)

private theorem cylinder_open {U : Set (E d)} (h : IsOpen U) : IsOpen (cylinder U) :=
  (h.prod ray_open).preimage (split d).continuous

private theorem cylinder_convex {U : Set (E d)} (h : Convex ℝ U) : Convex ℝ (cylinder U) :=
  (h.prod ray_convex).linear_preimage (split d).toLinearMap

private theorem cylinder_preconnected {U : Set (E d)} (h : IsPreconnected U) :
    IsPreconnected (cylinder U) := by
  have he : cylinder U = (split d).symm '' (U ×ˢ ray) := by
    ext x
    simp only [cylinder, mem_preimage, mem_image]
    exact ⟨fun hx => ⟨_, hx, (split d).symm_apply_apply x⟩, by
      rintro ⟨p, hp, rfl⟩
      rwa [(split d).apply_symm_apply]⟩
  rw [he]
  exact (h.prod ray_convex.isPreconnected).image _ (split d).symm.continuous.continuousOn

/-- Taking products with a ray leaves the positive part of the code unchanged and makes the
origin available to realize the empty word. -/
private noncomputable def withRay (R : Realization C d) (h : C.erase ∅ = D.erase ∅) :
    Realization D (d + 1) where
  X := {x | (∃ i, x ∈ cylinder (R.U i)) ∨ ∅ ∈ D}
  U i := cylinder (R.U i)
  subset i _ hx := Or.inl ⟨i, hx⟩
  code σ := by
    constructor
    · intro hσ
      rcases σ.eq_empty_or_nonempty with rfl | hn
      · refine ⟨0, Or.inr hσ, ?_⟩
        ext i
        simp [cylinder, ray]
      · obtain ⟨x, -, hx⟩ := (R.code σ).mp ((mem_iff_of_erase_eq h hn).mpr hσ)
        let y : E 1 := EuclideanSpace.single 0 1
        have hy : y ∈ ray := by simp [ray, y]
        let z := (split d).symm (x, y)
        have hz : {i | z ∈ cylinder (R.U i)} = (σ : Set (Fin n)) := by
          rw [← hx]
          ext i
          simp [z, cylinder, hy]
        obtain ⟨i, hi⟩ := hn
        refine ⟨z, Or.inl ⟨i, ?_⟩, hz⟩
        exact show i ∈ {i | z ∈ cylinder (R.U i)} from hz.symm ▸ (Finset.mem_coe.mpr hi)
    · rintro ⟨z, hz, he⟩
      rcases σ.eq_empty_or_nonempty with rfl | hn
      · rcases hz with ⟨i, hi⟩ | hD
        · have : i ∈ (↑(∅ : Finset (Fin n)) : Set (Fin n)) := he ▸
            (show i ∈ {i | z ∈ cylinder (R.U i)} from hi)
          exact absurd this (by simp)
        · exact hD
      · apply (mem_iff_of_erase_eq h hn).mp
        obtain ⟨i, hi⟩ := hn
        have hzi : z ∈ cylinder (R.U i) := by
          change i ∈ {i | z ∈ cylinder (R.U i)}
          rwa [he, Finset.mem_coe]
        obtain ⟨hx, hy⟩ := hzi
        refine (R.code σ).mpr ⟨_, R.subset i hx, ?_⟩
        rw [← he]
        ext j
        exact (and_iff_left hy).symm

end Realization

private theorem convex_of_erase_eq (h : C.erase ∅ = D.erase ∅) (hc : C.IsConvex) :
    D.IsConvex := by
  obtain ⟨d, R, hR⟩ := hc
  exact ⟨d + 1, R.withRay h, fun i =>
    ⟨Realization.cylinder_open (hR i).1, Realization.cylinder_convex (hR i).2⟩⟩

private theorem connected_of_erase_eq (h : C.erase ∅ = D.erase ∅) (hc : C.IsConnected) :
    D.IsConnected := by
  obtain ⟨d, R, hR⟩ := hc
  exact ⟨d + 1, R.withRay h, fun i =>
    ⟨Realization.cylinder_open (hR i).1, Realization.cylinder_preconnected (hR i).2⟩⟩

/-- Adding or removing the empty word preserves convexity, the good-cover
property and connectedness. -/
theorem properties_of_erase_eq (h : C.erase ∅ = D.erase ∅) :
    (C.IsConvex ↔ D.IsConvex) ∧ (C.IsGoodCover ↔ D.IsGoodCover) ∧
      (C.IsConnected ↔ D.IsConnected) :=
  ⟨⟨convex_of_erase_eq h, convex_of_erase_eq h.symm⟩,
    theorem_3_13.symm.trans ((Code.locallyGood_iff_of_erase_eq h).trans theorem_3_13),
    ⟨connected_of_erase_eq h, connected_of_erase_eq h.symm⟩⟩

/-- **Remark 2.5.** Inserting the empty word preserves and reflects convexity and
the good-cover property. -/
theorem remark_2_5 (C : Code n) :
    (C.IsConvex ↔ (insert ∅ C : Code n).IsConvex) ∧
    (C.IsGoodCover ↔ (insert ∅ C : Code n).IsGoodCover) := by
  have h := properties_of_erase_eq (C := C) (D := insert ∅ C) (by simp)
  exact ⟨h.1, h.2.1⟩

end NeuralCodes
