import RandomThresholds.LMLeadingMomentBound
import RandomThresholds.OrdinaryFormalSingularity
import RandomThresholds.PlanarEnumerationLMRoleUnique
import RandomThresholds.PlanarEnumerationLMRoleSound

open Finset
open scoped Classical BigOperators
noncomputable section
namespace RandomThresholds.LMFiniteCatalogue
open LMActualPaths LMLeadingPatternShape LMWitnessCounting PlanarEnumeration OrdinaryFormalSingularity

abbrev Catalogue (L : ℕ) := Σ k : Fin L, LMType k.val
noncomputable local instance (k : ℕ) : Fintype (LMType k) := Fintype.ofFinite _
def size {L : ℕ} (t : Catalogue L) : ℕ := t.1.val
def template {L : ℕ} (t : Catalogue L) : Template (size t) :=
  lmActualTemplate t.2

theorem canonical (L : ℕ) : CanonicalTypes (size (L:=L)) template := by
  intro t u V _ _ f g hp hs hT
  obtain ⟨i,t⟩ := t
  obtain ⟨j,u⟩ := u
  have hi := congrArg Finset.card hT
  have hf : Function.Injective (fun a : Finset (Role (size (⟨i,t⟩ : Catalogue L))) => a.map f) :=
    Finset.map_injective f
  have hg : Function.Injective (fun a : Finset (Role (size (⟨j,u⟩ : Catalogue L))) => a.map g) :=
    Finset.map_injective g
  rw [card_image_of_injective _ hf,card_image_of_injective _ hg,test_card_template,test_card_template] at hi
  have hij : i=j := Fin.ext (by simpa [size] using hi)
  subst j
  have h := lmTemplate_embed_unique t u f g hp hs hT
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨rfl,fun z => rfl⟩

theorem finite_mass_gt (R : ℝ) {y : ℝ} (hy : 27/256<y) :
    ∃ L : ℕ,R<∑ d ∈ range L, ordinaryCoeff d*y^d := by
  by_contra h
  push Not at h
  have hy0 : 0<y := by linarith
  have hs := summable_of_sum_range_le (fun d => mul_nonneg (ordinary_coeff_nonneg d) (pow_nonneg hy0.le d)) h
  exact ordinary_not_summable hy hs

theorem intensity_gt_one {s y : ℝ} (hs : 0<s) (hy : 27/256<y) :
    ∃ L : ℕ, 1<lambda (size (L:=L)) s y := by
  obtain ⟨L,hL⟩ := finite_mass_gt s⁻¹ hy
  refine ⟨L,?_⟩
  unfold lambda
  rw [Fintype.sum_sigma]
  simp only [size,Finset.sum_const,nsmul_eq_mul,card_univ]
  have hc (i : Fin L) : (Fintype.card (LMType i.val):ℝ)=ordinaryCoeff i.val := by
    rw [← Nat.card_eq_fintype_card]
    change (Nat.card (LMType i.val):ℝ)=(brownCoeff 0 i.val:ℝ)
    exact_mod_cast lmType_count i.val
  simp_rw [hc, mul_left_comm _ s]
  rw [←mul_sum]
  change 1<s*(∑ i : Fin L,(fun d : ℕ => ordinaryCoeff d*y^d) i.val)
  rw [Fin.sum_univ_eq_sum_range (fun d : ℕ => ordinaryCoeff d*y^d)]
  have hh := mul_lt_mul_of_pos_left hL hs
  rwa [mul_inv_cancel₀ hs.ne'] at hh

end RandomThresholds.LMFiniteCatalogue
