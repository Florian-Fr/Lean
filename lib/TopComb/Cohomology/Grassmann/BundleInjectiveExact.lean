module

public import TopComb.Cohomology.Grassmann.BundleInjectiveMV

@[expose] public section

/-!
# Elementwise Mayer–Vietoris exactness

This restates TauCeti's exactness lemmas in terms of restriction of classes
and the connecting map. All coefficients are in the field with two elements.
-/

noncomputable section
open CategoryTheory Limits Set
open TopComb.Height
open TopComb.Postnikov (pull)
namespace TopComb.Geometry.Bundle

variable {X : Type} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U)
  (hV : IsOpen V) (hc : U ∪ V = univ)

private abbrev toPair (U V : Set X) (n : ℕ) : H X n ⟶ H U n ⊞ H V n :=
  TopCat.singularCohomologyMayerVietorisToBiprod R F R (X := TopCat.of X) U V n

private abbrev fromPair (U V : Set X) (n : ℕ) : H U n ⊞ H V n ⟶ H ↥(U ∩ V) n :=
  TopCat.singularCohomologyMayerVietorisFromBiprod R F R (X := TopCat.of X) U V n

private abbrev pair {n : ℕ} (a : H U n) (b : H V n) :=
  (biprod.inl : H U n ⟶ H U n ⊞ H V n) a + (biprod.inr : H V n ⟶ H U n ⊞ H V n) b

private theorem fromPair_pair {n : ℕ} (a : H U n) (b : H V n) :
    fromPair U V n (pair a b) =
      pull (ContinuousMap.inclusion inter_subset_left) R n a -
        pull (ContinuousMap.inclusion inter_subset_right) R n b := by
  unfold pair
  rw [map_add, sub_eq_add_neg]
  exact congrArg₂ (· + ·)
    (ConcreteCategory.congr_hom (TopCat.inl_singularCohomologyMayerVietorisFromBiprod
      R F R (X := TopCat.of X) U V n) a)
    (ConcreteCategory.congr_hom (TopCat.inr_singularCohomologyMayerVietorisFromBiprod
      R F R (X := TopCat.of X) U V n) b)

private theorem toPair_eq {n : ℕ} (x : H X n) (a : H U n) (b : H V n) :
    toPair U V n x = pair a b ↔
      pull (ContinuousMap.subtypeVal U) R n x = a ∧
      pull (ContinuousMap.subtypeVal V) R n x = b := by
  have h₁ : (biprod.fst : H U n ⊞ H V n ⟶ H U n) (toPair U V n x) =
      pull (ContinuousMap.subtypeVal U) R n x :=
    ConcreteCategory.congr_hom
      (TopCat.singularCohomologyMayerVietorisToBiprod_fst R F R (X := TopCat.of X) U V n) x
  have h₂ : (biprod.snd : H U n ⊞ H V n ⟶ H V n) (toPair U V n x) =
      pull (ContinuousMap.subtypeVal V) R n x :=
    ConcreteCategory.congr_hom
      (TopCat.singularCohomologyMayerVietorisToBiprod_snd R F R (X := TopCat.of X) U V n) x
  rw [← h₁, ← h₂]
  constructor
  · intro h
    rw [h]
    simp [pair]
  · rintro ⟨rfl, rfl⟩
    exact (ModuleCat.biprod_inl_fst_add_inr_snd_apply _).symm

private theorem toPair_zero {n : ℕ} (x : H X n)
    (ha : pull (ContinuousMap.subtypeVal U) R n x = 0)
    (hb : pull (ContinuousMap.subtypeVal V) R n x = 0) : toPair U V n x = 0 := by
  rw [(toPair_eq x (0 : H U n) (0 : H V n)).mpr ⟨ha, hb⟩]
  simp [pair]

include hU hV hc in
theorem extend {n : ℕ} (a : H U n) (b : H V n)
    (hab : pull (ContinuousMap.inclusion inter_subset_left) R n a =
      pull (ContinuousMap.inclusion inter_subset_right) R n b) :
    ∃ x : H X n, pull (ContinuousMap.subtypeVal U) R n x = a ∧
      pull (ContinuousMap.subtypeVal V) R n x = b := by
  obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (TopCat.singularCohomologyMayerVietoris_exact₂ R F R (X := TopCat.of X) hU hV hc n)
    (pair a b) ((fromPair_pair a b).trans (sub_eq_zero.mpr hab))
  exact ⟨x, (toPair_eq x a b).mp hx⟩

theorem of_delta_zero {n : ℕ} (x : H ↥(U ∩ V) n) (hx : delta hU hV hc n x = 0) :
    ∃ a : H U n, ∃ b : H V n, pull (ContinuousMap.inclusion inter_subset_left) R n a -
      pull (ContinuousMap.inclusion inter_subset_right) R n b = x := by
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (TopCat.singularCohomologyMayerVietoris_exact₃ R F R (X := TopCat.of X) hU hV hc n
      (n+1) rfl) x hx
  change ↑(H U n ⊞ H V n) at z
  refine ⟨(biprod.fst : H U n ⊞ H V n ⟶ H U n) z, (biprod.snd : H U n ⊞ H V n ⟶ H V n) z, ?_⟩
  rw [← fromPair_pair, pair, ModuleCat.biprod_inl_fst_add_inr_snd_apply]
  exact hz

theorem delta_sub {n : ℕ} (a : H U n) (b : H V n) :
    delta hU hV hc n (pull (ContinuousMap.inclusion inter_subset_left) R n a -
      pull (ContinuousMap.inclusion inter_subset_right) R n b) = 0 := by
  rw [← fromPair_pair]
  exact ConcreteCategory.congr_hom
    (TopCat.singularCohomologyMayerVietorisFromBiprod_δ R F R (X := TopCat.of X)
      hU hV hc n (n+1) rfl) (pair a b)

theorem exists_delta {n : ℕ} (x : H X (n+1))
    (ha : pull (ContinuousMap.subtypeVal U) R (n+1) x = 0)
    (hb : pull (ContinuousMap.subtypeVal V) R (n+1) x = 0) :
    ∃ a, delta hU hV hc n a = x :=
  (ShortComplex.moduleCat_exact_iff _).mp
    (TopCat.singularCohomologyMayerVietoris_exact₁ R F R (X := TopCat.of X) hU hV hc n
      (n+1) rfl) x (toPair_zero x ha hb)

include hU hV hc in
theorem zero_of_restrict_zero (x : H X 0)
    (ha : pull (ContinuousMap.subtypeVal U) R 0 x = 0)
    (hb : pull (ContinuousMap.subtypeVal V) R 0 x = 0) : x = 0 :=
  (ModuleCat.mono_iff_injective _).mp
    (TopCat.mono_singularCohomologyMayerVietorisToBiprod_zero R F R
      (X := TopCat.of X) hU hV hc) ((toPair_zero x ha hb).trans (map_zero _).symm)

end TopComb.Geometry.Bundle
