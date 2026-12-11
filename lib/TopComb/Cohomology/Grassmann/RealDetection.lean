module

public import TopComb.Cohomology.Grassmann.Height
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TopComb.Cohomology.Grassmann.Defs
public import TopComb.Cohomology.Grassmann.Duality
public import TopComb.Cohomology.Grassmann.Orientation
public import TopComb.Cohomology.ModTwo.Basic
public import TopComb.Cohomology.ModTwo.CupPowers
public import TopComb.Cohomology.Projective.Detection
public import TopComb.Cohomology.Singular
public import TopComb.Index.Antipodal
public import TopComb.Index.Sphere

public section

/-!
# Projective test families in real Grassmannians

A projective test family in every nontrivial real Grassmannian detects all
of the mod-two homology of the projective space.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/RealGrassmannDetection.lean`.
-/

noncomputable section
namespace TopComb.Geometry

open CategoryTheory AlgebraicTopology TauCeti Postnikov Examples Height.DoubleCover

private theorem real_corank_test (k n : ℕ) (hk : 0 < k) (hn : k < n) :
    ∃ (g : C(RP (n-k), RGr k n)) (w : Height.H (RGr k n) 1),
      pull g Height.R 1 w = antipodalClass (n-k) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let d := n-(a+1)
  let r : ℕ+ := ⟨a+1,hk⟩
  let := grassmannOrientationSigns r n
  have hc : CoindexGE (VectorBundleOrientationCover.deck : finiteOrientedGrassmannian r n ≃ₜ _) d :=
    (congrArg (fun m => CoindexGE (VectorBundleOrientationCover.deck : finiteOrientedGrassmannian r m ≃ₜ _) d)
      (show n = a+(d+1) by dsimp [d]; omega).symm).mp (grassmann_orientation_coindex a d)
  let hp := grassmann_orientation_principal r n
  obtain ⟨f,g,comm,odd⟩ := projective_test_map hp hc
  exact ⟨g, w₁ hp, w₁_natural (antipodal_principal d) hp f g comm (fun x => by simpa using odd x)⟩

private theorem real_max_test (k n : ℕ) (hk : 0 < k) (hn : k < n) :
    ∃ (g : C(RP (max k (n-k)), RGr k n)) (w : Height.H (RGr k n) 1),
      pull g Height.R 1 w = antipodalClass (max k (n-k)) := by
  rcases le_total k (n-k) with h | h
  · rw [max_eq_right h]
    exact real_corank_test k n hk hn
  · rw [max_eq_left h]
    have t := real_corank_test (n-k) n (by omega) (by omega)
    rw [show n-(n-k)=k by omega] at t
    obtain ⟨g,w,hw⟩ := t
    let e := (grassmannDuality ℝ (k := k) (l := n-k) (by omega : k+(n-k)=n)).toHomotopyEquiv
    refine ⟨e.invFun.comp g, pull e.toFun Height.R 1 w, ?_⟩
    rw [pull_comp, ← pull_comp e.invFun, pull_homotopic e.right_inv]
    simpa [pull] using hw

private theorem projective_surj {X : Type} [TopologicalSpace X] {d : ℕ} (g : C(RP d,X))
    (w : Height.H X 1) (hw : pull g Height.R 1 w = antipodalClass d) (q : ℕ) :
    Function.Surjective (pull g Height.R q) := by
  by_cases hd : q ≤ d
  · have hdim : Module.finrank Height.F (Height.H (RP d) q) = 1 := by
      simpa only [ite_eq_left hd] using RealProjectiveSpace.finrank_singularCohomology_of_two_eq_zero
        (N := d) (k := Height.F) (by decide) q
    have ex : ∃ y : Height.H X q, pull g Height.R q y ≠ 0 := by
      cases q with
      | zero =>
        refine ⟨(_root_.TopCat.of X).singularCohomologyZeroOne, fun he => ?_⟩
        have hx := (singularCohomologyMap_singularCohomologyZeroOne (k := Height.F) (_root_.TopCat.ofHom g)).symm.trans he
        let b : RP d := Classical.arbitrary _
        have hy := congrArg (singularCohomologyZeroEval (X := _root_.TopCat.of (RP d)) b) hx
        rw [singularCohomologyZeroEval_singularCohomologyZeroOne, map_zero] at hy
        exact one_ne_zero hy
      | succ j =>
        exact ⟨Height.power w j, by rw [height_map, hw]; exact (antipodal_power_iff _ _).2 (by omega)⟩
    obtain ⟨y,hy⟩ := ex
    intro x
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' (K := Height.F) _ hy).1 hdim x
    exact ⟨c • y, (map_smul (pull g Height.R q).hom c y).trans hc⟩
  · have := RealProjectiveSpace.subsingleton_singularCohomology_of_lt (N := d) (k := Height.F)
      (.inl (by decide)) Height.R (by omega : d < q)
    exact Function.surjective_to_subsingleton _

/-- One projective family gives surjective mod-two cohomology restriction in every degree. -/
theorem real_grassmannian_projective_restriction (k n : ℕ) (hk : 0 < k) (hn : k < n) :
    ∃ g : C(RP (max k (n-k)), RGr k n), ∀ q, Function.Surjective (pull g Height.R q) := by
  obtain ⟨g,w,hw⟩ := real_max_test k n hk hn
  exact ⟨g, projective_surj g w hw⟩

/-- In every degree the projective test induces an injection on homology over the field of two elements. -/
theorem real_grassmannian_projective_homology (k n : ℕ) (hk : 0 < k) (hn : k < n) :
    ∃ g : C(RP (max k (n-k)), RGr k n), ∀ q,
      Function.Injective (((singularHomologyFunctor (ModuleCat.{0} Height.F) q).obj Height.R).map (_root_.TopCat.ofHom g)) := by
  obtain ⟨g,hg⟩ := real_grassmannian_projective_restriction k n hk hn
  refine ⟨g, fun q => ?_⟩
  let A := _root_.TopCat.of (RP (max k (n-k)))
  let f := ((singularHomologyFunctor (ModuleCat.{0} Height.F) q).obj Height.R).map (_root_.TopCat.ofHom g)
  apply (injective_iff_map_eq_zero f.hom).2
  intro v hv
  by_contra h
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one Height.F h
  let α := (A.singularKroneckerEquivOfProjectiveHomology Height.R Height.R q).symm (ModuleCat.ofHom l)
  obtain ⟨β,hβ⟩ := hg q α
  have hv' : f v = 0 := hv
  have key : A.singularKronecker Height.F q α v = 0 := by
    rw [← hβ]
    change A.singularKronecker Height.F q (_root_.TopCat.singularCohomologyMap (_root_.TopCat.ofHom g) q β) v = 0
    rw [_root_.TopCat.singularKronecker_naturality, ModuleCat.comp_apply]
    exact (congrArg _ hv').trans (map_zero _)
  have dual := (A.singularKroneckerEquivOfProjectiveHomology Height.R Height.R q).apply_symm_apply (ModuleCat.ofHom l)
  rw [_root_.TopCat.singularKroneckerEquivOfProjectiveHomology_apply] at dual
  exact one_ne_zero (hl.symm.trans ((ConcreteCategory.congr_hom dual v).symm.trans key))

end TopComb.Geometry
