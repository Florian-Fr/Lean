import TopComb.Index.Connectivity
import TopComb.BorsukUlam
import PaperLib.AlgebraicTopology.Sphere.HopfClassification
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# Homology lemmas for the circle Rips complexes

Integral singular homology `Hz k X = Hₖ(X; ℤ)` (the homology of `TauCeti.singularChains ℤ`), and
the facts about it used for the continuous Adamaszek–Adams theorem
(`SphericalRips.RipsCircle.vrCircle_homology`, manuscript `prop:circle`(3), where it is cited as
Theorem 7.4 of M. Adamaszek, H. Adams, *The Vietoris–Rips complexes of a circle*, Pacific J. Math.
290 (2017), arXiv:1503.03669):

* `singularHomologyMap_ne_zero_of_odd`: an odd self-map of `Sⁿ`, `n ≥ 1`, is nonzero on
  `Hₙ(Sⁿ; ℤ)` (Borsuk's theorem; the proof of the library module
  `TopComb.AntipodalCoincidence.OddDegree`, repeated here);
* `subsingleton_Hz_sphere`, `nonempty_Hz_sphere_top`: `Hₖ(Sᵐ; ℤ) = 0` for `k ≠ 0, m` and
  `H_{m+1}(S^{m+1}; ℤ) ≅ ℤ`;
* `nonempty_Hz_zero_of_pathConnected`: `H₀(X; ℤ) ≅ ℤ` for a path-connected `X`;
* `injective_of_ne_zero`: a nonzero `ℤ`-linear map between two modules isomorphic to `ℤ` is
  injective; `nonempty_equiv_int_of_injective`: a module embedded in `ℤ` with a nonzero element
  is isomorphic to `ℤ`.
-/

noncomputable section

open CategoryTheory TopComb TopComb.Examples

namespace SphericalRips.RipsCircle

/-- Integral singular homology `Hₖ(X; ℤ)`. -/
abbrev Hz (k : ℕ) (X : Type) [TopologicalSpace X] : ModuleCat ℤ :=
  ((TauCeti.singularChains ℤ).obj (TopCat.of X)).homology k

/-- The map induced on `Hₖ(-; ℤ)`. -/
abbrev hmap (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    Hz k X →ₗ[ℤ] Hz k Y :=
  ContinuousMap.singularHomologyMap ℤ k f

theorem hmap_comp (k : ℕ) {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (x : Hz k X) :
    hmap k (g.comp f) x = hmap k g (hmap k f x) :=
  ContinuousMap.singularHomologyMap_comp g f x

theorem hmap_eq_of_homotopic (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : f.Homotopic g) : hmap k f = hmap k g :=
  ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ k h

/-- A homotopy equivalence induces a linear isomorphism on `Hₖ(-; ℤ)`. -/
def hequiv (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) : Hz k X ≃ₗ[ℤ] Hz k Y :=
  LinearEquiv.ofBijective (hmap k e.toFun)
    (ContinuousMap.HomotopyEquiv.bijective_singularHomologyMap ℤ k e)

/-! ### Odd self-maps of spheres -/

/-- An odd self-map of `Sⁿ` is not null-homotopic. -/
theorem not_nullhomotopic_of_odd {n : ℕ} (g : C(Sphere n, Sphere n))
    (hg : ∀ x, g (-x) = -g x) : ¬ g.Nullhomotopic := by
  intro hnull
  have hinv : Function.Involutive (antipode n) := fun x => neg_neg x
  obtain ⟨F, hF⟩ := ConnectedCover.next (τ := antipode n) hinv g hg hnull
  exact BorsukUlam.no_odd_map (Nat.lt_succ_self n) F.continuous hF

/-- **Borsuk's theorem (homological part).** A continuous odd map `g : Sⁿ → Sⁿ` with `n ≥ 1`
induces a nonzero map on `Hₙ(-; ℤ)`. -/
theorem singularHomologyMap_ne_zero_of_odd {n : ℕ} (hn : 1 ≤ n) (g : C(Sphere n, Sphere n))
    (hg : ∀ x, g (-x) = -g x) : hmap n g ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro h0
  have hdeg : g.sphereDegree = 0 :=
    (g.sphereDegree_eq_iff_singularHomologyMap (m := m) (by simp)).2 (by rw [zero_smul]; exact h0)
  exact not_nullhomotopic_of_odd g hg
    ((ContinuousMap.nullhomotopic_iff_sphereDegree_eq_zero_euclideanSpace hn).2 hdeg)

/-! ### Homology of spheres and of path-connected spaces -/

/-- `Hₖ(Sᵐ; ℤ) = 0` for `k ≠ 0` and `k ≠ m`. -/
theorem subsingleton_Hz_sphere {m k : ℕ} (hk0 : k ≠ 0) (hkm : k ≠ m) :
    Subsingleton (Hz k (Sphere m)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hz := TauCeti.isZero_reducedSingularHomologyFunctor_sphere_of_ne (ModuleCat.of ℤ ℤ)
    (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m) (k := j + 1) (by simp) hkm
  have hz' := hz.of_iso
    ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) j).app
      (TopCat.of (Sphere m))).symm
  exact ModuleCat.subsingleton_of_isZero hz'

/-- `H_{m+1}(S^{m+1}; ℤ) ≅ ℤ`. -/
theorem nonempty_Hz_sphere_top (m : ℕ) : Nonempty (Hz (m + 1) (Sphere (m + 1)) ≃ₗ[ℤ] ℤ) := by
  let E := EuclideanSpace ℝ (Fin (m + 2))
  have hE : Module.finrank ℝ E = m + 2 := by simp [E]
  let R := ModuleCat.of.{0} ℤ ℤ
  have hEG : Module.finrank ℝ E =
      Module.finrank ℝ (EuclideanSpace ℝ (ULift.{0} (Fin (m + 2)))) :=
    hE.trans (TauCeti.finrank_euclideanSpace_ulift_fin.{0} (m + 2)).symm
  exact ⟨(((TauCeti.reducedSingularHomologySuccIso R m).app _).symm ≪≫
    TauCeti.reducedSingularHomologySphereIsoOfFinrankEq R hEG (m + 1) ≪≫
    TauCeti.reducedSingularHomologySphereIso R
      ((EuclideanSpace.basisFun (ULift.{0} (Fin (m + 2))) ℝ).reindex Equiv.ulift)).toLinearEquiv⟩

/-- The augmentation `H₀(X; ℤ) → ℤ`. -/
def augZ (X : Type) [TopologicalSpace X] : Hz 0 X →ₗ[ℤ] ℤ :=
  ((TopCat.of X).singularHomology₀ε (ModuleCat.of ℤ ℤ)).hom

theorem augZ_hmap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (x : Hz 0 X) : augZ Y (hmap 0 f x) = augZ X x :=
  ConcreteCategory.congr_hom
    (TauCeti.singularHomologyMap_singularHomology₀ε (ModuleCat.of ℤ ℤ) (TopCat.ofHom f)) x

/-- The augmentation is bijective on a path-connected space. -/
theorem bijective_augZ (X : Type) [TopologicalSpace X] [PathConnectedSpace X] :
    Function.Bijective (augZ X) := by
  have x₀ : X := Classical.arbitrary X
  have h1 := TauCeti.singularHomology₀ε_singularHomology₀Section (ModuleCat.of ℤ ℤ)
    (X := TopCat.of X) x₀
  have h2 := TauCeti.singularHomology₀Section_singularHomology₀ε (ModuleCat.of ℤ ℤ)
    (X := TopCat.of X) x₀
  refine ⟨fun a b hab => ?_, fun z => ⟨_, ConcreteCategory.congr_hom h2 z⟩⟩
  have ha : (TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ) (X := TopCat.of X) x₀)
      (augZ X a) = a := ConcreteCategory.congr_hom h1 a
  have hb : (TauCeti.singularHomology₀Section (ModuleCat.of ℤ ℤ) (X := TopCat.of X) x₀)
      (augZ X b) = b := ConcreteCategory.congr_hom h1 b
  rw [← ha, ← hb, hab]

/-- The augmentation is onto for a nonempty space. -/
theorem surjective_augZ (X : Type) [TopologicalSpace X] [Nonempty X] :
    Function.Surjective (augZ X) := by
  have h2 := TauCeti.singularHomology₀Section_singularHomology₀ε (ModuleCat.of ℤ ℤ)
    (X := TopCat.of X) (Classical.arbitrary X)
  exact fun z => ⟨_, ConcreteCategory.congr_hom h2 z⟩

/-- `H₀(X; ℤ) ≅ ℤ` for a path-connected space. -/
theorem nonempty_Hz_zero_of_pathConnected (X : Type) [TopologicalSpace X] [PathConnectedSpace X] :
    Nonempty (Hz 0 X ≃ₗ[ℤ] ℤ) :=
  ⟨LinearEquiv.ofBijective (augZ X) (bijective_augZ X)⟩

/-! ### Linear algebra over `ℤ` -/

/-- A nonzero `ℤ`-linear map between two modules isomorphic to `ℤ` is injective. -/
theorem injective_of_ne_zero {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module ℤ M]
    [Module ℤ N]
    (eM : M ≃ₗ[ℤ] ℤ) (eN : N ≃ₗ[ℤ] ℤ) (f : M →ₗ[ℤ] N) (hf : f ≠ 0) : Function.Injective f := by
  let g : ℤ →ₗ[ℤ] ℤ := eN.toLinearMap ∘ₗ f ∘ₗ eM.symm.toLinearMap
  have hg : ∀ z, g z = z * g 1 := fun z => by
    rw [show z = z • (1 : ℤ) by simp, map_smul, smul_eq_mul]; simp
  have hg1 : g 1 ≠ 0 := by
    intro h0
    apply hf
    ext m
    have : g (eM m) = 0 := by rw [hg, h0, mul_zero]
    simpa [g] using this
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro m hm
  have h1 : g (eM m) = 0 := by simp [g, hm]
  rw [hg] at h1
  have h2 : eM m = 0 := (mul_eq_zero.1 h1).resolve_right hg1
  simpa using congrArg eM.symm h2

/-- A `ℤ`-module with an injective linear map to a module isomorphic to `ℤ`, and with a
nonzero element, is isomorphic to `ℤ`. -/
theorem nonempty_equiv_int_of_injective {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module ℤ M] [Module ℤ N]
    (eN : N ≃ₗ[ℤ] ℤ) (f : M →ₗ[ℤ] N) (hf : Function.Injective f) (hM : ∃ m : M, m ≠ 0) :
    Nonempty (M ≃ₗ[ℤ] ℤ) := by
  let g : M →ₗ[ℤ] ℤ := eN.toLinearMap ∘ₗ f
  have hg : Function.Injective g := eN.injective.comp hf
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (LinearMap.range g)).principal
  have ha0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hM
    have : g m ∈ LinearMap.range g := LinearMap.mem_range_self g m
    rw [ha, Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at this
    exact hm (hg (by rw [this, map_zero]))
  let e1 : M ≃ₗ[ℤ] LinearMap.range g := LinearEquiv.ofInjective g hg
  let e2 : LinearMap.range g ≃ₗ[ℤ] (ℤ ∙ a) := LinearEquiv.ofEq _ _ ha
  exact ⟨e1.trans (e2.trans (LinearEquiv.toSpanNonzeroSingleton ℤ ℤ a ha0).symm)⟩

end SphericalRips.RipsCircle
