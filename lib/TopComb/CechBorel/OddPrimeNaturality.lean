module

public import TopComb.CechBorel.ConnectingNaturality
public import TopComb.CechBorel.DualitySocle
public import TopComb.CechBorel.DualityNonhomologous

/-!
# Naturality of the maps of the Gysin sequences

For an equivariant map `f : (Y, B) → (X, A)` of spaces with an action of a finite group `G`:

* `CechBorel.shapiroIso_natural`: Shapiro's isomorphism commutes with `f^*`;
* `CechBorel.toKernelConnecting_natural`, `CechBorel.diffToKernel_natural`: the maps to the
  cohomology with coefficients in the kernel `I` of the sum commute with `f^*`.

`CechBorel.tTorsion_of_free`: for a free action on a finitistic space every class is annihilated by
a power of `t`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

universe u

namespace TopComb.CechBorel

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G X] [MulAction G Y] {A : Set X} {B : Set Y}

/-- **Change of coefficients is natural** for equivariant maps. -/
theorem coeffCohomologyMap_natural {R : Type} [CommRing R] {M₁ M₂ : ModuleCat.{u} R}
    {ρ₁ : Representation R G M₁} {ρ₂ : Representation R G M₂} {f : Y → X} (hf : Continuous f)
    (hfe : ∀ (g : G) y, f (g • y) = g • f y) {A' : Set X} {B' : Set Y} (hAB' : B' ⊆ f ⁻¹' A')
    (hAB : B ⊆ f ⁻¹' A) (φ : CoeffHom (MonoidHom.id G) ρ₁ ρ₂) (n : ℕ) :
    coeffCohomologyMap A' A φ n ≫
        cohomologyInMap (MonoidHom.id G) hf hfe hAB' hAB (CoeffHom.id _) n =
      cohomologyInMap (MonoidHom.id G) hf hfe hAB' hAB (CoeffHom.id _) n ≫
        coeffCohomologyMap B' B φ n := by
  refine cohomologyIn_hom_ext fun 𝒰 => ?_
  obtain ⟨r, hr⟩ := exists_isBorelProjection_comapAlong (α := MonoidHom.id G) hf hfe 𝒰
  rw [toCohomologyIn_coeffCohomologyMap_assoc, toCohomologyIn_cohomologyInMap hf hfe hr,
    toCohomologyIn_cohomologyInMap_assoc hf hfe hr, toCohomologyIn_coeffCohomologyMap,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (nerveMap_coeffMap hr _ _ (CoeffHom.id _) (CoeffHom.id _) φ φ
    (fun _ => rfl) n)

section Maps

variable [Finite G] {f : Y → X} (hf : Continuous f) (hfe : ∀ (g : G) y, f (g • y) = g • f y)
  (hAB : B ⊆ f ⁻¹' A) (hA : ∀ g : G, g • A ⊆ A) (hB : ∀ g : G, g • B ⊆ B)

/-- **The map of an equivariant map of pairs** with coefficients in the kernel of the sum. -/
def kernelPull (m : ℕ) : HK p G A m →ₗ[ZMod p] HK p G B m :=
  (cohomologyInMap (MonoidHom.id G) hf hfe (Set.subset_univ _) hAB (CoeffHom.id _) m).hom

theorem toKernelConnecting_natural (n : ℕ) (x : HG p G A n) :
    kernelPull hf hfe hAB (n + 1) ((toKernelConnecting p A hA n).hom x) =
      (toKernelConnecting p B hB n).hom (pairPull hf hfe hAB n x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (coeffCohomologyConnecting_naturality hf hfe
    (coeffExact_sum.{u} p G) (coeffExact_sum.{u} p G) (Set.subset_univ _) hAB
    (fun _ => Set.subset_univ _) hB (fun _ => Set.subset_univ _) hA (CoeffHom.id _)
    (CoeffHom.id _) (CoeffHom.id _) (fun _ => rfl) (fun _ => rfl) n)) x

variable [ContinuousConstSMul G X] [T2Space X] [ContinuousConstSMul G Y] [T2Space Y]

/-- Shapiro's isomorphism is natural. -/
theorem shapiroIso_natural (n : ℕ)
    (x : cohomology (G := G) A (coinduced.{u} G (Fp.{u} p)) n) :
    (shapiroIso (G := G) B hB (Fp.{u} p) n).hom.hom
        ((cohomologyInMap (MonoidHom.id G) hf hfe (Set.subset_univ _) hAB
          (CoeffHom.id (coinduced.{u} G (Fp.{u} p))) n).hom x) =
      relMap hf hAB n ((shapiroIso (G := G) A hA (Fp.{u} p) n).hom.hom x) := by
  have h₁ := trivialGroupIso_naturality (M := Fp.{u} p) hf hAB n
  have h₂ := cohomologyInMap_comp (α := (1 : PUnit.{1} →* G)) (β := MonoidHom.id G)
    (f := (id : Y → Y)) (f' := f) (A := Set.univ) (A' := Set.univ) (A'' := Set.univ) (B := B)
    (B' := B) (B'' := A) continuous_id smul_eq_one_smul hf hfe hf
    (fun _ x => (one_smul G (f x)).symm) subset_rfl subset_rfl (Set.subset_univ _) hAB
    (Set.subset_univ _) hAB (CoeffHom.id (coinduced.{u} G (Fp.{u} p)))
    (evalOne G (Fp.{u} p) PUnit.{1}) n
  have h₃ := cohomologyInMap_comp (α := MonoidHom.id PUnit.{1}) (β := (1 : PUnit.{1} →* G))
    (f := f) (f' := (id : X → X)) (A := Set.univ) (A' := Set.univ) (A'' := Set.univ) (B := B)
    (B' := A) (B'' := A) hf (fun _ _ => rfl) continuous_id smul_eq_one_smul hf
    (fun _ x => (one_smul G (f x)).symm) (Set.subset_univ _) hAB subset_rfl subset_rfl
    (Set.subset_univ _) hAB (evalOne G (Fp.{u} p) PUnit.{1}) (CoeffHom.id _) n
  have h₄ := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (trivialGroupIso B (Fp.{u} p) n).hom)
    (h₂.symm.trans h₃)).trans ((Category.assoc _ _ _).trans (congrArg (cohomologyInMap
      (A := Set.univ) (A' := Set.univ) (B := A) (B' := A) (1 : PUnit.{1} →* G) (f := (id : X → X))
      continuous_id smul_eq_one_smul subset_rfl subset_rfl
      (evalOne G (Fp.{u} p) PUnit.{1}) n ≫ ·) h₁)))
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h₄) x

theorem diffToKernel_natural {g : G} (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (n : ℕ)
    (x : PairGroup (ZMod p) X A n) :
    kernelPull hf hfe hAB n ((diffToKernel (p := p) A hA hg n).hom x) =
      (diffToKernel (p := p) B hB hg n).hom (relMap hf hAB n x) := by
  obtain ⟨y, rfl⟩ : ∃ y, (shapiroIso (G := G) A hA (Fp.{u} p) n).hom.hom y = x :=
    ⟨_, LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (shapiroIso A hA (Fp.{u} p) n).inv_hom_id) x⟩
  rw [← shapiroIso_natural hf hfe hAB hA hB]
  have e : ∀ {Z : Type u} [TopologicalSpace Z] [MulAction G Z] [ContinuousConstSMul G Z] [T2Space Z]
      {C : Set Z} (hC : ∀ g : G, g • C ⊆ C)
      (z : cohomology (G := G) C (coinduced.{u} G (Fp.{u} p)) n),
      (diffToKernel (p := p) C hC hg n).hom ((shapiroIso (G := G) C hC (Fp.{u} p) n).hom.hom z) =
        (coeffCohomologyMap Set.univ C (diffCoeff.{u} hg) n).hom z := fun {Z _ _ _ _ C} hC z =>
    congrArg (coeffCohomologyMap Set.univ C (diffCoeff.{u} hg) n).hom (LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (shapiroIso C hC (Fp.{u} p) n).hom_inv_id) z)
  rw [e hA, e hB]
  have h := coeffCohomologyMap_natural hf hfe (A' := Set.univ) (B' := Set.univ)
    (Set.subset_univ _) hAB (diffCoeff.{u} (p := p) hg) n
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) y

end Maps

/-- **Free actions**: every class of `Ȟ_G^*(X; ℤ_p)` is annihilated by a power of `t` if the action
on the finitistic space `X` is free. -/
theorem tTorsion_of_free [T2Space X] [ParacompactSpace X] [ContinuousConstSMul G X]
    (hG : Nat.card G = p) (hX : Finitistic X) (hfree : ∀ (x : X) (g : G), g • x = x → g = 1) (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) {e : ℕ} (z : BorelGroup p G X e) :
    TTorsion p hG g hg (∅ : Set X) z := by
  have := finite_of_card hG
  obtain ⟨N, hN⟩ := exists_forall_subsingleton_of_free hX (∅ : Set X) (smul_empty_subset (G := G))
    (fun x _ => hfree x) (Fp.{u} p) e z
  have key : ∀ (N : ℕ) {e : ℕ} (z : BorelGroup p G X e), (∀ r ≥ N, ∀ s (h : r + e = s)
      (a : HBG.{u} p G r), act Set.univ ∅ (trivialCoeff G (Fp.{u} p)) h a z = 0) →
      TTorsion p hG g hg (∅ : Set X) z := fun N => by
    induction N with
    | zero =>
      intro e z hz
      rw [← one_act z, hz 0 le_rfl _ (zero_add e)]
      exact .zero e
    | succ N ih =>
      intro e z hz
      refine .step z (ih _ fun r hr s h a => ?_)
      rw [act_act (Nat.add_comm 2 e) h rfl (by omega)]
      exact hz (r + 2) (by omega) s _ _
  exact key N z hN

end TopComb.CechBorel
