module

public import TopComb.Cech.Transfer
public import TopComb.CechBorel.Lifts

@[expose] public section

/-!
# The action of `G` on the classes of the fibre that lift

The restriction `Ȟⁿ_G(X, A; M) → Ȟⁿ(X, A; M)` takes values in the classes invariant under `G`
(`CechBorel.toCech_smul`). So `G` acts trivially on `Ȟ^*(X, A; ℤ_p)` if `(X, A)` is totally
nonhomologous to zero (Bredon, *Introduction to Compact Transformation Groups*, Theorem VII.1.6,
p. 374).
-/

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech TopComb.Cech.GCovering
open scoped Pointwise

namespace TopComb.CechBorel

attribute [-instance] PUnit.instSMul_mathlib
attribute [local instance 2000] Prod.mulAction Cech.GCovering.instMulActionVertex

universe u v

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R} {A : Set X}

/-- **Translations of the fibre**: the maps `Ȟⁿ_G(X, A; M) → Ȟⁿ(X, A; M)` along the trivial
homomorphism `1 → G` induced by `x ↦ g x` and by the identity agree. -/
theorem cohomologyInMap_smul_eq (g : G) (hA : A ⊆ (g • ·) ⁻¹' A) (n : ℕ) :
    cohomologyInMap (A := Set.univ) (A' := Set.univ) (B := A) (B' := A) (1 : PUnit.{1} →* G)
        (f := (g • · : X → X)) (continuous_const_smul g)
        (fun _ x => (one_smul G (g • x)).symm) (fun _ _ => trivial) hA
        (CoeffHom.ofTrivial (M₂ := M) _ LinearMap.id) n =
      cohomologyInMap (A := Set.univ) (A' := Set.univ) (B := A) (B' := A) (1 : PUnit.{1} →* G)
        (f := (id : X → X)) continuous_id (fun _ x => (one_smul G x).symm) subset_rfl subset_rfl
        (CoeffHom.ofTrivial (M₂ := M) _ LinearMap.id) n := by
  classical
  refine cohomologyIn_hom_ext fun 𝒰 => ?_
  obtain ⟨p, hp⟩ := exists_isBorelProjection_comapAlong (α := (1 : PUnit.{1} →* G))
    (f := (id : X → X)) continuous_id (fun _ x => (one_smul G x).symm) 𝒰
  have hp' : IsBorelProjection (1 : PUnit.{1} →* G) (g • · : X → X) _ 𝒰 fun V => g • p V :=
    ⟨fun V x hx => Set.smul_mem_smul_set (hp.isProjectionAlong V hx), fun u V => by
      rw [hp.map_smul u V, MonoidHom.one_apply, one_smul, one_smul]⟩
  refine (toCohomologyIn_cohomologyInMap _ _ hp' _ _ _ n).trans
    (Eq.trans (congrArg (· ≫ _) ?_) (toCohomologyIn_cohomologyInMap _ _ hp _ _ _ n).symm)
  have hf : ∀ (u : PUnit.{1}) w, g • Prod.map p (1 : PUnit.{1} →* G) (u • w) =
      (1 : PUnit.{1} →* G) u • g • Prod.map p (1 : PUnit.{1} →* G) w := fun u w => by
    exact (congrArg (g • ·) ((hp.map_borelVertex_smul u w).trans (one_smul G _))).trans
      (one_smul G _).symm
  have hc : ∀ {D : Set X}, D ⊆ (g • ·) ⁻¹' D → Contiguous (Prod.map (fun V => g • p V)
      (1 : PUnit.{1} →* G)) (fun w => g • Prod.map p (1 : PUnit.{1} →* G) w) (borelNerve _ D)
        (borelNerve 𝒰 D) := fun hD => contiguous_borelNerve fun s hs => by
    obtain ⟨-, x, hx, h⟩ := hs
    exact ⟨g • x, hD hx, fun w hw => ⟨hp'.isProjectionAlong w.1 (h w hw),
      hp'.isProjectionAlong w.1 (h w hw)⟩⟩
  have hr : ∀ {D : Set X}, D ⊆ (g • ·) ⁻¹' D → Carries (fun w => g • Prod.map p
      (1 : PUnit.{1} →* G) w) (borelNerve _ D) (borelNerve 𝒰 D) := fun hD _ hs =>
    let ⟨t, ht, h⟩ := hc hD hs
    ⟨t, ht, fun w hw => (h w hw).2⟩
  have hu : (Set.univ : Set X) ⊆ (g • ·) ⁻¹' Set.univ := fun _ _ => trivial
  refine (tupleCohomologyMap_eq_of_contiguous _ hf _ _ (hr hu) (hr hA)
    (hc hu) (hc hA) _ _ n).trans ?_
  refine congrArg (HomologicalComplex.homologyMap · n) (HomologicalComplex.hom_ext _ _ fun m =>
    ModuleCat.hom_ext (LinearMap.ext fun c => Subtype.ext (funext fun w => ?_)))
  exact cochains_smul (show cochains _ _ _ m from c) g rfl

/-- **The classes of the fibre that lift are invariant**: `g^* r(x) = r(x)` for the restriction
`r : Ȟⁿ_G(X, A; M) → Ȟⁿ(X, A; M)` to the fibre. -/
theorem smulCohomologyMap_toCech (hA : ∀ g : G, g • A ⊆ A) (g : G) (n : ℕ)
    (x : cohomology (G := G) A (trivialCoeff G M) n) :
    (smulCohomologyMap M n hA g).hom ((toCech (G := G) A M n).hom x) =
      (toCech (G := G) A M n).hom x := by
  have e : toCech (G := G) A M n ≫ smulCohomologyMap M n hA g = toCech (G := G) A M n := by
    have h₁ := trivialGroupIso_naturality (M := M) (A := A) (continuous_const_smul g)
      (subset_preimage_smul hA g) n
    have h₂ := cohomologyInMap_comp (α := MonoidHom.id PUnit.{1}) (β := (1 : PUnit.{1} →* G))
      (f := (g • · : X → X)) (f' := (id : X → X)) (A := Set.univ) (A' := Set.univ)
      (A'' := Set.univ) (B := A) (B' := A) (B'' := A) (continuous_const_smul g) (fun _ _ => rfl)
      continuous_id (fun _ x => (one_smul G x).symm) (continuous_const_smul g)
      (fun _ x => (one_smul G (g • x)).symm) (fun _ _ => trivial) (subset_preimage_smul hA g)
      subset_rfl subset_rfl (fun _ _ => trivial) (subset_preimage_smul hA g)
      (CoeffHom.ofTrivial (M₂ := M) _ LinearMap.id) (CoeffHom.id _) n
    have h₃ := h₂.symm.trans (cohomologyInMap_smul_eq g (subset_preimage_smul hA g) n)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁.symm).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₃)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) x

/-- **Theorem VII.1.6, (a) ⟹ trivial action** (Bredon, *Introduction to Compact Transformation
Groups*, p. 374): if `(X, A)` is totally nonhomologous to zero, `G` acts trivially on
`Ȟ^*(X, A; ℤ_p)`. -/
theorem smulCohomologyMap_eq_id (p : ℕ) {A : Set X} (hA : ∀ g : G, g • A ⊆ A)
    (hT : TotallyNonhomologous (G := G) p A) (g : G) (n : ℕ) :
    smulCohomologyMap (Fp.{u} p) n hA g = 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  obtain ⟨x, rfl⟩ := hT n y
  exact smulCohomologyMap_toCech hA g n x

end TopComb.CechBorel
