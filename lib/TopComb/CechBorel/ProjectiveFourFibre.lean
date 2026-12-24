/-
Copyright (c) 2026 TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TopComb.CechBorel.FibreAction
public import TopComb.CechBorel.ProjectiveFourLift
public import TopComb.CechBorel.ProjectiveFourReduction

/-!
# The action on the cohomology of the fibre with coefficients `ℤ₄`

For a representation `ρ` of `G` on `M` the restriction to the fibre is a map
`Ȟⁿ_G(X; ρ) → Ȟⁿ(X; M)` (`CechBorel.toCechTwisted`). If `g` acts on `M` by a scalar `r`, then `g^*`
is multiplication by `r` on its image (`CechBorel.smulCohomologyMap_toCechTwisted`).

For a group `G` of order two and a class `x ∈ Ȟⁿ_G(X; ℤ₂)` with `Sq¹ x = e t x`, whose restriction
to the fibre does not vanish, there is a class `y ∈ Ȟⁿ(X; ℤ₄)` with `2 y ≠ 0` on which `G` acts
trivially for `e = 0` and by the sign for `e = 1` (`CechBorel.exists_four_class`), provided that
`Ȟⁿ⁻¹(X; ℤ₂) = 0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech TopComb.Cech.GCovering
open scoped Pointwise

namespace TopComb.CechBorel

attribute [-instance] PUnit.instSMul_mathlib
attribute [local instance 2000] Prod.mulAction Cech.GCovering.instMulActionVertex

universe u v

section Action

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R} {A : Set X}

/-- The identity of `M` as a map from the representation `ρ` to the trivial representation of the
trivial group. -/
def CoeffHom.forget (ρ : Representation R G M) :
    CoeffHom (1 : PUnit.{1} →* G) ρ (trivialCoeff PUnit.{1} M) :=
  ⟨LinearMap.id, fun _ m => LinearMap.congr_fun (map_one ρ) m⟩

/-- **The restriction to the fibre** `Ȟⁿ_G(X, A; ρ) → Ȟⁿ(X, A; M)` for coefficients in a
representation `ρ` of `G` on `M`. -/
def toCechTwisted (ρ : Representation R G M) (A : Set X) (n : ℕ) :
    cohomology (G := G) A ρ n ⟶ Cech.cohomology PUnit.{1} X A M n :=
  cohomologyInMap (A := Set.univ) (A' := Set.univ) (B := A) (B' := A) (1 : PUnit.{1} →* G)
    (f := (id : X → X)) continuous_id (fun _ x => (one_smul G x).symm) subset_rfl subset_rfl
      (CoeffHom.forget ρ) n ≫ (trivialGroupIso A M n).hom

variable [ContinuousConstSMul G X]

/-- **Translations of the fibre**: if `g` acts on `M` by the scalar `r`, then the map
`Ȟⁿ_G(X, A; ρ) → Ȟⁿ(X, A; M)` along the trivial homomorphism `1 → G` induced by `x ↦ g x` is `r`
times the map induced by the identity. -/
theorem cohomologyInMap_forget_smul (ρ : Representation R G M) {g : G} {r : R}
    (hr : ∀ m, ρ g m = r • m) (hA : A ⊆ (g • ·) ⁻¹' A) (n : ℕ) (x : cohomology (G := G) A ρ n) :
    (cohomologyInMap (A := Set.univ) (A' := Set.univ) (B := A) (B' := A) (1 : PUnit.{1} →* G)
        (f := (g • · : X → X)) (continuous_const_smul g)
        (fun _ x => (one_smul G (g • x)).symm) (fun _ _ => trivial) hA
        (CoeffHom.forget ρ) n).hom x =
      r • (cohomologyInMap (A := Set.univ) (A' := Set.univ) (B := A) (B' := A)
        (1 : PUnit.{1} →* G) (f := (id : X → X)) continuous_id (fun _ x => (one_smul G x).symm)
        subset_rfl subset_rfl (CoeffHom.forget ρ) n).hom x := by
  classical
  obtain ⟨𝒰, y, rfl⟩ := exists_toCohomologyIn_eq x
  obtain ⟨c, rfl⟩ := exists_cocycleClass y
  obtain ⟨p, hp⟩ := exists_isBorelProjection_comapAlong (α := (1 : PUnit.{1} →* G))
    (f := (id : X → X)) continuous_id (fun _ x => (one_smul G x).symm) 𝒰
  have hp' : IsBorelProjection (1 : PUnit.{1} →* G) (g • · : X → X) _ 𝒰 fun V => g • p V :=
    ⟨fun V x hx => Set.smul_mem_smul_set (hp.isProjectionAlong V hx), fun u V => by
      rw [hp.map_smul u V, MonoidHom.one_apply, one_smul, one_smul]⟩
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
  have hr' : ∀ {D : Set X}, D ⊆ (g • ·) ⁻¹' D → Carries (fun w => g • Prod.map p
      (1 : PUnit.{1} →* G) w) (borelNerve _ D) (borelNerve 𝒰 D) := fun hD _ hs =>
    let ⟨t, ht, h⟩ := hc hD hs
    ⟨t, ht, fun w hw => (h w hw).2⟩
  have hu : (Set.univ : Set X) ⊆ (g • ·) ⁻¹' Set.univ := fun _ _ => trivial
  have h₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (toCohomologyIn_cohomologyInMap
    (continuous_const_smul g) (fun _ x => (one_smul G (g • x)).symm) hp' hu hA
      (CoeffHom.forget ρ) n)) (cocycleClass _ _ ρ n c)
  have h₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (toCohomologyIn_cohomologyInMap
    (α := (1 : PUnit.{1} →* G)) (A := Set.univ) (A' := Set.univ) (B := A) (B' := A)
      (f := (id : X → X))
      continuous_id (fun _ x => (one_smul G x).symm) hp subset_rfl subset_rfl
        (CoeffHom.forget ρ) n)) (cocycleClass _ _ ρ n c)
  refine h₁.trans (Eq.trans ?_ (congrArg (r • ·) h₂.symm))
  refine Eq.trans (congrArg (toCohomologyIn _ _ _ _ _).hom ?_)
    (map_smul (toCohomologyIn _ _ _ _ _).hom r _)
  have h₃ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (tupleCohomologyMap_eq_of_contiguous
    hp'.map_borelVertex_smul hf (hp'.carries hu) (hp'.carries hA) (hr' hu) (hr' hA) (hc hu) (hc hA)
      (CoeffHom.forget ρ).toLinearMap (CoeffHom.forget ρ).map_smul' n)) (cocycleClass _ _ ρ n c)
  refine h₃.trans ((tupleCohomologyMap_cocycleClass _ _ hf _ _ _ _ n c).trans ?_)
  refine Eq.trans ?_ (congrArg (r • ·) (tupleCohomologyMap_cocycleClass _ _
    hp.map_borelVertex_smul (hp.carries subset_rfl) (hp.carries subset_rfl) _
      (CoeffHom.forget ρ).map_smul' n c).symm)
  refine Eq.trans (congrArg _ ?_) (map_smul (cocycleClass _ _ _ n) r _)
  refine Subtype.ext (Subtype.ext (funext fun w => ?_))
  exact (cochains_smul c.1 g rfl).trans (hr _)

/-- **The action of `G` on the image of the restriction to the fibre**: if `g` acts on `M` by the
scalar `r`, then `g^*` is multiplication by `r` on the image of `Ȟⁿ_G(X, A; ρ)`. -/
theorem smulCohomologyMap_toCechTwisted (ρ : Representation R G M) (hA : ∀ g : G, g • A ⊆ A)
    {g : G} {r : R} (hr : ∀ m, ρ g m = r • m) (n : ℕ) (x : cohomology (G := G) A ρ n) :
    (smulCohomologyMap M n hA g).hom ((toCechTwisted ρ A n).hom x) =
      r • (toCechTwisted ρ A n).hom x := by
  have h₁ := trivialGroupIso_naturality (M := M) (A := A) (continuous_const_smul g)
    (subset_preimage_smul hA g) n
  have h₂ := cohomologyInMap_comp (α := MonoidHom.id PUnit.{1}) (β := (1 : PUnit.{1} →* G))
    (f := (g • · : X → X)) (f' := (id : X → X)) (A := Set.univ) (A' := Set.univ)
    (A'' := Set.univ) (B := A) (B' := A) (B'' := A) (continuous_const_smul g) (fun _ _ => rfl)
    continuous_id (fun _ x => (one_smul G x).symm) (continuous_const_smul g)
    (fun _ x => (one_smul G (g • x)).symm) (fun _ _ => trivial) (subset_preimage_smul hA g)
    subset_rfl subset_rfl (fun _ _ => trivial) (subset_preimage_smul hA g)
    (CoeffHom.forget ρ) (CoeffHom.id _) n
  have h₃ := cohomologyInMap_forget_smul ρ hr (subset_preimage_smul hA g) n x
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h₁) _).symm.trans ?_
  refine (congrArg (trivialGroupIso A M n).hom.hom
    ((LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h₂) x).symm.trans h₃)).trans ?_
  exact map_smul _ r _

end Action

section Four

attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul Ring.toIntAlgebra
  instMulActionIntOfSubtractionMonoid instSMulWithZeroInt AddGroup.intSMulWithZero

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- **Twice the restriction to the fibre** of a class with coefficients `ℤ₄(χ)` does not vanish if
the restriction of its reduction does not vanish, for `Ȟⁿ⁻¹(X; ℤ₂) = 0`, `n = k + 2`. -/
theorem two_smul_toCechTwisted_ne_zero (χ : G →* ℤˣ) {k : ℕ}
    (hs : Subsingleton (CohomologyGroup (ZMod 2) X (k + 1))) {𝒰 : GCovering G X}
    (c : cocycles (borelNerve 𝒰 Set.univ) (borelNerve 𝒰 ∅) (twoCoeff.{u} G) (k + 2))
    (z : cocycles (borelNerve 𝒰 Set.univ) (borelNerve 𝒰 ∅) (signCoeff.{u} χ) (k + 2))
    (hcz : ∀ w, ((z.1.1 w : ULift.{u} (ZMod 4)).down.val : ZMod 2) = (c.1.1 w).down)
    (hc : (toCech (G := G) (∅ : Set X) (Fp.{u} 2) (k + 2)).hom
      ((toCohomologyIn Set.univ ∅ (twoCoeff.{u} G) (k + 2) 𝒰).hom
        (cocycleClass _ _ _ (k + 2) c)) ≠ 0) :
    (2 : ℤ) • (toCechTwisted (signCoeff.{u} χ) (∅ : Set X) (k + 2)).hom
      ((toCohomologyIn Set.univ ∅ (signCoeff.{u} χ) (k + 2) 𝒰).hom
        (cocycleClass _ _ _ (k + 2) z)) ≠ 0 := by
  intro h0
  have hinj : ∀ {R : Type} [CommRing R] {M : ModuleCat.{u} R} (n : ℕ),
      Function.Injective (trivialGroupIso (∅ : Set X) M n).hom.hom := fun n =>
    (trivialGroupIso (∅ : Set X) _ n).toLinearEquiv.injective
  have hs' : Subsingleton (cohomologyIn Set.univ (∅ : Set X) (twoCoeff.{u} PUnit.{1}) (k + 1)) :=
    (hinj (R := ZMod 2) (M := fieldCoeff.{0, u} (ZMod 2)) (k + 1)).subsingleton
  obtain ⟨p, hp⟩ := exists_isBorelProjection_comapAlong (α := (1 : PUnit.{1} →* G))
    (f := (id : X → X)) continuous_id (fun _ x => (one_smul G x).symm) 𝒰
  have key : ∀ {R : Type} [CommRing R] {M : ModuleCat.{u} R} (ρ : Representation R G M)
      (y : cocycles (borelNerve 𝒰 Set.univ) (borelNerve 𝒰 ∅) ρ (k + 2)),
      (cohomologyInMap (A := Set.univ) (A' := Set.univ) (B := ∅) (B' := ∅) (1 : PUnit.{1} →* G)
        (f := (id : X → X)) continuous_id (fun _ x => (one_smul G x).symm) subset_rfl subset_rfl
          (CoeffHom.forget ρ) (k + 2)).hom ((toCohomologyIn Set.univ ∅ ρ (k + 2) 𝒰).hom
            (cocycleClass _ _ _ (k + 2) y)) =
        (toCohomologyIn Set.univ ∅ (trivialCoeff PUnit.{1} M) (k + 2) _).hom
          (cocycleClass _ _ _ (k + 2) (cocyclesMap (1 : PUnit.{1} →* G) _
            hp.map_borelVertex_smul (hp.carries subset_rfl) (hp.carries subset_rfl) _
              (CoeffHom.forget ρ).map_smul' (k + 2) y)) := fun ρ y =>
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (toCohomologyIn_cohomologyInMap
      (α := (1 : PUnit.{1} →* G)) (A := Set.univ) (A' := Set.univ) (B := ∅) (B' := ∅)
        (f := (id : X → X))
        continuous_id (fun _ x => (one_smul G x).symm) hp subset_rfl subset_rfl
          (CoeffHom.forget ρ) (k + 2))) (cocycleClass _ _ ρ (k + 2) y)).trans
      (congrArg _ (tupleCohomologyMap_cocycleClass _ _ hp.map_borelVertex_smul _ _ _ _ _ y))
  have h1 := hinj (R := ℤ) (M := fourCoeff.{u}) (k + 2)
    (((map_smul (trivialGroupIso (∅ : Set X) fourCoeff.{u} (k + 2)).hom.hom
      (2 : ℤ) _).trans h0).trans (map_zero _).symm)
  have h2 := toCohomologyIn_eq_zero_of_two_smul (cocyclesMap (1 : PUnit.{1} →* G) _
    hp.map_borelVertex_smul (hp.carries subset_rfl) (hp.carries subset_rfl) _
      (CoeffHom.forget (twoCoeff.{u} G)).map_smul' (k + 2) c) _ (fun w => by exact hcz _)
      ((congrArg ((2 : ℤ) • ·) (key (signCoeff.{u} χ) z)).symm.trans h1)
  exact hc ((congrArg (trivialGroupIso (∅ : Set X) (Fp.{u} 2) (k + 2)).hom.hom
    ((key (twoCoeff.{u} G) c).trans h2)).trans (map_zero (trivialGroupIso (∅ : Set X)
      (Fp.{u} 2) (k + 2)).hom.hom))

/-- **Classes with coefficients `ℤ₄` on which `G` acts by a sign**: let `G` have order two and let
`x` be a class of degree `n = k + 2` with `Sq¹ x = e t x`, whose restriction to the fibre does not
vanish. If `Ȟⁿ⁻¹(X; ℤ₂) = 0`, there is a class `y ∈ Ȟⁿ(X; ℤ₄)` with `2 y ≠ 0` on which `G` acts
trivially for `e = 0` and by the sign for `e = 1`. -/
theorem exists_four_class [ContinuousConstSMul G X] (hG : Nat.card G = 2) {t : HBG.{u} 2 G 1}
    (ht : t ≠ 0) {k : ℕ} (hs : Subsingleton (CohomologyGroup (ZMod 2) X (k + 1)))
    (h : 1 + (k + 2) = k + 3)
    {x : cohomologyIn Set.univ (∅ : Set X) (twoCoeff.{u} G) (k + 2)} {e : ZMod 2}
    (hx : (sq Set.univ ∅ 1 (k + 2) (k + 3) h).hom x =
      e • act Set.univ ∅ (twoCoeff.{u} G) h t x)
    (hx' : (toCech (G := G) (∅ : Set X) (Fp.{u} 2) (k + 2)).hom x ≠ 0)
    (χ : G →* ℤˣ) (hχ : ∀ g, g ≠ 1 → χ g = if e = 0 then 1 else -1) :
    ∃ y : Cech.cohomology PUnit.{1} X ∅ (fourCoeff.{u}) (k + 2), (2 : ℤ) • y ≠ 0 ∧
      ∀ g : G, (smulCohomologyMap (fourCoeff.{u}) (k + 2) (A := (∅ : Set X)) smul_empty_subset
        g).hom y = ((χ g : ℤˣ) : ℤ) • y := by
  obtain ⟨𝒰, c, z, rfl, hcz⟩ := exists_fourCocycle hG ht h hx χ hχ
  exact ⟨_, two_smul_toCechTwisted_ne_zero χ hs c z hcz hx', fun g =>
    smulCohomologyMap_toCechTwisted (signCoeff.{u} χ) smul_empty_subset (fun _ => rfl) _ _⟩

end Four

end TopComb.CechBorel
