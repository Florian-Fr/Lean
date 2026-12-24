module

public import TopComb.CechBorel.SquaresSteenrod

@[expose] public section

/-!
# The class `Q(a)` and its restriction to the fibre

Let `G = {1, T}` have order two and let `A` be an invariant subset of a Hausdorff `G`-space `X`.
Steenrod's map and Shapiro's lemma give for `a ∈ Ȟⁿ(X, A; ℤ₂)` the class

`Q(a) = CechBorel.steenrodClass A hA hG hT n N a ∈ Ȟᴺ_G(X, A; ℤ₂)`, of interest for `N = 2n`.

* `CechBorel.toCech_steenrodClass`: `i^*Q(a) = a ∪ T^*a` for the restriction `i^*` to the fibre.
* `CechBorel.steenrodClass_naturality`: `Q` commutes with equivariant maps.
-/

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech TopComb.Cech.GCovering
open scoped Pointwise

namespace TopComb.CechBorel

attribute [-instance] PUnit.instSMul_mathlib
attribute [local instance 2000] Prod.mulAction Cech.GCovering.instMulActionVertex

universe u

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {A : Set X}

/-- **The components of a class with coinduced coefficients**: along `1 → G` the component with
index `g` is the pullback along `x ↦ g x` of the component with index `1`. -/
theorem cohomologyInMap_evalAt (g : G) (hA : A ⊆ (g • ·) ⁻¹' A) (n : ℕ) :
    cohomologyInMap (A := Set.univ) (A' := Set.univ) (B := A) (B' := A) (1 : PUnit.{1} →* G)
        (f := (g • · : X → X)) (continuous_const_smul g)
        (fun _ x => (one_smul G (g • x)).symm) (fun _ _ => trivial) hA
        (evalOne G (fieldCoeff.{0, u} (ZMod 2)) PUnit.{1}) n =
      cohomologyInMap (A := Set.univ) (A' := Set.univ) (B := A) (B' := A) (1 : PUnit.{1} →* G)
        (f := (id : X → X)) continuous_id (fun _ x => (one_smul G x).symm) subset_rfl subset_rfl
        (evalAt.{u} PUnit.{1} g) n := by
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
  have e := cochains_smul (show cochains _ _ (twoCoinduced.{u} G) m from c) g
    (x := ⟨Prod.map p (1 : PUnit.{1} →* G) ∘ w.1, (hp.carries hu).spans w.2⟩)
    (y := ⟨(fun w => g • Prod.map p (1 : PUnit.{1} →* G) w) ∘ w.1, (hr hu).spans w.2⟩) rfl
  refine (congrArg (fun φ : G → fieldCoeff.{0, u} (ZMod 2) => φ 1) e).trans ?_
  exact congrArg (_ : G → fieldCoeff.{0, u} (ZMod 2)) (one_mul g)

section Class

variable [T2Space X] (hA : ∀ g : G, g • A ⊆ A) (hG : Nat.card G = 2) {T : G} (hT : T ≠ 1)

variable (A) in
/-- **The class `Q(a)`** of `a ∈ Ȟⁿ(X, A; ℤ₂)` in `Ȟᴺ_G(X, A; ℤ₂)`; of interest for `N = 2n`. -/
def steenrodClass (n N : ℕ) (a : Cech.cohomology PUnit.{1} X A (Fp.{u} 2) n) : HG 2 G A N :=
  haveI := finite_of_card hG
  steenrodMap Set.univ A hG hT n N ((shapiroIso (G := G) A hA (Fp.{u} 2) n).inv.hom a)

theorem steenrodClass_shapiroIso [Finite G] (N : ℕ) {n : ℕ}
    (x : cohomology (G := G) A (twoCoinduced.{u} G) n) :
    steenrodClass A hA hG hT n N ((shapiroIso (G := G) A hA (Fp.{u} 2) n).hom.hom x) =
      steenrodMap Set.univ A hG hT n N x :=
  congrArg (steenrodMap Set.univ A hG hT n N) (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (shapiroIso (G := G) A hA (Fp.{u} 2) n).hom_inv_id) x)

theorem exists_shapiroIso_eq [Finite G] {n : ℕ}
    (a : Cech.cohomology PUnit.{1} X A (Fp.{u} 2) n) :
    ∃ x, (shapiroIso (G := G) A hA (Fp.{u} 2) n).hom.hom x = a :=
  ⟨_, LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (shapiroIso (G := G) A hA (Fp.{u} 2) n).inv_hom_id) a⟩

/-- The component with index `g` of a class with coinduced coefficients, in Čech cohomology. -/
theorem trivialGroupIso_evalAt [Finite G] (g : G) (n : ℕ)
    (x : cohomology (G := G) A (twoCoinduced.{u} G) n) :
    (trivialGroupIso A (Fp.{u} 2) n).hom.hom
        ((cohomologyInMap (A := Set.univ) (A' := Set.univ) (B := A) (B' := A) (1 : PUnit.{1} →* G)
          (f := (id : X → X)) continuous_id (fun _ x => (one_smul G x).symm) subset_rfl subset_rfl
          (evalAt.{u} PUnit.{1} g) n).hom x) =
      (smulCohomologyMap (Fp.{u} 2) n hA g).hom
        ((shapiroIso (G := G) A hA (Fp.{u} 2) n).hom.hom x) := by
  have h₁ := trivialGroupIso_naturality (M := Fp.{u} 2) (A := A) (continuous_const_smul g)
    (subset_preimage_smul hA g) n
  have h₂ := cohomologyInMap_comp (α := MonoidHom.id PUnit.{1}) (β := (1 : PUnit.{1} →* G))
    (f := (g • · : X → X)) (f' := (id : X → X)) (A := Set.univ) (A' := Set.univ)
    (A'' := Set.univ) (B := A) (B' := A) (B'' := A) (continuous_const_smul g) (fun _ _ => rfl)
    continuous_id (fun _ x => (one_smul G x).symm) (continuous_const_smul g)
    (fun _ x => (one_smul G (g • x)).symm) (fun _ _ => trivial) (subset_preimage_smul hA g)
    subset_rfl subset_rfl (fun _ _ => trivial) (subset_preimage_smul hA g)
    (evalOne G (fieldCoeff.{0, u} (ZMod 2)) PUnit.{1}) (CoeffHom.id _) n
  have h₃ := h₂.symm.trans (cohomologyInMap_evalAt g (subset_preimage_smul hA g) n)
  have h₄ := (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (trivialGroupIso A (Fp.{u} 2) n).hom) h₃)
  have h₅ := (congrArg (cohomologyInMap (A := Set.univ) (A' := Set.univ) (B := A) (B' := A)
    (1 : PUnit.{1} →* G) (f := (id : X → X)) continuous_id (fun _ x => (one_smul G x).symm)
    subset_rfl subset_rfl (evalOne G (fieldCoeff.{0, u} (ZMod 2)) PUnit.{1}) n ≫ ·) h₁).symm.trans
      h₄
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h₅) x).symm

/-- **The restriction of `Q(a)` to the fibre**: `i^*Q(a) = a ∪ T^*a`. -/
theorem toCech_steenrodClass {n N : ℕ} (hN : n + n = N)
    (a : Cech.cohomology PUnit.{1} X A (Fp.{u} 2) n) :
    (toCech (G := G) A (Fp.{u} 2) N).hom (steenrodClass A hA hG hT n N a) =
      Cech.cup (smulPairing (ZMod 2) (Fp.{u} 2)) (Set.subset_union_left (s := A) (t := A)) hN a
        ((smulCohomologyMap (Fp.{u} 2) n hA T).hom a) := by
  have := finite_of_card hG
  obtain ⟨x, rfl⟩ := exists_shapiroIso_eq (G := G) hA a
  rw [steenrodClass_shapiroIso, ← trivialGroupIso_evalAt hA T]
  have h := toFibre_steenrodMap (A := Set.univ) (B := A) hG hT (H := PUnit.{1})
    (fun _ x => (one_smul G x).symm) hN x
  exact (congrArg (trivialGroupIso A (Fp.{u} 2) N).hom.hom h).trans
    (trivialGroupIso_cup _ _ hN _ _)

variable {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y] [T2Space Y]
  {B : Set Y} (hB : ∀ g : G, g • B ⊆ B)

/-- Shapiro's isomorphism is natural. -/
theorem shapiroIso_naturality [Finite G] {f : X → Y} (hf : Continuous f)
    (hfe : ∀ (g : G) x, f (g • x) = MonoidHom.id G g • f x) (hAB : A ⊆ f ⁻¹' B) (n : ℕ)
    (x : cohomology (G := G) B (twoCoinduced.{u} G) n) :
    (shapiroIso (G := G) A hA (Fp.{u} 2) n).hom.hom
        ((cohomologyInMap (MonoidHom.id G) hf hfe (Set.subset_univ _) hAB
          (CoeffHom.id (twoCoinduced.{u} G)) n).hom x) =
      (Cech.cohomologyMap (G := PUnit.{1}) .rel (Fp.{u} 2) n hf (fun _ _ => rfl) hAB).hom
        ((shapiroIso (G := G) B hB (Fp.{u} 2) n).hom.hom x) := by
  have h₁ := trivialGroupIso_naturality (M := Fp.{u} 2) hf hAB n
  have h₂ := cohomologyInMap_comp (α := (1 : PUnit.{1} →* G)) (β := MonoidHom.id G)
    (f := (id : X → X)) (f' := f) (A := Set.univ) (A' := Set.univ) (A'' := Set.univ) (B := A)
    (B' := A) (B'' := B) continuous_id (fun _ x => (one_smul G x).symm) hf hfe hf
    (fun _ x => (one_smul G (f x)).symm) subset_rfl subset_rfl (Set.subset_univ _) hAB
    (Set.subset_univ _) hAB (CoeffHom.id (twoCoinduced.{u} G))
    (evalOne G (fieldCoeff.{0, u} (ZMod 2)) PUnit.{1}) n
  have h₃ := cohomologyInMap_comp (α := MonoidHom.id PUnit.{1}) (β := (1 : PUnit.{1} →* G))
    (f := f) (f' := (id : Y → Y)) (A := Set.univ) (A' := Set.univ) (A'' := Set.univ) (B := A)
    (B' := B) (B'' := B) hf (fun _ _ => rfl) continuous_id (fun _ x => (one_smul G x).symm) hf
    (fun _ x => (one_smul G (f x)).symm) (Set.subset_univ _) hAB subset_rfl subset_rfl
    (Set.subset_univ _) hAB (evalOne G (fieldCoeff.{0, u} (ZMod 2)) PUnit.{1}) (CoeffHom.id _) n
  have h₄ := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (trivialGroupIso A (Fp.{u} 2) n).hom)
    (h₂.symm.trans h₃)).trans ((Category.assoc _ _ _).trans (congrArg (cohomologyInMap
      (A := Set.univ) (A' := Set.univ) (B := B) (B' := B) (1 : PUnit.{1} →* G) (f := (id : Y → Y))
      continuous_id (fun _ x => (one_smul G x).symm) subset_rfl subset_rfl
      (evalOne G (fieldCoeff.{0, u} (ZMod 2)) PUnit.{1}) n ≫ ·) h₁)))
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h₄) x

/-- **Naturality of `Q`**: `f^*Q(a) = Q(f^*a)` for an equivariant map `f : (X, A) → (Y, B)`. -/
theorem steenrodClass_naturality {f : X → Y} (hf : Continuous f)
    (hfe : ∀ (g : G) x, f (g • x) = MonoidHom.id G g • f x) (hAB : A ⊆ f ⁻¹' B) (n N : ℕ)
    (a : Cech.cohomology PUnit.{1} Y B (Fp.{u} 2) n) :
    (cohomologyInMap (MonoidHom.id G) hf hfe (Set.subset_univ _) hAB
        (CoeffHom.id (trivialCoeff G (Fp.{u} 2))) N).hom (steenrodClass B hB hG hT n N a) =
      steenrodClass A hA hG hT n N
        ((Cech.cohomologyMap (G := PUnit.{1}) .rel (Fp.{u} 2) n hf (fun _ _ => rfl)
          hAB).hom a) := by
  have := finite_of_card hG
  obtain ⟨x, rfl⟩ := exists_shapiroIso_eq (G := G) hB a
  rw [← shapiroIso_naturality hA hB hf hfe hAB, steenrodClass_shapiroIso, steenrodClass_shapiroIso]
  exact steenrodMap_naturality hG hT hf hfe _ hAB n N x

end Class

end TopComb.CechBorel
