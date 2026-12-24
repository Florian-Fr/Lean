module

public import TopComb.Cech.FixedPoints
public import TopComb.CechBorel.Cofinality
public import TopComb.CechBorel.Sequence
public import TopComb.CechBorel.TrivialGroup

@[expose] public section

/-!
# Coinduced coefficients

For a group `G` and a module `M` the module of all functions `G → M` with the action
`(g φ)(h) = φ(h g)` is the module coinduced from the trivial group (`CechBorel.coinduced`). The
Čech–Borel cohomology of a `G`-pair with these coefficients is the Čech cohomology of the pair
(`CechBorel.isIso_shapiro`, `CechBorel.shapiroIso`; the form of Shapiro's lemma for this theory),
and the constants `M → (G → M)` give the restriction to the fibre
(`CechBorel.const_shapiroIso`).
-/

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech TopComb.Cech.GCovering
open scoped Pointwise

namespace TopComb.CechBorel

universe u v

section Coefficients

variable (G : Type) [Group G] {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)

/-- **The coinduced module**: all functions `φ : G → M`, with `(g φ)(h) = φ(h g)`. -/
def coinduced : Representation R G (ModuleCat.of.{max u v} R (G → M)) where
  toFun g := LinearMap.funLeft R M (· * g)
  map_one' := LinearMap.ext fun φ => funext fun h => congrArg φ (mul_one h)
  map_mul' g k := LinearMap.ext fun φ => funext fun h => congrArg φ (mul_assoc h g k).symm

variable {G M} in
theorem coinduced_apply (g h : G) (φ : G → M) :
    (coinduced G M g φ : G → M) h = φ (h * g) :=
  rfl

/-- **Evaluation at `1`**, a map of coefficients along the inclusion of a trivial group. -/
def evalOne (H : Type) [Group H] :
    CoeffHom (1 : H →* G) (coinduced.{u} G M) (trivialCoeff H M) :=
  ⟨LinearMap.proj (1 : G), fun _ φ => congrArg (φ : G → M) (mul_one (1 : G))⟩

/-- **The constants** `M → (G → M)`. -/
def constCoeff : CoeffHom (MonoidHom.id G) (trivialCoeff G M) (coinduced.{u} G M) :=
  ⟨LinearMap.pi fun _ => LinearMap.id, fun _ _ => rfl⟩

end Coefficients

section Tuples

variable {G H : Type} [Group G] [Group H] [Subsingleton H] {W : Type u} [MulAction G W]
  [MulAction H W] {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R}
  {K L : PreAbstractSimplicialComplex W}

/-- **Equivariant cochains with coinduced coefficients are all cochains**: evaluation at `1`
induces an isomorphism in the cohomology of the tuples. -/
theorem isIso_tupleCohomologyMap_evalOne
    (hK : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans K w → Spans K (g • w))
    (hL : ∀ (g : G) {n : ℕ} {w : Fin (n + 1) → W}, Spans L w → Spans L (g • w)) (n : ℕ) :
    IsIso (tupleCohomologyMap (ρ₁ := trivialCoeff H M) (ρ₂ := coinduced G M) (1 : H →* G)
      (id : W → W) (fun h w => (smul_eq_of_subsingleton h w).trans (one_smul G w).symm)
      (Carries.id_of_le (le_refl K)) (Carries.id_of_le (le_refl L)) (evalOne G M H).toLinearMap
      (evalOne G M H).map_smul' n) := by
  let c := cochainMap (ρ₁ := trivialCoeff H M) (ρ₂ := coinduced G M) (1 : H →* G)
      (id : W → W) (fun h w => (smul_eq_of_subsingleton h w).trans (one_smul G w).symm)
      (Carries.id_of_le (le_refl K)) (Carries.id_of_le (le_refl L)) (evalOne G M H).toLinearMap
      (evalOne G M H).map_smul'
  have : ∀ m, IsIso (c.f m) := fun m => by
    have hc : ∀ (a : cochains K L (coinduced G M) m) (w : Tuple K m),
        (show cochains K L (trivialCoeff H M) m from (c.f m).hom a).1 w = (a.1 w : G → M) 1 :=
      fun _ _ => rfl
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun (a b : cochains K L (coinduced G M) m) h => Subtype.ext (funext fun w =>
      funext fun g => ?_), fun (b : cochains K L (trivialCoeff H M) m) =>
        ⟨⟨fun w => fun g => b.1 ⟨g • w.1, hK g w.2⟩, fun g x y hxy => funext fun h => ?_,
          fun x hx => funext fun g => ?_⟩, ?_⟩⟩
    · have h₁ : ∀ a : cochains K L (coinduced G M) m,
          (a.1 w : G → M) g = (a.1 ⟨g • w.1, hK g w.2⟩ : G → M) 1 := fun a => by
        rw [cochains_smul a g (x := w) (y := ⟨g • w.1, hK g w.2⟩) rfl]
        exact (congrArg (a.1 w : G → M) (one_mul g)).symm
      have h₂ : (a.1 ⟨g • w.1, hK g w.2⟩ : G → M) 1 = (b.1 ⟨g • w.1, hK g w.2⟩ : G → M) 1 :=
        congrFun (congrArg Subtype.val h) ⟨g • w.1, hK g w.2⟩
      exact (h₁ a).trans (h₂.trans (h₁ b).symm)
    · exact congrArg b.1 (Subtype.ext (by
        change h • y.1 = (h * g) • x.1
        rw [hxy, mul_smul]))
    · exact cochains_eq_zero b (hL g hx)
    · refine Subtype.ext (funext fun w => (hc _ w).trans ?_)
      exact congrArg b.1 (Subtype.ext (one_smul G w.1) :
        (⟨(1 : G) • w.1, hK 1 w.2⟩ : Tuple K m) = w)
  have : IsIso c := HomologicalComplex.Hom.isIso_of_components c
  exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap c n))

end Tuples

section Nerve

variable {G H : Type} [Group G] [Group H] [Subsingleton H] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [MulAction H X] {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R}
  {A B : Set X}

omit [TopologicalSpace X] in
theorem smul_eq_one_smul (h : H) (x : X) : id (h • x) = (1 : H →* G) h • id x :=
  (smul_eq_of_subsingleton h x).trans (one_smul G x).symm

/-- **Forgetting the action on the nerve of a covering**: for coinduced coefficients the map to the
same covering without the action is an isomorphism. -/
theorem isIso_nerveMap_evalOne (𝒰 : GCovering G X) (hA : ∀ g : G, g • A ⊆ A)
    (hB : ∀ g : G, g • B ⊆ B)
    {p : (comapAlong (1 : H →* G) continuous_id smul_eq_one_smul 𝒰).Vertex → 𝒰.Vertex}
    (hp : IsBorelProjection (1 : H →* G) id
      (comapAlong (1 : H →* G) continuous_id smul_eq_one_smul 𝒰) 𝒰 p) (n : ℕ) :
    IsIso (nerveMap hp (subset_refl A) (subset_refl B) (evalOne G M H) n) := by
  let 𝒱 := comapAlong (1 : H →* G) continuous_id (smul_eq_one_smul (X := X)) 𝒰
  let _ : MulAction H (𝒰.Vertex × G) := MulAction.compHom _ (1 : H →* G)
  let r : 𝒰.Vertex × G → 𝒱.Vertex × H := fun w => (⟨w.1.val, ⟨_, w.1.mem, rfl⟩, w.1.nonempty⟩, 1)
  let f : 𝒱.Vertex × H → 𝒰.Vertex × G := Prod.map p (1 : H →* G)
  have hf : ∀ (h : H) w, f (h • w) = MonoidHom.id H h • f w := fun h w =>
    (congrArg f (smul_eq_of_subsingleton h w)).trans (smul_eq_of_subsingleton _ _).symm
  have hc : ∀ E : Set X, Contiguous (f ∘ r ∘ (Subtype.val : (⊤ : SubMulAction H _) → _))
      Subtype.val (vertexComap ⊤ (borelNerve 𝒰 E)) (borelNerve 𝒰 E) := fun E =>
    contiguous_borelNerve fun s hs => by
      obtain ⟨x, hx, h⟩ := hs.2.2
      have h' : ∀ w ∈ s, x ∈ w.1.1.val := fun w hw => h _ (Finset.mem_map_of_mem _ hw)
      exact ⟨x, hx, fun w hw => ⟨hp.isProjectionAlong _ (h' w hw), h' w hw⟩⟩
  have hr : ∀ E : Set X, Carries (r ∘ (Subtype.val : (⊤ : SubMulAction H _) → _))
      (vertexComap ⊤ (borelNerve 𝒰 E)) (borelNerve 𝒱 E) := fun E =>
    Contiguous.carries_left (f' := r ∘ Subtype.val) (contiguous_borelNerve fun s hs => by
      obtain ⟨x, hx, h⟩ := hs.2.2
      have h' : ∀ w ∈ s, x ∈ w.1.1.val := fun w hw => h _ (Finset.mem_map_of_mem _ hw)
      exact ⟨x, hx, fun w hw => ⟨h' w hw, h' w hw⟩⟩)
  have hi : ∀ E : Set X, Contiguous (r ∘ f) id (borelNerve 𝒱 E) (borelNerve 𝒱 E) := fun E =>
    contiguous_borelNerve fun s hs => by
      obtain ⟨x, hx, h⟩ := hs.2
      exact ⟨x, hx, fun w hw => ⟨hp.isProjectionAlong w.1 (h w hw), h w hw⟩⟩
  have h₁ := isIso_tupleCohomologyMap_of_retraction (ρ := trivialCoeff H M) f hf
    (hp.carries (subset_refl A)) (hp.carries (subset_refl B)) ⊤ (fun _ _ _ _ => trivial)
    (fun _ => trivial) (r ∘ Subtype.val) (fun h w => (congrArg r
      (smul_eq_of_subsingleton h w.1)).trans (smul_eq_of_subsingleton _ _).symm) (hc A) (hc B)
    (hr A) (hr B) (hi A) (hi B) n
  have h₂ := isIso_tupleCohomologyMap_evalOne (H := H) (M := M) (K := borelNerve 𝒰 A)
    (L := borelNerve 𝒰 B) (fun g _ _ => spans_borelNerve_smul hA g)
    (fun g _ _ => spans_borelNerve_smul hB g) n
  have e := tupleCohomologyMap_comp (ρ₁ := trivialCoeff H M) (MonoidHom.id H) f hf
    (hp.carries (subset_refl A)) (hp.carries (subset_refl B)) LinearMap.id (fun _ _ => rfl)
    (1 : H →* G) id (fun h w => (smul_eq_of_subsingleton h w).trans (one_smul G w).symm)
    (Carries.id_of_le (le_refl _)) (Carries.id_of_le (le_refl _)) (evalOne G M H).toLinearMap
    (evalOne G M H).map_smul' n
  have h₃ := IsIso.comp_isIso' h₂ h₁
  rw [e] at h₃
  exact h₃

end Nerve

section Space

variable {G : Type} [Group G] [Finite G] {X : Type u} [TopologicalSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X] {R : Type v} [CommRing R]

/-- **Shapiro's lemma for Čech–Borel cohomology**: for a finite group `G`, a Hausdorff `G`-space
`X` and invariant `A` and `B`, the groups with coinduced coefficients are the groups without the
action, `Ȟⁿ_G(A, B; G → M) ≅ Ȟⁿ_1(A, B; M)`. -/
theorem isIso_shapiro (H : Type) [Group H] [Subsingleton H] [MulAction H X]
    (M : ModuleCat.{max u v} R) {A B : Set X} (hA : ∀ g : G, g • A ⊆ A) (hB : ∀ g : G, g • B ⊆ B)
    (n : ℕ) : IsIso (cohomologyInMap (1 : H →* G) (f := (id : X → X)) continuous_id
      smul_eq_one_smul (subset_refl A) (subset_refl B) (evalOne G M H) n) := by
  refine isIso_cohomologyInMap_of_cofinal _ _ _ _ _ n fun 𝒱 𝒰 => ?_
  obtain ⟨𝒰₁, h₁, -, -⟩ := exists_refines_fixedMeets (G := G) 𝒱 isClosed_empty
  obtain ⟨p, hp⟩ := exists_isBorelProjection_comapAlong (α := (1 : H →* G)) continuous_id
    (smul_eq_one_smul (X := X)) (𝒰₁.inf 𝒰)
  refine ⟨_, _, ?_, inf_refines_right 𝒰₁ 𝒰, p, hp, isIso_nerveMap_evalOne _ hA hB hp n⟩
  rintro _ ⟨U, hU, rfl⟩
  exact ((inf_refines_left 𝒰₁ 𝒰).trans h₁) U hU

/-- **Shapiro's lemma with values in Čech cohomology**: `Ȟⁿ_G(X, A; G → M) ≅ Ȟⁿ(X, A; M)`. -/
def shapiroIso (A : Set X) (hA : ∀ g : G, g • A ⊆ A) (M : ModuleCat.{max u v} R) (n : ℕ) :
    cohomology (G := G) A (coinduced G M) n ≅ Cech.cohomology PUnit.{1} X A M n :=
  haveI := isIso_shapiro (G := G) PUnit.{1} M (A := Set.univ) (B := A)
    (fun _ => Set.subset_univ _) hA n
  asIso (cohomologyInMap (1 : PUnit.{1} →* G) (f := (id : X → X)) continuous_id
      smul_eq_one_smul (subset_refl Set.univ) (subset_refl A) (evalOne G M PUnit.{1}) n) ≪≫
    trivialGroupIso A M n

/-- **The constants give the restriction to the fibre**: `Ȟⁿ_G(X, A; M) → Ȟⁿ_G(X, A; G → M)`
followed by Shapiro's isomorphism is the restriction `Ȟⁿ_G(X, A; M) → Ȟⁿ(X, A; M)`. -/
theorem const_shapiroIso (A : Set X) (hA : ∀ g : G, g • A ⊆ A) (M : ModuleCat.{max u v} R)
    (n : ℕ) : coeffCohomologyMap Set.univ A (constCoeff G M) n ≫ (shapiroIso A hA M n).hom =
      toCech (G := G) A M n := by
  rw [← cohomologyInMap_eq_coeffCohomologyMap]
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (trivialGroupIso A M n).hom) ?_)
  exact (cohomologyInMap_comp (α := (1 : PUnit.{1} →* G)) (β := MonoidHom.id G) continuous_id
    smul_eq_one_smul continuous_id (fun _ _ => rfl) continuous_id smul_eq_one_smul
    subset_rfl subset_rfl subset_rfl subset_rfl subset_rfl subset_rfl (constCoeff G M)
    (evalOne G M PUnit.{1}) n).symm

end Space

end TopComb.CechBorel
