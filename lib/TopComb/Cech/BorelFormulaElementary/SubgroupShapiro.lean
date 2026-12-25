module

public import TopComb.CechBorel.CoinducedReduction

@[expose] public section

/-!
# Shapiro's lemma for a factor of a product

Let `C` and `D` be finite groups. For a module `M` let `coind M` be the module of all functions
`D → M`, a representation of `D`, and let `C × D` act on it through the projection to `D`. For a
Hausdorff space `X` with an action of `C × D` and invariant subsets `A` and `B`, evaluation at `1`
and the inclusion `C → C × D` induce isomorphisms
`Ȟⁿ_{C × D}(A, B; coind M) ≅ Ȟⁿ_C(A, B; M)` (`CechBorel.isIso_shapiro_factor`).

* `CechBorel.inflate`: the representation of `C × D` given by a representation of `D`;
* `CechBorel.evalOneFactor`: evaluation at `1`, along `C → C × D`;
* `CechBorel.isIso_tupleCohomologyMap_evalOneFactor`: the isomorphism for the cochains of a complex.
-/

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech TopComb.Cech.GCovering
open scoped Pointwise

namespace TopComb.CechBorel

universe u v

section Coefficients

variable (C : Type) {D : Type} [Group C] [Group D] {R : Type v} [CommRing R]
  {M : ModuleCat.{max u v} R}

/-- **The representation of `C × D` through the projection to `D`.** -/
abbrev inflate (ρ : Representation R D M) : Representation R (C × D) M :=
  MonoidHom.comp ρ (MonoidHom.snd C D)

variable (D M) in
/-- **Evaluation at `1`** `(D → M) → M`, a map of coefficients along the inclusion `C → C × D`. -/
def evalOneFactor :
    CoeffHom (MonoidHom.inl C D) (inflate C (coinduced.{u} D M)) (trivialCoeff C M) :=
  ⟨LinearMap.proj (1 : D), fun _ φ => congrArg (φ : D → M) (mul_one (1 : D))⟩

end Coefficients

section Tuples

variable {C D : Type} [Group C] [Group D] {W : Type u} [MulAction (C × D) W] [MulAction C W]
  (hW : ∀ (c : C) (w : W), c • w = ((c, 1) : C × D) • w) {R : Type v} [CommRing R]
  {M : ModuleCat.{max u v} R} {K L : PreAbstractSimplicialComplex W}

include hW in
theorem smul_eq_inl_smul (c : C) (w : W) : id (c • w) = MonoidHom.inl C D c • id w :=
  hW c w

/-- **Cochains equivariant under `C × D` with coinduced coefficients are the cochains equivariant
under `C`**: evaluation at `1` induces an isomorphism in the cohomology of the tuples. -/
theorem isIso_tupleCohomologyMap_evalOneFactor
    (hK : ∀ (g : C × D) {n : ℕ} {w : Fin (n + 1) → W}, Spans K w → Spans K (g • w))
    (hL : ∀ (g : C × D) {n : ℕ} {w : Fin (n + 1) → W}, Spans L w → Spans L (g • w)) (n : ℕ) :
    IsIso (tupleCohomologyMap (MonoidHom.inl C D) (id : W → W) (smul_eq_inl_smul hW)
      (Carries.id_of_le (le_refl K)) (Carries.id_of_le (le_refl L))
      (evalOneFactor C D M).toLinearMap (evalOneFactor C D M).map_smul' n) := by
  let c := cochainMap (MonoidHom.inl C D) (id : W → W) (smul_eq_inl_smul hW)
      (Carries.id_of_le (le_refl K)) (Carries.id_of_le (le_refl L))
      (evalOneFactor C D M).toLinearMap (evalOneFactor C D M).map_smul'
  have : ∀ m, IsIso (c.f m) := fun m => by
    have hc : ∀ (a : cochains K L (inflate C (coinduced.{u} D M)) m) (w : Tuple K m),
        (show cochains K L (trivialCoeff C M) m from (c.f m).hom a).1 w = (a.1 w : D → M) 1 :=
      fun _ _ => rfl
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun (a b : cochains K L (inflate C (coinduced.{u} D M)) m) h =>
      Subtype.ext (funext fun w => funext fun d => ?_),
      fun (b : cochains K L (trivialCoeff C M) m) =>
        ⟨⟨fun w => fun d => b.1 ⟨((1, d) : C × D) • w.1, hK _ w.2⟩, fun g x y hxy =>
          funext fun d => ?_, fun x hx => funext fun d => ?_⟩, ?_⟩⟩
    · have h₁ : ∀ a : cochains K L (inflate C (coinduced.{u} D M)) m,
          (a.1 w : D → M) d = (a.1 ⟨((1, d) : C × D) • w.1, hK _ w.2⟩ : D → M) 1 := fun a => by
        rw [cochains_smul a ((1, d) : C × D) (x := w)
          (y := ⟨((1, d) : C × D) • w.1, hK _ w.2⟩) rfl]
        exact (congrArg (a.1 w : D → M) (one_mul d)).symm
      have h₂ : (a.1 ⟨((1, d) : C × D) • w.1, hK _ w.2⟩ : D → M) 1 =
          (b.1 ⟨((1, d) : C × D) • w.1, hK _ w.2⟩ : D → M) 1 :=
        congrFun (congrArg Subtype.val h) ⟨((1, d) : C × D) • w.1, hK _ w.2⟩
      exact (h₁ a).trans (h₂.trans (h₁ b).symm)
    · refine cochains_smul b g.1 (x := ⟨((1, d * g.2) : C × D) • x.1, hK _ x.2⟩)
        (y := ⟨((1, d) : C × D) • y.1, hK _ y.2⟩) (funext fun i => ?_)
      change ((1, d) : C × D) • y.1 i = g.1 • ((1, d * g.2) : C × D) • x.1 i
      rw [hW, hxy, Pi.smul_apply, smul_smul, smul_smul]
      exact congrArg (· • x.1 i) (Prod.ext ((one_mul _).trans (mul_one _).symm) (one_mul _).symm)
    · exact cochains_eq_zero b (hL _ hx)
    · refine Subtype.ext (funext fun w => (hc _ w).trans ?_)
      exact congrArg b.1 (Subtype.ext (one_smul (C × D) w.1) :
        (⟨((1, 1) : C × D) • w.1, hK _ w.2⟩ : Tuple K m) = w)
  have : IsIso c := HomologicalComplex.Hom.isIso_of_components c
  exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap c n))

end Tuples

section Nerve

variable {C D : Type} [Group C] [Group D] {X : Type u} [TopologicalSpace X]
  [MulAction (C × D) X] [MulAction C X] (hX : ∀ (c : C) (x : X), c • x = ((c, 1) : C × D) • x)
  {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R} {A B : Set X}

/-- **Restriction to the first factor on the nerve of a covering**: for coinduced coefficients the
map to the same covering with the action of `C` is an isomorphism. -/
theorem isIso_nerveMap_evalOneFactor (𝒰 : GCovering (C × D) X)
    (hA : ∀ g : C × D, g • A ⊆ A) (hB : ∀ g : C × D, g • B ⊆ B)
    {p : (comapAlong (MonoidHom.inl C D) continuous_id (smul_eq_inl_smul hX) 𝒰).Vertex → 𝒰.Vertex}
    (hp : IsBorelProjection (MonoidHom.inl C D) id
      (comapAlong (MonoidHom.inl C D) continuous_id (smul_eq_inl_smul hX) 𝒰) 𝒰 p) (n : ℕ) :
    IsIso (nerveMap hp (subset_refl A) (subset_refl B) (evalOneFactor C D M) n) := by
  let 𝒱 := comapAlong (MonoidHom.inl C D) continuous_id (smul_eq_inl_smul hX) 𝒰
  let _ : MulAction C (𝒰.Vertex × (C × D)) := MulAction.compHom _ (MonoidHom.inl C D)
  let r : 𝒰.Vertex × (C × D) → 𝒱.Vertex × C :=
    fun w => (⟨w.1.val, ⟨_, w.1.mem, rfl⟩, w.1.nonempty⟩, w.2.1)
  let f : 𝒱.Vertex × C → 𝒰.Vertex × (C × D) := Prod.map p (MonoidHom.inl C D)
  have hf : ∀ (c : C) w, f (c • w) = MonoidHom.id C c • f w := fun c w =>
    hp.map_borelVertex_smul c w
  have hrs : ∀ (c : C) w, r (c • w) = c • r w := fun c w =>
    Prod.ext (Vertex.ext (Set.image_congr fun x _ => (hX c x).symm)) rfl
  have hc : ∀ E : Set X, Contiguous (f ∘ r ∘ (Subtype.val : (⊤ : SubMulAction C _) → _))
      Subtype.val (vertexComap ⊤ (borelNerve 𝒰 E)) (borelNerve 𝒰 E) := fun E =>
    contiguous_borelNerve fun s hs => by
      obtain ⟨x, hx, h⟩ := hs.2.2
      have h' : ∀ w ∈ s, x ∈ w.1.1.val := fun w hw => h _ (Finset.mem_map_of_mem _ hw)
      exact ⟨x, hx, fun w hw => ⟨hp.isProjectionAlong _ (h' w hw), h' w hw⟩⟩
  have hr : ∀ E : Set X, Carries (r ∘ (Subtype.val : (⊤ : SubMulAction C _) → _))
      (vertexComap ⊤ (borelNerve 𝒰 E)) (borelNerve 𝒱 E) := fun E =>
    Contiguous.carries_left (f' := r ∘ Subtype.val) (contiguous_borelNerve fun s hs => by
      obtain ⟨x, hx, h⟩ := hs.2.2
      have h' : ∀ w ∈ s, x ∈ w.1.1.val := fun w hw => h _ (Finset.mem_map_of_mem _ hw)
      exact ⟨x, hx, fun w hw => ⟨h' w hw, h' w hw⟩⟩)
  have hi : ∀ E : Set X, Contiguous (r ∘ f) id (borelNerve 𝒱 E) (borelNerve 𝒱 E) := fun E =>
    contiguous_borelNerve fun s hs => by
      obtain ⟨x, hx, h⟩ := hs.2
      exact ⟨x, hx, fun w hw => ⟨hp.isProjectionAlong w.1 (h w hw), h w hw⟩⟩
  have h₁ := isIso_tupleCohomologyMap_of_retraction (ρ := trivialCoeff C M) f hf
    (hp.carries (subset_refl A)) (hp.carries (subset_refl B)) ⊤ (fun _ _ _ _ => trivial)
    (fun _ => trivial) (r ∘ Subtype.val) (fun c w => hrs c w.1) (hc A) (hc B)
    (hr A) (hr B) (hi A) (hi B) n
  have h₂ := isIso_tupleCohomologyMap_evalOneFactor (fun _ _ => rfl) (M := M)
    (K := borelNerve 𝒰 A) (L := borelNerve 𝒰 B) (fun g _ _ => spans_borelNerve_smul hA g)
    (fun g _ _ => spans_borelNerve_smul hB g) n
  have e := tupleCohomologyMap_comp (ρ₁ := trivialCoeff C M) (MonoidHom.id C) f hf
    (hp.carries (subset_refl A)) (hp.carries (subset_refl B)) LinearMap.id (fun _ _ => rfl)
    (MonoidHom.inl C D) id (fun _ _ => rfl)
    (Carries.id_of_le (le_refl _)) (Carries.id_of_le (le_refl _)) (evalOneFactor C D M).toLinearMap
    (evalOneFactor C D M).map_smul' n
  have h₃ := IsIso.comp_isIso' h₂ h₁
  rw [e] at h₃
  exact h₃

variable [Finite C] [Finite D] [T2Space X] [ContinuousConstSMul (C × D) X]

/-- **Shapiro's lemma for the first factor**: for finite groups `C` and `D`, a Hausdorff space `X`
with an action of `C × D` and invariant `A` and `B`,
`Ȟⁿ_{C × D}(A, B; D → M) ≅ Ȟⁿ_C(A, B; M)`. -/
theorem isIso_shapiro_factor (M : ModuleCat.{max u v} R) (hA : ∀ g : C × D, g • A ⊆ A)
    (hB : ∀ g : C × D, g • B ⊆ B) (n : ℕ) :
    IsIso (cohomologyInMap (MonoidHom.inl C D) (f := (id : X → X)) continuous_id
      (smul_eq_inl_smul hX) (subset_refl A) (subset_refl B) (evalOneFactor C D M) n) := by
  refine isIso_cohomologyInMap_of_cofinal _ _ _ _ _ n fun 𝒱 𝒰 => ?_
  obtain ⟨𝒰₁, h₁, -, -⟩ := exists_refines_fixedMeets (G := C × D) 𝒱 isClosed_empty
  obtain ⟨p, hp⟩ := exists_isBorelProjection_comapAlong (α := MonoidHom.inl C D) continuous_id
    (smul_eq_inl_smul hX) (𝒰₁.inf 𝒰)
  refine ⟨_, _, ?_, inf_refines_right 𝒰₁ 𝒰, p, hp,
    isIso_nerveMap_evalOneFactor hX _ hA hB hp n⟩
  rintro _ ⟨U, hU, rfl⟩
  exact ((inf_refines_left 𝒰₁ 𝒰).trans h₁) U hU

end Nerve

end TopComb.CechBorel
