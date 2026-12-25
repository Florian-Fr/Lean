module

public import TopComb.CechBorel.Ranks

@[expose] public section

/-!
# Čech–Borel cohomology with constant coefficients: maps along homomorphisms

For `α : G₁ → G₂` and an `α`-equivariant map of pairs `f`, `CechBorel.groupMap` is the map
`Ȟⁿ_{G₂}(A', B'; M) → Ȟⁿ_{G₁}(A, B; M)` with constant coefficients. It is functorial
(`CechBorel.groupMap_groupMap`), linear along `H^*(BG₂) → H^*(BG₁)`
(`CechBorel.groupMap_act`), and for an equivariant closed embedding `j : U → X` and a closed
invariant `A ⊆ X` the excision map `Ȟⁿ_G(A ∪ j(U), A; M) → Ȟⁿ_G(U, j⁻¹A; M)` is bijective
(`CechBorel.bijective_groupMap_embedding`).
-/

noncomputable section

open CategoryTheory Function TopComb.Smith TopComb.Cech
open scoped Pointwise

namespace TopComb.CechBorel

universe u v

variable {G₁ G₂ G₃ : Type} [Group G₁] [Group G₂] [Group G₃] {X Y Z : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z] [MulAction G₁ X] [MulAction G₂ Y] [MulAction G₃ Z]
  {R : Type v} [CommRing R]

/-- **The map of an equivariant map of pairs along `α : G₁ → G₂`**, with constant coefficients. -/
abbrev groupMap (α : G₁ →* G₂) {f : X → Y} (hf : Continuous f)
    (hfe : ∀ (g : G₁) x, f (g • x) = α g • f x) {A B : Set X} {A' B' : Set Y} (hA : A ⊆ f ⁻¹' A')
    (hB : B ⊆ f ⁻¹' B') (M : ModuleCat.{max u v} R) (n : ℕ) :
    cohomologyIn A' B' (trivialCoeff G₂ M) n ⟶ cohomologyIn A B (trivialCoeff G₁ M) n :=
  cohomologyInMap α hf hfe hA hB (CoeffHom.ofTrivial α LinearMap.id) n

variable {α : G₁ →* G₂} {β : G₂ →* G₃} {f : X → Y} {f' : Y → Z} {A B : Set X} {A' B' : Set Y}
  {A'' B'' : Set Z}

/-- **Functoriality**, for `γ = β ∘ α` and `f'' = f' ∘ f`. -/
theorem groupMap_groupMap {γ : G₁ →* G₃} {f'' : X → Z} (hf : Continuous f)
    (hfe : ∀ (g : G₁) x, f (g • x) = α g • f x) (hf' : Continuous f')
    (hfe' : ∀ (g : G₂) x, f' (g • x) = β g • f' x) (hf'' : Continuous f'')
    (hfe'' : ∀ (g : G₁) x, f'' (g • x) = γ g • f'' x) (hγ : γ = β.comp α) (hff : f'' = f' ∘ f)
    (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') (hA' : A' ⊆ f' ⁻¹' A'') (hB' : B' ⊆ f' ⁻¹' B'')
    (hA'' : A ⊆ f'' ⁻¹' A'') (hB'' : B ⊆ f'' ⁻¹' B'') (M : ModuleCat.{max u v} R) (n : ℕ)
    (x : cohomologyIn A'' B'' (trivialCoeff G₃ M) n) :
    (groupMap α hf hfe hA hB M n).hom ((groupMap β hf' hfe' hA' hB' M n).hom x) =
      (groupMap γ hf'' hfe'' hA'' hB'' M n).hom x := by
  subst hγ hff
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyInMap_comp hf hfe hf' hfe' hf''
    hfe'' hA hB hA' hB' hA'' hB'' (CoeffHom.ofTrivial β LinearMap.id)
    (CoeffHom.ofTrivial α LinearMap.id) n)) x).symm

/-- The identity induces the identity. -/
theorem groupMap_id (hf : Continuous (id : X → X))
    (hfe : ∀ (g : G₁) (x : X), id (g • x) = MonoidHom.id G₁ g • id x) (M : ModuleCat.{max u v} R)
    (n : ℕ) (x : cohomologyIn A B (trivialCoeff G₁ M) n) :
    (groupMap (MonoidHom.id G₁) hf hfe (subset_refl A) (subset_refl B) M n).hom x = x :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyInMap_id (ρ := trivialCoeff G₁ M) hf hfe (subset_refl A) (subset_refl B) n)) x

/-- **The map `H^*(BG₂; M) → H^*(BG₁; M)`** of a homomorphism `α : G₁ → G₂`. -/
abbrev classifyingMap (α : G₁ →* G₂) (M : ModuleCat.{max u v} R) (n : ℕ) :
    cohomologyIn (X := PUnit.{u + 1}) Set.univ ∅ (trivialCoeff G₂ M) n ⟶
      cohomologyIn (X := PUnit.{u + 1}) Set.univ ∅ (trivialCoeff G₁ M) n :=
  groupMap α (f := (id : PUnit.{u + 1} → PUnit.{u + 1})) continuous_id
    (fun _ _ => Subsingleton.elim _ _) (Set.subset_univ _) (Set.empty_subset _) M n

/-- A retraction `β` of `α` gives a section of `α^*` on the classifying spaces. -/
theorem classifyingMap_classifyingMap {α : G₁ →* G₂} {β : G₂ →* G₁} (h : MonoidHom.id G₁ = β.comp α)
    (M : ModuleCat.{max u v} R) (n : ℕ)
    (x : cohomologyIn (X := PUnit.{u + 1}) Set.univ ∅ (trivialCoeff G₁ M) n) :
    (classifyingMap.{u} α M n).hom ((classifyingMap.{u} β M n).hom x) = x :=
  (groupMap_groupMap (α := α) (β := β) (γ := MonoidHom.id G₁)
    (f := (id : PUnit.{u + 1} → PUnit.{u + 1})) (f' := (id : PUnit.{u + 1} → PUnit.{u + 1}))
    (f'' := (id : PUnit.{u + 1} → PUnit.{u + 1})) continuous_id
    (fun _ _ => Subsingleton.elim _ _) continuous_id (fun _ _ => Subsingleton.elim _ _)
    continuous_id (fun _ _ => rfl) h rfl (Set.subset_univ _) (Set.empty_subset _)
    (Set.subset_univ _) (Set.empty_subset _) (subset_refl _) (subset_refl _) M n x).trans
      (groupMap_id _ _ M n x)

/-- **Linearity along `H^*(BG₂; R) → H^*(BG₁; R)`**: `f^*(a · y) = (α^* a) · f^* y`. -/
theorem groupMap_act (hf : Continuous f) (hfe : ∀ (g : G₁) x, f (g • x) = α g • f x)
    (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B') (M : ModuleCat.{max u v} R) {q r n : ℕ}
    (h : q + r = n) (a : classifyingCohomology.{u} G₂ R q)
    (y : cohomologyIn A' B' (trivialCoeff G₂ M) r) :
    (groupMap α hf hfe hA hB M n).hom (act A' B' _ h a y) =
      act A B _ h ((classifyingMap α (fieldCoeff.{v, u} R) q).hom a)
        ((groupMap α hf hfe hA hB M r).hom y) := by
  have e : (fromPoint A q).hom ((classifyingMap α (fieldCoeff.{v, u} R) q).hom a) =
      (groupMap α hf hfe hA (Set.empty_subset _) (fieldCoeff.{v, u} R) q).hom
        ((fromPoint A' q).hom a) := by
    refine (groupMap_groupMap (α := MonoidHom.id G₁) (β := α) (γ := α)
      (f'' := fun _ : X => PUnit.unit.{u + 1}) continuous_const (fun _ _ => rfl) continuous_id
      (fun _ _ => Subsingleton.elim _ _) continuous_const (fun _ _ => rfl)
      (MonoidHom.comp_id α).symm
      rfl (Set.subset_univ _) (Set.empty_subset _) (Set.subset_univ _) (Set.empty_subset _)
      (Set.subset_univ _) (Set.empty_subset _) _ q a).trans ?_
    exact (groupMap_groupMap (α := α) (β := MonoidHom.id G₂) (γ := α)
      (f'' := fun _ : X => PUnit.unit.{u + 1}) hf hfe continuous_const (fun _ _ => rfl)
      continuous_const (fun _ _ => rfl) (MonoidHom.id_comp α).symm rfl hA (Set.empty_subset _)
      (Set.subset_univ _) (Set.empty_subset _) (Set.subset_univ _) (Set.empty_subset _) _ q a).symm
  rw [act_apply, act_apply, e]
  exact cohomologyInMap_cup hf hfe _ _ _ _ hA (Set.empty_subset _) hB hB _ _ _ (fun _ _ => rfl) h
    _ y

section Embedding

variable {G : Type} [Group G] {U : Type u} [TopologicalSpace U] [MulAction G U] [MulAction G X]

/-- An equivariant homeomorphism of pairs induces bijections. -/
theorem bijective_groupMap_homeomorph {V : Type u} [TopologicalSpace V] [MulAction G V]
    (e : U ≃ₜ V) (he : ∀ (g : G) u, e (g • u) = MonoidHom.id G g • e u) {A B : Set U}
    {A' B' : Set V} (hA : A = e ⁻¹' A') (hB : B = e ⁻¹' B') (M : ModuleCat.{max u v} R) (n : ℕ) :
    Bijective (groupMap (MonoidHom.id G) e.continuous he hA.subset hB.subset M n).hom := by
  subst hA hB
  have he' : ∀ (g : G) v, e.symm (g • v) = MonoidHom.id G g • e.symm v := fun g v => by
    rw [Homeomorph.symm_apply_eq, he, e.apply_symm_apply]
    rfl
  refine bijective_iff_has_inverse.2 ⟨(groupMap (MonoidHom.id G) e.symm.continuous he'
    (fun v hv => ?_) (fun v hv => ?_) M n).hom, fun x => ?_, fun x => ?_⟩
  · rwa [Set.mem_preimage, Set.mem_preimage, e.apply_symm_apply]
  · rwa [Set.mem_preimage, Set.mem_preimage, e.apply_symm_apply]
  · exact (groupMap_groupMap (γ := MonoidHom.id G) _ _ _ _ continuous_id (fun _ _ => rfl) rfl
      (funext fun v => (e.apply_symm_apply v).symm) _ _ _ _ (subset_refl _) (subset_refl _) M n
      x).trans (groupMap_id _ _ M n x)
  · exact (groupMap_groupMap (γ := MonoidHom.id G) _ _ _ _ continuous_id (fun _ _ => rfl) rfl
      (funext fun v => (e.symm_apply_apply v).symm) _ _ _ _ (subset_refl _) (subset_refl _) M n
      x).trans (groupMap_id _ _ M n x)

variable [Finite G] [ContinuousConstSMul G X] [T2Space X] [ParacompactSpace X]

/-- **Excision for a closed embedding**: for an equivariant closed embedding `j : U → X` and a
closed invariant `A ⊆ X`, the map `Ȟⁿ_G(A ∪ j(U), A; M) → Ȟⁿ_G(U, j⁻¹A; M)` is bijective. -/
theorem bijective_groupMap_embedding {j : U → X} (hj : Topology.IsClosedEmbedding j)
    (hje : ∀ (g : G) u, j (g • u) = MonoidHom.id G g • j u) {A : Set X} (hA : IsClosed A)
    (hA' : ∀ g : G, g • A ⊆ A) (M : ModuleCat.{max u v} R) (n : ℕ) :
    Bijective (groupMap (MonoidHom.id G) hj.continuous hje (A := Set.univ) (B := j ⁻¹' A)
      (A' := A ∪ Set.range j) (B' := A) (fun u _ => Or.inr ⟨u, rfl⟩) (subset_refl _) M n).hom := by
  let S : SubMulAction G X := ⟨Set.range j, by rintro g _ ⟨u, rfl⟩; exact ⟨g • u, hje g u⟩⟩
  let e : U ≃ₜ S := hj.isEmbedding.toHomeomorph
  have h₁ := bijective_restrict_excision hA hA' hj.isClosed_range
    (by rintro g _ ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨g • u, hje g u⟩) (trivialCoeff G M) n
  have h₂ := (ConcreteCategory.isIso_iff_bijective _).1 (isIso_restrictSubspace S hj.isClosed_range
    (A ∩ S) Set.inter_subset_right (trivialCoeff G M) n)
  have h₃ := bijective_groupMap_homeomorph e (fun g u => Subtype.ext (hje g u)) (A := Set.univ)
    (A' := Set.univ) (B := j ⁻¹' A) (B' := Subtype.val ⁻¹' (A ∩ (S : Set X))) rfl
    (Set.ext fun u => ⟨fun h => ⟨h, ⟨u, rfl⟩⟩, fun h => h.1⟩) M n
  rw [← cohomologyInMap_eq_restrict] at h₁
  refine (congrArg Bijective (funext fun x => ?_)).mp ((h₃.comp h₂).comp h₁)
  refine (congrArg _ (groupMap_groupMap (α := MonoidHom.id G) (β := MonoidHom.id G)
    (γ := MonoidHom.id G) (f := (Subtype.val : S → X)) (f' := (id : X → X))
    (f'' := (Subtype.val : S → X)) (B := Subtype.val ⁻¹' (A ∩ (S : Set X)))
    (A'' := A ∪ Set.range j) (B'' := A) _ _ _ _
    continuous_subtype_val (fun _ _ => rfl) rfl rfl _ _ _ _ (fun s _ => Or.inr s.2)
    (fun _ h => h.1) M n x)).trans ?_
  exact groupMap_groupMap _ _ _ _ _ _ rfl rfl _ _ _ _ _ _ M n x

end Embedding

end TopComb.CechBorel
