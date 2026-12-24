module

public import TopComb.Mackey.GlobalCategory
public import TauCeti.RepresentationTheory.RepresentationRing.Induction

/-!
# Representations of sections of the bundles associated with bisets

Let `G` and `H` be groups, let `E` be a finite `(G, H)`-set and let `V` be a representation of `H`
over a field `k`. The `k`-vector space of the maps `f : E → V` with `f(e h⁻¹) = h f(e)` is a
representation of `G`, `TopComb.BisetSections.sectionsRep`; here `(g f)(e) = f(g⁻¹ e)`. If `H` acts
freely on `E`, then this is the space of sections of the `G`-vector bundle `E ×_H V → E/H`.

* `sectionsFunctor E`: the additive functor from the representations of `H` to the representations
  of `G`;
* `sectionsSum`, `sectionsTranslation`, `sectionsBalanced`: the values on a disjoint union, on the
  group `G` with its two translations, and on the balanced product `E ×_H F`;
* `sectionsHom E`: the homomorphism `R(H) → R(G)` of representation rings.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MulAction TauCeti

namespace TopComb.BisetSections

open GlobalMackey BurnsideRing

universe u v

section Algebra

variable {k : Type*} [Field k] {G H K : Type*} [Group G] [Group H] [Group K]
  (E : Type*) [MulAction (G × H) E] {E' : Type*} [MulAction (G × H) E']
  (F : Type*) [MulAction (H × K) F]
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (ρ : Representation k H V) (σ : Representation k H W)

/-- The space of the maps `f : E → V` with `f(e h⁻¹) = h f(e)`. For a free action of `H` on `E` it
is the space of sections of `E ×_H V → E/H`. -/
def sections : Submodule k (E → V) where
  carrier := {f | ∀ (h : H) e, f (((1 : G), h) • e) = ρ h (f e)}
  zero_mem' _ _ := (map_zero _).symm
  add_mem' hf hf' h e := (congrArg₂ (· + ·) (hf h e) (hf' h e)).trans (map_add _ _ _).symm
  smul_mem' c _ hf h e := (congrArg (c • ·) (hf h e)).trans (map_smul _ _ _).symm

variable {E} in
theorem mem_sections {f : E → V} :
    f ∈ sections (G := G) E ρ ↔ ∀ (h : H) e, f (((1 : G), h) • e) = ρ h (f e) := Iff.rfl

theorem smul_comm_biset (g : G) (h : H) (e : E) :
    (g, (1 : H)) • ((1 : G), h) • e = ((1 : G), h) • (g, (1 : H)) • e := by
  rw [smul_smul, smul_smul, Prod.mk_mul_mk, Prod.mk_mul_mk, one_mul, mul_one, one_mul, mul_one]

/-- **The representation of `G` on the space of sections**, `(g f)(e) = f(g⁻¹ e)`. -/
def sectionsRep : Representation k G (sections (G := G) E ρ) where
  toFun g :=
    { toFun := fun f ↦ ⟨fun e ↦ f.1 ((g⁻¹, (1 : H)) • e), fun h e ↦ by
        exact (congrArg f.1 (smul_comm_biset E g⁻¹ h e)).trans (f.2 h _)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := LinearMap.ext fun f ↦ Subtype.ext <| funext fun e ↦ by
    change f.1 (((1 : G)⁻¹, (1 : H)) • e) = f.1 e
    rw [inv_one]
    exact congrArg f.1 (one_smul (G × H) e)
  map_mul' g g' := LinearMap.ext fun f ↦ Subtype.ext <| funext fun e ↦ by
    change f.1 (((g * g')⁻¹, (1 : H)) • e) = f.1 ((g'⁻¹, (1 : H)) • (g⁻¹, (1 : H)) • e)
    rw [smul_smul, Prod.mk_mul_mk, mul_inv_rev, one_mul]

variable {E} in
theorem sectionsRep_apply (g : G) (f : sections (G := G) E ρ) (e : E) :
    (sectionsRep E ρ g f).1 e = f.1 ((g⁻¹, (1 : H)) • e) := rfl

instance [Finite E] [Module.Finite k V] : Module.Finite k (sections (G := G) E ρ) :=
  have : IsNoetherian k (E → V) := isNoetherian_of_isNoetherianRing_of_finite k _
  inferInstance

variable {ρ σ} in
/-- An equivariant map `V → W` induces a map of the spaces of sections. -/
def sectionsMap (T : V →ₗ[k] W) (hT : ∀ h v, T (ρ h v) = σ h (T v)) :
    sections (G := G) E ρ →ₗ[k] sections (G := G) E σ where
  toFun f := ⟨fun e ↦ T (f.1 e), fun h e ↦ (congrArg T (f.2 h e)).trans (hT h _)⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add T _ _)
  map_smul' c _ := Subtype.ext (funext fun _ ↦ map_smul T c _)

variable {E} in
/-- An isomorphism of `(G, H)`-sets induces an isomorphism of the spaces of sections. -/
def sectionsCongr (e : GSetEquiv (G × H) E E') :
    sections (G := G) E' ρ ≃ₗ[k] sections (G := G) E ρ where
  toFun f := ⟨fun x ↦ f.1 (e x), fun h x ↦ (congrArg f.1 (e.map_smul _ x)).trans (f.2 h _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun x ↦ f.1 (e.symm x),
    fun h x ↦ (congrArg f.1 (e.symm.map_smul _ x)).trans (f.2 h _)⟩
  left_inv f := Subtype.ext (funext fun x ↦ congrArg f.1 (e.toEquiv.apply_symm_apply x))
  right_inv f := Subtype.ext (funext fun x ↦ congrArg f.1 (e.toEquiv.symm_apply_apply x))

variable {E} in
theorem sectionsCongr_rep (e : GSetEquiv (G × H) E E') (g : G) (f : sections (G := G) E' ρ) :
    sectionsCongr ρ e (sectionsRep E' ρ g f) = sectionsRep E ρ g (sectionsCongr ρ e f) :=
  Subtype.ext (funext fun x ↦ congrArg f.1 (e.map_smul _ x).symm)

variable (E') in
/-- The sections over a disjoint union are the pairs of sections. -/
def sectionsSum : sections (G := G) (E ⊕ E') ρ ≃ₗ[k]
    sections (G := G) E ρ × sections (G := G) E' ρ where
  toFun f := (⟨fun x ↦ f.1 (.inl x), fun h x ↦ f.2 h (.inl x)⟩,
    ⟨fun x ↦ f.1 (.inr x), fun h x ↦ f.2 h (.inr x)⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨Sum.elim p.1.1 p.2.1, fun h x ↦ by
    rcases x with x | x
    · exact p.1.2 h x
    · exact p.2.2 h x⟩
  left_inv f := Subtype.ext (funext fun x ↦ by rcases x with x | x <;> rfl)
  right_inv _ := rfl

theorem sectionsSum_rep (g : G) (f : sections (G := G) (E ⊕ E') ρ) :
    sectionsSum E E' ρ (sectionsRep (E ⊕ E') ρ g f) =
      (sectionsRep E ρ g (sectionsSum E E' ρ f).1, sectionsRep E' ρ g (sectionsSum E E' ρ f).2) :=
  rfl

/-- The sections for the group `H` with the actions by translation are the elements of `V`: the
section `f` corresponds to `f(1)`. -/
def sectionsTranslation : sections (G := H) (Translation H) ρ ≃ₗ[k] V where
  toFun f := f.1 ⟨1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨fun u ↦ ρ u.val⁻¹ v, fun h u ↦ by
    change ρ (1 * u.val * h⁻¹)⁻¹ v = ρ h (ρ u.val⁻¹ v)
    rw [← mul_apply_eq_comp, ← map_mul, one_mul, mul_inv_rev, inv_inv]⟩
  left_inv f := Subtype.ext <| funext fun u ↦ by
    refine (f.2 u.val⁻¹ ⟨1⟩).symm.trans (congrArg f.1 (Translation.ext ?_))
    change 1 * 1 * u.val⁻¹⁻¹ = u.val
    rw [one_mul, one_mul, inv_inv]
  right_inv v := by
    change ρ (1 : H)⁻¹ v = v
    rw [inv_one, map_one]
    rfl

theorem sectionsTranslation_rep (g : H) (f : sections (G := H) (Translation H) ρ) :
    sectionsTranslation ρ (sectionsRep (Translation H) ρ g f) = ρ g (sectionsTranslation ρ f) := by
  refine Eq.trans (congrArg f.1 (Translation.ext ?_)) (f.2 g ⟨1⟩)
  change g⁻¹ * 1 * 1⁻¹ = 1 * 1 * g⁻¹
  rw [mul_one, inv_one, mul_one, one_mul, one_mul]

variable {U : Type*} [AddCommGroup U] [Module k U] (τ : Representation k K U)

/-- **The sections over a balanced product**: the sections for `E ×_H F` with values in `U` are the
sections for `E` with values in the sections for `F` with values in `U`. -/
def sectionsBalanced : sections (G := G) (Balanced (G := G) (K := K) H E F) τ ≃ₗ[k]
    sections (G := G) E (sectionsRep (G := H) F τ) where
  toFun f := ⟨fun e ↦ ⟨fun x ↦ f.1 (Balanced.mk e x), fun l x ↦ by
      refine Eq.trans (congrArg f.1 ?_) (f.2 l (Balanced.mk e x))
      exact congrArg (fun e' ↦ Balanced.mk e' _) (one_smul (G × H) e).symm⟩,
    fun h e ↦ Subtype.ext <| funext fun x ↦ congrArg f.1 <| by
      rw [← Balanced.mk_smul h e, smul_smul, Prod.mk_mul_mk, mul_inv_cancel, one_mul]
      exact congrArg (Balanced.mk _) (one_smul (H × K) x).symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨Balanced.map (fun e x ↦ (f.1 e).1 x) fun h e x ↦ by
      rw [f.2 h e, sectionsRep_apply, smul_smul, Prod.mk_mul_mk, inv_mul_cancel, one_mul]
      exact congrArg (f.1 e).1 (one_smul (H × K) x), fun l z ↦ by
      obtain ⟨e, x, rfl⟩ := Balanced.exists_mk z
      change (f.1 (((1 : G), (1 : H)) • e)).1 (((1 : H), l) • x) = τ l ((f.1 e).1 x)
      rw [← (f.1 e).2 l x]
      exact congrArg (fun e' ↦ (f.1 e').1 _) (one_smul (G × H) e)⟩
  left_inv f := Subtype.ext <| funext fun z ↦ by
    obtain ⟨e, x, rfl⟩ := Balanced.exists_mk z
    rfl
  right_inv _ := rfl

theorem sectionsBalanced_rep (g : G)
    (f : sections (G := G) (Balanced (G := G) (K := K) H E F) τ) :
    sectionsBalanced E F τ (sectionsRep _ τ g f) =
      sectionsRep E (sectionsRep (G := H) F τ) g (sectionsBalanced E F τ f) :=
  Subtype.ext <| funext fun _ ↦ Subtype.ext <| funext fun x ↦ congrArg f.1 <|
    congrArg (Balanced.mk _) (one_smul (H × K) x)

end Algebra

/-! ### The homomorphism of representation rings -/

section Functor

/-- The biproduct of two representations is the direct sum of the vector spaces with the diagonal
action. -/
theorem exists_biprod_equiv {k : Type u} [Field k] {G : Type v} [Group G] (X Y : FDRep k G) :
    ∃ e : (X ⊞ Y : FDRep k G) ≃ₗ[k] X × Y,
      ∀ g z, e ((X ⊞ Y : FDRep k G).ρ g z) = (X.ρ g (e z).1, Y.ρ g (e z).2) := by
  let p : (X ⊞ Y : FDRep k G) ⟶ X := biprod.fst
  let q : (X ⊞ Y : FDRep k G) ⟶ Y := biprod.snd
  let i : X ⟶ (X ⊞ Y : FDRep k G) := biprod.inl
  let j : Y ⟶ (X ⊞ Y : FDRep k G) := biprod.inr
  let P : (X ⊞ Y : FDRep k G) →ₗ[k] X := p.hom.hom.hom
  let Q : (X ⊞ Y : FDRep k G) →ₗ[k] Y := q.hom.hom.hom
  let I : X →ₗ[k] (X ⊞ Y : FDRep k G) := i.hom.hom.hom
  let J : Y →ₗ[k] (X ⊞ Y : FDRep k G) := j.hom.hom.hom
  have h1 (x) : P (I x) = x :=
    congrArg (fun f : X ⟶ X ↦ f.hom.hom.hom x) (biprod.inl_fst (X := X) (Y := Y))
  have h2 (y) : P (J y) = 0 :=
    congrArg (fun f : Y ⟶ X ↦ f.hom.hom.hom y) (biprod.inr_fst (X := X) (Y := Y))
  have h3 (x) : Q (I x) = 0 :=
    congrArg (fun f : X ⟶ Y ↦ f.hom.hom.hom x) (biprod.inl_snd (X := X) (Y := Y))
  have h4 (y) : Q (J y) = y :=
    congrArg (fun f : Y ⟶ Y ↦ f.hom.hom.hom y) (biprod.inr_snd (X := X) (Y := Y))
  have h5 (z) : I (P z) + J (Q z) = z :=
    congrArg (fun f : (X ⊞ Y : FDRep k G) ⟶ (X ⊞ Y : FDRep k G) ↦ f.hom.hom.hom z)
      (biprod.total (X := X) (Y := Y))
  let E : (X ⊞ Y : FDRep k G) ≃ₗ[k] X × Y :=
    { P.prod Q with
      invFun := fun v ↦ I v.1 + J v.2
      left_inv := h5
      right_inv := fun v ↦ Prod.ext
        ((map_add P _ _).trans ((congrArg₂ (· + ·) (h1 _) (h2 _)).trans (add_zero _)))
        ((map_add Q _ _).trans ((congrArg₂ (· + ·) (h3 _) (h4 _)).trans (zero_add _))) }
  exact ⟨E, fun g w ↦ Prod.ext (LinearMap.congr_fun (FDRep.hom_hom_hom_comm p g) w)
    (LinearMap.congr_fun (FDRep.hom_hom_hom_comm q g) w)⟩

/-- A representation which is the direct sum of two representations has the sum of the classes as
its class in the representation ring. -/
theorem of_eq_add_of_prod {k : Type u} [Field k] {G : Type v} [Group G] {Z X Y : FDRep k G}
    (e : Z ≃ₗ[k] X × Y) (he : ∀ g z, e (Z.ρ g z) = (X.ρ g (e z).1, Y.ρ g (e z).2)) :
    SplitK0.of Z = SplitK0.of X + SplitK0.of Y := by
  rw [← SplitK0.of_biprod]
  obtain ⟨E, hE⟩ := exists_biprod_equiv X Y
  refine SplitK0.of_congr ((e.trans E.symm).toFDRepIso fun g z ↦ E.injective ?_)
  change E (E.symm (e (Z.ρ g z))) = E ((X ⊞ Y : FDRep k G).ρ g (E.symm (e z)))
  rw [hE, E.apply_symm_apply, E.apply_symm_apply, he]

variable {k : Type u} [Field k] {G H K : Type} [Group G] [Group H] [Group K]
  (E : Type) [MulAction (G × H) E] [Finite E]

/-- The representation of `G` on the space of sections of `E ×_H V` over `E/H`. -/
def sectionsObj (V : FDRep k H) : FDRep k G := FDRep.of (sectionsRep (G := G) E V.ρ)

/-- The map of the representations on the spaces of sections which is induced by an equivariant map
`V → W`. -/
def sectionsObjMap {V W : FDRep k H} (f : V ⟶ W) :
    FDRep.of (sectionsRep (G := G) E V.ρ) ⟶ FDRep.of (sectionsRep (G := G) E W.ρ) where
  hom := FGModuleCat.ofHom (sectionsMap E f.hom.hom.hom fun h v ↦
    LinearMap.congr_fun (FDRep.hom_hom_hom_comm f h) v)
  comm g := FGModuleCat.hom_ext <| by
    rw [FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_comp, FDRep.hom_hom_action_ρ,
      FDRep.hom_hom_action_ρ, FDRep.of_ρ', FDRep.of_ρ']
    rfl

/-- **The functor** `V ↦ Γ(E ×_H V)` from the representations of `H` to those of `G`. -/
def sectionsFunctor : FDRep k H ⥤ FDRep k G where
  obj := sectionsObj E
  map := sectionsObjMap E
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (sectionsFunctor (k := k) (G := G) (H := H) E).Additive where
  map_add := rfl

/-- **The homomorphism** `R(H) → R(G)`, `[V] ↦ [Γ(E ×_H V)]`, of a finite `(G, H)`-set `E`. -/
def sectionsHom (k : Type u) [Field k] : repRing k H →+ repRing k G :=
  SplitK0.map (sectionsFunctor (k := k) (G := G) (H := H) E)

theorem sectionsHom_of (V : FDRep k H) :
    sectionsHom (G := G) E k (SplitK0.of V) = SplitK0.of (sectionsObj E V) :=
  SplitK0.map_of (sectionsFunctor (k := k) (G := G) (H := H) E) V

variable {E} in
/-- Isomorphic `(G, H)`-sets give the same homomorphism. -/
theorem sectionsHom_congr {E' : Type} [MulAction (G × H) E'] [Finite E']
    (e : GSetEquiv (G × H) E E') : sectionsHom (G := G) (H := H) E k = sectionsHom E' k :=
  SplitK0.hom_ext fun V ↦ by
    rw [sectionsHom_of, sectionsHom_of]
    exact SplitK0.of_congr ((sectionsCongr V.ρ e.symm).toFDRepIso fun g f ↦
      sectionsCongr_rep V.ρ e.symm g f)

/-- The homomorphism of a disjoint union is the sum of the homomorphisms. -/
theorem sectionsHom_sum (E' : Type) [MulAction (G × H) E'] [Finite E'] :
    sectionsHom (G := G) (H := H) (E ⊕ E') k = sectionsHom E k + sectionsHom E' k :=
  SplitK0.hom_ext fun V ↦ by
    rw [AddMonoidHom.add_apply, sectionsHom_of, sectionsHom_of, sectionsHom_of]
    exact of_eq_add_of_prod (sectionsSum E E' V.ρ) fun g f ↦ sectionsSum_rep E V.ρ g f

/-- The group `H` with the actions by translation induces the identity. -/
theorem sectionsHom_translation [Finite H] :
    sectionsHom (G := H) (H := H) (Translation H) k = AddMonoidHom.id _ :=
  SplitK0.hom_ext fun V ↦ by
    rw [sectionsHom_of]
    exact SplitK0.of_congr ((sectionsTranslation V.ρ).toFDRepIso fun g f ↦
      sectionsTranslation_rep V.ρ g f)

/-- The homomorphism of a balanced product is the composite of the homomorphisms. -/
theorem sectionsHom_balanced (F : Type) [MulAction (H × K) F] [Finite F] :
    sectionsHom (G := G) (H := K) (Balanced (G := G) (K := K) H E F) k =
      (sectionsHom E k).comp (sectionsHom (G := H) F k) :=
  SplitK0.hom_ext fun V ↦ by
    rw [AddMonoidHom.comp_apply, sectionsHom_of, sectionsHom_of, sectionsHom_of]
    exact SplitK0.of_congr ((sectionsBalanced E F V.ρ).toFDRepIso fun g f ↦
      sectionsBalanced_rep E F V.ρ g f)

end Functor

end TopComb.BisetSections
