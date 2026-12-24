module

public import TopComb.EquivariantHomotopy.StableLocalization.CohomologyTheory

/-!
# Theories with a smaller group of degrees

Let `h` be a stable equivariant homology or cohomology theory graded over an abelian group `A`, and
let `K` be a subgroup of `A`. Suppose that for all degrees `a` and `b` with `b - a ∈ K` there are
natural transformations `h_a → h_b` which are compatible with each other and with the suspension
isomorphisms (`StableHomologyTheory.Transitions`, `StableCohomologyTheory.Transitions`). Let `B` be
an abelian group with homomorphisms `R(G) → B` and `ℤ → B`, and let `s : B → A` be a map which is
compatible with the additions of the elements of `R(G)` and `ℤ` modulo `K`. Then the groups
`h_{s(b)}(X)`, `b ∈ B`, form a stable theory graded over `B` (`StableHomologyTheory.regrade`,
`StableCohomologyTheory.regrade`). Each group of the new theory is a single group of the given
theory; see T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 145, for the gradings over
`RO(G)` and `ℤ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

universe u v w

namespace TopComb

open PointedGSpace

/-! ### Transition maps of a family of functors -/

section Family

variable {A : Type*} [AddCommGroup A] {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]

/-- **Compatible transition maps** `h_a → h_b` of a family of functors, for all indices with
`b - a ∈ K`. -/
structure TransitionMaps (h : A → 𝒞 ⥤ 𝒟) (K : AddSubgroup A) where
  /-- The natural transformation `h_a → h_b`. -/
  θ : ∀ {a b : A}, b - a ∈ K → (h a ⟶ h b)
  θ_self : ∀ {a : A} (e : a - a ∈ K), θ e = 𝟙 _
  θ_trans : ∀ {a b c : A} (e : b - a ∈ K) (e' : c - b ∈ K) (e'' : c - a ∈ K), θ e ≫ θ e' = θ e''

namespace TransitionMaps

variable {h : A → 𝒞 ⥤ 𝒟} {K : AddSubgroup A} (Θ : TransitionMaps h K)

theorem app_comp {a b c : A} (e : b - a ∈ K) (e' : c - b ∈ K) (X : 𝒞) :
    (Θ.θ e).app X ≫ (Θ.θ e').app X =
      (Θ.θ (sub_add_sub_cancel c b a ▸ K.add_mem e' e : c - a ∈ K)).app X :=
  congrArg (fun t ↦ t.app X) (Θ.θ_trans e e' _)

/-- The transition maps as natural isomorphisms. -/
@[simps]
def iso {a b : A} (e : b - a ∈ K) : h a ≅ h b where
  hom := Θ.θ e
  inv := Θ.θ (neg_sub b a ▸ K.neg_mem e)
  hom_inv_id := (Θ.θ_trans _ _ (by rw [sub_self]; exact K.zero_mem)).trans (Θ.θ_self _)
  inv_hom_id := (Θ.θ_trans _ _ (by rw [sub_self]; exact K.zero_mem)).trans (Θ.θ_self _)

/-- The transition maps are isomorphisms. -/
theorem isIso_app {a b : A} (e : b - a ∈ K) (X : 𝒞) : IsIso ((Θ.θ e).app X) := by
  have e' : a - b ∈ K := neg_sub b a ▸ K.neg_mem e
  refine ⟨(Θ.θ e').app X, ?_, ?_⟩
  · rw [app_comp, Θ.θ_self]; rfl
  · rw [app_comp, Θ.θ_self]; rfl

/-- The transition maps for equal indices. -/
theorem eqToHom_app {a b : A} (e : a = b) (e' : h a = h b) (X : 𝒞) :
    (eqToHom e').app X = (Θ.θ (by rw [e, sub_self]; exact K.zero_mem)).app X := by
  subst e
  rw [Θ.θ_self]
  rfl

end TransitionMaps

end Family

variable {G : Type v} [Group G] [Finite G] {C : ObjectProperty (PointedGSpace.{u} G)}
  {A : Type*} [AddCommGroup A] {B : Type*} [AddCommGroup B]

/-! ### Cohomology -/

namespace StableCohomologyTheory

variable (T : StableCohomologyTheory.{u, v, w} C A)

/-- **Transition maps** `h^a → h^b`, `b - a ∈ K`, of a stable cohomology theory: natural
transformations which are compatible with each other and with the suspension maps. -/
structure Transitions (K : AddSubgroup A) extends TransitionMaps T.h K where
  σ_comm : ∀ {a b : A} (e : b - a ∈ K) (e' : b + T.ι 1 - (a + T.ι 1) ∈ K) (X) (hX),
    T.σ a X hX ≫ (θ e').app _ = (θ e).app _ ≫ T.σ b X hX
  σRep_comm : ∀ (V : ComplexRep G) {a b : A} (e : b - a ∈ K)
    (e' : b + T.ρ V.repClass - (a + T.ρ V.repClass) ∈ K) (X) (hX),
      T.σRep V a X hX ≫ (θ e').app _ = (θ e).app _ ≫ T.σRep V b X hX

variable {T} {K : AddSubgroup A} (Θ : T.Transitions K) (ρ' : repRing ℂ G →+ B) (ι' : ℤ →+ B)
  (s : B → A) (hρ : ∀ b (V : ComplexRep G), s (b + ρ' V.repClass) - (s b + T.ρ V.repClass) ∈ K)
  (hι : ∀ b, s (b + ι' 1) - (s b + T.ι 1) ∈ K)

/-- **The change of the group of degrees** of a stable cohomology theory: the theory with the groups
`h^{s(b)}(X)`, `b ∈ B`. The suspension maps are those of the given theory, followed by transition
maps. -/
def regrade : StableCohomologyTheory.{u, v, w} C B where
  h b := T.h (s b)
  ρ := ρ'
  ι := ι'
  σRep V b X hX := T.σRep V (s b) X hX ≫ (Θ.θ (hρ b V)).app _
  σRep_naturality V b X Y f hX hY := by
    rw [← Category.assoc, T.σRep_naturality V _ f hX hY, Category.assoc, Category.assoc,
      NatTrans.naturality]
  σ b X hX := T.σ (s b) X hX ≫ (Θ.θ (hι b)).app _
  σ_naturality b X Y f hX hY := by
    rw [← Category.assoc, T.σ_naturality _ f hX hY, Category.assoc, Category.assoc,
      NatTrans.naturality]
  homotopy_invariance b X Y f g h := T.homotopy_invariance _ f g h
  isIso_σ b X hX := by
    have := T.isIso_σ (s b) X hX
    have := Θ.isIso_app (hι b) (.op ⟨_, hX⟩)
    infer_instance
  exact b X Y f hf := T.exact _ f hf
  isIso_σRep V b X hX := by
    have := T.isIso_σRep V (s b) X hX
    have := Θ.isIso_app (hρ b V) (.op ⟨_, hX⟩)
    infer_instance
  σRep_prod U V b X hV hU hUV := by
    have e : s (b + ρ' V.repClass) + T.ρ U.repClass - (s b + T.ρ V.repClass + T.ρ U.repClass) ∈ K :=
      (add_sub_add_right_eq_sub _ _ (T.ρ U.repClass)).symm ▸ hρ b V
    have h1 := T.σRep_prod U V (s b) X hV hU hUV
    rw [Θ.eqToHom_app (by rw [ComplexRep.repClass_prod, map_add, add_right_comm, add_assoc])] at h1
    rw [Θ.eqToHom_app (congrArg s (by
      rw [ComplexRep.repClass_prod, map_add, add_right_comm, add_assoc]))]
    simp only [Category.assoc]
    rw [← reassoc_of% Θ.σRep_comm U (hρ b V) e, ← NatTrans.naturality, ← reassoc_of% h1,
      Θ.app_comp, Θ.app_comp, Θ.app_comp]
  σRep_twist V b X h1 hV1 hV h1V := by
    have e : s (b + ι' 1) + T.ρ V.repClass - (s b + T.ι 1 + T.ρ V.repClass) ∈ K :=
      (add_sub_add_right_eq_sub _ _ (T.ρ V.repClass)).symm ▸ hι b
    have e' : s (b + ρ' V.repClass) + T.ι 1 - (s b + T.ρ V.repClass + T.ι 1) ∈ K :=
      (add_sub_add_right_eq_sub _ _ (T.ι 1)).symm ▸ hρ b V
    have h2 := T.σRep_twist V (s b) X h1 hV1 hV h1V
    rw [Θ.eqToHom_app (add_right_comm _ _ _)] at h2
    rw [Θ.eqToHom_app (congrArg s (add_right_comm _ _ _))]
    simp only [Category.assoc]
    rw [← reassoc_of% Θ.σRep_comm V (hι b) e, ← reassoc_of% Θ.σ_comm (hρ b V) e',
      ← reassoc_of% h2]
    simp only [← NatTrans.naturality_assoc, Θ.app_comp]
  σRep_congr {U V} e he b X hU hV := by
    have h1 := T.σRep_congr e he (s b) X hU hV
    rw [Θ.eqToHom_app (by rw [ComplexRep.repClass_congr e he])] at h1
    rw [Θ.eqToHom_app (congrArg s (by rw [ComplexRep.repClass_congr e he])), ← h1]
    simp only [Category.assoc, ← NatTrans.naturality_assoc, Θ.app_comp]

/-- The transition maps `h^a → h^{s(b)}` are compatible with the suspension maps `σ`. -/
theorem regrade_σ (a : A) (b : B) (h : s b - a ∈ K) (h' : s (b + ι' 1) - (a + T.ι 1) ∈ K) (X)
    (hX) : T.σ a X hX ≫ (Θ.θ h').app _ =
      (Θ.θ h).app _ ≫ (regrade Θ ρ' ι' s hρ hι).σ b X hX := by
  have e : s b + T.ι 1 - (a + T.ι 1) ∈ K := (add_sub_add_right_eq_sub _ _ (T.ι 1)).symm ▸ h
  change _ = (Θ.θ h).app _ ≫ T.σ (s b) X hX ≫ (Θ.θ (hι b)).app _
  rw [← reassoc_of% Θ.σ_comm h e, Θ.app_comp]

theorem regrade_σ_eqToHom (a : A) (b b' : B) (h : s b - a ∈ K) (h' : s b' - (a + T.ι 1) ∈ K)
    (hb : b' = b + ι' 1) (X) (hX) :
    T.σ a X hX ≫ (Θ.θ h').app _ ≫
        (eqToHom (congrArg (regrade Θ ρ' ι' s hρ hι).h hb)).app _ =
      (Θ.θ h).app _ ≫ (regrade Θ ρ' ι' s hρ hι).σ b X hX := by
  subst hb
  exact (congrArg (T.σ a X hX ≫ ·) (Category.comp_id _)).trans
    (regrade_σ Θ ρ' ι' s hρ hι a b h h' X hX)

/-- The transition maps `h^a → h^{s(b)}` are compatible with the suspension maps `σ^V`. -/
theorem regrade_σRep (V : ComplexRep G) (a : A) (b : B) (h : s b - a ∈ K)
    (h' : s (b + ρ' V.repClass) - (a + T.ρ V.repClass) ∈ K) (X) (hX) :
    T.σRep V a X hX ≫ (Θ.θ h').app _ =
      (Θ.θ h).app _ ≫ (regrade Θ ρ' ι' s hρ hι).σRep V b X hX := by
  have e : s b + T.ρ V.repClass - (a + T.ρ V.repClass) ∈ K :=
    (add_sub_add_right_eq_sub _ _ (T.ρ V.repClass)).symm ▸ h
  change _ = (Θ.θ h).app _ ≫ T.σRep V (s b) X hX ≫ (Θ.θ (hρ b V)).app _
  rw [← reassoc_of% Θ.σRep_comm V h e, Θ.app_comp]

theorem regrade_σRep_eqToHom (V : ComplexRep G) (a : A) (b b' : B) (h : s b - a ∈ K)
    (h' : s b' - (a + T.ρ V.repClass) ∈ K) (hb : b' = b + ρ' V.repClass) (X) (hX) :
    T.σRep V a X hX ≫ (Θ.θ h').app _ ≫
        (eqToHom (congrArg (regrade Θ ρ' ι' s hρ hι).h hb)).app _ =
      (Θ.θ h).app _ ≫ (regrade Θ ρ' ι' s hρ hι).σRep V b X hX := by
  subst hb
  exact (congrArg (T.σRep V a X hX ≫ ·) (Category.comp_id _)).trans
    (regrade_σRep Θ ρ' ι' s hρ hι V a b h h' X hX)

end StableCohomologyTheory

/-! ### Homology -/

namespace StableHomologyTheory

variable (T : StableHomologyTheory.{u, v, w} C A)

/-- **Transition maps** `h_a → h_b`, `b - a ∈ K`, of a stable homology theory: natural
transformations which are compatible with each other and with the suspension maps. -/
structure Transitions (K : AddSubgroup A) extends TransitionMaps T.h K where
  σ_comm : ∀ {a b : A} (e : b - a ∈ K) (e' : b + T.ι 1 - (a + T.ι 1) ∈ K) (X) (hX),
    T.σ a X hX ≫ (θ e').app _ = (θ e).app _ ≫ T.σ b X hX
  σRep_comm : ∀ (V : ComplexRep G) {a b : A} (e : b - a ∈ K)
    (e' : b + T.ρ V.repClass - (a + T.ρ V.repClass) ∈ K) (X) (hX),
      T.σRep V a X hX ≫ (θ e').app _ = (θ e).app _ ≫ T.σRep V b X hX

variable {T} {K : AddSubgroup A} (Θ : T.Transitions K) (ρ' : repRing ℂ G →+ B) (ι' : ℤ →+ B)
  (s : B → A) (hρ : ∀ b (V : ComplexRep G), s (b + ρ' V.repClass) - (s b + T.ρ V.repClass) ∈ K)
  (hι : ∀ b, s (b + ι' 1) - (s b + T.ι 1) ∈ K)

/-- **The change of the group of degrees** of a stable homology theory: the theory with the groups
`h_{s(b)}(X)`, `b ∈ B`. The suspension maps are those of the given theory, followed by transition
maps. -/
def regrade : StableHomologyTheory.{u, v, w} C B where
  h b := T.h (s b)
  ρ := ρ'
  ι := ι'
  σRep V b X hX := T.σRep V (s b) X hX ≫ (Θ.θ (hρ b V)).app _
  σRep_naturality V b X Y f hX hY := by
    rw [← Category.assoc, T.σRep_naturality V _ f hX hY, Category.assoc, Category.assoc,
      NatTrans.naturality]
  σ b X hX := T.σ (s b) X hX ≫ (Θ.θ (hι b)).app _
  σ_naturality b X Y f hX hY := by
    rw [← Category.assoc, T.σ_naturality _ f hX hY, Category.assoc, Category.assoc,
      NatTrans.naturality]
  homotopy_invariance b X Y f g h := T.homotopy_invariance _ f g h
  isIso_σ b X hX := by
    have := T.isIso_σ (s b) X hX
    have := Θ.isIso_app (hι b) ⟨_, hX⟩
    infer_instance
  exact b X Y f hf := T.exact _ f hf
  isIso_σRep V b X hX := by
    have := T.isIso_σRep V (s b) X hX
    have := Θ.isIso_app (hρ b V) ⟨_, hX⟩
    infer_instance
  σRep_prod U V b X hV hU hUV := by
    have e : s (b + ρ' V.repClass) + T.ρ U.repClass - (s b + T.ρ V.repClass + T.ρ U.repClass) ∈ K :=
      (add_sub_add_right_eq_sub _ _ (T.ρ U.repClass)).symm ▸ hρ b V
    have h1 := T.σRep_prod U V (s b) X hV hU hUV
    rw [Θ.eqToHom_app (by rw [ComplexRep.repClass_prod, map_add, add_right_comm, add_assoc])] at h1
    rw [Θ.eqToHom_app (congrArg s (by
      rw [ComplexRep.repClass_prod, map_add, add_right_comm, add_assoc])), ← h1]
    simp only [Category.assoc]
    rw [← reassoc_of% Θ.σRep_comm U (hρ b V) e]
    simp only [← NatTrans.naturality_assoc, Θ.app_comp]
  σRep_twist V b X h1 hV1 hV h1V := by
    have e : s (b + ι' 1) + T.ρ V.repClass - (s b + T.ι 1 + T.ρ V.repClass) ∈ K :=
      (add_sub_add_right_eq_sub _ _ (T.ρ V.repClass)).symm ▸ hι b
    have e' : s (b + ρ' V.repClass) + T.ι 1 - (s b + T.ρ V.repClass + T.ι 1) ∈ K :=
      (add_sub_add_right_eq_sub _ _ (T.ι 1)).symm ▸ hρ b V
    have h2 := T.σRep_twist V (s b) X h1 hV1 hV h1V
    rw [Θ.eqToHom_app (add_right_comm _ _ _)] at h2
    rw [Θ.eqToHom_app (congrArg s (add_right_comm _ _ _))]
    simp only [Category.assoc]
    rw [← reassoc_of% Θ.σRep_comm V (hι b) e, ← reassoc_of% Θ.σ_comm (hρ b V) e',
      reassoc_of% h2]
    simp only [← NatTrans.naturality_assoc, Θ.app_comp]
  σRep_congr {U V} e he b X hU hV := by
    have h1 := T.σRep_congr e he (s b) X hU hV
    rw [Θ.eqToHom_app (by rw [ComplexRep.repClass_congr e he])] at h1
    rw [Θ.eqToHom_app (congrArg s (by rw [ComplexRep.repClass_congr e he])), ← h1]
    simp only [Category.assoc, ← NatTrans.naturality_assoc, Θ.app_comp]

/-- The transition maps `h_a → h_{s(b)}` are compatible with the suspension maps `σ`. -/
theorem regrade_σ (a : A) (b : B) (h : s b - a ∈ K) (h' : s (b + ι' 1) - (a + T.ι 1) ∈ K) (X)
    (hX) : T.σ a X hX ≫ (Θ.θ h').app _ =
      (Θ.θ h).app _ ≫ (regrade Θ ρ' ι' s hρ hι).σ b X hX := by
  have e : s b + T.ι 1 - (a + T.ι 1) ∈ K := (add_sub_add_right_eq_sub _ _ (T.ι 1)).symm ▸ h
  change _ = (Θ.θ h).app _ ≫ T.σ (s b) X hX ≫ (Θ.θ (hι b)).app _
  rw [← reassoc_of% Θ.σ_comm h e, Θ.app_comp]

theorem regrade_σ_eqToHom (a : A) (b b' : B) (h : s b - a ∈ K) (h' : s b' - (a + T.ι 1) ∈ K)
    (hb : b' = b + ι' 1) (X) (hX) :
    T.σ a X hX ≫ (Θ.θ h').app _ ≫
        (eqToHom (congrArg (regrade Θ ρ' ι' s hρ hι).h hb)).app _ =
      (Θ.θ h).app _ ≫ (regrade Θ ρ' ι' s hρ hι).σ b X hX := by
  subst hb
  exact (congrArg (T.σ a X hX ≫ ·) (Category.comp_id _)).trans
    (regrade_σ Θ ρ' ι' s hρ hι a b h h' X hX)

/-- The transition maps `h_a → h_{s(b)}` are compatible with the suspension maps `σ^V`. -/
theorem regrade_σRep (V : ComplexRep G) (a : A) (b : B) (h : s b - a ∈ K)
    (h' : s (b + ρ' V.repClass) - (a + T.ρ V.repClass) ∈ K) (X) (hX) :
    T.σRep V a X hX ≫ (Θ.θ h').app _ =
      (Θ.θ h).app _ ≫ (regrade Θ ρ' ι' s hρ hι).σRep V b X hX := by
  have e : s b + T.ρ V.repClass - (a + T.ρ V.repClass) ∈ K :=
    (add_sub_add_right_eq_sub _ _ (T.ρ V.repClass)).symm ▸ h
  change _ = (Θ.θ h).app _ ≫ T.σRep V (s b) X hX ≫ (Θ.θ (hρ b V)).app _
  rw [← reassoc_of% Θ.σRep_comm V h e, Θ.app_comp]

theorem regrade_σRep_eqToHom (V : ComplexRep G) (a : A) (b b' : B) (h : s b - a ∈ K)
    (h' : s b' - (a + T.ρ V.repClass) ∈ K) (hb : b' = b + ρ' V.repClass) (X) (hX) :
    T.σRep V a X hX ≫ (Θ.θ h').app _ ≫
        (eqToHom (congrArg (regrade Θ ρ' ι' s hρ hι).h hb)).app _ =
      (Θ.θ h).app _ ≫ (regrade Θ ρ' ι' s hρ hι).σRep V b X hX := by
  subst hb
  exact (congrArg (T.σRep V a X hX ≫ ·) (Category.comp_id _)).trans
    (regrade_σRep Θ ρ' ι' s hρ hι V a b h h' X hX)

end StableHomologyTheory

end TopComb
