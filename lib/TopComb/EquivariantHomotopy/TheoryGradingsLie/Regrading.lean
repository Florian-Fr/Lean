module

public import TopComb.EquivariantHomotopy.CohomotopyProducts.Regrading
public import TopComb.EquivariantHomotopy.StableTheoryLie.Theories

/-!
# Theories over a class of representations with a smaller group of degrees

Let `𝒜` be a class of complex representations of a group `G`, and let `h` be a stable equivariant
homology or cohomology theory over `𝒜` which is graded over an abelian group `A`. Let `K` be a
subgroup of `A`. Suppose that for all degrees `a` and `b` with `b - a ∈ K` there are natural
transformations `h_a → h_b` which are compatible with each other and with the suspension
isomorphisms (`StableHomologyTheoryOver.Transitions`, `StableCohomologyTheoryOver.Transitions`). Let
`B` be an abelian group with homomorphisms `R(G) → B` and `ℤ → B`, and let `s : B → A` be a map
which is compatible with the additions of the elements of `R(G)` and `ℤ` modulo `K`. Then the groups
`h_{s(b)}(X)`, `b ∈ B`, form a stable theory graded over `B` (`StableHomologyTheoryOver.regrade`,
`StableCohomologyTheoryOver.regrade`). Each group of the new theory is a single group of the given
theory; see T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 145, for the gradings over
`RO(G)` and `ℤ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

universe u v w

namespace TopComb

open PointedGSpace AdmissibleReps

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G}
  {C : ObjectProperty (PointedGSpace.{u} G)}
  {A : Type*} [AddCommGroup A] {B : Type*} [AddCommGroup B]

/-! ### Cohomology -/

namespace StableCohomologyTheoryOver

variable (T : StableCohomologyTheoryOver.{u, v, w} 𝒜 C A)

/-- **Transition maps** `h^a → h^b`, `b - a ∈ K`, of a stable cohomology theory: natural
transformations which are compatible with each other and with the suspension maps. -/
structure Transitions (K : AddSubgroup A) extends TransitionMaps T.h K where
  σ_comm : ∀ {a b : A} (e : b - a ∈ K) (e' : b + T.ι 1 - (a + T.ι 1) ∈ K) (X) (hX),
    T.σ a X hX ≫ (θ e').app _ = (θ e).app _ ≫ T.σ b X hX
  σRep_comm : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) {a b : A} (e : b - a ∈ K)
    (e' : b + T.ρ (classOf hV) - (a + T.ρ (classOf hV)) ∈ K) (X) (hX),
      T.σRep V hV a X hX ≫ (θ e').app _ = (θ e).app _ ≫ T.σRep V hV b X hX

variable {T} {K : AddSubgroup A} (Θ : T.Transitions K) (ρ' : 𝒜.RepGroup →+ B) (ι' : ℤ →+ B)
  (s : B → A) (hρ : ∀ b (V : ComplexRep G) (hV : V ∈ 𝒜),
    s (b + ρ' (classOf hV)) - (s b + T.ρ (classOf hV)) ∈ K)
  (hι : ∀ b, s (b + ι' 1) - (s b + T.ι 1) ∈ K)

/-- **The change of the group of degrees** of a stable cohomology theory: the theory with the groups
`h^{s(b)}(X)`, `b ∈ B`. The suspension maps are those of the given theory, followed by transition
maps. -/
def regrade : StableCohomologyTheoryOver.{u, v, w} 𝒜 C B where
  h b := T.h (s b)
  ρ := ρ'
  ι := ι'
  σRep V hV b X hX := T.σRep V hV (s b) X hX ≫ (Θ.θ (hρ b V hV)).app _
  σRep_naturality V hV b X Y f hX hY := by
    rw [← Category.assoc, T.σRep_naturality V hV _ f hX hY, Category.assoc, Category.assoc,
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
  isIso_σRep V hV b X hX := by
    have := T.isIso_σRep V hV (s b) X hX
    have := Θ.isIso_app (hρ b V hV) (.op ⟨_, hX⟩)
    infer_instance
  σRep_prod U V hU hV b X h1' h2' h3' := by
    have e : s (b + ρ' (classOf hV)) + T.ρ (classOf hU) -
        (s b + T.ρ (classOf hV) + T.ρ (classOf hU)) ∈ K :=
      (add_sub_add_right_eq_sub _ _ (T.ρ (classOf hU))).symm ▸ hρ b V hV
    have h1 := T.σRep_prod U V hU hV (s b) X h1' h2' h3'
    rw [Θ.eqToHom_app (by rw [classOf_prod hU hV (prod_mem hU hV), map_add, add_right_comm,
      add_assoc])] at h1
    rw [Θ.eqToHom_app (congrArg s (by
      rw [classOf_prod hU hV (prod_mem hU hV), map_add, add_right_comm, add_assoc]))]
    simp only [Category.assoc]
    rw [← reassoc_of% Θ.σRep_comm U hU (hρ b V hV) e, ← NatTrans.naturality, ← reassoc_of% h1,
      Θ.app_comp, Θ.app_comp, Θ.app_comp]
  σRep_twist V hV b X h1' h2' h3' h4' := by
    have e : s (b + ι' 1) + T.ρ (classOf hV) - (s b + T.ι 1 + T.ρ (classOf hV)) ∈ K :=
      (add_sub_add_right_eq_sub _ _ (T.ρ (classOf hV))).symm ▸ hι b
    have e' : s (b + ρ' (classOf hV)) + T.ι 1 - (s b + T.ρ (classOf hV) + T.ι 1) ∈ K :=
      (add_sub_add_right_eq_sub _ _ (T.ι 1)).symm ▸ hρ b V hV
    have h2 := T.σRep_twist V hV (s b) X h1' h2' h3' h4'
    rw [Θ.eqToHom_app (add_right_comm _ _ _)] at h2
    rw [Θ.eqToHom_app (congrArg s (add_right_comm _ _ _))]
    simp only [Category.assoc]
    rw [← reassoc_of% Θ.σRep_comm V hV (hι b) e, ← reassoc_of% Θ.σ_comm (hρ b V hV) e',
      ← reassoc_of% h2]
    simp only [← NatTrans.naturality_assoc, Θ.app_comp]
  σRep_congr {U V} e he hU hV b X h1' h2' := by
    have h1 := T.σRep_congr e he hU hV (s b) X h1' h2'
    rw [Θ.eqToHom_app (by rw [classOf_congr ⟨e, he⟩ hU hV])] at h1
    rw [Θ.eqToHom_app (congrArg s (by rw [classOf_congr ⟨e, he⟩ hU hV])), ← h1]
    simp only [Category.assoc, ← NatTrans.naturality_assoc, Θ.app_comp]

/-- The transition maps `h^a → h^{s(b)}` are compatible with the suspension maps `σ`. -/
theorem regrade_σ (a : A) (b : B) (h : s b - a ∈ K) (h' : s (b + ι' 1) - (a + T.ι 1) ∈ K) (X)
    (hX) : T.σ a X hX ≫ (Θ.θ h').app _ =
      (Θ.θ h).app _ ≫ (regrade Θ ρ' ι' s hρ hι).σ b X hX := by
  have e : s b + T.ι 1 - (a + T.ι 1) ∈ K := (add_sub_add_right_eq_sub _ _ (T.ι 1)).symm ▸ h
  change _ = (Θ.θ h).app _ ≫ T.σ (s b) X hX ≫ (Θ.θ (hι b)).app _
  rw [← reassoc_of% Θ.σ_comm h e, Θ.app_comp]

/-- The compatibility of the transition maps with the suspension maps `σ`, for a degree which is
equal to `b + ι'(1)`. -/
theorem regrade_σ_eqToHom (a : A) (b b' : B) (h : s b - a ∈ K) (h' : s b' - (a + T.ι 1) ∈ K)
    (hb : b' = b + ι' 1) (X) (hX) :
    T.σ a X hX ≫ (Θ.θ h').app _ ≫
        (eqToHom (congrArg (regrade Θ ρ' ι' s hρ hι).h hb)).app _ =
      (Θ.θ h).app _ ≫ (regrade Θ ρ' ι' s hρ hι).σ b X hX := by
  subst hb
  exact (congrArg (T.σ a X hX ≫ ·) (Category.comp_id _)).trans
    (regrade_σ Θ ρ' ι' s hρ hι a b h h' X hX)

/-- The transition maps `h^a → h^{s(b)}` are compatible with the suspension maps `σ^V`. -/
theorem regrade_σRep (V : ComplexRep G) (hV : V ∈ 𝒜) (a : A) (b : B) (h : s b - a ∈ K)
    (h' : s (b + ρ' (classOf hV)) - (a + T.ρ (classOf hV)) ∈ K) (X) (hX) :
    T.σRep V hV a X hX ≫ (Θ.θ h').app _ =
      (Θ.θ h).app _ ≫ (regrade Θ ρ' ι' s hρ hι).σRep V hV b X hX := by
  have e : s b + T.ρ (classOf hV) - (a + T.ρ (classOf hV)) ∈ K :=
    (add_sub_add_right_eq_sub _ _ (T.ρ (classOf hV))).symm ▸ h
  change _ = (Θ.θ h).app _ ≫ T.σRep V hV (s b) X hX ≫ (Θ.θ (hρ b V hV)).app _
  rw [← reassoc_of% Θ.σRep_comm V hV h e, Θ.app_comp]

/-- The compatibility of the transition maps with the suspension maps `σ^V`, for a degree which is
equal to `b + ρ'(V)`. -/
theorem regrade_σRep_eqToHom (V : ComplexRep G) (hV : V ∈ 𝒜) (a : A) (b b' : B) (h : s b - a ∈ K)
    (h' : s b' - (a + T.ρ (classOf hV)) ∈ K) (hb : b' = b + ρ' (classOf hV)) (X) (hX) :
    T.σRep V hV a X hX ≫ (Θ.θ h').app _ ≫
        (eqToHom (congrArg (regrade Θ ρ' ι' s hρ hι).h hb)).app _ =
      (Θ.θ h).app _ ≫ (regrade Θ ρ' ι' s hρ hι).σRep V hV b X hX := by
  subst hb
  exact (congrArg (T.σRep V hV a X hX ≫ ·) (Category.comp_id _)).trans
    (regrade_σRep Θ ρ' ι' s hρ hι V hV a b h h' X hX)

end StableCohomologyTheoryOver

/-! ### Homology -/

namespace StableHomologyTheoryOver

variable (T : StableHomologyTheoryOver.{u, v, w} 𝒜 C A)

/-- **Transition maps** `h_a → h_b`, `b - a ∈ K`, of a stable homology theory: natural
transformations which are compatible with each other and with the suspension maps. -/
structure Transitions (K : AddSubgroup A) extends TransitionMaps T.h K where
  σ_comm : ∀ {a b : A} (e : b - a ∈ K) (e' : b + T.ι 1 - (a + T.ι 1) ∈ K) (X) (hX),
    T.σ a X hX ≫ (θ e').app _ = (θ e).app _ ≫ T.σ b X hX
  σRep_comm : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) {a b : A} (e : b - a ∈ K)
    (e' : b + T.ρ (classOf hV) - (a + T.ρ (classOf hV)) ∈ K) (X) (hX),
      T.σRep V hV a X hX ≫ (θ e').app _ = (θ e).app _ ≫ T.σRep V hV b X hX

variable {T} {K : AddSubgroup A} (Θ : T.Transitions K) (ρ' : 𝒜.RepGroup →+ B) (ι' : ℤ →+ B)
  (s : B → A) (hρ : ∀ b (V : ComplexRep G) (hV : V ∈ 𝒜),
    s (b + ρ' (classOf hV)) - (s b + T.ρ (classOf hV)) ∈ K)
  (hι : ∀ b, s (b + ι' 1) - (s b + T.ι 1) ∈ K)

/-- **The change of the group of degrees** of a stable homology theory: the theory with the groups
`h_{s(b)}(X)`, `b ∈ B`. The suspension maps are those of the given theory, followed by transition
maps. -/
def regrade : StableHomologyTheoryOver.{u, v, w} 𝒜 C B where
  h b := T.h (s b)
  ρ := ρ'
  ι := ι'
  σRep V hV b X hX := T.σRep V hV (s b) X hX ≫ (Θ.θ (hρ b V hV)).app _
  σRep_naturality V hV b X Y f hX hY := by
    rw [← Category.assoc, T.σRep_naturality V hV _ f hX hY, Category.assoc, Category.assoc,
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
  isIso_σRep V hV b X hX := by
    have := T.isIso_σRep V hV (s b) X hX
    have := Θ.isIso_app (hρ b V hV) ⟨_, hX⟩
    infer_instance
  σRep_prod U V hU hV b X h1' h2' h3' := by
    have e : s (b + ρ' (classOf hV)) + T.ρ (classOf hU) -
        (s b + T.ρ (classOf hV) + T.ρ (classOf hU)) ∈ K :=
      (add_sub_add_right_eq_sub _ _ (T.ρ (classOf hU))).symm ▸ hρ b V hV
    have h1 := T.σRep_prod U V hU hV (s b) X h1' h2' h3'
    rw [Θ.eqToHom_app (by rw [classOf_prod hU hV (prod_mem hU hV), map_add, add_right_comm,
      add_assoc])] at h1
    rw [Θ.eqToHom_app (congrArg s (by
      rw [classOf_prod hU hV (prod_mem hU hV), map_add, add_right_comm, add_assoc])), ← h1]
    simp only [Category.assoc]
    rw [← reassoc_of% Θ.σRep_comm U hU (hρ b V hV) e]
    simp only [← NatTrans.naturality_assoc, Θ.app_comp]
  σRep_twist V hV b X h1' h2' h3' h4' := by
    have e : s (b + ι' 1) + T.ρ (classOf hV) - (s b + T.ι 1 + T.ρ (classOf hV)) ∈ K :=
      (add_sub_add_right_eq_sub _ _ (T.ρ (classOf hV))).symm ▸ hι b
    have e' : s (b + ρ' (classOf hV)) + T.ι 1 - (s b + T.ρ (classOf hV) + T.ι 1) ∈ K :=
      (add_sub_add_right_eq_sub _ _ (T.ι 1)).symm ▸ hρ b V hV
    have h2 := T.σRep_twist V hV (s b) X h1' h2' h3' h4'
    rw [Θ.eqToHom_app (add_right_comm _ _ _)] at h2
    rw [Θ.eqToHom_app (congrArg s (add_right_comm _ _ _))]
    simp only [Category.assoc]
    rw [← reassoc_of% Θ.σRep_comm V hV (hι b) e, ← reassoc_of% Θ.σ_comm (hρ b V hV) e',
      reassoc_of% h2]
    simp only [← NatTrans.naturality_assoc, Θ.app_comp]
  σRep_congr {U V} e he hU hV b X h1' h2' := by
    have h1 := T.σRep_congr e he hU hV (s b) X h1' h2'
    rw [Θ.eqToHom_app (by rw [classOf_congr ⟨e, he⟩ hU hV])] at h1
    rw [Θ.eqToHom_app (congrArg s (by rw [classOf_congr ⟨e, he⟩ hU hV])), ← h1]
    simp only [Category.assoc, ← NatTrans.naturality_assoc, Θ.app_comp]

/-- The transition maps `h_a → h_{s(b)}` are compatible with the suspension maps `σ`. -/
theorem regrade_σ (a : A) (b : B) (h : s b - a ∈ K) (h' : s (b + ι' 1) - (a + T.ι 1) ∈ K) (X)
    (hX) : T.σ a X hX ≫ (Θ.θ h').app _ =
      (Θ.θ h).app _ ≫ (regrade Θ ρ' ι' s hρ hι).σ b X hX := by
  have e : s b + T.ι 1 - (a + T.ι 1) ∈ K := (add_sub_add_right_eq_sub _ _ (T.ι 1)).symm ▸ h
  change _ = (Θ.θ h).app _ ≫ T.σ (s b) X hX ≫ (Θ.θ (hι b)).app _
  rw [← reassoc_of% Θ.σ_comm h e, Θ.app_comp]

/-- The compatibility of the transition maps with the suspension maps `σ`, for a degree which is
equal to `b + ι'(1)`. -/
theorem regrade_σ_eqToHom (a : A) (b b' : B) (h : s b - a ∈ K) (h' : s b' - (a + T.ι 1) ∈ K)
    (hb : b' = b + ι' 1) (X) (hX) :
    T.σ a X hX ≫ (Θ.θ h').app _ ≫
        (eqToHom (congrArg (regrade Θ ρ' ι' s hρ hι).h hb)).app _ =
      (Θ.θ h).app _ ≫ (regrade Θ ρ' ι' s hρ hι).σ b X hX := by
  subst hb
  exact (congrArg (T.σ a X hX ≫ ·) (Category.comp_id _)).trans
    (regrade_σ Θ ρ' ι' s hρ hι a b h h' X hX)

/-- The transition maps `h_a → h_{s(b)}` are compatible with the suspension maps `σ^V`. -/
theorem regrade_σRep (V : ComplexRep G) (hV : V ∈ 𝒜) (a : A) (b : B) (h : s b - a ∈ K)
    (h' : s (b + ρ' (classOf hV)) - (a + T.ρ (classOf hV)) ∈ K) (X) (hX) :
    T.σRep V hV a X hX ≫ (Θ.θ h').app _ =
      (Θ.θ h).app _ ≫ (regrade Θ ρ' ι' s hρ hι).σRep V hV b X hX := by
  have e : s b + T.ρ (classOf hV) - (a + T.ρ (classOf hV)) ∈ K :=
    (add_sub_add_right_eq_sub _ _ (T.ρ (classOf hV))).symm ▸ h
  change _ = (Θ.θ h).app _ ≫ T.σRep V hV (s b) X hX ≫ (Θ.θ (hρ b V hV)).app _
  rw [← reassoc_of% Θ.σRep_comm V hV h e, Θ.app_comp]

/-- The compatibility of the transition maps with the suspension maps `σ^V`, for a degree which is
equal to `b + ρ'(V)`. -/
theorem regrade_σRep_eqToHom (V : ComplexRep G) (hV : V ∈ 𝒜) (a : A) (b b' : B) (h : s b - a ∈ K)
    (h' : s b' - (a + T.ρ (classOf hV)) ∈ K) (hb : b' = b + ρ' (classOf hV)) (X) (hX) :
    T.σRep V hV a X hX ≫ (Θ.θ h').app _ ≫
        (eqToHom (congrArg (regrade Θ ρ' ι' s hρ hι).h hb)).app _ =
      (Θ.θ h).app _ ≫ (regrade Θ ρ' ι' s hρ hι).σRep V hV b X hX := by
  subst hb
  exact (congrArg (T.σRep V hV a X hX ≫ ·) (Category.comp_id _)).trans
    (regrade_σRep Θ ρ' ι' s hρ hι V hV a b h h' X hX)

end StableHomologyTheoryOver

end TopComb
