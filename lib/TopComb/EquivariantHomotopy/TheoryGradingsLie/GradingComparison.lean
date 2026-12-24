module

public import TopComb.EquivariantHomotopy.CohomotopyProducts.RealGradings
public import TopComb.EquivariantHomotopy.TheoryGradingsLie.Regrading

/-!
# Theories over a class of representations, graded over a quotient of the group of degrees

Let `𝒜` be a class of complex representations of a group `G`, let `h` be a stable equivariant
homology or cohomology theory over `𝒜` which is graded over an abelian group `A`, and let
`π : A → B` be a homomorphism. A theory `h'` graded over `B` has *the same groups as `h` along `π`*
if there are natural isomorphisms `h_a ≅ h'_{π(a)}` which are compatible with all suspension
isomorphisms (`StableHomologyTheoryOver.Comparison`, `StableCohomologyTheoryOver.Comparison`).

* `StableHomologyTheoryOver.exists_comparison_iff`,
  `StableCohomologyTheoryOver.exists_comparison_iff`: such a theory `h'` exists if and only if there
  are compatible transition maps `h_a → h_b` for all degrees with `π(a) = π(b)`.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II (6.8) and p. 145.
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

/-- **The comparison of two stable cohomology theories** `h` and `h'` which are graded over `A` and
`B`, along a homomorphism `π : A → B` which is compatible with the homomorphisms from `R(G)` and
`ℤ`: natural isomorphisms `h^a ≅ h'^{π(a)}` which are compatible with all suspension isomorphisms.
-/
structure Comparison (T : StableCohomologyTheoryOver.{u, v, w} 𝒜 C A)
    (T' : StableCohomologyTheoryOver.{u, v, w} 𝒜 C B) (π : A →+ B) where
  /-- The natural isomorphism `h^a ≅ h'^{π(a)}`. -/
  θ : ∀ a, T.h a ≅ T'.h (π a)
  ρ_eq : T'.ρ = π.comp T.ρ
  ι_eq : T'.ι = π.comp T.ι
  σ_comm : ∀ (a : A) (X) (hX) (h : π (a + T.ι 1) = π a + T'.ι 1),
    T.σ a X hX ≫ (θ (a + T.ι 1)).hom.app _ ≫ (eqToHom (congrArg T'.h h)).app _ =
      (θ a).hom.app _ ≫ T'.σ (π a) X hX
  σRep_comm : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) (a : A) (X) (hX)
    (h : π (a + T.ρ (classOf hV)) = π a + T'.ρ (classOf hV)),
      T.σRep V hV a X hX ≫ (θ (a + T.ρ (classOf hV))).hom.app _ ≫
        (eqToHom (congrArg T'.h h)).app _ = (θ a).hom.app _ ≫ T'.σRep V hV (π a) X hX

section

variable (T : StableCohomologyTheoryOver.{u, v, w} 𝒜 C B)

/-- The suspension maps `σ` commute with the identifications of equal degrees. -/
theorem σ_eqToHom {a b : B} (e : a = b) (X) (hX) :
    T.σ a X hX ≫ (eqToHom (congrArg (fun a ↦ T.h (a + T.ι 1)) e)).app _ =
      (eqToHom (congrArg T.h e)).app _ ≫ T.σ b X hX := by
  subst e
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The suspension maps `σ^V` commute with the identifications of equal degrees. -/
theorem σRep_eqToHom {V : ComplexRep G} (hV : V ∈ 𝒜) {a b : B} (e : a = b) (X) (hX) :
    T.σRep V hV a X hX ≫ (eqToHom (congrArg (fun a ↦ T.h (a + T.ρ (classOf hV))) e)).app _ =
      (eqToHom (congrArg T.h e)).app _ ≫ T.σRep V hV b X hX := by
  subst e
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end

namespace Comparison

variable {T : StableCohomologyTheoryOver.{u, v, w} 𝒜 C A}
  {T' : StableCohomologyTheoryOver.{u, v, w} 𝒜 C B} {π : A →+ B}
  (Φ : T.Comparison T' π)

/-- Degrees whose difference is in the kernel of `π` have the same image. -/
theorem map_eq {a b : A} (e : b - a ∈ π.ker) : π a = π b := by
  rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at e
  exact e.symm

/-- The composite `h^a ≅ h'^{π(a)} = h'^{π(b)} ≅ h^b` for degrees with `π(a) = π(b)`. -/
def transition {a b : A} (e : b - a ∈ π.ker) : T.h a ⟶ T.h b :=
  (Φ.θ a).hom ≫ eqToHom (congrArg T'.h (map_eq e)) ≫ (Φ.θ b).inv

/-- The transition maps of a comparison are compatible with its isomorphisms. -/
theorem transition_app_comp {a b : A} (e : b - a ∈ π.ker) (X) :
    (Φ.transition e).app X ≫ (Φ.θ b).hom.app X =
      (Φ.θ a).hom.app X ≫ (eqToHom (congrArg T'.h (map_eq e))).app X := by
  have h : Φ.transition e ≫ (Φ.θ b).hom =
      (Φ.θ a).hom ≫ eqToHom (congrArg T'.h (map_eq e)) := by
    rw [transition, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun t ↦ t.app X) h

/-- **The transition maps of a comparison** with a theory which is graded over `B`: the composites
`h^a ≅ h'^{π(a)} = h'^{π(b)} ≅ h^b`. -/
def transitions : T.Transitions π.ker where
  θ e := Φ.transition e
  θ_self e := by simp [transition]
  θ_trans e e' e'' := by simp [transition]
  σ_comm {a b} e e' X hX := by
    have h : ∀ a, π (a + T.ι 1) = π a + T'.ι 1 := fun a ↦ by rw [map_add, Φ.ι_eq]; rfl
    rw [← cancel_mono ((Φ.θ (b + T.ι 1)).hom.app _), Category.assoc, transition_app_comp,
      ← cancel_mono ((eqToHom (congrArg T'.h (h b))).app _)]
    simp only [Category.assoc]
    rw [Φ.σ_comm b X hX (h b), ← Category.assoc ((Φ.transition e).app _),
      transition_app_comp,
      Category.assoc, ← T'.σ_eqToHom (map_eq e), ← Category.assoc ((Φ.θ a).hom.app _),
      ← Φ.σ_comm a X hX (h a)]
    simp only [Category.assoc, ← NatTrans.comp_app, eqToHom_trans]
  σRep_comm V hV {a b} e e' X hX := by
    have h : ∀ a, π (a + T.ρ (classOf hV)) = π a + T'.ρ (classOf hV) := fun a ↦ by
      rw [map_add, Φ.ρ_eq]; rfl
    rw [← cancel_mono ((Φ.θ (b + T.ρ (classOf hV))).hom.app _), Category.assoc, transition_app_comp,
      ← cancel_mono ((eqToHom (congrArg T'.h (h b))).app _)]
    simp only [Category.assoc]
    rw [Φ.σRep_comm V hV b X hX (h b), ← Category.assoc ((Φ.transition e).app _),
      transition_app_comp,
      Category.assoc, ← T'.σRep_eqToHom hV (map_eq e), ← Category.assoc ((Φ.θ a).hom.app _),
      ← Φ.σRep_comm V hV a X hX (h a)]
    simp only [Category.assoc, ← NatTrans.comp_app, eqToHom_trans]

end Comparison

variable {T : StableCohomologyTheoryOver.{u, v, w} 𝒜 C A} {π : A →+ B}
  (Θ : T.Transitions π.ker) (s : B → A)
  (hs : ∀ c a, s (c + π a) - (s c + a) ∈ π.ker) (hs' : ∀ a, π (s (π a)) = π a)

/-- **The theory graded over `B`** which belongs to compatible transition maps `h^a → h^b`,
`π(a) = π(b)`, and to a map `s : B → A` which is compatible with the addition of elements of `A`
modulo the kernel of `π`. Its groups are the groups `h^{s(b)}(X)`. -/
def Transitions.pushforward : StableCohomologyTheoryOver.{u, v, w} 𝒜 C B :=
  regrade Θ (π.comp T.ρ) (π.comp T.ι) s (fun c _ _ ↦ hs c _) fun c ↦ hs c _

/-- The theory `h` and the theory graded over `B` have the same groups along `π`. -/
def Transitions.comparison : T.Comparison (Θ.pushforward s hs) π where
  θ a := Θ.iso (by rw [AddMonoidHom.mem_ker, map_sub, hs', sub_self])
  ρ_eq := rfl
  ι_eq := rfl
  σ_comm a X hX h := regrade_σ_eqToHom Θ _ _ _ _ _ a _ _ _ _ h X hX
  σRep_comm V hV a X hX h := regrade_σRep_eqToHom Θ _ _ _ _ _ V hV a _ _ _ _ h X hX

/-- **Theories with single groups along a homomorphism `π : A → B`**: there is a cohomology theory
graded over `B` which has the same groups as `h` along `π` if and only if there are transition maps
`h^a → h^b` for all degrees with `π(a) = π(b)` which are compatible with each other and with the
suspension isomorphisms. The groups of the theory over `B` can be chosen among the groups of
`h`. -/
theorem exists_comparison_iff :
    (∃ T' : StableCohomologyTheoryOver.{u, v, w} 𝒜 C B, Nonempty (T.Comparison T' π)) ↔
      Nonempty (T.Transitions π.ker) := by
  refine ⟨fun ⟨_, ⟨Φ⟩⟩ ↦ ⟨Φ.transitions⟩, fun ⟨Θ⟩ ↦ ?_⟩
  obtain ⟨s, hs, hs'⟩ := exists_degreeMap π
  exact ⟨Θ.pushforward s hs, ⟨Θ.comparison s hs hs'⟩⟩

end StableCohomologyTheoryOver

/-! ### Homology -/

namespace StableHomologyTheoryOver

/-- **The comparison of two stable homology theories** `h` and `h'` which are graded over `A` and
`B`, along a homomorphism `π : A → B` which is compatible with the homomorphisms from `R(G)` and
`ℤ`: natural isomorphisms `h_a ≅ h'_{π(a)}` which are compatible with all suspension isomorphisms.
-/
structure Comparison (T : StableHomologyTheoryOver.{u, v, w} 𝒜 C A)
    (T' : StableHomologyTheoryOver.{u, v, w} 𝒜 C B) (π : A →+ B) where
  /-- The natural isomorphism `h_a ≅ h'_{π(a)}`. -/
  θ : ∀ a, T.h a ≅ T'.h (π a)
  ρ_eq : T'.ρ = π.comp T.ρ
  ι_eq : T'.ι = π.comp T.ι
  σ_comm : ∀ (a : A) (X) (hX) (h : π (a + T.ι 1) = π a + T'.ι 1),
    T.σ a X hX ≫ (θ (a + T.ι 1)).hom.app _ ≫ (eqToHom (congrArg T'.h h)).app _ =
      (θ a).hom.app _ ≫ T'.σ (π a) X hX
  σRep_comm : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) (a : A) (X) (hX)
    (h : π (a + T.ρ (classOf hV)) = π a + T'.ρ (classOf hV)),
      T.σRep V hV a X hX ≫ (θ (a + T.ρ (classOf hV))).hom.app _ ≫
        (eqToHom (congrArg T'.h h)).app _ = (θ a).hom.app _ ≫ T'.σRep V hV (π a) X hX

section

variable (T : StableHomologyTheoryOver.{u, v, w} 𝒜 C B)

/-- The suspension maps `σ` commute with the identifications of equal degrees. -/
theorem σ_eqToHom {a b : B} (e : a = b) (X) (hX) :
    T.σ a X hX ≫ (eqToHom (congrArg (fun a ↦ T.h (a + T.ι 1)) e)).app _ =
      (eqToHom (congrArg T.h e)).app _ ≫ T.σ b X hX := by
  subst e
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The suspension maps `σ^V` commute with the identifications of equal degrees. -/
theorem σRep_eqToHom {V : ComplexRep G} (hV : V ∈ 𝒜) {a b : B} (e : a = b) (X) (hX) :
    T.σRep V hV a X hX ≫ (eqToHom (congrArg (fun a ↦ T.h (a + T.ρ (classOf hV))) e)).app _ =
      (eqToHom (congrArg T.h e)).app _ ≫ T.σRep V hV b X hX := by
  subst e
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end

namespace Comparison

variable {T : StableHomologyTheoryOver.{u, v, w} 𝒜 C A}
  {T' : StableHomologyTheoryOver.{u, v, w} 𝒜 C B} {π : A →+ B}
  (Φ : T.Comparison T' π)

/-- Degrees whose difference is in the kernel of `π` have the same image. -/
theorem map_eq {a b : A} (e : b - a ∈ π.ker) : π a = π b := by
  rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at e
  exact e.symm

/-- The composite `h_a ≅ h'_{π(a)} = h'_{π(b)} ≅ h_b` for degrees with `π(a) = π(b)`. -/
def transition {a b : A} (e : b - a ∈ π.ker) : T.h a ⟶ T.h b :=
  (Φ.θ a).hom ≫ eqToHom (congrArg T'.h (map_eq e)) ≫ (Φ.θ b).inv

/-- The transition maps of a comparison are compatible with its isomorphisms. -/
theorem transition_app_comp {a b : A} (e : b - a ∈ π.ker) (X) :
    (Φ.transition e).app X ≫ (Φ.θ b).hom.app X =
      (Φ.θ a).hom.app X ≫ (eqToHom (congrArg T'.h (map_eq e))).app X := by
  have h : Φ.transition e ≫ (Φ.θ b).hom =
      (Φ.θ a).hom ≫ eqToHom (congrArg T'.h (map_eq e)) := by
    rw [transition, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun t ↦ t.app X) h

/-- **The transition maps of a comparison** with a theory which is graded over `B`: the composites
`h_a ≅ h'_{π(a)} = h'_{π(b)} ≅ h_b`. -/
def transitions : T.Transitions π.ker where
  θ e := Φ.transition e
  θ_self e := by simp [transition]
  θ_trans e e' e'' := by simp [transition]
  σ_comm {a b} e e' X hX := by
    have h : ∀ a, π (a + T.ι 1) = π a + T'.ι 1 := fun a ↦ by rw [map_add, Φ.ι_eq]; rfl
    rw [← cancel_mono ((Φ.θ (b + T.ι 1)).hom.app _), Category.assoc, transition_app_comp,
      ← cancel_mono ((eqToHom (congrArg T'.h (h b))).app _)]
    simp only [Category.assoc]
    rw [Φ.σ_comm b X hX (h b), ← Category.assoc ((Φ.transition e).app _),
      transition_app_comp,
      Category.assoc, ← T'.σ_eqToHom (map_eq e), ← Category.assoc ((Φ.θ a).hom.app _),
      ← Φ.σ_comm a X hX (h a)]
    simp only [Category.assoc, ← NatTrans.comp_app, eqToHom_trans]
  σRep_comm V hV {a b} e e' X hX := by
    have h : ∀ a, π (a + T.ρ (classOf hV)) = π a + T'.ρ (classOf hV) := fun a ↦ by
      rw [map_add, Φ.ρ_eq]; rfl
    rw [← cancel_mono ((Φ.θ (b + T.ρ (classOf hV))).hom.app _), Category.assoc, transition_app_comp,
      ← cancel_mono ((eqToHom (congrArg T'.h (h b))).app _)]
    simp only [Category.assoc]
    rw [Φ.σRep_comm V hV b X hX (h b), ← Category.assoc ((Φ.transition e).app _),
      transition_app_comp,
      Category.assoc, ← T'.σRep_eqToHom hV (map_eq e), ← Category.assoc ((Φ.θ a).hom.app _),
      ← Φ.σRep_comm V hV a X hX (h a)]
    simp only [Category.assoc, ← NatTrans.comp_app, eqToHom_trans]

end Comparison

variable {T : StableHomologyTheoryOver.{u, v, w} 𝒜 C A} {π : A →+ B}
  (Θ : T.Transitions π.ker) (s : B → A)
  (hs : ∀ c a, s (c + π a) - (s c + a) ∈ π.ker) (hs' : ∀ a, π (s (π a)) = π a)

/-- **The theory graded over `B`** which belongs to compatible transition maps `h_a → h_b`,
`π(a) = π(b)`, and to a map `s : B → A` which is compatible with the addition of elements of `A`
modulo the kernel of `π`. Its groups are the groups `h_{s(b)}(X)`. -/
def Transitions.pushforward : StableHomologyTheoryOver.{u, v, w} 𝒜 C B :=
  regrade Θ (π.comp T.ρ) (π.comp T.ι) s (fun c _ _ ↦ hs c _) fun c ↦ hs c _

/-- The theory `h` and the theory graded over `B` have the same groups along `π`. -/
def Transitions.comparison : T.Comparison (Θ.pushforward s hs) π where
  θ a := Θ.iso (by rw [AddMonoidHom.mem_ker, map_sub, hs', sub_self])
  ρ_eq := rfl
  ι_eq := rfl
  σ_comm a X hX h := regrade_σ_eqToHom Θ _ _ _ _ _ a _ _ _ _ h X hX
  σRep_comm V hV a X hX h := regrade_σRep_eqToHom Θ _ _ _ _ _ V hV a _ _ _ _ h X hX

/-- **Theories with single groups along a homomorphism `π : A → B`**: there is a homology theory
graded over `B` which has the same groups as `h` along `π` if and only if there are transition maps
`h_a → h_b` for all degrees with `π(a) = π(b)` which are compatible with each other and with the
suspension isomorphisms. The groups of the theory over `B` can be chosen among the groups of
`h`. -/
theorem exists_comparison_iff :
    (∃ T' : StableHomologyTheoryOver.{u, v, w} 𝒜 C B, Nonempty (T.Comparison T' π)) ↔
      Nonempty (T.Transitions π.ker) := by
  refine ⟨fun ⟨_, ⟨Φ⟩⟩ ↦ ⟨Φ.transitions⟩, fun ⟨Θ⟩ ↦ ?_⟩
  obtain ⟨s, hs, hs'⟩ := exists_degreeMap π
  exact ⟨Θ.pushforward s hs, ⟨Θ.comparison s hs hs'⟩⟩

end StableHomologyTheoryOver

end TopComb
