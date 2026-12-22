module

public import TopComb.Algebra.CategoryModules.EIKIrreducible
public import Mathlib.CategoryTheory.Skeletal

/-!
# Admissible restriction and the irreducible basis

T. tom Dieck, *Transformation Groups*, I.11.C, (11.38)–(11.39).
We use the set-level freeness condition on the irreducible arrows. It makes their orbit
representatives a basis over the automorphism group. Restriction of a representable then
has a finite basis given by these representatives, with one index for each orbit.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits

universe u

namespace TopComb

variable {Γ : Type u} [SmallCategory Γ] {Λ : Type u} [SmallCategory Λ] {ι : Type u}

/-- The indices of the irreducible summands over a family of objects. -/
abbrev irrIndices (F : Γ ⥤ Λ) (y : Λ) (v : ι → Γ) :=
  Σ i, Quotient (irreducibleOrbit F (v i) y)

/-- **(11.38)** Finiteness of irreducible orbits, freeness of their source action, and
existence and uniqueness of irreducible factorization up to a change of intermediate object. -/
structure KAdmissible (F : Γ ⥤ Λ) : Prop where
  finite (y : Λ) {ι : Type u} (v : ι → Γ) (hv : ∀ i j, Nonempty (v i ≅ v j) → i = j) :
    Finite (irrIndices F y v)
  free {x : Γ} {y : Λ} (a : irreducibleArrows F x y) (g h : x ⟶ x) :
    F.map g ≫ a.val = F.map h ≫ a.val → g = h
  factor {z : Γ} {y : Λ} (f : F.obj z ⟶ y) :
    ∃ (x : Γ) (a : irreducibleArrows F x y) (g : z ⟶ x), F.map g ≫ a.val = f
  unique {z x x' : Γ} {y : Λ} (a : irreducibleArrows F x y)
    (b : irreducibleArrows F x' y) (g : z ⟶ x) (h : z ⟶ x') :
    F.map g ≫ a.val = F.map h ≫ b.val →
    ∃ e : x ≅ x', F.map e.hom ≫ b.val = a.val ∧ g ≫ e.hom = h

variable {F : Γ ⥤ Λ} {y : Λ}

/-- Evaluation of a formal basis element by precomposition. -/
def restrictionBasisMap (F : Γ ⥤ Λ) (y : Λ) (v : ι → Γ) (a : ∀ i, F.obj (v i) ⟶ y)
    (z : Γ) (p : Σ i, z ⟶ v i) : F.obj z ⟶ y :=
  F.map p.2 ≫ a p.1

/-- A restricted representable is free with a finite basis of actual arrows. -/
def HasRestrictionBasis (F : Γ ⥤ Λ) (y : Λ) : Prop :=
  ∃ (ι : Type u) (v : ι → Γ) (a : ∀ i, F.obj (v i) ⟶ y), Finite ι ∧
    ∀ z : Γ, Function.Bijective (restrictionBasisMap F y v a z)

/-- Transport of an irreducible arrow along an isomorphism of its source. -/
def irrTransport {x z : Γ} (a : irreducibleArrows F x y) (e : z ≅ x) :
    irreducibleArrows F z y :=
  ⟨F.map e.hom ≫ a.val, fun w f g h => by
    have := a.property w (e.inv ≫ f) g (by rw [F.map_comp, Category.assoc, h]; simp)
    have : IsIso (e.hom ≫ e.inv ≫ f) := inferInstance
    simpa using this⟩

namespace KAdmissible

variable (h : KAdmissible F)
include h

theorem finite_orbits (x : Γ) (y : Λ) : Finite (Quotient (irreducibleOrbit F x y)) := by
  have := h.finite y (fun _ : PUnit.{u + 1} => x) (fun _ _ _ => Subsingleton.elim _ _)
  exact Finite.of_injective (fun a => (⟨PUnit.unit, a⟩ :
    irrIndices F y (fun _ : PUnit.{u + 1} => x))) fun _ _ he => congrArg Sigma.snd he

/-- Every irreducible arrow has a unique expression using an orbit representative. -/
theorem orbit_bijective [IsEICategory Γ] (x : Γ) (y : Λ) :
    Function.Bijective (fun p : Quotient (irreducibleOrbit F x y) × (x ⟶ x) =>
      irrPre F x y p.2 p.1.out) := by
  constructor
  · rintro ⟨i, f⟩ ⟨j, g⟩ he
    change irrPre F x y f i.out = irrPre F x y g j.out at he
    have eq (a : x ⟶ x) (u : Quotient (irreducibleOrbit F x y)) :
        Quotient.mk _ (irrPre F x y a u.out) = u := by
      have := IsEICategory.isIso_of_endo a
      exact (Quotient.sound (s := irreducibleOrbit F x y)
        (show (irreducibleOrbit F x y).r u.out (irrPre F x y a u.out) from
          ⟨asIso a, rfl⟩)).symm.trans u.out_eq
    have hij := (eq f i).symm.trans ((congrArg (Quotient.mk _) he).trans (eq g j))
    subst j
    exact Prod.ext rfl (h.free _ _ _ (congrArg Subtype.val he))
  · intro u
    obtain ⟨a, ha⟩ := Quotient.mk_out (s := irreducibleOrbit F x y) u
    exact ⟨⟨Quotient.mk _ u, a.hom⟩, Subtype.ext ha⟩

/-- The canonical restricted basis, with multiplicities given by the orbit indices. -/
theorem basis_bijective (y : Λ) (v : ι → Γ) (hv : ∀ i j, Nonempty (v i ≅ v j) → i = j)
    (sv : ∀ x : Γ, ∃ i, Nonempty (v i ≅ x)) (z : Γ) :
    Function.Bijective (restrictionBasisMap F y (fun i : irrIndices F y v => v i.1)
      (fun i => i.2.out.val) z) := by
  constructor
  · rintro ⟨⟨i, a⟩, f⟩ ⟨⟨j, b⟩, g⟩ he
    obtain ⟨e, he, hf⟩ := h.unique a.out b.out f g he
    obtain rfl := hv i j ⟨e⟩
    have hab : b = a := b.out_eq.symm.trans ((Quotient.sound
      (s := irreducibleOrbit F (v i) y) (a := b.out) (b := a.out) ⟨e, he⟩).trans a.out_eq)
    subst b
    have ee : e.hom = 𝟙 _ := h.free a.out _ _ (by simpa using he)
    rw [ee, Category.comp_id] at hf
    subst g
    rfl
  · intro u
    obtain ⟨x, a, f, rfl⟩ := h.factor u
    obtain ⟨i, ⟨e⟩⟩ := sv x
    let b := irrTransport a e
    obtain ⟨g, hg⟩ := Quotient.mk_out (s := irreducibleOrbit F (v i) y) b
    refine ⟨⟨⟨i, Quotient.mk _ b⟩, f ≫ e.inv ≫ g.hom⟩, ?_⟩
    change F.map (f ≫ e.inv ≫ g.hom) ≫ (Quotient.mk _ b).out.val = _
    rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, hg]
    simp [b, irrTransport]

theorem hasRestrictionBasis (y : Λ) : HasRestrictionBasis F y := by
  let v := (fromSkeleton Γ).obj
  have hv (i j : Skeleton Γ) (e : Nonempty (v i ≅ v j)) : i = j := by
    simpa [v, toSkeleton_fromSkeleton_obj] using toSkeleton_eq_toSkeleton_iff.mpr e
  have sv (x : Γ) : ∃ i, Nonempty (v i ≅ x) :=
    ⟨toSkeleton x, toSkeleton_eq_toSkeleton_iff.mp (toSkeleton_fromSkeleton_obj _)⟩
  exact ⟨irrIndices F y v, fun i => v i.1, fun i => i.2.out.val,
    h.finite y v hv, h.basis_bijective y v hv sv⟩

end KAdmissible

section Basis

variable {v : ι → Γ} {a : ∀ i, F.obj (v i) ⟶ y}
  (h : ∀ z : Γ, Function.Bijective (restrictionBasisMap F y v a z))
include h

/-- In an EI-category a basis arrow of a restricted representable is irreducible. -/
theorem restrictionBasis_irreducible [IsEICategory Γ] (i : ι) :
    a i ∈ irreducibleArrows F (v i) y := by
  intro z f g e
  obtain ⟨⟨j, k⟩, rfl⟩ := (h z).2 g
  have eq : (⟨j, f ≫ k⟩ : Σ j, v i ⟶ v j) = ⟨i, 𝟙 _⟩ := by
    apply (h _).1
    simpa [restrictionBasisMap] using e
  have hji : j = i := congrArg Sigma.fst eq
  subst j
  exact IsEICategory.isIso_of_isIso_comp f k (IsEICategory.isIso_of_endo _)

theorem restrictionBasis_irr_cases {x : Γ} (u : irreducibleArrows F x y) :
    ∃ (i : ι) (e : x ≅ v i), F.map e.hom ≫ a i = u.val := by
  obtain ⟨⟨i, g⟩, hg⟩ := (h x).2 u.val
  have := u.property _ g _ hg
  exact ⟨i, asIso g, hg⟩

theorem restrictionBasis_free {x : Γ} (u : irreducibleArrows F x y) (g k : x ⟶ x)
    (h₁ : F.map g ≫ u.val = F.map k ≫ u.val) : g = k := by
  obtain ⟨i, e, he⟩ := restrictionBasis_irr_cases h u
  have eq : (⟨i, g ≫ e.hom⟩ : Σ j, x ⟶ v j) = ⟨i, k ≫ e.hom⟩ := by
    apply (h _).1
    simp [restrictionBasisMap, he, h₁]
  exact (cancel_mono e.hom).1 (eq_of_heq (Sigma.mk.inj eq).2)

theorem restrictionBasis_unique {z x x' : Γ} (u : irreducibleArrows F x y)
    (w : irreducibleArrows F x' y) (g : z ⟶ x) (k : z ⟶ x')
    (hg : F.map g ≫ u.val = F.map k ≫ w.val) :
    ∃ e : x ≅ x', F.map e.hom ≫ w.val = u.val ∧ g ≫ e.hom = k := by
  obtain ⟨i, e, he⟩ := restrictionBasis_irr_cases h u
  obtain ⟨j, d, hd⟩ := restrictionBasis_irr_cases h w
  have eq : (⟨i, g ≫ e.hom⟩ : Σ j, z ⟶ v j) = ⟨j, k ≫ d.hom⟩ := by
    apply (h _).1
    simp [restrictionBasisMap, he, hd, hg]
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj eq
  have hk := eq_of_heq h'
  exact ⟨e ≪≫ d.symm, by rw [← hd]; simp [he],
    by simp only [Iso.trans_hom, Iso.symm_hom]; rw [← Category.assoc, hk]; simp⟩

theorem restrictionBasis_finite [Finite ι] {κ : Type u} (p : κ → Γ)
    (hp : ∀ i j, Nonempty (p i ≅ p j) → i = j) : Finite (irrIndices F y p) := by
  choose j e he using fun t : irrIndices F y p => restrictionBasis_irr_cases h t.2.out
  apply Finite.of_injective j
  rintro ⟨i, b⟩ ⟨i', c⟩ h'
  have h₁ : Nonempty (p i ≅ p i') :=
    ⟨e ⟨i, b⟩ ≪≫ eqToIso (congrArg v h') ≪≫ (e ⟨i', c⟩).symm⟩
  obtain rfl := hp _ _ h₁
  have aux (i₁ i₂ : ι) (e₁ : p i ≅ v i₁) (e₂ : p i ≅ v i₂)
      (h₁ : F.map e₁.hom ≫ a i₁ = b.out.val) (h₂ : F.map e₂.hom ≫ a i₂ = c.out.val)
      (h₃ : i₁ = i₂) : b = c := by
    subst i₂
    refine b.out_eq.symm.trans ((Quotient.sound ?_).trans c.out_eq)
    exact ⟨e₂ ≪≫ e₁.symm, by rw [← h₁]; simp [h₂]⟩
  exact congrArg (Sigma.mk i) (aux _ _ _ _ (he ⟨i, b⟩) (he ⟨i, c⟩) h')

end Basis

/-- The set-level criterion for **(11.39)**. -/
theorem kAdmissible_iff_restrictionBasis [IsEICategory Γ] :
    KAdmissible F ↔ ∀ y, HasRestrictionBasis F y := by
  refine ⟨fun h => h.hasRestrictionBasis, fun h => ?_⟩
  constructor
  · intro y κ p hp
    obtain ⟨ι, v, a, hι, ha⟩ := h y
    exact restrictionBasis_finite ha p hp
  · intro x y u g k
    obtain ⟨ι, v, a, _, ha⟩ := h y
    exact restrictionBasis_free ha u g k
  · intro z y f
    obtain ⟨ι, v, a, _, ha⟩ := h y
    obtain ⟨⟨i, g⟩, hg⟩ := (ha z).2 f
    exact ⟨v i, ⟨a i, restrictionBasis_irreducible ha i⟩, g, hg⟩
  · intro z x x' y u w g k
    obtain ⟨ι, v, a, _, ha⟩ := h y
    exact restrictionBasis_unique ha u w g k

end TopComb
