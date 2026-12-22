module

public import TopComb.Algebra.CategoryModules.EIRestrictionCover

/-!
# Detecting the restricted basis by a linear section

An irredundant irreducible cover yields a surjection of free modules. When the restricted
representable is projective we may choose a section. The leading coefficients of that
section detect uniqueness of factorization. Over rings in which no integer greater than one
is invertible they also detect freeness of the stabilizers. In particular the converse in
(11.39) can be tested with integral coefficients.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits

universe u

namespace TopComb

variable {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ] {Λ : Type u} [SmallCategory Λ]
  {F : Γ ⥤ Λ} {y : Λ}

/-- An integral coefficient condition used only to recover trivial stabilizers from a
projective linearization. -/
def NoNontrivialUnitNat (R : Type u) [CommRing R] : Prop :=
  ∀ (n : ℕ) (r : R), (n : R) * r = 1 → n = 1

namespace RestrictionCover

variable (D : RestrictionCover F y)

/-- Formal arrows through a generator of the cover. -/
abbrev At (z : Γ) := Σ i, z ⟶ D.v i

/-- The arrow represented by a formal factorization. -/
abbrev eval {z : Γ} := restrictionBasisMap F y D.v D.a z

/-- The distinguished generator at the source of the i-th arrow. -/
def base (i : D.ι) : D.At (D.v i) := ⟨i, 𝟙 _⟩

/-- Precomposition on formal arrows. -/
def pre {z w : Γ} (g : z ⟶ w) (p : D.At w) : D.At z := ⟨p.1, g ≫ p.2⟩

@[simp] theorem eval_base (i : D.ι) : D.eval (D.base i) = D.a i := by
  simp [eval, base, restrictionBasisMap]

@[simp] theorem pre_base {z : Γ} {i : D.ι} (g : z ⟶ D.v i) :
    D.pre g (D.base i) = ⟨i, g⟩ := by simp [pre, base]

theorem pre_injective {z w : Γ} (g : z ⟶ w) [IsIso g] : Function.Injective (D.pre g) := by
  apply Function.LeftInverse.injective (g := D.pre (inv g))
  intro p
  simp [pre]

variable {D}

/-- The matrix of a natural section on the distinguished generators. -/
structure SectionData (D : RestrictionCover F y) (R : Type u) [CommRing R] where
  coeff (i : D.ι) : D.At (D.v i) →₀ R
  right (i : D.ι) : Finsupp.mapDomain D.eval (coeff i) = Finsupp.single (D.a i) 1
  natural {z : Γ} {i j : D.ι} (g : z ⟶ D.v i) (k : z ⟶ D.v j)
    (he : F.map g ≫ D.a i = F.map k ≫ D.a j) :
    Finsupp.mapDomain (D.pre g) (coeff i) = Finsupp.mapDomain (D.pre k) (coeff j)

variable (D) in
theorem sectionData_nonempty (hp : Projective ((restrictionFunctor R F).obj (freeYoneda R y))) :
    Nonempty (D.SectionData R) := by
  let Y := (restrictionFunctor R F).obj (freeYoneda R y)
  let p := restrictionEvaluation R D.v F y D.a
  have he : Epi p := (NatTrans.epi_iff_epi_app _).2 fun z =>
    (ModuleCat.epi_iff_surjective _).2 (Finsupp.mapDomain_surjective (D.cover z.unop))
  obtain ⟨s, hs⟩ := Projective.factors (𝟙 Y) p
  let c (i : D.ι) : D.At (D.v i) →₀ R := s.app (op (D.v i)) (Finsupp.single (D.a i) 1)
  have hn {z : Γ} (i : D.ι) (g : z ⟶ D.v i) :
      Finsupp.mapDomain (D.pre g) (c i) =
        s.app (op z) (Finsupp.single (F.map g ≫ D.a i) 1) := by
    have e := ConcreteCategory.congr_hom (s.naturality g.op) (Finsupp.single (D.a i) 1)
    change s.app (op z) (Finsupp.mapDomain (fun f => F.map g ≫ f) (Finsupp.single (D.a i) 1)) =
      Finsupp.mapDomain (D.pre g) (c i) at e
    rw [Finsupp.mapDomain_single] at e
    exact e.symm
  refine ⟨⟨c, fun i => ?_, fun g k h => ?_⟩⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hs (op (D.v i)))
      (Finsupp.single (D.a i) 1)
  · rw [hn, hn, h]

/-- A stabilizer acts by permutation on the coefficients over its own generating arrow. -/
theorem SectionData.fixed (s : D.SectionData R) {i : D.ι} (g : D.v i ⟶ D.v i) [IsIso g]
    (hg : F.map g ≫ D.a i = D.a i) :
    s.coeff i ⟨i, g⟩ = s.coeff i (D.base i) := by
  have e := s.natural g (𝟙 _) (by simpa using hg)
  have hid : D.pre (𝟙 (D.v i)) = id := by funext p; simp [pre]
  rw [hid, Finsupp.mapDomain_id] at e
  have h := Finsupp.mapDomain_apply_of_injective (D.pre_injective g) (s.coeff i) (D.base i)
  rw [e, pre_base] at h
  exact h

/-- Every term over the generating arrow has the same coefficient as the identity. -/
theorem SectionData.on_fiber (s : D.SectionData R) {i : D.ι} (p : D.At (D.v i))
    (hp : D.eval p = D.a i) : s.coeff i p = s.coeff i (D.base i) := by
  obtain ⟨j, g⟩ := p
  obtain rfl := D.different i j g hp
  have := D.irr i _ g _ hp
  exact s.fixed g hp

/-- A free action on each orbit is forced by the section over integral coefficients. -/
theorem SectionData.stabilizer (s : D.SectionData R) (hR : NoNontrivialUnitNat R)
    (i : D.ι) (g : D.v i ⟶ D.v i) (hg : F.map g ≫ D.a i = D.a i) : g = 𝟙 _ := by
  classical
  let t := (s.coeff i).support.filter (fun p => D.eval p = D.a i)
  have hs : (t.card : R) * s.coeff i (D.base i) = 1 := by
    calc
      _ = ∑ _p ∈ t, s.coeff i (D.base i) := by simp [nsmul_eq_mul]
      _ = ∑ p ∈ t, s.coeff i p := Finset.sum_congr rfl fun p hp =>
        (s.on_fiber p (Finset.mem_filter.1 hp).2).symm
      _ = Finsupp.mapDomain D.eval (s.coeff i) (D.a i) := by
        simp [t, Finsupp.mapDomain_apply, Finsupp.sum, Finsupp.single_apply, Finset.sum_filter]
      _ = 1 := by rw [s.right, Finsupp.single_eq_same]
  have ht := hR _ _ hs
  have hne : s.coeff i (D.base i) ≠ 0 := by
    intro he
    rw [he, mul_zero] at hs
    have hzero : (0 : R) * 0 = 1 := by rw [mul_zero]; exact hs
    have := hR 0 0 (by simpa using hzero)
    exact Nat.zero_ne_one this
  have hm : D.base i ∈ t := Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.2 hne, D.eval_base i⟩
  have hg' : (⟨i, g⟩ : D.At (D.v i)) ∈ t := Finset.mem_filter.mpr
    ⟨Finsupp.mem_support_iff.2 (by rw [s.on_fiber (i := i) ⟨i, g⟩ hg]; exact hne), hg⟩
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp ht
  rw [hp, Finset.mem_singleton] at hm hg'
  exact eq_of_heq (Sigma.mk.inj (hg'.trans hm.symm)).2

/-- Trivial stabilizers on the chosen irreducibles. -/
def TrivialStabilizers (D : RestrictionCover F y) : Prop :=
  ∀ i (g : D.v i ⟶ D.v i), F.map g ≫ D.a i = D.a i → g = 𝟙 _

theorem TrivialStabilizers.unique (ht : D.TrivialStabilizers) {z : Γ}
    (p q : D.At z) (hp : IsIso p.2) (he : D.eval q = D.eval p) : q = p := by
  obtain ⟨i, f⟩ := p
  obtain ⟨j, g⟩ := q
  change IsIso f at hp
  change F.map g ≫ D.a j = F.map f ≫ D.a i at he
  have h : F.map (inv f ≫ g) ≫ D.a j = D.a i := by
    rw [F.map_comp, Category.assoc, he]; simp
  obtain rfl := D.different _ _ _ h
  have e := ht i _ h
  have hg : g = f := by
    have e' := congrArg (f ≫ ·) e
    simpa using e'
  subst g
  rfl

private theorem coefficient_of_unique {α β : Type u} (f : α → β) (v : α →₀ R) (p : α)
    (h : ∀ q ∈ v.support, f q = f p → q = p) : Finsupp.mapDomain f v (f p) = v p := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_eq_single p, Finsupp.single_eq_same]
  · intro q hq e
    exact Finsupp.single_eq_of_ne' fun he => e (h q (Finsupp.mem_support_iff.2 hq) he)
  · intro _
    rw [Finsupp.single_zero, Finsupp.coe_zero, Pi.zero_apply]

variable (s : D.SectionData R) (ht : D.TrivialStabilizers)

include ht in
theorem SectionData.base_coeff (i : D.ι) : s.coeff i (D.base i) = 1 := by
  rw [← coefficient_of_unique D.eval _ _ (fun q _ => ht.unique _ q
    (show IsIso (𝟙 (D.v i)) from inferInstance)), s.right, D.eval_base, Finsupp.single_eq_same]

include ht in
theorem SectionData.leading [Nontrivial R] {i : D.ι} (p : D.At (D.v i))
    (hp : p ∈ (s.coeff i).support) (hi : IsIso p.2) : p = D.base i := by
  have he := coefficient_of_unique D.eval (s.coeff i) p (fun q _ => ht.unique p q hi)
  rw [s.right] at he
  apply ht.unique (D.base i) p (show IsIso (𝟙 (D.v i)) from inferInstance)
  rw [D.eval_base]
  by_contra h
  exact Finsupp.mem_support_iff.1 hp (he.symm.trans (Finsupp.single_eq_of_ne h))

variable [IsEICategory Γ] [Nontrivial R]

include ht in
theorem SectionData.pre_coeff {z : Γ} {i : D.ι} (g : z ⟶ D.v i) :
    Finsupp.mapDomain (D.pre g) (s.coeff i) ⟨i, g⟩ = 1 := by
  rw [← D.pre_base g]
  refine (coefficient_of_unique _ _ _ ?_).trans (s.base_coeff ht i)
  rintro ⟨j, f⟩ hp he
  have e : j = i := congrArg Sigma.fst he
  subst j
  exact s.leading ht _ hp (IsEICategory.isIso_of_endo f)

include ht in
theorem SectionData.intermediate {z : Γ} (p q : D.At z) (he : D.eval p = D.eval q) :
    ∃ a ∈ (s.coeff q.1).support, D.pre q.2 a = p := by
  classical
  have h : p ∈ (Finsupp.mapDomain (D.pre q.2) (s.coeff q.1)).support := by
    rw [← s.natural p.2 q.2 he, Finsupp.mem_support_iff]
    exact (s.pre_coeff ht p.2).trans_ne one_ne_zero
  exact Finset.mem_image.1 (Finsupp.mapDomain_support h)

include s ht in
theorem SectionData.bijective (z : Γ) : Function.Bijective (D.eval (z := z)) := by
  refine ⟨?_, D.cover z⟩
  intro p q he
  obtain ⟨a, ha, e⟩ := s.intermediate ht p q he
  obtain ⟨b, _, d⟩ := s.intermediate ht q p he.symm
  have ea : a.1 = p.1 := congrArg Sigma.fst e
  have eb : b.1 = q.1 := congrArg Sigma.fst d
  have back : D.v a.1 ⟶ D.v q.1 := eqToHom (congrArg D.v ea) ≫ b.2 ≫ eqToHom (congrArg D.v eb)
  have h : IsIso a.2 := IsEICategory.isIso_of_isIso_comp a.2 back (IsEICategory.isIso_of_endo _)
  rw [← e, s.leading ht a ha h, pre_base]

end RestrictionCover

variable [IsEICategory Γ] [Nontrivial R]

/-- For a given ring, trivial stabilizers on the irreducible arrows and finitely generated
projective restrictions of representables suffice for admissibility. -/
theorem kAdmissible_of_projective_restriction
    (h : ∀ y, IsFinitelyGeneratedCategoryModule ((restrictionFunctor R F).obj (freeYoneda R y)) ∧
      Projective ((restrictionFunctor R F).obj (freeYoneda R y)))
    (hs : ∀ (x : Γ) (y : Λ) (a : irreducibleArrows F x y) (g : x ⟶ x),
      F.map g ≫ a.val = a.val → g = 𝟙 _) : KAdmissible F := by
  rw [kAdmissible_iff_restrictionBasis]
  intro y
  obtain ⟨D⟩ := RestrictionCover.exists_cover (h y).1
  obtain ⟨s⟩ := D.sectionData_nonempty (h y).2
  exact ⟨D.ι, D.v, D.a, D.finite, s.bijective fun i => hs _ _ ⟨D.a i, D.irr i⟩⟩

/-- Over a ring in which no integer greater than one is invertible, the stabilizer condition
is automatic for projective restrictions. -/
theorem kAdmissible_of_integral_projective_restriction (hR : NoNontrivialUnitNat R)
    (h : ∀ y, IsFinitelyGeneratedCategoryModule ((restrictionFunctor R F).obj (freeYoneda R y)) ∧
      Projective ((restrictionFunctor R F).obj (freeYoneda R y))) : KAdmissible F := by
  rw [kAdmissible_iff_restrictionBasis]
  intro y
  obtain ⟨D⟩ := RestrictionCover.exists_cover (h y).1
  obtain ⟨s⟩ := D.sectionData_nonempty (h y).2
  exact ⟨D.ι, D.v, D.a, D.finite, s.bijective (s.stabilizer hR)⟩

/-- Preservation of finitely generated free modules under restriction. -/
def PreservesFiniteFreeRestriction (R : Type u) [CommRing R] (F : Γ ⥤ Λ) : Prop :=
  ∀ M : Λᵒᵖ ⥤ ModuleCat.{u} R, IsFinitelyGeneratedCategoryModule M → IsFreeCategoryModule M →
    IsFinitelyGeneratedCategoryModule ((restrictionFunctor R F).obj M) ∧
      IsFreeCategoryModule ((restrictionFunctor R F).obj M)

omit [IsEICategory Γ] [Nontrivial R] in
theorem KAdmissible.preservesFiniteFreeRestriction (h : KAdmissible F) :
    PreservesFiniteFreeRestriction R F :=
  fun _ hfg hf => ⟨h.restriction_finitelyGenerated hfg, h.restriction_free hf⟩

omit [IsEICategory Γ] [Nontrivial R] in
theorem PreservesFiniteFreeRestriction.representable (h : PreservesFiniteFreeRestriction R F)
    (y : Λ) : IsFinitelyGeneratedCategoryModule ((restrictionFunctor R F).obj (freeYoneda R y)) ∧
      Projective ((restrictionFunctor R F).obj (freeYoneda R y)) := by
  obtain ⟨hf, hfg⟩ := freeYoneda_free_finitelyGenerated R y
  obtain ⟨h₁, h₂⟩ := h _ hfg hf
  exact ⟨h₁, h₂.projective⟩

/-- **(11.39)(i)** For integral coefficients arbitrary linear bases suffice. -/
theorem kAdmissible_iff_integral_restriction (hR : NoNontrivialUnitNat R) :
    KAdmissible F ↔ PreservesFiniteFreeRestriction R F :=
  ⟨KAdmissible.preservesFiniteFreeRestriction,
    fun h => kAdmissible_of_integral_projective_restriction hR h.representable⟩

/-- The integral coefficient ring, lifted to the object universe, meets the criterion. -/
theorem noNontrivialUnitNat_int : NoNontrivialUnitNat (ULift.{u} ℤ) := by
  intro n r h
  have e := congrArg ULift.down h
  have he : (n : ℤ) * r.down = 1 := by simpa using e
  have hu := congrArg Int.natAbs he
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_one] at hu
  exact Nat.eq_one_of_dvd_one ⟨r.down.natAbs, hu.symm⟩

/-- **(11.39)(i)** Admissibility is equivalent to preserving finitely generated free modules
over all coefficient rings. For necessity, the single integral test suffices. -/
theorem kAdmissible_iff_preservesFiniteFreeRestriction :
    KAdmissible F ↔ ∀ (S : Type u) [CommRing S], PreservesFiniteFreeRestriction S F :=
  ⟨fun h _ _ => h.preservesFiniteFreeRestriction, fun h =>
    (kAdmissible_iff_integral_restriction noNontrivialUnitNat_int).2 (h _)⟩

end TopComb
