module

public import TopComb.EquivariantHomotopy.RationalFamiliesLie.TorsionTransformations
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Algebra.Module.LocalizedModule.Int

/-!
# Localization of an equivariant homology theory

Let `h` be an equivariant homology theory for the topological group `G` and `D` a multiplicative set
of integers. Since localization is exact, the groups `D⁻¹h_q(X, A)` form a homology theory
`h.localize D`; for the integers prime to a prime number `p` it is the theory `h_(p)` of
T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section IV.10, p. 286.

* `notDvdSubmonoid p hp`: the integers which are not divisible by `p`, for a prime number `p` or
  `p = 0`;
* `GHomologyTheory.localize h D`, `GHomologyTheory.Hom.localize t D`;
* `localizedToLocalized`, `bijective_localizedToLocalized`: let `M` be a module over the commutative
  ring `R` and let `S ⊆ R` be a multiplicative set which contains the integers of `D`, such that
  every element of `S` divides an element of `D` up to `D`-torsion of `M` (`DividesUpToTorsion`).
  Then the canonical map `D⁻¹M → S⁻¹M` is an isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function

namespace TopComb

open GTopPair

universe v u

/-- The integers which are not divisible by `p`, for a prime number `p` or `p = 0`. -/
def notDvdSubmonoid (p : ℕ) (hp : p.Prime ∨ p = 0) : Submonoid ℤ where
  carrier := {n | ¬ (p : ℤ) ∣ n}
  one_mem' := by
    rcases hp with hp | rfl
    · exact fun h => hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one p.cast_nonneg h)
    · simp
  mul_mem' {a b} ha hb := by
    rcases hp with hp | rfl
    · exact fun h => ((Nat.prime_iff_prime_int.1 hp).dvd_or_dvd h).elim ha hb
    · simp only [Nat.cast_zero, zero_dvd_iff, mem_ofPred_eq] at ha hb ⊢
      exact mul_ne_zero ha hb

/-- The elements of `notDvdSubmonoid p hp` are the integers which are not divisible by `p`. -/
theorem mem_notDvdSubmonoid {p : ℕ} {hp : p.Prime ∨ p = 0} {n : ℤ} :
    n ∈ notDvdSubmonoid p hp ↔ ¬ (p : ℤ) ∣ n := Iff.rfl

/-- If `p` does not divide `n`, then `p` does not divide `-n`. -/
theorem neg_mem_notDvdSubmonoid {p : ℕ} {hp : p.Prime ∨ p = 0} {n : ℤ}
    (hn : n ∈ notDvdSubmonoid p hp) : -n ∈ notDvdSubmonoid p hp :=
  fun h => hn ((dvd_neg).1 h)

/-! ### Localization of abelian groups -/

section Groups

variable (D : Submonoid ℤ) {A B C : Type v} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- The homomorphism `D⁻¹A → D⁻¹B` induced by a homomorphism `A → B` of abelian groups. -/
def localizeHom (f : A →+ B) : LocalizedModule D A →+ LocalizedModule D B :=
  (LocalizedModule.map D f.toIntLinearMap).toAddMonoidHom

/-- `D⁻¹f` maps the fraction `x / d` to `f(x) / d`. -/
theorem localizeHom_mk (f : A →+ B) (x : A) (d : D) :
    localizeHom D f (LocalizedModule.mk x d) = LocalizedModule.mk (f x) d :=
  LocalizedModule.map_mk _ _ _ _

/-- `D⁻¹id = id`. -/
theorem localizeHom_id (x : LocalizedModule D A) :
    localizeHom D (AddMonoidHom.id A) x = x := by
  induction x using LocalizedModule.induction_on with
  | h x d => exact localizeHom_mk D _ x d

/-- `D⁻¹(g ∘ f) = D⁻¹g ∘ D⁻¹f`. -/
theorem localizeHom_comp (f : A →+ B) (g : B →+ C) (x : LocalizedModule D A) :
    localizeHom D (g.comp f) x = localizeHom D g (localizeHom D f x) := by
  induction x using LocalizedModule.induction_on with
  | h x d => rw [localizeHom_mk, localizeHom_mk, localizeHom_mk]; rfl

/-- Localization of a commutative square of abelian groups. -/
theorem localizeHom_square {B' : Type v} [AddCommGroup B'] {f : A →+ B} {g : B →+ C}
    {f' : A →+ B'} {g' : B' →+ C} (h : ∀ x, g (f x) = g' (f' x)) (x : LocalizedModule D A) :
    localizeHom D g (localizeHom D f x) = localizeHom D g' (localizeHom D f' x) := by
  rw [← localizeHom_comp, ← localizeHom_comp, show g.comp f = g'.comp f' from AddMonoidHom.ext h]

/-- Localization is exact. -/
theorem exact_localizeHom {f : A →+ B} {g : B →+ C} (hfg : Exact f g) :
    Exact (localizeHom D f) (localizeHom D g) :=
  LocalizedModule.map_exact D f.toIntLinearMap g.toIntLinearMap hfg

/-- The localization of an isomorphism is an isomorphism. -/
theorem bijective_localizeHom {f : A →+ B} (hf : Bijective f) : Bijective (localizeHom D f) := by
  let e := AddEquiv.ofBijective f hf
  refine bijective_iff_has_inverse.2 ⟨localizeHom D e.symm.toAddMonoidHom, fun x => ?_, fun x => ?_⟩
  · rw [← localizeHom_comp, show e.symm.toAddMonoidHom.comp f = AddMonoidHom.id A from
      AddMonoidHom.ext e.symm_apply_apply, localizeHom_id]
  · rw [← localizeHom_comp, show f.comp e.symm.toAddMonoidHom = AddMonoidHom.id B from
      AddMonoidHom.ext e.apply_symm_apply, localizeHom_id]

/-- An endomorphism `f` of `A` such that `f w = w f` is multiplication by an element of `D` up to
`D`-torsion is an isomorphism after localization. -/
theorem bijective_localizeHom_of_torsion {f w : A →+ A} (hfw : ∀ x, f (w x) = w (f x)) {m : ℤ}
    (hm : m ∈ D) (h : ∀ x, ∃ d ∈ D, d • f (w x) = d • m • x) : Bijective (localizeHom D f) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    induction x using LocalizedModule.induction_on with
    | h x a =>
      rw [localizeHom_mk, ← LocalizedModule.zero_mk a, LocalizedModule.mk_eq] at hx
      obtain ⟨c, hc⟩ := hx
      obtain ⟨d, hd, h1⟩ := h x
      have h2 : ((c * a : D) : ℤ) • f x = 0 :=
        (mul_smul (c : ℤ) (a : ℤ) (f x)).trans (hc.trans (by rw [smul_zero, smul_zero]))
      rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
      refine ⟨c * a * (⟨d, hd⟩ * ⟨m, hm⟩), ?_⟩
      rw [one_smul, smul_zero, smul_zero]
      change (((c * a : D) : ℤ) * (d * m)) • x = 0
      rw [mul_smul, mul_smul, ← h1, hfw, smul_comm, ← map_zsmul w, h2, map_zero, smul_zero]
  · intro y
    induction y using LocalizedModule.induction_on with
    | h y a =>
      obtain ⟨d, hd, h1⟩ := h y
      refine ⟨LocalizedModule.mk (w y) (⟨m, hm⟩ * a), ?_⟩
      rw [localizeHom_mk, LocalizedModule.mk_eq]
      refine ⟨⟨d, hd⟩, ?_⟩
      change d • (a : ℤ) • f (w y) = d • (m * (a : ℤ)) • y
      rw [smul_comm, h1, mul_smul, smul_comm (a : ℤ), smul_comm (a : ℤ)]

end Groups

/-! ### Two localizations which agree -/

section Agree

variable {R : Type*} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {D : Submonoid ℤ}
  {S : Submonoid R}

/-- Every element of `S` divides an element of `D` up to `D`-torsion of `M`. -/
def DividesUpToTorsion (D : Submonoid ℤ) (S : Submonoid R) (M : Type*) [AddCommGroup M]
    [Module R M] : Prop :=
  ∀ s ∈ S, ∃ w : R, ∃ m ∈ D, ∀ x : M, ∃ d ∈ D, d • s • w • x = d • m • x

/-- The canonical map `D⁻¹M → S⁻¹M`, `x / d ↦ x / d`, for a multiplicative set `S` which contains
the integers of `D`. -/
def localizedToLocalized (hDS : ∀ d ∈ D, ((d : ℤ) : R) ∈ S) :
    LocalizedModule D M →+ LocalizedModule S M where
  toFun x := x.liftOn (fun z => LocalizedModule.mk z.1 ⟨((z.2 : ℤ) : R), hDS _ z.2.2⟩) (by
    rintro ⟨x, a⟩ ⟨y, b⟩ ⟨c, hc⟩
    refine LocalizedModule.mk_eq.2 ⟨⟨((c : ℤ) : R), hDS _ c.2⟩, ?_⟩
    change ((c : ℤ) : R) • ((b : ℤ) : R) • x = ((c : ℤ) : R) • ((a : ℤ) : R) • y
    simp only [Int.cast_smul_eq_zsmul]
    exact hc)
  map_zero' := by
    rw [← LocalizedModule.zero_mk (S := D) (M := M) 1]
    exact LocalizedModule.zero_mk (S := S) (M := M) _
  map_add' x y := by
    induction x using LocalizedModule.induction_on with
    | h x a =>
      induction y using LocalizedModule.induction_on with
      | h y b =>
        rw [LocalizedModule.mk_add_mk]
        refine Eq.trans ?_ (LocalizedModule.mk_add_mk
          (s1 := ⟨((a : ℤ) : R), hDS _ a.2⟩) (s2 := ⟨((b : ℤ) : R), hDS _ b.2⟩)).symm
        refine congrArg₂ LocalizedModule.mk ?_ (Subtype.ext (Int.cast_mul _ _))
        change (b : ℤ) • x + (a : ℤ) • y = ((b : ℤ) : R) • x + ((a : ℤ) : R) • y
        rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]

/-- The canonical map `D⁻¹M → S⁻¹M` maps `x / d` to `x / d`. -/
theorem localizedToLocalized_mk (hDS : ∀ d ∈ D, ((d : ℤ) : R) ∈ S) (x : M) (d : D) :
    localizedToLocalized hDS (LocalizedModule.mk x d) =
      LocalizedModule.mk x ⟨((d : ℤ) : R), hDS _ d.2⟩ := rfl

/-- **Two localizations which agree.** Let `S ⊆ R` contain the integers of `D`, and let every
element of `S` divide an element of `D` up to `D`-torsion of `M`. Then the canonical map
`D⁻¹M → S⁻¹M` is an isomorphism. -/
theorem bijective_localizedToLocalized (hDS : ∀ d ∈ D, ((d : ℤ) : R) ∈ S)
    (h : DividesUpToTorsion D S M) :
    Bijective (localizedToLocalized hDS : LocalizedModule D M →+ LocalizedModule S M) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    induction x using LocalizedModule.induction_on with
    | h x a =>
      rw [localizedToLocalized_mk, ← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hx
      obtain ⟨⟨s, hs⟩, h1⟩ := hx
      have h1 : s • x = 0 := by
        rw [one_smul, smul_zero, smul_zero] at h1
        exact h1
      obtain ⟨w, m, hm, h2⟩ := h s hs
      obtain ⟨d, hd, h3⟩ := h2 x
      rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
      refine ⟨⟨d, hd⟩ * ⟨m, hm⟩, ?_⟩
      rw [one_smul, smul_zero, smul_zero]
      change (d * m) • x = 0
      rw [mul_smul, ← h3, smul_comm s w, h1, smul_zero, smul_zero]
  · intro y
    induction y using LocalizedModule.induction_on with
    | h y s =>
      obtain ⟨w, m, hm, h2⟩ := h s s.2
      obtain ⟨d, hd, h3⟩ := h2 y
      refine ⟨LocalizedModule.mk (w • y) ⟨m, hm⟩, ?_⟩
      rw [localizedToLocalized_mk, LocalizedModule.mk_eq]
      refine ⟨⟨((d : ℤ) : R), hDS _ hd⟩, ?_⟩
      change ((d : ℤ) : R) • (s : R) • w • y = ((d : ℤ) : R) • ((m : ℤ) : R) • y
      simp only [Int.cast_smul_eq_zsmul]
      exact h3

end Agree

/-! ### Homology theories -/

namespace GHomologyTheory

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- **The localization of a homology theory** at a multiplicative set `D` of integers:
`(X, A) ↦ D⁻¹h_q(X, A)`. -/
def localize (h : GHomologyTheory.{v} G) (D : Submonoid ℤ) : GHomologyTheory.{v} G where
  h q :=
    { obj := fun P => AddCommGrpCat.of (LocalizedModule D ((h.h q).obj P))
      map := fun f => AddCommGrpCat.ofHom (localizeHom D (h.map q f))
      map_id := fun P => by
        ext x
        refine (DFunLike.congr_fun (congrArg (localizeHom D) (AddMonoidHom.ext
          (h.map_id q P))) x).trans (localizeHom_id D x)
      map_comp := fun f f' => by
        ext x
        refine (DFunLike.congr_fun (congrArg (localizeHom D) (AddMonoidHom.ext fun z =>
          (h.map_map q f f' z).symm)) x).trans (localizeHom_comp D _ _ x) }
  δ q :=
    { app := fun P => AddCommGrpCat.ofHom (localizeHom D (h.d q P))
      naturality := fun P Q f => by
        ext x
        exact localizeHom_square D (h.d_map q f) x }
  exact_sub q P := exact_localizeHom D (h.exact_d_map q P)
  exact_space q P := exact_localizeHom D (h.exact_map_map q P)
  exact_pair q P := exact_localizeHom D (h.exact_map_d q P)
  homotopy q P Q f₀ f₁ H :=
    congrArg (fun f => AddCommGrpCat.ofHom (localizeHom D f)) (h.map_eq_of_gHomotopic q H)
  excision q P S hS := bijective_localizeHom D (h.excision q P S hS)

/-- The transformation `D⁻¹h → D⁻¹k` induced by a transformation `h → k` of homology theories. -/
def Hom.localize {h k : GHomologyTheory.{v} G} (t : Hom h k) (D : Submonoid ℤ) :
    Hom (h.localize D) (k.localize D) where
  app q :=
    { app := fun P => AddCommGrpCat.ofHom (localizeHom D ((t.app q).app P).hom)
      naturality := fun P Q f => by
        ext x
        exact localizeHom_square D (t.app_map q f) x }
  comm q P := by
    ext x
    exact localizeHom_square D (fun z => ConcreteCategory.congr_hom (t.comm q P) z) x

/-- The transformation `D⁻¹t` on fractions. -/
theorem Hom.localize_app_mk {h k : GHomologyTheory.{v} G} (t : Hom h k) (D : Submonoid ℤ) (q : ℤ)
    (P : GTopPair G) (x : (h.h q).obj P) (d : D) :
    ((t.localize D).app q).app P (LocalizedModule.mk x d) =
      LocalizedModule.mk ((t.app q).app P x) d :=
  localizeHom_mk D _ x d

end GHomologyTheory

end TopComb
