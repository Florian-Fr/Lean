module

public import TopComb.Cohomology.BorelPairs
public import TopComb.Cohomology.BorelLocalization
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Connecting

/-!
# A localized comparison lemma for pairs

Use the long exact sequence of the pair over a common base `BG`. A denominator
acts by the cup product with its pullback. The connecting map commutes with
this action up to the degree sign. This file supplies the identities used in
the relative form of tom Dieck, *Transformation Groups*, III.(4.36).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti AlgebraicTopology

namespace TopComb.PairLocalization

variable {G : Type} [Group G] {k : Type} [CommRing k] (M : ModuleCat.{0} k)

local notation "𝕜" => (ModuleCat.of k k)
local notation "BG" => TopCat.of (classifyingSpace G)

/-- Absolute cohomology. -/
abbrev H (X : TopCat.{0}) (n : ℕ) := X.singularCohomology 𝕜 k M n

/-- Relative cohomology. -/
abbrev R (P : TopPair.{0}) (n : ℕ) := P.singularCohomology 𝕜 k M n

variable {X Y : TopCat.{0}} {P Q : TopPair.{0}}

/-- Pullback on the ambient space. -/
abbrev pull (f : X ⟶ Y) (n : ℕ) : H M Y n →ₗ[k] H M X n :=
  (TopCat.singularCohomologyMap f n).hom

/-- Pullback on the pair. -/
abbrev rel (f : Q ⟶ P) (n : ℕ) : R M P n →ₗ[k] R M Q n :=
  (TopPair.singularCohomologyMap f n).hom

/-- Passage to absolute cohomology. -/
abbrev forget (P : TopPair.{0}) (n : ℕ) : R M P n →ₗ[k] H M P.fst n :=
  (P.singularCohomologyπ 𝕜 k M n).hom

/-- Boundary of the pair. -/
abbrev delta (P : TopPair.{0}) (n : ℕ) : H M P.snd n →ₗ[k] R M P (n + 1) :=
  (P.singularCohomologyδ 𝕜 k M n (n + 1) rfl).hom

/-- Action of a homogeneous class on absolute cohomology. -/
def act (p : X ⟶ BG) (s : BorelClass G k) (n : ℕ) :
    H M X n →ₗ[k] H M X (s.1 + n) :=
  X.singularCup k (λ_ 𝕜).inv (λ_ M).hom s.1 n _ rfl (pull 𝕜 p s.1 s.2)

/-- Action of a homogeneous class on relative cohomology. -/
def cup (P : TopPair.{0}) (p : P.fst ⟶ BG) (s : BorelClass G k)
    {n m : ℕ} (h : s.1 + n = m) : R M P n →ₗ[k] R M P m :=
  P.singularCup k (λ_ 𝕜).inv (λ_ M).hom s.1 n m h (pull 𝕜 p s.1 s.2)

variable {M} {n : ℕ}

theorem pull_act (f : X ⟶ Y) (p : Y ⟶ BG) (s : BorelClass G k) (x : H M Y n) :
    pull M f _ (act M p s n x) = act M (f ≫ p) s n (pull M f n x) := by
  unfold act pull
  rw [TopCat.singularCohomologyMap_comp]
  exact (TopCat.singularCup_naturality f k (λ_ 𝕜).inv (λ_ M).hom _ _ _ rfl _ _).symm

theorem rel_cup (f : Q ⟶ P) (p : P.fst ⟶ BG) (s : BorelClass G k) (x : R M P n) :
    rel M f _ (cup M P p s rfl x) =
      cup M Q (TopPair.Hom.fst f ≫ p) s rfl (rel M f n x) := by
  unfold cup pull
  rw [TopCat.singularCohomologyMap_comp]
  exact (TopPair.singularCup_naturality k f (λ_ 𝕜).inv (λ_ M).hom _ _ _ rfl _ _).symm

theorem forget_cup (p : P.fst ⟶ BG) (s : BorelClass G k) (x : R M P n) :
    forget M P _ (cup M P p s rfl x) = act M p s n (forget M P n x) :=
  TopPair.singularCohomologyπ_singularCup k P (λ_ 𝕜).inv (λ_ M).hom _ _ _ rfl _ _

theorem cup_delta (p : P.fst ⟶ BG) (s : BorelClass G k) (x : H M P.snd n) :
    cup M P p s rfl (delta M P n x) =
      ((-1 : ℤ) ^ s.1) • delta M P _ (act M (P.map ≫ p) s n x) := by
  have he := TopPair.singularCohomologyδ_singularCup k P (λ_ 𝕜).inv (λ_ M).hom
    rfl rfl rfl rfl (pull 𝕜 p s.1 s.2) x
  unfold act pull
  rw [TopCat.singularCohomologyMap_comp]
  refine Eq.trans ?_ (congrArg (((-1 : ℤ) ^ s.1) • ·) he).symm
  rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_zsmul]
  rfl

theorem rel_delta (f : Q ⟶ P) (x : H M P.snd n) :
    rel M f _ (delta M P n x) = delta M Q n (pull M (TopPair.Hom.snd f) n x) :=
  ConcreteCategory.congr_hom
    (TopPair.singularCohomologyδ_naturality (R := 𝕜) (k := k) (M := M) f n _ rfl) x

theorem pull_forget (f : Q ⟶ P) (x : R M P n) :
    pull M (TopPair.Hom.fst f) n (forget M P n x) = forget M Q n (rel M f n x) :=
  ConcreteCategory.congr_hom
    (TopPair.singularCohomologyπ_naturality (R := 𝕜) (k := k) (M := M) f n) x

theorem pull_restrict (f : Q ⟶ P) (x : H M P.fst n) :
    pull M (TopPair.Hom.snd f) n (pull M P.map n x) =
      pull M Q.map n (pull M (TopPair.Hom.fst f) n x) := by
  have he := congrArg (fun g => TopCat.singularCohomologyMap (R := 𝕜) (k := k) (M := M) g n)
    (TopPair.Hom.w f)
  rw [TopCat.singularCohomologyMap_comp, TopCat.singularCohomologyMap_comp] at he
  exact ConcreteCategory.congr_hom he x

theorem restrict_forget (x : R M P n) : pull M P.map n (forget M P n x) = 0 :=
  ConcreteCategory.congr_hom (P.singularCohomologyπ_comp_singularCohomologyMap 𝕜 k M n) x

theorem delta_restrict (x : H M P.fst n) : delta M P n (pull M P.map n x) = 0 :=
  ConcreteCategory.congr_hom (P.singularCohomologyMap_comp_singularCohomologyδ 𝕜 k M n _ rfl) x

theorem lift_forget {x : H M P.fst n} (h : pull M P.map n x = 0) :
    ∃ y, forget M P n y = x :=
  ((ShortComplex.moduleCat_exact_iff _).mp (P.singularCohomology_exact_space 𝕜 k M n)) x h

theorem lift_restrict {x : H M P.snd n} (h : delta M P n x = 0) :
    ∃ y, pull M P.map n y = x :=
  ((ShortComplex.moduleCat_exact_iff _).mp (P.singularCohomology_exact_subspace 𝕜 k M n _ rfl)) x h

theorem lift_delta {x : R M P (n + 1)} (h : forget M P (n + 1) x = 0) :
    ∃ y, delta M P n y = x :=
  ((ShortComplex.moduleCat_exact_iff _).mp (P.singularCohomology_exact_relative 𝕜 k M n _ rfl)) x h

theorem forget_zero_inj {x : R M P 0} (h : forget M P 0 x = 0) : x = 0 := by
  apply (ModuleCat.mono_iff_injective (P.singularCohomologyπ 𝕜 k M 0)).mp inferInstance
  rw [map_zero]
  exact h

end TopComb.PairLocalization
