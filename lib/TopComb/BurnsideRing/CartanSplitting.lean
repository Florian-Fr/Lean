module

public import TopComb.BurnsideRing.CartanCharacters

/-!
# Splitting modules over the representation ring at p-regular Cartan subgroups

The algebraic statement behind tom Dieck IV (10.21) for finite groups. A module over
the representation ring is viewed as a Burnside module via linearization. Its p-local
part is the product of its localizations at the p-regular Cartan subgroups, by the
canonical maps between localizations. The proof applies whenever the non-Cartan
localizations vanish.
-/

@[expose] public section

noncomputable section

namespace TopComb.BurnsideRing

open MulAction TauCeti

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
  (M : Type*) [AddCommGroup M] [Module (BurnsideRing G) M]

/-- The map from the p-local module to its localization at q(S,p). -/
def pToMark (S : Subgroup G) (p : ℕ) [Fact p.Prime] :
    LocalizedModule (pSubmonoid G p) M →ₗ[BurnsideRing G]
      LocalizedModule (primeIdeal S p).primeCompl M :=
  IsLocalizedModule.liftOfLE (pSubmonoid G p) _ (pSubmonoid_le_primeCompl S)
    (LocalizedModule.mkLinearMap _ _) (LocalizedModule.mkLinearMap _ _)

lemma pToMark_mk (S : Subgroup G) (m : M) (d : pSubmonoid G p) :
    pToMark M S p (LocalizedModule.mk m d) =
      LocalizedModule.mk m (⟨d, pSubmonoid_le_primeCompl S d.2⟩ : (primeIdeal S p).primeCompl) := by
  rw [pToMark, IsLocalizedModule.mk_eq_mk', IsLocalizedModule.liftOfLE_mk',
    ← IsLocalizedModule.mk_eq_mk']

variable {M} {S H : Subgroup G}

/-- An element vanishes at q(S,p) if and only if some scalar outside q(S,p) kills it. -/
lemma pToMark_eq_zero_iff (x : LocalizedModule (pSubmonoid G p) M) :
    pToMark M S p x = 0 ↔ ∃ a ∉ primeIdeal S p, a • x = 0 := by
  constructor
  · induction x using LocalizedModule.induction_on with
    | h m d =>
      intro h
      rw [pToMark_mk, ← LocalizedModule.zero_mk (1 : (primeIdeal S p).primeCompl)] at h
      obtain ⟨a, ha⟩ := LocalizedModule.mk_eq.mp h
      rw [one_smul, smul_zero, smul_zero, Submonoid.smul_def] at ha
      exact ⟨a, a.2, by rw [LocalizedModule.smul'_mk, ha, LocalizedModule.zero_mk]⟩
  · rintro ⟨a, ha, hx⟩
    apply IsLocalizedModule.smul_injective
      (LocalizedModule.mkLinearMap (primeIdeal S p).primeCompl M) (⟨a, ha⟩ : (primeIdeal S p).primeCompl)
    change a • pToMark M S p x = a • (0 : LocalizedModule (primeIdeal S p).primeCompl M)
    rw [← map_smul, hx, map_zero, smul_zero]

variable (hH : ¬ p ∣ Nat.card H.WeylGroup) (hS : primeIdeal S p = primeIdeal H p)

include hS

/-- Projection onto the corresponding block has precisely the kernel of localization. -/
theorem pToMark_eq_zero_iff_block (x : LocalizedModule (pSubmonoid G p) M) :
    pToMark M S p x = 0 ↔ blockIdempotent hH • x = 0 := by
  rw [pToMark_eq_zero_iff, hS]
  constructor
  · rintro ⟨a, ha, hx⟩
    obtain ⟨w, hw⟩ := exists_mul_blockIdempotent hH ha
    rw [← hw, mul_comm _ w, mul_comm _ (blockIdempotent hH), mul_smul, mul_smul,
      IsScalarTower.algebraMap_smul, hx, smul_zero, smul_zero]
  · intro hx
    obtain ⟨a, ha, he⟩ := exists_mul_blockIdempotent_eq_self hH
    exact ⟨a, ha, by
      rw [← IsScalarTower.algebraMap_smul (PLocal G p) a, ← he, mul_smul, hx, smul_zero]⟩

theorem pToMark_block (x : LocalizedModule (pSubmonoid G p) M) :
    pToMark M S p (blockIdempotent hH • x) = pToMark M S p x := by
  rw [← sub_eq_zero, ← map_sub, pToMark_eq_zero_iff_block hH hS, smul_sub,
    ← mul_smul, (isIdempotentElem_blockIdempotent hH).eq, sub_self]

omit hS

/-- Every q-local fraction for a finite group comes from a p-local element. -/
theorem surjective_pToMark (M : Type*) [AddCommGroup M] [Module (BurnsideRing G) M]
    (S : Subgroup G) (p : ℕ) [Fact p.Prime] : Function.Surjective (pToMark M S p) := by
  obtain ⟨i, hi⟩ := exists_definingClass (p := p) S
  intro y
  induction y using LocalizedModule.induction_on with
  | h m a =>
    have ha : (a : BurnsideRing G) ∉ primeIdeal i.val.out p := by rw [← hi]; exact a.2
    obtain ⟨w, hw⟩ := exists_mul_blockIdempotent i.2 ha
    let z := LocalizedModule.mk m (1 : pSubmonoid G p)
    refine ⟨w • z, ?_⟩
    apply IsLocalizedModule.smul_injective (LocalizedModule.mkLinearMap _ M) a
    change (a : BurnsideRing G) • pToMark M S p (w • z) =
      (a : BurnsideRing G) • LocalizedModule.mk m a
    rw [← map_smul, LocalizedModule.smul'_mk, show LocalizedModule.mk ((a : BurnsideRing G) • m) a =
      LocalizedModule.mk m 1 from LocalizedModule.mk_cancel a m,
      show LocalizedModule.mk m (1 : (primeIdeal S p).primeCompl) = pToMark M S p z
        from (pToMark_mk M S m 1).symm, ← sub_eq_zero, ← map_sub,
      pToMark_eq_zero_iff_block i.2 hi, smul_sub,
      ← IsScalarTower.algebraMap_smul (PLocal G p) (a : BurnsideRing G), ← mul_smul,
      ← mul_smul, mul_comm (blockIdempotent i.2), mul_right_comm, hw, sub_self]


/-- Every prime detected by the representation ring is represented by a regular Cartan class. -/
theorem exists_regularCartanClass (H : Subgroup G)
    (h : IsFiniteRegularCartan p (pResidual p H)) :
    ∃ i : RegularCartanClass G p, primeIdeal i.val.out p = primeIdeal H p := by
  let o := OrbitType.mk (pResidual p H)
  have hc := OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out o)
  exact ⟨⟨o, (isFiniteRegularCartan_congr hc).mpr h⟩,
    (primeIdeal_eq_of_isConjugate hc p).trans (primeIdeal_pResidual H)⟩

variable (M)

/-- The simultaneous localization map indexed by the regular Cartan classes. -/
def pToCartan (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (M : Type*) [AddCommGroup M] [Module (BurnsideRing G) M] :
    LocalizedModule (pSubmonoid G p) M →ₗ[BurnsideRing G]
      ∀ i : RegularCartanClass G p, LocalizedModule (primeIdeal i.val.out p).primeCompl M :=
  LinearMap.pi fun i => pToMark M i.val.out p

/-- The map is onto for arbitrary Burnside modules. Each regular Cartan class
uses a distinct idempotent, so its lift vanishes at all the other components. -/
theorem surjective_pToCartan (p : ℕ) [Fact p.Prime] :
    Function.Surjective (pToCartan G p M) := by
  classical
  let := Fintype.ofFinite (RegularCartanClass G p)
  intro y
  choose z hz using fun i : RegularCartanClass G p => surjective_pToMark M i.val.out p (y i)
  choose d hd using fun i : RegularCartanClass G p => exists_definingClass (p := p) i.val.out
  refine ⟨∑ i, blockIdempotent (d i).2 • z i, ?_⟩
  funext i
  rw [pToCartan, LinearMap.pi_apply, map_sum, Finset.sum_eq_single i]
  · rw [pToMark_block (d i).2 (hd i), hz]
  · intro j _ hji
    rw [pToMark_eq_zero_iff_block (d i).2 (hd i), ← mul_smul]
    have hne : d i ≠ d j := fun e => hji (regularCartanClass_eq
      ((hd j).trans (by rw [← e, ← hd i])))
    rw [blockIdempotent_mul_eq_zero hne, zero_smul]
  · simp

/-- Injectivity requires only that the localizations outside the Cartan support vanish. -/
theorem injective_pToCartan
    (hs : ∀ H : Subgroup G, ¬ IsFiniteRegularCartan p (pResidual p H) →
      Subsingleton (LocalizedModule (primeIdeal H p).primeCompl M)) :
    Function.Injective (pToCartan G p M) := by
  classical
  let := Fintype.ofFinite (DefiningClass G p)
  rw [injective_iff_map_eq_zero]
  intro x hx
  have he (i : DefiningClass G p) : blockIdempotent i.2 • x = 0 := by
    by_cases hi : IsFiniteRegularCartan p (pResidual p i.val.out)
    · obtain ⟨j, hj⟩ := exists_regularCartanClass _ hi
      exact (pToMark_eq_zero_iff_block i.2 hj x).mp (congrFun hx j)
    · let := hs _ hi
      exact (pToMark_eq_zero_iff_block i.2 rfl x).mp (Subsingleton.elim _ _)
  calc
    x = (1 : PLocal G p) • x := (one_smul _ _).symm
    _ = 0 := by rw [← sum_blockIdempotent, Finset.sum_smul]; exact Finset.sum_eq_zero fun i _ => he i

/-- Modules over R(G) have support contained in the support computed in IV (10.20). -/
theorem subsingleton_localizedModule_of_not_cartan (k : Type*) [Field k] [CharZero k]
    [Module (repRing k G) M] [IsScalarTower (BurnsideRing G) (repRing k G) M]
    (H : Subgroup G) (h : ¬ IsFiniteRegularCartan p (pResidual p H)) :
    Subsingleton (LocalizedModule (primeIdeal H p).primeCompl M) := by
  have hR := (nontrivial_localizedModule_repRing_iff k H (p := p)).not.mpr h
  rw [not_nontrivial_iff_subsingleton, LocalizedModule.subsingleton_iff] at hR
  obtain ⟨a, ha, hz⟩ := hR (1 : repRing k G)
  rw [Algebra.smul_def, mul_one] at hz
  rw [LocalizedModule.subsingleton_iff]
  exact fun m => ⟨a, ha, by rw [← IsScalarTower.algebraMap_smul (repRing k G), hz, zero_smul]⟩

variable (k : Type*) [Field k] [CharZero k] [Module (repRing k G) M]
  [IsScalarTower (BurnsideRing G) (repRing k G) M]

/-- **IV (10.21)**, algebraic form. The p-local part of a representation-ring module
is the product of its localizations at p-regular Cartan classes. -/
def cartanProductEquiv (p : ℕ) [Fact p.Prime] :
    LocalizedModule (pSubmonoid G p) M ≃ₗ[BurnsideRing G]
      ∀ i : RegularCartanClass G p, LocalizedModule (primeIdeal i.val.out p).primeCompl M :=
  LinearEquiv.ofBijective (pToCartan G p M)
    ⟨injective_pToCartan M (subsingleton_localizedModule_of_not_cartan M k),
      surjective_pToCartan M p⟩

lemma cartanProductEquiv_mk (p : ℕ) [Fact p.Prime] (m : M) (d : pSubmonoid G p)
    (i : RegularCartanClass G p) :
    cartanProductEquiv M k p (LocalizedModule.mk m d) i = LocalizedModule.mk m
      (⟨d, pSubmonoid_le_primeCompl i.val.out d.2⟩ : (primeIdeal i.val.out p).primeCompl) :=
  pToMark_mk M _ m d

/-- Naturality of the simultaneous localization maps for all A(G)-linear maps. -/
theorem pToCartan_natural {N : Type*} [AddCommGroup N] [Module (BurnsideRing G) N]
    (f : M →ₗ[BurnsideRing G] N) (x : LocalizedModule (pSubmonoid G p) M)
    (i : RegularCartanClass G p) :
    pToCartan G p N (LocalizedModule.map _ f x) i =
      LocalizedModule.map _ f (pToCartan G p M x i) := by
  induction x using LocalizedModule.induction_on with
  | h m d => simp only [pToCartan, LinearMap.pi_apply, LocalizedModule.map_mk, pToMark_mk]

variable {R : Type*} [CommRing R] [Algebra (BurnsideRing G) R]

/-- Each change of localization is multiplicative for an algebra. -/
lemma pToMark_mul (S : Subgroup G) (x y : LocalizedModule (pSubmonoid G p) R) :
    pToMark R S p (x * y) = pToMark R S p x * pToMark R S p y := by
  induction x using LocalizedModule.induction_on with
  | h m d =>
    induction y using LocalizedModule.induction_on with
    | h n e =>
      rw [LocalizedModule.mk_mul_mk, pToMark_mk, pToMark_mk, pToMark_mk, LocalizedModule.mk_mul_mk]
      rfl

variable [Algebra (repRing k G) R] [IsScalarTower (BurnsideRing G) (repRing k G) R]

/-- The splitting of IV (10.21) as a ring isomorphism for any commutative R(G)-algebra. -/
def cartanRingEquiv (p : ℕ) [Fact p.Prime] :
    LocalizedModule (pSubmonoid G p) R ≃+*
      ∀ i : RegularCartanClass G p, LocalizedModule (primeIdeal i.val.out p).primeCompl R where
  toEquiv := (cartanProductEquiv R k p).toEquiv
  map_mul' x y := funext fun i => pToMark_mul i.val.out x y
  map_add' x y := map_add (cartanProductEquiv R k p) x y

lemma cartanRingEquiv_apply (x : LocalizedModule (pSubmonoid G p) R)
    (i : RegularCartanClass G p) :
    cartanRingEquiv k p x i = pToMark R i.val.out p x := rfl

end TopComb.BurnsideRing
