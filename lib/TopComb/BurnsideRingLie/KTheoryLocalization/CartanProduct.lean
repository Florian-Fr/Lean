module

public import TopComb.BurnsideRingLie.KTheoryLocalization.CartanSupport
public import TopComb.BurnsideRingLie.KTheoryLocalization.ProductLocalization

/-!
# Modules over the representation ring are products over the regular Cartan subgroups

Let `G` be a compact Lie group, `R(G)` its ring of continuous representations, and `p` a prime
number. Every module `M` over `R(G)` is a module over the Burnside ring `A(G)` by the equivariant
Euler characteristic `χ_G : A(G) → R(G)`. The canonical map

`M_(p) → ∏ M_{q(S, p)}`,

where `(S)` runs over the finite set `C(p)` of conjugacy classes of `p`-regular Cartan subgroups, is
an isomorphism (`toCartanPi_bijective`), and an isomorphism of rings if `M` is a commutative algebra
over `R(G)` (`cartanPiRingEquiv`). This is the algebraic part of T. tom Dieck, *Transformation
Groups* (de Gruyter, 1987), Corollary IV.(10.21) (p. 291). There is no finiteness condition on `M`.
The maps are natural for all `A(G)`-linear maps (`toCartanPi_map`).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti TauCeti.Lie

namespace TopComb

/-! ### The integers prime to `p` -/

/-- The multiplicative set of the integers prime to `p` in a commutative ring `A`. The localization
at this set is the localization `M ↦ M_(p)` of abelian groups. -/
def integersPrimeTo (A : Type*) [CommRing A] (p : ℕ) [Fact p.Prime] : Submonoid A where
  carrier := {x | ∃ n : ℤ, ¬ (p : ℤ) ∣ n ∧ (n : A) = x}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, (Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).not_dvd_mul ha hb,
      Int.cast_mul a b⟩
  one_mem' := ⟨1, fun h => (Fact.out : p.Prime).one_lt.ne'
    (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h), Int.cast_one⟩

theorem mem_integersPrimeTo {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime] {x : A} :
    x ∈ integersPrimeTo A p ↔ ∃ n : ℤ, ¬ (p : ℤ) ∣ n ∧ (n : A) = x := Iff.rfl

namespace LieBurnsideRing

attribute [local instance] finiteFixedOrbits_of_fact locallyPathConnectedSpace_of_fact

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] {p : ℕ} [hp : Fact p.Prime]

/-- An integer prime to `p` does not lie in `q(H, p)`. -/
theorem integersPrimeTo_le_primeCompl (H : SubgroupSpace G) :
    integersPrimeTo (LieBurnsideRing G) p ≤ (primeIdeal H p).primeCompl := by
  rintro _ ⟨n, hn, rfl⟩ h
  rw [SetLike.mem_coe, mem_primeIdeal, map_intCast, Int.cast_id] at h
  exact hn h

/-! ### The prime ideals over the kernel of the Euler characteristic -/

/-- A prime ideal which contains the kernel of `χ_G` contains the kernel of `φ_S` for a Cartan
subgroup `S`. -/
theorem exists_cartanClass_ker_le (k : Type) [Field k] [CharZero k] [TopologicalSpace k]
    [IsTopologicalRing k] (Q : Ideal (LieBurnsideRing G)) [hQ : Q.IsPrime]
    (h : RingHom.ker (eulerCharacter k G) ≤ Q) :
    ∃ c : cartanClasses G, ∀ x, mark c.1.rep x = 0 → x ∈ Q := by
  classical
  have := Fintype.ofFinite (cartanClasses G)
  by_contra! hc
  choose a ha ha' using hc
  have h1 : ∏ c, a c ∈ Q := h ((eulerCharacter_eq_zero_iff_cartanClasses k _).2 fun c => by
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ c) (ha c))
  obtain ⟨c, -, hc⟩ := (Ideal.IsPrime.prod_mem_iff (p := Q)).1 h1
  exact ha' c hc

/-- A prime ideal which contains the kernel of `χ_G` and no integer prime to `p` is contained in
`q(S, p)` for a `p`-regular Cartan subgroup `S`. -/
theorem exists_regularCartanClass_le (k : Type) [Field k] [CharZero k] [TopologicalSpace k]
    [IsTopologicalRing k] (Q : Ideal (LieBurnsideRing G)) [Q.IsPrime]
    (h : RingHom.ker (eulerCharacter k G) ≤ Q)
    (hdisj : Disjoint (integersPrimeTo (LieBurnsideRing G) p : Set (LieBurnsideRing G)) Q) :
    ∃ c : regularCartanClasses G p, Q ≤ primeIdeal c.1.rep p := by
  obtain ⟨c, hc⟩ := exists_cartanClass_ker_le k Q h
  obtain ⟨K, hK, hq⟩ := exists_isPRegularCartan_primeIdeal_eq (p := p) (isCartanSubgroup_rep c)
  refine ⟨⟨_, mk_mem_regularCartanClasses_iff.2 hK⟩, fun x hx => ?_⟩
  rw [primeIdeal_congr (SubgroupClassSpace.mk K).mk_rep p, hq, mem_primeIdeal]
  by_contra hn
  have h1 : x - ((mark c.1.rep x : ℤ) : LieBurnsideRing G) ∈ Q :=
    hc _ (by rw [map_sub, map_intCast, Int.cast_id, sub_self])
  have h2 := Q.sub_mem hx h1
  rw [sub_sub_cancel] at h2
  exact Set.disjoint_left.1 hdisj ⟨_, hn, rfl⟩ h2

/-- The ideals `q(S, p)` of different classes of `p`-regular Cartan subgroups are different. -/
theorem primeIdeal_injective_regularCartanClasses :
    Function.Injective fun c : regularCartanClasses G p => primeIdeal c.1.rep p := fun c d h =>
  Subtype.ext ((c.1.mk_rep.symm.trans (mk_eq_mk_of_isPRegularCartan (isPRegularCartan_rep c)
    (isPRegularCartan_rep d) h)).trans d.1.mk_rep)

/-- For different classes `(S)`, `(T)` of `p`-regular Cartan subgroups there are `s ∉ q(S, p)` and
`t ∉ q(T, p)` with `χ_G(s t) = 0`. -/
theorem exists_mul_mem_ker (k : Type) [Field k] [CharZero k] [TopologicalSpace k]
    [IsTopologicalRing k] {c d : regularCartanClasses G p} (h : c ≠ d) :
    ∃ s ∉ primeIdeal c.1.rep p, ∃ t ∉ primeIdeal d.1.rep p,
      s * t ∈ RingHom.ker (eulerCharacter k G) := by
  obtain ⟨s, hs, hs'⟩ := exists_notMem_forall_mark_eq_zero
    (fun e : {e : cartanClasses G // primeIdeal e.1.rep p ≠ primeIdeal c.1.rep p} => e.1.1.rep)
    c.1.rep p fun e => e.2
  obtain ⟨t, ht, ht'⟩ := exists_notMem_forall_mark_eq_zero
    (fun e : {e : cartanClasses G // primeIdeal e.1.rep p = primeIdeal c.1.rep p} => e.1.1.rep)
    d.1.rep p fun e he => h (primeIdeal_injective_regularCartanClasses (e.2.symm.trans he))
  refine ⟨s, hs, t, ht, (eulerCharacter_eq_zero_iff_cartanClasses k _).2 fun e => ?_⟩
  rw [map_mul]
  by_cases he : primeIdeal e.1.rep p = primeIdeal c.1.rep p
  · rw [ht' ⟨e, he⟩, mul_zero]
  · rw [hs' ⟨e, he⟩, zero_mul]

/-! ### The splitting -/

variable (p) (M : Type*) [AddCommGroup M] [Module (LieBurnsideRing G) M]

/-- **The canonical map** `M_(p) → ∏ M_{q(S, p)}`, where `(S)` runs over the conjugacy classes of
`p`-regular Cartan subgroups. -/
def toCartanPi : LocalizedModule (integersPrimeTo (LieBurnsideRing G) p) M →ₗ[LieBurnsideRing G]
    ∀ c : regularCartanClasses G p, LocalizedModule (primeIdeal c.1.rep p).primeCompl M :=
  toLocalizedPi M (fun c : regularCartanClasses G p => primeIdeal c.1.rep p)
    fun c => integersPrimeTo_le_primeCompl c.1.rep

/-- The canonical map sends a fraction `m/n` to the family of the fractions `m/n`. -/
theorem toCartanPi_mk (m : M) (n : integersPrimeTo (LieBurnsideRing G) p)
    (c : regularCartanClasses G p) :
    toCartanPi p M (LocalizedModule.mk m n) c = LocalizedModule.mk m
      (⟨n, integersPrimeTo_le_primeCompl c.1.rep n.2⟩ : (primeIdeal c.1.rep p).primeCompl) :=
  toLocalizedPrime_mk M _ _ m n

variable {M} in
/-- **Naturality** of the canonical map for all `A(G)`-linear maps. -/
theorem toCartanPi_map {N : Type*} [AddCommGroup N] [Module (LieBurnsideRing G) N]
    (f : M →ₗ[LieBurnsideRing G] N)
    (x : LocalizedModule (integersPrimeTo (LieBurnsideRing G) p) M)
    (c : regularCartanClasses G p) :
    toCartanPi p N (LocalizedModule.map _ f x) c = LocalizedModule.map _ f (toCartanPi p M x c) :=
  toLocalizedPrime_map f _ (integersPrimeTo_le_primeCompl c.1.rep) x

/-- The canonical map is an isomorphism for all `A(G)`-modules which are annihilated by the kernel
of `χ_G : A(G) → R(G)`. -/
theorem toCartanPi_bijective_of_ker (k : Type) [Field k] [CharZero k] [TopologicalSpace k]
    [IsTopologicalRing k]
    (hM : RingHom.ker (eulerCharacter k G) ≤ Module.annihilator (LieBurnsideRing G) M) :
    Function.Bijective (toCartanPi (G := G) p M) :=
  toLocalizedPi_bijective M _ _
    (fun _ _ h => by
      obtain ⟨s, hs, t, ht, hst⟩ := exists_mul_mem_ker k h
      exact ⟨s, hs, t, ht, hM hst⟩)
    fun Q _ hdisj hQ => exists_regularCartanClass_le k Q (hM.trans hQ) hdisj

variable (k : Type) [Field k] [CharZero k] [TopologicalSpace k] [IsTopologicalRing k]

/-- The kernel of `χ_G` annihilates the modules over `R(G)`. -/
theorem ker_eulerCharacter_le_annihilator [Module (contRepRing k G) M]
    [IsScalarTower (LieBurnsideRing G) (contRepRing k G) M] :
    RingHom.ker (eulerCharacter k G) ≤ Module.annihilator (LieBurnsideRing G) M := fun a ha =>
  Module.mem_annihilator.2 fun m => by
    rw [← IsScalarTower.algebraMap_smul (contRepRing k G) a m, algebraMap_contRepRing,
      RingHom.mem_ker.1 ha]
    exact zero_smul (contRepRing k G) m

/-- **Modules over the representation ring** (tom Dieck, *Transformation Groups*, Corollary
IV.(10.21) (p. 291), algebraic form): for every `R(G)`-module `M` the canonical map
`M_(p) → ∏ M_{q(S, p)}` to the product over the conjugacy classes of `p`-regular Cartan subgroups is
bijective. -/
theorem toCartanPi_bijective [Module (contRepRing k G) M]
    [IsScalarTower (LieBurnsideRing G) (contRepRing k G) M] :
    Function.Bijective (toCartanPi (G := G) p M) :=
  toCartanPi_bijective_of_ker p M k (ker_eulerCharacter_le_annihilator M k)

/-- The isomorphism `M_(p) ≅ ∏ M_{q(S, p)}` of `A(G)`-modules. -/
def cartanPiEquiv [Module (contRepRing k G) M]
    [IsScalarTower (LieBurnsideRing G) (contRepRing k G) M] :
    LocalizedModule (integersPrimeTo (LieBurnsideRing G) p) M ≃ₗ[LieBurnsideRing G]
      ∀ c : regularCartanClasses G p, LocalizedModule (primeIdeal c.1.rep p).primeCompl M :=
  LinearEquiv.ofBijective (toCartanPi p M) (toCartanPi_bijective p M k)

/-- The localizations of an `R(G)`-module at the remaining ideals `q(H, p)` vanish. -/
theorem subsingleton_localized_of_not_exists [Module (contRepRing k G) M]
    [IsScalarTower (LieBurnsideRing G) (contRepRing k G) M] (H : SubgroupSpace G)
    (h : ¬ ∃ S : SubgroupSpace G, BurnsideRing.IsPRegularCartan p S.toSubgroup ∧
      primeIdeal S p = primeIdeal H p) :
    Subsingleton (LocalizedModule (primeIdeal H p).primeCompl M) := by
  rw [← nontrivial_localized_contRepRing_iff_exists k, nontrivial_localized_contRepRing_iff_ker]
    at h
  push Not at h
  obtain ⟨a, ha, haH⟩ := h
  exact LocalizedModule.subsingleton_iff.2 fun m => ⟨a, haH,
    Module.mem_annihilator.1 (ker_eulerCharacter_le_annihilator M k ha) m⟩

variable (R : Type*) [CommRing R] [Algebra (LieBurnsideRing G) R] [Algebra (contRepRing k G) R]
  [IsScalarTower (LieBurnsideRing G) (contRepRing k G) R]

/-- **Algebras over the representation ring** (tom Dieck, *Transformation Groups*, Corollary
IV.(10.21) (p. 291), algebraic form): for every commutative `R(G)`-algebra `R` the canonical map
`R_(p) → ∏ R_{q(S, p)}` is an isomorphism of rings. -/
def cartanPiRingEquiv :
    LocalizedModule (integersPrimeTo (LieBurnsideRing G) p) R ≃+*
      ∀ c : regularCartanClasses G p, LocalizedModule (primeIdeal c.1.rep p).primeCompl R :=
  RingEquiv.ofBijective (toLocalizedPiRingHom
    (fun c : regularCartanClasses G p => primeIdeal c.1.rep p)
    (fun c => integersPrimeTo_le_primeCompl c.1.rep) R) (toCartanPi_bijective p R k)

/-- The isomorphism of rings is the canonical map. -/
theorem cartanPiRingEquiv_apply
    (x : LocalizedModule (integersPrimeTo (LieBurnsideRing G) p) R) :
    cartanPiRingEquiv p k R x = toCartanPi p R x := rfl

end LieBurnsideRing

end TopComb
