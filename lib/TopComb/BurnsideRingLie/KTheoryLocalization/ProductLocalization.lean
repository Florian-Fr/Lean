module

public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime

/-!
# Modules which are products of localizations

Let `T` be a multiplicative subset of a commutative ring `A` and let `q i`, `i ∈ J`, be finitely
many prime ideals of `A` which are disjoint from `T`. For every `A`-module `M` there is a canonical
map `T⁻¹M → ∏ i, M_(q i)` (`toLocalizedPi`). It is bijective (`toLocalizedPi_bijective`) if

* for `i ≠ j` there are `s ∉ q i` and `t ∉ q j` with `s t M = 0`;
* every prime ideal which is disjoint from `T` and contains the annihilator of `M` is contained in
  one of the ideals `q i`.

This is the commutative algebra of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987),
IV.(10.10) (p. 288), in a form which refers only to the ideals in the support of `M`. The module `M`
is not assumed to be finitely generated.
-/

@[expose] public section

noncomputable section

namespace TopComb

variable {A : Type*} [CommRing A] {T : Submonoid A} (M : Type*) [AddCommGroup M] [Module A M]

/-! ### Changes of the localization -/

/-- The canonical map `T⁻¹M → M_q` for a prime ideal `q` which is disjoint from `T`. -/
def toLocalizedPrime (q : Ideal A) [q.IsPrime] (hT : T ≤ q.primeCompl) :
    LocalizedModule T M →ₗ[A] LocalizedModule q.primeCompl M :=
  IsLocalizedModule.liftOfLE T q.primeCompl hT (LocalizedModule.mkLinearMap _ _)
    (LocalizedModule.mkLinearMap _ _)

/-- `T⁻¹M → M_q` maps the fraction `m/t` to the fraction `m/t`. -/
theorem toLocalizedPrime_mk (q : Ideal A) [q.IsPrime] (hT : T ≤ q.primeCompl) (m : M) (t : T) :
    toLocalizedPrime M q hT (LocalizedModule.mk m t) =
      LocalizedModule.mk m (⟨t, hT t.2⟩ : q.primeCompl) := by
  rw [toLocalizedPrime, IsLocalizedModule.mk_eq_mk', IsLocalizedModule.liftOfLE_mk',
    ← IsLocalizedModule.mk_eq_mk']

variable {M} in
/-- The canonical maps between localizations are natural for `A`-linear maps. -/
theorem toLocalizedPrime_map {N : Type*} [AddCommGroup N] [Module A N] (f : M →ₗ[A] N)
    (q : Ideal A) [q.IsPrime] (hT : T ≤ q.primeCompl) (x : LocalizedModule T M) :
    toLocalizedPrime N q hT (LocalizedModule.map T f x) =
      LocalizedModule.map q.primeCompl f (toLocalizedPrime M q hT x) := by
  induction x using LocalizedModule.induction_on with
  | h m t => simp only [LocalizedModule.map_mk, toLocalizedPrime_mk]

/-- For a commutative `A`-algebra `R` the canonical map `T⁻¹R → R_q` is multiplicative. -/
theorem toLocalizedPrime_mul {R : Type*} [CommRing R] [Algebra A R] (q : Ideal A) [q.IsPrime]
    (hT : T ≤ q.primeCompl) (x y : LocalizedModule T R) :
    toLocalizedPrime R q hT (x * y) = toLocalizedPrime R q hT x * toLocalizedPrime R q hT y := by
  induction x using LocalizedModule.induction_on with
  | h m d =>
    induction y using LocalizedModule.induction_on with
    | h n e =>
      rw [LocalizedModule.mk_mul_mk, toLocalizedPrime_mk, toLocalizedPrime_mk, toLocalizedPrime_mk,
        LocalizedModule.mk_mul_mk]
      rfl

/-! ### The map to the product -/

variable {J : Type*} (q : J → Ideal A) [∀ i, (q i).IsPrime] (hT : ∀ i, T ≤ (q i).primeCompl)

/-- The canonical map `T⁻¹M → ∏ i, M_(q i)`. -/
def toLocalizedPi : LocalizedModule T M →ₗ[A] ∀ i, LocalizedModule (q i).primeCompl M :=
  LinearMap.pi fun i => toLocalizedPrime M (q i) (hT i)

/-- The components of the canonical map to the product. -/
theorem toLocalizedPi_apply (x : LocalizedModule T M) (i : J) :
    toLocalizedPi M q hT x i = toLocalizedPrime M (q i) (hT i) x := rfl

omit [∀ i, (q i).IsPrime] in
/-- An ideal which contains the annihilator of `M` and is contained in none of the ideals `q i`
meets `T`, if every prime ideal which contains the annihilator and is disjoint from `T` lies in one
of the ideals `q i`. -/
theorem exists_mem_of_forall_not_le
    (hsupp : ∀ Q : Ideal A, Q.IsPrime → Disjoint (T : Set A) Q → Module.annihilator A M ≤ Q →
      ∃ i, Q ≤ q i)
    {I : Ideal A} (hM : Module.annihilator A M ≤ I) (hI : ∀ i, ¬ I ≤ q i) : ∃ s ∈ T, s ∈ I := by
  by_contra! h
  obtain ⟨Q, hQ, hIQ, hdisj⟩ := Ideal.exists_le_prime_disjoint I T
    (Set.disjoint_left.2 fun x hx hxT => h x hxT hx)
  obtain ⟨i, hi⟩ := hsupp Q hQ hdisj.symm (hM.trans hIQ)
  exact hI i (hIQ.trans hi)

/-- `T⁻¹M → ∏ i, M_(q i)` is injective if every prime ideal which is disjoint from `T` and contains
the annihilator of `M` lies in one of the ideals `q i`. -/
theorem toLocalizedPi_injective
    (hsupp : ∀ Q : Ideal A, Q.IsPrime → Disjoint (T : Set A) Q → Module.annihilator A M ≤ Q →
      ∃ i, Q ≤ q i) :
    Function.Injective (toLocalizedPi M q hT) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using LocalizedModule.induction_on with
  | h m d =>
    obtain ⟨s, hsT, hs⟩ := exists_mem_of_forall_not_le M q hsupp
      (I := LinearMap.ker (LinearMap.toSpanSingleton A M m))
      (fun a ha => Module.mem_annihilator.1 ha m) fun i hi => by
        have h := congrFun hx i
        rw [toLocalizedPi_apply, toLocalizedPrime_mk, Pi.zero_apply,
          ← LocalizedModule.zero_mk (1 : (q i).primeCompl), LocalizedModule.mk_eq] at h
        obtain ⟨u, hu⟩ := h
        simp only [smul_zero, one_smul] at hu
        exact u.2 (hi hu)
    rw [← LocalizedModule.zero_mk (1 : T), LocalizedModule.mk_eq]
    refine ⟨⟨s, hsT⟩, ?_⟩
    simp only [smul_zero, one_smul]
    exact hs

/-- An element of one factor `M_(q i)` is the image of an element of `T⁻¹M` which vanishes in the
other factors. -/
theorem exists_toLocalizedPi_eq_single [Finite J] [DecidableEq J]
    (hsep : ∀ i j, i ≠ j → ∃ s ∉ q i, ∃ t ∉ q j, s * t ∈ Module.annihilator A M)
    (hsupp : ∀ Q : Ideal A, Q.IsPrime → Disjoint (T : Set A) Q → Module.annihilator A M ≤ Q →
      ∃ i, Q ≤ q i) (i : J) (y : LocalizedModule (q i).primeCompl M) :
    ∃ x, toLocalizedPi M q hT x = Pi.single i y := by
  have := Fintype.ofFinite J
  induction y using LocalizedModule.induction_on with
  | h m d =>
  -- one element outside of `q i` which is separated from all other ideals
  obtain ⟨u, hu, v, hv, huv⟩ : ∃ u ∉ q i, ∃ v : J → A, (∀ j ≠ i, v j ∉ q j) ∧
      ∀ j ≠ i, u * v j ∈ Module.annihilator A M := by
    have h : ∀ j, ∃ s ∉ q i, ∃ t : A, (j ≠ i → t ∉ q j) ∧
        (j ≠ i → s * t ∈ Module.annihilator A M) := fun j => by
      by_cases hj : j = i
      · exact ⟨1, (q i).one_notMem, 1, fun h => (h hj).elim, fun h => (h hj).elim⟩
      · obtain ⟨s, hs, t, ht, hst⟩ := hsep i j (Ne.symm hj)
        exact ⟨s, hs, t, fun _ => ht, fun _ => hst⟩
    choose s hs t ht hst using h
    refine ⟨∏ j, s j, fun h => ?_, t, ht, fun j hj => ?_⟩
    · obtain ⟨j, -, hj⟩ := (Ideal.IsPrime.prod_mem_iff (p := q i)).1 h
      exact hs j hj
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_right_comm]
      exact Ideal.mul_mem_right _ _ (hst j hj)
  set N := Module.annihilator A M
  set V : Ideal A := Ideal.span (v '' {j | j ≠ i})
  have hV : ∀ z ∈ V, u * z ∈ N := fun z hz => by
    have : V ≤ Submodule.comap (LinearMap.mulLeft A u) N := Ideal.span_le.2 (by
      rintro _ ⟨j, hj, rfl⟩
      exact huv j hj)
    exact this hz
  obtain ⟨s, hsT, hs⟩ := exists_mem_of_forall_not_le M q hsupp
    (I := Ideal.span {u * u * d} ⊔ V ⊔ N) le_sup_right fun j hj => by
      by_cases h : j = i
      · subst h
        have h1 : u * u * d ∈ q j :=
          hj (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
        rcases Ideal.IsPrime.mem_or_mem inferInstance h1 with h2 | h2
        · exact (Ideal.IsPrime.mem_or_mem inferInstance h2).elim hu hu
        · exact d.2 h2
      · exact hv j h (hj (Ideal.mem_sup_left (Ideal.mem_sup_right
          (Ideal.subset_span ⟨j, h, rfl⟩))))
  obtain ⟨y, hy, n, hn, hyn⟩ := Submodule.mem_sup.1 hs
  obtain ⟨w, hw, z, hz, hwz⟩ := Submodule.mem_sup.1 hy
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hw
  have key : ∀ m' : M, (u * s) • m' = (u * (a * (u * u * d))) • m' := fun m' => by
    have h0 : (u * z + u * n) • m' = 0 :=
      Module.mem_annihilator.1 (N.add_mem (hV z hz) (N.mul_mem_left u hn)) m'
    rw [← hyn, ← hwz, show u * (a * (u * u * d) + z + n) = u * (a * (u * u * d)) + (u * z + u * n)
      by ring, add_smul, h0, add_zero]
  refine ⟨LocalizedModule.mk ((u * u * a) • m) ⟨s, hsT⟩, funext fun j => ?_⟩
  rw [toLocalizedPi_apply, toLocalizedPrime_mk]
  by_cases h : j = i
  · subst h
    rw [Pi.single_eq_same, LocalizedModule.mk_eq]
    refine ⟨⟨u, hu⟩, ?_⟩
    simp only [Submonoid.smul_def, smul_smul]
    rw [key m]
    congr 1
    ring
  · rw [Pi.single_eq_of_ne h, ← LocalizedModule.zero_mk (1 : (q j).primeCompl),
      LocalizedModule.mk_eq]
    refine ⟨⟨v j, hv j h⟩, ?_⟩
    simp only [Submonoid.smul_def, smul_zero, one_smul, smul_smul]
    rw [show v j * (u * u * a) = u * v j * (u * a) by ring]
    exact Module.mem_annihilator.1 (N.mul_mem_right _ (huv j h)) m

/-- **Modules which are products of localizations**: `T⁻¹M → ∏ i, M_(q i)` is bijective if the
ideals `q i` are separated on `M` and if every prime ideal which is disjoint from `T` and contains
the annihilator of `M` lies in one of them. -/
theorem toLocalizedPi_bijective [Finite J]
    (hsep : ∀ i j, i ≠ j → ∃ s ∉ q i, ∃ t ∉ q j, s * t ∈ Module.annihilator A M)
    (hsupp : ∀ Q : Ideal A, Q.IsPrime → Disjoint (T : Set A) Q → Module.annihilator A M ≤ Q →
      ∃ i, Q ≤ q i) :
    Function.Bijective (toLocalizedPi M q hT) := by
  classical
  have := Fintype.ofFinite J
  refine ⟨toLocalizedPi_injective M q hT hsupp, fun y => ?_⟩
  choose x hx using fun i => exists_toLocalizedPi_eq_single M q hT hsep hsupp i (y i)
  exact ⟨∑ i, x i, by rw [map_sum, Finset.sum_congr rfl fun i _ => hx i, Finset.univ_sum_single]⟩

/-- For a commutative algebra `R` the canonical map `T⁻¹R → ∏ i, R_(q i)`, as a homomorphism of
rings. -/
def toLocalizedPiRingHom (R : Type*) [CommRing R] [Algebra A R] :
    LocalizedModule T R →+* ∀ i, LocalizedModule (q i).primeCompl R where
  __ := (toLocalizedPi R q hT).toAddMonoidHom
  map_one' := funext fun i => by
    change toLocalizedPrime R (q i) (hT i) 1 = 1
    have h1 : (1 : LocalizedModule T R) = LocalizedModule.mk 1 1 := OreLocalization.one_def
    have h2 : (1 : LocalizedModule (q i).primeCompl R) = LocalizedModule.mk 1 1 :=
      OreLocalization.one_def
    rw [h1, toLocalizedPrime_mk, h2]
    rfl
  map_mul' x y := funext fun i => toLocalizedPrime_mul (q i) (hT i) x y

end TopComb
