module

public import TopComb.CechBorel.OddPrimeTranslation

@[expose] public section

/-!
# The Gysin sequences of a finite cyclic group with coefficients in a ring

Let `G` be a finite cyclic group with generator `g` and `R` a commutative ring. The functions
`V = (G → R)` and the kernel `I ⊂ V` of the sum are parts of two exact sequences of representations
`0 → R → V → I → 0` and `0 → I → V → R → 0` (`CechBorel.coeffExact_cyclicConst`,
`CechBorel.coeffExact_cyclicSum`), and give two exact sequences

`Ȟⁿ_G(X, A; R) → Ȟⁿ(X, A; R) → Ȟⁿ_G(X, A; I) → Ȟⁿ⁺¹_G(X, A; R) → Ȟⁿ⁺¹(X, A; R)` and
`Ȟⁿ_G(X, A; I) → Ȟⁿ(X, A; R) → Ȟⁿ_G(X, A; R) → Ȟⁿ⁺¹_G(X, A; I) → Ȟⁿ⁺¹(X, A; R)`.

The two kinds of coefficients are numbered by a boolean value (`CechBorel.altRep`, `false` for `R`
and `true` for `I`), so that the two sequences have one form:

* `CechBorel.altFibre`, `CechBorel.altCofibre`, `CechBorel.altConnecting`: the three maps, with
  `CechBorel.exact_altFibre_altCofibre`, `CechBorel.exact_altCofibre_altConnecting` and
  `CechBorel.exact_altConnecting_altFibre`;
* `CechBorel.altFibre_altCofibre_false`, `CechBorel.altFibre_altCofibre_true`: the composites
  `Ȟⁿ(X, A; R) → Ȟⁿ(X, A; R)` are `∑_h h^*` and `g^* − 1`;
* `CechBorel.altMap`: the maps of equivariant maps of pairs, with their naturality.

For `R = ℤ_p` these are the sequences of `CechBorel.toKernelConnecting` and
`CechBorel.fromKernelConnecting`; for `R = ℤ` they are used in the proof of Bredon, *Introduction to
Compact Transformation Groups*, Theorem VII.2.2 (p. 376).
-/

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb.CechBorel

universe u

section Coefficients

variable (R : Type) [CommRing R] (G : Type) [Group G] [Finite G]

/-- **The sum of the values** `V = (G → R) → R`. -/
def cyclicSum : CoeffHom (MonoidHom.id G) (coinduced G (fieldCoeff.{0, u} R))
    (trivialCoeff G (fieldCoeff.{0, u} R)) :=
  letI := Fintype.ofFinite G
  ⟨∑ h : G, LinearMap.proj h, fun g φ => by
    refine (LinearMap.sum_apply _ _ _).trans (Eq.trans ?_ (LinearMap.sum_apply _ _ _).symm)
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ => rfl⟩

theorem cyclicSum_apply [Fintype G] (φ : G → fieldCoeff.{0, u} R) :
    (cyclicSum.{u} R G).toLinearMap φ = ∑ h : G, φ h := by
  refine (LinearMap.sum_apply _ _ _).trans ?_
  exact Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl

/-- **The kernel `I` of the sum**, as a representation. -/
def cyclicKernel :
    Representation R G (ModuleCat.of.{u} R (cyclicSum.{u} R G).toLinearMap.ker) where
  toFun g := (coinduced G (fieldCoeff.{0, u} R) g).restrict fun φ hφ =>
    ((cyclicSum.{u} R G).map_smul' g φ).trans hφ
  map_one' := LinearMap.ext fun φ => Subtype.ext
    (LinearMap.congr_fun (map_one (coinduced G (fieldCoeff.{0, u} R))) φ.1)
  map_mul' g h := LinearMap.ext fun φ => Subtype.ext
    (LinearMap.congr_fun (map_mul (coinduced G (fieldCoeff.{0, u} R)) g h) φ.1)

/-- **The inclusion** `I → V`. -/
def cyclicIncl :
    CoeffHom (MonoidHom.id G) (cyclicKernel.{u} R G) (coinduced G (fieldCoeff.{0, u} R)) :=
  ⟨(cyclicSum.{u} R G).toLinearMap.ker.subtype, fun _ _ => rfl⟩

/-- **The sequence `0 → I → V → R → 0`.** -/
theorem coeffExact_cyclicSum : CoeffExact (cyclicIncl.{u} R G) (cyclicSum.{u} R G) where
  injective := Subtype.val_injective
  exact φ := ⟨fun h => ⟨⟨φ, h⟩, rfl⟩, fun ⟨ψ, h⟩ => h ▸ ψ.2⟩
  surjective a := by
    classical
    let _ := Fintype.ofFinite G
    refine ⟨Pi.single (1 : G) a, (cyclicSum_apply R G _).trans ?_⟩
    exact (Finset.sum_pi_single' _ _ _).trans (ite_eq_left (Finset.mem_univ _))

variable {G} {g : G} (hg : ∀ x : G, x ∈ Subgroup.zpowers g)

/-- **The difference** `V → I`, `φ ↦ gφ − φ`, for a generator `g`. -/
def cyclicDiff :
    CoeffHom (MonoidHom.id G) (coinduced G (fieldCoeff.{0, u} R)) (cyclicKernel.{u} R G) :=
  ⟨(coinduced G (fieldCoeff.{0, u} R) g - LinearMap.id).codRestrict _ fun φ => by
    have h := (cyclicSum.{u} R G).map_smul' g φ
    exact (map_sub (cyclicSum.{u} R G).toLinearMap _ _).trans (sub_eq_zero.2 h), fun h φ =>
      Subtype.ext (funext fun x => by
        have e : x * g * h = x * h * g := by
          rw [mul_assoc, mul_assoc, mul_comm_of_generator hg h]
        exact congrArg (fun y => (φ : G → fieldCoeff.{0, u} R) y -
          (φ : G → fieldCoeff.{0, u} R) (x * h)) e)⟩

include hg in
omit [Finite G] in
/-- **A function with sum zero on a finite cyclic group is a difference** `h ↦ ψ(h g) − ψ(h)`. -/
theorem exists_sub_eq_of_sum_eq_zero [Fintype G] {E : Type*} [AddCommGroup E] (φ : G → E)
    (hφ : ∑ h, φ h = 0) : ∃ ψ : G → E, ∀ h, ψ (h * g) - ψ h = φ h := by
  classical
  let S : ℕ → E := fun k => ∑ i ∈ Finset.range k, φ (g ^ i)
  have hn : S (orderOf g) = 0 := by
    rw [← hφ, ← IsCyclic.image_range_orderOf hg, Finset.sum_image]
    exact fun i hi j hj h => pow_injOn_Iio_orderOf (Finset.mem_coe.1 hi |> Finset.mem_range.1)
      (Finset.mem_coe.1 hj |> Finset.mem_range.1) h
  have hS : Function.Periodic S (orderOf g) := fun k => by
    change ∑ i ∈ Finset.range (k + orderOf g), φ (g ^ i) = _
    rw [Nat.add_comm, Finset.sum_range_add]
    refine (congrArg₂ (· + ·) hn (Finset.sum_congr rfl fun i _ => ?_)).trans (zero_add _)
    rw [pow_add, pow_orderOf_eq_one, one_mul]
  have hk : ∀ h : G, ∃ k : ℕ, g ^ k = h := fun h =>
    Submonoid.mem_powers_iff _ _ |>.1 (mem_powers_iff_mem_zpowers.2 (hg h))
  choose k hk using hk
  have hSk : ∀ {i j : ℕ}, g ^ i = g ^ j → S i = S j := fun {i j} h => by
    rw [← hS.map_mod_nat i, ← hS.map_mod_nat j, pow_eq_pow_iff_modEq.1 h]
  refine ⟨fun h => S (k h), fun h => ?_⟩
  have e : S (k (h * g)) = S (k h + 1) := hSk (by rw [hk, pow_succ, hk])
  change S (k (h * g)) - S (k h) = _
  rw [e, sub_eq_iff_eq_add']
  exact (Finset.sum_range_succ _ _).trans (by rw [hk])

/-- **The sequence `0 → R → V → I → 0`** for a generator `g` of `G`. -/
theorem coeffExact_cyclicConst :
    CoeffExact (constCoeff G (fieldCoeff.{0, u} R)) (cyclicDiff.{u} R hg) := by
  refine ⟨fun _ _ h => congrFun (f := (_ : G → fieldCoeff.{0, u} R)) h 1,
    fun φ => ⟨fun h => ⟨(φ : G → fieldCoeff.{0, u} R) 1, funext fun x => ?_⟩, ?_⟩, fun φ => ?_⟩
  · have hgφ : coinduced G (fieldCoeff.{0, u} R) g φ = φ := sub_eq_zero.1 (congrArg Subtype.val h)
    let S : Subgroup G :=
      { carrier := {x | coinduced G (fieldCoeff.{0, u} R) x φ = φ}
        mul_mem' := fun {a b} ha hb => by
          change coinduced G (fieldCoeff.{0, u} R) (a * b) φ = φ
          rw [map_mul]
          exact (congrArg _ hb).trans ha
        one_mem' := LinearMap.congr_fun (map_one _) φ
        inv_mem' := fun {a} ha => by
          change coinduced G (fieldCoeff.{0, u} R) a⁻¹ φ = φ
          refine (congrArg _ (Eq.symm ha)).trans ?_
          have e := LinearMap.congr_fun (map_mul (coinduced G (fieldCoeff.{0, u} R)) a⁻¹ a) φ
          rw [inv_mul_cancel, map_one] at e
          exact e.symm }
    have hx : x ∈ S := (Subgroup.zpowers_le.2 (show g ∈ S from hgφ)) (hg x)
    exact ((congrFun (f := (_ : G → fieldCoeff.{0, u} R)) hx 1).symm.trans
      (congrArg (φ : G → fieldCoeff.{0, u} R) (one_mul x)))
  · rintro ⟨a, rfl⟩
    exact Subtype.ext (funext fun _ => sub_self a)
  · let _ := Fintype.ofFinite G
    obtain ⟨ψ, hψ⟩ := exists_sub_eq_of_sum_eq_zero hg (φ.1 : G → fieldCoeff.{0, u} R)
      ((cyclicSum_apply R G _).symm.trans φ.2)
    exact ⟨ψ, Subtype.ext (funext hψ)⟩

variable (G)

/-- The two modules of coefficients, `R` and `I`. -/
def altModule : Bool → ModuleCat.{u} R
  | false => fieldCoeff.{0, u} R
  | true => ModuleCat.of.{u} R (cyclicSum.{u} R G).toLinearMap.ker

/-- **The two representations** `R` and `I`. -/
def altRep : ∀ b : Bool, Representation R G (altModule.{u} R G b)
  | false => trivialCoeff G (fieldCoeff.{0, u} R)
  | true => cyclicKernel.{u} R G

/-- The maps into the coinduced module: the constants and the inclusion. -/
def altIncl : ∀ b : Bool, CoeffHom (MonoidHom.id G) (altRep.{u} R G b)
    (coinduced G (fieldCoeff.{0, u} R))
  | false => constCoeff G (fieldCoeff.{0, u} R)
  | true => cyclicIncl.{u} R G

variable {G}

/-- The maps from the coinduced module: `altProj hg b : V → R` or `V → I` is the sum for `false`
and the difference for `true`. -/
def altProj : ∀ b : Bool, CoeffHom (MonoidHom.id G) (coinduced G (fieldCoeff.{0, u} R))
    (altRep.{u} R G b)
  | false => cyclicSum.{u} R G
  | true => cyclicDiff.{u} R hg

/-- **The two coefficient sequences** in one form. -/
theorem coeffExact_alt : ∀ b : Bool,
    CoeffExact (altIncl.{u} R G (!b)) (altProj.{u} R hg b)
  | false => coeffExact_cyclicSum.{u} R G
  | true => coeffExact_cyclicConst.{u} R hg

end Coefficients

section Sequences

variable (R : Type) [CommRing R] {G : Type} [Group G] [Finite G] {g : G}
  (hg : ∀ x : G, x ∈ Subgroup.zpowers g) {X : Type u} [TopologicalSpace X] [MulAction G X]
  {A : Set X} (hA : ∀ g : G, g • A ⊆ A)

variable (G A) in
/-- **`Ȟⁿ_G(X, A; R)`** for `b = false` and **`Ȟⁿ_G(X, A; I)`** for `b = true`. -/
abbrev AltGroup (b : Bool) (n : ℕ) : ModuleCat.{u} R :=
  cohomology (G := G) A (altRep.{u} R G b) n

/-- **The connecting maps** of the two sequences. -/
def altConnecting (b : Bool) (n : ℕ) : AltGroup R G A b n ⟶ AltGroup R G A (!b) (n + 1) :=
  coeffCohomologyConnecting Set.univ A (coeffExact_alt.{u} R hg b) (fun _ => Set.subset_univ _)
    hA n

variable [ContinuousConstSMul G X] [T2Space X]

variable (G) in
/-- **The restriction to the fibre** `Ȟⁿ_G(X, A; R) → Ȟⁿ(X, A; R)`, and the map
`Ȟⁿ_G(X, A; I) → Ȟⁿ(X, A; R)` of the inclusion `I → V`. -/
def altFibre (b : Bool) (n : ℕ) :
    AltGroup R G A b n ⟶ Cech.cohomology PUnit.{1} X A (fieldCoeff.{0, u} R) n :=
  coeffCohomologyMap Set.univ A (altIncl.{u} R G b) n ≫
    (shapiroIso A hA (fieldCoeff.{0, u} R) n).hom

/-- **The transfer** `Ȟⁿ(X, A; R) → Ȟⁿ_G(X, A; R)`, and the map `Ȟⁿ(X, A; R) → Ȟⁿ_G(X, A; I)` of the
difference `φ ↦ gφ − φ`. -/
def altCofibre (b : Bool) (n : ℕ) :
    Cech.cohomology PUnit.{1} X A (fieldCoeff.{0, u} R) n ⟶ AltGroup R G A b n :=
  (shapiroIso A hA (fieldCoeff.{0, u} R) n).inv ≫
    coeffCohomologyMap Set.univ A (altProj.{u} R hg b) n

theorem altFibre_false (n : ℕ) :
    altFibre R G hA false n = toCech (G := G) A (fieldCoeff.{0, u} R) n :=
  const_shapiroIso A hA _ n

theorem exact_altFibre_altCofibre (b : Bool) (n : ℕ) :
    Function.Exact (altFibre R G hA (!b) n).hom (altCofibre R hg hA b n).hom :=
  exact_iso_middle (exact_coeff_coeff (coeffExact_alt.{u} R hg b)
    (fun _ => Set.subset_univ _) hA n) _

theorem exact_altCofibre_altConnecting (b : Bool) (n : ℕ) :
    Function.Exact (altCofibre R hg hA b n).hom (altConnecting R hg hA b n).hom :=
  exact_iso_left (exact_coeff_connecting (coeffExact_alt.{u} R hg b)
    (fun _ => Set.subset_univ _) hA n) _

theorem exact_altConnecting_altFibre (b : Bool) (n : ℕ) :
    Function.Exact (altConnecting R hg hA b n).hom (altFibre R G hA (!b) (n + 1)).hom :=
  exact_iso_right (exact_connecting_coeff (coeffExact_alt.{u} R hg b)
    (fun _ => Set.subset_univ _) hA n) _

/-- The composite of the two maps of the coefficients, on `Ȟⁿ(X, A; R)`. -/
theorem altFibre_altCofibre_apply (b : Bool) (n : ℕ)
    (x : Cech.cohomology PUnit.{1} X A (fieldCoeff.{0, u} R) n)
    (χ : CoeffHom (MonoidHom.id G) (coinduced G (fieldCoeff.{0, u} R))
      (coinduced G (fieldCoeff.{0, u} R)))
    (h : χ.toLinearMap = (altIncl.{u} R G b).toLinearMap ∘ₗ (altProj.{u} R hg b).toLinearMap) :
    (altFibre R G hA b n).hom ((altCofibre R hg hA b n).hom x) =
      (shapiroIso A hA (fieldCoeff.{0, u} R) n).hom.hom ((coeffCohomologyMap Set.univ A χ n).hom
        ((shapiroIso A hA (fieldCoeff.{0, u} R) n).inv.hom x)) :=
  congrArg (shapiroIso A hA (fieldCoeff.{0, u} R) n).hom.hom
    (coeffCohomologyMap_comp_apply _ _ χ h n _)

theorem shapiroIso_hom_inv (n : ℕ) (x : Cech.cohomology PUnit.{1} X A (fieldCoeff.{0, u} R) n) :
    (shapiroIso (G := G) A hA (fieldCoeff.{0, u} R) n).hom.hom
      ((shapiroIso A hA (fieldCoeff.{0, u} R) n).inv.hom x) = x :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (shapiroIso A hA (fieldCoeff.{0, u} R) n).inv_hom_id) x

/-- **The transfer followed by the restriction to the fibre is `∑_h h^*`.** -/
theorem altFibre_altCofibre_false [Fintype G] (n : ℕ)
    (x : Cech.cohomology PUnit.{1} X A (fieldCoeff.{0, u} R) n) :
    (altFibre R G hA false n).hom ((altCofibre R hg hA false n).hom x) =
      ∑ h : G, (smulCohomologyMap (fieldCoeff.{0, u} R) n hA h).hom x := by
  let χ : CoeffHom (MonoidHom.id G) (coinduced G (fieldCoeff.{0, u} R))
      (coinduced G (fieldCoeff.{0, u} R)) :=
    ⟨(altIncl.{u} R G false).toLinearMap ∘ₗ (altProj.{u} R hg false).toLinearMap, fun k m =>
      (congrArg _ ((altProj.{u} R hg false).map_smul' k m)).trans
        ((altIncl.{u} R G false).map_smul' k _)⟩
  have hχ : χ.toLinearMap = ∑ h : G, (leftTranslation (fieldCoeff.{0, u} R) h).toLinearMap := by
    refine LinearMap.ext fun φ => funext fun x => ?_
    refine (cyclicSum_apply R G φ).trans (Eq.trans ?_ (congrArg (fun ψ : G → fieldCoeff.{0, u} R =>
      ψ x) (LinearMap.sum_apply Finset.univ
        (fun h => (leftTranslation (fieldCoeff.{0, u} R) h).toLinearMap) φ)).symm)
    refine Eq.trans ?_ (map_sum (LinearMap.proj x : ModuleCat.of.{u} R
      (G → fieldCoeff.{0, u} R) →ₗ[R] fieldCoeff.{0, u} R) _ _).symm
    exact (Fintype.sum_equiv (Equiv.mulRight x) _ _ fun _ => rfl).symm
  refine (altFibre_altCofibre_apply R hg hA false n x χ rfl).trans ?_
  rw [coeffCohomologyMap_sum_apply _ _ χ hχ, map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [leftTranslation_shapiroIso, shapiroIso_hom_inv]

/-- **The composite `Ȟⁿ(X, A; R) → Ȟⁿ_G(X, A; I) → Ȟⁿ(X, A; R)` is `g^* − 1`.** -/
theorem altFibre_altCofibre_true (n : ℕ)
    (x : Cech.cohomology PUnit.{1} X A (fieldCoeff.{0, u} R) n) :
    (altFibre R G hA true n).hom ((altCofibre R hg hA true n).hom x) =
      (smulCohomologyMap (fieldCoeff.{0, u} R) n hA g).hom x - x := by
  let χ : CoeffHom (MonoidHom.id G) (coinduced G (fieldCoeff.{0, u} R))
      (coinduced G (fieldCoeff.{0, u} R)) :=
    ⟨(altIncl.{u} R G true).toLinearMap ∘ₗ (altProj.{u} R hg true).toLinearMap, fun k m =>
      (congrArg _ ((altProj.{u} R hg true).map_smul' k m)).trans
        ((altIncl.{u} R G true).map_smul' k _)⟩
  have hχ : (leftTranslation (fieldCoeff.{0, u} R) g).toLinearMap =
      χ.toLinearMap + (CoeffHom.id (coinduced G (fieldCoeff.{0, u} R))).toLinearMap := by
    refine LinearMap.ext fun φ => funext fun x => ?_
    refine Eq.trans ?_ (sub_add_cancel ((φ : G → fieldCoeff.{0, u} R) (x * g))
      ((φ : G → fieldCoeff.{0, u} R) x)).symm
    exact congrArg (φ : G → fieldCoeff.{0, u} R) (mul_comm_of_generator hg x)
  refine (altFibre_altCofibre_apply R hg hA true n x χ rfl).trans (eq_sub_of_add_eq ?_)
  have h₁ := coeffCohomologyMap_add_apply χ (CoeffHom.id (coinduced G (fieldCoeff.{0, u} R)))
    (leftTranslation (fieldCoeff.{0, u} R) g) hχ n
    ((shapiroIso A hA (fieldCoeff.{0, u} R) n).inv.hom x)
  have h₂ := congrArg (shapiroIso A hA (fieldCoeff.{0, u} R) n).hom.hom h₁
  rw [leftTranslation_shapiroIso, shapiroIso_hom_inv, map_add,
    coeffCohomologyMap_id_apply, shapiroIso_hom_inv] at h₂
  exact h₂.symm

end Sequences

end TopComb.CechBorel
