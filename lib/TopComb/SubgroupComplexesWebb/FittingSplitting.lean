module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Henselian

/-!
# Splitting off the contractible part of a complex

Let `C` be a complex in a `k`-linear abelian category and let `φ` be an endomorphism of `C` that is
homotopic to zero, such that `1 - φ` factors in every degree through a projective object. If `φ` is
integral over `k` and `k` is, for instance, a field or a complete Noetherian local ring, then `C` is
the direct sum of a complex of projective objects and a contractible complex.

The assumption on `k` is that every finite commutative `k`-algebra `E` has the exchange property:
for every `x` in `E` there is an idempotent `e` that is divisible by `x` such that `1 - e` is
divisible by `1 - x`.

* `TopComb.SubgroupComplexes.HasFiniteExchange`: this property of a commutative ring `k`.
* `TopComb.SubgroupComplexes.hasFiniteExchange_of_isArtinianRing`,
  `TopComb.SubgroupComplexes.hasFiniteExchange_of_isAdicComplete`: Artinian rings have the property,
  and so do Noetherian rings `k` that are complete with respect to an ideal `I` with an Artinian
  quotient `k ⧸ I`, for instance complete Noetherian local rings like the `p`-adic integers.
* `TopComb.SubgroupComplexes.exists_iso_biprod_projective_contractible`: the decomposition of `C`.
-/

@[expose] public section

universe u v w

namespace TopComb.SubgroupComplexes

open CategoryTheory CategoryTheory.Limits Polynomial

/-! ### Rings whose finite algebras have the exchange property -/

/-- For every element `x` of a finite commutative algebra `E` over `k` there is an idempotent `e`
such that `x` divides `e` and `1 - x` divides `1 - e`. -/
def HasFiniteExchange (k : Type u) [CommRing k] : Prop :=
  ∀ (E : Type u) [CommRing E] [Algebra k E] [Module.Finite k E] (x : E),
    ∃ e : E, e * e = e ∧ x ∣ e ∧ 1 - x ∣ 1 - e

/-- **Fitting's lemma** for an element of a commutative Artinian ring. -/
theorem exists_idempotent_of_isArtinianRing {E : Type*} [CommRing E] [IsArtinianRing E] (x : E) :
    ∃ e : E, e * e = e ∧ x ∣ e ∧ 1 - x ∣ 1 - e := by
  obtain ⟨n, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd x (1 : E)
  rw [smul_eq_mul, smul_eq_mul, mul_one, Nat.succ_eq_add_one] at hy
  have h1 (m : ℕ) : x ^ (n + 1 + m) * y ^ m = x ^ (n + 1) := by
    induction m with
    | zero => rw [pow_zero, mul_one, add_zero]
    | succ m ih =>
      calc x ^ (n + 1 + (m + 1)) * y ^ (m + 1) = x ^ (m + 1) * (x ^ (n + 1) * y) * y ^ m := by ring
        _ = x ^ (n + 1 + m) * y ^ m := by rw [hy]; ring
        _ = _ := ih
  have h2 := h1 (n + 1)
  refine ⟨x ^ (n + 1) * y ^ (n + 1), ?_, ⟨x ^ n * y ^ (n + 1), by ring⟩, ?_⟩
  · calc x ^ (n + 1) * y ^ (n + 1) * (x ^ (n + 1) * y ^ (n + 1)) =
        x ^ (n + 1 + (n + 1)) * y ^ (n + 1) * y ^ (n + 1) := by ring
      _ = _ := by rw [h2]
  · have h3 : (1 - x ^ (n + 1) * y ^ (n + 1)) * (1 - x ^ (n + 1)) =
        1 - x ^ (n + 1) * y ^ (n + 1) := by
      have : (1 - x ^ (n + 1) * y ^ (n + 1)) * x ^ (n + 1) = 0 := by
        calc _ = x ^ (n + 1) - x ^ (n + 1 + (n + 1)) * y ^ (n + 1) := by ring
          _ = 0 := by rw [h2, sub_self]
      rw [mul_sub, mul_one, this, sub_zero]
    rw [← h3]
    exact (one_sub_dvd_one_sub_pow x (n + 1)).mul_left _

/-- Artinian commutative rings, in particular fields, have the finite exchange property. -/
theorem hasFiniteExchange_of_isArtinianRing (k : Type u) [CommRing k] [IsArtinianRing k] :
    HasFiniteExchange k := fun E _ _ _ x =>
  have := IsArtinianRing.of_finite k E
  exists_idempotent_of_isArtinianRing x

/-- The exchange property lifts along an ideal for which the ring is Henselian. -/
theorem exists_idempotent_of_henselianRing {E : Type*} [CommRing E] (J : Ideal E)
    [HenselianRing E J] [IsArtinianRing (E ⧸ J)] (x : E) :
    ∃ e : E, e * e = e ∧ x ∣ e ∧ 1 - x ∣ 1 - e := by
  obtain ⟨e', he', ⟨a', ha'⟩, ⟨b', hb'⟩⟩ :=
    exists_idempotent_of_isArtinianRing (Ideal.Quotient.mk J x)
  obtain ⟨e₀, rfl⟩ := Ideal.Quotient.mk_surjective e'
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
  have hjac {j : E} (hj : j ∈ J) : IsUnit (1 - j) := by
    have := Ring.mem_jacobson_iff.1 (HenselianRing.jac (R := E) (I := J) hj) (-1)
    rwa [mul_neg_one, neg_add_eq_sub] at this
  obtain ⟨e, he, hee⟩ := HenselianRing.is_henselian (I := J) (X ^ 2 - X : E[X])
    (by monicity!) e₀ (by
      rw [← Ideal.Quotient.eq_zero_iff_mem, eval_sub, eval_pow, eval_X, map_sub, map_pow, pow_two,
        he', sub_self]) (by
      refine .of_mul_eq_one (Ideal.Quotient.mk J (2 * e₀ - 1)) ?_
      have h : (X ^ 2 - X : E[X]).derivative.eval e₀ = 2 * e₀ - 1 := by
        simp [one_add_one_eq_two]
      rw [h, map_sub, map_mul, map_one, map_ofNat]
      linear_combination 4 * he')
  have hid : e * e = e := by
    have : e ^ 2 - e = 0 := by simpa using he
    linear_combination this
  have hJ1 : e - x * a ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ← ha', ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hee
  have hJ2 : (1 - e) - (1 - x) * b ∈ J := by
    have h : (1 - e₀) - (1 - x) * b ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_sub, map_sub, map_one, hb',
        sub_self]
    have := J.sub_mem h hee
    convert this using 1
    ring
  refine ⟨e, hid, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hjac hJ1
    refine ⟨a * e * ((u⁻¹ : Eˣ) : E), ?_⟩
    have h1 : e * (u : E) = x * a * e := by rw [hu]; linear_combination -hid
    calc e = e * (u : E) * ((u⁻¹ : Eˣ) : E) := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by rw [h1]; ring
  · obtain ⟨u, hu⟩ := hjac hJ2
    refine ⟨b * (1 - e) * ((u⁻¹ : Eˣ) : E), ?_⟩
    have h1 : (1 - e) * (u : E) = (1 - x) * b * (1 - e) := by rw [hu]; linear_combination -hid
    calc 1 - e = (1 - e) * (u : E) * ((u⁻¹ : Eˣ) : E) := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by rw [h1]; ring

/-- A finite module over a ring that is `I`-adically complete is `I`-adically precomplete. -/
theorem isPrecomplete_of_finite {k : Type*} [CommRing k] (I : Ideal k) [IsAdicComplete I k]
    (M : Type*) [AddCommGroup M] [Module k M] [Module.Finite k M] : IsPrecomplete I M := by
  rw [← AdicCompletion.of_surjective_iff]
  intro y
  obtain ⟨t, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite I M y
  induction t with
  | tmul r m =>
    obtain ⟨r, rfl⟩ := AdicCompletion.of_surjective I k r
    refine ⟨r • m, ?_⟩
    rw [AdicCompletion.ofTensorProduct_tmul, map_smul]
    refine AdicCompletion.ext fun n => ?_
    rfl
  | add s t hs ht =>
    obtain ⟨a, ha⟩ := hs
    obtain ⟨b, hb⟩ := ht
    exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩

/-- Noetherian rings `k` that are complete with respect to an ideal `I` such that `k ⧸ I` is
Artinian have the finite exchange property. This applies to complete Noetherian local rings. -/
theorem hasFiniteExchange_of_isAdicComplete {k : Type u} [CommRing k] [IsNoetherianRing k]
    (I : Ideal k) [IsAdicComplete I k] [IsArtinianRing (k ⧸ I)] : HasFiniteExchange k := by
  intro E _ _ _ x
  have h1 : IsHausdorff I E := IsHausdorff.of_le_jacobson _ _ (IsAdicComplete.le_jacobson I)
  have h2 := isPrecomplete_of_finite I E
  have h3 : IsAdicComplete I E := { }
  have h4 : IsAdicComplete (I.map (algebraMap k E)) E := (IsAdicComplete.map_algebraMap_iff ..).2 h3
  have h5 : IsArtinianRing (E ⧸ I.map (algebraMap k E)) := by
    have : Module.Finite (k ⧸ I) (E ⧸ I.map (algebraMap k E)) :=
      Module.Finite.of_restrictScalars_finite k _ _
    exact IsArtinianRing.of_finite (k ⧸ I) _
  exact exists_idempotent_of_henselianRing (I.map (algebraMap k E)) x

/-- The exchange property for an integral element of a possibly noncommutative algebra. -/
theorem HasFiniteExchange.exists_aeval {k : Type u} [CommRing k] (hk : HasFiniteExchange k)
    {A : Type*} [Ring A] [Algebra k A] {x : A} (hx : IsIntegral k x) :
    ∃ e a b : k[X], aeval x e * aeval x e = aeval x e ∧ aeval x e = x * aeval x a ∧
      1 - aeval x e = (1 - x) * aeval x b := by
  obtain ⟨p, hp, hpx⟩ := hx
  have := Monic.finite_adjoinRoot hp
  obtain ⟨e, he, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hk (AdjoinRoot p) (AdjoinRoot.root p)
  obtain ⟨e, rfl⟩ := AdjoinRoot.mk_surjective e
  obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective a
  obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective b
  have key {q r : k[X]} (h : AdjoinRoot.mk p q = AdjoinRoot.mk p r) : aeval x q = aeval x r := by
    obtain ⟨s, hs⟩ := AdjoinRoot.mk_eq_mk.1 h
    rw [← sub_eq_zero, ← map_sub, hs, map_mul, show aeval x p = 0 from hpx, zero_mul]
  refine ⟨e, a, b, ?_, ?_, ?_⟩
  · rw [← map_mul]
    exact key (by rw [map_mul, he])
  · have := key (q := e) (r := X * a) (by rw [map_mul, AdjoinRoot.mk_X, ha])
    rwa [map_mul, aeval_X] at this
  · have := key (q := 1 - e) (r := (1 - X) * b) (by
      rw [map_mul, map_sub, map_sub, map_one, AdjoinRoot.mk_X, hb])
    rwa [map_mul, map_sub, map_sub, map_one, aeval_X] at this

/-! ### Splitting idempotents -/

section Split

variable {𝒞 : Type v} [Category.{w} 𝒞] [Preadditive 𝒞]

/-- Two complementary split idempotents decompose an object as a direct sum. -/
noncomputable def isoBiprodOfSplit [HasBinaryBiproducts 𝒞] {C P A : 𝒞} (i : P ⟶ C) (r : C ⟶ P)
    (i' : A ⟶ C) (r' : C ⟶ A) (h : i ≫ r = 𝟙 P) (h' : i' ≫ r' = 𝟙 A)
    (hsum : r ≫ i + r' ≫ i' = 𝟙 C) : C ≅ P ⊞ A where
  hom := biprod.lift r r'
  inv := biprod.desc i i'
  hom_inv_id := by rw [biprod.lift_desc, hsum]
  inv_hom_id := by
    have h1 : i ≫ r' = 0 := by
      have : i ≫ (r ≫ i + r' ≫ i') ≫ r' = i ≫ r' + i ≫ r' := by
        rw [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.assoc,
          reassoc_of% h, h', Category.comp_id]
      rwa [hsum, Category.id_comp, right_eq_add] at this
    have h2 : i' ≫ r = 0 := by
      have : i' ≫ (r ≫ i + r' ≫ i') ≫ r = i' ≫ r + i' ≫ r := by
        rw [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.assoc,
          reassoc_of% h', h, Category.comp_id]
      rwa [hsum, Category.id_comp, right_eq_add] at this
    ext <;> simp [h, h', h1, h2]

end Split

/-- **Splitting off the contractible part.** Let `C` be a complex in a `k`-linear abelian category,
where `k` has the finite exchange property, for instance a complete Noetherian local ring or a
field. Let `φ` be an endomorphism of `C` that is homotopic to zero and integral over `k`, such that
in every degree `1 - φ` factors through a projective object. Then `C` is the direct sum of a complex
of projective objects and a contractible complex. -/
theorem exists_iso_biprod_projective_contractible {k : Type u} [CommRing k]
    (hk : HasFiniteExchange k) {𝒞 : Type v} [Category.{w} 𝒞] [Abelian 𝒞] [Linear k 𝒞]
    {ι : Type*} {c : ComplexShape ι} (C : HomologicalComplex 𝒞 c) (φ : C ⟶ C)
    (hφ : Homotopy φ 0) (hint : IsIntegral k (End.of φ))
    (hfac : ∀ n, ∃ (Q : 𝒞) (_ : Projective Q) (f : C.X n ⟶ Q) (g : Q ⟶ C.X n),
      (𝟙 C - φ).f n = f ≫ g) :
    ∃ P A : HomologicalComplex 𝒞 c, (∀ n, Projective (P.X n)) ∧ Nonempty (Homotopy (𝟙 A) 0) ∧
      Nonempty (C ≅ P ⊞ A) := by
  obtain ⟨e', a', b', he, ha, hb⟩ := hk.exists_aeval hint
  set e : C ⟶ C := End.asHom (aeval (End.of φ) e') with hedef
  set a : C ⟶ C := End.asHom (aeval (End.of φ) a')
  set b : C ⟶ C := End.asHom (aeval (End.of φ) b')
  have he : e ≫ e = e := congrArg End.asHom he
  have ha : e = a ≫ φ := congrArg End.asHom ha
  have hb : 𝟙 C - e = b ≫ (𝟙 C - φ) := congrArg End.asHom hb
  have he' : (𝟙 C - e) ≫ (𝟙 C - e) = 𝟙 C - e := by simp [he]
  obtain ⟨A, i', r', h1, h2⟩ := IsIdempotentComplete.idempotents_split C e he
  obtain ⟨P, i, r, h3, h4⟩ := IsIdempotentComplete.idempotents_split C (𝟙 C - e) he'
  refine ⟨P, A, fun n => ?_, ⟨?_⟩, ⟨isoBiprodOfSplit i r i' r' h3 h1 (by rw [h2, h4]; abel)⟩⟩
  · obtain ⟨Q, hQ, f, g, hfg⟩ := hfac n
    have hret : (i.f n ≫ b.f n ≫ f) ≫ (g ≫ r.f n) = 𝟙 _ := by
      have h5 : i ≫ (b ≫ (𝟙 C - φ)) ≫ r = 𝟙 P := by
        rw [← hb, ← h4, Category.assoc, h3, Category.comp_id, h3]
      have h6 := congrArg (fun f => f.f n) h5
      simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at h6
      rw [hfg] at h6
      simpa only [Category.assoc] using h6
    exact (Retract.mk (i.f n ≫ b.f n ≫ f) (g ≫ r.f n) hret).projective
  · have h5 : i' ≫ a ≫ φ ≫ r' = 𝟙 A := by
      rw [← Category.assoc a, ← ha, ← h2, Category.assoc, h1, Category.comp_id, h1]
    exact (Homotopy.ofEq h5.symm).trans ((((hφ.compRight r').compLeft a).compLeft i').trans
      (Homotopy.ofEq (by simp)))

end TopComb.SubgroupComplexes
