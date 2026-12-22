module

public import TopComb.Algebra.CategoryModules.EIRestrictionFinite
public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.ResiduallyFinite

/-!
# Detecting stabilizers through finite quotients

For an arbitrary nonzero coefficient ring, freeness of a permutation module
forces the stabilizers of its permutation basis to vanish in every finite
quotient of the acting group. This extends the finite-automorphism case of
tom Dieck I.(11.39)(i) to residually finite automorphism groups.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits

universe u

namespace TopComb

variable {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ]
  {Λ : Type u} [SmallCategory Λ] {F : Γ ⥤ Λ} {x : Γ} {y : Λ}

namespace RestrictionCover

variable (D : RestrictionCover F y)

include D in
/-- A finite irreducible cover has finitely many orbits at each object, even
when the automorphism groups are infinite. -/
theorem finite_orbits (x : Γ) : Finite (Quotient (irreducibleOrbit F x y)) := by
  have := D.finite
  let I := {i : D.ι // Nonempty (x ≅ D.v i)}
  let f (i : I) := Quotient.mk (irreducibleOrbit F x y)
    (irrTransport ⟨D.a i.val, D.irr i.val⟩ i.property.some)
  apply Finite.of_surjective f
  intro q
  obtain ⟨u, rfl⟩ := Quotient.mk_surjective q
  obtain ⟨⟨i, g⟩, hg⟩ := D.cover x u.val
  have := u.property _ g _ hg
  let j : I := ⟨i, ⟨asIso g⟩⟩
  refine ⟨j, Quotient.sound (s := irreducibleOrbit F x y)
    (a := irrTransport ⟨D.a i, D.irr i⟩ j.property.some) (b := u)
    ⟨asIso g ≪≫ j.property.some.symm, ?_⟩⟩
  change F.map (g ≫ j.property.some.inv) ≫ F.map j.property.some.hom ≫ D.a i = u.val
  simpa [restrictionBasisMap] using hg

end RestrictionCover

namespace IrrRank

variable [IsEICategory Γ] {ι B : Type u}
  (e : familyModule R (fun _ : ι => pointObj x) ≅ irreducibleModule R F x y)
  (q : (x ⟶ x) → B)

/-- Write an irreducible arrow in module coordinates, then project the regular
module coordinates to a finite quotient of the automorphism group. -/
def quotientCoordinates : (irreducibleArrows F x y →₀ R) →ₗ[R] (ι × B →₀ R) :=
  Finsupp.lmapDomain R R (fun a : Arrows x ι => (a.1, q a.2.hom)) ∘ₗ
    (e.inv.app (op (pointObj x))).hom

/-- One column after projecting the regular module coordinates. -/
def column (u : irreducibleArrows F x y) : ι × B →₀ R :=
  quotientCoordinates e q (Finsupp.single u 1)

theorem quotientCoordinates_surjective (hs : Function.Surjective q) :
    Function.Surjective (quotientCoordinates e q) := by
  have h : Function.Surjective (fun a : Arrows x ι => (a.1, q a.2.hom)) := by
    rintro ⟨i, d⟩
    obtain ⟨g, rfl⟩ := hs d
    exact ⟨⟨i, InducedCategory.homMk g⟩, rfl⟩
  exact (Finsupp.mapDomain_surjective h).comp
    ((ModuleCat.epi_iff_surjective _).1 (inferInstanceAs (Epi (e.inv.app (op (pointObj x))))))

theorem column_pre (hq : ∀ g h k, q g = q h → q (g ≫ k) = q (h ≫ k))
    (u : irreducibleArrows F x y) (g h : x ⟶ x) (he : q g = q h) :
    column e q (irrPre F x y g u) = column e q (irrPre F x y h u) := by
  let v := Finsupp.single u (1 : R)
  let d : (irreducibleArrows F x y →₀ R) →ₗ[R] (Arrows x ι →₀ R) :=
    (e.inv.app (op (pointObj x))).hom
  have hn (k : x ⟶ x) :
      column e q (irrPre F x y k u) = Finsupp.mapDomain
        (fun a : Arrows x ι => (a.1, q (k ≫ a.2.hom))) (d v) := by
    let t : pointObj x ⟶ pointObj x := InducedCategory.homMk k
    have he := ConcreteCategory.congr_hom (e.inv.naturality t.op) v
    change d (Finsupp.mapDomain (irrPre F x y k) v) =
      Finsupp.mapDomain (fun p : Arrows x ι => (⟨p.1, t ≫ p.2⟩ : Arrows x ι)) (d v) at he
    unfold v at he
    rw [Finsupp.mapDomain_single] at he
    change Finsupp.mapDomain (fun a : Arrows x ι => (a.1, q a.2.hom))
      (d (Finsupp.single (irrPre F x y k u) 1)) = _
    rw [he, ← Finsupp.mapDomain_comp]
    rfl
  rw [hn, hn]
  exact congrArg (fun f => Finsupp.mapDomain f (d v))
    (funext fun a => Prod.ext rfl (hq g h a.2.hom he))

variable [Nontrivial R]

/-- The distinct projected columns span the free module on the quotient
coordinates, bounding its rank by their number. -/
theorem columns_rank (hs : Function.Surjective q) :
    Cardinal.mk (ι × B) ≤ Cardinal.mk (Set.range (column e q)) := by
  let c := column e q
  let l := Finsupp.linearCombination R (fun a : Set.range c => a.val)
  let p := Finsupp.lmapDomain R R (fun u => (⟨c u, u, rfl⟩ : Set.range c))
  have he : l ∘ₗ p = quotientCoordinates e q := by
    refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
    change l (p (Finsupp.single a 1)) = _
    simp only [p, l, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.linearCombination_single, one_smul]
    rfl
  have h : Function.Surjective l := by
    intro v
    obtain ⟨u, rfl⟩ := quotientCoordinates_surjective e q hs v
    exact ⟨p u, LinearMap.congr_fun he u⟩
  have hr := LinearMap.rank_le_of_surjective l h
  rw [rank_finsupp_self', rank_finsupp_self'] at hr
  exact hr


variable [Finite B] [Finite (Quotient (irreducibleOrbit F x y))]

include e in
/-- A stabilizer maps to the identity under every finite quotient compatible
with postcomposition. Distinctness of the projected columns follows by counting
their span and the irreducible orbits. -/
theorem stabilizer_finite_quotient (hs : Function.Surjective q)
    (hq : ∀ g h k, q g = q h → q (g ≫ k) = q (h ≫ k))
    (u : irreducibleArrows F x y) (g : x ⟶ x) (hg : F.map g ≫ u.val = u.val) :
    q g = q (𝟙 x) := by
  let I := Quotient (irreducibleOrbit F x y)
  let C := Set.range (column e q)
  choose r hr using (show ∀ d, ∃ a, q a = d from hs)
  let w (a : I × B) := irrPre F x y (r a.2) a.1.out
  let p (a : I × B) : C := ⟨column e q (w a), w a, rfl⟩
  have he (i : I) (k : x ⟶ x) : (p (i, q k)).val = column e q (irrPre F x y k i.out) :=
    column_pre e q hq i.out (r (q k)) k (hr (q k))
  have hp : Function.Surjective p := by
    rintro ⟨_, a, rfl⟩
    let i : I := Quotient.mk _ a
    obtain ⟨k, hk⟩ := Quotient.mk_out (s := irreducibleOrbit F x y) a
    refine ⟨(i, q k.hom), Subtype.ext ((he i k.hom).trans ?_)⟩
    exact congrArg (column e q) (Subtype.ext hk)
  have hi : Function.Injective p := by
    obtain ⟨j⟩ := (Cardinal.le_def _ _).mp (orbit_le e)
    obtain ⟨l⟩ := (Cardinal.le_def _ _).mp (columns_rank e q hs)
    have hl : Function.Injective (fun a : I × B => l (j a.1, a.2)) := by
      intro a b h
      have he := l.injective h
      exact Prod.ext (j.injective (congrArg Prod.fst he)) (congrArg (@Prod.snd ι B) he)
    have : Finite C := Finite.of_surjective p hp
    let := Fintype.ofFinite (I × B)
    let := Fintype.ofFinite C
    exact ((Fintype.bijective_iff_surjective_and_card p).2
      ⟨hp, le_antisymm (Fintype.card_le_of_injective _ hl) (Fintype.card_le_of_surjective p hp)⟩).1
  let i : I := Quotient.mk _ u
  obtain ⟨a, ha⟩ := Quotient.mk_out (s := irreducibleOrbit F x y) u
  have hc : irrPre F x y (g ≫ a.hom) i.out = irrPre F x y a.hom i.out := by
    apply Subtype.ext
    change F.map (g ≫ a.hom) ≫ i.out.val = F.map a.hom ≫ i.out.val
    change F.map a.hom ≫ i.out.val = u.val at ha
    rw [F.map_comp, Category.assoc, ha, hg]
  have hh : (i, q (g ≫ a.hom)) = (i, q a.hom) :=
    hi (Subtype.ext ((he i _).trans ((congrArg (column e q) hc).trans (he i _).symm)))
  simpa using hq (g ≫ a.hom) a.hom a.inv (congrArg Prod.snd hh)

include e in
/-- No stabilizer is detectable by a homomorphism to a finite group. -/
theorem stabilizer_image [Group B] (f : Aut x →* B) (u : irreducibleArrows F x y)
    (g : Aut x) (hg : F.map g.asIso.hom ≫ u.val = u.val) : f g = 1 := by
  let a (k : x ⟶ x) : Aut x := Aut.of (@asIso Γ _ x x k (IsEICategory.isIso_of_endo k))
  have ha (k : Aut x) : a k.asIso.hom = k := Aut.ext (Iso.ext rfl)
  let q (k : x ⟶ x) := f.rangeRestrict (a k)
  have hs : Function.Surjective q := by
    intro b
    obtain ⟨k, rfl⟩ := f.rangeRestrict_surjective b
    exact ⟨k.asIso.hom, congrArg f.rangeRestrict (ha k)⟩
  have hq (k l m : x ⟶ x) (he : q k = q l) : q (k ≫ m) = q (l ≫ m) := by
    have hc (s t : x ⟶ x) : a (s ≫ t) = a t * a s := Aut.ext (Iso.ext rfl)
    change f.rangeRestrict (a k) = f.rangeRestrict (a l) at he
    unfold q
    rw [hc, hc, map_mul, map_mul, he]
  have h := congrArg Subtype.val (stabilizer_finite_quotient e q hs hq u g.asIso.hom hg)
  change f (a g.asIso.hom) = f (a (𝟙 x)) at h
  rwa [ha, show a (𝟙 x) = 1 from Aut.ext (Iso.ext rfl), map_one] at h

end IrrRank


variable [IsEICategory Γ] [Nontrivial R]

/-- For finite free restriction a stabilizer of an irreducible arrow lies
in the intersection of the kernels of all finite quotients. -/
theorem PreservesFiniteFreeRestriction.stabilizer_image
    (h : PreservesFiniteFreeRestriction R F) {B : Type u} [Group B] [Finite B]
    (f : Aut x →* B) (u : irreducibleArrows F x y) (g : Aut x)
    (hg : F.map g.asIso.hom ≫ u.val = u.val) : f g = 1 := by
  obtain ⟨D⟩ := RestrictionCover.exists_cover (h.representable y).1
  have := D.finite_orbits x
  have hM := h (freeYoneda R y) (freeYoneda_free_finitelyGenerated R y).2
    (freeYoneda_free_finitelyGenerated R y).1
  have hI : IsFreeCategoryModule (irreducibleModule R F x y) := by
    obtain ⟨ι, A, hA, ⟨e⟩⟩ := (splitting_preservesFreeGenerators R x).free hM.2
    exact ⟨ι, A, hA, ⟨irreducibleModuleIso R F x y ≪≫ e⟩⟩
  obtain ⟨ι, ⟨e⟩⟩ := point_free_family hI
  exact IrrRank.stabilizer_image e f u g hg

namespace RestrictionCover

variable (D : RestrictionCover F y)

/-- The stabilizer of one of the chosen irreducible generators. -/
def stabilizerGroup (i : D.ι) : Subgroup (Aut (D.v i)) where
  carrier := {g | F.map g.asIso.hom ≫ D.a i = D.a i}
  one_mem' := by change F.map (𝟙 _) ≫ _ = _; simp
  mul_mem' {g h} hg hh := by
    change F.map (h.asIso.hom ≫ g.asIso.hom) ≫ D.a i = _
    rw [F.map_comp, Category.assoc, show F.map g.asIso.hom ≫ D.a i = _ from hg]
    exact hh
  inv_mem' {g} hg := by
    change F.map g.asIso.inv ≫ D.a i = _
    conv => lhs; rhs; rw [← (show F.map g.asIso.hom ≫ D.a i = D.a i from hg)]
    simp

variable {D}

omit [IsEICategory Γ] in
/-- The stabilizer order is finite and a unit whenever the linearized cover splits.
The sum of the constant coefficient over the stabilizer is one. -/
theorem SectionData.stabilizer_order (s : D.SectionData R) (i : D.ι) :
    Finite (D.stabilizerGroup i) ∧ IsUnit (Nat.card (D.stabilizerGroup i) : R) := by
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
  have hne : s.coeff i (D.base i) ≠ 0 := by
    intro he
    rw [he, mul_zero] at hs
    exact zero_ne_one hs
  let p (g : D.stabilizerGroup i) : D.At (D.v i) := ⟨i, g.val.asIso.hom⟩
  have hp (g : D.stabilizerGroup i) : p g ∈ t := by
    have he : D.eval (p g) = D.a i := g.property
    exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr
      ((s.on_fiber (p g) he).symm ▸ hne), he⟩
  let f : D.stabilizerGroup i → t := fun g => ⟨p g, hp g⟩
  have hi : Function.Injective f := by
    intro a b he
    have eq : p a = p b := congrArg Subtype.val he
    exact Subtype.ext (Aut.ext (Iso.ext (eq_of_heq (Sigma.mk.inj eq).2)))
  have ht : Function.Surjective f := by
    rintro ⟨⟨j, g⟩, hg⟩
    have he := (Finset.mem_filter.mp hg).2
    obtain rfl := D.different i j g he
    have := D.irr i _ g _ he
    exact ⟨⟨Aut.of (asIso g), he⟩, Subtype.ext rfl⟩
  have hc : Nat.card (D.stabilizerGroup i) = t.card := by
    rw [Nat.card_congr (Equiv.ofBijective f ⟨hi, ht⟩), Nat.card_eq_fintype_card, Fintype.card_coe]
  refine ⟨Finite.of_injective f hi, ?_⟩
  rw [hc]
  exact ⟨⟨_, _, hs, (mul_comm _ _).trans hs⟩, rfl⟩

end RestrictionCover

/-- If the unrestricted fixed-ring converse fails, an irreducible arrow
has a stabilizing automorphism of prime order invertible in the ring,
lying in every finite-index normal subgroup of its automorphism group. -/
theorem PreservesFiniteFreeRestriction.exists_prime_stabilizer
    (h : PreservesFiniteFreeRestriction R F) (hn : ¬ KAdmissible F) :
    ∃ (x : Γ) (y : Λ) (u : irreducibleArrows F x y) (g : Aut x),
      F.map g.asIso.hom ≫ u.val = u.val ∧ (orderOf g).Prime ∧
      IsUnit (orderOf g : R) ∧ ∀ N : FiniteIndexNormalSubgroup (Aut x), g ∈ N := by
  by_contra hnone
  apply hn
  rw [kAdmissible_iff_restrictionBasis]
  intro y
  obtain ⟨D⟩ := RestrictionCover.exists_cover (h.representable y).1
  obtain ⟨s⟩ := D.sectionData_nonempty (h.representable y).2
  refine ⟨D.ι, D.v, D.a, D.finite, s.bijective ?_⟩
  intro i k hk
  have := IsEICategory.isIso_of_endo k
  let g : Aut (D.v i) := Aut.of (asIso k)
  let a : D.stabilizerGroup i := ⟨g, hk⟩
  obtain ⟨ht, hu⟩ := s.stabilizer_order i
  have hdvd : orderOf g ∣ Nat.card (D.stabilizerGroup i) :=
    (Subgroup.orderOf_coe a).symm ▸ orderOf_dvd_natCard a
  have hf : IsOfFinOrder g := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨Nat.card (D.stabilizerGroup i), Nat.card_pos, ?_⟩
    exact orderOf_dvd_iff_pow_eq_one.mp hdvd
  by_contra hne
  have hg : g ≠ 1 := fun he => hne (congrArg (fun e => e.asIso.hom) he)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hg)
  let b := g ^ (orderOf g / p)
  have he : orderOf b = p := orderOf_pow_orderOf_div hf.orderOf_pos.ne' hpd
  have hmem : b ∈ D.stabilizerGroup i := (D.stabilizerGroup i).pow_mem hk _
  apply hnone
  refine ⟨D.v i, y, ⟨D.a i, D.irr i⟩, b, hmem, he.symm ▸ hp, ?_, ?_⟩
  · rw [he]
    exact isUnit_of_dvd_unit (Nat.cast_dvd_cast (hpd.trans hdvd)) hu
  · intro N
    apply (QuotientGroup.eq_one_iff (N := N.toSubgroup) b).mp
    exact h.stabilizer_image (QuotientGroup.mk' N.toSubgroup) ⟨D.a i, D.irr i⟩ b hmem

/-- **(11.39)(i)** The detection test may be restricted to automorphisms of
prime order invertible in the chosen coefficient ring. -/
theorem kAdmissible_iff_detectable_prime_order
    (hd : ∀ (x : Γ) (g : Aut x), (orderOf g).Prime → IsUnit (orderOf g : R) →
      ∃ N : FiniteIndexNormalSubgroup (Aut x), g ∉ N) :
    KAdmissible F ↔ PreservesFiniteFreeRestriction R F := by
  refine ⟨KAdmissible.preservesFiniteFreeRestriction, fun h => ?_⟩
  by_contra hn
  obtain ⟨x, _, _, g, _, hp, hu, hg⟩ := h.exists_prime_stabilizer hn
  obtain ⟨N, hN⟩ := hd x g hp hu
  exact hN (hg N)

/-- **(11.39)(i)** For a fixed coefficient ring, it suffices to detect in
finite quotients those torsion elements whose order is invertible in the ring. -/
theorem kAdmissible_iff_detectable_torsion
    (hd : ∀ (x : Γ) (g : Aut x), IsOfFinOrder g → IsUnit (orderOf g : R) →
      (∀ N : FiniteIndexNormalSubgroup (Aut x), g ∈ N) → g = 1) :
    KAdmissible F ↔ PreservesFiniteFreeRestriction R F := by
  apply kAdmissible_iff_detectable_prime_order
  intro x g hp hu
  by_contra! hn
  have hg : IsOfFinOrder g :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf g, hp.pos, pow_orderOf_eq_one _⟩
  exact hp.ne_one (orderOf_eq_one_iff.mpr (hd x g hg hu hn))

variable (R) in
/-- **(11.39)(i)** Residually finite source automorphism groups allow arbitrary
nontrivial commutative coefficients, even with infinitely many morphisms. -/
theorem kAdmissible_iff_residuallyFinite
    (hf : ∀ x : Γ, Group.ResiduallyFinite (Aut x)) :
    KAdmissible F ↔ PreservesFiniteFreeRestriction R F :=
  kAdmissible_iff_detectable_torsion fun x g _ _ =>
    Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup.mp (hf x) g

variable (R) in
/-- **(11.39)(i)** It suffices that every source automorphism group have
a torsion-free subgroup of finite index. The subgroup need not be normal. -/
theorem kAdmissible_iff_virtually_torsionFree
    (hf : ∀ x : Γ, ∃ S : Subgroup (Aut x), S.FiniteIndex ∧ IsMulTorsionFree S) :
    KAdmissible F ↔ PreservesFiniteFreeRestriction R F := by
  apply kAdmissible_iff_detectable_torsion
  intro x g hg _ hn
  obtain ⟨S, hS, htf⟩ := hf x
  have h : g ∈ S := S.normalCore_le (hn (.ofSubgroup S.normalCore))
  let a : S := ⟨g, h⟩
  have ha : IsOfFinOrder a := by
    obtain ⟨n, hpos, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hpos, Subtype.ext (by
      rw [Subgroup.coe_pow, Subgroup.coe_one]
      exact he)⟩
  exact congrArg Subtype.val ((isOfFinOrder_iff_eq_one a).mp ha)

variable (R) in
/-- **(11.39)(i)** Torsion-free automorphism groups give the fixed-ring converse. -/
theorem kAdmissible_iff_torsionFree
    (hf : ∀ x : Γ, IsMulTorsionFree (Aut x)) :
    KAdmissible F ↔ PreservesFiniteFreeRestriction R F := by
  apply kAdmissible_iff_detectable_torsion
  intro x g hg _ _
  have := hf x
  exact (isOfFinOrder_iff_eq_one g).mp hg

end TopComb
