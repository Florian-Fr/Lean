module

public import TopComb.KTheory.EquivariantPairs.EulerFixedPoints

/-!
# Elements of the representation ring which are supported on a class of cyclic subgroups

Let `G` be a finite group of order `m`. For a subgroup `C` the element
`TopComb.BurnsideRing.cyclicElement C` of `R(G)` has the character with the value `m` at the
generators of the subgroups conjugate to `C` and the value zero at the other elements. The sum of
these elements over the conjugacy classes of cyclic subgroups is `m`
(`TopComb.BurnsideRing.sum_cyclicElement`).

Let `S` be a transitive finite `G`-set with an isotropy group `C`. The product of the class of `C`
with the permutation representation of `S` is the multiple by the number of the fixed points of `C`
on `S` (`TopComb.BurnsideRing.permClass_mul_cyclicElement`).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti MulAction TopComb.ExteriorCharacters
open scoped Pointwise Classical MonoidalCategory

namespace TopComb.BurnsideRing

universe u v

variable {G : Type u} [Group G] [Finite G]

theorem exists_cyclicElement (C : Subgroup G) : ∃ x : repRing ℂ G, ∀ g : G,
    repRingCharacter ℂ G x g =
      if OrbitType.mk (Subgroup.zpowers g) = OrbitType.mk C then (Nat.card G : ℂ) else 0 := by
  obtain ⟨a, h1, h2⟩ := MackeyFunctor.exists_mark_eq C
  refine ⟨linearization ℂ G a, fun g ↦ ?_⟩
  rw [character_linearization]
  split_ifs with h
  · rw [mark_eq_of_isConjugate (OrbitType.mk_eq_mk_iff.1 h), h1, Int.cast_natCast]
  · rw [h2 _ h, Int.cast_zero]

/-- The element of the representation ring with the character `|G|` at the generators of the
subgroups conjugate to `C`, and zero at the other elements. -/
def cyclicElement (C : Subgroup G) : repRing ℂ G := (exists_cyclicElement C).choose

theorem character_cyclicElement (C : Subgroup G) (g : G) :
    repRingCharacter ℂ G (cyclicElement C) g =
      if OrbitType.mk (Subgroup.zpowers g) = OrbitType.mk C then (Nat.card G : ℂ) else 0 :=
  (exists_cyclicElement C).choose_spec g

/-- The sum of the elements `cyclicElement C` over the conjugacy classes of cyclic subgroups. -/
theorem sum_cyclicElement [Fintype (CyclicClass G)] :
    ∑ o : CyclicClass G, cyclicElement o.1.out = Nat.card G := by
  refine repRingCharacter_injective (funext fun g ↦ ?_)
  obtain ⟨a, ha⟩ := OrbitType.mk_eq_mk_iff.1 (OrbitType.mk_out (OrbitType.mk (Subgroup.zpowers g)))
  have h0 : IsCyclic ↥(MulAut.conj a • (OrbitType.mk (Subgroup.zpowers g)).out) := by
    rw [ha]
    infer_instance
  have h1 : IsCyclic (OrbitType.mk (Subgroup.zpowers g)).out :=
    (Subgroup.equivSMul (MulAut.conj a) _).isCyclic.2 h0
  let o : CyclicClass G := ⟨OrbitType.mk (Subgroup.zpowers g), h1⟩
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single o, character_cyclicElement,
    ite_eq_left (OrbitType.mk_out _).symm, map_natCast]
  · rfl
  · intro o' _ ho
    rw [character_cyclicElement, ite_eq_right]
    rw [OrbitType.mk_out]
    exact fun h ↦ ho (Subtype.ext h.symm)
  · exact fun h ↦ absurd (Finset.mem_univ _) h

theorem character_res_cyclicElement (C D : Subgroup G) (c : C) :
    repRingCharacter ℂ C (repRingRes ℂ C.subtype (cyclicElement D)) c =
      if OrbitType.mk (Subgroup.zpowers (c : G)) = OrbitType.mk D then (Nat.card G : ℂ) else 0 :=
  (repRingCharacter_repRingRes_apply _ _ _).trans (character_cyclicElement D (c : G))

section Restriction

variable {C : Subgroup G} {c : C} (hc : ∀ h : C, h ∈ Subgroup.zpowers c)

include hc

/-- The restriction of `cyclicElement C` to `C` becomes `|G|` in the localization. -/
theorem algebraMap_res_cyclicElement :
    algebraMap (repRing ℂ C) (EulerRing C) (repRingRes ℂ C.subtype (cyclicElement C)) =
      Nat.card G := by
  rw [← map_natCast (algebraMap (repRing ℂ C) (EulerRing C))]
  refine (algebraMap_euler_eq_iff hc _ _).2 ?_
  rw [character_res_cyclicElement, zpowers_generator hc, ite_eq_left rfl, map_natCast]
  rfl

/-- The restriction of `cyclicElement C` to a cyclic subgroup which is not conjugate to `C` becomes
zero in the localization. -/
theorem algebraMap_res_cyclicElement_of_ne {D : Subgroup G} (h : OrbitType.mk C ≠ OrbitType.mk D) :
    algebraMap (repRing ℂ C) (EulerRing C) (repRingRes ℂ C.subtype (cyclicElement D)) = 0 := by
  refine (algebraMap_euler_eq_zero_iff hc _).2 ?_
  rw [character_res_cyclicElement, zpowers_generator hc, ite_eq_right h]

/-- For each Euler class `e` of `C` there is an element `r` such that `re` is a power of the order
of `C` in the localization, and after multiplication with the restriction of `cyclicElement C`. -/
theorem exists_mul_euler_eq {e : repRing ℂ C} (he : e ∈ eulerSubmonoid ℂ C) :
    ∃ (r : repRing ℂ C) (k : ℕ),
      algebraMap (repRing ℂ C) (EulerRing C) (r * e) = (Nat.card C : EulerRing C) ^ k ∧
      r * e * repRingRes ℂ C.subtype (cyclicElement C) =
        (Nat.card C : repRing ℂ C) ^ k * repRingRes ℂ C.subtype (cyclicElement C) := by
  have hu := Complex.isPrimitiveRoot_exp (Nat.card C) Nat.card_pos.ne'
  obtain ⟨w, hw, k, hk⟩ := exists_mul_eq_pow_card hc hu he
  rw [← Subalgebra.mem_toSubring, ← range_atElement hc hu] at hw
  obtain ⟨r, rfl⟩ := hw
  have h1 : algebraMap (repRing ℂ C) (EulerRing C) (r * e) =
      algebraMap (repRing ℂ C) (EulerRing C) ((Nat.card C : repRing ℂ C) ^ k) := by
    refine (algebraMap_euler_eq_iff hc _ _).2 ?_
    rw [map_mul, Pi.mul_apply, mul_comm, map_pow, map_natCast]
    exact hk
  refine ⟨r, k, by rw [h1, map_pow, map_natCast], ?_⟩
  refine repRingCharacter_injective (funext fun h ↦ ?_)
  rw [map_mul (repRingCharacter ℂ C) (r * e), map_mul (repRingCharacter ℂ C) (_ ^ k),
    Pi.mul_apply, Pi.mul_apply, character_res_cyclicElement]
  split_ifs with hh
  · have h2 : Subgroup.zpowers h = ⊤ := by
      refine Subgroup.eq_top_of_card_eq _ ?_
      rw [Nat.card_zpowers, ← Subgroup.orderOf_coe, ← Nat.card_zpowers,
        (OrbitType.mk_eq_mk_iff.1 hh).card_eq]
    have h3 : ∀ x : C, x ∈ Subgroup.zpowers h := fun x ↦ h2 ▸ Subgroup.mem_top x
    exact congrArg (· * _) ((algebraMap_euler_eq_iff h3 _ _).1 h1)
  · rw [mul_zero, mul_zero]

end Restriction

/-! ### Permutation representations -/

section Permutation

variable (S : Type) [MulAction G S] [Finite S]

variable (G) in
/-- The class of the permutation representation on the functions on `S`. -/
def permClass : repRing ℂ G := SplitK0.of (pushRep S (𝟙_ (FDRep ℂ G)))

omit [Finite G] in
theorem character_permClass (g : G) :
    repRingCharacter ℂ G (permClass G S) g = Nat.card {s : S | g • s = s} := by
  have := Fintype.ofFinite S
  rw [permClass, repRingCharacter_of]
  let Φ : (S → ℂ) →ₗ[ℂ] (S → ℂ) := LinearMap.pi fun s ↦ LinearMap.proj (g⁻¹ • s)
  change LinearMap.trace ℂ (S → ℂ) Φ = _
  rw [trace_functions]
  have h (s : S) : (LinearMap.proj s).comp (Φ.comp (LinearMap.single ℂ (fun _ ↦ ℂ) s)) =
      if g • s = s then LinearMap.id else 0 := by
    refine LinearMap.ext fun z ↦ ?_
    change Pi.single (M := fun _ ↦ ℂ) s z (g⁻¹ • s) = _
    split_ifs with hs
    · rw [inv_smul_eq_iff.2 hs.symm, Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne fun h ↦ hs (inv_smul_eq_iff.1 h).symm]
      rfl
  rw [Finset.sum_congr rfl fun s _ ↦ congrArg _ (h s)]
  simp only [apply_ite, map_zero, LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  rfl

theorem permClass_mul_cyclicElement (C : Subgroup G) :
    permClass G S * cyclicElement C = Nat.card (fixedPoints C S) • cyclicElement C := by
  refine repRingCharacter_injective (funext fun g ↦ ?_)
  rw [map_mul, Pi.mul_apply, character_permClass, map_nsmul, Pi.smul_apply,
    character_cyclicElement, nsmul_eq_mul]
  split_ifs with h
  · obtain ⟨a, ha⟩ := OrbitType.mk_eq_mk_iff.1 h
    congr 2
    refine Nat.card_congr ((MulAction.toPerm a).subtypeEquiv fun s ↦ ?_)
    change g • s = s ↔ ∀ c : C, (c : G) • a • s = a • s
    have h1 : (∀ c : C, (c : G) • a • s = a • s) ↔ ∀ c ∈ Subgroup.zpowers g, c • s = s := by
      constructor
      · intro h2 c hc
        have h3 : a * c * a⁻¹ ∈ C := by
          rw [← ha, TopComb.mem_conj_smul_iff]
          convert hc using 1
          group
        have h4 := h2 ⟨_, h3⟩
        rw [← mul_smul, inv_mul_cancel_right, mul_smul] at h4
        exact smul_left_cancel a h4
      · rintro h2 ⟨c, hc⟩
        rw [← ha, TopComb.mem_conj_smul_iff] at hc
        have h3 := h2 _ hc
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at h3
        exact h3
    rw [h1]
    exact ⟨fun h2 c hc ↦ (Subgroup.zpowers_le (H := stabilizer G s)).2 h2 hc,
      fun h2 ↦ h2 g (Subgroup.mem_zpowers g)⟩
  · rw [mul_zero, mul_zero]

variable {S} {s₀ : S} {C : Subgroup G} (hC : ∀ g : G, g • s₀ = s₀ ↔ g ∈ C)
  [IsPretransitive G S]

include hC

omit [Finite S] in
/-- The fixed points of `C` are the translates of `s₀` by the elements of the normalizer. -/
theorem exists_normalizer_smul_eq (s : fixedPoints C S) :
    ∃ n : Subgroup.normalizer (C : Set G), (n : G) • s₀ = s := by
  obtain ⟨n, hn⟩ := exists_smul_eq G s₀ (s : S)
  refine ⟨⟨n, ?_⟩, hn⟩
  have h : n⁻¹ ∈ Subgroup.normalizer (C : Set G) := Subgroup.mem_normalizer_fintype fun c hc ↦ by
    refine (hC _).1 ?_
    rw [inv_inv, mul_smul, mul_smul, hn, inv_smul_eq_iff, hn]
    exact s.2 ⟨c, hc⟩
  rw [← inv_inv n]
  exact inv_mem h

omit [Finite S] in
theorem orbit_normalizer :
    orbit (Subgroup.normalizer (C : Set G)) s₀ = fixedPoints C S := by
  refine Set.ext fun s ↦ ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨n, rfl⟩ c
    change (c : G) • (n : G) • s₀ = (n : G) • s₀
    rw [← mul_smul, ← inv_smul_eq_iff, ← mul_smul, hC, ← mul_assoc]
    have h := (Subgroup.mem_normalizer_iff.1 (inv_mem n.2) (c : G)).1 c.2
    rwa [inv_inv] at h
  · obtain ⟨n, hn⟩ := exists_normalizer_smul_eq hC ⟨s, h⟩
    exact ⟨n, hn⟩

omit [Finite S] in
theorem card_fixedPoints_dvd : Nat.card (fixedPoints C S) ∣ Nat.card G := by
  rw [← orbit_normalizer hC, Nat.card_coe_set_eq, ← index_stabilizer]
  exact (Subgroup.index_dvd_card _).trans (Subgroup.card_subgroup_dvd_card _)

end Permutation

/-- Each subgroup is the isotropy group of a point of a transitive finite discrete `G`-set in the
lowest universe. -/
theorem exists_transitive_set (C : Subgroup G) : ∃ (S : Type) (_ : MulAction G S) (_ : Finite S)
    (_ : TopologicalSpace S) (_ : DiscreteTopology S) (_ : IsPretransitive G S) (s₀ : S),
      ∀ g : G, g • s₀ = s₀ ↔ g ∈ C := by
  let S := Shrink.{0} (G ⧸ C)
  let e : G ⧸ C ≃ S := equivShrink.{0} (G ⧸ C)
  have he (g : G) (x : G ⧸ C) : e (g • x) = g • e x := equivShrink_smul.{0} g x
  refine ⟨S, inferInstance, .of_equiv _ e, ⊥, letI : TopologicalSpace S := ⊥; ⟨rfl⟩,
    ⟨fun s t ↦ ?_⟩, e (1 : G), fun g ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := e.surjective s
    obtain ⟨t, rfl⟩ := e.surjective t
    obtain ⟨g, hg⟩ := exists_smul_eq G s t
    exact ⟨g, by rw [← he, hg]⟩
  · rw [← he, e.injective.eq_iff, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
    refine eq_comm.trans (QuotientGroup.eq.trans ?_)
    rw [inv_one, one_mul]

end TopComb.BurnsideRing
