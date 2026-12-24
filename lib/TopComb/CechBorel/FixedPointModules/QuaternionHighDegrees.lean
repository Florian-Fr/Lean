module

public import TopComb.CechBorel.FixedPointModules.HighDegrees

/-!
# Periodicity in high degrees for generalized quaternion groups

Let `G` be a generalized quaternion group with centre `C` of order two and `u ∈ H⁴(BG; 𝔽₂)` a class
with nonzero restriction to `C`. For every pair `(X, A)` of `G`-spaces on which `C` acts trivially
and with `Hⁱ(X, A; 𝔽₂) = 0` for `i > N`, the product with `u` is bijective on `Hⁿ_G(X, A; 𝔽₂)` for
`n > N` (`TopComb.FixedPointModules.highPeriodic_quaternion`). There is no condition on the action
of `G/C`.

The proof goes along the chain `G ⊃ ⟨a⟩ ⊃ ⟨a²⟩ ⊃ ⋯ ⊃ C` of subgroups of index two. The
characteristic classes of the characters with these kernels are nilpotent, since they are
restrictions of classes of degree one of generalized quaternion groups.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology Set Topology

namespace TopComb.FixedPointModules

open Volovikov.Periodicity (Cg)
open QuaternionAction Height.DoubleCover

/-! ### Naturality of the characteristic class -/

section Natural

variable {H G : Type} [Group H] [Group G] (κ : H →* G) (χ : G →* ℤˣ)

/-- **Naturality of the characteristic class**: the restriction along `κ : H → G` of the class of
`χ` is the class of `χ ∘ κ`. -/
theorem signClass_comp : cohomologyMap (TopCat.ofHom κ.classifyingSpaceMap) 1 (signClass χ) =
    signClass (χ.comp κ) := by
  let := borelInvolutionAction (smul_units_comm χ (OnePoint G))
  let := borelInvolutionAction (smul_units_comm (χ.comp κ) (OnePoint H))
  let g : C(borelSpace H (OnePoint H), borelSpace G (OnePoint G)) :=
    borelChangeOfGroup κ ⟨fun _ ↦ PUnit.unit, continuous_const⟩ fun _ _ ↦ rfl
  let f : C(BorelTotalSpace H (SignProduct (χ.comp κ) (OnePoint H)),
      BorelTotalSpace G (SignProduct χ (OnePoint G))) :=
    borelChangeOfGroup (X := SignProduct χ (OnePoint G))
      (X' := SignProduct (χ.comp κ) (OnePoint H)) κ ⟨fun z ↦ z, continuous_id⟩ fun _ _ ↦ rfl
  have h₁ : cohomologyMap (TopCat.ofHom g) 1 (pointClass χ) = pointClass (χ.comp κ) := by
    refine w₁_natural (isQuotientCoveringMap_pointCover (χ.comp κ))
      (isQuotientCoveringMap_pointCover χ) f g (fun z ↦ ?_) (fun z ↦ ?_)
    · obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
      refine (borelMap_mk (signProj χ (OnePoint G)) (κ.universalGSpaceMap e) x).trans ?_
      exact (congrArg g (borelMap_mk (signProj (χ.comp κ) (OnePoint H)) e x)).symm
    · obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
      refine (congrArg f (borelInvolution_mk (smul_units_comm (χ.comp κ) (OnePoint H)) (-1)
        e x)).trans ?_
      exact (borelInvolution_mk (smul_units_comm χ (OnePoint G)) (-1)
        (κ.universalGSpaceMap e) x).symm
  refine (bijective_singularCohomologyMap_homeomorph (ZMod 2) (pointHomeomorph H) 1).1 ?_
  refine Eq.trans ?_ (cohomologyMap_signClass (χ.comp κ)).symm
  refine Eq.trans ?_ h₁
  rw [← cohomologyMap_signClass]
  refine (cohomologyMap_comp (TopCat.ofHom (borelBaseProj H (OnePoint H)))
    (TopCat.ofHom κ.classifyingSpaceMap) 1 _).symm.trans (Eq.trans ?_ (cohomologyMap_comp
      (TopCat.ofHom g) (TopCat.ofHom (borelBaseProj G (OnePoint G))) 1 _))
  refine congrArg (fun f ↦ cohomologyMap f 1 (signClass χ)) (TopCat.ext fun z ↦ ?_)
  obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
  exact ((congrArg κ.classifyingSpaceMap (borelBaseProj_mk e x)).trans
    (κ.classifyingSpaceMap_proj e)).trans (borelBaseProj_mk (κ.universalGSpaceMap e) _).symm

end Natural

/-! ### Characters of the generalized quaternion groups -/

section Characters

variable (n : ℕ)

/-- The character of the generalized quaternion group with kernel the cyclic group of the elements
`a i`. -/
def flipCharacter : QuaternionGroup n →* ℤˣ where
  toFun
    | .a _ => 1
    | .xa _ => -1
  map_one' := rfl
  map_mul' := by rintro (i | i) (j | j) <;> rfl

variable {n}

/-- The sign `(-1)ⁱ` of `i ∈ ℤ/2n`. -/
def paritySign (i : ZMod (2 * n)) : ℤˣ :=
  if ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) i = 0 then 1 else -1

/-- The sign is multiplicative. -/
theorem paritySign_add (i j : ZMod (2 * n)) :
    paritySign (i + j) = paritySign i * paritySign j := by
  unfold paritySign
  rw [map_add]
  exact (show ∀ a b : ZMod 2, (if a + b = 0 then (1 : ℤˣ) else -1) =
    (if a = 0 then 1 else -1) * if b = 0 then 1 else -1 by decide) _ _

/-- The sign of a difference. -/
theorem paritySign_sub (i j : ZMod (2 * n)) :
    paritySign (i - j) = paritySign i * paritySign j := by
  unfold paritySign
  rw [map_sub]
  exact (show ∀ a b : ZMod 2, (if a - b = 0 then (1 : ℤˣ) else -1) =
    (if a = 0 then 1 else -1) * if b = 0 then 1 else -1 by decide) _ _

/-- The sign of an even number. -/
theorem paritySign_natCast {m : ℕ} (hm : 2 ∣ m) : paritySign (m : ZMod (2 * n)) = 1 := by
  unfold paritySign
  rw [map_natCast, (ZMod.natCast_eq_zero_iff m 2).2 hm]
  exact ite_eq_left rfl

/-- The sign of `1`. -/
theorem paritySign_one : paritySign (1 : ZMod (2 * n)) = -1 := by
  unfold paritySign
  rw [map_one]
  exact ite_eq_right one_ne_zero

/-- The character `a i ↦ (-1)ⁱ`, `xa i ↦ (-1)ⁱ` of the generalized quaternion group, for even
`n`. -/
def parityCharacter (hn : 2 ∣ n) : QuaternionGroup n →* ℤˣ where
  toFun
    | .a i => paritySign i
    | .xa i => paritySign i
  map_one' := by
    refine (congrArg paritySign (Nat.cast_zero (R := ZMod (2 * n))).symm).trans ?_
    exact paritySign_natCast (dvd_zero 2)
  map_mul' := by
    rintro (i | i) (j | j)
    · exact paritySign_add i j
    · exact (paritySign_sub j i).trans (mul_comm _ _)
    · exact paritySign_add i j
    · refine (paritySign_sub ((n : ZMod (2 * n)) + j) i).trans ?_
      rw [paritySign_add, paritySign_natCast hn, one_mul, mul_comm]

end Characters

/-! ### Nilpotence of the characteristic classes -/

section Nilpotent

variable {G : Type} [Group G] [Finite G] {k : ℕ} (e : G ≃* QuaternionGroup (2 ^ (k + 1)))

include e in
/-- The classes of degree one of a generalized quaternion group are nilpotent. -/
theorem exists_pow_eq_zero (w : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) 1) :
    ∃ r : ℕ, (cohomologyOf 1 w : BaseRing (ZMod 2) G) ^ r = 0 := by
  obtain ⟨t, ht⟩ := exists_periodicRing e
  obtain ⟨v, hv, hv0⟩ := ht.nilpotent 1 (by decide) w
  obtain ⟨r, hr⟩ := exists_eq_pow_of_powers hv
  exact ⟨r, by rw [← hr, hv0, map_zero]⟩

include e in
/-- The characteristic class of the restriction of a character of a generalized quaternion group is
nilpotent. -/
theorem exists_signClass_pow_eq_zero {H : Type} [Group H] (κ : H →* G) (χ : G →* ℤˣ) :
    ∃ r : ℕ, (cohomologyOf 1 (signClass (χ.comp κ)) : BaseRing (ZMod 2) H) ^ r = 0 := by
  obtain ⟨r, hr⟩ := exists_pow_eq_zero e (signClass χ)
  refine ⟨r, ?_⟩
  have h₁ : cohomologyRingMap (K := ZMod 2) (TopCat.ofHom κ.classifyingSpaceMap)
      (cohomologyOf 1 (signClass χ)) = cohomologyOf 1 (signClass (χ.comp κ)) :=
    (cohomologyRingMap_of _ 1 _).trans (congrArg (cohomologyOf 1) (signClass_comp κ χ))
  rw [← h₁, ← map_pow, hr, map_zero]

end Nilpotent

/-! ### The chain of subgroups -/

/-- The restriction to a subgroup and to the group of order two. -/
theorem resCenter_ker_ne {G : Type} [Group G] (χ : G →* ℤˣ) {ι : Cg 2 →* G} (hι : ∀ a, ι a ∈ χ.ker)
    {u : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) 4}
    (hu : cohomologyMap (TopCat.ofHom ι.classifyingSpaceMap) 4 u ≠ 0) :
    cohomologyMap (TopCat.ofHom (ι.codRestrict χ.ker hι).classifyingSpaceMap) 4
      (cohomologyMap (TopCat.ofHom χ.ker.subtype.classifyingSpaceMap) 4 u) ≠ 0 :=
  fun h ↦ hu ((FadellHusseini.pb_classifyingSpaceMap_comp χ.ker.subtype
    (ι.codRestrict χ.ker hι) 4 u).trans h)

/-- **Cyclic groups**: periodicity in high degrees for a cyclic group of order `2 ^ (j + 1)`, an
injective homomorphism `ι` from the group of order two, and a class `u` with `ι^* u ≠ 0`. -/
theorem highPeriodic_cyclic (j : ℕ) : ∀ (H : Type) [Group H] [Finite H] [IsCyclic H],
    Nat.card H = 2 ^ (j + 1) → ∀ (ι : Cg 2 →* H), Function.Injective ι →
      ∀ u : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace H)) 4,
        cohomologyMap (TopCat.ofHom ι.classifyingSpaceMap) 4 u ≠ 0 → HighPeriodic ι u := by
  induction j with
  | zero =>
    intro H _ _ _ hH ι hι u hu
    refine highPeriodic_of_bijective (hι.bijective_of_nat_card_le ?_) hu
    rw [hH, Nat.card_eq_fintype_card]
    decide
  | succ j ih =>
    intro H _ _ _ hH ι hι u hu
    have hn : (2 : ℕ) ∣ 2 ^ (j + 1) := dvd_pow_self 2 (Nat.succ_ne_zero j)
    let μ : H ≃* Multiplicative (ZMod (2 * 2 ^ (j + 1))) :=
      mulEquivOfCyclicCardEq (by rw [hH, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
        ZMod.card, pow_succ' 2 (j + 1)])
    let κ : H →* QuaternionGroup (2 ^ (j + 1)) :=
      (MonoidHom.mk' (fun i : Multiplicative (ZMod (2 * 2 ^ (j + 1))) ↦
        QuaternionGroup.a i.toAdd) fun _ _ ↦ rfl).comp μ.toMonoidHom
    let χ : H →* ℤˣ := (parityCharacter hn).comp κ
    have hχ : Function.Surjective χ := by
      intro ε
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨1, map_one χ⟩
      · refine ⟨μ.symm (Multiplicative.ofAdd 1), ?_⟩
        change paritySign (μ (μ.symm (Multiplicative.ofAdd 1))).toAdd = -1
        rw [MulEquiv.apply_symm_apply]
        exact paritySign_one
    have hker : ∀ a, ι a ∈ χ.ker := by
      intro a
      refine MonoidHom.mem_ker.2 ?_
      change paritySign (μ (ι a)).toAdd = 1
      have : NeZero (2 * 2 ^ (j + 1)) := ⟨by positivity⟩
      let i := (μ (ι a)).toAdd
      have h₁ : ι a * ι a = 1 := by
        rw [← map_mul, (by decide : ∀ a : Cg 2, a * a = 1) a, map_one]
      have h₂ : i + i = 0 := congrArg Multiplicative.toAdd
        ((map_mul μ _ _).symm.trans ((congrArg μ h₁).trans (map_one μ)))
      have h₃ : ((2 * i.val : ℕ) : ZMod (2 * 2 ^ (j + 1))) = 0 := by
        refine (congrArg Nat.cast (two_mul i.val)).trans ((Nat.cast_add _ _).trans ?_)
        exact (congrArg₂ (· + ·) (ZMod.natCast_zmod_val i) (ZMod.natCast_zmod_val i)).trans h₂
      have h₄ : 2 ^ (j + 1) ∣ i.val :=
        Nat.dvd_of_mul_dvd_mul_left two_pos ((ZMod.natCast_eq_zero_iff _ _).1 h₃)
      refine (congrArg paritySign (ZMod.natCast_zmod_val i).symm).trans ?_
      exact paritySign_natCast (hn.trans h₄)
    obtain ⟨r, hr⟩ := exists_signClass_pow_eq_zero (MulEquiv.refl _) κ (parityCharacter hn)
    refine HighPeriodic.of_ker χ hχ hker hr (ih χ.ker ?_ _ ?_ _ (resCenter_ker_ne χ hker hu))
    · have h₁ := χ.ker.card_mul_index
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hχ, Subgroup.card_top,
        Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int, hH, pow_succ] at h₁
      exact Nat.eq_of_mul_eq_mul_right two_pos h₁
    · exact fun a b h ↦ hι (congrArg Subtype.val h)

/-- **Generalized quaternion groups**: let `u ∈ H⁴(BG; 𝔽₂)` be a class with nonzero restriction to
the centre `C`. For every pair `(X, A)` of `G`-spaces with trivial action of `C` and with
`Hⁱ(X, A; 𝔽₂) = 0` for `i > N`, the product with `u` is bijective on `Hⁿ_G(X, A; 𝔽₂)` for
`n > N`. -/
theorem highPeriodic_quaternion {G : Type} [Group G] [Finite G] {k : ℕ}
    (e : G ≃* QuaternionGroup (2 ^ (k + 1)))
    {u : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) 4}
    (hu : cohomologyMap (TopCat.ofHom (centralHom e).classifyingSpaceMap) 4 u ≠ 0) :
    HighPeriodic (centralHom e) u := by
  let χ : G →* ℤˣ := (flipCharacter (2 ^ (k + 1))).comp e.toMonoidHom
  have hχ : Function.Surjective χ := by
    intro ε
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact ⟨1, map_one χ⟩
    · refine ⟨e.symm (.xa 0), ?_⟩
      change flipCharacter _ (e (e.symm (.xa 0))) = -1
      rw [MulEquiv.apply_symm_apply]
      rfl
  let g : G := e.symm (.a 1)
  have hg : g ∈ χ.ker := by
    refine MonoidHom.mem_ker.2 ?_
    change flipCharacter _ (e (e.symm (.a 1))) = 1
    rw [MulEquiv.apply_symm_apply]
    rfl
  have hn : NeZero (2 ^ (k + 1)) := ⟨by positivity⟩
  have hg₁ : g ≠ 1 := fun h ↦ by
    have h₁ : (QuaternionGroup.a 1 : QuaternionGroup (2 ^ (k + 1))) = .a 0 :=
      e.symm.injective (h.trans (map_one e.symm).symm)
    have : Fact (1 < 2 * 2 ^ (k + 1)) := ⟨by have := Nat.one_le_two_pow (n := k + 1); omega⟩
    exact one_ne_zero (QuaternionGroup.a.inj h₁)
  have hker : ∀ a, centralHom e a ∈ χ.ker := by
    intro a
    rcases (by decide : ∀ t : Cg 2, t = 1 ∨ t = generator) a with rfl | rfl
    · rw [map_one]
      exact one_mem _
    · rw [centralHom_generator]
      exact (Subgroup.zpowers_le.2 hg)
        (involution_mem e (centralElement_spec e).1 (centralElement_spec e).2 hg₁)
  have hbij : ∃ f : Multiplicative (ZMod (2 * 2 ^ (k + 1))) →* χ.ker, Function.Bijective f := by
    refine ⟨MonoidHom.mk' (fun i ↦ ⟨e.symm (.a i.toAdd), ?_⟩) fun i j ↦ ?_, ?_, ?_⟩
    · refine MonoidHom.mem_ker.2 ?_
      change flipCharacter _ (e (e.symm (.a i.toAdd))) = 1
      rw [MulEquiv.apply_symm_apply]
      rfl
    · exact Subtype.ext (map_mul e.symm (.a i.toAdd) (.a j.toAdd))
    · intro i j h
      exact QuaternionGroup.a.inj (e.symm.injective (congrArg Subtype.val h))
    · rintro ⟨x, hx⟩
      have hx' : flipCharacter _ (e x) = 1 := MonoidHom.mem_ker.1 hx
      rcases h : e x with i | i
      · exact ⟨Multiplicative.ofAdd i, Subtype.ext ((congrArg e.symm h).symm.trans
          (e.symm_apply_apply x))⟩
      · rw [h] at hx'
        exact absurd (show (-1 : ℤˣ) = 1 from hx') (by decide)
  obtain ⟨f, hf⟩ := hbij
  have hc : IsCyclic χ.ker := isCyclic_of_surjective f hf.2
  obtain ⟨r, hr⟩ := exists_pow_eq_zero e (signClass χ)
  refine HighPeriodic.of_ker χ hχ hker hr (highPeriodic_cyclic (k + 1) χ.ker ?_ _ ?_ _
    (resCenter_ker_ne χ hker hu))
  · rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      ZMod.card, pow_succ' 2 (k + 1)]
  · exact fun a b h ↦ centralHom_injective e (congrArg Subtype.val h)

end TopComb.FixedPointModules
