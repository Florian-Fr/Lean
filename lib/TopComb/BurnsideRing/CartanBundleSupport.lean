module

public import TopComb.BurnsideRing.CartanBundleMaps
public import TauCeti.RepresentationTheory.CharacterTable.Determined

/-!
# Fibre characters and the support of equivariant K⁰ on finite G-sets

Fibrewise characters detect the class of an equivariant bundle. Consequently a
p-regular Cartan factor in the splitting of IV (10.21) is nonzero exactly when
the corresponding cyclic subgroup has a fixed point.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti MulAction

namespace TopComb.BurnsideRing

/-- To identify two functors out of a groupoid up to isomorphism it suffices to
identify their values equivariantly under the automorphisms of each object. -/
lemma nonempty_iso_of_groupoid {C D : Type*} [Groupoid C] [Category D]
    (F J : C ⥤ D) (h : ∀ x, ∃ e : F.obj x ≅ J.obj x,
      ∀ f : x ⟶ x, F.map f ≫ e.hom = e.hom ≫ J.map f) : Nonempty (F ≅ J) := by
  classical
  choose e he using h
  let R : Setoid C :=
    { r := fun x y => Nonempty (x ⟶ y)
      iseqv := ⟨fun x => ⟨𝟙 x⟩, fun {_ _} h => h.map (fun f => inv f),
        fun {_ _ _} h₁ h₂ => ⟨h₁.some ≫ h₂.some⟩⟩ }
  let r (x : C) := (Quotient.mk R x).out
  have hr (x : C) : Nonempty (r x ⟶ x) := Quotient.exact (Quotient.out_eq (Quotient.mk R x))
  let t (x : C) : r x ≅ x := asIso (hr x).some
  let transport {a x : C} (u : a ≅ x) := (F.mapIso u).symm ≪≫ e a ≪≫ J.mapIso u
  have nat {x y a b : C} (f : x ⟶ y) (hab : a = b) (u : a ≅ x) (v : b ≅ y) :
      F.map f ≫ (transport v).hom = (transport u).hom ≫ J.map f := by
    subst b
    apply (cancel_epi (F.mapIso u).hom).mp
    apply (cancel_mono (J.mapIso v).inv).mp
    have key := he a (u.hom ≫ f ≫ v.inv)
    simp only [Functor.map_comp, Category.assoc] at key
    simp only [transport, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    exact key
  refine ⟨NatIso.ofComponents (fun x => transport (t x)) fun {x y} f => ?_⟩
  exact nat f (congrArg Quotient.out (Quotient.sound (s := R) ⟨f⟩)) (t x) (t y)

universe u v w

variable (k : Type u) [Field k] [CharZero k] (G : Type v) [Group G] [Finite G]
  (X : Type w) [MulAction G X]

/-- Bundles on a discrete G-set are isomorphic if their stabilizer characters agree. -/
lemma nonempty_bundle_iso_of_fibre_character (B C : DiscreteBundle k G X)
    (h : ∀ x, ((fibreBundle k G x).obj B).character = ((fibreBundle k G x).obj C).character) :
    Nonempty (B ≅ C) := by
  refine nonempty_iso_of_groupoid B C fun y => ?_
  obtain ⟨x, rfl⟩ := (ActionCategory.objEquiv G X).surjective y
  obtain ⟨e⟩ := FDRep.nonempty_iso_of_character_eq _ _ (h x)
  refine ⟨(Action.forget (FGModuleCat.{u} k) (stabilizer G x)).mapIso e, fun f => ?_⟩
  exact e.hom.comm ⟨f.hom, f.map_val⟩

/-- All fibre characters together detect vanishing in K⁰. -/
theorem discreteK_eq_zero_iff (z : DiscreteK k G X) :
    z = 0 ↔ ∀ (x : X) (g : stabilizer G x),
      repRingCharacter k (stabilizer G x) (fibreK k G x z) g = 0 := by
  constructor
  · rintro rfl x g
    rw [map_zero, map_zero, Pi.zero_apply]
  · intro h
    obtain ⟨B, C, he⟩ := SplitK0.exists_eq_sub (show SplitK0.{max u v w}
      (DiscreteBundle k G X) from z)
    change z = bundleClass k G X B - bundleClass k G X C at he
    rw [he, sub_eq_zero]
    suffices Nonempty (B ≅ C) from SplitK0.of_congr this.some
    refine nonempty_bundle_iso_of_fibre_character k G X B C fun x => ?_
    funext g
    have hg := h x g
    rw [he, map_sub, fibreK_bundleClass, fibreK_bundleClass, map_sub, Pi.sub_apply,
      repRingCharacter_of, repRingCharacter_of, sub_eq_zero] at hg
    exact hg

/-- The structure map from the Burnside ring is detected by cyclic marks
on point stabilizers. -/
theorem mem_ker_discreteK_iff {a : BurnsideRing G} :
    a ∈ RingHom.ker (algebraMap (BurnsideRing G) (DiscreteK k G X)) ↔
      ∀ (x : X) (g : stabilizer G x), mark (Subgroup.zpowers (g : G)) a = 0 := by
  change fromPointK k G X (linearization k G a) = 0 ↔ _
  rw [discreteK_eq_zero_iff]
  simp only [fibreK_fromPointK, repRingCharacter_repRingRes_apply,
    character_linearization, Subgroup.coe_subtype, Int.cast_eq_zero]

variable {p : ℕ} [Fact p.Prime]

/-- A prime supports the K-ring exactly when it can be represented by a cyclic
subgroup fixing a point. -/
theorem nontrivial_localizedModule_discreteK_iff_stabilizer (H : Subgroup G) :
    Nontrivial (LocalizedModule (primeIdeal H p).primeCompl (DiscreteK k G X)) ↔
      ∃ (x : X) (g : stabilizer G x), primeIdeal (Subgroup.zpowers (g : G)) p =
        primeIdeal H p := by
  rw [nontrivial_localizedModule_algebra_iff]
  constructor
  · intro h
    by_contra hc
    obtain ⟨s, hs, hs0⟩ := exists_block_multiplier (p := p) H
    exact hs (h ((mem_ker_discreteK_iff k G X).mpr fun x g =>
      hs0 _ (fun he => hc ⟨x, g, he⟩)))
  · rintro ⟨x, g, hg⟩ a ha
    rw [← hg, mem_primeIdeal, (mem_ker_discreteK_iff k G X).mp ha x g]
    exact dvd_zero _

/-- The nonzero factors in IV (10.21) for a finite G-set. The p-residual must
be a regular Cartan subgroup and must fix a point in X. -/
theorem nontrivial_localizedModule_discreteK_iff [Finite X] (H : Subgroup G) :
    Nontrivial (LocalizedModule (primeIdeal H p).primeCompl (DiscreteK k G X)) ↔
      IsFiniteRegularCartan p (pResidual p H) ∧ Nonempty (fixedPointsSet (pResidual p H) X) := by
  rw [nontrivial_localizedModule_discreteK_iff_stabilizer]
  constructor
  · rintro ⟨x, g, hg⟩
    refine ⟨(exists_zpowers_primeIdeal_iff H).mp ⟨g, hg⟩, ?_⟩
    have hc := primeIdeal_eq_iff_isConjugate_pResidual.mp hg
    have hx : Nonempty (fixedPointsSet (pResidual p (Subgroup.zpowers (g : G))) X) :=
      ⟨⟨x, mem_fixedPointsSet_iff.mpr fun _ h =>
        mem_stabilizer_iff.mp (Subgroup.zpowers_le.mpr g.2 (pResidual_le _ h))⟩⟩
    refine (Nat.card_pos_iff.mp ?_).1
    rw [← card_fixedPointsSet_eq_of_isConjugate X hc]
    exact Nat.card_pos
  · rintro ⟨h, ⟨x, hx⟩⟩
    obtain ⟨g, hg⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq _).mp h.1
    have hgx : g ∈ stabilizer G x := mem_stabilizer_iff.mpr
      (mem_fixedPointsSet_iff.mp hx g (hg ▸ Subgroup.mem_zpowers g))
    exact ⟨x, ⟨g, hgx⟩, by change primeIdeal (Subgroup.zpowers g) p = _
                           rw [hg, primeIdeal_pResidual]⟩

end TopComb.BurnsideRing
