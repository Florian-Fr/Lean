module

public import TopComb.Cohomology.BorelSpecialization

/-!
# Base change of cyclic Borel cohomology

The tensor product with the field via `η` is presented by its balancing relations. Restriction to
the fixed space becomes an isomorphism after this base change. To invert it, lift each class after
multiplication by a suitable power of `t`. A common denominator and the kernel part of localization
show independence of the lift. No bound on the cohomological dimension of the original space is
needed here.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TauCeti AlgebraicTopology
open scoped DirectSum TensorProduct

namespace TopComb.BorelCyclicDegrees

open Volovikov.Periodicity (Cg Fp BG)
open CyclicCohomologyRing

variable (p : ℕ) [Fact p.Prime] {t : Coh p 2} (ht : t ≠ 0) {s : Coh p 1} (hs : s ≠ 0)
  (X : Type) [TopologicalSpace X] [MulAction (Cg p) X]

/-- Total Borel cohomology, with finite support in degree. -/
abbrev TotalBorel := ⨁ i, H p (Base p X) i

/-- The summand of cohomological degree `i`. -/
abbrev inclB (i : ℕ) := DirectSum.lof (ZMod p) ℕ (H p (Base p X)) i

/-- The relations `(u ⌣ x) ⊗ 1 = x ⊗ η(u)`. -/
def balancing : Submodule (ZMod p) (TotalBorel p X) :=
  Submodule.span (ZMod p) {z | ∃ (a b c : ℕ) (h : a + b = c) (u : Coh p a)
    (x : H p (Base p X) b), z =
      inclB p X c (action p X u b c h x) - eta p ht hs a u • inclB p X b x}

/-- The specialization `H*_G(X) ⊗_η 𝔽_p`, in generators and relations. -/
abbrev Specialized := TotalBorel p X ⧸ balancing p ht hs X

/-- Send a class `x` of degree `i` to `x ⊗ 1`. -/
def specialize (i : ℕ) : H p (Base p X) i →ₗ[ZMod p] Specialized p ht hs X :=
  (balancing p ht hs X).mkQ.comp (inclB p X i)

theorem specialize_action {a b c : ℕ} (h : a + b = c) (u : Coh p a) (x : H p (Base p X) b) :
    specialize p ht hs X c (action p X u b c h x) =
      eta p ht hs a u • specialize p ht hs X b x := by
  rw [specialize, specialize, LinearMap.comp_apply, LinearMap.comp_apply, ← map_smul]
  exact (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨a, b, c, h, u, x, rfl⟩)

theorem specialize_powers {u : BorelClass (Cg p) (ZMod p)} (hu : BorelClass.Powers ⟨2, t⟩ u)
    {i j : ℕ} (h : u.1 + i = j) (x : H p (Base p X) i) :
    specialize p ht hs X j (action p X u.2 i j h x) = specialize p ht hs X i x := by
  rw [specialize_action, eta_powers p ht hs hu, one_smul]

section Universal

variable {N : Type} [AddCommGroup N] [Module (ZMod p) N]
  (f : ∀ i, H p (Base p X) i →ₗ[ZMod p] N)
  (hf : ∀ (a b c : ℕ) (h : a + b = c) (u : Coh p a) (x : H p (Base p X) b),
    f c (action p X u b c h x) = eta p ht hs a u • f b x)

/-- The map induced on the specialization by any balanced family of homogeneous maps. -/
def liftSpecialized : Specialized p ht hs X →ₗ[ZMod p] N :=
  (balancing p ht hs X).liftQ (DirectSum.toModule _ _ _ f) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, b, c, h, u, x, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, inclB, inclB,
      DirectSum.toModule_lof, DirectSum.toModule_lof, hf a b c h, sub_self])

theorem liftSpecialized_apply (i : ℕ) (x : H p (Base p X) i) :
    liftSpecialized p ht hs X f hf (specialize p ht hs X i x) = f i x := by
  change (balancing p ht hs X).liftQ (DirectSum.toModule _ _ _ f) _
    (Submodule.Quotient.mk (inclB p X i x)) = _
  rw [Submodule.liftQ_apply, inclB, DirectSum.toModule_lof]

theorem specialized_ext {g g' : Specialized p ht hs X →ₗ[ZMod p] N}
    (h : ∀ i x, g (specialize p ht hs X i x) = g' (specialize p ht hs X i x)) : g = g' := by
  have he : g.comp (balancing p ht hs X).mkQ = g'.comp (balancing p ht hs X).mkQ :=
    DirectSum.linearMap_ext _ fun i => LinearMap.ext (h i)
  apply LinearMap.ext
  intro z
  obtain ⟨y, rfl⟩ := (balancing p ht hs X).mkQ_surjective z
  exact LinearMap.congr_fun he y

end Universal

lemma even_powers {u : BorelClass (Cg p) (ZMod p)} (hu : BorelClass.Powers ⟨2, t⟩ u) :
    Even u.1 := by
  induction hu with
  | one => exact ⟨0, rfl⟩
  | self => exact even_two
  | mul a b c h _ _ iha ihb =>
    change Even c
    rw [← h]
    exact iha.add ihb

lemma action_comm {a b i j : ℕ} (ha : Even a) (h : a + (b + i) = j)
    (u : Coh p a) (v : Coh p b) (x : H p (Base p X) i) :
    action p X u (b + i) j h (action p X v i (b + i) rfl x) =
      action p X v (a + i) j (by omega) (action p X u i (a + i) rfl x) := by
  rw [← LinearMap.comp_apply, ← action_mul p X rfl (by omega),
    ← LinearMap.comp_apply, ← action_mul p X (add_comm b a) (by omega),
    cup_comm_of_even p ha rfl (add_comm b a) u v]

section Fixed

local notation "F" => (fixedSetSubMulAction (Cg p) X)

/-- Fixed point restriction in the notation for absolute cohomology. -/
def resF (i : ℕ) : H p (Base p X) i →ₗ[ZMod p] H p (Base p F) i :=
  fixedRestriction p X i

lemma fixedRestriction_action {a b c : ℕ} (h : a + b = c) (u : Coh p a)
    (x : H p (Base p X) b) :
    resF p X c (action p X u b c h x) =
      action p F u b c h (resF p X b x) :=
  (borelCupAction_borelCohomologyMap (ZMod p) (Fp p)
    (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) X)) a b c h u x).symm

/-- Restriction to the fixed set after tensoring with the residue field. -/
def restrictSpecialized : Specialized p ht hs X →ₗ[ZMod p] Specialized p ht hs F :=
  liftSpecialized p ht hs X
    (fun i => (specialize p ht hs F i).comp (resF p X i)) (by
      intro a b c h u x
      rw [LinearMap.comp_apply, fixedRestriction_action, specialize_action, LinearMap.comp_apply])

theorem restrictSpecialized_apply (i : ℕ) (x : H p (Base p X) i) :
    restrictSpecialized p ht hs X (specialize p ht hs X i x) =
      specialize p ht hs F i (resF p X i x) := by
  rw [restrictSpecialized, liftSpecialized_apply, LinearMap.comp_apply]

variable (hR : IsBorelLocalIso (Fp p) {a | BorelClass.Powers ⟨2, t⟩ a}
    (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) X)))

include hR in
lemma specialize_of_fixed_eq {i : ℕ} {x y : H p (Base p X) i}
    (h : resF p X i x = resF p X i y) :
    specialize p ht hs X i x = specialize p ht hs X i y := by
  obtain ⟨u, hu, he⟩ := hR.1 i (x - y) (by
    change resF p X i (x - y) = 0
    rw [map_sub, h, sub_self])
  rw [← sub_eq_zero, ← map_sub, ← specialize_powers p ht hs X hu rfl]
  exact (congrArg (specialize p ht hs X (u.1 + i)) he).trans (map_zero _)

include hR in
lemma exists_resF (i : ℕ) (y : H p (Base p F) i) :
    ∃ (u : BorelClass (Cg p) (ZMod p)), BorelClass.Powers ⟨2, t⟩ u ∧
      ∃ x : H p (Base p X) (u.1 + i), resF p X _ x = action p F u.2 i _ rfl y :=
  hR.2 i y

include hR in
/-- Clearing denominators in a lift of `y` defines a class independent of all choices. -/
lemma exists_lift_fixed (i : ℕ) (y : H p (Base p F) i) :
    ∃ z : Specialized p ht hs X, ∀ (u : BorelClass (Cg p) (ZMod p)),
      BorelClass.Powers ⟨2, t⟩ u → ∀ x : H p (Base p X) (u.1 + i),
        resF p X _ x = action p F u.2 i _ rfl y →
          z = specialize p ht hs X (u.1 + i) x := by
  obtain ⟨v, hv, w, hw⟩ := exists_resF p X hR i y
  refine ⟨specialize p ht hs X (v.1 + i) w, fun u hu x hx => ?_⟩
  rw [← specialize_powers p ht hs X hu (show u.1 + (v.1 + i) = u.1 + (v.1 + i) from rfl),
    ← specialize_powers p ht hs X hv (show v.1 + (u.1 + i) = u.1 + (v.1 + i) by omega)]
  apply specialize_of_fixed_eq p ht hs X hR
  rw [fixedRestriction_action, fixedRestriction_action, hw, hx, action_comm p F (even_powers p hu)]

/-- Lift from the fixed set and specialize. -/
def liftFixed (i : ℕ) : H p (Base p F) i →ₗ[ZMod p] Specialized p ht hs X where
  toFun y := (exists_lift_fixed p ht hs X hR i y).choose
  map_add' y z := by
    obtain ⟨u, hu, x, hx⟩ := exists_resF p X hR i y
    obtain ⟨v, hv, w, hw⟩ := exists_resF p X hR i z
    rw [(exists_lift_fixed p ht hs X hR i y).choose_spec u hu x hx,
      (exists_lift_fixed p ht hs X hR i z).choose_spec v hv w hw,
      ← specialize_powers p ht hs X hv (show v.1 + (u.1 + i) = (u.1 + v.1) + i by omega),
      ← specialize_powers p ht hs X hu (show u.1 + (v.1 + i) = (u.1 + v.1) + i by omega),
      ← map_add]
    refine (exists_lift_fixed p ht hs X hR i (y + z)).choose_spec _
      (.mul u v _ rfl hu hv) _ ?_
    change resF p X _ _ = action p F (cup p _ _ _ rfl u.2 v.2) i _ rfl (y + z)
    rw [map_add, fixedRestriction_action, fixedRestriction_action, hx, hw, action_mul,
      map_add, LinearMap.comp_apply, LinearMap.comp_apply, action_comm p F (even_powers p hv)]
  map_smul' c y := by
    obtain ⟨u, hu, x, hx⟩ := exists_resF p X hR i y
    rw [(exists_lift_fixed p ht hs X hR i y).choose_spec u hu x hx,
      RingHom.id_apply, ← map_smul]
    exact (exists_lift_fixed p ht hs X hR i (c • y)).choose_spec u hu _
      (by rw [map_smul, hx, map_smul])

lemma liftFixed_apply {i : ℕ} {y : H p (Base p F) i} {u : BorelClass (Cg p) (ZMod p)}
    (hu : BorelClass.Powers ⟨2, t⟩ u) {x : H p (Base p X) (u.1 + i)}
    (hx : resF p X _ x = action p F u.2 i _ rfl y) :
    liftFixed p ht hs X hR i y = specialize p ht hs X _ x :=
  (exists_lift_fixed p ht hs X hR i y).choose_spec u hu x hx

lemma liftFixed_action (a b c : ℕ) (h : a + b = c) (v : Coh p a) (y : H p (Base p F) b) :
    liftFixed p ht hs X hR c (action p F v b c h y) =
      eta p ht hs a v • liftFixed p ht hs X hR b y := by
  subst c
  obtain ⟨u, hu, x, hx⟩ := exists_resF p X hR b y
  have hw : resF p X (u.1 + (a + b)) (action p X v (u.1 + b) _ (by omega) x) =
      action p F u.2 (a + b) _ rfl (action p F v b _ rfl y) := by
    rw [fixedRestriction_action, hx, action_comm p F (even_powers p hu) rfl]
  rw [liftFixed_apply p ht hs X hR hu hw, specialize_action, liftFixed_apply p ht hs X hR hu hx]

include hR in
/-- Specialization carries an isomorphism after localization at `t` to an isomorphism. -/
theorem bijective_restrictSpecialized : Function.Bijective (restrictSpecialized p ht hs X) := by
  let g := liftSpecialized p ht hs F (liftFixed p ht hs X hR) (liftFixed_action p ht hs X hR)
  have h₁ : g.comp (restrictSpecialized p ht hs X) = LinearMap.id := by
    refine specialized_ext p ht hs X fun i x => ?_
    rw [LinearMap.comp_apply, restrictSpecialized_apply, LinearMap.id_apply]
    unfold g
    rw [liftSpecialized_apply]
    have hu : BorelClass.Powers (G := Cg p) (k := ZMod p) ⟨2, t⟩ ⟨2, t⟩ := .self
    exact (liftFixed_apply p ht hs X hR hu (fixedRestriction_action p X rfl t x)).trans
      (specialize_powers p ht hs X hu rfl x)
  have h₂ : (restrictSpecialized p ht hs X).comp g = LinearMap.id := by
    refine specialized_ext p ht hs F fun i y => ?_
    obtain ⟨u, hu, x, hx⟩ := exists_resF p X hR i y
    unfold g
    rw [LinearMap.comp_apply, liftSpecialized_apply, liftFixed_apply p ht hs X hR hu hx,
      restrictSpecialized_apply, hx, specialize_powers p ht hs F hu, LinearMap.id_apply]
  exact ⟨Function.LeftInverse.injective (g := g) fun x => LinearMap.congr_fun h₁ x,
    Function.RightInverse.surjective (g := g) fun y => LinearMap.congr_fun h₂ y⟩

end Fixed

end TopComb.BorelCyclicDegrees
