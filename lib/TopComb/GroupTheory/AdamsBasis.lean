module

public import TopComb.GroupTheory.AdamsNorm
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.Simple.Basic
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RepresentationTheory.Semisimple

/-!
# The integral irreducible basis and its character pairing

For any characteristic-zero field the irreducibles form an orthogonal integral
basis of the representation ring. Their squared lengths are the dimensions of the
division algebras of equivariant endomorphisms. Keeping these positive weights
allows us to prove the Adams result directly over the reals.
-/

@[expose] public section

noncomputable section

open TauCeti CategoryTheory
open scoped Classical

namespace TopComb.BorelSmith.Adams

variable {k : Type*} [Field k] [CharZero k] {G : Type*} [Group G] [Fintype G]

/-- The classes of simple representations, with isomorphic representatives identified. -/
def SimpleClass (k : Type*) [Field k] (G : Type*) [Group G] :=
  {x : repRing k G // ∃ V : FDRep k G, Simple V ∧ x = SplitK0.of V}

/-- The underlying representation-ring element. -/
def cls (i : SimpleClass k G) : repRing k G := i.val

omit [CharZero k] [Fintype G] in
lemma cls_injective : Function.Injective (cls (k := k) (G := G)) :=
  fun _ _ => Subtype.ext

omit [CharZero k] [Fintype G] in
lemma exists_simple (i : SimpleClass k G) :
    ∃ V : FDRep k G, Simple V ∧ cls i = SplitK0.of V := i.property

omit [CharZero k] [Fintype G] in
lemma exists_pos_degree (i : SimpleClass k G) :
    ∃ d : ℕ, 0 < d ∧ repRingCharacter k G (cls i) 1 = d := by
  obtain ⟨V, hV, hi⟩ := exists_simple i
  have := (FDRep.isIrreducible_of_simple V).nontrivial
  refine ⟨Module.finrank k V.V, Module.finrank_pos, ?_⟩
  rw [hi, repRingCharacter_of, FDRep.char_one]

/-- Additive induction on an actual representation using Maschke's theorem. -/
theorem simple_induction (P : repRing k G → Prop) (hzero : P 0)
    (hsimple : ∀ i : SimpleClass k G, P (cls i))
    (hadd : ∀ x y, P x → P y → P (x + y)) (V : FDRep k G) : P (SplitK0.of V) := by
  by_cases hs : Simple V
  · exact hsimple ⟨_, V, hs, rfl⟩
  cases subsingleton_or_nontrivial V.V with
  | inl ht =>
    have he : (SplitK0.of V : repRing k G) = 0 := by
      apply repRingCharacter_injective
      rw [repRingCharacter_of, map_zero]
      ext g
      change LinearMap.trace k V.V (V.ρ g) = 0
      rw [Subsingleton.elim (V.ρ g) 0, map_zero]
    rw [he]
    exact hzero
  | inr ht =>
    have hnt : Nontrivial (Subrepresentation V.ρ) := by
      refine ⟨⊥, ⊤, fun h => ?_⟩
      have he := congrArg Subrepresentation.toSubmodule h
      rw [Subrepresentation.toSubmodule_bot, Subrepresentation.toSubmodule_top] at he
      exact bot_ne_top he
    have hne : ¬ ∀ A : Subrepresentation V.ρ, A = ⊥ ∨ A = ⊤ :=
      fun h => hs ((FDRep.simple_iff_isIrreducible V).mpr ⟨h⟩)
    push Not at hne
    obtain ⟨A, ha, ha'⟩ := hne
    obtain ⟨B, hc⟩ := exists_isCompl A
    have hb : B ≠ ⊤ := fun h => ha (eq_bot_of_isCompl_top (h ▸ hc))
    have hlt (C : Subrepresentation V.ρ) (h : C ≠ ⊤) :
        Module.finrank k (FDRep.of C.toRepresentation).V < Module.finrank k V.V := by
      exact Submodule.finrank_lt (s := C.toSubmodule) fun he =>
        h (Subrepresentation.toSubmodule_injective (he.trans Subrepresentation.toSubmodule_top.symm))
    have he : (SplitK0.of V : repRing k G) =
        SplitK0.of (FDRep.of A.toRepresentation) + SplitK0.of (FDRep.of B.toRepresentation) := by
      apply repRingCharacter_injective
      rw [map_add, repRingCharacter_of, repRingCharacter_of, repRingCharacter_of,
        FDRep.character_of, FDRep.character_of]
      exact (Subrepresentation.char_add_eq_of_isCompl hc).symm
    rw [he]
    exact hadd _ _ (simple_induction P hzero hsimple hadd (FDRep.of A.toRepresentation))
      (simple_induction P hzero hsimple hadd (FDRep.of B.toRepresentation))
termination_by Module.finrank k V.V
decreasing_by
  · exact hlt A ha'
  · exact hlt B hb

theorem span_cls : ⊤ ≤ Submodule.span ℤ (Set.range (cls (k := k) (G := G))) := by
  intro x _
  obtain ⟨V, W, rfl⟩ := SplitK0.exists_eq_sub x
  have h (A : FDRep k G) :
      SplitK0.of A ∈ Submodule.span ℤ (Set.range (cls (k := k) (G := G))) :=
    simple_induction (fun y => y ∈ Submodule.span ℤ (Set.range cls)) (Submodule.zero_mem _)
      (fun i => Submodule.subset_span ⟨i, rfl⟩) (fun _ _ => Submodule.add_mem _) A
  exact Submodule.sub_mem _ (h V) (h W)

/-- The character pairing, additive in its second argument. -/
def pairing (x : repRing k G) : repRing k G →+ k where
  toFun y := (Nat.card G : k)⁻¹ * ∑ g, repRingCharacter k G x g * repRingCharacter k G y g⁻¹
  map_zero' := by simp
  map_add' y z := by simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [CharZero k] in
lemma pairing_symm (x y : repRing k G) : pairing x y = pairing y x := by
  apply congrArg ((Nat.card G : k)⁻¹ * ·)
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g => by simp [mul_comm]

lemma pairing_of (V W : FDRep k G) :
    pairing (SplitK0.of V : repRing k G) (SplitK0.of W) = (Module.finrank k (W ⟶ V) : k) := by
  have : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  simp only [pairing, AddMonoidHom.coe_mk, ZeroHom.coe_mk, repRingCharacter_of]
  exact FDRep.scalar_product_char_eq_finrank_equivariant W V

lemma pairing_cls_zero {i j : SimpleClass k G} (hne : i ≠ j) : pairing (cls i) (cls j) = 0 := by
  obtain ⟨V, hV, hi⟩ := exists_simple i
  obtain ⟨W, hW, hj⟩ := exists_simple j
  have h : ∀ _ : W ≅ V, False := fun e =>
    hne (cls_injective (hi.trans ((SplitK0.of_congr e.symm).trans hj.symm)))
  rw [hi, hj, pairing_of, finrank_hom_simple_simple_eq_zero_of_not_iso k h, Nat.cast_zero]

lemma pairing_cls_pos (i : SimpleClass k G) :
    ∃ d : ℤ, 0 < d ∧ pairing (cls i) (cls i) = d := by
  obtain ⟨V, hV, hi⟩ := exists_simple i
  have : Nontrivial (V ⟶ V) := ⟨𝟙 V, 0, id_ne_zero V⟩
  refine ⟨Module.finrank k (V ⟶ V), Int.natCast_pos.mpr Module.finrank_pos, ?_⟩
  rw [hi, pairing_of, Int.cast_natCast]

def weight (i : SimpleClass k G) : ℤ := (pairing_cls_pos i).choose

lemma weight_pos (i : SimpleClass k G) : 0 < weight i := (pairing_cls_pos i).choose_spec.1

lemma pairing_cls_self (i : SimpleClass k G) : pairing (cls i) (cls i) = weight i :=
  (pairing_cls_pos i).choose_spec.2

theorem linearIndependent_cls : LinearIndependent ℤ (cls (k := k) (G := G)) := by
  rw [linearIndependent_iff']
  intro s f h i hi
  have e := congrArg (pairing (cls i)) h
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i hi] at e
  · rw [map_zsmul, pairing_cls_self, zsmul_eq_mul, ← Int.cast_mul, Int.cast_eq_zero] at e
    exact (mul_eq_zero.mp e).resolve_right (weight_pos i).ne'
  · intro j _ hji
    rw [map_zsmul, pairing_cls_zero hji.symm, smul_zero]

/-- The integral basis of irreducible classes. -/
def simpleBasis : Module.Basis (SimpleClass k G) ℤ (repRing k G) :=
  Module.Basis.mk linearIndependent_cls span_cls

lemma simpleBasis_apply (i : SimpleClass k G) : simpleBasis i = cls i :=
  Module.Basis.mk_apply _ _ _

end TopComb.BorelSmith.Adams
