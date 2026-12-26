module

public import TopComb.DavisComplex.Cosets
public import TauCeti.GroupTheory.Coxeter.Geometric.Sign

import Mathlib.Data.ZMod.QuotientGroup

/-!
# Finite subgroups of Coxeter groups

* `TopComb.DavisComplex.exists_conj_mem_parabolic`: **every finite subgroup of a Coxeter group is
  conjugate to a subgroup of a finite standard parabolic subgroup** (J. Tits).
* `TopComb.DavisComplex.exists_forall_smul_eq`: equivalently, every finite subgroup fixes a vertex
  of the Davis complex.
* `TopComb.DavisComplex.isOfFinOrder_iff`: an element has finite order if and only if it is
  conjugate to an element of a finite standard parabolic subgroup.

The proof uses the geometric representation `ρ` of `W` on the vector space `V` with the basis of the
simple roots `α i`, and linear forms on `V`; this is the action on the dual space, that is, on the
Tits cone. For a finite subgroup `G` let `f` be the sum of the forms `f₀ ∘ ρ g`, `g ∈ G`, where `f₀`
has the value `1` on the simple roots. Then `f` is invariant under `G`, and it is positive on all
but finitely many positive roots. Hence there is a `w` in `W` such that `f ∘ ρ w` is nonnegative on
all positive roots. The stabilizer of such a form is the standard parabolic subgroup of the simple
roots on which it vanishes, and this subgroup is finite, since only finitely many roots belong to
it.

## References

* N. Bourbaki, *Groupes et algèbres de Lie, Chapitres 4, 5 et 6*, 1968, Chapter V, § 4, exercises.
* M. W. Davis, *The geometry and topology of Coxeter groups*, Princeton University Press, 2008.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge University Press, 1990,
  Section 5.13 (the Tits cone).
-/

@[expose] public section

open TopComb.Coxeter

namespace TopComb.DavisComplex

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "ρ" => cs.geometricRepresentation

/-- The positive roots of the geometric representation of a Coxeter system. -/
def positiveRoots : Set (B →₀ ℝ) := {v | v ∈ cs.geometricRoots ∧ 0 < v}

variable {cs}

theorem apply_mem_or_neg_mem {v : B →₀ ℝ} (hv : v ∈ positiveRoots cs) (w : W) :
    ρ w v ∈ positiveRoots cs ∨ -ρ w v ∈ positiveRoots cs := by
  have h := (cs.geometricRepresentation_apply_mem_geometricRoots_iff w).mpr hv.1
  exact (cs.pos_or_neg_of_mem_geometricRoots h).imp (fun h' => ⟨h, h'⟩)
    fun h' => ⟨cs.neg_mem_geometricRoots_iff.mpr h, neg_pos.mpr h'⟩

theorem single_one_pos (i : B) : 0 < Finsupp.single i (1 : ℝ) :=
  lt_of_le_of_ne (Finsupp.single_nonneg.mpr zero_le_one)
    (Finsupp.single_ne_zero.mpr one_ne_zero).symm

theorem single_mem_positiveRoots (i : B) : Finsupp.single i 1 ∈ positiveRoots cs :=
  ⟨cs.single_mem_geometricRoots i, single_one_pos i⟩

theorem simple_apply_mem {i : B} {v : B →₀ ℝ} (hv : v ∈ positiveRoots cs)
    (hne : v ≠ Finsupp.single i 1) : ρ (cs.simple i) v ∈ positiveRoots cs := by
  refine ⟨(cs.geometricRepresentation_apply_mem_geometricRoots_iff _).mpr hv.1, ?_⟩
  rw [cs.geometricRepresentation_simple]
  exact cs.geometricReflection_pos_of_mem_geometricRoots hv.1 hv.2 hne

theorem simple_apply_single (i : B) :
    ρ (cs.simple i) (Finsupp.single i 1) = -Finsupp.single i (1 : ℝ) := by
  rw [cs.geometricRepresentation_simple, M.geometricReflection_apply_single_self]

theorem apply_apply (x y : W) (v : B →₀ ℝ) : ρ x (ρ y v) = ρ (x * y) v := by
  rw [map_mul]; rfl

variable (cs) in
/-- An element of a Coxeter group makes only finitely many positive roots negative. -/
theorem finite_inversions (w : W) :
    {v | v ∈ positiveRoots cs ∧ ρ w v ∉ positiveRoots cs}.Finite := by
  induction w using cs.simple_induction_right with
  | one => simp
  | mul_simple_right w i ih =>
    refine ((ih.image fun v => ρ (cs.simple i) v).insert (Finsupp.single i 1)).subset ?_
    rintro v ⟨hv, hv'⟩
    by_cases h : v = Finsupp.single i 1
    · exact Or.inl h
    · refine Or.inr ⟨ρ (cs.simple i) v, ⟨simple_apply_mem hv h, by rwa [apply_apply]⟩, ?_⟩
      simp only [apply_apply, cs.simple_mul_simple_self, map_one]
      rfl

/-- **Moving a linear form into the fundamental chamber.** If a linear form is negative on only
finitely many positive roots, then a translate of it is nonnegative on all positive roots. -/
theorem exists_forall_nonneg (f : (B →₀ ℝ) →ₗ[ℝ] ℝ)
    (hf : {v | v ∈ positiveRoots cs ∧ f v < 0}.Finite) :
    ∃ w : W, ∀ v ∈ positiveRoots cs, 0 ≤ f (ρ w v) := by
  obtain ⟨n, hn⟩ : ∃ n, {v | v ∈ positiveRoots cs ∧ f v < 0}.ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases h : ∃ i, f (Finsupp.single i 1) < 0
    · obtain ⟨i, hi⟩ := h
      let N : Set (B →₀ ℝ) := {v | v ∈ positiveRoots cs ∧ f v < 0}
      let N' : Set (B →₀ ℝ) := {v | v ∈ positiveRoots cs ∧ (f ∘ₗ ρ (cs.simple i)) v < 0}
      have hinj : Function.Injective fun v => ρ (cs.simple i) v :=
        (cs.geometricRepresentation.apply_bijective _).injective
      have hsub : (fun v => ρ (cs.simple i) v) '' N' ⊆ N \ {Finsupp.single i 1} := by
        rintro _ ⟨v, ⟨hv, hv'⟩, rfl⟩
        have hne : v ≠ Finsupp.single i 1 := by
          rintro rfl
          rw [LinearMap.comp_apply, simple_apply_single, map_neg, neg_lt_zero] at hv'
          exact lt_asymm hi hv'
        refine ⟨⟨simple_apply_mem hv hne, hv'⟩, fun h => ?_⟩
        have h₂ : v = -Finsupp.single i 1 := hinj (by
          simp only [map_neg, simple_apply_single, neg_neg]
          exact h)
        have h₃ := hv.2
        rw [h₂, neg_pos] at h₃
        exact lt_asymm h₃ (single_one_pos i)
      have hfin : N'.Finite := Set.Finite.of_finite_image ((hf.sdiff).subset hsub) hinj.injOn
      have hcard : N'.ncard < n := by
        rw [← Set.ncard_image_of_injective N' hinj, ← hn]
        refine (Set.ncard_le_ncard hsub hf.sdiff).trans_lt ?_
        exact Set.ncard_sdiff_singleton_lt_of_mem ⟨single_mem_positiveRoots i, hi⟩ hf
      obtain ⟨w, hw⟩ := ih _ hcard _ hfin rfl
      refine ⟨cs.simple i * w, fun v hv => ?_⟩
      rw [← apply_apply]
      exact hw v hv
    · push Not at h
      refine ⟨1, fun v hv => ?_⟩
      rw [map_one]
      change 0 ≤ f v
      rw [← Finsupp.sum_single v, Finsupp.sum, map_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [← mul_one (v i), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
      exact mul_nonneg (hv.2.le i) (h i)

/-- **The stabilizer of a linear form in the closed fundamental chamber** is contained in the
standard parabolic subgroup of the simple roots on which the form vanishes. -/
theorem mem_parabolic_of_forall_nonneg {f : (B →₀ ℝ) →ₗ[ℝ] ℝ}
    (hf : ∀ v ∈ positiveRoots cs, 0 ≤ f v) {w : W} (hw : ∀ v, f (ρ w v) = f v) :
    w ∈ cs.parabolic {i | f (Finsupp.single i 1) = 0} := by
  obtain ⟨n, hn⟩ : ∃ n, cs.length w = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases h1 : w = 1
    · rw [h1]
      exact one_mem _
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one h1
    have hneg := (cs.geometricRepresentation_single_neg_iff w i).mpr hi
    have hi0 : f (Finsupp.single i 1) = 0 := by
      refine le_antisymm ?_ (hf _ (single_mem_positiveRoots i))
      have h := hf (-ρ w (Finsupp.single i 1)) ⟨cs.neg_mem_geometricRoots_iff.mpr
        ((cs.geometricRepresentation_apply_mem_geometricRoots_iff w).mpr
          (cs.single_mem_geometricRoots i)), neg_pos.mpr hneg⟩
      rw [map_neg, hw] at h
      linarith
    have hs (v : B →₀ ℝ) : f (ρ (cs.simple i) v) = f v := by
      rw [cs.geometricRepresentation_simple, M.geometricReflection_apply, map_sub, map_smul, hi0,
        smul_zero, sub_zero]
    have h2 := ih _ (hn ▸ hi) (w := w * cs.simple i)
      (fun v => by rw [← apply_apply, hw, hs]) rfl
    exact (Subgroup.mul_mem_cancel_right _ (cs.simple_mem_parabolic hi0)).mp h2

/-- If a linear form is nonnegative on the positive roots and vanishes on only finitely many of
them, then the simple roots on which it vanishes form a spherical set. -/
theorem isSpherical_of_forall_nonneg {f : (B →₀ ℝ) →ₗ[ℝ] ℝ}
    (hfin : {v | v ∈ positiveRoots cs ∧ f v = 0}.Finite) :
    IsSpherical cs {i | f (Finsupp.single i 1) = 0} := by
  let T : Set B := {i | f (Finsupp.single i 1) = 0}
  let Z : Set (B →₀ ℝ) := {v | v ∈ positiveRoots cs ∧ f v = 0}
  have hs {w : W} (hw : w ∈ cs.parabolic T) (v : B →₀ ℝ) : f (ρ w v) = f v := by
    obtain ⟨ω, hω, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hw
    clear hw
    induction ω generalizing v with
    | nil => simp
    | cons i ω ih =>
      have hi0 : f (Finsupp.single i 1) = 0 := hω i List.mem_cons_self
      rw [cs.wordProd_cons, ← apply_apply, cs.geometricRepresentation_simple,
        M.geometricReflection_apply, map_sub, map_smul, hi0, smul_zero, sub_zero]
      exact ih v fun j hj => hω j (List.mem_cons_of_mem _ hj)
  have hZ : (Z ∪ (fun v => -v) '' Z).Finite := hfin.union (hfin.image _)
  have : Finite ↥(Z ∪ (fun v => -v) '' Z) := hZ.to_subtype
  have hT : T.Finite := Set.Finite.of_finite_image (f := fun i => Finsupp.single i (1 : ℝ))
    (hfin.subset (by rintro _ ⟨i, hi, rfl⟩; exact ⟨single_mem_positiveRoots i, hi⟩))
    (fun i _ j _ h => Finsupp.single_left_injective one_ne_zero h)
  have : Finite T := hT.to_subtype
  let φ : cs.parabolic T → T → ↥(Z ∪ (fun v => -v) '' Z) := fun w i =>
    ⟨ρ w.1 (Finsupp.single i.1 1), by
      have h0 : f (ρ w.1 (Finsupp.single i.1 1)) = 0 := (hs w.2 _).trans i.2
      refine (apply_mem_or_neg_mem (single_mem_positiveRoots i.1) w.1).imp (fun h => ⟨h, h0⟩)
        fun h => ⟨_, ⟨h, by rw [map_neg, h0, neg_zero]⟩, neg_neg _⟩⟩
  refine Finite.of_injective φ fun x y hxy => ?_
  by_contra hne
  have hne' : y.1⁻¹ * x.1 ≠ 1 := fun h => hne (Subtype.ext (inv_mul_eq_one.mp h).symm)
  obtain ⟨i, hi, hd⟩ := cs.exists_rightDescent_mem_of_mem_parabolic_of_ne_one
    (mul_mem (inv_mem y.2) x.2) hne'
  have h := (cs.geometricRepresentation_single_neg_iff _ i).mpr hd
  have h' : ρ x.1 (Finsupp.single i 1) = ρ y.1 (Finsupp.single i 1) :=
    congrArg Subtype.val (congrFun hxy ⟨i, hi⟩)
  rw [← apply_apply, h', apply_apply, inv_mul_cancel, map_one] at h
  exact lt_asymm h (single_one_pos i)

variable (cs) in
/-- **Finite subgroups of Coxeter groups** (J. Tits). Every finite subgroup `G` of a Coxeter group
is conjugate to a subgroup of a finite standard parabolic subgroup: there are an element `w` and a
spherical set `T` with `w⁻¹ G w ⊆ W_T`. The set of simple reflections may be infinite. -/
theorem exists_conj_mem_parabolic (G : Subgroup W) [Finite G] :
    ∃ (w : W) (T : Set B), IsSpherical cs T ∧ ∀ g ∈ G, w⁻¹ * g * w ∈ cs.parabolic T := by
  have := Fintype.ofFinite G
  let f₀ : (B →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ fun _ => (1 : ℝ)
  have hf₀ {v : B →₀ ℝ} (hv : 0 < v) : 0 < f₀ v := by
    have h : f₀ v = ∑ i ∈ v.support, v i := by
      simp [f₀, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [h]
    refine Finset.sum_pos (fun i hi => lt_of_le_of_ne (hv.le i)
      (Finsupp.mem_support_iff.mp hi).symm)
      (Finsupp.support_nonempty_iff.mpr hv.ne')
  let f : (B →₀ ℝ) →ₗ[ℝ] ℝ := ∑ g : G, f₀ ∘ₗ ρ g.1
  have hf (v : B →₀ ℝ) : f v = ∑ g : G, f₀ (ρ g.1 v) := by simp [f, LinearMap.sum_apply]
  have hG (g : G) (v : B →₀ ℝ) : f (ρ g.1 v) = f v := by
    rw [hf, hf]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun x => ?_
    rw [apply_apply]
    rfl
  -- the form is positive on all but finitely many positive roots
  have hfin : {v | v ∈ positiveRoots cs ∧ f v ≤ 0}.Finite := by
    refine (Set.finite_iUnion fun g : G => finite_inversions cs g.1).subset fun v ⟨hv, hv'⟩ => ?_
    by_contra h
    simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_and, not_not] at h
    refine hv'.not_gt ?_
    rw [hf]
    exact Finset.sum_pos (fun g _ => hf₀ (h g hv).2) ⟨1, Finset.mem_univ _⟩
  obtain ⟨w, hw⟩ := exists_forall_nonneg f (hfin.subset fun v hv => ⟨hv.1, hv.2.le⟩)
  have hinj : Function.Injective fun v => ρ w v :=
    (cs.geometricRepresentation.apply_bijective _).injective
  have hfin' : {v | v ∈ positiveRoots cs ∧ (f ∘ₗ ρ w) v = 0}.Finite := by
    refine ((finite_inversions cs w).union (Set.Finite.of_finite_image (f := fun v => ρ w v)
      (s := {v | ρ w v ∈ positiveRoots cs ∧ f (ρ w v) ≤ 0}) (hfin.subset ?_) hinj.injOn)).subset ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact hv
    · rintro v ⟨hv, hv'⟩
      by_cases h : ρ w v ∈ positiveRoots cs
      · exact Or.inr ⟨h, hv'.le⟩
      · exact Or.inl ⟨hv, h⟩
  refine ⟨w, _, isSpherical_of_forall_nonneg hfin', fun g hg =>
    mem_parabolic_of_forall_nonneg hw fun v => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, apply_apply]
  rw [show w * (w⁻¹ * g * w) = g * w by group, ← apply_apply]
  exact hG ⟨g, hg⟩ _

variable (cs) in
/-- **Every finite subgroup of a Coxeter group fixes a vertex of the Davis complex.** -/
theorem exists_forall_smul_eq (G : Subgroup W) [Finite G] :
    ∃ C : SphericalCoset cs, ∀ g ∈ G, g • C = C := by
  obtain ⟨w, T, hT, h⟩ := exists_conj_mem_parabolic cs G
  exact ⟨SphericalCoset.mk w T hT, fun g hg => SphericalCoset.mem_stabilizer_mk_iff.mpr (h g hg)⟩

variable (cs) in
/-- A subgroup of a Coxeter group is finite if and only if it fixes a vertex of the Davis
complex. -/
theorem finite_subgroup_iff (G : Subgroup W) :
    Finite G ↔ ∃ C : SphericalCoset cs, ∀ g ∈ G, g • C = C := by
  refine ⟨fun _ => exists_forall_smul_eq cs G, fun ⟨C, hC⟩ => ?_⟩
  exact Finite.of_injective _ (Subgroup.inclusion_injective
    (show G ≤ MulAction.stabilizer W C from fun g hg => MulAction.mem_stabilizer_iff.mpr (hC g hg)))

variable (cs) in
/-- An element of a Coxeter group has finite order if and only if it is conjugate to an element of a
finite standard parabolic subgroup. -/
theorem isOfFinOrder_iff {x : W} : IsOfFinOrder x ↔
    ∃ (w : W) (T : Set B), IsSpherical cs T ∧ w⁻¹ * x * w ∈ cs.parabolic T := by
  constructor
  · intro h
    have : Finite (Subgroup.zpowers x) := finite_zpowers.mpr h
    obtain ⟨w, T, hT, h⟩ := exists_conj_mem_parabolic cs (Subgroup.zpowers x)
    exact ⟨w, T, hT, h x (Subgroup.mem_zpowers x)⟩
  · rintro ⟨w, T, hT, h⟩
    have : Finite (cs.parabolic T) := hT
    obtain ⟨n, hn, h₁⟩ := isOfFinOrder_iff_pow_eq_one.mp
      (isOfFinOrder_of_finite (⟨_, h⟩ : cs.parabolic T))
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
    have h₂ : (w⁻¹ * x * w) ^ n = 1 := congrArg Subtype.val h₁
    have h₃ := conj_pow (i := n) (a := w⁻¹) (b := x)
    rw [inv_inv, h₂] at h₃
    have h₄ := congrArg (fun y => w * y * w⁻¹) h₃
    simpa [mul_assoc] using h₄.symm

end TopComb.DavisComplex
