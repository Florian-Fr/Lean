module

public import TopComb.Morse.Matching
public import TauCeti.Algebra.Homology.Contraction.Perturbation
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Finsupp.LSum

@[expose] public section

/-!
# Algebraic Morse theory: matchings, alternating paths and the perturbation lemma

Let `d` be a square-zero endomorphism of the free module `P →₀ R` on a poset `P`, over a commutative
ring `R`. The coefficient of `y` in `d x` is the *weight* `weight d x y`. A matching `M` of `P`
(`TopComb.PosetMatching`) is *Morse* for `d` (`PosetMatching.IsMorse`) if the weights
`weight d (M.up a) a` of the pairs are units, and if the relation `M.WeightedStep d` is
well-founded, where `a'` is a step below `a` if `a' ≠ a` are lower elements and `a'` occurs in
`d (M.up a)`. If `d` lowers the order and `M` is acyclic, then the relation is well-founded as soon
as there are only finitely many lower elements in each degree (`PosetMatching.IsMorse.of_isAcyclic`
in `TopComb.Morse.AlgebraicComplex`).

The module has the part of the theory without degrees; `TopComb.Morse.AlgebraicComplex` has the
version for complexes. Let `h` be the endomorphism that sends each lower element `a` to
`(weight d (M.up a) a)⁻¹ • M.up a` and all other elements to zero. The part of `d` on the matched
pairs has `h` as contraction onto the free module on the critical elements, and the basic
perturbation lemma (`TauCeti.LinearSpecialContraction.perturb`) gives a contraction for `d` itself.

## Main definitions

* `AlgebraicMorse.weight f x y`: the coefficient of `y` in `f x`.
* `PosetMatching.IsAlternatingPath`: the alternating paths
  `s ≻ a₁ ≺ M.up a₁ ≻ a₂ ≺ M.up a₂ ≻ ⋯ ≺ M.up aₙ ≻ t`, given by the list `[a₁, …, aₙ]`.
* `PosetMatching.pathWeight`: the weight of such a path, `(-1)ⁿ` times the product of the weights of
  the descending edges divided by the product of the weights of the pairs `(aᵢ, M.up aᵢ)`.
* `PosetMatching.morseDifferential`: the differential on the free module on the critical elements.

## Main results

* `PosetMatching.IsMorse.contraction`: a contraction of `(P →₀ R, d)` onto the free module on
  the critical elements with the Morse differential.
* `PosetMatching.IsMorse.morseDifferential_apply`: the coefficient of `t` in the Morse differential
  of `s` is the sum of the weights of the alternating paths from `s` to `t`; there are only finitely
  many such paths (`PosetMatching.IsMorse.finite_isAlternatingPath`).

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 11.3.
* E. Sköldberg, *Morse theory from an algebraic viewpoint*, Trans. Amer. Math. Soc. 358 (2006).
-/

open Finsupp Relation

universe u v

namespace TopComb

/-! ### Weights of linear maps between free modules -/

namespace AlgebraicMorse

variable {R : Type v} [CommRing R] {P Q S : Type*}

/-- The coefficient of the basis element `y` in the image of the basis element `x`. -/
noncomputable def weight (f : (P →₀ R) →ₗ[R] (Q →₀ R)) (x : P) (y : Q) : R := f (single x 1) y

theorem weight_def (f : (P →₀ R) →ₗ[R] (Q →₀ R)) (x : P) (y : Q) :
    weight f x y = f (single x 1) y := rfl

theorem ext_weight {f g : (P →₀ R) →ₗ[R] (Q →₀ R)} (h : ∀ x y, weight f x y = weight g x y) :
    f = g :=
  Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext (h x))

theorem apply_single (f : (P →₀ R) →ₗ[R] (Q →₀ R)) (x : P) (r : R) (y : Q) :
    f (single x r) y = r * weight f x y := by
  rw [← smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul, weight]

theorem apply_eq_sum (f : (P →₀ R) →ₗ[R] (Q →₀ R)) (v : P →₀ R) :
    f v = v.sum fun x r => r • f (single x 1) := by
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [Finsupp.sum, map_sum, Finsupp.sum]
  exact Finset.sum_congr rfl fun x _ => by rw [← smul_single_one, map_smul]

/-- If `y` occurs in `f v`, then it occurs in `f x` for some `x` in the support of `v`. -/
theorem exists_weight_ne_zero {f : (P →₀ R) →ₗ[R] (Q →₀ R)} {v : P →₀ R} {y : Q} (h : f v y ≠ 0) :
    ∃ x, v x ≠ 0 ∧ weight f x y ≠ 0 := by
  by_contra hn
  push Not at hn
  refine h ?_
  rw [apply_eq_sum, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finsupp.smul_apply, ← weight_def, hn x (Finsupp.mem_support_iff.mp hx), smul_zero]

theorem exists_of_weight_comp_ne_zero {f : (P →₀ R) →ₗ[R] (Q →₀ R)} {g : (Q →₀ R) →ₗ[R] (S →₀ R)}
    {x : P} {z : S} (h : weight (g ∘ₗ f) x z ≠ 0) : ∃ y, weight f x y ≠ 0 ∧ weight g y z ≠ 0 :=
  exists_weight_ne_zero h

theorem weight_add (f g : (P →₀ R) →ₗ[R] (Q →₀ R)) (x : P) (y : Q) :
    weight (f + g) x y = weight f x y + weight g x y := rfl

theorem weight_sub (f g : (P →₀ R) →ₗ[R] (Q →₀ R)) (x : P) (y : Q) :
    weight (f - g) x y = weight f x y - weight g x y := rfl

@[simp] theorem weight_zero (x : P) (y : Q) :
    weight (0 : (P →₀ R) →ₗ[R] (Q →₀ R)) x y = 0 := rfl

theorem weight_id [DecidableEq P] (x y : P) :
    weight (LinearMap.id : (P →₀ R) →ₗ[R] (P →₀ R)) x y = if x = y then 1 else 0 := by
  rw [weight, LinearMap.id_apply, single_apply]

end AlgebraicMorse

open AlgebraicMorse

namespace PosetMatching

variable {P : Type u} [PartialOrder P] {R : Type v} [CommRing R] (M : PosetMatching P)
  (d : Module.End R (P →₀ R))

theorem up_injective {a b : P} (ha : a ∈ M.lower) (hb : b ∈ M.lower) (h : M.up a = M.up b) :
    a = b :=
  congrArg Prod.fst (pairs_unique (M := M) (p := (a, M.up a)) (q := (b, M.up b)) ⟨ha, rfl⟩
    ⟨hb, rfl⟩ (x := M.up a) (Or.inr rfl) (Or.inr h))

/-! ### Morse matchings -/

/-- `a'` is a step below `a` if both are lower elements, `a' ≠ a`, and `a'` occurs in `d (M.up a)`.
-/
def WeightedStep (a' a : P) : Prop :=
  a' ∈ M.lower ∧ a ∈ M.lower ∧ a' ≠ a ∧ weight d (M.up a) a' ≠ 0

/-- A matching is Morse for the endomorphism `d` of the free module on `P` if the coefficient of
each lower element `a` in `d (M.up a)` is a unit and the steps are well-founded. -/
structure IsMorse : Prop where
  /-- The weights of the matched pairs are units. -/
  isUnit : ∀ a ∈ M.lower, IsUnit (weight d (M.up a) a)
  /-- There is no infinite descending sequence of steps. -/
  wellFounded : WellFounded (M.WeightedStep d)

/-- A sequence of steps of `d` is a sequence of steps in the poset if `d` lowers the order. -/
theorem WeightedStep.step {M : PosetMatching P} {d : Module.End R (P →₀ R)}
    (hd : ∀ x y, weight d x y ≠ 0 → y < x) {a' a : P} (h : M.WeightedStep d a' a) : M.Step a' a :=
  ⟨h.1, h.2.1, h.2.2.1, hd _ _ h.2.2.2⟩

/-- An acyclic matching with finitely many pairs is Morse for `d` if `d` lowers the order and the
weights of the pairs are units. -/
theorem IsMorse.of_finite {M : PosetMatching P} {d : Module.End R (P →₀ R)} (hM : M.IsAcyclic)
    (hd : ∀ x y, weight d x y ≠ 0 → y < x) (hu : ∀ a ∈ M.lower, IsUnit (weight d (M.up a) a))
    (hfin : M.lower.Finite) : M.IsMorse d :=
  ⟨hu, Subrelation.wf (fun h => h.step hd) ((isAcyclic_iff_wellFounded hfin).mp hM)⟩

/-! ### Alternating paths -/

section Paths

variable (w : P → P → R)

/-- The alternating paths `s ≻ a₁ ≺ M.up a₁ ≻ a₂ ≺ M.up a₂ ≻ ⋯ ≺ M.up aₙ ≻ t` for the weights
`w x y`, where `x ≻ y` means that `w x y ≠ 0`. The path is given by the list `l = [a₁, …, aₙ]` of
lower elements, which are distinct; `n = 0` is allowed. -/
def IsAlternatingPath (s : P) (l : List P) (t : P) : Prop :=
  (∀ a ∈ l, a ∈ M.lower) ∧ l.Nodup ∧
    List.Forall₂ (fun x y => w x y ≠ 0) (s :: l.map M.up) (l ++ [t])

/-- The weight of the alternating path `s ≻ a₁ ≺ M.up a₁ ≻ a₂ ≺ M.up a₂ ≻ ⋯ ≺ M.up aₙ ≻ t`: the
product of the weights `w s a₁`, `w (M.up a₁) a₂`, …, `w (M.up aₙ) t` of the descending edges,
divided by the product of the weights `w (M.up aᵢ) aᵢ` of the pairs, with the sign `(-1)ⁿ`. -/
noncomputable def pathWeight (s : P) (l : List P) (t : P) : R :=
  (-1) ^ l.length * (List.zipWith w (s :: l.map M.up) (l ++ [t])).prod *
    Ring.inverse (l.map fun a => w (M.up a) a).prod

@[simp] theorem pathWeight_nil (s t : P) : M.pathWeight w s [] t = w s t := by
  simp [pathWeight]

@[simp] theorem pathWeight_cons (s a : P) (l : List P) (t : P) :
    M.pathWeight w s (a :: l) t =
      -(w s a * Ring.inverse (w (M.up a) a) * M.pathWeight w (M.up a) l t) := by
  have h : Ring.inverse (w (M.up a) a * (l.map fun a => w (M.up a) a).prod) =
      Ring.inverse (w (M.up a) a) * Ring.inverse (l.map fun a => w (M.up a) a).prod := by
    rw [Ring.mul_inverse_rev, mul_comm]
  simp only [pathWeight, List.length_cons, List.map_cons, List.cons_append, List.zipWith_cons_cons,
    List.prod_cons, h, pow_succ]
  ring

@[simp] theorem isAlternatingPath_nil {s t : P} : M.IsAlternatingPath w s [] t ↔ w s t ≠ 0 := by
  simp [IsAlternatingPath]

theorem isAlternatingPath_cons {s a : P} {l : List P} {t : P} :
    M.IsAlternatingPath w s (a :: l) t ↔
      a ∈ M.lower ∧ w s a ≠ 0 ∧ a ∉ l ∧ M.IsAlternatingPath w (M.up a) l t := by
  simp only [IsAlternatingPath, List.forall_mem_cons, List.nodup_cons, List.map_cons,
    List.cons_append, List.forall₂_cons]
  tauto

end Paths

/-! ### The contraction of the matched part -/

/-- The same contraction, for differentials that are equal to the given ones. -/
def _root_.TauCeti.LinearSpecialContraction.copy {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {dA dA' : Module.End R A} {dB dB' : Module.End R B}
    (c : TauCeti.LinearSpecialContraction dA dB) (hA : dA = dA') (hB : dB = dB') :
    TauCeti.LinearSpecialContraction dA' dB' where
  incl := c.incl
  proj := c.proj
  homotopy := c.homotopy
  dM_comp_incl := by subst hA hB; exact c.dM_comp_incl
  proj_comp_dM := by subst hA hB; exact c.proj_comp_dM
  proj_comp_incl := c.proj_comp_incl
  dM_comp_homotopy_add_homotopy_comp_dM := by
    subst hA; exact c.dM_comp_homotopy_add_homotopy_comp_dM
  homotopy_comp_incl := c.homotopy_comp_incl
  proj_comp_homotopy := c.proj_comp_homotopy
  homotopy_comp_homotopy := c.homotopy_comp_homotopy

open Classical in
/-- The partner of an upper element; other elements are sent to themselves. -/
noncomputable def down (b : P) : P := if h : b ∈ M.upper then h.choose else b

theorem down_up {a : P} (ha : a ∈ M.lower) : M.down (M.up a) = a := by
  have h : M.up a ∈ M.upper := up_mem_upper ha
  rw [down, dite_eq_left h]
  exact M.up_injective h.choose_spec.1 ha h.choose_spec.2

theorem down_mem_lower {b : P} (hb : b ∈ M.upper) : M.down b ∈ M.lower := by
  obtain ⟨a, ha, rfl⟩ := hb
  rwa [M.down_up ha]

theorem up_down {b : P} (hb : b ∈ M.upper) : M.up (M.down b) = b := by
  obtain ⟨a, ha, rfl⟩ := hb
  rw [M.down_up ha]

open Classical in
/-- The homotopy `h` that sends a lower element `a` to `(weight d (M.up a) a)⁻¹ • M.up a` and all
other elements to zero. -/
noncomputable def matchedHomotopy : Module.End R (P →₀ R) :=
  Finsupp.linearCombination R fun a =>
    if a ∈ M.lower then single (M.up a) (Ring.inverse (weight d (M.up a) a)) else 0

open Classical in
/-- The part of `d` on the matched pairs: `M.up a` is sent to `weight d (M.up a) a • a`, and all
other elements are sent to zero. -/
noncomputable def matchedPart : Module.End R (P →₀ R) :=
  Finsupp.linearCombination R fun b =>
    if b ∈ M.upper then single (M.down b) (weight d b (M.down b)) else 0

theorem matchedHomotopy_of_mem {a : P} (ha : a ∈ M.lower) (r : R) :
    M.matchedHomotopy d (single a r) =
      single (M.up a) (r * Ring.inverse (weight d (M.up a) a)) := by
  rw [matchedHomotopy, linearCombination_single, ite_eq_left ha, smul_single, smul_eq_mul]

theorem matchedHomotopy_of_notMem {a : P} (ha : a ∉ M.lower) (r : R) :
    M.matchedHomotopy d (single a r) = 0 := by
  rw [matchedHomotopy, linearCombination_single, ite_eq_right ha, smul_zero]

theorem matchedPart_up {a : P} (ha : a ∈ M.lower) (r : R) :
    M.matchedPart d (single (M.up a) r) = single a (r * weight d (M.up a) a) := by
  rw [matchedPart, linearCombination_single, ite_eq_left (up_mem_upper ha), M.down_up ha,
    smul_single,
    smul_eq_mul]

theorem matchedPart_of_notMem {b : P} (hb : b ∉ M.upper) (r : R) :
    M.matchedPart d (single b r) = 0 := by
  rw [matchedPart, linearCombination_single, ite_eq_right hb, smul_zero]

theorem notMem_upper_of_mem_lower {a : P} (ha : a ∈ M.lower) : a ∉ M.upper :=
  Set.disjoint_left.mp disjoint_lower_upper ha

theorem notMem_lower_of_mem_upper {a : P} (ha : a ∈ M.upper) : a ∉ M.lower :=
  Set.disjoint_right.mp disjoint_lower_upper ha

variable (R) in
/-- The inclusion of the free module on the critical elements. -/
noncomputable def criticalIncl : (M.critical →₀ R) →ₗ[R] (P →₀ R) :=
  Finsupp.lmapDomain R R Subtype.val

variable (R) in
/-- The projection onto the free module on the critical elements. -/
noncomputable def criticalProj : (P →₀ R) →ₗ[R] (M.critical →₀ R) :=
  Finsupp.lsubtypeDomain M.critical

@[simp] theorem criticalIncl_single (c : M.critical) (r : R) :
    M.criticalIncl R (single c r) = single (c : P) r := by
  rw [criticalIncl, lmapDomain_apply, mapDomain_single]

@[simp] theorem criticalProj_apply (v : P →₀ R) (c : M.critical) :
    M.criticalProj R v c = v c := rfl

theorem criticalProj_single (c : M.critical) (r : R) :
    M.criticalProj R (single (c : P) r) = single c r := by
  classical
  ext c'
  rw [criticalProj_apply, single_apply, single_apply]
  simp only [Subtype.ext_iff]

theorem criticalProj_of_notMem {x : P} (hx : x ∉ M.critical) (r : R) :
    M.criticalProj R (single x r) = 0 := by
  classical
  ext c
  rw [criticalProj_apply, single_apply, ite_eq_right (fun h : x = c => hx (h ▸ c.2)),
    Finsupp.zero_apply]

variable {M d}

theorem notMem_critical_of_mem_lower {a : P} (ha : a ∈ M.lower) : a ∉ M.critical :=
  fun h => h.1 ha

theorem notMem_critical_of_mem_upper {a : P} (ha : a ∈ M.upper) : a ∉ M.critical :=
  fun h => h.2 ha

/-- The contraction of the matched part of `d` onto the free module on the critical elements. -/
noncomputable def matchedContraction (hu : ∀ a ∈ M.lower, IsUnit (weight d (M.up a) a)) :
    TauCeti.LinearSpecialContraction (M.matchedPart d) (0 : Module.End R (M.critical →₀ R)) where
  incl := M.criticalIncl R
  proj := M.criticalProj R
  homotopy := M.matchedHomotopy d
  dM_comp_incl := by
    refine Finsupp.lhom_ext fun c r => ?_
    simp [matchedPart_of_notMem M d c.2.2]
  proj_comp_dM := by
    refine Finsupp.lhom_ext fun x r => ?_
    by_cases hx : x ∈ M.upper
    · obtain ⟨a, ha, rfl⟩ := hx
      simp [matchedPart_up M d ha, criticalProj_of_notMem M (notMem_critical_of_mem_lower ha)]
    · simp [matchedPart_of_notMem M d hx]
  proj_comp_incl := by
    refine Finsupp.lhom_ext fun c r => ?_
    simp [criticalProj_single]
  dM_comp_homotopy_add_homotopy_comp_dM := by
    refine Finsupp.lhom_ext fun x r => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rcases mem_lower_or_upper_or_critical (M := M) x with hx | ⟨a, ha, rfl⟩ | hx
    · rw [matchedHomotopy_of_mem M d hx, matchedPart_up M d hx,
        matchedPart_of_notMem M d (M.notMem_upper_of_mem_lower hx),
        criticalProj_of_notMem M (notMem_critical_of_mem_lower hx), mul_assoc,
        Ring.inverse_mul_cancel _ (hu x hx), mul_one, map_zero, map_zero, add_zero, sub_zero]
    · rw [matchedHomotopy_of_notMem M d (M.up_notMem ha), matchedPart_up M d ha,
        matchedHomotopy_of_mem M d ha,
        criticalProj_of_notMem M (notMem_critical_of_mem_upper (up_mem_upper ha)), mul_assoc,
        Ring.mul_inverse_cancel _ (hu a ha), mul_one, map_zero, map_zero, zero_add, sub_zero]
    · rw [matchedHomotopy_of_notMem M d hx.1, matchedPart_of_notMem M d hx.2, map_zero, map_zero,
        criticalProj_single M ⟨x, hx⟩, criticalIncl_single, add_zero, sub_self]
  homotopy_comp_incl := by
    refine Finsupp.lhom_ext fun c r => ?_
    simp [matchedHomotopy_of_notMem M d c.2.1]
  proj_comp_homotopy := by
    refine Finsupp.lhom_ext fun x r => ?_
    by_cases hx : x ∈ M.lower
    · simp [matchedHomotopy_of_mem M d hx,
        criticalProj_of_notMem M (notMem_critical_of_mem_upper (up_mem_upper hx))]
    · simp [matchedHomotopy_of_notMem M d hx]
  homotopy_comp_homotopy := by
    refine Finsupp.lhom_ext fun x r => ?_
    by_cases hx : x ∈ M.lower
    · simp [matchedHomotopy_of_mem M d hx, matchedHomotopy_of_notMem M d (M.up_notMem hx)]
    · simp [matchedHomotopy_of_notMem M d hx]

/-! ### The Morse differential -/

variable (M d) in
/-- The operator `(1 + δ h)⁻¹ δ` of the perturbation lemma, where `δ` is the unmatched part of `d`
and `h` is the homotopy of the matched part. -/
noncomputable def morseSeries : Module.End R (P →₀ R) :=
  Ring.inverse (1 + (d - M.matchedPart d) * M.matchedHomotopy d) * (d - M.matchedPart d)

variable (M d) in
/-- **The Morse differential** on the free module on the critical elements. Its coefficients are the
sums of the weights of alternating paths (`IsMorse.morseDifferential_apply`). -/
noncomputable def morseDifferential : Module.End R (M.critical →₀ R) :=
  M.criticalProj R ∘ₗ M.morseSeries d ∘ₗ M.criticalIncl R

theorem perturbationSeries_matchedContraction
    (hu : ∀ a ∈ M.lower, IsUnit (weight d (M.up a) a)) :
    (matchedContraction hu).perturbationSeries (d - M.matchedPart d) = M.morseSeries d :=
  TauCeti.LinearSpecialContraction.perturbationSeries_def _ _

theorem perturbedDifferential_matchedContraction
    (hu : ∀ a ∈ M.lower, IsUnit (weight d (M.up a) a)) :
    (matchedContraction hu).perturbedDifferential (d - M.matchedPart d) =
      M.morseDifferential d := by
  rw [TauCeti.LinearSpecialContraction.perturbedDifferential_def, zero_add,
    perturbationSeries_matchedContraction]
  rfl

theorem weight_unmatched_of_notMem {x : P} (hx : x ∉ M.upper) (y : P) :
    weight (d - M.matchedPart d) x y = weight d x y := by
  rw [weight_sub, weight_def (M.matchedPart d), matchedPart_of_notMem M d hx, Finsupp.zero_apply,
    sub_zero]

theorem weight_unmatched_self {a : P} (ha : a ∈ M.lower) :
    weight (d - M.matchedPart d) (M.up a) a = 0 := by
  rw [weight_sub, weight_def (M.matchedPart d), matchedPart_up M d ha, single_eq_same, one_mul,
    sub_self]

theorem weight_unmatched_of_ne {a : P} (ha : a ∈ M.lower) {y : P} (hy : y ≠ a) :
    weight (d - M.matchedPart d) (M.up a) y = weight d (M.up a) y := by
  rw [weight_sub, weight_def (M.matchedPart d), matchedPart_up M d ha, single_eq_of_ne hy,
    sub_zero]

theorem weight_unmatched_up_ne_zero_iff {a : P} (ha : a ∈ M.lower) {y : P} :
    weight (d - M.matchedPart d) (M.up a) y ≠ 0 ↔ y ≠ a ∧ weight d (M.up a) y ≠ 0 := by
  by_cases hy : y = a
  · subst hy
    simp [weight_unmatched_self ha]
  · simp [weight_unmatched_of_ne ha hy, hy]

namespace IsMorse

variable (hM : M.IsMorse d)
include hM

/-- `δ h` is locally nilpotent. -/
theorem exists_pow_apply_eq_zero (v : P →₀ R) :
    ∃ k, (((d - M.matchedPart d) * M.matchedHomotopy d) ^ k) v = 0 := by
  let r : P → P → Prop := fun y x => x ∈ M.lower ∧ (M.WeightedStep d y x ∨ y ∉ M.lower)
  have hmin : ∀ y, y ∉ M.lower → Acc r y := fun y hy => ⟨_, fun z hz => (hy hz.1).elim⟩
  have hr : WellFounded r := by
    refine ⟨fun x => ?_⟩
    induction x using hM.wellFounded.induction with
    | _ x ih =>
      refine ⟨_, fun y hy => ?_⟩
      rcases hy.2 with h | h
      · exact ih y h
      · exact hmin y h
  let _ : LT P := ⟨r⟩
  refine Module.End.exists_pow_apply_eq_zero_of_forall_mem_support_lt _ (id : P → P) hr ?_ v
  intro x y hy
  rw [Finsupp.mem_support_iff] at hy
  rw [mul_apply_eq_comp] at hy
  by_cases hx : x ∈ M.lower
  · rw [matchedHomotopy_of_mem M d hx, AlgebraicMorse.apply_single] at hy
    have h := (weight_unmatched_up_ne_zero_iff hx).mp (right_ne_zero_of_mul hy)
    refine ⟨hx, ?_⟩
    by_cases hy' : y ∈ M.lower
    · exact Or.inl ⟨hy', hx, h⟩
    · exact Or.inr hy'
  · rw [matchedHomotopy_of_notMem M d hx, map_zero] at hy
    exact (hy rfl).elim

theorem isUnit_one_add : IsUnit (1 + (d - M.matchedPart d) * M.matchedHomotopy d) :=
  Module.End.isUnit_one_add_of_forall_exists_pow_apply_eq_zero _ hM.exists_pow_apply_eq_zero

/-- **The contraction onto the Morse complex.** If the matching `M` is Morse for the square-zero
endomorphism `d`, then `(P →₀ R, d)` contracts onto the free module on the critical elements with
the Morse differential. -/
noncomputable def contraction (hd : d ∘ₗ d = 0) :
    TauCeti.LinearSpecialContraction d (M.morseDifferential d) :=
  have h0 : M.matchedPart d ∘ₗ M.matchedPart d = 0 := by
    refine Finsupp.lhom_ext fun x r => ?_
    by_cases hx : x ∈ M.upper
    · obtain ⟨a, ha, rfl⟩ := hx
      simp [matchedPart_up M d ha, matchedPart_of_notMem M d (M.notMem_upper_of_mem_lower ha)]
    · simp [matchedPart_of_notMem M d hx]
  have h1 : M.matchedPart d + (d - M.matchedPart d) = d := by abel
  have h2 : (M.matchedPart d + (d - M.matchedPart d)) ∘ₗ
      (M.matchedPart d + (d - M.matchedPart d)) = M.matchedPart d ∘ₗ M.matchedPart d := by
    rw [h1, h0, hd]
  ((matchedContraction hM.isUnit).perturb _ h2 hM.isUnit_one_add).copy h1
    (perturbedDifferential_matchedContraction hM.isUnit)

theorem contraction_incl (hd : d ∘ₗ d = 0) : (hM.contraction hd).incl =
    M.criticalIncl R - M.matchedHomotopy d ∘ₗ M.morseSeries d ∘ₗ M.criticalIncl R := by
  rw [← perturbationSeries_matchedContraction hM.isUnit]
  exact TauCeti.LinearSpecialContraction.perturb_incl ..

theorem contraction_proj (hd : d ∘ₗ d = 0) : (hM.contraction hd).proj =
    M.criticalProj R - M.criticalProj R ∘ₗ M.morseSeries d ∘ₗ M.matchedHomotopy d := by
  rw [← perturbationSeries_matchedContraction hM.isUnit]
  exact TauCeti.LinearSpecialContraction.perturb_proj ..

theorem contraction_homotopy (hd : d ∘ₗ d = 0) : (hM.contraction hd).homotopy =
    M.matchedHomotopy d - M.matchedHomotopy d ∘ₗ M.morseSeries d ∘ₗ M.matchedHomotopy d := by
  rw [← perturbationSeries_matchedContraction hM.isUnit]
  exact TauCeti.LinearSpecialContraction.perturb_homotopy ..

theorem morseDifferential_comp_self (hd : d ∘ₗ d = 0) :
    M.morseDifferential d ∘ₗ M.morseDifferential d = 0 :=
  (hM.contraction hd).dN_comp_dN_eq_zero hd

/-- The fixed-point equation `X = δ - X h δ`. -/
theorem morseSeries_apply (v : P →₀ R) : M.morseSeries d v =
    (d - M.matchedPart d) v - M.morseSeries d (M.matchedHomotopy d ((d - M.matchedPart d) v)) := by
  have h := LinearMap.congr_fun ((matchedContraction
    hM.isUnit).perturbationSeries_comp_homotopy_comp (d - M.matchedPart d) hM.isUnit_one_add) v
  rw [perturbationSeries_matchedContraction] at h
  refine eq_sub_of_add_eq' ?_
  exact eq_sub_iff_add_eq.mp h

end IsMorse

/-! ### Path sums -/

variable (M d) in
/-- Alternating paths for the unmatched part of `d`: after an upper element `M.up a`, the path does
not return to `a`. -/
private def AuxPath : P → List P → P → Prop
  | x, [], y => weight (d - M.matchedPart d) x y ≠ 0
  | x, a :: l, y => a ∈ M.lower ∧ weight (d - M.matchedPart d) x a ≠ 0 ∧ AuxPath (M.up a) l y

variable (M d) in
private noncomputable def auxWeight : P → List P → P → R
  | x, [], y => weight (d - M.matchedPart d) x y
  | x, a :: l, y => -(weight (d - M.matchedPart d) x a *
      Ring.inverse (weight d (M.up a) a) * auxWeight (M.up a) l y)

private theorem transGen_of_auxPath : ∀ {a : P} (_ : a ∈ M.lower) {l : List P} {t : P},
    AuxPath M d (M.up a) l t → ∀ b ∈ l, TransGen (M.WeightedStep d) b a
  | _, _, [], _, _, _, hb => by simp at hb
  | a, ha, a' :: l, t, h, b, hb => by
    have hs : M.WeightedStep d a' a := ⟨h.1, ha, (weight_unmatched_up_ne_zero_iff ha).mp h.2.1⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact .single hs
    · exact (transGen_of_auxPath h.1 h.2.2 b hb).tail hs

namespace IsMorse

variable (hM : M.IsMorse d)
include hM

theorem not_transGen_self (a : P) : ¬ TransGen (M.WeightedStep d) a a :=
  hM.wellFounded.transGen.irrefl.irrefl a

private theorem auxPath_up_iff : ∀ {a : P} (_ : a ∈ M.lower) {l : List P} {t : P}
    (_ : t ∈ M.critical), AuxPath M d (M.up a) l t ↔
      M.IsAlternatingPath (weight d) (M.up a) l t ∧ a ∉ l
  | a, ha, [], t, ht => by
    have hta : t ≠ a := fun h => ht.1 (h ▸ ha)
    simp [AuxPath, weight_unmatched_up_ne_zero_iff ha, hta]
  | a, ha, a' :: l, t, ht => by
    rw [isAlternatingPath_cons]
    constructor
    · intro h
      have h' := (weight_unmatched_up_ne_zero_iff ha).mp h.2.1
      have h2 := (auxPath_up_iff h.1 ht).mp h.2.2
      exact ⟨⟨h.1, h'.2, h2.2, h2.1⟩,
        fun hmem => hM.not_transGen_self a (transGen_of_auxPath ha h a hmem)⟩
    · rintro ⟨h, hn⟩
      rw [List.mem_cons, not_or] at hn
      exact ⟨h.1, (weight_unmatched_up_ne_zero_iff ha).mpr ⟨Ne.symm hn.1, h.2.1⟩,
        (auxPath_up_iff h.1 ht).mpr ⟨h.2.2.2, h.2.2.1⟩⟩

private theorem auxPath_iff {s t : P} (hs : s ∈ M.critical) (ht : t ∈ M.critical) {l : List P} :
    AuxPath M d s l t ↔ M.IsAlternatingPath (weight d) s l t := by
  cases l with
  | nil => simp [AuxPath, weight_unmatched_of_notMem hs.2]
  | cons a l =>
    rw [isAlternatingPath_cons, AuxPath, weight_unmatched_of_notMem hs.2]
    refine and_congr_right fun ha => and_congr_right fun _ => ?_
    rw [hM.auxPath_up_iff ha ht, and_comm]

omit hM in
private theorem auxWeight_up_eq {a : P} (ha : a ∈ M.lower) {l : List P} {t : P}
    (ht : t ∈ M.critical) (h : AuxPath M d (M.up a) l t) :
    auxWeight M d (M.up a) l t = M.pathWeight (weight d) (M.up a) l t := by
  induction l generalizing a with
  | nil =>
    have hta : t ≠ a := fun h => ht.1 (h ▸ ha)
    rw [auxWeight, pathWeight_nil, weight_unmatched_of_ne ha hta]
  | cons a' l ih =>
    rw [auxWeight, pathWeight_cons, ih h.1 h.2.2,
      weight_unmatched_of_ne ha ((weight_unmatched_up_ne_zero_iff ha).mp h.2.1).1]

omit hM in
private theorem auxWeight_eq {s t : P} (hs : s ∈ M.critical) (ht : t ∈ M.critical) {l : List P}
    (h : AuxPath M d s l t) : auxWeight M d s l t = M.pathWeight (weight d) s l t := by
  cases l with
  | nil => rw [auxWeight, pathWeight_nil, weight_unmatched_of_notMem hs.2]
  | cons a l =>
    rw [auxWeight, pathWeight_cons, auxWeight_up_eq h.1 ht h.2.2,
      weight_unmatched_of_notMem hs.2]

variable (M d) in
/-- The set of paths from `x` is finite, and the operator of the perturbation lemma is the sum over
them. -/
private def HasPathSum (x : P) : Prop := ∃ F : Finset (List P × P),
  (∀ l y, (l, y) ∈ F ↔ AuxPath M d x l y) ∧
    M.morseSeries d (single x 1) = ∑ p ∈ F, single p.2 (auxWeight M d x p.1 p.2)

private theorem hasPathSum_of_step {x : P}
    (ih : ∀ a ∈ M.lower, weight (d - M.matchedPart d) x a ≠ 0 → HasPathSum M d (M.up a)) :
    HasPathSum M d x := by
  classical
  set δ := d - M.matchedPart d with hδ
  set A := (δ (single x 1)).support with hA
  have hmem : ∀ y, y ∈ A ↔ weight δ x y ≠ 0 := fun y => Finsupp.mem_support_iff
  choose! G hG hsum using ih
  set B := A.filter (· ∈ M.lower) with hB
  have hBmem : ∀ a, a ∈ B ↔ a ∈ M.lower ∧ weight δ x a ≠ 0 := fun a => by
    rw [hB, Finset.mem_filter, hmem, and_comm]
  let F₁ : Finset (List P × P) := A.image fun y => ([], y)
  let F₂ : Finset (List P × P) := B.biUnion fun a => (G a).image fun p => (a :: p.1, p.2)
  refine ⟨F₁ ∪ F₂, ?_, ?_⟩
  · intro l y
    rw [Finset.mem_union]
    cases l with
    | nil => simp [F₁, F₂, AuxPath, hmem, hδ]
    | cons a l =>
      have h1 : (a :: l, y) ∉ F₁ := by simp [F₁]
      rw [or_iff_right h1, Finset.mem_biUnion]
      constructor
      · rintro ⟨a', ha', h⟩
        obtain ⟨⟨l', y'⟩, hp, he⟩ := Finset.mem_image.mp h
        simp only [Prod.mk.injEq, List.cons.injEq] at he
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
        have ha := (hBmem a').mp ha'
        exact ⟨ha.1, ha.2, (hG a' ha.1 ha.2 _ _).mp hp⟩
      · intro h
        exact ⟨a, (hBmem a).mpr ⟨h.1, h.2.1⟩,
          Finset.mem_image.mpr ⟨(l, y), (hG a h.1 h.2.1 _ _).mpr h.2.2, rfl⟩⟩
  · have hdisj : Disjoint F₁ F₂ := by
      rw [Finset.disjoint_left]
      rintro ⟨l, y⟩ h1 h2
      obtain ⟨y', -, he⟩ := Finset.mem_image.mp h1
      obtain ⟨a, -, h⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨p, -, hp⟩ := Finset.mem_image.mp h
      simp only [Prod.mk.injEq] at he hp
      exact List.cons_ne_nil _ _ (hp.1.trans he.1.symm)
    rw [Finset.sum_union hdisj, Finset.sum_image (by simp), Finset.sum_biUnion ?_,
      hM.morseSeries_apply, ← hδ]
    · have e1 : δ (single x 1) = ∑ y ∈ A, single y (weight δ x y) := (Finsupp.sum_single _).symm
      have e2 : ∀ y ∈ A, M.morseSeries d (M.matchedHomotopy d (single y (weight δ x y))) =
          if y ∈ M.lower then (weight δ x y * Ring.inverse (weight d (M.up y) y)) •
            M.morseSeries d (single (M.up y) 1) else 0 := by
        intro y _
        split_ifs with hy
        · rw [matchedHomotopy_of_mem M d hy, ← smul_single_one, map_smul]
        · rw [matchedHomotopy_of_notMem M d hy, map_zero]
      conv_lhs => rw [e1, map_sum, map_sum, Finset.sum_congr rfl e2, ← Finset.sum_filter, ← hB]
      rw [sub_eq_add_neg]
      congr 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha := (hBmem a).mp ha
      rw [Finset.sum_image fun p _ q _ h => by
          simp only [Prod.mk.injEq, List.cons.injEq, true_and] at h
          exact Prod.ext h.1 h.2,
        hsum a ha.1 ha.2, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [smul_single, smul_eq_mul, ← single_neg, auxWeight]
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      rintro q h1 h2
      obtain ⟨p, -, hp⟩ := Finset.mem_image.mp h1
      obtain ⟨p', -, hp'⟩ := Finset.mem_image.mp h2
      have := congrArg Prod.fst (hp.trans hp'.symm)
      exact hab (List.cons.inj this).1

private theorem hasPathSum (x : P) : HasPathSum M d x := by
  have key : ∀ a, a ∈ M.lower → HasPathSum M d (M.up a) := by
    intro a
    induction a using hM.wellFounded.induction with
    | _ a ih =>
      exact fun ha => hM.hasPathSum_of_step fun a' ha' h =>
        ih a' ⟨ha', ha, (weight_unmatched_up_ne_zero_iff ha).mp h⟩ ha'
  exact hM.hasPathSum_of_step fun a ha _ => key a ha

/-- From a critical element there are only finitely many alternating paths to critical elements. -/
theorem finite_isAlternatingPath_critical {s : P} (hs : s ∈ M.critical) :
    {p : List P × P | p.2 ∈ M.critical ∧ M.IsAlternatingPath (weight d) s p.1 p.2}.Finite := by
  obtain ⟨F, hF, -⟩ := hM.hasPathSum s
  refine F.finite_toSet.subset ?_
  rintro ⟨l, t⟩ ⟨ht, h⟩
  exact (hF l t).mpr ((hM.auxPath_iff hs ht).mpr h)

/-- There are only finitely many alternating paths between two critical elements. -/
theorem finite_isAlternatingPath {s t : P} (hs : s ∈ M.critical) (ht : t ∈ M.critical) :
    {l | M.IsAlternatingPath (weight d) s l t}.Finite :=
  ((hM.finite_isAlternatingPath_critical hs).image Prod.fst).subset fun l hl =>
    ⟨(l, t), ⟨ht, hl⟩, rfl⟩

/-- **The Morse differential as a sum over alternating paths.** The coefficient of `t` in the Morse
differential of the critical element `s` is the sum of the weights of all alternating paths from `s`
to `t`. -/
theorem morseDifferential_apply (s t : M.critical) :
    weight (M.morseDifferential d) s t =
      ∑ᶠ l ∈ {l | M.IsAlternatingPath (weight d) (s : P) l t}, M.pathWeight (weight d) s l t := by
  classical
  obtain ⟨F, hF, hsum⟩ := hM.hasPathSum (s : P)
  have h1 : weight (M.morseDifferential d) s t = M.morseSeries d (single (s : P) 1) t := by
    rw [weight, morseDifferential, LinearMap.comp_apply, LinearMap.comp_apply, criticalIncl_single,
      criticalProj_apply]
  have h2 : {l | M.IsAlternatingPath (weight d) (s : P) l t} =
      ((F.filter fun p => p.2 = (t : P)).image Prod.fst : Finset (List P)) := by
    ext l
    simp [hF, hM.auxPath_iff s.2 t.2]
  rw [h1, hsum, Finsupp.finsetSum_apply, h2, finsum_mem_coe_finset, Finset.sum_image,
    Finset.sum_filter]
  · refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨l, y⟩ := p
    rw [single_apply]
    split_ifs with h
    · obtain rfl : y = t := h
      exact auxWeight_eq s.2 t.2 ((hF _ _).mp hp)
    · rfl
  · rintro p hp q hq h
    rw [Finset.mem_coe, Finset.mem_filter] at hp hq
    exact Prod.ext h (hp.2.trans hq.2.symm)

/-- **The Morse differential as a sum over alternating paths**, for all targets together: the
critical element `s` is sent to the sum of `pathWeight • t` over all alternating paths that lead
from `s` to a critical element `t`. -/
theorem morseDifferential_single (s : M.critical) :
    M.morseDifferential d (single s 1) =
      ∑ᶠ p ∈ {p : List P × M.critical | M.IsAlternatingPath (weight d) (s : P) p.1 p.2},
        single p.2 (M.pathWeight (weight d) s p.1 p.2) := by
  classical
  have hfin :
      {p : List P × M.critical | M.IsAlternatingPath (weight d) (s : P) p.1 p.2}.Finite := by
    refine Set.Finite.of_finite_image (f := fun p => (p.1, (p.2 : P)))
      ((hM.finite_isAlternatingPath_critical s.2).subset ?_) ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨p.2.2, hp⟩
    · rintro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Subtype.ext h.2)
  ext t
  rw [← weight_def, hM.morseDifferential_apply, finsum_mem_eq_finite_toFinset_sum _ hfin,
    Finsupp.finsetSum_apply,
    finsum_mem_eq_finite_toFinset_sum _ (hM.finite_isAlternatingPath s.2 t.2)]
  simp only [single_apply]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun l _ => (l, t)) ?_ ?_ ?_ ?_
  · intro l hl
    simpa using hl
  · intro l _ l' _ h
    exact congrArg Prod.fst h
  · rintro ⟨l, t'⟩ h
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h
    obtain ⟨h, rfl⟩ := h
    exact ⟨l, by simpa using h, rfl⟩
  · intro l _
    rfl

/-- If there is no alternating path from `s` to `t` other than the edge itself, then the coefficient
of `t` in the Morse differential of `s` is the coefficient of `t` in `d s`. -/
theorem morseDifferential_apply_of_forall_eq_nil (s t : M.critical)
    (h : ∀ l, M.IsAlternatingPath (weight d) (s : P) l t → l = []) :
    weight (M.morseDifferential d) s t = weight d (s : P) t := by
  rw [hM.morseDifferential_apply]
  by_cases h0 : weight d (s : P) t = 0
  · rw [h0]
    refine finsum_mem_eq_zero_of_forall_eq_zero fun l hl => ?_
    obtain rfl := h l hl
    rw [pathWeight_nil, h0]
  · have : {l | M.IsAlternatingPath (weight d) (s : P) l t} = {[]} := by
      ext l
      exact ⟨h l, fun hl => by rw [hl]; exact (isAlternatingPath_nil M _).mpr h0⟩
    rw [this, finsum_mem_singleton, pathWeight_nil]

/-! ### Computing the Morse differential by a projection -/

variable (hd : d ∘ₗ d = 0)

/-- The homotopy of the contraction takes values in the span of the upper elements. -/
theorem homotopy_eq (v : P →₀ R) : ∃ w, (hM.contraction hd).homotopy v = M.matchedHomotopy d w :=
  ⟨v - M.morseSeries d (M.matchedHomotopy d v), by
    rw [contraction_homotopy, map_sub]
    rfl⟩

omit hM in
/-- A linear map that vanishes on the upper elements vanishes on the image of the homotopy. -/
theorem _root_.TopComb.PosetMatching.comp_matchedHomotopy {A : Type*} [AddCommGroup A] [Module R A]
    {f : (P →₀ R) →ₗ[R] A} (hf : ∀ a ∈ M.lower, f (single (M.up a) 1) = 0) :
    f ∘ₗ M.matchedHomotopy d = 0 := by
  refine Finsupp.lhom_ext fun x r => ?_
  by_cases hx : x ∈ M.lower
  · rw [LinearMap.comp_apply, matchedHomotopy_of_mem M d hx, ← smul_single_one, map_smul, hf x hx,
      smul_zero, LinearMap.zero_apply]
  · rw [LinearMap.comp_apply, matchedHomotopy_of_notMem M d hx, map_zero, LinearMap.zero_apply]

/-- The projection of the contraction is the only linear map `π` onto the free module on the
critical elements that is the identity on them and vanishes on all `M.up a` and `d (M.up a)`. -/
theorem eq_contraction_proj {π : (P →₀ R) →ₗ[R] (M.critical →₀ R)}
    (hc : ∀ c : M.critical, π (single (c : P) 1) = single c 1)
    (hup : ∀ a ∈ M.lower, π (single (M.up a) 1) = 0)
    (hdup : ∀ a ∈ M.lower, π (d (single (M.up a) 1)) = 0) : π = (hM.contraction hd).proj := by
  have h1 : π ∘ₗ M.matchedHomotopy d = 0 := comp_matchedHomotopy hup
  have h2 : (π ∘ₗ d) ∘ₗ M.matchedHomotopy d = 0 := comp_matchedHomotopy hdup
  have h3 : π ∘ₗ M.criticalIncl R = LinearMap.id := by
    refine Finsupp.lhom_ext fun c r => ?_
    rw [LinearMap.comp_apply, criticalIncl_single, ← smul_single_one, map_smul, hc,
      smul_single_one, LinearMap.id_apply]
  have h4 : ∀ v, π ((hM.contraction hd).homotopy v) = 0 := fun v => by
    obtain ⟨w, hw⟩ := hM.homotopy_eq hd v
    rw [hw]
    exact LinearMap.congr_fun h1 w
  have h5 : ∀ v, π (d ((hM.contraction hd).homotopy v)) = 0 := fun v => by
    obtain ⟨w, hw⟩ := hM.homotopy_eq hd v
    rw [hw]
    exact LinearMap.congr_fun h2 w
  have h6 : ∀ w, π ((hM.contraction hd).incl w) = w := fun w => by
    rw [contraction_incl, LinearMap.sub_apply, map_sub]
    have e1 := LinearMap.congr_fun h3 w
    have e2 := LinearMap.congr_fun h1 (M.morseSeries d (M.criticalIncl R w))
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.zero_apply] at e1 e2 ⊢
    rw [e1, e2, sub_zero]
  ext1 x
  ext1
  have h := (hM.contraction hd).incl_proj_apply (single x 1)
  have h' := congrArg π h
  rw [h6, map_sub, map_sub, h4, h5, sub_zero, sub_zero] at h'
  exact h'.symm

/-- The Morse differential is `π d` on the critical elements, for the projection `π` of the
contraction. -/
theorem morseDifferential_eq_proj_comp :
    M.morseDifferential d = (hM.contraction hd).proj ∘ₗ d ∘ₗ M.criticalIncl R := by
  have h : (hM.contraction hd).proj ∘ₗ M.criticalIncl R = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    have h1 : M.matchedHomotopy d (M.criticalIncl R v) = 0 :=
      (matchedContraction hM.isUnit).homotopy_incl_apply v
    have h2 : M.criticalProj R (M.criticalIncl R v) = v :=
      (matchedContraction hM.isUnit).proj_incl_apply v
    rw [contraction_proj, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, h1, h2, map_zero, map_zero, sub_zero, LinearMap.id_apply]
  rw [TauCeti.LinearContraction.proj_comp_dM_assoc, h, LinearMap.comp_id]

/-- **Computing the Morse differential.** If `π` is the identity on the critical elements and
vanishes on all `M.up a` and `d (M.up a)`, then the Morse differential of a critical element `s` is
`π (d s)`. The conditions determine `π` recursively along the steps. -/
theorem morseDifferential_eq_of_proj (hd : d ∘ₗ d = 0) {π : (P →₀ R) →ₗ[R] (M.critical →₀ R)}
    (hc : ∀ c : M.critical, π (single (c : P) 1) = single c 1)
    (hup : ∀ a ∈ M.lower, π (single (M.up a) 1) = 0)
    (hdup : ∀ a ∈ M.lower, π (d (single (M.up a) 1)) = 0) (s : M.critical) :
    M.morseDifferential d (single s 1) = π (d (single (s : P) 1)) := by
  rw [hM.morseDifferential_eq_proj_comp hd, hM.eq_contraction_proj hd hc hup hdup]
  simp

end IsMorse

end PosetMatching

end TopComb
