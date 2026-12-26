module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import TopComb.Arrangement.Salvetti.Sphere
public import TopComb.Arrangement.Zaslavsky.IntersectionPoset
public import TopComb.CohenMacaulay.SemimodularLattice
public import TopComb.Examples.SubspaceArrangement

/-!
# The intersection lattice of a central hyperplane arrangement

Let `A i`, for `i` in a finite set, be linear hyperplanes in a finite-dimensional vector space `V`
over a field. The intersection lattice consists of the intersections of the subspaces `A i`, ordered
by reversed inclusion.

## Main results

* `IntersectionLattice.covBy_sup_atom`: if the hyperplane `A i` does not contain the element `x`,
  then the intersection of `x` and `A i` covers `x`.
* `isAtomistic_intersectionLattice`, `isUpperModularLattice_intersectionLattice`: **the intersection
  lattice of a central hyperplane arrangement is a geometric lattice.**
* `height_intersectionLattice`: the height of an element is its codimension.
* `centralLatticeOrderIso`: the intersection lattice of the kernels of linear forms is the
  intersection poset of the forms as an affine arrangement.
* `AffineArrangement.coeff_charPoly_centralForms`: the coefficient of `t ^ (dim V - i)` in the
  characteristic polynomial, multiplied by `(-1) ^ i`, is the sum of the numbers `|μ(⊥, x)|` over
  the elements `x` of height `i`.
* `mu_eq_mu_of_orderEmbedding`: the Möbius function of an interval depends only on the interval.

## References

* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  Z. Wahrscheinlichkeitstheorie 2 (1964), 340–368.
* P. Orlik, H. Terao, *Arrangements of Hyperplanes*, Springer, 1992.
-/

@[expose] public section

open Module IncidenceAlgebra

namespace TopComb

/-- **The Möbius function of an interval depends only on the interval**: an order embedding whose
image contains the interval from `f a` to `f b` preserves `μ`. -/
theorem mu_eq_mu_of_orderEmbedding {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [LocallyFiniteOrder P] [LocallyFiniteOrder Q] [DecidableEq P] [DecidableEq Q] (f : P ↪o Q)
    {a b : P} (h : Set.Icc (f a) (f b) ⊆ Set.range f) : mu ℤ (f a) (f b) = mu ℤ a b := by
  induction hn : (Finset.Icc a b).card using Nat.strong_induction_on generalizing b with
  | _ n ih =>
  subst hn
  by_cases hab : a ≤ b
  · rcases eq_or_ne a b with rfl | hne
    · rw [mu_self, mu_self]
    rw [mu_eq_neg_sum_Ico_of_ne (f.injective.ne hne), mu_eq_neg_sum_Ico_of_ne hne]
    congr 1
    symm
    refine Finset.sum_bij (fun c _ => f c) (fun c hc => ?_) (fun c _ d _ => fun h => f.injective h)
      (fun q hq => ?_) fun c hc => ?_
    · rw [Finset.mem_Ico] at hc ⊢
      exact ⟨f.le_iff_le.2 hc.1, f.lt_iff_lt.2 hc.2⟩
    · rw [Finset.mem_Ico] at hq
      obtain ⟨c, rfl⟩ := h ⟨hq.1, hq.2.le⟩
      exact ⟨c, Finset.mem_Ico.2 ⟨f.le_iff_le.1 hq.1, f.lt_iff_lt.1 hq.2⟩, rfl⟩
    · rw [Finset.mem_Ico] at hc
      refine (ih _ (Finset.card_lt_card ?_) (fun q hq => h ⟨hq.1, hq.2.trans
        (f.le_iff_le.2 hc.2.le)⟩) rfl).symm
      exact Finset.Icc_ssubset_Icc_right hab le_rfl hc.2
  · rw [apply_eq_zero_of_not_le hab, apply_eq_zero_of_not_le fun h => hab (f.le_iff_le.1 h)]

section Lattice

variable {ι k V : Type*} [Field k] [AddCommGroup V] [Module k V] {A : ι → Submodule k V}

namespace IntersectionLattice

theorem mem_intersections_apply (i : ι) : A i ∈ intersections A :=
  ⟨{i}, by simp⟩

theorem inf_mem_intersections (x : IntersectionLattice A) (i : ι) :
    x.toSubmodule ⊓ A i ∈ intersections A := by
  have h := (OrderDual.ofDual (x ⊔ mk (A i) (mem_intersections_apply i))).2
  rwa [show (OrderDual.ofDual (x ⊔ mk (A i) (mem_intersections_apply i))).1 =
    x.toSubmodule ⊓ A i from toSubmodule_sup _ _] at h

/-- The element of the intersection lattice that is given by the member `A i`. -/
def atom (A : ι → Submodule k V) (i : ι) : IntersectionLattice A :=
  mk (A i) (mem_intersections_apply i)

@[simp] theorem toSubmodule_atom (i : ι) : (atom A i).toSubmodule = A i := rfl

/-- An element is below another one if and only if the hyperplanes that contain it contain the
other one. -/
theorem le_iff_forall_atom {x y : IntersectionLattice A} :
    x ≤ y ↔ ∀ i, atom A i ≤ x → atom A i ≤ y := by
  refine ⟨fun h i hi => hi.trans h, fun h => ?_⟩
  obtain ⟨I, hI⟩ := (OrderDual.ofDual x).2
  rw [le_iff, show x.toSubmodule = ⨅ i ∈ I, A i from hI.symm]
  refine le_iInf₂ fun i hi => h i (le_iff.2 ?_)
  rw [show x.toSubmodule = ⨅ i ∈ I, A i from hI.symm]
  exact iInf₂_le i hi

/-- **A hyperplane that does not contain an element of the intersection lattice meets it in an
element that covers it.** -/
theorem covBy_sup_atom {i : ι} (hA : IsCoatom (A i)) {x : IntersectionLattice A}
    (h : ¬atom A i ≤ x) : x ⋖ x ⊔ atom A i := by
  have h1 : A i ⊔ x.toSubmodule = ⊤ :=
    (hA.le_iff.1 le_sup_left).resolve_right fun h2 => h (le_iff.2 (le_sup_right.trans h2.le))
  have h2 : A i ⊓ x.toSubmodule ⋖ x.toSubmodule :=
    inf_covBy_of_covBy_sup_left (h1 ▸ hA.covBy_top)
  refine ⟨lt_of_le_of_ne le_sup_left fun h3 => h (h3 ▸ le_sup_right), fun y hxy hy => ?_⟩
  have h3 : (x ⊔ atom A i).toSubmodule = A i ⊓ x.toSubmodule := by
    rw [toSubmodule_sup, toSubmodule_atom, inf_comm]
  have h4 : y.toSubmodule < x.toSubmodule := lt_iff_le_not_ge.2
    ⟨le_iff.1 hxy.le, fun h => hxy.not_ge (le_iff.2 h)⟩
  have h5 : A i ⊓ x.toSubmodule < y.toSubmodule := lt_iff_le_not_ge.2
    ⟨h3 ▸ le_iff.1 hy.le, fun h => hy.not_ge (le_iff.2 (h3 ▸ h))⟩
  exact h2.2 h5 h4

/-- The members of a hyperplane arrangement are atoms of the intersection lattice. -/
theorem isAtom_atom {i : ι} (hA : IsCoatom (A i)) : IsAtom (atom A i) := by
  have h : ¬atom A i ≤ ⊥ := fun h => hA.1 (top_le_iff.1 (by
    rw [← toSubmodule_bot (A := A), ← toSubmodule_atom (A := A) i]
    exact le_iff.1 h))
  simpa using covBy_sup_atom hA h

end IntersectionLattice

open IntersectionLattice

/-- Every element of the intersection lattice of a hyperplane arrangement is a join of atoms. -/
theorem isAtomistic_intersectionLattice (hA : ∀ i, IsCoatom (A i)) :
    IsAtomistic (IntersectionLattice A) where
  isLUB_atoms x := by
    refine ⟨{a | IsAtom a ∧ a ≤ x}, ⟨fun a ha => ha.2, fun y hy => ?_⟩, fun a ha => ha.1⟩
    exact le_iff_forall_atom.2 fun i hi => hy ⟨isAtom_atom (hA i), hi⟩

/-- The intersection lattice of a hyperplane arrangement is semimodular. -/
theorem isUpperModularLattice_intersectionLattice (hA : ∀ i, IsCoatom (A i)) :
    IsUpperModularLattice (IntersectionLattice A) where
  covBy_sup_of_inf_covBy {x y} h := by
    obtain ⟨i, hi, hi'⟩ : ∃ i, atom A i ≤ x ∧ ¬atom A i ≤ x ⊓ y := by
      by_contra! h1
      exact h.lt.not_ge (le_iff_forall_atom.2 h1)
    have hy : ¬atom A i ≤ y := fun h1 => hi' (le_inf hi h1)
    have hx : x ⊓ y ⊔ atom A i = x :=
      (h.eq_or_eq le_sup_left (sup_le inf_le_left hi)).resolve_left fun h1 =>
        hi' (h1 ▸ le_sup_right)
    have h2 : x ⊔ y = y ⊔ atom A i := by
      conv_lhs => rw [← hx]
      rw [sup_right_comm, sup_eq_right.2 (inf_le_right : x ⊓ y ≤ y)]
    rw [h2]
    exact covBy_sup_atom (hA i) hy

variable [FiniteDimensional k V]

/-- Along a covering relation the dimension decreases by one. -/
theorem finrank_sup_atom {i : ι} (hA : IsCoatom (A i)) {x : IntersectionLattice A}
    (h : ¬atom A i ≤ x) :
    finrank k (x ⊔ atom A i).toSubmodule + 1 = finrank k x.toSubmodule := by
  have h1 : A i ⊔ x.toSubmodule = ⊤ :=
    (hA.le_iff.1 le_sup_left).resolve_right fun h2 => h (le_iff.2 (le_sup_right.trans h2.le))
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (A i) x.toSubmodule
  have h3 : finrank k (A i) + 1 = finrank k V := by
    obtain ⟨v, hv⟩ : ∃ v, v ∉ A i := by
      by_contra! h
      exact hA.1 (eq_top_iff.2 fun v _ => h v)
    obtain ⟨f, hf, hfv⟩ := Submodule.exists_le_ker_of_notMem hv
    have h4 : LinearMap.ker f = A i :=
      (hA.le_iff.1 hfv).resolve_left fun h5 => hf (LinearMap.mem_ker.1 (h5 ▸ Submodule.mem_top))
    rw [← h4]
    exact Module.Dual.finrank_ker_add_one_of_ne_zero fun h5 => hf (by rw [h5]; rfl)
  rw [h1, finrank_top] at h2
  rw [toSubmodule_sup, toSubmodule_atom, inf_comm]
  omega

/-- **The height of an element of the intersection lattice** of a central hyperplane arrangement is
the codimension of the subspace. -/
theorem height_intersectionLattice (hA : ∀ i, IsCoatom (A i))
    (x : IntersectionLattice A) : Order.height x = finrank k (V ⧸ x.toSubmodule) := by
  have hq : ∀ y : IntersectionLattice A,
      finrank k (V ⧸ y.toSubmodule) + finrank k y.toSubmodule = finrank k V := fun y =>
    y.toSubmodule.finrank_quotient_add_finrank
  have hmono : StrictMono fun y : IntersectionLattice A => finrank k (V ⧸ y.toSubmodule) := by
    intro y z hyz
    have h1 : finrank k z.toSubmodule < finrank k y.toSubmodule :=
      Submodule.finrank_lt_finrank_of_lt (lt_iff_le_not_ge.2
        ⟨le_iff.1 hyz.le, fun h => hyz.not_ge (le_iff.2 h)⟩)
    have h2 := hq y
    have h3 := hq z
    change finrank k (V ⧸ y.toSubmodule) < finrank k (V ⧸ z.toSubmodule)
    omega
  refine le_antisymm ?_ ?_
  · exact (Order.height_le_height_apply_of_strictMono _ hmono x).trans (by simp)
  · induction x using WellFoundedLT.induction with
    | _ x ih =>
    by_cases hx : ∀ i, ¬atom A i ≤ x
    · have h1 : x = ⊥ := le_bot_iff.1 (le_iff_forall_atom.2 fun i hi => absurd hi (hx i))
      have h2 : finrank k (V ⧸ x.toSubmodule) = 0 := by
        have h3 := hq x
        rw [h1, toSubmodule_bot, finrank_top] at h3
        rw [h1, toSubmodule_bot]
        omega
      rw [h2]
      simp
    · -- A maximal element strictly below `x`.
      have hx0 : (⊥ : IntersectionLattice A) < x := by
        push Not at hx
        obtain ⟨i, hi⟩ := hx
        exact (isAtom_atom (hA i)).bot_lt.trans_le hi
      obtain ⟨y, -, hy⟩ := exists_le_covBy_of_lt hx0
      obtain ⟨i, hi, hi'⟩ : ∃ i, atom A i ≤ x ∧ ¬atom A i ≤ y := by
        by_contra! h1
        exact hy.lt.not_ge (le_iff_forall_atom.2 h1)
      have h1 : y ⊔ atom A i = x := (hy.eq_or_eq le_sup_left (sup_le hy.le hi)).resolve_left
        fun h1 => hi' (h1 ▸ le_sup_right)
      have h2 := finrank_sup_atom (hA i) hi'
      rw [h1] at h2
      have h3 := hq x
      have h4 := hq y
      have h5 : finrank k (V ⧸ x.toSubmodule) = finrank k (V ⧸ y.toSubmodule) + 1 := by omega
      rw [h5]
      push_cast
      exact (add_le_add_left (ih y hy.lt) 1).trans (Order.height_add_one_le hy.lt)

end Lattice

/-! ### The characteristic polynomial -/

namespace AffineArrangement

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V] (l : ι → V →ₗ[K] K)

theorem mem_flat_centralForms {s : Finset ι} {x : V} :
    x ∈ flat (centralForms l) ⊤ s ↔ ∀ i ∈ s, l i x = 0 := by
  rw [mem_flat]
  exact and_iff_right (AffineSubspace.mem_top K V x)

/-- **The intersection lattice of the kernels of linear forms** is the intersection poset of these
forms as an affine arrangement. -/
noncomputable def centralLatticeOrderIso [Finite ι] :
    IntersectionLattice (fun i => LinearMap.ker (l i)) ≃o IntersectionPoset (centralForms l) :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun x => (⟨x.toSubmodule.toAffineSubspace, ⟨0, x.toSubmodule.zero_mem⟩, by
        obtain ⟨I, hI⟩ := (OrderDual.ofDual x).2
        refine ⟨(Set.toFinite I).toFinset, ?_⟩
        ext v
        rw [mem_flat_centralForms, Submodule.mem_toAffineSubspace,
          show x.toSubmodule = ⨅ i ∈ I, LinearMap.ker (l i) from hI.symm]
        simp⟩ : IntersectionPoset (centralForms l)))
      fun _ _ => Iff.rfl)
    fun X => by
      obtain ⟨s, hs⟩ := X.exists_flat_eq
      refine ⟨IntersectionLattice.mk (⨅ i ∈ (s : Set ι), LinearMap.ker (l i)) ⟨s, rfl⟩,
        IntersectionPoset.ext ?_⟩
      ext v
      rw [← hs, mem_flat_centralForms]
      change v ∈ ⨅ i ∈ (s : Set ι), LinearMap.ker (l i) ↔ _
      simp

@[simp] theorem toAffineSubspace_centralLatticeOrderIso [Finite ι]
    (x : IntersectionLattice fun i => LinearMap.ker (l i)) :
    (centralLatticeOrderIso l x).toAffineSubspace = x.toSubmodule.toAffineSubspace := rfl

/-- The kernels of nonzero linear forms are hyperplanes. -/
theorem isCoatom_ker {l : ι → V →ₗ[K] K} (hl : ∀ i, l i ≠ 0) (i : ι) :
    IsCoatom (LinearMap.ker (l i)) :=
  LinearMap.isCoatom_ker_of_surjective (LinearMap.surjective (hl i))

/-- **The coefficients of the characteristic polynomial of a central arrangement**: the coefficient
of `t ^ (dim V - i)`, multiplied by `(-1) ^ i`, is the sum of the numbers `|μ(⊥, x)|` over the
elements `x` of height `i` of the intersection lattice. -/
theorem coeff_charPoly_centralForms [Fintype ι] [FiniteDimensional K V] {l : ι → V →ₗ[K] K}
    (hl : ∀ i, l i ≠ 0) [Fintype (IntersectionLattice fun i => LinearMap.ker (l i))]
    [DecidableEq (IntersectionLattice fun i => LinearMap.ker (l i))]
    [LocallyFiniteOrder (IntersectionLattice fun i => LinearMap.ker (l i))] {i j : ℕ}
    (hij : i + j = finrank K V) :
    (-1) ^ i * (charPoly (centralForms l)).coeff j =
      ∑ x : IntersectionLattice fun i => LinearMap.ker (l i),
        if Order.height x = i then ((mu ℤ ⊥ x).natAbs : ℤ) else 0 := by
  classical
  have := Fintype.ofFinite (IntersectionPoset (centralForms l))
  let _ : LocallyFiniteOrder (IntersectionPoset (centralForms l)) :=
    Fintype.toLocallyFiniteOrder
  have hA := isCoatom_ker hl
  have := isAtomistic_intersectionLattice hA
  have := isUpperModularLattice_intersectionLattice hA
  rw [charPoly_eq_sum_mu fun i h => hl i (LinearMap.ext fun x => congrArg
    (fun g : V →ᵃ[K] K => g x) h), Polynomial.finsetSum_coeff, Finset.mul_sum]
  refine (Fintype.sum_equiv (centralLatticeOrderIso l).toEquiv _ _ fun x => ?_).symm
  have hh := height_intersectionLattice hA x
  have hq := x.toSubmodule.finrank_quotient_add_finrank
  have hd : (centralLatticeOrderIso l x).toAffineSubspace.direction = x.toSubmodule := by
    rw [toAffineSubspace_centralLatticeOrderIso, Submodule.toAffineSubspace_direction]
  have hmu : mu ℤ (⊥ : IntersectionPoset (centralForms l)) (centralLatticeOrderIso l x) =
      mu ℤ ⊥ x := by
    rw [← map_bot (centralLatticeOrderIso l)]
    exact mu_eq_mu_of_orderEmbedding (centralLatticeOrderIso l).toOrderEmbedding
      fun q _ => (centralLatticeOrderIso l).surjective q
  change _ = (-1) ^ i * (Polynomial.C (mu ℤ ⊥ (centralLatticeOrderIso l x)) *
    Polynomial.X ^ finrank K (centralLatticeOrderIso l x).toAffineSubspace.direction).coeff j
  rw [Polynomial.coeff_C_mul_X_pow, hd, hmu]
  by_cases h : finrank K (V ⧸ x.toSubmodule) = i
  · rw [ite_eq_left (hh.trans (congrArg _ h)), ite_eq_left (by omega : j = _),
      natAbs_mu_bot (hh.trans (congrArg _ h))]
  · rw [ite_eq_right (fun h1 => h (by exact_mod_cast hh.symm.trans h1)),
      ite_eq_right (by omega : ¬j = _), mul_zero]

end AffineArrangement

end TopComb
