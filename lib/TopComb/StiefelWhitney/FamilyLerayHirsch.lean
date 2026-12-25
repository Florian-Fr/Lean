module

public import TopComb.StiefelWhitney.FamilyLocal
public import TopComb.Cohomology.ModTwo.CohomologyRing

/-!
# The cohomology of the projective bundle

Let `E` be a vector bundle of rank `r` over `X`, given as a family of projections, with projective
bundle `π : P(E) → X` and class `x ∈ H¹(P(E); 𝔽₂)`. No hypothesis on `X` is needed.

* `ProjectionBundle.HasRank.existsUnique_sum`: every class of degree `n` on `P(E)` is uniquely a sum
  `∑_{i < r, i ≤ n} π*(aᵢ) xⁱ` with `aᵢ ∈ H^{n-i}(X; 𝔽₂)`;
* `ProjectionBundle.HasRank.existsUnique_ring_sum`: every element of the ring `H*(P(E); 𝔽₂)` is
  uniquely a sum `∑_{i < r} π*(cᵢ) xⁱ` with `cᵢ ∈ H*(X; 𝔽₂)`;
* `ProjectionBundle.HasRank.pull_toBase_injective`: `π*` is injective if `r ≥ 1`.

See A. Hatcher, *Algebraic Topology*, Theorem 4D.1, and *Vector Bundles and K-Theory*, Section 3.1.
-/

@[expose] public section

noncomputable section

open Module
open TopComb.Height TopComb.Geometry
open TopComb.Postnikov (pull)

namespace TopComb.ProjectionBundle

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (E : ProjectionBundle X V)

/-- The class `x` of the projective bundle as an element of the cohomology ring. -/
def tautRing : HRing E.Projective := cls 1 E.taut

/-- The sum `∑_{i < r, i ≤ n} π*(aᵢ) xⁱ` in degree `n`. -/
def lhSum (r n : ℕ) :
    (∀ i : {i : Fin r // (i : ℕ) ≤ n}, H X (n - i.1)) →ₗ[F] H E.Projective n :=
  ∑ i : {i : Fin r // (i : ℕ) ≤ n},
    (cup (Nat.sub_add_cancel i.2)).flip (mono E.taut i.1) ∘ₗ (pull E.toBase R (n - i.1)).hom ∘ₗ
      LinearMap.proj i

theorem lhSum_apply (r n : ℕ) (a : ∀ i : {i : Fin r // (i : ℕ) ≤ n}, H X (n - i.1)) :
    E.lhSum r n a = ∑ i : {i : Fin r // (i : ℕ) ≤ n},
      cup (Nat.sub_add_cancel i.2) (pull E.toBase R (n - i.1) (a i)) (mono E.taut i.1) := by
  rw [lhSum, LinearMap.sum_apply]
  rfl

theorem lhSum_single (r n : ℕ) (i : {i : Fin r // (i : ℕ) ≤ n}) (a : H X (n - i.1)) :
    E.lhSum r n (Pi.single i a) =
      cup (Nat.sub_add_cancel i.2) (pull E.toBase R (n - i.1) a) (mono E.taut i.1) := by
  rw [lhSum_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, map_zero, map_zero, LinearMap.zero_apply]
  · exact fun h => (h (Finset.mem_univ i)).elim

variable {E}

/-- **The Leray–Hirsch theorem for projective bundles**, as a bijection: `(aᵢ) ↦ ∑ π*(aᵢ) xⁱ`. -/
theorem HasRank.bijective_lhSum [FiniteDimensional ℝ V] {r : ℕ} (hr : E.HasRank r) (n : ℕ) :
    Function.Bijective (E.lhSum r n) := by
  cases r with
  | zero =>
    have := hr.isEmpty_projective
    have : Subsingleton (H E.Projective n) := ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularCohomology_of_isEmpty R F R (TopCat.of E.Projective) n)
    exact ⟨fun a b _ => funext fun i => i.1.elim0, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  | succ d =>
    have hb := hr.bijective_lh n
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun a ha => funext fun i => ?_
      let j (i : {i : Fin (d + 1) // (i : ℕ) ≤ n}) : Bundle.Index d i.1 :=
        ⟨(), Nat.le_of_lt_succ i.1.2⟩
      let s : Bundle.Source X d n := ∑ i : {i : Fin (d + 1) // (i : ℕ) ≤ n},
        Bundle.single (Nat.add_sub_cancel' i.2) (j i) (a i)
      have hs : Bundle.lh E.toBase d E.taut n s = 0 := by
        rw [← ha, lhSum_apply, map_sum]
        exact Finset.sum_congr rfl fun i _ => Bundle.lh_single _ _ _ _ _
      have h0 : s = 0 := hb.1 (hs.trans (map_zero _).symm)
      have h1 : s ⟨⟨(i.1, n - i.1), Nat.add_sub_cancel' i.2⟩, j i⟩ = a i := by
        rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single i]
        · exact Bundle.single_self _ _ _
        · intro k _ hk
          refine DirectSum.of_eq_of_ne _ _ _ fun h => hk ?_
          have h2 : (i.1 : ℕ) = k.1 := congrArg (fun z : Bundle.J d n => z.1.1.1) h
          exact Subtype.ext (Fin.ext h2.symm)
        · exact fun h => (h (Finset.mem_univ i)).elim
      rw [← h1, h0]
      rfl
    · intro y
      obtain ⟨s, rfl⟩ := hb.2 y
      induction s using Bundle.source_induction with
      | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
      | add s t hs ht =>
        obtain ⟨a, ha⟩ := hs
        obtain ⟨b, hb⟩ := ht
        exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
      | of_single p q h i a =>
        obtain rfl : q = n - p := by omega
        refine ⟨Pi.single ⟨⟨p, Nat.lt_succ_of_le i.2⟩, by simp only; omega⟩ a, ?_⟩
        rw [lhSum_single, Bundle.lh_single]

/-- **The Leray–Hirsch theorem for projective bundles.** Let `E` be a bundle of rank `r` over `X`.
Every class of degree `n` on the projective bundle `π : P(E) → X` is uniquely of the form
`∑_{i < r, i ≤ n} π*(aᵢ) xⁱ` with `aᵢ ∈ H^{n-i}(X; 𝔽₂)`. -/
theorem HasRank.existsUnique_sum [FiniteDimensional ℝ V] {r : ℕ} (hr : E.HasRank r) (n : ℕ)
    (y : H E.Projective n) :
    ∃! a : ∀ i : {i : Fin r // (i : ℕ) ≤ n}, H X (n - i.1),
      y = ∑ i : {i : Fin r // (i : ℕ) ≤ n},
        cup (Nat.sub_add_cancel i.2) (pull E.toBase R (n - i.1) (a i)) (mono E.taut i.1) := by
  obtain ⟨a, ha, hu⟩ := (hr.bijective_lhSum n).existsUnique y
  exact ⟨a, ha.symm.trans (E.lhSum_apply r n a),
    fun b hb => hu b ((E.lhSum_apply r n b).trans hb.symm)⟩

/-- The component of degree `n` of a sum `∑ π*(cᵢ) xⁱ`. -/
theorem ring_sum_apply {r : ℕ} (c : Fin r → HRing X) (n : ℕ) :
    (∑ i : Fin r, pullRing E.toBase (c i) * E.tautRing ^ (i : ℕ)) n =
      E.lhSum r n fun i => c i.1 (n - i.1) := by
  rw [DFinsupp.finsetSum_apply, lhSum_apply]
  have h : ∀ i : Fin r, (pullRing E.toBase (c i) * E.tautRing ^ (i : ℕ)) n =
      if h : (i : ℕ) ≤ n then cup (Nat.sub_add_cancel h)
        (pull E.toBase R (n - i) (c i (n - i))) (mono E.taut i) else 0 := fun i => by
    rw [tautRing, ← cls_mono, mul_cls_apply]
    split_ifs
    · rw [pullRing_apply]
    · rfl
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_dite, Finset.sum_const_zero, add_zero]
  exact Finset.sum_bij' (fun i _ => ⟨i.1, (Finset.mem_filter.1 i.2).2⟩)
    (fun i _ => ⟨i.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, i.2⟩⟩) (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Finset.mem_attach _ _) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- The coefficients of a sum `∑_{i < r} π*(cᵢ) xⁱ` are determined by its value. -/
theorem HasRank.ring_coeff_unique [FiniteDimensional ℝ V] {r : ℕ} (hr : E.HasRank r)
    {c c' : Fin r → HRing X}
    (h : ∑ i : Fin r, pullRing E.toBase (c i) * E.tautRing ^ (i : ℕ) =
      ∑ i : Fin r, pullRing E.toBase (c' i) * E.tautRing ^ (i : ℕ)) : c = c' := by
  refine funext fun i => DFinsupp.ext fun q => ?_
  have h1 := congrArg (fun z : HRing E.Projective => z (q + i)) h
  simp only [ring_sum_apply] at h1
  have h2 := congrFun ((hr.bijective_lhSum (q + i)).1 h1) ⟨i, Nat.le_add_left _ _⟩
  have h3 : ∀ m, m = q → c i m = c' i m → c i q = c' i q := by
    rintro _ rfl h
    exact h
  exact h3 _ (Nat.add_sub_cancel q i) h2

/-- **The Leray–Hirsch theorem in the cohomology ring.** For a bundle `E` of rank `r` over `X` every
element of `H*(P(E); 𝔽₂)` is uniquely of the form `∑_{i < r} π*(cᵢ) xⁱ` with `cᵢ ∈ H*(X; 𝔽₂)`: the
classes `1, x, …, x^{r-1}` are a basis over the cohomology ring of `X`. -/
theorem HasRank.existsUnique_ring_sum [FiniteDimensional ℝ V] {r : ℕ} (hr : E.HasRank r)
    (y : HRing E.Projective) :
    ∃! c : Fin r → HRing X, y = ∑ i, pullRing E.toBase (c i) * E.tautRing ^ (i : ℕ) := by
  refine existsUnique_of_exists_of_unique ?_ fun c c' h h' => hr.ring_coeff_unique (h.symm.trans h')
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add y y' hy hy' =>
    obtain ⟨c, rfl⟩ := hy
    obtain ⟨c', rfl⟩ := hy'
    exact ⟨c + c', by simp [add_mul, Finset.sum_add_distrib]⟩
  | of n b =>
    obtain ⟨a, rfl⟩ := (hr.bijective_lhSum n).2 b
    refine ⟨fun i => if h : (i : ℕ) ≤ n then cls (n - i) (a ⟨i, h⟩) else 0, ?_⟩
    refine DFinsupp.ext fun m => ?_
    refine Eq.trans ?_ (ring_sum_apply _ m).symm
    by_cases hm : m = n
    · subst hm
      refine (DirectSum.of_eq_same _ _).trans (congrArg _ (funext fun i => ?_))
      rw [dite_eq_left i.2, cls_apply_same]
    · refine (DirectSum.of_eq_of_ne _ _ _ hm).trans (Eq.symm ?_)
      refine Eq.trans (congrArg _ (funext fun i => ?_)) (map_zero _)
      by_cases h : (i.1 : ℕ) ≤ n
      · rw [dite_eq_left h, cls_apply_ne (by omega)]
        rfl
      · rw [dite_eq_right h]
        rfl

/-- The pullback to the projective bundle of a bundle of positive rank is injective. -/
theorem HasRank.pullRing_toBase_injective [FiniteDimensional ℝ V] {d : ℕ}
    (hr : E.HasRank (d + 1)) : Function.Injective (pullRing E.toBase) := fun a b h => by
  have key : ∀ c : HRing X, pullRing E.toBase c =
      ∑ i : Fin (d + 1), pullRing E.toBase ((Pi.single 0 c : Fin (d + 1) → HRing X) i) *
        E.tautRing ^ (i : ℕ) := fun c => by
    rw [Finset.sum_eq_single 0]
    · rw [Pi.single_eq_same, Fin.val_zero, pow_zero, mul_one]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, map_zero, zero_mul]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have h1 := congrFun (hr.ring_coeff_unique ((key a).symm.trans (h.trans (key b)))) 0
  rwa [Pi.single_eq_same, Pi.single_eq_same] at h1

/-- The pullback to the projective bundle is injective in every degree. -/
theorem HasRank.pull_toBase_injective [FiniteDimensional ℝ V] {d : ℕ}
    (hr : E.HasRank (d + 1)) (n : ℕ) : Function.Injective (pull E.toBase R n) := fun a b h =>
  cls_injective n (hr.pullRing_toBase_injective (by rw [pullRing_cls, pullRing_cls, h]))

end TopComb.ProjectionBundle
