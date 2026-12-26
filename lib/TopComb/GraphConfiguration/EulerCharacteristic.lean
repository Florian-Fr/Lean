module

public import Mathlib.RingTheory.PowerSeries.WellKnown
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Covering
public import TauCeti.Topology.Constructions.Pi
public import TopComb.GraphConfiguration.CoWeight
public import TopComb.GraphConfiguration.PatternCount

/-!
# Euler characteristics of configuration spaces of graphs

For a finite graph `Γ`, the generating function of the Euler characteristics of the spaces of `n`
unordered points on `Γ` is a rational function that depends only on the degrees of the vertices and
the number of edges. The Euler characteristic for ordered points is `n!` times the one for unordered
points.

## Main results

* `TopComb.Multigraph.isQuotientCoveringMap_configuration`: the ordered configurations are a
  covering of the unordered configurations, with the symmetric group as group of deck
  transformations.
* `TopComb.Multigraph.eulerChar_configuration_eq_factorial_mul`: `χ(F(Γ, n)) = n! χ(B(Γ, n))`.
* `TopComb.Multigraph.mk_eulerChar_mul_one_sub_pow`: **Gal's formula**
  `(∑ n, χ(B(Γ, n)) tⁿ) (1 - t) ^ |E| = ∏ v, (1 + (1 - d(v)) t)`.

## References

* Ś. R. Gal, *Euler characteristic of the configuration space of a complex*, Colloq. Math. 89
  (2001), 61–67, arXiv:math/0202143.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti TauCeti.AbstractSimplicialComplex TopComb.InverseBundle
open scoped ContinuousMap PowerSeries

namespace TopComb.Multigraph

universe u v

variable {V : Type u} {E : Type v}

/-! ### The generating function of the occupation numbers -/

section Series

variable {Γ : Multigraph V E}

/-- The places that occupy a vertex are the vertex and the ends of edges at the vertex. -/
def occEquiv (Γ : Multigraph V E) (v : V) :
    {a : Place V E // a.occ Γ = some v} ≃ Option {h : E × Bool // Γ.ends h.1 h.2 = v} where
  toFun a := match a with
    | ⟨.rest _, _⟩ => none
    | ⟨.move e b, h⟩ => some ⟨(e, b), Option.some_injective _ h⟩
  invFun o := match o with
    | none => ⟨.rest v, rfl⟩
    | some h => ⟨.move h.1.1 h.1.2, congrArg some h.2⟩
  left_inv a := by
    rcases a with ⟨_ | _ | _, h⟩
    · exact Subtype.ext (congrArg Place.rest (Option.some_injective _ h).symm)
    · rfl
    · cases h
  right_inv o := by cases o <;> rfl

theorem sum_sign_occ [Finite E] (v : V) [Fintype {a : Place V E // a.occ Γ = some v}] :
    ∑ a : {a : Place V E // a.occ Γ = some v}, a.1.sign = 1 - Γ.degree v := by
  classical
  let := Fintype.ofFinite {h : E × Bool // Γ.ends h.1 h.2 = v}
  rw [← Equiv.sum_comp (occEquiv Γ v).symm, Fintype.sum_option, degree,
    Nat.card_eq_fintype_card]
  have : ∀ h, ((occEquiv Γ v).symm (some h)).1.sign = -1 := fun _ => rfl
  simp only [this, Finset.sum_const, Finset.card_univ]
  change (1 : ℤ) + _ = _
  simp [sub_eq_add_neg]

/-- The number of the functions `k : E → ℕ` with given sum. -/
theorem coeff_X_pow_mul_geometric [Fintype E] (m n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.X : ℤ⟦X⟧) ^ m *
        (PowerSeries.mk 1 : ℤ⟦X⟧) ^ Fintype.card E) =
      Nat.card {k : E → ℕ // m + ∑ e, k e = n} := by
  classical
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [← Finset.card_univ, ← Finset.prod_const, PowerSeries.coeff_prod]
    simp only [PowerSeries.coeff_mk, Pi.one_apply, Finset.prod_const_one, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_finsetCard]
    refine congrArg Nat.cast (Nat.card_congr ?_)
    refine Finsupp.equivFunOnFinite.subtypeEquiv fun k => ?_
    rw [Finset.mem_finsuppAntidiag]
    simp only [Finset.subset_univ, and_true, Finsupp.equivFunOnFinite_apply]
    change ∑ e, k e = n - m ↔ _
    omega
  · have : IsEmpty {k : E → ℕ // m + ∑ e, k e = n} := ⟨fun k => h (by have := k.2; omega)⟩
    simp

instance finite_sum_eq [Fintype E] (m n : ℕ) : Finite {k : E → ℕ // m + ∑ e, k e = n} := by
  refine Finite.of_injective (β := E → Fin (n + 1)) (fun k e => ⟨k.1 e, ?_⟩) fun k k' h => ?_
  · have := Finset.single_le_sum (f := k.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
    have := k.2
    omega
  · exact Subtype.ext (funext fun e => congrArg Fin.val (congrFun h e))

instance [Finite V] [Finite E] (v : V) : Finite {a : Place V E // a.occ Γ = some v} :=
  Subtype.finite

/-- The generating function of the signed numbers of occupation numbers. -/
theorem coeff_prod_degree [Fintype V] [Fintype E] (n : ℕ) :
    PowerSeries.coeff n ((∏ v, (1 + PowerSeries.C (1 - Γ.degree v : ℤ) * PowerSeries.X)) *
        PowerSeries.mk 1 ^ Fintype.card E) =
      ∑ᶠ x : {x : Γ.Occupation // x.size = n}, ∏ v, (x.1.1 v).elim 1 fun a => a.1.sign := by
  classical
  have : ∀ v, Fintype {a : Place V E // a.occ Γ = some v} := fun v => Fintype.ofFinite _
  have h1 : ∀ v, 1 + PowerSeries.C (1 - Γ.degree v : ℤ) * PowerSeries.X =
      ∑ o : Option {a : Place V E // a.occ Γ = some v},
        PowerSeries.C (o.elim 1 fun a => a.1.sign) * (PowerSeries.X : ℤ⟦X⟧) ^ o.elim 0 fun _ => 1 :=
    fun v => by
      rw [Fintype.sum_option, ← sum_sign_occ, map_sum, Finset.sum_mul]
      simp
  simp only [h1]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_mul, map_sum]
  let e : {x : Γ.Occupation // x.size = n} ≃
      Σ s : ∀ v, Option {a : Place V E // a.occ Γ = some v},
        {k : E → ℕ // ∑ v, (s v).elim 0 (fun _ => 1) + ∑ e, k e = n} :=
    Equiv.subtypeProdEquivSigmaSubtype
      (fun (s : ∀ v, Option {a : Place V E // a.occ Γ = some v}) (k : E → ℕ) =>
        ∑ v, (s v).elim 0 (fun _ => 1) + ∑ e, k e = n)
  have := fun s : ∀ v, Option {a : Place V E // a.occ Γ = some v} => Fintype.ofFinite
    {k : E → ℕ // ∑ v, (s v).elim 0 (fun _ => 1) + ∑ e, k e = n}
  rw [← finsum_comp_equiv e.symm, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, mul_assoc,
    PowerSeries.coeff_C_mul, coeff_X_pow_mul_geometric]
  change _ = ∑ _k : {k : E → ℕ // ∑ v, (s v).elim 0 (fun _ => 1) + ∑ e, k e = n},
    ∏ v, (s v).elim 1 fun a => a.1.sign
  rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul, mul_comm]

end Series

/-! ### Euler characteristics -/

section Euler

variable [Finite V] [Finite E] (Γ : Multigraph V E) (n : ℕ)

/-- **The covering of the unordered configurations.** -/
theorem isQuotientCoveringMap_configuration :
    IsQuotientCoveringMap (Quotient.mk (orbitRel (Equiv.Perm (Fin n))
      (OrderedConfiguration Γ.Realization n))) (Equiv.Perm (Fin n)) := by
  have : LocallyCompactSpace (OrderedConfiguration Γ.Realization n) :=
    (isOpen_setOf_injective (κ := Fin n) (X := Γ.Realization)).locallyCompactSpace
  have : IsCancelSMul (Equiv.Perm (Fin n)) (OrderedConfiguration Γ.Realization n) :=
    isCancelSMul_iff_eq_one_of_smul_eq.mpr fun σ x h => Equiv.ext fun i => by
      have h1 := OrderedConfiguration.point_smul_apply σ x i
      rw [h] at h1
      exact x.point_injective h1
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- The configuration space of a finite graph has the homotopy type of a finite CW complex. -/
instance finiteCWType_configuration :
    FiniteCWType (OrderedConfiguration Γ.Realization n) :=
  (nonempty_homotopyEquiv_orderComplex_pattern Γ n).some.finiteCWType

/-- The space of unordered points on a finite graph has the homotopy type of a finite CW
complex. -/
instance finiteCWType_unordered :
    FiniteCWType (orbitRel.Quotient (Equiv.Perm (Fin n)) (OrderedConfiguration Γ.Realization n)) :=
  (nonempty_homotopyEquiv_unordered_orderComplex Γ n).some.finiteCWType

/-- The Euler characteristic for ordered points is `n!` times the one for unordered points. -/
theorem eulerChar_configuration_eq_factorial_mul :
    eulerChar (OrderedConfiguration Γ.Realization n) = n.factorial * eulerChar
      (orbitRel.Quotient (Equiv.Perm (Fin n)) (OrderedConfiguration Γ.Realization n)) := by
  have h := isQuotientCoveringMap_configuration Γ n
  have hs : ∀ b, Nonempty ((Quotient.mk (orbitRel (Equiv.Perm (Fin n))
      (OrderedConfiguration Γ.Realization n))) ⁻¹' {b}) := fun b => by
    induction b using Quotient.inductionOn with
    | h x => exact ⟨⟨x, rfl⟩⟩
  have hf := fun b => h.fiberEquivGroup (hs b).some
  exact eulerChar_eq_mul_of_isCoveringMap h.isCoveringMap (fun b => .of_equiv _ (hf b).symm)
    fun b => by rw [Nat.card_congr (hf b), Nat.card_perm, Nat.card_fin]

/-- The Euler characteristic of the configuration space is the sum of the signs of the patterns. -/
theorem eulerChar_configuration_eq_finsum_sign :
    eulerChar (OrderedConfiguration Γ.Realization n) = ∑ᶠ p : Γ.Pattern n, p.sign := by
  rw [(nonempty_homotopyEquiv_orderComplex_pattern Γ n).some.eulerChar_eq,
    ← eulerChar_eq_eulerChar_realization, eulerChar_orderComplex_eq_sum Pattern.sum_le_sign]

/-- The Euler characteristic of the space of unordered points, by occupation numbers. -/
theorem eulerChar_unordered_eq_finsum [Fintype V] [Fintype E] :
    eulerChar (orbitRel.Quotient (Equiv.Perm (Fin n)) (OrderedConfiguration Γ.Realization n)) =
      ∑ᶠ x : {x : Γ.Occupation // x.size = n}, ∏ v, (x.1.1 v).elim 1 fun a => a.1.sign := by
  have h := (eulerChar_configuration_eq_factorial_mul Γ n).symm.trans
    ((eulerChar_configuration_eq_finsum_sign Γ n).trans
      (Pattern.sum_eq_factorial_mul_sum_isSorted Pattern.sign_smul))
  rw [mul_right_inj' (by exact_mod_cast n.factorial_ne_zero)] at h
  rw [h, ← finsum_comp_equiv (Pattern.sortedEquiv Γ n)]
  exact finsum_congr fun x => Pattern.sign_sortedEquiv x

/-- **Gal's formula** (Ś. R. Gal, *Euler characteristic of the configuration space of a complex*,
arXiv:math/0202143) for graphs. The generating function of the Euler characteristics of the spaces
`B(Γ, n)` of `n` unordered points on a finite graph `Γ` satisfies
`(∑ n, χ(B(Γ, n)) tⁿ) (1 - t) ^ |E| = ∏ v, (1 + (1 - d(v)) t)`, where `d(v)` is the degree of `v`.
Loops, multiple edges and vertices of every degree are allowed. -/
theorem mk_eulerChar_mul_one_sub_pow [Fintype V] :
    PowerSeries.mk (fun n => eulerChar (orbitRel.Quotient (Equiv.Perm (Fin n))
        (OrderedConfiguration Γ.Realization n))) * (1 - PowerSeries.X) ^ Nat.card E =
      ∏ v, (1 + PowerSeries.C (1 - Γ.degree v : ℤ) * PowerSeries.X) := by
  let := Fintype.ofFinite E
  have h : PowerSeries.mk (fun n => eulerChar (orbitRel.Quotient (Equiv.Perm (Fin n))
        (OrderedConfiguration Γ.Realization n))) =
      (∏ v, (1 + PowerSeries.C (1 - Γ.degree v : ℤ) * PowerSeries.X)) *
        PowerSeries.mk 1 ^ Fintype.card E := by
    ext n
    rw [PowerSeries.coeff_mk, coeff_prod_degree, eulerChar_unordered_eq_finsum]
  rw [h, Nat.card_eq_fintype_card, mul_assoc, ← mul_pow, PowerSeries.mk_one_mul_one_sub_eq_one,
    one_pow, mul_one]

end Euler

end TopComb.Multigraph
