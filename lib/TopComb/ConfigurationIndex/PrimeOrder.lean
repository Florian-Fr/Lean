module

public import TopComb.Cohomology.CyclicCohomologyRing
public import TopComb.ConfigurationIndex.Estimate
public import TopComb.ConfigurationIndex.UpperBound

/-!
# The index of the configuration space of `p` points

Let `p` be a prime, let `G` be a group of order `p` that acts transitively on a set `ι` with `p`
elements, and let `V` be a real vector space of dimension `d ≥ 2`. The main example is the cyclic
shift of `p` points of `ℝᵈ`. The index of the configuration space is

`Index(F(V, ι); 𝔽_p) = H^{≥ (d - 1)(p - 1) + 1}(BG; 𝔽_p)`.

For `ℤ/p` the cohomology ring is known, and the index is given by generators.

## Main results

* `indexIdeal_injTuple_of_card_eq_prime`: the computation of the index.
* `degreeIdeal_eq_span_pow`, `degreeIdeal_eq_span_pair`: generators of `H^{≥ N}(Bℤ/p; 𝔽_p)`.
* `indexIdeal_injTuple_two`: for `p = 2` the index is `⟨tᵈ⟩`, for the nonzero class `t` of degree
  one.
* `indexIdeal_injTuple_odd`: for `p` odd the index is `⟨e t^m, t^(m + 1)⟩`, `m = (d - 1)(p - 1)/2`,
  for nonzero classes `e` of degree one and `t` of degree two.

References: F. R. Cohen, *The homology of `C_{n+1}`-spaces, `n ≥ 0`*, in: *The homology of iterated
loop spaces*, Lecture Notes in Math. 533, Springer, 1976, 207–351; P. V. M. Blagojević, W. Lück,
G. M. Ziegler, *Equivariant topology of configuration spaces*, J. Topology 8 (2015), 414–456,
arXiv:1207.2852, Section 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology TopComb.ConfigurationCohomology

namespace TopComb.ConfigurationIndex

variable {p d : ℕ} [Fact p.Prime]

/-! ### The index in terms of degrees -/

section Degree

variable {G ι V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A transitive action of a group of order `p` on a set with `p` elements is faithful. -/
theorem faithfulSMul_of_card_eq_prime [Group G] [MulAction G ι] [MulAction.IsPretransitive G ι]
    (hG : Nat.card G = p) (hι : Nat.card ι = p) : FaithfulSMul G ι := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Nonempty ι := (Nat.card_pos_iff.1 (by omega)).1
  obtain ⟨x⟩ := this
  have h := Subgroup.card_mul_index (MulAction.stabilizer G x)
  rw [MulAction.index_stabilizer_of_transitive, hι, hG] at h
  have h1 : Nat.card (MulAction.stabilizer G x) = 1 := Nat.eq_of_mul_eq_mul_right hp (by omega)
  have hbot : MulAction.stabilizer G x = ⊥ := Subgroup.card_eq_one.1 h1
  refine ⟨fun {a b} hab => ?_⟩
  have h2 : a⁻¹ * b ∈ MulAction.stabilizer G x := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, ← hab x, inv_smul_smul]
  rw [hbot, Subgroup.mem_bot] at h2
  exact (inv_mul_eq_one.1 h2)

/-- **The index of the configuration space of `p` points** (F. R. Cohen; P. V. M. Blagojević,
W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*, J. Topology 8 (2015),
Section 6). Let `G` be a group of prime order `p` that acts transitively on a set `ι` with `p`
elements, for instance by a cyclic shift, and let `V` be a real vector space of dimension `d ≥ 2`.
The Fadell–Husseini index of the `G`-space `F(V, ι)` is `H^{≥ (d - 1)(p - 1) + 1}(BG; 𝔽_p)`. -/
theorem indexIdeal_injTuple_of_card_eq_prime [CommGroup G] [MulAction G ι]
    [MulAction.IsPretransitive G ι] (hG : Nat.card G = p) (hι : Nat.card ι = p) (hd : 2 ≤ d)
    (hV : Module.finrank ℝ V = d) :
    indexIdeal (ZMod p) G (InjTuple V ι) =
      degreeIdeal (ZMod p) (TopCat.of (classifyingSpace G)) ((d - 1) * (p - 1) + 1) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Finite ι := Nat.finite_of_card_ne_zero (by omega)
  have := faithfulSMul_of_card_eq_prime (ι := ι) hG hι
  refine le_antisymm ?_ ?_
  · have h := indexIdeal_injTuple_le (V := V) (fun g : G => hG ▸ pow_card_eq_one')
      (k := 1) (hι.trans (pow_one p).symm) hd hV
    rwa [pow_one, Nat.sub_self, pow_zero] at h
  · have h := degreeIdeal_le_indexIdeal_injTuple (G := G) (ι := ι) (by omega) hV (ZMod p)
    rwa [hι] at h

end Degree

/-! ### Generators for the group `ℤ/p` -/

section Generators

open CyclicCohomologyRing

omit [Fact p.Prime] in
/-- The unit class of `H⁰(Bℤ/p; 𝔽_p)` is the unit of the cohomology ring. -/
theorem cohomologyOf_unit :
    (cohomologyOf 0 (one p) : CohomologyRing (ZMod p) (BZ p)) = 1 := by
  have h : (one p : CohomologyGroup (ZMod p) (BZ p) 0) = cohomologyOne :=
    (cohomologyCup_one_right (add_zero 0) (one p)).symm.trans (one_cup p (add_zero 0) cohomologyOne)
  exact (congrArg (cohomologyOf 0) h).trans cohomologyOf_one

/-- The powers of a class of degree two in the cohomology ring. -/
theorem cohomologyOf_tPow (t : CohomologyGroup (ZMod p) (BZ p) 2) (i : ℕ) :
    cohomologyOf (2 * i) (tPow p t i) = cohomologyOf 2 t ^ i := by
  induction i with
  | zero => exact cohomologyOf_unit.trans (pow_zero _).symm
  | succ i ih =>
    rw [pow_succ', ← ih]
    exact (cohomologyOf_mul (by ring) t (tPow p t i)).symm

/-- The powers of a class of degree one in the cohomology ring. -/
theorem cohomologyOf_sPow (s : CohomologyGroup (ZMod p) (BZ p) 1) (i : ℕ) :
    cohomologyOf i (sPow p s i) = cohomologyOf 1 s ^ i := by
  induction i with
  | zero => exact cohomologyOf_unit.trans (pow_zero _).symm
  | succ i ih =>
    rw [pow_succ', ← ih]
    exact (cohomologyOf_mul (by ring) s (sPow p s i)).symm

/-- The products `e tⁱ` in the cohomology ring. -/
theorem cohomologyOf_tPow_cup (e : CohomologyGroup (ZMod p) (BZ p) 1)
    (t : CohomologyGroup (ZMod p) (BZ p) 2) (i : ℕ) :
    cohomologyOf (2 * i + 1) (cup p (2 * i) 1 (2 * i + 1) rfl (tPow p t i) e) =
      cohomologyOf 1 e * cohomologyOf 2 t ^ i := by
  rw [((commute_of_even even_two t (cohomologyOf 1 e)).pow_right i).eq, ← cohomologyOf_tPow]
  exact (cohomologyOf_mul rfl (tPow p t i) e).symm

/-- **The ideal `H^{≥ N}(Bℤ/2; 𝔽₂)` is generated by `t^N`** for the nonzero class `t` of degree
one. -/
theorem degreeIdeal_eq_span_pow {t : CohomologyGroup (ZMod 2) (BZ 2) 1} (ht : t ≠ 0) (N : ℕ) :
    degreeIdeal (ZMod 2) (BZ 2) N = Ideal.span {cohomologyOf 1 t ^ N} := by
  refine le_antisymm (degreeIdeal_le_of_forall fun m hm a => ?_) ?_
  · obtain ⟨c, rfl⟩ := exists_smul_sPow (s := t) ht m a
    rw [map_smul, Algebra.smul_def]
    refine Ideal.mul_mem_left _ _ ?_
    rw [cohomologyOf_sPow, ← Nat.sub_add_cancel hm, pow_add]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_le, Set.singleton_subset_iff, ← cohomologyOf_sPow]
    exact cohomologyOf_mem_degreeIdeal le_rfl _

/-- **The ideal `H^{≥ 2m + 1}(Bℤ/p; 𝔽_p)` is generated by `e t^m` and `t^(m + 1)`** for nonzero
classes `e` of degree one and `t` of degree two. -/
theorem degreeIdeal_eq_span_pair {e : CohomologyGroup (ZMod p) (BZ p) 1}
    {t : CohomologyGroup (ZMod p) (BZ p) 2} (he : e ≠ 0) (ht : t ≠ 0) (m : ℕ) :
    degreeIdeal (ZMod p) (BZ p) (2 * m + 1) =
      Ideal.span {cohomologyOf 1 e * cohomologyOf 2 t ^ m, cohomologyOf 2 t ^ (m + 1)} := by
  refine le_antisymm (degreeIdeal_le_of_forall fun j hj a => ?_) ?_
  · obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
    · obtain ⟨c, rfl⟩ := exists_smul_tPow p (t := t) ht i a
      rw [map_smul, Algebra.smul_def]
      refine Ideal.mul_mem_left _ _ ?_
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show m + 1 ≤ i by omega)
      rw [cohomologyOf_tPow, pow_add (cohomologyOf 2 t) j]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl))
    · obtain ⟨c, rfl⟩ := exists_smul_tPow_cup p (t := t) ht (s := e) he i a
      rw [map_smul, Algebra.smul_def]
      refine Ideal.mul_mem_left _ _ ?_
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show m ≤ i by omega)
      rw [cohomologyOf_tPow_cup, pow_add (cohomologyOf 2 t) j, ← mul_assoc,
        ((commute_of_even even_two t (cohomologyOf 1 e)).pow_right j).eq, mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl))
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, ?_⟩
    · rw [← cohomologyOf_tPow_cup]
      exact cohomologyOf_mem_degreeIdeal le_rfl _
    · rw [← cohomologyOf_tPow]
      exact cohomologyOf_mem_degreeIdeal (by omega) _

variable {ι V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The index of the configuration space of two points**: for the action of `ℤ/2` on `F(V, 2)` by
the exchange of the points, `dim V = d ≥ 2`, the index is the ideal `⟨tᵈ⟩` of
`H^*(Bℤ/2; 𝔽₂) = 𝔽₂[t]`, `deg t = 1`. -/
theorem indexIdeal_injTuple_two [MulAction (Multiplicative (ZMod 2)) ι]
    [MulAction.IsPretransitive (Multiplicative (ZMod 2)) ι] (hι : Nat.card ι = 2) (hd : 2 ≤ d)
    (hV : Module.finrank ℝ V = d) {t : CohomologyGroup (ZMod 2) (BZ 2) 1} (ht : t ≠ 0) :
    indexIdeal (ZMod 2) (Multiplicative (ZMod 2)) (InjTuple V ι) =
      Ideal.span {cohomologyOf 1 t ^ d} := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [indexIdeal_injTuple_of_card_eq_prime (p := 2) (by simp) hι hd hV, ← degreeIdeal_eq_span_pow ht,
    show (d - 1) * (2 - 1) + 1 = d by omega]

/-- **The index of the configuration space of `p` points, `p` odd** (P. V. M. Blagojević, W. Lück,
G. M. Ziegler, *Equivariant topology of configuration spaces*, J. Topology 8 (2015), Section 6): let
`ℤ/p` act transitively on a set `ι` with `p` elements and let `V` be a real vector space of dimension
`d ≥ 2`. In `H^*(Bℤ/p; 𝔽_p) = 𝔽_p[t] ⊗ Λ[e]`, `deg t = 2`, `deg e = 1`, the index of `F(V, ι)` is the
ideal generated by `e t^m` and `t^(m + 1)` with `m = (d - 1)(p - 1)/2`. -/
theorem indexIdeal_injTuple_odd (hp : p ≠ 2) [MulAction (Multiplicative (ZMod p)) ι]
    [MulAction.IsPretransitive (Multiplicative (ZMod p)) ι] (hι : Nat.card ι = p) (hd : 2 ≤ d)
    (hV : Module.finrank ℝ V = d) {e : CohomologyGroup (ZMod p) (BZ p) 1}
    {t : CohomologyGroup (ZMod p) (BZ p) 2} (he : e ≠ 0) (ht : t ≠ 0) :
    indexIdeal (ZMod p) (Multiplicative (ZMod p)) (InjTuple V ι) =
      Ideal.span {cohomologyOf 1 e * cohomologyOf 2 t ^ ((d - 1) * (p - 1) / 2),
        cohomologyOf 2 t ^ ((d - 1) * (p - 1) / 2 + 1)} := by
  have h2 : Even ((d - 1) * (p - 1)) :=
    (((Fact.out : p.Prime).even_sub_one) hp).mul_left _
  rw [indexIdeal_injTuple_of_card_eq_prime (p := p) (by simp) hι hd hV,
    ← degreeIdeal_eq_span_pair he ht, Nat.two_mul_div_two_of_even h2]

end Generators

end TopComb.ConfigurationIndex
