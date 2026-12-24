module

public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TopComb.Arrangement.Formula
public import TopComb.Arrangement.ReducedSingular

/-!
# Betti numbers of complements of subspace arrangements

Let `A` be a finite family of proper linear subspaces with the complement `M` and the intersection
lattice `L_A`. By the formula of Goresky and MacPherson, the Betti numbers of `M` over a field, and
the ranks of the integral homology groups of `M`, are sums of reduced Betti numbers of the order
complexes of the open intervals `(0̂, x)` (`TopComb.bettiNumber_arrangementComplement_eq`,
`TopComb.bettiNumber_int_arrangementComplement_eq`). Hence the sum of all Betti numbers of `M` is

`1 + ∑_{x > 0̂} ∑_d rk H̃_d(Δ(0̂, x))`

(`TopComb.finsum_bettiNumber_arrangementComplement`,
`TopComb.finsum_bettiNumber_int_arrangementComplement`). This number depends only on the
intersection lattice. Therefore **the sum of the Betti numbers of the complement of a real
arrangement is equal to the sum of the Betti numbers of the complement of its complexification**
(`TopComb.finsum_bettiNumber_complexify`, `TopComb.finsum_bettiNumber_int_complexify`).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Module SSet HomologicalComplex TauCeti
open scoped Simplicial

namespace TopComb

/-! ### Ranks of products and sums over the degrees -/

section Ranks

/-- The rank of a product of two finitely generated modules over a commutative domain. -/
theorem finrank_prod_of_isDomain (R : Type*) [CommRing R] [IsDomain R] (B C : Type*)
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [Module.Finite R B]
    [Module.Finite R C] : finrank R (B × C) = finrank R B + finrank R C := by
  have h := (LinearMap.ker (LinearMap.fst R B C)).finrank_quotient_add_finrank
  have h₁ := (LinearMap.quotKerEquivOfSurjective (LinearMap.fst R B C)
    LinearMap.fst_surjective).finrank_eq
  have h₂ : finrank R (LinearMap.ker (LinearMap.fst R B C)) = finrank R C := by
    rw [LinearMap.ker_fst]
    exact (LinearEquiv.ofInjective _ LinearMap.inr_injective).finrank_eq.symm
  rw [← h, h₁, h₂]

/-- The rank of a finite product of finitely generated modules over a commutative domain. -/
theorem finrank_pi_of_isDomain (R : Type) [CommRing R] [IsDomain R] {κ : Type} [Fintype κ]
    (B : κ → Type) [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)] [∀ i, Module.Finite R (B i)] :
    finrank R (∀ i, B i) = ∑ i, finrank R (B i) := by
  classical
  have key : ∀ s : Finset κ, finrank R (∀ j : s, B j) = ∑ j ∈ s, finrank R (B j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h : IsEmpty ↥(∅ : Finset κ) := inferInstance
      exact finrank_zero_of_subsingleton
    | insert a s ha ih =>
      obtain ⟨e⟩ := Cech.nonempty_piInsertEquiv (R := R) ha B
      rw [e.finrank_eq, finrank_prod_of_isDomain, ih, Finset.sum_insert ha]
  refine Eq.trans ?_ (key Finset.univ)
  exact (LinearEquiv.piCongrLeft R B
    (Equiv.subtypeUnivEquiv fun x => Finset.mem_univ x)).finrank_eq.symm

/-- Isomorphic abelian groups have the same rank, for all structures of a module over `ℤ`. -/
theorem finrank_int_eq_of_addEquiv {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    {_ : Module ℤ B} {_ : Module ℤ C} (e : B ≃+ C) : finrank ℤ B = finrank ℤ C :=
  (linearEquivOfAdd e).finrank_eq

/-- The sum over all degrees `i ≥ 0` of the values `t (c - i - 2)` of a function `t` on `ℤ` that
vanishes in the degrees greater than `c - 2`. -/
theorem finsum_natCast_sub {t : ℤ → ℕ} {c : ℤ} (h : ∀ d, c - 2 < d → t d = 0) :
    ∑ᶠ i : ℕ, t (c - i - 2) = ∑ᶠ d : ℤ, t d := by
  have hinj : Function.Injective fun i : ℕ => c - (i : ℤ) - 2 := fun i j hij => by
    simp only at hij
    lia
  rw [← finsum_mem_range (f := t) hinj, ← finsum_mem_univ (f := t)]
  refine finsum_mem_inter_support_eq _ _ _ ?_
  ext d
  constructor
  · exact fun hd => ⟨mem_univ _, hd.2⟩
  · refine fun hd => ⟨⟨(c - 2 - d).toNat, ?_⟩, hd.2⟩
    have : d ≤ c - 2 := not_lt.1 fun h' => hd.2 (h d h')
    simp only
    lia

/-- The sum over all degrees of numbers `b i` that are sums of values of finitely many functions
with finite supports. -/
theorem finsum_eq_one_add_sum {κ : Type*} [Fintype κ] {c : κ → ℤ} {t : κ → ℤ → ℕ} {b : ℕ → ℕ}
    (h₁ : ∀ x d, d < -1 → t x d = 0) (h₂ : ∀ x d, c x - 2 < d → t x d = 0)
    (hb : ∀ i : ℕ, b i = (if i = 0 then 1 else 0) + ∑ x, t x (c x - i - 2)) :
    (Function.support b).Finite ∧ ∑ᶠ i, b i = 1 + ∑ x, ∑ᶠ d, t x d := by
  have hf : ∀ x, (Function.support fun i : ℕ => t x (c x - i - 2)).Finite := fun x => by
    refine (Set.finite_Iic (c x - 1).toNat).subset fun i hi => ?_
    have : -1 ≤ c x - i - 2 := not_lt.1 fun h => hi (h₁ x _ h)
    rw [mem_Iic]
    lia
  have h₀ : (Function.support fun i : ℕ => if i = 0 then 1 else 0).Finite :=
    (Set.finite_singleton 0).subset fun i hi => by
      by_contra h
      exact hi (ite_eq_right h)
  have hs : (Function.support fun i : ℕ => ∑ x, t x (c x - i - 2)).Finite := by
    refine (Set.finite_iUnion hf).subset fun i hi => ?_
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    exact mem_iUnion.2 ⟨x, hx⟩
  have hb' : b = fun i : ℕ => (if i = 0 then 1 else 0) + ∑ x, t x (c x - i - 2) := funext hb
  rw [hb']
  refine ⟨(h₀.union hs).subset (Function.support_add _ _), ?_⟩
  rw [finsum_add_distrib h₀ hs, finsum_eq_single _ 0 fun i hi => ite_eq_right hi, ite_eq_left rfl,
    finsum_sum_comm _ _ fun x _ => hf x]
  exact congrArg (1 + ·) (Finset.sum_congr rfl fun x _ => finsum_natCast_sub (h₂ x))

end Ranks

/-! ### Reduced Betti numbers of the intervals -/

section Finite

/-- The reduced homology of a simplicial set with finitely many nondegenerate simplices is finitely
generated over a Noetherian ring. -/
theorem finite_augCellHomology (R : Type) [Ring R] [IsNoetherianRing R] (X : SSet.{0}) [X.Finite]
    (d : ℤ) : Module.Finite R (augCellHomology R R X d) := by
  by_cases hd : d < -1
  · have := subsingleton_augCellHomology_of_lt R R X hd
    infer_instance
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d + 1 by lia)
  have : Module.Finite R ((augCellChains R R X).X n) := by
    cases n with
    | zero => exact inferInstanceAs (Module.Finite R R)
    | succ n => exact finite_normalizedChains R X n
  exact Module.Finite.equiv (augCellHomologyNatEquiv R R X hn).symm

end Finite

section Arrangement

variable {ι k V : Type} [Ring k] [Algebra ℝ k] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Module k V] [IsScalarTower ℝ k V] [Finite ι] [FiniteDimensional ℝ V] (A : ι → Submodule k V)

/-- The order complex of an open interval `(0̂, x)` of the intersection lattice of a finite family
is finite. -/
instance finite_nerve_lowerInterval (x : IntersectionLattice A) :
    (nerve (Ioo ⊥ x)).Finite :=
  finite_nerve_of_isAcyclicCat (Ioo ⊥ x)

omit [FiniteDimensional ℝ V] [Finite ι] in
/-- The complement of a finite family of proper subspaces is not empty. -/
theorem nonempty_arrangementComplement [Finite ι] (h : ∀ i, A i ≠ ⊤) :
    Nonempty (arrangementComplement A) := by
  rw [← complement_arrangementFlatSystem A h]
  exact (arrangementFlatSystem A).nonempty_complement

/-- The chains of the open interval `(0̂, x)` of the intersection lattice have at most
`codim_ℝ(x) - 1` elements. -/
theorem nonDegenerate_lowerInterval_eq_empty (x : IntersectionLattice A) {n : ℕ}
    (hn : realCodim A x < n + 2) : (nerve (Ioo ⊥ x)).nonDegenerate n = ∅ := by
  refine eq_empty_of_forall_notMem fun s hs => ?_
  have hs' : StrictMono s.obj := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono s).1 hs
  let e := dualIooEquiv A (OrderDual.ofDual x)
  have hm : StrictMono fun i => e.symm (s.obj i) := e.symm.strictMono.comp hs'
  have h := (arrangementFlatSystem A).lt_codim_of_mem_nonDegenerate
    ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono
      (n := n) (hm.monotone.functor : (nerve (Ioo (OrderDual.ofDual x) ⊤)ᵒᵈ) _⦋n⦌)).2 hm)
  rw [codim_arrangementFlatSystem] at h
  exact absurd hn (not_lt.2 h)

/-- **The reduced Betti numbers over a field** of the order complex of the open interval `(0̂, x)`
of the intersection lattice, in the degrees `d ∈ ℤ`. -/
def lowerIntervalBetti (F : Type) [Field F] (x : IntersectionLattice A) (d : ℤ) : ℕ :=
  finrank F (augCellHomology F F (nerve (Ioo ⊥ x)) d)

/-- **The reduced integral Betti numbers** of the order complex of the open interval `(0̂, x)` of
the intersection lattice, in the degrees `d ∈ ℤ`: the ranks of the reduced cohomology groups. -/
def lowerIntervalRank (x : IntersectionLattice A) (d : ℤ) : ℕ :=
  finrank ℤ (augCellCohomology ℤ ℤ (nerve (Ioo ⊥ x)) d)

variable (F : Type) [Field F]

/-- **The Betti numbers of the complement over a field**: `b_i(M) = ∑_{x > 0̂} β̃_{codim_ℝ(x)-i-2}`,
where `β̃` are the reduced Betti numbers of the open interval `(0̂, x)`, with one further summand
`1` for `i = 0`. -/
theorem bettiNumber_arrangementComplement_eq [Fintype {x : IntersectionLattice A // x ≠ ⊥}]
    (h : ∀ i, A i ≠ ⊤) (i : ℕ) :
    bettiNumber F (arrangementComplement A) i = (if i = 0 then 1 else 0) +
      ∑ x : {x : IntersectionLattice A // x ≠ ⊥},
        lowerIntervalBetti A F x.1 ((realCodim A x.1 : ℤ) - i - 2) := by
  let Y := TopCat.toSSet.obj (TopCat.of (arrangementComplement A))
  have hfin : ∀ (x : {x : IntersectionLattice A // x ≠ ⊥}) d,
      Module.Finite F (augCellHomology F F (nerve (Ioo ⊥ x.1)) d) :=
    fun x d => finite_augCellHomology F _ d
  obtain ⟨e⟩ := nonempty_reducedCohomology_equiv_of_ne_top A h F F i
  have h₁ : bettiNumber F (arrangementComplement A) i =
      finrank F ((cellCochains F F Y ⊥).homology i) := by
    rw [bettiNumber_def]
    exact (finrank_cellCochains_homology F Y i).symm
  have h₂ : finrank F (augCellCohomology F F Y i) = ∑ x : {x : IntersectionLattice A // x ≠ ⊥},
      lowerIntervalBetti A F x.1 ((realCodim A x.1 : ℤ) - i - 2) :=
    e.finrank_eq.trans (finrank_pi_of_isDomain F _)
  have h₃ : Module.Finite F (augCellCohomology F F Y i) := Module.Finite.equiv e.symm
  rw [h₁, ← h₂]
  cases i with
  | zero =>
    have : Nonempty (Y _⦋0⦌) :=
      (nonempty_arrangementComplement A h).map (TopCat.toSSetObj₀Equiv (X := TopCat.of _)).symm
    obtain ⟨f⟩ := nonempty_cellCohomology_zero_equiv F F Y
    have h₄ : Module.Finite F (augCellCohomology F F Y 0) := h₃
    rw [ite_eq_left rfl, f.finrank_eq, finrank_prod_of_isDomain, finrank_self, add_comm]
    rfl
  | succ i =>
    rw [ite_eq_right (Nat.succ_ne_zero i), zero_add]
    exact (augCellCohomologyEquivOfPos F F Y (d := ((i + 1 : ℕ) : ℤ))
      (by push_cast; rfl)).finrank_eq.symm

/-- The elements `x > 0̂` of the intersection lattice have positive codimension. -/
theorem realCodim_pos {x : IntersectionLattice A} (hx : x ≠ ⊥) : 0 < realCodim A x := by
  have h := (arrangementFlatSystem A).codim_pos (bot_lt_iff_ne_bot.2 hx :
    OrderDual.ofDual x < (⊤ : intersections A))
  exact h.trans_eq (codim_arrangementFlatSystem A (OrderDual.ofDual x))

/-- The reduced Betti numbers of the interval `(0̂, x)` vanish in the degrees less than `-1` and in
the degrees greater than `codim_ℝ(x) - 2`. -/
theorem lowerIntervalBetti_eq_zero {x : IntersectionLattice A} (hx : x ≠ ⊥) {d : ℤ}
    (h : d < -1 ∨ (realCodim A x : ℤ) - 2 < d) : lowerIntervalBetti A F x d = 0 := by
  have hc := realCodim_pos A hx
  have : Subsingleton (augCellHomology F F (nerve (Ioo ⊥ x)) d) := by
    by_cases h' : d < -1
    · exact subsingleton_augCellHomology_of_lt F F _ h'
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (a := d) (by lia)
      exact subsingleton_augCellHomology_of_nonDegenerate_eq_empty F F _ rfl
        (nonDegenerate_lowerInterval_eq_empty A x (by lia))
  exact finrank_zero_of_subsingleton

/-- **The sum of the Betti numbers of the complement over a field**: only finitely many Betti
numbers are different from zero, and their sum is `1 + ∑_{x > 0̂} ∑_d β̃_d(Δ(0̂, x))`. -/
theorem finsum_bettiNumber_arrangementComplement
    [Fintype {x : IntersectionLattice A // x ≠ ⊥}] (h : ∀ i, A i ≠ ⊤) :
    (Function.support fun i => bettiNumber F (arrangementComplement A) i).Finite ∧
      ∑ᶠ i, bettiNumber F (arrangementComplement A) i =
        1 + ∑ x : {x : IntersectionLattice A // x ≠ ⊥}, ∑ᶠ d, lowerIntervalBetti A F x.1 d :=
  finsum_eq_one_add_sum (fun x _ hd => lowerIntervalBetti_eq_zero A F x.2 (.inl hd))
    (fun x _ hd => lowerIntervalBetti_eq_zero A F x.2 (.inr hd))
    (bettiNumber_arrangementComplement_eq A F h)

/-! ### Ranks of the integral homology -/

/-- The reduced integral Betti numbers of the interval `(0̂, x)` vanish in the degrees less than
`-1` and in the degrees greater than `codim_ℝ(x) - 2`. -/
theorem lowerIntervalRank_eq_zero {x : IntersectionLattice A} (hx : x ≠ ⊥) {d : ℤ}
    (h : d < -1 ∨ (realCodim A x : ℤ) - 2 < d) : lowerIntervalRank A x d = 0 := by
  have hc := realCodim_pos A hx
  have : Subsingleton (augCellCohomology ℤ ℤ (nerve (Ioo ⊥ x)) d) := by
    by_cases h' : d < -1
    · exact subsingleton_augCellCohomology_of_lt ℤ ℤ _ h'
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (a := d) (by lia)
      have : IsEmpty (CellsOutside (⊥ : (nerve (Ioo ⊥ x)).Subcomplex) n) := ⟨fun σ =>
        (nonDegenerate_lowerInterval_eq_empty A x (n := n) (by lia)).le σ.2.1⟩
      have h₁ : Subsingleton ((augCellCochains ℤ ℤ (nerve (Ioo ⊥ x))).X (n + 1)) :=
        subsingleton_cellCochains_X ℤ ℤ ⊥ n
      have h₂ : Subsingleton ((augCellCochains ℤ ℤ (nerve (Ioo ⊥ x))).homology (n + 1)) :=
        subsingleton_homology_of_exact _ rfl rfl fun x _ => ⟨0, Subsingleton.elim _ _⟩
      exact (augCellCohomologyNatEquiv ℤ ℤ _ (n := n + 1)
        (by push_cast; lia)).injective.subsingleton
  exact finrank_zero_of_subsingleton

/-- **The integral Betti numbers of the complement**: the rank of `H_i(M; ℤ)` is the sum over
`x > 0̂` of the ranks of the reduced cohomology groups of the open intervals `(0̂, x)` in degree
`codim_ℝ(x) - i - 2`, with one further summand `1` for `i = 0`. -/
theorem bettiNumber_int_arrangementComplement_eq [Fintype {x : IntersectionLattice A // x ≠ ⊥}]
    (h : ∀ i, A i ≠ ⊤) (i : ℕ) :
    bettiNumber ℤ (arrangementComplement A) i = (if i = 0 then 1 else 0) +
      ∑ x : {x : IntersectionLattice A // x ≠ ⊥},
        lowerIntervalRank A x.1 ((realCodim A x.1 : ℤ) - i - 2) := by
  have hfin : ∀ x : {x : IntersectionLattice A // x ≠ ⊥},
      Module.Finite ℤ (lowerIntervalCohomology A x.1 i) :=
    fun x => finite_augCellCohomology (R := ℤ) (nerve (Ioo ⊥ x.1)) _
  let _ : Module ℤ (∀ x : {x : IntersectionLattice A // x ≠ ⊥}, lowerIntervalCohomology A x.1 i) :=
    Pi.module _ _ _
  have h₂ : finrank ℤ (∀ x : {x : IntersectionLattice A // x ≠ ⊥},
      lowerIntervalCohomology A x.1 i) = ∑ x : {x : IntersectionLattice A // x ≠ ⊥},
        lowerIntervalRank A x.1 ((realCodim A x.1 : ℤ) - i - 2) :=
    finrank_pi_of_isDomain ℤ _
  rw [← h₂, bettiNumber_def]
  cases i with
  | zero =>
    obtain ⟨e⟩ := nonempty_homology_zero_arrangementComplement_equiv A h
    rw [ite_eq_left rfl, ← finrank_self ℤ, ← finrank_prod_of_isDomain]
    exact finrank_int_eq_of_addEquiv e
  | succ i =>
    obtain ⟨e⟩ := nonempty_homology_arrangementComplement_equiv A h (Nat.succ_pos i)
    rw [ite_eq_right (Nat.succ_ne_zero i), zero_add]
    exact finrank_int_eq_of_addEquiv e

/-- **The sum of the integral Betti numbers of the complement**: only finitely many Betti numbers
are different from zero, and their sum is `1 + ∑_{x > 0̂} ∑_d rk H̃^d(Δ(0̂, x))`. -/
theorem finsum_bettiNumber_int_arrangementComplement
    [Fintype {x : IntersectionLattice A // x ≠ ⊥}] (h : ∀ i, A i ≠ ⊤) :
    (Function.support fun i => bettiNumber ℤ (arrangementComplement A) i).Finite ∧
      ∑ᶠ i, bettiNumber ℤ (arrangementComplement A) i =
        1 + ∑ x : {x : IntersectionLattice A // x ≠ ⊥}, ∑ᶠ d, lowerIntervalRank A x.1 d :=
  finsum_eq_one_add_sum (fun x _ hd => lowerIntervalRank_eq_zero A x.2 (.inl hd))
    (fun x _ hd => lowerIntervalRank_eq_zero A x.2 (.inr hd))
    (bettiNumber_int_arrangementComplement_eq A h)

end Arrangement

/-! ### Arrangements with isomorphic intersection lattices -/

section Lattice

variable {ι k V : Type} [Ring k] [Algebra ℝ k] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Module k V] [IsScalarTower ℝ k V] [Finite ι] [FiniteDimensional ℝ V] {A : ι → Submodule k V}
  {ι' k' V' : Type} [Ring k'] [Algebra ℝ k'] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [Module k' V'] [IsScalarTower ℝ k' V'] [Finite ι'] [FiniteDimensional ℝ V']
  {A' : ι' → Submodule k' V'}

/-- An isomorphism of intersection lattices restricts to the open intervals `(0̂, x)`. -/
def lowerIntervalIso (e : IntersectionLattice A ≃o IntersectionLattice A')
    (x : IntersectionLattice A) : Ioo ⊥ x ≃o Ioo ⊥ (e x) where
  toFun y := ⟨e y.1, by simpa using e.lt_iff_lt.2 y.2.1, e.lt_iff_lt.2 y.2.2⟩
  invFun y := ⟨e.symm y.1, by simpa using e.symm.lt_iff_lt.2 y.2.1,
    by simpa using e.symm.lt_iff_lt.2 y.2.2⟩
  left_inv y := Subtype.ext (e.symm_apply_apply _)
  right_inv y := Subtype.ext (e.apply_symm_apply _)
  map_rel_iff' := e.le_iff_le

/-- An isomorphism of intersection lattices restricts to the elements different from `0̂`. -/
def neBotEquiv (e : IntersectionLattice A ≃o IntersectionLattice A') :
    {x : IntersectionLattice A // x ≠ ⊥} ≃ {x : IntersectionLattice A' // x ≠ ⊥} :=
  e.toEquiv.subtypeEquiv fun _ => (map_eq_bot_iff e).not.symm

/-- **The sum of the Betti numbers of the complement depends only on the intersection lattice**,
over every field. -/
theorem finsum_bettiNumber_eq_of_orderIso (e : IntersectionLattice A ≃o IntersectionLattice A')
    (h : ∀ i, A i ≠ ⊤) (h' : ∀ i, A' i ≠ ⊤) (F : Type) [Field F] :
    ∑ᶠ i, bettiNumber F (arrangementComplement A) i =
      ∑ᶠ i, bettiNumber F (arrangementComplement A') i := by
  have := Fintype.ofFinite {x : IntersectionLattice A // x ≠ ⊥}
  have := Fintype.ofFinite {x : IntersectionLattice A' // x ≠ ⊥}
  rw [(finsum_bettiNumber_arrangementComplement A F h).2,
    (finsum_bettiNumber_arrangementComplement A' F h').2]
  refine congrArg (1 + ·) (Fintype.sum_equiv (neBotEquiv e) _ _ fun x => finsum_congr fun d =>
    (augCellHomologyNerveEquiv F F (lowerIntervalIso e x.1) d).finrank_eq)

/-- The sum of the ranks of the integral homology groups of the complement depends only on the
intersection lattice. -/
theorem finsum_bettiNumber_int_eq_of_orderIso
    (e : IntersectionLattice A ≃o IntersectionLattice A')
    (h : ∀ i, A i ≠ ⊤) (h' : ∀ i, A' i ≠ ⊤) :
    ∑ᶠ i, bettiNumber ℤ (arrangementComplement A) i =
      ∑ᶠ i, bettiNumber ℤ (arrangementComplement A') i := by
  have := Fintype.ofFinite {x : IntersectionLattice A // x ≠ ⊥}
  have := Fintype.ofFinite {x : IntersectionLattice A' // x ≠ ⊥}
  rw [(finsum_bettiNumber_int_arrangementComplement A h).2,
    (finsum_bettiNumber_int_arrangementComplement A' h').2]
  refine congrArg (1 + ·) (Fintype.sum_equiv (neBotEquiv e) _ _ fun x => finsum_congr fun d =>
    (augCellCohomologyEquivOfIso ℤ ℤ
    (AcyclicCat.nerveIsoOfEquivalence (lowerIntervalIso e x.1).equivalence) d).finrank_eq.symm)

end Lattice

/-! ### Complexification -/

section Complexify

variable {ι κ : Type} [Finite ι] [Fintype κ] (A : ι → Submodule ℝ (κ → ℝ))

/-- The Betti numbers of an empty space are zero. -/
theorem bettiNumber_of_isEmpty (R : Type) [Ring R] [Nontrivial R] (Y : Type) [TopologicalSpace Y]
    [IsEmpty Y] (i : ℕ) : bettiNumber R Y i = 0 := by
  let X := TopCat.toSSet.obj (TopCat.of Y)
  have : IsEmpty (X _⦋0⦌) := ⟨fun s => isEmptyElim (TopCat.toSSetObj₀Equiv s : Y)⟩
  have := isEmpty_simplices_of_isEmpty X i
  let C := X.normalizedChainComplex (ModuleCat.of R R)
  have h₁ : Subsingleton (C.X i) := by
    have h' : (LinearMap.id : C.X i →ₗ[R] C.X i) = 0 :=
      cellChains_hom_ext fun σ _ => isEmptyElim σ
    exact ⟨fun x y => (LinearMap.congr_fun h' x).trans (LinearMap.congr_fun h' y).symm⟩
  have h₂ : Subsingleton (C.homology i) :=
    subsingleton_homology_of_exact _ rfl rfl fun x _ => ⟨0, Subsingleton.elim _ _⟩
  rw [bettiNumber_def]
  exact (asIso (homologyMap (X.toNormalizedChainComplex
    (ModuleCat.of R R)) i)).toLinearEquiv.finrank_eq.trans finrank_zero_of_subsingleton

omit [Fintype κ] in
/-- The complexification of a subspace is the whole space only for the whole space. -/
theorem complexify_eq_top_iff {K : Submodule ℝ (κ → ℝ)} : complexify K = ⊤ ↔ K = ⊤ := by
  have h : complexify (⊤ : Submodule ℝ (κ → ℝ)) = ⊤ := top_le_iff.1 fun _ _ => ⟨trivial, trivial⟩
  refine ⟨fun hK => top_le_iff.1 (complexify_le_iff.1 ?_), fun hK => hK ▸ h⟩
  rw [hK]
  exact le_top

/-- **Proposition**: the sum of the Betti numbers of the complement of a real arrangement is equal
to the sum of the Betti numbers of the complement of its complexification, over every field. -/
theorem finsum_bettiNumber_complexify (F : Type) [Field F] :
    ∑ᶠ i, bettiNumber F (arrangementComplement A) i =
      ∑ᶠ i, bettiNumber F (arrangementComplement fun j => complexify (A j)) i := by
  by_cases h : ∀ j, A j ≠ ⊤
  · exact finsum_bettiNumber_eq_of_orderIso (intersectionLatticeComplexifyIso A) h
      (fun j => complexify_eq_top_iff.not.2 (h j)) F
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have h₁ : IsEmpty (arrangementComplement A) := ⟨fun v =>
      mem_arrangementComplement.1 v.2 j (hj ▸ Submodule.mem_top)⟩
    have h₂ : IsEmpty (arrangementComplement fun j => complexify (A j)) := ⟨fun v =>
      mem_arrangementComplement.1 v.2 j (complexify_eq_top_iff.2 hj ▸ Submodule.mem_top)⟩
    simp only [bettiNumber_of_isEmpty]

/-- The sum of the ranks of the integral homology groups of the complement of a real arrangement is
equal to the one for its complexification. -/
theorem finsum_bettiNumber_int_complexify :
    ∑ᶠ i, bettiNumber ℤ (arrangementComplement A) i =
      ∑ᶠ i, bettiNumber ℤ (arrangementComplement fun j => complexify (A j)) i := by
  by_cases h : ∀ j, A j ≠ ⊤
  · exact finsum_bettiNumber_int_eq_of_orderIso (intersectionLatticeComplexifyIso A) h
      (fun j => complexify_eq_top_iff.not.2 (h j))
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have h₁ : IsEmpty (arrangementComplement A) := ⟨fun v =>
      mem_arrangementComplement.1 v.2 j (hj ▸ Submodule.mem_top)⟩
    have h₂ : IsEmpty (arrangementComplement fun j => complexify (A j)) := ⟨fun v =>
      mem_arrangementComplement.1 v.2 j (complexify_eq_top_iff.2 hj ▸ Submodule.mem_top)⟩
    simp only [bettiNumber_of_isEmpty]

end Complexify

end TopComb
