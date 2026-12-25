module

public import TopComb.ConfigurationProducts.Decomposables
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.Multiset

/-!
# The homology ring of the unordered configurations is a polynomial ring

Let `d = k + 2 ≥ 2` and let `T_d = ⨁_{n ≥ 0} H_*(C_d(n)/𝔖_n; 𝔽₂)` be the ring `CubesRing k`, with
the product given by the structural map of the little cubes operad. The generators are indexed by
the sequences `I = (1 ≤ i₁ ≤ ⋯ ≤ i_s ≤ d - 1)`, `s ≥ 0`, of weight `2 ^ s` and degree
`i₁ + 2 i₂ + ⋯ + 2^{s-1} i_s`.

**Theorem** (`exists_polynomialRing`; Theorem 4.18 of the source). There are classes
`q_I ∈ H_{deg I}(C_d(2^s)/𝔖_{2^s}; 𝔽₂)` such that the homomorphism of algebras
`𝔽₂[X_I] → T_d`, `X_I ↦ q_I`, is an isomorphism. The empty sequence corresponds to the generator
of `H₀(C_d(1)/𝔖_1)`.

* `injective_aeval_of_surjective`: in a graded algebra, a surjective homomorphism from a polynomial
  ring with homogeneous values on the variables is injective, if in every degree the number of
  monomials is at most the dimension;
* `finrank_eq_card_monomials`: the dimension of `H_i(C_d(n)/𝔖_n; 𝔽₂)` is the number of the monomials
  of weight `n` and degree `i`.

The images of the variables are not identified here with the values of homology operations. See
Section 4.3.2 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Module
open TopComb.Height
open TopComb.ConfigurationCells

namespace TopComb.ConfigurationProducts

/-! ### Polynomial rings and dimensions -/

/-- **A criterion for polynomial rings.** Let `A` be a commutative algebra over a field `K` with
subspaces given by injections `ι j : V j → A` and projections `π j : A → V j`. Let `q : σ → A` be
a family such that every monomial `q^m` is the image of an element of `V (w m)`. If the
homomorphism `K[X_s] → A`, `X_s ↦ q s`, is surjective, and if for every `j` there are only finitely
many monomials with `w m = j`, and at most `dim V j`, then this homomorphism is injective. -/
theorem injective_aeval_of_surjective {K A σ J : Type*} [Field K] [CommRing A] [Algebra K A]
    {V : J → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)] (ι : ∀ j, V j →ₗ[K] A)
    (π : ∀ j, A →ₗ[K] V j) (hπ : ∀ j v, π j (ι j v) = v)
    (hπ' : ∀ j j', j ≠ j' → ∀ v, π j' (ι j v) = 0) (q : σ → A) (w : (σ →₀ ℕ) → J)
    (hq : ∀ m, ∃ v, MvPolynomial.aeval q (MvPolynomial.monomial m (1 : K)) = ι (w m) v)
    (hsurj : Function.Surjective (MvPolynomial.aeval (R := K) q))
    (hfin : ∀ j, Finite {m // w m = j}) (hcard : ∀ j, Nat.card {m // w m = j} ≤ finrank K (V j)) :
    Function.Injective (MvPolynomial.aeval (R := K) q) := by
  classical
  choose v hv using hq
  let u (j : J) (m : {m // w m = j}) : V j := π j (ι (w m.1) (v m.1))
  have (j : J) : Fintype {m // w m = j} := .ofFinite _
  have key (j : J) (p : MvPolynomial σ K) : π j (MvPolynomial.aeval q p) =
      ∑ m : {m // w m = j}, p.coeff m.1 • u j m := by
    let g : MvPolynomial σ K →ₗ[K] V j := ∑ m : {m // w m = j},
      (MvPolynomial.lcoeff K m.1).smulRight (u j m)
    have h : π j ∘ₗ (MvPolynomial.aeval q).toLinearMap = g := by
      refine MvPolynomial.linearMap_ext fun m ↦ LinearMap.ext_ring ?_
      change π j (MvPolynomial.aeval q (MvPolynomial.monomial m 1)) = g (MvPolynomial.monomial m 1)
      have h1 : g (MvPolynomial.monomial m 1) = ∑ m' : {m // w m = j},
          (if m = m'.1 then (1 : K) else 0) • u j m' := by
        simp only [g, LinearMap.sum_apply, LinearMap.smulRight_apply, MvPolynomial.lcoeff_apply,
          MvPolynomial.coeff_monomial]
      rw [h1, hv]
      by_cases hm : w m = j
      · rw [Finset.sum_eq_single ⟨m, hm⟩ (fun m' _ h2 ↦ by
          rw [ite_eq_right fun h3 ↦ h2 (Subtype.ext h3.symm), zero_smul])
          fun h2 ↦ absurd (Finset.mem_univ _) h2, ite_eq_left rfl, one_smul]
      · rw [hπ' _ _ hm, Finset.sum_eq_zero fun m' _ ↦ by
          rw [ite_eq_right fun h3 ↦ hm ((congrArg w h3).trans m'.2), zero_smul]]
    refine (LinearMap.congr_fun h p).trans ?_
    simp only [g, LinearMap.sum_apply, LinearMap.smulRight_apply, MvPolynomial.lcoeff_apply]
  have hspan (j : J) : ⊤ ≤ Submodule.span K (Set.range (u j)) := fun x _ ↦ by
    obtain ⟨p, hp⟩ := hsurj (ι j x)
    rw [← hπ j x, ← hp, key]
    exact Submodule.sum_mem _ fun m _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  have hli (j : J) : LinearIndependent K (u j) := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank (hspan j) (le_antisymm ?_ ?_)
    · exact Nat.card_eq_fintype_card.symm.trans_le (hcard j)
    · have h1 := finrank_range_le_card (R := K) (u j)
      rwa [Set.finrank, top_unique (hspan j), finrank_top] at h1
  refine (injective_iff_map_eq_zero _).2 fun p hp ↦ MvPolynomial.ext _ _ fun m ↦ ?_
  have h1 := key (w m) p
  rw [hp, map_zero] at h1
  exact Fintype.linearIndependent_iff.1 (hli (w m)) (fun m ↦ p.coeff m.1) h1.symm ⟨m, rfl⟩

variable {k : ℕ}

/-! ### Monomials -/

/-- The bidegree `(2 ^ s, i₁ + 2 i₂ + ⋯ + 2^{s-1} i_s)` of the variable that belongs to the sequence
`i₁ ≤ ⋯ ≤ i_s`. -/
def sequenceBidegree (I : IndexSequence k) : ℕ × ℕ := (2 ^ I.1.length, lowerDegree I.1)

/-- The bidegree of a monomial. -/
def monomialBidegree (k : ℕ) : (IndexSequence k →₀ ℕ) →+ ℕ × ℕ := Finsupp.weight sequenceBidegree

@[simp] theorem monomialBidegree_single (I : IndexSequence k) :
    monomialBidegree k (Finsupp.single I 1) = sequenceBidegree I := by
  rw [monomialBidegree, Finsupp.weight_single, one_smul]

theorem monomialBidegree_eq (m : IndexSequence k →₀ ℕ) : monomialBidegree k m =
    ((m.toMultiset.map fun I ↦ 2 ^ I.1.length).sum,
      (m.toMultiset.map fun I ↦ lowerDegree I.1).sum) := by
  let g : (IndexSequence k →₀ ℕ) →+ ℕ × ℕ := (Multiset.sumAddMonoidHom.comp
    ((Multiset.mapAddMonoidHom fun I : IndexSequence k ↦ 2 ^ I.1.length).comp
      Finsupp.toMultiset)).prod (Multiset.sumAddMonoidHom.comp
        ((Multiset.mapAddMonoidHom fun I : IndexSequence k ↦ lowerDegree I.1).comp
          Finsupp.toMultiset))
  have h : monomialBidegree k = g := by
    ext I <;> simp [monomialBidegree, g, sequenceBidegree, Finsupp.weight_single]
  exact DFunLike.congr_fun h m

/-- The monomials of bidegree `(n, i)`, as multisets of sequences. -/
def monomialMultiset (n i : ℕ) (m : {m // monomialBidegree k m = (n, i)}) : IndexMonomial k n i :=
  ⟨m.1.toMultiset, congrArg Prod.fst ((monomialBidegree_eq m.1).symm.trans m.2),
    congrArg Prod.snd ((monomialBidegree_eq m.1).symm.trans m.2)⟩

theorem monomialMultiset_bijective (n i : ℕ) :
    Function.Bijective (monomialMultiset (k := k) n i) := by
  classical
  refine ⟨fun m m' h ↦ Subtype.ext ?_, fun ⟨s, h1, h2⟩ ↦ ?_⟩
  · rw [← m.1.toMultiset_toFinsupp, ← m'.1.toMultiset_toFinsupp]
    exact congrArg Multiset.toFinsupp (congrArg Subtype.val h)
  · obtain ⟨m, rfl⟩ : ∃ m : IndexSequence k →₀ ℕ, m.toMultiset = s :=
      ⟨_, Multiset.toFinsupp_toMultiset s⟩
    exact ⟨⟨m, (monomialBidegree_eq m).trans (Prod.ext h1 h2)⟩, rfl⟩

/-- **The dimension of `H_i(C_d(n)/𝔖_n; 𝔽₂)`** is the number of the monomials of bidegree
`(n, i)`. -/
theorem finrank_eq_card_monomials (n i : ℕ) :
    finrank F (HomologyGroup (UnorderedCubes (Fin (k + 1)) n) i) =
      Nat.card {m // monomialBidegree k m = (n, i)} :=
  (finrank_homology_cubes k n i).trans
    (Nat.card_congr (Equiv.ofBijective _ (monomialMultiset_bijective n i))).symm

/-! ### The homomorphism from the polynomial ring -/

variable (q : ∀ I : IndexSequence (k + 1),
  HomologyGroup (UnorderedCubes (Fin (k + 2)) (2 ^ I.1.length)) (lowerDegree I.1))

/-- The homomorphism of algebras `𝔽₂[X_I] → T_d`, `X_I ↦ q_I`. -/
def polynomialMap : MvPolynomial (IndexSequence (k + 1)) F →ₐ[F] CubesRing k :=
  MvPolynomial.aeval fun I ↦ bidegreeClass k _ _ (q I)

@[simp] theorem polynomialMap_X (I : IndexSequence (k + 1)) :
    polynomialMap q (.X I) = bidegreeClass k _ _ (q I) := MvPolynomial.aeval_X _ I

/-- **The homomorphism respects the two gradings.** -/
theorem exists_polynomialMap_monomial (m : IndexSequence (k + 1) →₀ ℕ) :
    ∃ v, polynomialMap q (.monomial m 1) =
      bidegreeClass k (monomialBidegree (k + 1) m).1 (monomialBidegree (k + 1) m).2 v := by
  have hadd (m m' : IndexSequence (k + 1) →₀ ℕ)
      (h : ∃ v, polynomialMap q (.monomial m 1) =
        bidegreeClass k (monomialBidegree (k + 1) m).1 (monomialBidegree (k + 1) m).2 v)
      (h' : ∃ v, polynomialMap q (.monomial m' 1) =
        bidegreeClass k (monomialBidegree (k + 1) m').1 (monomialBidegree (k + 1) m').2 v) :
      ∃ v, polynomialMap q (.monomial (m + m') 1) = bidegreeClass k
        (monomialBidegree (k + 1) (m + m')).1 (monomialBidegree (k + 1) (m + m')).2 v := by
    obtain ⟨v, hv⟩ := h
    obtain ⟨v', hv'⟩ := h'
    have h1 : MvPolynomial.monomial (m + m') (1 : F) = .monomial m 1 * .monomial m' 1 := by
      rw [MvPolynomial.monomial_mul_monomial, one_mul]
    rw [h1, map_mul, hv, hv', bidegreeClass_mul (halfPair Set.univ), map_add]
    exact ⟨_, rfl⟩
  have hzero : ∃ v, polynomialMap q (.monomial 0 1) = bidegreeClass k
      (monomialBidegree (k + 1) 0).1 (monomialBidegree (k + 1) 0).2 v := by
    rw [map_zero]
    exact ⟨pointClass (UnorderedCubes (Fin (k + 2)) 0),
      (map_one (polynomialMap q)).trans bidegreeClass_pointClass.symm⟩
  induction m using Finsupp.induction_linear with
  | zero =>
    exact hzero
  | add m m' h h' => exact hadd m m' h h'
  | single I c =>
    induction c with
    | zero =>
      rw [Finsupp.single_zero]
      exact hzero
    | succ c ih =>
      rw [Finsupp.single_add]
      refine hadd _ _ ih ?_
      rw [monomialBidegree_single]
      exact ⟨q I, polynomialMap_X q I⟩

/-- The classes `q_I` generate the homology groups together with the decomposable classes. -/
def GeneratesIndecomposables : Prop :=
  ∀ n i, 1 ≤ n → decomposables k n i ⊔ Submodule.span F {w | ∃ I, bidegreeClass k n i w =
    bidegreeClass k _ _ (q I)} = ⊤

variable {q}

/-- If the classes `q_I` generate the homology groups together with the decomposable classes, then
they generate the ring `T_d`. -/
theorem polynomialMap_surjective (hq : GeneratesIndecomposables q) :
    Function.Surjective (polynomialMap q) := by
  let S := (polynomialMap q).range
  have key (n : ℕ) : ∀ i u, bidegreeClass k n i u ∈ S := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro i u
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h : hcls i u = evalRing 1 (hcls i u) • cubesUnit k := eq_smul_pointClass _
      change ofCubes k 0 (hcls i u) ∈ S
      rw [h, map_smul, ofCubes_cubesUnit]
      exact S.smul_mem S.one_mem _
    · have h : decomposables k n i ⊔ Submodule.span F {w | ∃ I, bidegreeClass k n i w =
          bidegreeClass k _ _ (q I)} ≤ S.toSubmodule.comap (bidegreeClass k n i) := by
        refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
        · rintro w ⟨a, b, p, r, u, v, ha, hb, h, hw⟩
          change bidegreeClass k n i w ∈ S
          rw [hw]
          exact S.mul_mem (ih a (by omega) p u) (ih b (by omega) r v)
        · rintro w ⟨I, hw⟩
          exact ⟨.X I, (polynomialMap_X q I).trans hw.symm⟩
      exact h (hq n i hn ▸ Submodule.mem_top)
  exact fun x ↦ mem_of_bidegreeClass_mem (S := S.toSubmodule) key x

/-- **If the classes `q_I` generate the homology groups together with the decomposable classes, then
`𝔽₂[X_I] → T_d`, `X_I ↦ q_I`, is an isomorphism.** -/
theorem polynomialMap_bijective (hq : GeneratesIndecomposables q) :
    Function.Bijective (polynomialMap q) := by
  refine ⟨?_, polynomialMap_surjective hq⟩
  refine injective_aeval_of_surjective (J := ℕ × ℕ)
    (V := fun j ↦ HomologyGroup (UnorderedCubes (Fin (k + 2)) j.1) j.2)
    (fun j ↦ bidegreeClass k j.1 j.2) (fun j ↦ bidegreePart k j.1 j.2)
    (fun j v ↦ bidegreePart_bidegreeClass _ _ v)
    (fun j j' h v ↦ bidegreePart_bidegreeClass_of_ne h v) _ (monomialBidegree (k + 1))
    (exists_polynomialMap_monomial q) (polynomialMap_surjective hq) (fun j ↦ ?_) fun j ↦ ?_
  · exact .of_injective _ (monomialMultiset_bijective j.1 j.2).1
  · exact (finrank_eq_card_monomials (k := k + 1) j.1 j.2).ge

variable (k) in
/-- There are classes `q_I` that generate the homology groups together with the decomposable
classes. -/
theorem exists_generatesIndecomposables : ∃ q : ∀ I : IndexSequence (k + 1),
    HomologyGroup (UnorderedCubes (Fin (k + 2)) (2 ^ I.1.length)) (lowerDegree I.1),
      GeneratesIndecomposables q := by
  choose v hv using fun (n i : ℕ) (hn : 1 ≤ n) ↦ exists_indecomposables (k := k) hn i
  refine ⟨fun I ↦ v _ _ Nat.one_le_two_pow ⟨I, rfl, rfl⟩, fun n i hn ↦ top_unique ?_⟩
  rw [← hv n i hn]
  refine sup_le_sup_left (Submodule.span_mono ?_) _
  rintro _ ⟨⟨I, rfl, rfl⟩, rfl⟩
  exact ⟨I, rfl⟩

/-- The empty sequence. -/
def emptySequence (k : ℕ) : IndexSequence k := ⟨[], List.Pairwise.nil, by simp⟩

instance : Nonempty (UnorderedCubes (Fin (k + 2)) 1) :=
  ⟨cubesProj _ 1 ⟨fun _ ↦ 1, fun _ _ h ↦ absurd (Subsingleton.elim _ _) h⟩⟩

/-- The class that belongs to the empty sequence is the generator of `H₀(C_d(1)/𝔖_1; 𝔽₂)`. -/
theorem eq_pointClass (hq : GeneratesIndecomposables q) :
    q (emptySequence (k + 1)) = pointClass (UnorderedCubes (Fin (k + 2)) 1) := by
  let V := HomologyGroup (UnorderedCubes (Fin (k + 2)) 1) 0
  let u : V := q (emptySequence (k + 1))
  let p : V := pointClass (UnorderedCubes (Fin (k + 2)) 1)
  have hp : p ≠ 0 := fun h ↦ zero_ne_one (α := F) (by
    rw [← evalRing_one_pointClass (X := UnorderedCubes (Fin (k + 2)) 1)]
    change 0 = evalRing 1 (hcls 0 p)
    rw [h, map_zero, map_zero])
  have hu : u ≠ 0 := fun h ↦ MvPolynomial.X_ne_zero (R := F) (emptySequence (k + 1))
    ((polynomialMap_bijective hq).1 ((polynomialMap_X q _).trans
      ((congrArg (bidegreeClass k 1 0) h).trans ((map_zero _).trans (map_zero _).symm))))
  have h1 : Nat.card (SequenceOf (k + 1) 1 0) ≤ 1 := by
    refine Finite.card_le_one_iff_subsingleton.2 ⟨fun I J ↦ Subtype.ext (Subtype.ext ?_)⟩
    have h (I : SequenceOf (k + 1) 1 0) : I.1.1 = [] :=
      List.length_eq_zero_iff.1 (Nat.pow_right_injective le_rfl I.2.1)
    rw [h, h]
  have h2 : finrank F V = 1 := le_antisymm ((finrank_homology_one_le (k + 1) 0).trans h1)
    (finrank_pos_iff_exists_ne_zero.2 ⟨p, hp⟩)
  obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one h2 hp u
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hu (hr.symm.trans (zero_smul _ _))
  have hr1 : r = 1 := (Fin.exists_fin_two.1 ⟨r, rfl⟩).elim (fun h ↦ absurd h hr0) id
  exact hr.symm.trans (by rw [hr1, one_smul])

variable (k) in
/-- **Theorem 4.18 of arXiv:2004.12350**, for `d = k + 2 ≥ 2`. The ring
`T_d = ⨁_{n ≥ 0} H_*(C_d(n)/𝔖_n; 𝔽₂)` is a polynomial ring in variables `X_I`, where `I` runs
through the sequences `1 ≤ i₁ ≤ ⋯ ≤ i_s ≤ d - 1` with `s ≥ 0`; the variable `X_I` corresponds to a
class `q_I ∈ H_i(C_d(2^s)/𝔖_{2^s}; 𝔽₂)` with `i = i₁ + 2 i₂ + ⋯ + 2^{s-1} i_s`, and for the empty
sequence this is the generator of `H₀(C_d(1)/𝔖_1; 𝔽₂)`. -/
theorem exists_polynomialRing : ∃ (q : ∀ I : IndexSequence (k + 1),
    HomologyGroup (UnorderedCubes (Fin (k + 2)) (2 ^ I.1.length)) (lowerDegree I.1))
    (e : MvPolynomial (IndexSequence (k + 1)) F ≃ₐ[F] CubesRing k),
      (∀ I, e (.X I) = bidegreeClass k _ _ (q I)) ∧
        q (emptySequence (k + 1)) = pointClass (UnorderedCubes (Fin (k + 2)) 1) := by
  obtain ⟨q, hq⟩ := exists_generatesIndecomposables k
  exact ⟨q, AlgEquiv.ofBijective _ (polynomialMap_bijective hq), polynomialMap_X q,
    eq_pointClass hq⟩

end TopComb.ConfigurationProducts
