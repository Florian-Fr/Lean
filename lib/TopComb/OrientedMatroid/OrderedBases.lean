module

public import TopComb.OrientedMatroid.InvolutionCircuits
public import TopComb.OrientedMatroid.ChirotopeExistence

/-!
# Signs of the ordered bases of an oriented matroid

M. Las Vergnas, *Bases in oriented matroids*, J. Combin. Theory Ser. B 25 (1978), 283–289, assigns
signs to the ordered bases of an oriented matroid, as the signs of the determinants for vectors.
This file proves the theorem for the oriented matroids `(E, *, 𝒞)` of
`TopComb.InvolutionOrientedMatroid`, in the form of Theorem 7.6 of A. Björner, *Topological
methods*, Handbook of Combinatorics (1995).

* `OrientedMatroid.IsBasisTuple.exists_circuit`: two bases `x₁ ⋯ x_{r-1} y` and `x₁ ⋯ x_{r-1} z`
  determine a circuit that contains `y` and `z` and is contained in `{x₁, …, x_{r-1}, y, z}`.
* `InvolutionOrientedMatroid.IsOrderedBasis`: the ordered bases, as maps `Fin r → E`.
* `InvolutionOrientedMatroid.exchangeSign`: the number `η` of the rule 7.5' of the chapter.
* `InvolutionOrientedMatroid.IsBasisSignature`: the two rules 7.4 and 7.5' for a sign function.
* `InvolutionOrientedMatroid.existsUnique_basisSignature`: **the theorem of Las Vergnas**: there is
  exactly one sign function on the ordered bases that satisfies the rules and has the value `1` at a
  given ordered basis.

The proof compares the sign functions with the chirotopes of `TopComb.OrientedMatroid`, which are
known to exist and to be unique up to sign.
-/

@[expose] public section

noncomputable section

namespace TopComb

open SignVector Set Function

namespace OrientedMatroid

variable {E : Type*} [Finite E] {M : OrientedMatroid E} {r : ℕ} {x : Fin r → E} {j : Fin r} {e : E}
  {C D : E → SignType}

/-- The entries of a basis tuple form a base of the underlying matroid. -/
theorem IsBasisTuple.isBase (h : M.IsBasisTuple x) : M.toMatroid.IsBase (range x) := by
  have h1 : M.toMatroid.Indep (range x) := indep_toMatroid.2 <| by
    rintro _ ⟨i, rfl⟩
    obtain ⟨D, hD, h1, h2⟩ := h.exists_dual i
    refine ⟨D, hD, h1, ?_⟩
    rintro _ ⟨l, rfl⟩ hl
    exact h2 l fun h => hl (by rw [h])
  refine h1.isBase_of_ground_subset_closure fun e _ => mem_closure_toMatroid.2 fun X hX h0 => ?_
  rw [h.eq_zero X hX fun l => h0 _ ⟨l, rfl⟩, Pi.zero_apply]

/-- A tuple is a basis tuple if and only if its entries are distinct and form a base of the
underlying matroid. -/
theorem isBasisTuple_iff_isBase :
    M.IsBasisTuple x ↔ Injective x ∧ M.toMatroid.IsBase (range x) :=
  ⟨fun h => ⟨h.injective, h.isBase⟩, fun h => isBasisTuple_of_isBase h.1 h.2⟩

omit [Finite E] in
theorem IsBasisTuple.notMem_range (h' : M.IsBasisTuple (Function.update x j e)) (he : e ≠ x j) :
    e ∉ range x := by
  rintro ⟨l, rfl⟩
  have hl : l ≠ j := fun h => he (by rw [h])
  exact hl (h'.injective (by rw [update_self, update_of_ne hl]))

/-- **The circuit of two adjacent bases**: if `x` and `update x j e` are bases and `e ≠ x j`, then
there is a circuit that is not zero at `e` and at `x j` and vanishes outside the entries of the two
bases. -/
theorem IsBasisTuple.exists_circuit (h : M.IsBasisTuple x)
    (h' : M.IsBasisTuple (Function.update x j e)) (he : e ≠ x j) :
    ∃ C ∈ M.circuits, C e ≠ 0 ∧ C (x j) ≠ 0 ∧ (zeros C)ᶜ ⊆ insert e (range x) := by
  have hK := h.isBase.fundCircuit_isCircuit (by simp) (h'.notMem_range he)
  obtain ⟨C, hC, hCK⟩ := isCircuit_toMatroid_iff.1 hK
  have hsub : (zeros C)ᶜ ⊆ insert e (range x) := hCK ▸ M.toMatroid.fundCircuit_subset_insert _ _
  refine ⟨C, hC, ?_, fun h0 => ?_, hsub⟩
  · have : e ∈ (zeros C)ᶜ := hCK ▸ M.toMatroid.mem_fundCircuit _ _
    exact this
  · refine hK.not_indep (h'.isBase.indep.subset ?_)
    rw [← hCK]
    intro a ha
    rcases hsub ha with rfl | ⟨l, rfl⟩
    · exact ⟨j, update_self _ _ _⟩
    · have hl : l ≠ j := by
        rintro rfl
        exact ha h0
      exact ⟨l, update_of_ne hl _ _⟩

/-- The circuit of two adjacent bases is unique up to its sign. -/
theorem IsBasisTuple.circuit_unique (h : M.IsBasisTuple x) {C C' : E → SignType}
    (hC : C ∈ M.circuits) (hC' : C' ∈ M.circuits) (h1 : (zeros C)ᶜ ⊆ insert e (range x))
    (h2 : (zeros C')ᶜ ⊆ insert e (range x)) : C' = C ∨ C' = -C := by
  have h3 := (isCircuit_toMatroid_iff.2 ⟨C, hC, rfl⟩).eq_fundCircuit_of_subset h.isBase.indep h1
  have h4 := (isCircuit_toMatroid_iff.2 ⟨C', hC', rfl⟩).eq_fundCircuit_of_subset h.isBase.indep h2
  exact M.isSignedCircuitSet_circuits.eq_or_eq_neg hC hC'
    (compl_injective (h3.trans h4.symm)).subset

private theorem orth_aux : ∀ a b : SignType, a ≠ 0 → b ≠ 0 → ((a = 1 ∨ b = 1) ↔ (a = -1 ∨ b = -1)) →
    a = -b := by decide

private theorem mul_aux : ∀ a b c d : SignType, a * c = -(b * d) → a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
    c * d = -(a * b) := by
  intro a b
  cases a <;> cases b <;> decide

/-- The signs of the circuit of two adjacent bases and the signs of a covector that vanishes on the
common entries. -/
theorem IsBasisTuple.mul_eq_neg_mul (hC : C ∈ M.circuits) (h1 : C e ≠ 0) (h2 : C (x j) ≠ 0)
    (h3 : (zeros C)ᶜ ⊆ insert e (range x)) (hD : D ∈ M.covectors) (h4 : ∀ l, l ≠ j → D (x l) = 0)
    (h5 : D e ≠ 0) (h6 : D (x j) ≠ 0) : D (x j) * D e = -(C (x j) * C e) := by
  have h7 : ∀ a, C a * D a ≠ 0 → a = x j ∨ a = e := by
    intro a ha
    rcases h3 (show a ∈ (zeros C)ᶜ from left_ne_zero_of_mul ha) with rfl | ⟨l, rfl⟩
    · exact Or.inr rfl
    · by_cases hl : l = j
      · exact Or.inl (by rw [hl])
      · exact absurd (h4 l hl) (right_ne_zero_of_mul ha)
  have h8 : ∀ s : SignType, s ≠ 0 →
      ((∃ a, C a * D a = s) ↔ (C (x j) * D (x j) = s ∨ C e * D e = s)) := by
    intro s hs
    constructor
    · rintro ⟨a, ha⟩
      rcases h7 a (ha ▸ hs) with rfl | rfl
      · exact Or.inl ha
      · exact Or.inr ha
    · rintro (h | h) <;> exact ⟨_, h⟩
  have h9 := M.mem_covectors_iff_forall_circuits.1 hD C hC
  rw [Orth, h8 _ (by decide), h8 _ (by decide)] at h9
  exact mul_aux _ _ _ _ (orth_aux _ _ (mul_ne_zero h2 h6) (mul_ne_zero h1 h5) h9) h2 h1 h6 h5

end OrientedMatroid

namespace InvolutionOrientedMatroid

variable {E : Type*} [Finite E] (O : InvolutionOrientedMatroid E) {r : ℕ} {β β' : Fin r → E}
  {j : Fin r} {y z : E}

/-- **Ordered bases**: a sequence of elements of `E` that belong to distinct pairs `{x, x*}`, such
that these pairs form a base of the underlying matroid. -/
def IsOrderedBasis (β : Fin r → E) : Prop :=
  Injective (O.pair ∘ β) ∧ O.underlying.IsBase (range (O.pair ∘ β))

theorem isOrderedBasis_iff :
    O.IsOrderedBasis β ↔ O.toOrientedMatroid.IsBasisTuple (O.pair ∘ β) :=
  OrientedMatroid.isBasisTuple_iff_isBase.symm

/-- The type of the ordered bases with `r` elements. -/
def OrderedBasis (r : ℕ) : Type _ := {β : Fin r → E // O.IsOrderedBasis β}

/-- There is an ordered basis with `r` elements if and only if `r` is the rank. -/
theorem nonempty_orderedBasis_iff : Nonempty (O.OrderedBasis r) ↔ r = O.rank := by
  constructor
  · rintro ⟨β, h1, h2⟩
    have h3 := h2.encard_eq_eRank
    rw [← O.coe_rank, ← image_univ, h1.encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin] at h3
    exact_mod_cast h3
  · rintro rfl
    obtain ⟨x, hx⟩ := O.toOrientedMatroid.exists_isBasisTuple
    refine ⟨fun i => (x i).rep, O.isOrderedBasis_iff.2 ?_⟩
    exact (funext fun i => O.pair_rep (x i) : (O.pair ∘ fun i => (x i).rep) = x).symm ▸ hx

open Classical in
/-- **The rule 7.5'** of A. Björner, *Topological methods* (1995), p. 1838, for the ordered bases
`β = x₁ ⋯ x_{r-1} y` and `x₁ ⋯ x_{r-1} z`. The sign is `1` if a circuit `C` with
`{ȳ, z̄} ⊆ C̄ ⊆ {x̄₁, …, x̄_{r-1}, ȳ, z̄}` has one of the elements `y` and `z` in `C` and the other
one in `C*`; it is `-1` otherwise, and in particular for `z = y*`. -/
def exchangeSign (β : Fin r → E) (y z : E) : ℤˣ :=
  if ∃ C ∈ O.circuits, {O.pair y, O.pair z} ⊆ O.pair '' C ∧
      O.pair '' C ⊆ insert (O.pair z) (range (O.pair ∘ β)) ∧
      (y ∈ C ∧ z ∈ O.star '' C ∨ y ∈ O.star '' C ∧ z ∈ C) then 1 else -1

/-- **The rules 7.4 and 7.5'** of A. Björner, *Topological methods* (1995), p. 1838, for a sign
function on the ordered bases. -/
structure IsBasisSignature (δ : O.OrderedBasis r → ℤˣ) : Prop where
  /-- A permutation of the elements changes the value by the sign of the permutation. -/
  perm : ∀ (β β' : O.OrderedBasis r) (σ : Equiv.Perm (Fin r)), β'.1 = β.1 ∘ σ →
    δ β = Equiv.Perm.sign σ * δ β'
  /-- The exchange of the last element. -/
  exchange : ∀ (β β' : O.OrderedBasis r) (j : Fin r), (j : ℕ) + 1 = r →
    (∀ i, i ≠ j → β.1 i = β'.1 i) → β.1 j ≠ β'.1 j →
      δ β = O.exchangeSign β.1 (β.1 j) (β'.1 j) * δ β'

/-! ### Signs -/

/-- The sign in `SignType` of a unit of `ℤ`. -/
private def uSign (u : ℤˣ) : SignType := SignType.sign (u : ℤ)

private theorem uSign_mul : ∀ u v : ℤˣ, uSign (u * v) = uSign u * uSign v := by decide

private theorem uSign_injective : Injective uSign := by unfold Injective; decide

private theorem uSign_ne_zero : ∀ u, uSign u ≠ 0 := by decide

private def toUnit (a : SignType) : ℤˣ := if a = 1 then 1 else -1

private theorem uSign_toUnit : ∀ a, a ≠ 0 → uSign (toUnit a) = a := by decide

variable {O}

/-- Two different elements of a pair in the same position: the rule 7.5' gives `-1`. -/
theorem exchangeSign_star (h : O.IsOrderedBasis β) (j : Fin r) :
    O.exchangeSign β (β j) (O.star (β j)) = -1 := by
  classical
  refine ite_eq_right ?_
  rintro ⟨C, hC, -, h1, -⟩
  refine (O.isCircuit_underlying_iff.2 ⟨C, hC, rfl⟩).not_indep (h.2.indep.subset ?_)
  rwa [insert_eq_of_mem (show O.pair (O.star (β j)) ∈ range (O.pair ∘ β) from
    ⟨j, (O.pair_star _).symm⟩)] at h1

omit [Finite E] in
theorem update_pair (hβ : ∀ i, i ≠ j → β i = β' i) :
    update (O.pair ∘ β) j (O.pair (β' j)) = O.pair ∘ β' := by
  funext i
  by_cases hi : i = j
  · rw [hi, update_self]; rfl
  · rw [update_of_ne hi, Function.comp_apply, hβ i hi]; rfl

private theorem sgn_aux : ∀ c d s t : SignType, c ≠ 0 → d ≠ 0 → s ≠ 0 → t ≠ 0 →
    ((c = s ∧ d = -t ∨ c = -s ∧ d = t) ↔ -(c * d) * s * t = 1) := by decide

private theorem eq_neg_one_aux : ∀ c d s t : SignType, c ≠ 0 → d ≠ 0 → s ≠ 0 → t ≠ 0 →
    -(c * d) * s * t ≠ 1 → -(c * d) * s * t = -1 := by
  intro c d
  cases c <;> cases d <;> decide

/-- The sign of the rule 7.5' in terms of a covector that vanishes on the common elements of the
two bases. -/
theorem sign_exchangeSign (h : O.IsOrderedBasis β) (h' : O.IsOrderedBasis β')
    (hβ : ∀ i, i ≠ j → β i = β' i) (hne : O.pair (β j) ≠ O.pair (β' j))
    {D : O.Pair → SignType} (hD : D ∈ O.toOrientedMatroid.covectors)
    (h0 : ∀ l, l ≠ j → D (O.pair (β l)) = 0) (hj : D (O.pair (β j)) ≠ 0) :
    D (O.pair (β' j)) ≠ 0 ∧ SignType.sign ((O.exchangeSign β (β j) (β' j) : ℤˣ) : ℤ) =
      D (O.pair (β j)) * D (O.pair (β' j)) * O.sgn (β j) * O.sgn (β' j) := by
  classical
  have hx := O.isOrderedBasis_iff.1 h
  have hx' := O.isOrderedBasis_iff.1 h'
  rw [← update_pair hβ] at hx'
  have hD' : D (O.pair (β' j)) ≠ 0 :=
    OrientedMatroid.IsBasisTuple.apply_ne_zero_of_update (x := O.pair ∘ β) hD h0 hj hx'
  refine ⟨hD', ?_⟩
  obtain ⟨X, hX, h1, h2, h3⟩ := hx.exists_circuit hx' hne.symm
  replace h2 : X (O.pair (β j)) ≠ 0 := h2
  have h9 : D (O.pair (β j)) * D (O.pair (β' j)) = -(X (O.pair (β j)) * X (O.pair (β' j))) :=
    OrientedMatroid.IsBasisTuple.mul_eq_neg_mul (x := O.pair ∘ β) hX h1 h2 h3 hD h0 hD' hj
  rw [h9]
  have h4 : ∀ Y ∈ O.toOrientedMatroid.circuits, (β j ∈ O.toSet Y ∧ β' j ∈ O.star '' O.toSet Y ∨
      β j ∈ O.star '' O.toSet Y ∧ β' j ∈ O.toSet Y) ↔
      (Y (O.pair (β j)) = O.sgn (β j) ∧ Y (O.pair (β' j)) = -O.sgn (β' j) ∨
        Y (O.pair (β j)) = -O.sgn (β j) ∧ Y (O.pair (β' j)) = O.sgn (β' j)) := by
    intro Y _
    rw [O.mem_star_image, O.mem_star_image, O.star_mem_toSet, O.star_mem_toSet, O.mem_toSet,
      O.mem_toSet]
  have h5 := sgn_aux _ _ _ _ h2 h1 (O.sgn_ne_zero (β j)) (O.sgn_ne_zero (β' j))
  have h6 : (∃ C ∈ O.circuits, {O.pair (β j), O.pair (β' j)} ⊆ O.pair '' C ∧
      O.pair '' C ⊆ insert (O.pair (β' j)) (range (O.pair ∘ β)) ∧
      (β j ∈ C ∧ β' j ∈ O.star '' C ∨ β j ∈ O.star '' C ∧ β' j ∈ C)) ↔
      -(X (O.pair (β j)) * X (O.pair (β' j))) * O.sgn (β j) * O.sgn (β' j) = 1 := by
    refine Iff.trans ?_ h5
    constructor
    · rintro ⟨C, hC, -, h7, h8⟩
      obtain ⟨Y, hY, rfl⟩ := O.exists_signedCircuit hC
      have hY' := O.mem_circuits_toOrientedMatroid.2 hY
      rw [O.pair_image_toSet] at h7
      rw [h4 Y hY'] at h8
      rcases hx.circuit_unique hX hY' h3 h7 with rfl | rfl
      · exact h8
      · simp only [Pi.neg_apply, neg_eq_iff_eq_neg, neg_neg] at h8
        exact h8.symm
    · intro h8
      refine ⟨O.toSet X, O.mem_circuits_toOrientedMatroid.1 hX, ?_, ?_, (h4 X hX).2 h8⟩
      · rw [O.pair_image_toSet]
        rintro _ (rfl | rfl)
        · exact h2
        · exact h1
      · rwa [O.pair_image_toSet]
  unfold exchangeSign
  by_cases h7 : -(X (O.pair (β j)) * X (O.pair (β' j))) * O.sgn (β j) * O.sgn (β' j) = 1
  · rw [ite_eq_left (h6.2 h7)]
    exact h7.symm
  · rw [ite_eq_right (fun h => h7 (h6.1 h))]
    exact (eq_neg_one_aux _ _ _ _ h2 h1 (O.sgn_ne_zero (β j)) (O.sgn_ne_zero (β' j)) h7).symm

theorem IsOrderedBasis.comp_perm (h : O.IsOrderedBasis β) (σ : Equiv.Perm (Fin r)) :
    O.IsOrderedBasis (β ∘ σ) := by
  rw [isOrderedBasis_iff] at h ⊢
  exact h.comp_perm σ

/-- The exchange rule holds for every position. -/
theorem IsBasisSignature.exchange_any {δ : O.OrderedBasis r → ℤˣ} (h : O.IsBasisSignature δ)
    (β β' : O.OrderedBasis r) (j : Fin r) (hβ : ∀ i, i ≠ j → β.1 i = β'.1 i)
    (hne : β.1 j ≠ β'.1 j) : δ β = O.exchangeSign β.1 (β.1 j) (β'.1 j) * δ β' := by
  have hr : r - 1 < r := Nat.sub_one_lt_of_lt j.2
  let l : Fin r := ⟨r - 1, hr⟩
  let σ := Equiv.swap j l
  have h1 := h.exchange ⟨β.1 ∘ σ, β.2.comp_perm σ⟩ ⟨β'.1 ∘ σ, β'.2.comp_perm σ⟩ l
    (by simp only [l]; omega) (fun i hi => hβ _ fun h => hi (by
      have := congrArg σ h
      rwa [Equiv.swap_apply_left, Equiv.swap_apply_self] at this))
    (by simpa [σ] using hne)
  have h2 : O.exchangeSign (β.1 ∘ σ) (β.1 j) (β'.1 j) = O.exchangeSign β.1 (β.1 j) (β'.1 j) := by
    unfold exchangeSign
    rw [← Function.comp_assoc, σ.surjective.range_comp]
  simp only [Function.comp_apply, σ, Equiv.swap_apply_right] at h1
  rw [h.perm β ⟨β.1 ∘ σ, β.2.comp_perm σ⟩ σ rfl, h.perm β' ⟨β'.1 ∘ σ, β'.2.comp_perm σ⟩ σ rfl,
    h1, h2, mul_left_comm]

open Classical in
/-- A sign function that satisfies the rules is determined by its values at the sequences of the
chosen elements of the pairs. -/
theorem IsBasisSignature.eq_prod_mul {δ : O.OrderedBasis r → ℤˣ} (h : O.IsBasisSignature δ)
    (β β' : O.OrderedBasis r) (hβ : O.pair ∘ β.1 = O.pair ∘ β'.1) :
    δ β = (∏ i, if β.1 i = β'.1 i then 1 else -1) * δ β' := by
  have hpair : ∀ i, O.pair (β.1 i) = O.pair (β'.1 i) := fun i => congrFun hβ i
  have key : ∀ S : Finset (Fin r), ∀ γ : O.OrderedBasis r,
      γ.1 = (fun i => if i ∈ S then β.1 i else β'.1 i) →
      δ γ = (∏ i ∈ S, if β.1 i = β'.1 i then 1 else -1) * δ β' := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro γ hγ
      have : γ = β' := Subtype.ext (by simpa using hγ)
      simp [this]
    | insert j S hj ih =>
      intro γ hγ
      have hγ' : O.IsOrderedBasis fun i => if i ∈ S then β.1 i else β'.1 i := by
        have : O.pair ∘ (fun i => if i ∈ S then β.1 i else β'.1 i) = O.pair ∘ β.1 := by
          funext i
          by_cases hi : i ∈ S <;> simp [hi, hpair i]
        rw [isOrderedBasis_iff, this, ← isOrderedBasis_iff]
        exact β.2
      have h1 := ih ⟨_, hγ'⟩ rfl
      have hj1 : γ.1 j = β.1 j := by simp [hγ]
      rw [Finset.prod_insert hj, mul_assoc, ← h1]
      by_cases hjj : β.1 j = β'.1 j
      · rw [ite_eq_left hjj, one_mul]
        refine congrArg δ (Subtype.ext (hγ.trans (funext fun i => ?_)))
        by_cases hi : i = j
        · subst hi; simp [hj, hjj]
        · simp [hi]
      · have h2 := h.exchange_any γ ⟨_, hγ'⟩ j (fun i hi => by rw [hγ]; simp [hi])
          (by rw [hj1]; simpa [hj] using hjj)
        have h3 : β'.1 j = O.star (γ.1 j) := by
          rw [hj1]
          exact (O.pair_eq_iff.1 (hpair j)).resolve_left fun h => hjj h.symm
        rw [h2]
        simp only [hj, ite_false, h3, exchangeSign_star γ.2]
        rw [ite_eq_right (by rwa [← h3])]
  simpa using key Finset.univ β (by simp)

open Classical in
/-- The function on the tuples of pairs of a sign function on the ordered bases. -/
private def pairSignature (δ : O.OrderedBasis r → ℤˣ) (x : Fin r → O.Pair) : SignType :=
  if h : O.IsOrderedBasis fun i => (x i).rep then uSign (δ ⟨_, h⟩) else 0

omit [Finite E] in
private theorem comp_rep (x : Fin r → O.Pair) : (O.pair ∘ fun i => (x i).rep) = x :=
  funext fun i => O.pair_rep (x i)

private theorem isOrderedBasis_rep {x : Fin r → O.Pair} :
    O.IsOrderedBasis (fun i => (x i).rep) ↔ O.toOrientedMatroid.IsBasisTuple x := by
  rw [isOrderedBasis_iff, comp_rep]

private theorem perm_aux : ∀ s u v : ℤˣ, u = s * v → uSign v = uSign s * uSign u := by decide

private theorem mul_aux₂ : ∀ a b c d : SignType, c ≠ 0 → d ≠ 0 → a = c * d * b → b * c = a * d := by
  decide

private theorem isCompatible_pairSignature {δ : O.OrderedBasis r → ℤˣ}
    (h : O.IsBasisSignature δ) : O.toOrientedMatroid.IsCompatible (pairSignature δ) where
  ne_zero_iff x := by
    rw [← isOrderedBasis_rep]
    unfold pairSignature
    by_cases hx : O.IsOrderedBasis fun i => (x i).rep
    · simp [hx, uSign_ne_zero]
    · simp [hx]
  comp_perm x σ := by
    unfold pairSignature
    by_cases hx : O.IsOrderedBasis fun i => (x i).rep
    · have hx' : O.IsOrderedBasis fun i => ((x ∘ σ) i).rep := hx.comp_perm σ
      rw [dite_eq_left hx, dite_eq_left hx']
      exact perm_aux _ _ _ (h.perm ⟨_, hx⟩ ⟨_, hx'⟩ σ rfl)
    · have hx' : ¬O.IsOrderedBasis fun i => ((x ∘ σ) i).rep := fun h => hx (by
        have := h.comp_perm σ⁻¹
        convert this using 1
        funext i
        simp)
      rw [dite_eq_right hx, dite_eq_right hx', mul_zero]
  mul_eq_mul {x j D} hx hD h1 e := by
    by_cases hj : D (x j) = 0
    · simp [hx.eq_zero_of_apply hD h1 hj]
    by_cases he : e = x j
    · rw [he, update_eq_self]
    have hb : O.IsOrderedBasis fun i => (x i).rep := isOrderedBasis_rep.2 hx
    unfold pairSignature
    by_cases h0 : D e = 0
    · have h2 : ¬O.IsOrderedBasis fun i => (update x j e i).rep := fun h' =>
        (isOrderedBasis_rep.1 h').apply_ne_zero_of_update hD h1 hj h0
      rw [dite_eq_right h2, h0, zero_mul, mul_zero]
    · have hb' : O.IsOrderedBasis fun i => (update x j e i).rep :=
        isOrderedBasis_rep.2 (hx.update hD h1 h0)
      have h2 : ∀ i, i ≠ j → (x i).rep = (update x j e i).rep := fun i hi => by
        rw [update_of_ne hi]
      have h3 := h.exchange_any ⟨_, hb⟩ ⟨_, hb'⟩ j h2 (by
        intro h'
        have := congrArg O.pair h'
        simp only [update_self, O.pair_rep] at this
        exact he this.symm)
      have h4 := (sign_exchangeSign hb hb' h2 (by simpa using Ne.symm he) hD
        (by simpa using h1) (by simpa using hj)).2
      simp only [update_self, O.pair_rep, O.sgn_rep, mul_one] at h3 h4
      rw [dite_eq_left hb, dite_eq_left hb']
      refine mul_aux₂ _ _ _ _ hj h0 ?_
      rw [h3, uSign_mul, ← h4]
      rfl

private theorem mul_self_aux : ∀ a : SignType, a ≠ 0 → a * a = 1 := by decide

private theorem ex_aux : ∀ a b c d s t p : SignType, c ≠ 0 → d ≠ 0 → s ≠ 0 → t ≠ 0 → b * c = a * d →
    a * (s * p) = c * d * s * t * (b * (t * p)) := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem neg_aux : ∀ a s p : SignType, a * (s * p) = -1 * (a * (-s * p)) := by decide

/-- **The theorem of Las Vergnas on the signs of the ordered bases** (Theorem 7.6 of A. Björner,
*Topological methods*, 1995). For each ordered basis `β₀` of an oriented matroid there is exactly
one function `δ` with values `1` and `-1` on the ordered bases that satisfies the rules 7.4 and 7.5'
and has the value `1` at `β₀`. -/
theorem existsUnique_basisSignature (β₀ : O.OrderedBasis r) :
    ∃! δ : O.OrderedBasis r → ℤˣ, δ β₀ = 1 ∧ O.IsBasisSignature δ := by
  classical
  obtain ⟨χ, hχ⟩ := OrientedMatroid.exists_isCompatible O.toOrientedMatroid _
    (O.isOrderedBasis_iff.1 β₀.2)
  let a : O.OrderedBasis r → SignType := fun β => χ (O.pair ∘ β.1) * ∏ i, O.sgn (β.1 i)
  have ha : ∀ β, a β ≠ 0 := fun β => mul_ne_zero
    ((hχ.ne_zero_iff _).2 (O.isOrderedBasis_iff.1 β.2))
    (Finset.prod_ne_zero_iff.2 fun i _ => O.sgn_ne_zero _)
  let δ₀ : O.OrderedBasis r → ℤˣ := fun β => toUnit (a β)
  have hδ₀ : ∀ β, uSign (δ₀ β) = a β := fun β => uSign_toUnit _ (ha β)
  have h₀ : O.IsBasisSignature δ₀ := by
    constructor
    · intro β β' σ h
      apply uSign_injective
      rw [uSign_mul, hδ₀, hδ₀]
      have h1 : χ (O.pair ∘ β'.1) = uSign (Equiv.Perm.sign σ) * χ (O.pair ∘ β.1) := by
        rw [h, ← Function.comp_assoc]
        exact hχ.comp_perm _ σ
      have h2 : ∏ i, O.sgn (β'.1 i) = ∏ i, O.sgn (β.1 i) := by
        rw [h]
        exact Equiv.prod_comp σ fun i => O.sgn (β.1 i)
      simp only [a]
      rw [h1, h2, ← mul_assoc, ← mul_assoc, mul_self_aux _ (uSign_ne_zero _), one_mul]
    · intro β β' j _ hβ hne
      apply uSign_injective
      rw [uSign_mul, hδ₀, hδ₀]
      have h2 : ∏ i ∈ Finset.univ.erase j, O.sgn (β'.1 i) =
          ∏ i ∈ Finset.univ.erase j, O.sgn (β.1 i) :=
        Finset.prod_congr rfl fun i hi => by rw [hβ i (Finset.ne_of_mem_erase hi)]
      simp only [a]
      rw [← Finset.mul_prod_erase _ (fun i => O.sgn (β.1 i)) (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ (fun i => O.sgn (β'.1 i)) (Finset.mem_univ j), h2]
      by_cases hp : O.pair (β.1 j) = O.pair (β'.1 j)
      · have h3 : β'.1 j = O.star (β.1 j) :=
          (O.pair_eq_iff.1 hp).resolve_left fun h => hne h.symm
        have h4 : O.pair ∘ β'.1 = O.pair ∘ β.1 := by
          rw [← update_pair hβ, ← hp]
          exact update_eq_self j (O.pair ∘ β.1)
        rw [h4, h3, O.sgn_star, exchangeSign_star β.2]
        exact neg_aux _ _ _
      · have hx := O.isOrderedBasis_iff.1 β.2
        obtain ⟨D, hD, h3, h4⟩ := hx.exists_dual j
        obtain ⟨h5, h6⟩ := sign_exchangeSign β.2 β'.2 hβ hp hD h4 h3
        have h7 := hχ.mul_eq_mul hx hD h4 (O.pair (β'.1 j))
        rw [update_pair hβ] at h7
        rw [show uSign (O.exchangeSign β.1 (β.1 j) (β'.1 j)) = _ from h6]
        exact ex_aux _ _ _ _ _ _ _ h3 h5 (O.sgn_ne_zero _) (O.sgn_ne_zero _) h7
  refine ⟨fun β => δ₀ β₀ * δ₀ β, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact Int.units_mul_self _
  · intro β β' σ h
    rw [h₀.perm β β' σ h, mul_left_comm]
  · intro β β' j hj hβ hne
    rw [h₀.exchange β β' j hj hβ hne, mul_left_comm]
  · rintro δ ⟨h1, h2⟩
    set δ₁ : O.OrderedBasis r → ℤˣ := fun β => δ₀ β₀ * δ₀ β
    have h₁ : O.IsBasisSignature δ₁ := ⟨fun β β' σ h => by
        simp only [δ₁]; rw [h₀.perm β β' σ h, mul_left_comm], fun β β' j hj hβ hne => by
        simp only [δ₁]; rw [h₀.exchange β β' j hj hβ hne, mul_left_comm]⟩
    have h₁' : δ₁ β₀ = 1 := Int.units_mul_self _
    -- the sequence of the chosen elements of an ordered basis
    have hrep : ∀ β : O.OrderedBasis r, O.IsOrderedBasis fun i => (O.pair (β.1 i)).rep := fun β =>
      isOrderedBasis_rep.2 (O.isOrderedBasis_iff.1 β.2)
    have hval : ∀ β : O.OrderedBasis r, (δ β = δ₁ β ↔ pairSignature δ (O.pair ∘ β.1) =
        pairSignature δ₁ (O.pair ∘ β.1)) := by
      intro β
      have h3 : O.pair ∘ β.1 = O.pair ∘ fun i => (O.pair (β.1 i)).rep := (comp_rep _).symm
      rw [h2.eq_prod_mul β ⟨_, hrep β⟩ h3, h₁.eq_prod_mul β ⟨_, hrep β⟩ h3, mul_right_inj]
      have h4 : O.IsOrderedBasis fun i => ((O.pair ∘ β.1) i).rep := hrep β
      unfold pairSignature
      rw [dite_eq_left h4, dite_eq_left h4]
      exact uSign_injective.eq_iff.symm
    have h5 := (isCompatible_pairSignature h2).eq_or_eq_neg (isCompatible_pairSignature h₁)
    have h6 := (hval β₀).1 (h1.trans h₁'.symm)
    have h7 : pairSignature δ (O.pair ∘ β₀.1) ≠ 0 :=
      ((isCompatible_pairSignature h2).ne_zero_iff _).2 (O.isOrderedBasis_iff.1 β₀.2)
    funext β
    rw [hval β]
    refine h5.resolve_right (fun h => ?_) _
    have h8 := h (O.pair ∘ β₀.1)
    rw [← h6] at h8
    revert h7 h8
    generalize pairSignature δ (O.pair ∘ β₀.1) = s
    revert s
    decide

end InvolutionOrientedMatroid

end TopComb
