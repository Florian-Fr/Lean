module

public import TopComb.OrientedMatroid.CircuitAxioms
public import TopComb.OrientedMatroid.UnderlyingMatroid
public import Mathlib.Data.Set.Card

/-!
# Oriented matroids on a set with an involution

An oriented matroid can be given by a set `E` with an involution `x ↦ x*` without fixed points and a
set `𝒞` of nonempty subsets of `E`, the circuits, such that

* (OM1) no circuit is properly contained in another one,
* (OM2) if `C` is a circuit, then so is `C*`, and `C ∩ C* = ∅`,
* (OM3) if `C₁ ≠ C₂*` are circuits and `x ∈ C₁ ∩ C₂*`, then there is a circuit
  `D ⊆ (C₁ ∪ C₂) \ {x, x*}`.

This is the definition in Section 7 of A. Björner, *Topological methods*, Handbook of Combinatorics
(1995). The model is a finite set of vectors with `E = -E` and `x* = -x`; the circuits are the
minimal positively dependent sets different from `{x, -x}`.

The structure `InvolutionOrientedMatroid E` collects these data. The underlying matroid and the
signs live on the set `O.Pair` of the pairs `{x, x*}`. For each pair one of the elements is chosen
(`Pair.rep`), and `O.sgn x` is `1` for the chosen elements and `-1` for the others; the subsets `A`
with `A ∩ A* = ∅` correspond to the sign vectors on the pairs (`O.toSet`).

## Main results

* `InvolutionOrientedMatroid.eq_or_eq_star_of_subset`: circuits with comparable supports are equal
  or opposite. In the axioms (OM1)–(OM3) this is not demanded.
* `InvolutionOrientedMatroid.isSignedCircuitSet`: the sign vectors of the circuits satisfy the
  axioms for signed circuits of `TopComb.IsSignedCircuitSet`; this gives the oriented matroid
  `O.toOrientedMatroid` on the pairs, with the circuits `O.mem_circuits_toOrientedMatroid`.
* `InvolutionOrientedMatroid.isCircuit_underlying_iff`: the circuits of the underlying matroid.
* `InvolutionOrientedMatroid.ofOrientedMatroid`: conversely, an oriented matroid on `I` gives one on
  the set `I × ℤˣ` with the involution `(i, u)* = (i, -u)`.
-/

@[expose] public section

noncomputable section

namespace TopComb

open SignVector Set

/-- **Oriented matroids by circuits on a set with an involution**: the axioms (OM1)–(OM3) of
A. Björner, *Topological methods* (1995), p. 1835. -/
structure InvolutionOrientedMatroid (E : Type*) where
  /-- The involution `x ↦ x*`. -/
  star : E → E
  star_star : ∀ x, star (star x) = x
  star_ne : ∀ x, star x ≠ x
  /-- The circuits. -/
  circuits : Set (Set E)
  nonempty : ∀ C ∈ circuits, C.Nonempty
  /-- (OM1): the circuits form a clutter. -/
  clutter : ∀ C₁ ∈ circuits, ∀ C₂ ∈ circuits, C₁ ≠ C₂ → ¬C₁ ⊆ C₂
  /-- (OM2), first part. -/
  star_mem : ∀ C ∈ circuits, star '' C ∈ circuits
  /-- (OM2), second part. -/
  inter_star : ∀ C ∈ circuits, C ∩ star '' C = ∅
  /-- (OM3): elimination. -/
  elim : ∀ C₁ ∈ circuits, ∀ C₂ ∈ circuits, C₁ ≠ star '' C₂ → ∀ x ∈ C₁ ∩ star '' C₂,
    ∃ D ∈ circuits, D ⊆ (C₁ ∪ C₂) \ {x, star x}

namespace InvolutionOrientedMatroid

variable {E : Type*} (O : InvolutionOrientedMatroid E) {x y : E} {A C D : Set E}

/-! ### The involution and the pairs -/

theorem mem_star_image : x ∈ O.star '' A ↔ O.star x ∈ A := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [O.star_star]
  · exact fun h => ⟨_, h, O.star_star x⟩

theorem star_image_star_image (A : Set E) : O.star '' (O.star '' A) = A := by
  ext x
  rw [O.mem_star_image, O.mem_star_image, O.star_star]

/-- The equivalence relation with the classes `{x, x*}`. -/
def pairSetoid : Setoid E where
  r x y := y = x ∨ y = O.star x
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro x y (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (O.star_star x).symm
      trans := by
        rintro x y z (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (O.star_star x) }

/-- The set of the pairs `{x, x*}`, the ground set of the underlying matroid. -/
def Pair : Type _ := Quotient O.pairSetoid

/-- The pair `{x, x*}`. -/
def pair (x : E) : O.Pair := Quotient.mk O.pairSetoid x

instance [Finite E] : Finite O.Pair := inferInstanceAs (Finite (Quotient O.pairSetoid))

theorem pair_eq_iff : O.pair x = O.pair y ↔ y = x ∨ y = O.star x := Quotient.eq (r := O.pairSetoid)

theorem pair_surjective : Function.Surjective O.pair := Quotient.mk_surjective

@[simp]
theorem pair_star (x : E) : O.pair (O.star x) = O.pair x :=
  O.pair_eq_iff.2 (Or.inr (O.star_star x).symm)

theorem mem_pair_image : O.pair x ∈ O.pair '' A ↔ x ∈ A ∨ O.star x ∈ A := by
  constructor
  · rintro ⟨y, hy, h⟩
    rcases O.pair_eq_iff.1 h with rfl | rfl
    · exact Or.inl hy
    · exact Or.inr (by rwa [O.star_star])
  · rintro (h | h)
    · exact ⟨x, h, rfl⟩
    · exact ⟨_, h, O.pair_star x⟩

theorem pair_image_star (A : Set E) : O.pair '' (O.star '' A) = O.pair '' A := by
  rw [image_image]
  simp

variable {O} in
/-- The chosen element of a pair. -/
def Pair.rep (e : O.Pair) : E := Quotient.out e

@[simp]
theorem pair_rep (e : O.Pair) : O.pair e.rep = e := Quotient.out_eq e

open Classical in
/-- The sign of an element: `1` for the chosen elements of the pairs, `-1` for the others. -/
def sgn (x : E) : SignType := if (O.pair x).rep = x then 1 else -1

@[simp]
theorem sgn_rep (e : O.Pair) : O.sgn e.rep = 1 := by simp [sgn]

theorem sgn_ne_zero (x : E) : O.sgn x ≠ 0 := by
  unfold sgn
  split_ifs <;> decide

@[simp]
theorem sgn_star (x : E) : O.sgn (O.star x) = -O.sgn x := by
  have h := O.pair_eq_iff.1 (O.pair_rep (O.pair x))
  unfold sgn
  rw [O.pair_star]
  rcases h with h | h
  · rw [ite_eq_right, ite_eq_left h.symm]
    rw [← h]
    exact (O.star_ne x).symm
  · have h' : (O.pair x).rep = O.star x := by
      rw [← O.star_star (O.pair x).rep, ← h]
    rw [ite_eq_left h', ite_eq_right, neg_neg]
    rw [h']
    exact O.star_ne x

theorem eq_of_pair_eq_of_sgn_eq (h : O.pair x = O.pair y) (h' : O.sgn x = O.sgn y) : x = y := by
  rcases O.pair_eq_iff.1 h with rfl | rfl
  · rfl
  · rw [O.sgn_star] at h'
    exact absurd h' (by
      have := O.sgn_ne_zero x; revert this; generalize O.sgn x = a; decide +revert)

/-! ### Sign vectors on the pairs and subsets of `E` -/

/-- The subset of `E` of a sign vector on the pairs. -/
def toSet (X : O.Pair → SignType) : Set E := {x | X (O.pair x) = O.sgn x}

variable {X Y : O.Pair → SignType}

@[simp]
theorem mem_toSet : x ∈ O.toSet X ↔ X (O.pair x) = O.sgn x := Iff.rfl

private theorem sign_aux' : ∀ s : SignType, s ≠ 0 → s ≠ -s := by decide

theorem toSet_neg (X : O.Pair → SignType) : O.toSet (-X) = O.star '' O.toSet X := by
  ext x
  rw [O.mem_star_image, mem_toSet, mem_toSet, O.pair_star, O.sgn_star, Pi.neg_apply,
    neg_eq_iff_eq_neg]

theorem star_mem_toSet : O.star x ∈ O.toSet X ↔ X (O.pair x) = -O.sgn x := by simp

/-- A sign vector is not zero at a pair if and only if one of the two elements is in its set. -/
theorem apply_ne_zero_iff : X (O.pair x) ≠ 0 ↔ x ∈ O.toSet X ∨ O.star x ∈ O.toSet X := by
  rw [star_mem_toSet, mem_toSet]
  have h := O.sgn_ne_zero x
  revert h
  generalize X (O.pair x) = a, O.sgn x = s
  decide +revert

theorem toSet_injective : Function.Injective O.toSet := by
  intro X Y h
  funext e
  obtain ⟨x, rfl⟩ := O.pair_surjective e
  have h1 : x ∈ O.toSet X ↔ x ∈ O.toSet Y := by rw [h]
  have h2 : O.star x ∈ O.toSet X ↔ O.star x ∈ O.toSet Y := by rw [h]
  rw [star_mem_toSet, star_mem_toSet] at h2
  rw [mem_toSet, mem_toSet] at h1
  have h3 := O.sgn_ne_zero x
  generalize X (O.pair x) = a, Y (O.pair x) = b, O.sgn x = s at *
  decide +revert

theorem toSet_inter_star (X : O.Pair → SignType) : O.toSet X ∩ O.star '' O.toSet X = ∅ := by
  ext x
  rw [mem_inter_iff, O.mem_star_image, star_mem_toSet, mem_toSet, mem_empty_iff_false, iff_false,
    not_and]
  exact fun h h' => sign_aux' _ (O.sgn_ne_zero x) (h.symm.trans h')

/-- The subsets `A` with `A ∩ A* = ∅` are the sets of the sign vectors. -/
theorem exists_toSet_eq (h : A ∩ O.star '' A = ∅) : ∃ X, O.toSet X = A := by
  classical
  refine ⟨fun e => if e.rep ∈ A then 1 else if O.star e.rep ∈ A then -1 else 0, ?_⟩
  have h0 : ∀ {x}, x ∈ A → O.star x ∉ A := fun {x} hx hx' =>
    (h.subset ⟨hx, O.mem_star_image.2 hx'⟩ : x ∈ (∅ : Set E))
  ext x
  have hr := O.pair_eq_iff.1 (O.pair_rep (O.pair x))
  have hs : O.sgn (O.pair x).rep = 1 := O.sgn_rep _
  rw [mem_toSet]
  generalize (O.pair x).rep = y at hr hs ⊢
  rcases hr with rfl | rfl
  · rw [hs]
    by_cases hx : x ∈ A
    · simp [hx]
    · by_cases hx' : O.star x ∈ A <;> simp [hx, hx']
  · rw [O.sgn_star, hs]
    by_cases hx : O.star y ∈ A
    · have hy : y ∉ A := fun hy => h0 hy hx
      simp [hx, hy]
    · by_cases hy : y ∈ A <;> simp [hx, hy]

/-- The support of a sign vector consists of the pairs that meet its set. -/
theorem pair_image_toSet (X : O.Pair → SignType) : O.pair '' O.toSet X = (zeros X)ᶜ := by
  ext e
  obtain ⟨x, rfl⟩ := O.pair_surjective e
  rw [O.mem_pair_image, mem_compl_iff, mem_zeros, ← O.apply_ne_zero_iff]

/-! ### The circuits as sign vectors -/

/-- The sign vectors of the circuits. -/
def signedCircuits : Set (O.Pair → SignType) := {X | O.toSet X ∈ O.circuits}

theorem exists_signedCircuit (hC : C ∈ O.circuits) : ∃ X ∈ O.signedCircuits, O.toSet X = C := by
  obtain ⟨X, rfl⟩ := O.exists_toSet_eq (O.inter_star C hC)
  exact ⟨X, hC, rfl⟩

/-- A circuit in `C ∪ C*` that contains neither `y` nor `y*` for some `y ∈ C` does not exist. -/
private theorem no_smaller [Finite E] (hC : C ∈ O.circuits) (n : ℕ) : ∀ D ∈ O.circuits,
    D ⊆ C ∪ O.star '' C → (∃ y ∈ C, y ∉ D ∧ O.star y ∉ D) → (D ∩ O.star '' C).ncard = n →
      False := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro D hD hDC ⟨y, hy, hyD, hyD'⟩ hn
    rcases (D ∩ O.star '' C).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · refine O.clutter D hD C hC (by rintro rfl; exact hyD hy) fun z hz => ?_
      exact (hDC hz).resolve_right fun hz' => (h0.subset ⟨hz, hz'⟩ : z ∈ (∅ : Set E))
    · have hne : D ≠ O.star '' C := by
        rintro rfl
        exact hyD' ⟨y, hy, rfl⟩
      obtain ⟨F, hF, hFs⟩ := O.elim D hD C hC hne x hx
      have hFC : F ⊆ C ∪ O.star '' C := fun z hz =>
        (hFs hz).1.elim (fun h => hDC h) Or.inl
      refine ih _ ?_ F hF hFC ⟨O.star x, O.mem_star_image.1 hx.2, fun h => (hFs h).2 (by simp),
        fun h => (hFs h).2 (by simp [O.star_star])⟩ rfl
      rw [← hn]
      refine ncard_lt_ncard ⟨fun z hz => ⟨(hFs hz.1).1.resolve_right fun hzC => ?_, hz.2⟩,
        fun h => (hFs (h hx).1).2 (by simp)⟩ (toFinite _)
      exact ((O.inter_star C hC).subset ⟨hzC, hz.2⟩ : z ∈ (∅ : Set E))

/-- **Circuits with comparable supports are equal or opposite.** -/
theorem eq_or_eq_star_of_subset [Finite E] (hD : D ∈ O.circuits) (hC : C ∈ O.circuits)
    (h : O.pair '' D ⊆ O.pair '' C) : D = C ∨ D = O.star '' C := by
  by_contra! hne
  have hDC : D ⊆ C ∪ O.star '' C := fun x hx => by
    rcases O.mem_pair_image.1 (h ⟨x, hx, rfl⟩) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (O.mem_star_image.2 h1)
  rcases (D ∩ O.star '' C).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · exact O.clutter D hD C hC hne.1 fun z hz =>
      (hDC hz).resolve_right fun hz' => (h0.subset ⟨hz, hz'⟩ : z ∈ (∅ : Set E))
  · obtain ⟨F, hF, hFs⟩ := O.elim D hD C hC hne.2 x hx
    exact O.no_smaller hC _ F hF (fun z hz => (hFs hz).1.elim (fun h => hDC h) Or.inl)
      ⟨O.star x, O.mem_star_image.1 hx.2, fun h => (hFs h).2 (by simp),
        fun h => (hFs h).2 (by simp [O.star_star])⟩ rfl

/-- **The axioms (OM1)–(OM3) give a set of signed circuits.** -/
theorem isSignedCircuitSet [Finite E] : IsSignedCircuitSet O.signedCircuits where
  zero_notMem h := by
    change O.toSet 0 ∈ O.circuits at h
    obtain ⟨x, hx⟩ := O.nonempty _ h
    exact O.sgn_ne_zero x (by simpa using hx.symm)
  neg_mem {X} h := by
    change O.toSet (-X) ∈ O.circuits
    rw [O.toSet_neg]
    exact O.star_mem _ h
  eq_or_eq_neg {X Y} hX hY h := by
    have h1 : O.pair '' O.toSet Y ⊆ O.pair '' O.toSet X := by
      rw [O.pair_image_toSet, O.pair_image_toSet]
      exact compl_subset_compl.2 h
    refine (O.eq_or_eq_star_of_subset hY hX h1).imp (fun h => O.toSet_injective h) fun h => ?_
    exact O.toSet_injective (h.trans (O.toSet_neg X).symm)
  elim {X Y} hX hY hne e he := by
    have h1 : O.toSet X ≠ O.star '' O.toSet Y := fun h =>
      hne (O.toSet_injective (h.trans (O.toSet_neg Y).symm))
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ O.toSet X, O.pair x = e := by
      have : e ∈ (zeros X)ᶜ := he.1
      rwa [← O.pair_image_toSet] at this
    have hx' : x ∈ O.star '' O.toSet Y := by
      rw [← O.toSet_neg, mem_toSet, Pi.neg_apply, ← he.2]
      exact hx
    obtain ⟨D, hD, hDs⟩ := O.elim _ hX _ hY h1 x ⟨hx, hx'⟩
    obtain ⟨Z, hZ, rfl⟩ := O.exists_signedCircuit hD
    refine ⟨Z, hZ, ?_, fun g => ?_⟩
    · by_contra h0
      rcases O.apply_ne_zero_iff.1 h0 with h | h
      · exact (hDs h).2 (by simp)
      · exact (hDs h).2 (by simp)
    · rw [or_iff_not_imp_left]
      intro h0
      obtain ⟨y, hy, rfl⟩ : ∃ y ∈ O.toSet Z, O.pair y = g := by
        have : g ∈ (zeros Z)ᶜ := h0
        rwa [← O.pair_image_toSet] at this
      rw [O.mem_toSet.1 hy]
      exact (hDs hy).1.imp (fun h => (O.mem_toSet.1 h).symm) fun h => (O.mem_toSet.1 h).symm

variable [Finite E]

/-- The oriented matroid on the pairs, in the sense of `TopComb.OrientedMatroid`. -/
def toOrientedMatroid : OrientedMatroid O.Pair := .ofCircuits O.signedCircuits O.isSignedCircuitSet

@[simp]
theorem mem_circuits_toOrientedMatroid :
    X ∈ O.toOrientedMatroid.circuits ↔ O.toSet X ∈ O.circuits := by
  rw [toOrientedMatroid, OrientedMatroid.circuits_ofCircuits]
  rfl

/-- **The underlying matroid**, a matroid on the set of the pairs `{x, x*}`. -/
def underlying : Matroid O.Pair := O.toOrientedMatroid.toMatroid

/-- **The circuits of the underlying matroid** are the images `C̄` of the circuits `C`. -/
theorem isCircuit_underlying_iff {S : Set O.Pair} :
    O.underlying.IsCircuit S ↔ ∃ C ∈ O.circuits, O.pair '' C = S := by
  rw [underlying, OrientedMatroid.isCircuit_toMatroid_iff]
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨O.toSet X, O.mem_circuits_toOrientedMatroid.1 hX, O.pair_image_toSet X⟩
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨X, hX, rfl⟩ := O.exists_signedCircuit hC
    exact ⟨X, O.mem_circuits_toOrientedMatroid.2 hX, (O.pair_image_toSet X).symm⟩

@[simp]
theorem ground_underlying : O.underlying.E = univ := OrientedMatroid.ground_toMatroid _

/-- The rank of an oriented matroid is the rank of the underlying matroid. -/
def rank : ℕ := O.toOrientedMatroid.rank

theorem coe_rank : (O.rank : ℕ∞) = O.underlying.eRank := OrientedMatroid.coe_rank _

end InvolutionOrientedMatroid

/-! ### From sign vectors to sets with an involution -/

namespace InvolutionOrientedMatroid

variable {I : Type*}

/-- The subset of `I × ℤˣ` of a sign vector on `I`. -/
def graphSet (X : I → SignType) : Set (I × ℤˣ) := {p | X p.1 = SignType.sign (p.2 : ℤ)}

private theorem units_aux : ∀ u : ℤˣ, SignType.sign ((-u : ℤˣ) : ℤ) = -SignType.sign (u : ℤ) := by
  decide

private theorem units_aux' : ∀ a : SignType, a ≠ 0 → ∃ u : ℤˣ, a = SignType.sign (u : ℤ) := by
  decide

private theorem units_aux'' : ∀ u : ℤˣ, SignType.sign (u : ℤ) ≠ 0 := by decide

private theorem units_aux₃ : ∀ u : ℤˣ, SignType.sign (u : ℤ) ≠ -SignType.sign (u : ℤ) := by decide

theorem graphSet_neg (X : I → SignType) :
    graphSet (-X) = (fun p : I × ℤˣ => (p.1, -p.2)) '' graphSet X := by
  ext ⟨i, u⟩
  constructor
  · intro h
    refine ⟨(i, -u), ?_, by simp⟩
    change X i = _
    rw [units_aux, ← (h : -X i = _)]
    exact (neg_neg _).symm
  · rintro ⟨⟨j, v⟩, h, h'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    change -X j = _
    rw [units_aux, ← (h : X j = _)]

theorem conforms_of_graphSet_subset {X Y : I → SignType} (h : graphSet X ⊆ graphSet Y) :
    ∀ i, X i ≠ 0 → Y i = X i := by
  intro i hi
  obtain ⟨u, hu⟩ := units_aux' _ hi
  exact (h (show (i, u) ∈ graphSet X from hu) : Y i = _).trans hu.symm

theorem graphSet_injective : Function.Injective (graphSet (I := I)) := by
  intro X Y h
  funext i
  by_cases hi : X i = 0
  · by_contra hne
    exact hne (conforms_of_graphSet_subset h.symm.subset i fun h => hne (hi.trans h.symm))
  · exact (conforms_of_graphSet_subset h.subset i hi).symm

/-- **The oriented matroid `(I × ℤˣ, *, 𝒞)` of an oriented matroid on `I`**: the involution is
`(i, u)* = (i, -u)`, and the circuits are the sets of the signed circuits. -/
def ofOrientedMatroid [Finite I] (M : OrientedMatroid I) : InvolutionOrientedMatroid (I × ℤˣ) where
  star p := (p.1, -p.2)
  star_star p := by simp
  star_ne p h := by
    have h1 := congrArg Prod.snd h
    change -p.2 = p.2 at h1
    generalize p.2 = u at h1
    revert u
    decide
  circuits := graphSet '' M.circuits
  nonempty := by
    rintro _ ⟨X, hX, rfl⟩
    have h0 : X ≠ 0 := fun h => M.isSignedCircuitSet_circuits.zero_notMem (h ▸ hX)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
    obtain ⟨u, hu⟩ := units_aux' _ hi
    exact ⟨(i, u), hu⟩
  clutter := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ hne h
    have h1 := conforms_of_graphSet_subset h
    have h0 : X ≠ 0 := fun h => M.isSignedCircuitSet_circuits.zero_notMem (h ▸ hX)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
    rcases M.isSignedCircuitSet_circuits.eq_or_eq_neg hY hX fun i hi => by
      by_contra hX0
      exact hX0 ((h1 i hX0).symm.trans hi) with rfl | rfl
    · exact hne rfl
    · have h2 := h1 i hi
      have h3 : (-Y) i ≠ 0 := hi
      rw [Pi.neg_apply] at h2 h3
      generalize Y i = a at h2 h3
      revert a
      decide
  star_mem := by
    rintro _ ⟨X, hX, rfl⟩
    exact ⟨-X, M.isSignedCircuitSet_circuits.neg_mem hX, graphSet_neg X⟩
  inter_star := by
    rintro _ ⟨X, hX, rfl⟩
    rw [← graphSet_neg]
    ext ⟨i, u⟩
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro (h : X i = _) (h' : -X i = _)
    rw [h] at h'
    exact units_aux₃ u h'.symm
  elim := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ hne ⟨i, u⟩ ⟨h1, h2⟩
    rw [← graphSet_neg] at hne h2
    obtain ⟨Z, hZ, hZ0, hZ1⟩ := M.isSignedCircuitSet_circuits.elim hX hY
      (fun h => hne (by rw [h])) (e := i)
      ⟨(h1 : X i = _) ▸ units_aux'' u, (h1 : X i = _).trans (h2 : (-Y) i = _).symm⟩
    refine ⟨graphSet Z, ⟨Z, hZ, rfl⟩, ?_⟩
    rintro ⟨j, v⟩ (hj : Z j = _)
    have hj0 : Z j ≠ 0 := hj ▸ units_aux'' v
    refine ⟨((hZ1 j).resolve_left hj0).imp (fun h => h.symm.trans hj) fun h => h.symm.trans hj, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, not_or, not_and]
    exact ⟨fun h => absurd (h ▸ hZ0) hj0, fun h => absurd (h ▸ hZ0) hj0⟩

end InvolutionOrientedMatroid

end TopComb
