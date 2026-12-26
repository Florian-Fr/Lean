module

public import TopComb.AcyclicCat.HallTheorem
public import TopComb.AlgebraicShifting.BjornerKalai
public import TopComb.MonomialIdeals.ProjectivePlaneSix
public import TopComb.SimplicialTopology.BettiNumbers

/-!
# Section 9: homology and the Euler characteristic

A. Björner, *Topological methods*, items 9.11–9.15, pp. 1846–1847.

For a simplicial complex `Δ` with linearly ordered vertices and a commutative ring `R`:

* the group `H_i(Δ; R)` is `(orderedSimplicialChainComplex Δ R).homology i`, for `i ≥ 0`;
* the group `H̃_i(Δ; R)` is `ReducedHomology R Δ (i + 1)`, for `i ≥ -1`: the index is the number of
  vertices of the faces in the chains, so that the degree `-1` of the empty face gets the index `0`.

`item_9_11_chains` and `item_9_11_reduced_chains` describe the chain complexes.
-/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti Module
open TauCeti.AbstractSimplicialComplex (orderComplex)
open TopComb TopComb.PosetProducts TopComb.SetChain TopComb.SimplicialTopology
open CategoryTheory
open scoped DirectSum TensorProduct ContinuousMap

namespace TopologicalMethods

/-! ### 9.11: homology and reduced homology -/

section Definitions

variable {V : Type} [LinearOrder V]

/-- **9.11** (p. 1846), the homology `H_i(Δ; R)` is the homology of the complex whose `i`-chains are
the linear combinations of the `i`-dimensional faces, with the alternating sum of the faces
opposite to the vertices as boundary. -/
theorem item_9_11_chains (K : AbstractSimplicialComplex V) (R : Type) [CommRing R] (i : ℕ) :
    (orderedSimplicialChainComplex K R).X i = ModuleCat.of R (RealizationCell K i →₀ R) ∧
      (orderedSimplicialChainComplex K R).d (i + 1) i =
        eqToHom (orderedSimplicialChainComplex_X R (i + 1)) ≫
          ModuleCat.ofHom (OrderedSimplicialChain.boundary (K := K) R i) ≫
            eqToHom (orderedSimplicialChainComplex_X R i).symm ∧
      ∀ (c : RealizationCell K (i + 1)) (a : R), OrderedSimplicialChain.boundary R i (.single c a) =
        ∑ j : Fin (i + 2), (-1 : R) ^ (j : ℕ) • Finsupp.single (c.face j) a :=
  ⟨orderedSimplicialChainComplex_X R i, orderedSimplicialChainComplex_d R i,
    OrderedSimplicialChain.boundary_single R⟩

/-- **9.11** (p. 1846), the reduced homology `H̃_{j-1}(Δ; R)` is the homology in degree `j` of the
complex whose chains in degree `j` are the linear combinations of the faces with `j` vertices, the
empty face included, with the alternating sum of the faces opposite to the vertices as boundary. -/
theorem item_9_11_reduced_chains (K : PreAbstractSimplicialComplex V) (R : Type) [CommRing R]
    (j : ℕ) :
    ReducedHomology R K j = (faceComplex R (S := {s | s = ∅ ∨ s ∈ K}) augFaces_down).homology j ∧
      (faceComplex R (S := {s | s = ∅ ∨ s ∈ K}) augFaces_down).X j =
        ModuleCat.of R (Finsupp.supported R R {s | (s = ∅ ∨ s ∈ K) ∧ s.card = j}) ∧
      ((faceComplex R (S := {s | s = ∅ ∨ s ∈ K}) augFaces_down).d (j + 1) j =
        ModuleCat.ofHom (faceBoundary R augFaces_down j)) ∧
      ∀ s : faces {s | s = ∅ ∨ s ∈ K} (j + 1),
        (faceBoundary R augFaces_down j (faceChain R s)).1 =
          ∑ v ∈ s.1, (-1 : R) ^ (s.1.filter (· < v)).card • Finsupp.single (s.1.erase v) 1 :=
  ⟨rfl, rfl, faceComplex_d R augFaces_down j, fun s => bd_single_one R s.1⟩

/-- **9.11** (p. 1846), the degenerate case: `H̃_{-1}(∅) = ℤ` and `H̃_i(∅) = 0` for `i ≠ -1`. -/
theorem item_9_11_empty :
    Nonempty (ReducedHomology ℤ (⊥ : PreAbstractSimplicialComplex V) 0 ≃ₗ[ℤ] ℤ) ∧
      ∀ j ≠ 0, Subsingleton (ReducedHomology ℤ (⊥ : PreAbstractSimplicialComplex V) j) :=
  ⟨nonempty_reducedHomology_bot_zero, fun _ hj =>
    subsingleton_reducedHomology_of_card_lt (Nat.pos_of_ne_zero hj) fun _ hs => hs.elim⟩

/-- **9.11** (p. 1846): for `Δ ≠ ∅` the group `H̃_i(Δ)` is zero for all `i < 0` and all `i > dim Δ`,
with coefficients in any commutative ring. -/
theorem item_9_11_degrees (R : Type) [CommRing R] {K : PreAbstractSimplicialComplex V} (hK : K ≠ ⊥)
    {d : ℕ} (hd : ∀ s ∈ K, s.card ≤ d + 1) :
    Subsingleton (ReducedHomology R K 0) ∧ ∀ i > d, Subsingleton (ReducedHomology R K (i + 1)) := by
  obtain ⟨s, hs⟩ := exists_mem_of_ne_bot hK
  exact ⟨subsingleton_reducedHomology_zero hs, fun i hi =>
    subsingleton_reducedHomology_of_card_lt i.succ_pos fun s hs => (hd s hs).trans_lt (by omega)⟩

/-- **9.11** (p. 1846): `H̃₀(Δ) ≅ ℤ^{c-1}`, where `c` is the number of connected components of the
nonempty complex `Δ`. -/
theorem item_9_11_zero [Nonempty V] (K : AbstractSimplicialComplex V)
    [Finite (ConnectedComponents K.Realization)] :
    Nonempty (ReducedHomology ℤ K.toPreAbstractSimplicialComplex 1 ≃ₗ[ℤ]
      (Fin (Nat.card (ConnectedComponents K.Realization) - 1) → ℤ)) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨e⟩ := nonempty_redHom_zero_equiv ℤ K v
  have hfin : Finite (VertexComponents.Components K) :=
    .of_equiv _ (connectedComponentsEquiv K).symm
  have hcard : Nat.card {c : VertexComponents.Components K // c ≠ VertexComponents.ofVertex K v} =
      Nat.card (ConnectedComponents K.Realization) - 1 := by
    classical
    have := Fintype.ofFinite (VertexComponents.Components K)
    rw [← Nat.card_congr (connectedComponentsEquiv K), Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  exact ⟨((reducedHomologyEquiv ℤ _ 0).symm.trans e).trans ((Finsupp.domLCongr
    (Finite.equivFinOfCardEq hcard)).trans (Finsupp.linearEquivFunOnFinite ℤ ℤ _))⟩

/-- **9.11** (p. 1846): `H_i(Δ) ≅ H̃_i(Δ)` for all `i ≠ -1, 0`. In the printed convention both
groups are zero for `i < -1`. -/
theorem item_9_11_unreduced (R : Type) [CommRing R] (K : AbstractSimplicialComplex V) {i : ℕ}
    (hi : i ≠ 0) : Nonempty ((orderedSimplicialChainComplex K R).homology i ≃ₗ[R]
      ReducedHomology R K.toPreAbstractSimplicialComplex (i + 1)) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  exact nonempty_homology_succ_equiv R K i

/-- **9.11** (p. 1846): `H₀(Δ) ≅ H̃₀(Δ) ⊕ ℤ` for `Δ ≠ ∅`, with coefficients in any commutative
ring. -/
theorem item_9_11_unreduced_zero [Nonempty V] (R : Type) [CommRing R]
    (K : AbstractSimplicialComplex V) :
    Nonempty ((orderedSimplicialChainComplex K R).homology 0 ≃ₗ[R]
      ReducedHomology R K.toPreAbstractSimplicialComplex 1 × R) :=
  nonempty_homology_zero_equiv_prod R K

end Definitions

/-! ### 9.12: joins -/

section Joins

variable {V W : Type} [LinearOrder V] [LinearOrder W] [LinearOrder (V ⊕ W)]
  (K : PreAbstractSimplicialComplex V) (L : PreAbstractSimplicialComplex W)

/-- **(9.12)** (p. 1847). If at least one of `H̃_p(Δ₁)` and `H̃_q(Δ₂)` is torsion-free whenever
`p + q = i - 1`, then `H̃_{i+1}(Δ₁ * Δ₂) ≅ ⨁_{p+q=i} H̃_p(Δ₁) ⊗ H̃_q(Δ₂)`. With `p' = p + 1` and
`q' = q + 1` the condition is `p' + q' = i + 1`, and the sum is over `p' + q' = i + 2`. The
complexes may be empty or infinite, and `n` is `i + 2`, so that the case
`i + 1 = -1` is included. -/
theorem formula_9_12 (n : ℕ) (h : ∀ p q, p + q + 1 = n →
      Module.IsTorsionFree ℤ (ReducedHomology ℤ K p) ∨
        Module.IsTorsionFree ℤ (ReducedHomology ℤ L q)) :
    Nonempty (ReducedHomology ℤ (K.join L) n ≃+ ⨁ x : Finset.antidiagonal n,
      ReducedHomology ℤ K x.1.1 ⊗[ℤ] ReducedHomology ℤ L x.1.2) :=
  nonempty_reducedHomology_join_addEquiv K L n h

/-- **(9.12)** (p. 1847) for coefficients in a field: the decomposition holds without any
restriction. -/
theorem formula_9_12_field (k : Type) [Field k] (n : ℕ) :
    Nonempty (ReducedHomology k (K.join L) n ≃ₗ[k] ⨁ x : Finset.antidiagonal n,
      ReducedHomology k K x.1.1 ⊗[k] ReducedHomology k L x.1.2) :=
  (nonempty_reducedHomology_join_equiv K L n fun _ _ _ => .inl inferInstance).map (·.symm)

end Joins

/-! ### 9.13: the Euler–Poincaré formula -/

section EulerCharacteristic

variable {V : Type} [LinearOrder V] [Finite V] (K : AbstractSimplicialComplex V)

omit [Finite V] [LinearOrder V] in
private theorem ncard_faces (i : ℕ) : K.faceCount i = {s | s ∈ K ∧ s.card = i + 1}.ncard := by
  rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
  rfl

/-- **9.13** (p. 1847), the Betti numbers: `rank H_i(Δ) = dim H_i(Δ; ℚ)` for a finite complex. -/
theorem item_9_13_betti (i : ℕ) :
    finrank ℤ ((orderedSimplicialChainComplex K ℤ).homology i) =
      finrank ℚ ((orderedSimplicialChainComplex K ℚ).homology i) :=
  finrank_homology_int K ℚ i

/-- **9.13** (p. 1847): the formula (9.13) is valid with `β_i = dim H_i(Δ; k)` for an arbitrary
field `k`. -/
theorem formula_9_13_field (k : Type) [Field k] (d : ℕ) (hd : ∀ s ∈ K, s.card ≤ d + 1) :
    ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * ({s | s ∈ K ∧ s.card = i + 1}.ncard : ℤ) =
      ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i *
        finrank k ((orderedSimplicialChainComplex K k).homology i) := by
  simp only [← ncard_faces]
  exact sum_card_faces_eq_sum_finrank_homology K k d hd

/-- **(9.13)** (p. 1847), the Euler–Poincaré formula for a finite complex of dimension at most `d`:
`∑ (-1)^i card Δ^i = ∑ (-1)^i β_i`, where `card Δ^i` is the number of `i`-dimensional faces and
`β_i = rank H_i(Δ)`. The terms with `i > d` are zero. -/
theorem formula_9_13 (d : ℕ) (hd : ∀ s ∈ K, s.card ≤ d + 1) :
    ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * ({s | s ∈ K ∧ s.card = i + 1}.ncard : ℤ) =
      ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i *
        finrank ℤ ((orderedSimplicialChainComplex K ℤ).homology i) := by
  simp only [item_9_13_betti]
  exact formula_9_13_field K ℚ d hd

omit [LinearOrder V] in
/-- **9.13** (p. 1847), the Euler characteristic `χ(Δ)` is the common value of the two sides of
(9.13), and the reduced Euler characteristic is `χ̃(Δ) = χ(Δ) - 1`. -/
theorem item_9_13_euler_characteristic (d : ℕ) (hd : ∀ s ∈ K, s.card ≤ d + 1) :
    K.eulerChar =
        ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * ({s | s ∈ K ∧ s.card = i + 1}.ncard : ℤ) ∧
      K.reducedEulerChar = K.eulerChar - 1 :=
  ⟨by simpa only [ncard_faces] using
    AbstractSimplicialComplex.eulerChar_eq_sum_faceCount (Set.toFinite K.faces) hd,
    K.reducedEulerChar_eq_sub_one⟩

/-- **9.13** (p. 1847): the individual Betti numbers may depend on the field. For the triangulation
of the projective plane with six vertices the first Betti number over `ℚ` is `0`, and the first
Betti number over the field with two elements is not `0`. -/
theorem item_9_13_dependence : ∃ K : AbstractSimplicialComplex (Fin 6),
    finrank ℚ ((orderedSimplicialChainComplex K ℚ).homology 1) = 0 ∧
      finrank (ZMod 2) ((orderedSimplicialChainComplex K (ZMod 2)).homology 1) ≠ 0 := by
  let K : AbstractSimplicialComplex (Fin 6) :=
    { MonomialIdeals.projectivePlaneSix with
      singleton_mem := fun v => ⟨Finset.singleton_nonempty v, by revert v; decide⟩ }
  have key (k : Type) [Field k] : finrank k ((orderedSimplicialChainComplex K k).homology 1) =
      finrank k (RedHom k (augFaces MonomialIdeals.projectivePlaneSix) 1) := by
    obtain ⟨e⟩ := nonempty_homology_succ_equiv k K 0
    rw [e.finrank_eq, ← (reducedHomologyEquiv k _ 1).finrank_eq]
  refine ⟨K, ?_, ?_⟩
  · rw [key]
    have := subsingleton_redHom_iff.2
      (MonomialIdeals.acyc_two_projectivePlaneSix_iff (k := ℚ) |>.2 two_ne_zero)
    exact finrank_zero_of_subsingleton
  · rw [key]
    intro h
    have hs := finrank_zero_iff.1 h
    exact MonomialIdeals.acyc_two_projectivePlaneSix_iff.1 (subsingleton_redHom_iff.1 hs)
      (by decide)

/-- **9.13** (p. 1847), the additional relations between the face numbers `f_i` and the Betti
numbers `β_i` (Björner and Kalai 1988). Let `f` and `β` be sequences of nonnegative integers that
vanish from the index `N` on, and put `χ_d = ∑_{j ≥ 0} (-1)^j (f_{d+j} - β_{d+j})`. There is a
nonempty finite complex with `f_d` faces of dimension `d` and `dim H̃_d(Δ; k) = β_d` for all `d ≥ 0`
if and only if `χ₀ = 1` and `∂_{d+1}(χ_{d+1} + β_d) ≤ χ_d` for all `d ≥ 0`, where `∂` is the
function of the theorem of Kruskal and Katona. -/
theorem item_9_13_bjorner_kalai (k : Type) [Field k] {f β : ℕ → ℕ} {N : ℕ}
    (hf : ∀ d, N ≤ d → f d = 0) (hβ : ∀ d, N ≤ d → β d = 0) :
    (∃ (n : ℕ) (K : PreAbstractSimplicialComplex (Fin n)), K ≠ ⊥ ∧
        (∀ d, {s | s ∈ K ∧ s.card = d + 1}.ncard = f d) ∧
          ∀ d, finrank k (ReducedHomology k K (d + 1)) = β d) ↔
      AlgebraicShifting.alternatingTail f β N 0 = 1 ∧ ∀ d,
        (AlgebraicShifting.lowerShadowBound (d + 1)
          ((AlgebraicShifting.alternatingTail f β N (d + 1)).toNat + β d) : ℤ) ≤
            AlgebraicShifting.alternatingTail f β N d := by
  rw [← AlgebraicShifting.exists_complex_iff k hf hβ]
  simp only [← (reducedHomologyEquiv k _ _).finrank_eq, PreAbstractSimplicialComplex.faceCount_def]

end EulerCharacteristic

/-! ### 9.14: the Möbius function -/

/-- **(9.14)** (p. 1847), the theorem of P. Hall: `μ(x, y) = χ̃(Δ((x, y)))` for `x < y` in a locally
finite poset, the reduced Euler characteristic of the order complex of the open interval. -/
theorem formula_9_14 {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P] {x y : P}
    (h : x < y) :
    IncidenceAlgebra.mu ℤ x y = (orderComplex (Set.Ioo x y)).reducedEulerChar :=
  (AcyclicCat.mu_eq_reducedEulerChar ℤ h).trans (Int.cast_id)

/-! ### 9.15: homotopy invariance and acyclicity -/

section Acyclic

variable {V W : Type} [LinearOrder V] [LinearOrder W]

/-- **9.15** (p. 1847): complexes of the same homotopy type have isomorphic homology groups in all
dimensions, reduced or not, with coefficients in any commutative ring. -/
theorem item_9_15_invariance (R : Type) [CommRing R] {K : AbstractSimplicialComplex V}
    {L : AbstractSimplicialComplex W} (e : K.Realization ≃ₕ L.Realization) (i : ℕ) :
    Nonempty ((orderedSimplicialChainComplex K R).homology i ≃ₗ[R]
        (orderedSimplicialChainComplex L R).homology i) ∧
      Nonempty (ReducedHomology R K.toPreAbstractSimplicialComplex i ≃ₗ[R]
        ReducedHomology R L.toPreAbstractSimplicialComplex i) :=
  ⟨nonempty_homology_equiv_of_homotopyEquiv R e i,
    nonempty_reducedHomology_equiv_of_homotopyEquiv R e i⟩

/-- **9.15** (p. 1847): the complex `Δ` is `k`-acyclic over `R` if `H̃_i(Δ; R) = 0` for all
`i ≤ k`. -/
def IsKAcyclic (R : Type) [CommRing R] (K : PreAbstractSimplicialComplex V) (k : ℤ) : Prop :=
  ∀ j : ℕ, (j : ℤ) - 1 ≤ k → Subsingleton (ReducedHomology R K j)

/-- **9.15** (p. 1847): the complex `Δ` is acyclic over `R` if `H̃_i(Δ; R) = 0` for all `i`. -/
def IsAcyclic (R : Type) [CommRing R] (K : PreAbstractSimplicialComplex V) : Prop :=
  ∀ j : ℕ, Subsingleton (ReducedHomology R K j)

/-- **9.15** (p. 1847), the `k`-acyclic complexes for `k ≥ -2` are the complexes which are acyclic
below `k + 2` vertices in the sense of the library. -/
theorem item_9_15_isAcyclicBelow (R : Type) [CommRing R] [Nontrivial R]
    (K : PreAbstractSimplicialComplex V) (m : ℕ) :
    IsKAcyclic R K ((m : ℤ) - 2) ↔ IsAcyclicBelow R K m := by
  rw [isAcyclicBelow_iff_subsingleton_reducedHomology]
  exact forall_congr' fun j => imp_congr_left (by omega)

/-- **9.15** (p. 1847): `(-1)`-acyclic means nonempty. -/
theorem item_9_15_neg_one (R : Type) [CommRing R] [Nontrivial R]
    (K : PreAbstractSimplicialComplex V) : IsKAcyclic R K (-1) ↔ K ≠ ⊥ := by
  refine (item_9_15_isAcyclicBelow R K 1).trans ⟨fun h => ?_, fun h => ?_⟩
  · rintro rfl
    exact h.exists_mem.choose_spec
  · obtain ⟨s, hs⟩ := exists_mem_of_ne_bot h
    exact isAcyclicBelow_one_of_mem hs

/-- **9.15** (p. 1847): `0`-acyclic means nonempty and connected. -/
theorem item_9_15_zero (R : Type) [CommRing R] [Nontrivial R] (K : AbstractSimplicialComplex V) :
    IsKAcyclic R K.toPreAbstractSimplicialComplex 0 ↔
      Nonempty K.Realization ∧ ConnectedSpace K.Realization := by
  refine (item_9_15_isAcyclicBelow R _ 2).trans ?_
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · refine iff_of_false (fun h => hV.false (h.mono one_le_two).exists_mem.choose) fun h => ?_
    obtain ⟨x⟩ := h.1
    exact hV.false (VertexComponents.supportVertex K x)
  obtain ⟨e⟩ := nonempty_redHom_zero_equiv R K v
  have h0 := isAcyclicBelow_iff_subsingleton_reducedHomology (R := R)
    (K := K.toPreAbstractSimplicialComplex) (m := 2)
  have hx : Nonempty K.Realization := ⟨K.vertex v⟩
  rw [h0, and_iff_right hx]
  let c := VertexComponents.ofVertex K v
  have h1 : (∀ j < 2, Subsingleton (ReducedHomology R K.toPreAbstractSimplicialComplex j)) ↔
      IsEmpty {d : VertexComponents.Components K // d ≠ c} := by
    have h2 : Subsingleton (ReducedHomology R K.toPreAbstractSimplicialComplex 1) ↔
        Subsingleton ({d : VertexComponents.Components K // d ≠ c} →₀ R) :=
      ((reducedHomologyEquiv R _ 0).symm.trans e).toEquiv.subsingleton_congr
    refine ⟨fun h => ⟨fun d => ?_⟩, fun h j hj => ?_⟩
    · have := h2.1 (h 1 one_lt_two)
      exact one_ne_zero (Finsupp.single_eq_zero.1 (Subsingleton.elim (Finsupp.single d (1 : R)) 0))
    · interval_cases j
      · exact subsingleton_reducedHomology_zero (K.singleton_mem v)
      · exact h2.2 inferInstance
  rw [h1, connectedSpace_iff_connectedComponent]
  constructor
  · refine fun h => ⟨K.vertex v, Set.eq_univ_of_forall fun y =>
      ConnectedComponents.coe_eq_coe'.1 ?_⟩
    have key (d) : d = c := by_contra fun hd => h.false ⟨d, hd⟩
    exact (connectedComponentsEquiv K).symm.injective ((key _).trans (key _).symm)
  · rintro ⟨x, hx⟩
    refine ⟨fun d => d.2 ((connectedComponentsEquiv K).injective ?_)⟩
    have key (d) : d = ConnectedComponents.mk x := by
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
      exact ConnectedComponents.coe_eq_coe'.2 (hx ▸ Set.mem_univ y)
    exact (key _).trans (key _).symm

/-- **9.15** (p. 1847), a complex is acyclic if and only if it is `k`-acyclic for all `k`. -/
theorem item_9_15_acyclic (R : Type) [CommRing R] (K : PreAbstractSimplicialComplex V) :
    IsAcyclic R K ↔ ∀ k, IsKAcyclic R K k :=
  ⟨fun h _ j _ => h j, fun h j => h _ j le_rfl⟩

end Acyclic

end TopologicalMethods
