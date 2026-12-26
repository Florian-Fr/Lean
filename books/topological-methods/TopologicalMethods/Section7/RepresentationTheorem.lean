module

public import TopComb.PseudosphereArrangements.Overview

/-!
# Section 7: the topological representation theorem

A. Björner, *Topological methods*, Section 7, pp. 1835–1836.

An arrangement of pseudospheres in the sphere `S^{d-1}` with the finite index set `I` is a
`PseudosphereArrangement I S^{d-1}`. Its fields are the conditions of p. 1835.

* `𝒜.pseudosphere i` is a pseudosphere with the closed sides `𝒜.side i 1` and `𝒜.side i (-1)`:
  a homeomorphism of a standard sphere with `S^{d-1}` carries the equator and the two closed
  hemispheres to these three sets (`IsSidedPseudosphere`). Different indices give different
  pseudospheres.
* (AP1) Every nonempty intersection `S_A` of pseudospheres is homeomorphic to a sphere.
* (AP2) If `S_A` is nonempty and `i` is an index, then `S_A ⊆ S_i`, or `S_A ∩ S_i` is a pseudosphere
  in `S_A` with the closed sides `S_A ∩ 𝒜.side i 1` and `S_A ∩ 𝒜.side i (-1)`.

The oriented matroid `(E, *, 𝒞)` of `𝒜` is `𝒜.toInvolution`. The element `(i, u)` of its ground set
`E = I × ℤˣ` stands for the closed side `𝒜.side i u`.
-/

public section

open TopComb TopComb.PseudosphereArrangements Set Metric

namespace TopologicalMethods

/-- **Theorem 7.1 (i)** (p. 1836; J. Folkman and J. Lawrence, 1978): an arrangement `𝒜` of
pseudospheres in the sphere `S^{d-1}` defines an oriented matroid `𝒜.toInvolution`. In detail:

* different elements `(i, u)` of the ground set stand for different closed sides;
* the involution `*` exchanges the two closed sides of a pseudosphere;
* the circuits are the minimal sets `A` of closed sides with `A ∩ A* = ∅` whose union is `S^{d-1}`;
* no circuit has fewer than three elements;
* if `𝒜` is essential, then the rank is `d`. -/
theorem theorem_7_1_i {I : Type*} [Finite I] {d : ℕ} (hd : d ≠ 0)
    (𝒜 : PseudosphereArrangement I (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    (Function.Injective fun p : I × ℤˣ => 𝒜.side p.1 p.2) ∧
      (∀ i u, 𝒜.toInvolution.star (i, u) = (i, -u)) ∧
      (∀ C : Set (I × ℤˣ), C ∈ 𝒜.toInvolution.circuits ↔
        Minimal (fun A => A ∩ 𝒜.toInvolution.star '' A = ∅ ∧ ⋃ p ∈ A, 𝒜.side p.1 p.2 = univ) C) ∧
      (∀ C ∈ 𝒜.toInvolution.circuits, 3 ≤ C.ncard) ∧
      (𝒜.IsEssential → 𝒜.toInvolution.rank = d) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  exact ⟨𝒜.side_injective, fun _ _ => rfl, 𝒜.mem_circuits_iff, 𝒜.three_le_ncard,
    𝒜.rank_toInvolution⟩

/-- **Theorem 7.1 (ii)** (p. 1836; J. Folkman and J. Lawrence, 1978): every oriented matroid of rank
`d ≥ 1` without circuits of fewer than three elements is the oriented matroid of an essential
arrangement of pseudospheres in the sphere `S^{d-1}`. The index set is the set of the pairs
`x̄ = {x, x*}`. -/
theorem theorem_7_1_ii {E : Type*} [Finite E] (O : InvolutionOrientedMatroid E) {d : ℕ} (hd : d ≠ 0)
    (hO : O.rank = d) (hs : ∀ C ∈ O.circuits, 3 ≤ C.ncard) :
    ∃ 𝒜 : PseudosphereArrangement O.Pair (sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      𝒜.IsEssential ∧ Nonempty (O.Iso 𝒜.toInvolution) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  exact exists_pseudosphereArrangement_iso O hO hs

/-- **Theorem 7.1 (iii)** (p. 1836; J. Folkman and J. Lawrence, 1978): `𝒜 ↦ 𝒜.toInvolution` induces
a one-to-one correspondence between essential arrangements of pseudospheres in `S^{d-1}` and
oriented matroids of rank `d`, up to equivalence, for `d ≥ 1`.

* Two arrangements in `S^{d-1}` are equivalent, that is, there is a homeomorphism of `S^{d-1}` that
  carries the pseudospheres of the first one to those of the second one, if and only if there is an
  isomorphism of their oriented matroids: a bijection of the ground sets that commutes with `*` and
  preserves the circuits. This holds also for arrangements that are not essential.
* Every oriented matroid of rank `d` without circuits of fewer than three elements is isomorphic to
  the oriented matroid of an essential arrangement. -/
theorem theorem_7_1_iii.{u} {d : ℕ} (hd : d ≠ 0) :
    (∀ (I J : Type u) [Finite I] [Finite J]
      (𝒜 : PseudosphereArrangement I (sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
      (ℬ : PseudosphereArrangement J (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)),
      (∃ φ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (fun S => φ '' S) '' range 𝒜.pseudosphere = range ℬ.pseudosphere) ↔
          Nonempty (𝒜.toInvolution.Iso ℬ.toInvolution)) ∧
    ∀ (E : Type u) [Finite E] (O : InvolutionOrientedMatroid E), O.rank = d →
      (∀ C ∈ O.circuits, 3 ≤ C.ncard) →
      ∃ (I : Type u) (_ : Finite I)
        (𝒜 : PseudosphereArrangement I (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)),
        𝒜.IsEssential ∧ Nonempty (O.Iso 𝒜.toInvolution) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  refine ⟨fun I J _ _ 𝒜 ℬ => 𝒜.equivalent_iff_nonempty_iso ℬ, fun E _ O hO hs => ?_⟩
  obtain ⟨𝒜, h1, h2⟩ := exists_pseudosphereArrangement_iso O hO hs
  exact ⟨O.Pair, inferInstance, 𝒜, h1, h2⟩

/-- **Theorem 7.1 (iii), with labels** (p. 1836): let `π` be a bijection of the index sets of two
arrangements in `S^{d-1}`, `d ≥ 1`, and let `ε` be a choice of signs. If the bijection
`(i, u) ↦ (π i, ε i u)` preserves the circuits, then it is induced by a homeomorphism of the sphere
that carries the closed side `𝒜.side i u` to `ℬ.side (π i) (ε i * u)`. -/
theorem theorem_7_1_iii_labeled {I J : Type*} [Finite I] [Finite J] {d : ℕ} (hd : d ≠ 0)
    (𝒜 : PseudosphereArrangement I (sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (ℬ : PseudosphereArrangement J (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (π : I ≃ J)
    (ε : I → ℤˣ) (h : ∀ C : Set (I × ℤˣ), (fun p : I × ℤˣ => (π p.1, ε p.1 * p.2)) '' C ∈
      ℬ.toInvolution.circuits ↔ C ∈ 𝒜.toInvolution.circuits) :
    ∃ φ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ i u, φ '' 𝒜.side i u = ℬ.side (π i) (ε i * u) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  obtain ⟨φ, -, h1⟩ := 𝒜.exists_homeomorph_of_isSignedIso ℬ (π := π) (ε := ε)
    (OrientedMatroid.isSignedIso_iff_circuits.2 fun X => by
      have h2 := h (InvolutionOrientedMatroid.graphSet (OrientedMatroid.twist π ε X))
      have h3 := InvolutionOrientedMatroid.image_signedEquiv_graphSet π ε X
      rw [← InvolutionOrientedMatroid.mem_circuits_ofOrientedMatroid,
        ← InvolutionOrientedMatroid.mem_circuits_ofOrientedMatroid, ← h3]
      exact h2.symm)
  exact ⟨φ, h1⟩

/-- **Section 7, redundant axioms** (p. 1836; A. Mandel, 1982): the additional assumptions in the
definition of Folkman and Lawrence are redundant. The chapter does not list these assumptions. The
statement here is for the condition that the nonempty intersections of closed sides are spheres or
balls, which follows from (AP1) and (AP2): for an arrangement of pseudospheres in a sphere every
intersection of closed sides is empty, homeomorphic to a sphere, or homeomorphic to a closed ball.
-/
theorem section_7_mandel {I : Type*} [Finite I] {d : ℕ}
    (𝒜 : PseudosphereArrangement I (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (B : Set (I × ℤˣ)) :
    ⋂ p ∈ B, 𝒜.side p.1 p.2 = ∅ ∨
      (∃ j, Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1 ≃ₜ
        (⋂ p ∈ B, 𝒜.side p.1 p.2 : Set _))) ∨
      ∃ j, Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin j)) 1 ≃ₜ
        (⋂ p ∈ B, 𝒜.side p.1 p.2 : Set _)) :=
  𝒜.iInter_side_eq_empty_or B

end TopologicalMethods
