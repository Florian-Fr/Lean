module

public import TopComb.ConfigurationIndex.Automorphisms
public import TopComb.ConfigurationIndex.PrimeOrder

/-!
# The Fadell–Husseini index of configuration spaces: overview and examples

The configuration space `F(V, ι)` of the injective families `x : ι → V` is `InjTuple V ι`. A group
`G` that acts on `ι` acts on `F(V, ι)` by `(g x)(i) = x(g⁻¹ i)`; for `ι = G` with the
translations this is the regular action. Let `V` be a real vector space of dimension `d ≥ 2`.

* `TopComb.ConfigurationIndex.TupleAction`: the action, and the representations of a `p`-group on
  the cohomology of `F(V, ι)` in the degrees `0 < i < (d - 1)(p ^ k - p ^ (k - 1))` for a transitive
  action on `p ^ k` points.
* `TopComb.ConfigurationIndex.IndexIdeal`: the index and the partial indices as ideals of the
  cohomology ring of `BG`.
* `TopComb.ConfigurationIndex.Estimate`: for a transitive elementary abelian group on `p ^ k` points
  the index is contained in `H^{≥ (d - 1)(p ^ k - p ^ (k - 1)) + 1}(BG; 𝔽_p)`, and the partial
  indices are zero up to the page `(d - 1)(p ^ k - p ^ (k - 1)) + 1`.
* `TopComb.ConfigurationIndex.FreeOrbitVanishing`, `TopComb.ConfigurationIndex.UpperBound`: for a
  faithful action of a finite group on `n` points the index contains
  `H^{≥ (d - 1)(n - 1) + 1}(BG; k)`.
* `TopComb.ConfigurationIndex.PrimeOrder`: the index for `p` points, in terms of degrees and by
  generators.
* `TopComb.ConfigurationIndex.ChangeOfGroup`, `TopComb.ConfigurationIndex.Automorphisms`: change of
  groups, and the invariance under the automorphisms of `G`, for `(ℤ/p)^k` under `GL_k(ℤ/p)`.

This file has two consequences for equivariant maps and worked examples.

* `isEmpty_equivariantMap_of_free`: there is no `ℤ/p`-map from `F(V, ι)`, `ι` with `p` elements, to a
  free `ℤ/p`-ENR of dimension less than `(d - 1)(p - 1)`.
* `exists_equivariantMap_iff_of_card_eq_prime`: the number `(d - 1)(p - 1)` is the smallest dimension
  of a free `ℤ/p`-ENR that receives a `ℤ/p`-map from `F(V, ι)`.

Reference: P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration
spaces*, J. Topology 8 (2015), 414–456, arXiv:1207.2852, Sections 6 and 7.1.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology TopComb.ConfigurationCohomology

namespace TopComb.ConfigurationIndex

/-! ### Equivariant maps to free spaces of small dimension -/

section FreeSpaces

variable {p d : ℕ} [Fact p.Prime] {ι V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MulAction (Multiplicative (ZMod p)) ι]
  [MulAction.IsPretransitive (Multiplicative (ZMod p)) ι]

/-- **Missing maps to free spaces of small dimension.** Let `ℤ/p` act transitively on a set `ι` with
`p` elements, let `V` be a real vector space of dimension `d ≥ 2`, and let `X` be a Euclidean
neighbourhood retract of covering dimension at most `n < (d - 1)(p - 1)` with a free action of
`ℤ/p`. There is no `ℤ/p`-map `F(V, ι) → X`. -/
theorem isEmpty_equivariantMap_of_free (hι : Nat.card ι = p) (hd : 2 ≤ d)
    (hV : Module.finrank ℝ V = d) {X : Type} [TopologicalSpace X]
    [MulAction (Multiplicative (ZMod p)) X] [ContinuousConstSMul (Multiplicative (ZMod p)) X]
    {n : ℕ} (hX : IsENR X) (hdim : HasCoveringDimLE X n)
    (hfree : ∀ (g : Multiplicative (ZMod p)) (x : X), g • x = x → g = 1)
    (hn : n < (d - 1) * (p - 1)) :
    IsEmpty (EquivariantMap (Multiplicative (ZMod p)) (InjTuple V ι) X) := by
  have : Finite ι := Nat.finite_of_card_ne_zero (by rw [hι]; exact (Fact.out : p.Prime).ne_zero)
  refine ⟨fun f => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : CyclicCohomologyRing.Coh p (n + 1), a ≠ 0 :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ZMod p)).1 (by
      rw [CyclicCohomologyRing.finrank_coh]; exact one_pos)
  refine ha ((injective_iff_map_eq_zero _).1 (injective_borelPull_injTuple (V := V) (ι := ι)
    (k := 1) (fun g : Multiplicative (ZMod p) => ?_) (hι.trans (pow_one p).symm) hd hV (j := n + 1)
      (by rw [pow_one, Nat.sub_self, pow_zero]; exact hn)) a ?_)
  · have h := pow_card_eq_one' (x := g)
    rwa [show Nat.card (Multiplicative (ZMod p)) = p by simp] at h
  · exact cohomologyMap_borelBaseProj_eq_zero_of_free hX hdim hfree (ZMod p) f (Nat.lt_succ_self n) a

/-- **The smallest dimension of a free space below the configuration space of `p` points**: a free
`ℤ/p`-ENR of covering dimension at most `n` that receives a `ℤ/p`-map from `F(V, ι)` exists if and
only if `n ≥ (d - 1)(p - 1)`. -/
theorem exists_equivariantMap_iff_of_card_eq_prime (hι : Nat.card ι = p) (hd : 2 ≤ d)
    (hV : Module.finrank ℝ V = d) (n : ℕ) :
    (∃ (X : Type) (_ : TopologicalSpace X) (_ : MulAction (Multiplicative (ZMod p)) X)
      (_ : ContinuousConstSMul (Multiplicative (ZMod p)) X)
      (_ : EquivariantMap (Multiplicative (ZMod p)) (InjTuple V ι) X), IsENR X ∧
        HasCoveringDimLE X n ∧ ∀ (g : Multiplicative (ZMod p)) (x : X), g • x = x → g = 1) ↔
      (d - 1) * (p - 1) ≤ n := by
  have : Finite ι := Nat.finite_of_card_ne_zero (by rw [hι]; exact (Fact.out : p.Prime).ne_zero)
  refine ⟨fun ⟨X, _, _, _, f, hX, hdim, hfree⟩ => ?_, fun hn => ?_⟩
  · by_contra h
    exact (isEmpty_equivariantMap_of_free hι hd hV hX hdim hfree (not_le.1 h)).false f
  · have := faithfulSMul_of_card_eq_prime (ι := ι) (G := Multiplicative (ZMod p)) (by simp) hι
    obtain ⟨X, i₁, i₂, i₃, f, hX, hdim, hfree⟩ :=
      exists_equivariantMap_realization (G := Multiplicative (ZMod p)) (ι := ι) (V := V)
        (hι ▸ (Fact.out : p.Prime).two_le) (by omega) hV
    rw [hι] at hdim
    exact ⟨X, i₁, i₂, i₃, f, hX, hdim.mono hn, hfree⟩

end FreeSpaces

/-! ### Examples -/

section Examples

open CyclicCohomologyRing

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Two points of the plane: the index is `⟨t²⟩`. -/
example {t : CohomologyGroup (ZMod 2) (BZ 2) 1} (ht : t ≠ 0) :
    indexIdeal (ZMod 2) (Multiplicative (ZMod 2))
        (InjTuple (EuclideanSpace ℝ (Fin 2)) (Multiplicative (ZMod 2))) =
      Ideal.span {cohomologyOf 1 t ^ 2} :=
  indexIdeal_injTuple_two (by simp) le_rfl (by simp) ht

/-- Three points of the plane under the cyclic shift: the index is `⟨e t, t²⟩`. -/
example {e : CohomologyGroup (ZMod 3) (BZ 3) 1} {t : CohomologyGroup (ZMod 3) (BZ 3) 2}
    (he : e ≠ 0) (ht : t ≠ 0) :
    indexIdeal (ZMod 3) (Multiplicative (ZMod 3))
        (InjTuple (EuclideanSpace ℝ (Fin 2)) (Multiplicative (ZMod 3))) =
      Ideal.span {cohomologyOf 1 e * cohomologyOf 2 t ^ 1, cohomologyOf 2 t ^ 2} :=
  indexIdeal_injTuple_odd (p := 3) (by norm_num) (by simp) le_rfl (by simp) he ht

/-- Four points of the plane with the regular action of `(ℤ/2)²`: the index is contained in
`H^{≥ 3}`. -/
example : indexIdeal (ZMod 2) (Multiplicative (Fin 2 → ZMod 2))
      (InjTuple (EuclideanSpace ℝ (Fin 2)) (Multiplicative (Fin 2 → ZMod 2))) ≤
    degreeIdeal (ZMod 2) (TopCat.of (classifyingSpace (Multiplicative (Fin 2 → ZMod 2)))) 3 :=
  indexIdeal_elementaryAbelian_le 2 2 le_rfl

/-- The index of four points of the plane with the regular action of `(ℤ/2)²` contains
`H^{≥ 4}`. -/
example : degreeIdeal (ZMod 2) (TopCat.of (classifyingSpace (Multiplicative (Fin 2 → ZMod 2)))) 4 ≤
    indexIdeal (ZMod 2) (Multiplicative (Fin 2 → ZMod 2))
      (InjTuple (EuclideanSpace ℝ (Fin 2)) (Multiplicative (Fin 2 → ZMod 2))) := by
  have h := degreeIdeal_le_indexIdeal_injTuple (G := Multiplicative (Fin 2 → ZMod 2))
    (ι := Multiplicative (Fin 2 → ZMod 2)) (V := EuclideanSpace ℝ (Fin 2)) one_le_two (by simp)
    (ZMod 2)
  rwa [card_elementaryAbelian] at h

/-- There is no `ℤ/3`-map from the space of three points of `ℝ³` to a free `ℤ/3`-ENR of dimension
three. -/
example {X : Type} [TopologicalSpace X] [MulAction (Multiplicative (ZMod 3)) X]
    [ContinuousConstSMul (Multiplicative (ZMod 3)) X] (hX : IsENR X) (hdim : HasCoveringDimLE X 3)
    (hfree : ∀ (g : Multiplicative (ZMod 3)) (x : X), g • x = x → g = 1) :
    IsEmpty (EquivariantMap (Multiplicative (ZMod 3))
      (InjTuple (EuclideanSpace ℝ (Fin 3)) (Multiplicative (ZMod 3))) X) :=
  isEmpty_equivariantMap_of_free (d := 3) (by simp) (by norm_num) (by simp) hX hdim hfree
    (by norm_num)

end Examples

end TopComb.ConfigurationIndex
