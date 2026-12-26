module

public import TopComb.GraphBraid.DegreeTwo

/-!
# The homology of the spaces of unordered points on a graph

The passage to the patterns without a point at a leaf commutes with the permutations of the points.
Hence the space of `n` unordered points on a finite graph has a finite model whose dimension is at
most `n` and at most the number of vertices of degree at least two. For a connected graph with a
vertex of degree at least three, the last number can be replaced by the number of vertices of degree
at least three. The same holds for the homology of the braid groups of the graph.

## Main results

* `TopComb.Multigraph.nonempty_homotopyEquiv_unordered_leafFreeOrbit`: the model without leaves.
* `TopComb.Multigraph.isZero_singularHomology_unordered`,
  `TopComb.Multigraph.isZero_singularHomology_unordered_of_degree`: **the homology of the space of
  unordered points vanishes** above the number of points and above the number of vertices of degree
  at least two, or at least three.
* `TopComb.Multigraph.isZero_groupHomology_braidGroup`: **the homology of the braid groups of a
  graph vanishes** in the same degrees.

## References

* J. Świątkowski, *Estimates for homological dimension of configuration spaces of graphs*, Colloq.
  Math. 89 (2001), 69–79.
* D. Farley and L. Sabalka, *Discrete Morse theory and graph braid groups*, arXiv:math/0410539.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction CategoryTheory TopComb.InverseBundle
open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.Multigraph

universe u v

variable {V : Type u} {E : Type v} {Γ : Multigraph V E} {n : ℕ}

namespace Pattern

theorem out_smul (σ : Equiv.Perm (Fin n)) (p : Γ.Pattern n) : (σ • p).out = σ • p.out :=
  Pattern.ext rfl fun _ _ => and_congr_left fun _ => σ.symm.injective.ne_iff.symm

theorem leaveLeaves_smul (σ : Equiv.Perm (Fin n)) (p : Γ.Pattern n) :
    (σ • p).leaveLeaves = σ • p.leaveLeaves :=
  Pattern.ext rfl fun _ _ => and_congr_left fun _ => and_congr_left fun _ =>
    σ.symm.injective.ne_iff.symm

theorem smul_mem_leafFree {p : Γ.Pattern n} (hp : p ∈ leafFree Γ n) (σ : Equiv.Perm (Fin n)) :
    σ • p ∈ leafFree Γ n := fun _ v h => hp _ v h

theorem ncard_moving_smul (σ : Equiv.Perm (Fin n)) (p : Γ.Pattern n) :
    (σ • p).moving.ncard = p.moving.ncard := by
  rw [show (σ • p).moving = σ '' p.moving from ?_, ncard_image_of_injective _ σ.injective]
  ext i
  exact ⟨fun h => ⟨σ.symm i, h, σ.apply_symm_apply i⟩, by
    rintro ⟨j, ⟨e, b, h⟩, rfl⟩
    exact ⟨e, b, by rw [place_smul, Equiv.symm_apply_apply, h]⟩⟩

variable (Γ n) in
/-- The orbits of the patterns without a point at a leaf. -/
def leafFreeOrbit : Set (orbitRel.Quotient (Equiv.Perm (Fin n)) (Γ.Pattern n)) :=
  Γ.patternOrbit n '' leafFree Γ n

/-- The points of an orbit of patterns that rest at a leaf begin to move. -/
def outOrbit : orbitRel.Quotient (Equiv.Perm (Fin n)) (Γ.Pattern n) →o
    orbitRel.Quotient (Equiv.Perm (Fin n)) (Γ.Pattern n) where
  toFun := Quotient.map out (by rintro _ q ⟨σ, rfl⟩; exact ⟨σ, (out_smul σ q).symm⟩)
  monotone' := by
    rintro ⟨p⟩ ⟨q⟩ h
    obtain ⟨σ, h⟩ := patternOrbit_le_iff.1 h
    exact patternOrbit_le_iff.2 ⟨σ, by rw [← out_smul]; exact out_mono h⟩

/-- The points of an orbit of patterns leave the leaves. -/
def leaveLeavesOrbit : orbitRel.Quotient (Equiv.Perm (Fin n)) (Γ.Pattern n) →o
    leafFreeOrbit Γ n where
  toFun a := ⟨Quotient.map leaveLeaves (by
    rintro _ q ⟨σ, rfl⟩; exact ⟨σ, (leaveLeaves_smul σ q).symm⟩) a, by
      induction a using Quotient.inductionOn with
      | h p => exact ⟨_, p.leaveLeaves_mem, rfl⟩⟩
  monotone' := by
    rintro ⟨p⟩ ⟨q⟩ h
    obtain ⟨σ, h⟩ := patternOrbit_le_iff.1 h
    exact patternOrbit_le_iff.2 ⟨σ, by rw [← leaveLeaves_smul]; exact leaveLeaves_mono h⟩

/-- **The points can leave the leaves**, also for unordered points. -/
theorem closureRetraction_leaveLeavesOrbit : Nerve.ClosureRetraction
    (OrderEmbedding.subtype (· ∈ leafFreeOrbit Γ n)) leaveLeavesOrbit where
  left_inv := by
    rintro ⟨_, p, hp, rfl⟩
    exact Subtype.ext (congrArg (Γ.patternOrbit n) (leaveLeaves_eq hp))
  exists_closure := by
    refine ⟨outOrbit, ?_, ?_, ?_, ?_⟩
    · rintro ⟨p⟩
      exact (Γ.patternOrbit n).monotone p.le_out
    · rintro ⟨p⟩
      exact congrArg (Γ.patternOrbit n) (eq_of_le_of_place_eq p.out.le_out
        (funext fun i => (Place.out_out (p.place i)).symm)).symm
    · rintro ⟨p⟩
      exact (Γ.patternOrbit n).monotone p.leaveLeaves_le_out
    · rintro ⟨_, p, hp, rfl⟩
      exact congrArg (Γ.patternOrbit n) (eq_of_le_of_place_eq p.le_out
        (funext fun i => (Place.away_out_of_not_isLeaf (hp i)).1.symm)).symm

/-- The number of the moving points of an orbit of patterns. -/
def movingOrbit : orbitRel.Quotient (Equiv.Perm (Fin n)) (Γ.Pattern n) → ℕ :=
  Quotient.lift (fun p => p.moving.ncard) (by
    rintro _ q ⟨σ, rfl⟩
    exact ncard_moving_smul σ q)

theorem movingOrbit_strictMono : StrictMono (movingOrbit (Γ := Γ) (n := n)) := by
  rintro ⟨p⟩ ⟨q⟩ h
  obtain ⟨σ, h1⟩ := patternOrbit_le_iff.1 h.le
  have h2 : p < σ • q := lt_of_le_of_ne h1 fun h2 =>
    h.ne (patternOrbit_eq_iff.2 ⟨σ, h2.symm⟩)
  exact (ncard_lt_ncard (moving_ssubset h2) (toFinite _)).trans_eq (ncard_moving_smul σ q)

end Pattern

variable [Finite V] [Finite E]

theorem movingOrbit_le {a : orbitRel.Quotient (Equiv.Perm (Fin n)) (Γ.Pattern n)}
    (ha : a ∈ Pattern.leafFreeOrbit Γ n) :
    Pattern.movingOrbit a ≤ min n {v | 2 ≤ Γ.degree v}.ncard := by
  obtain ⟨p, hp, rfl⟩ := ha
  exact le_min ((ncard_le_ncard (subset_univ p.moving)).trans (by simp [ncard_univ]))
    (Pattern.ncard_moving_le hp)

/-- **The model without leaves for unordered points.** The space of `n` unordered points on a finite
graph is homotopy equivalent to the order complex of the poset of the orbits of the patterns without
a point at a leaf. -/
theorem nonempty_homotopyEquiv_unordered_leafFreeOrbit (Γ : Multigraph V E) (n : ℕ) :
    Nonempty (Γ.UnorderedPoints n ≃ₕ (orderComplex (Pattern.leafFreeOrbit Γ n)).Realization) := by
  classical
  exact ⟨(nonempty_homotopyEquiv_unordered_orderComplex Γ n).some.trans
    Pattern.closureRetraction_leaveLeavesOrbit.homotopyRetraction.homotopyEquiv⟩

/-- **The dimension of the model without leaves** is at most the number of points, and at most the
number of vertices of degree at least two. -/
theorem card_le_of_mem_orderComplex_leafFreeOrbit {s : Finset (Pattern.leafFreeOrbit Γ n)}
    (hs : s ∈ orderComplex (Pattern.leafFreeOrbit Γ n)) :
    s.card ≤ min n {v | 2 ≤ Γ.degree v}.ncard + 1 := by
  rw [← Finset.card_range (min n _ + 1)]
  refine Finset.card_le_card_of_injOn (fun p => Pattern.movingOrbit p.1)
    (fun p _ => by simpa using Nat.lt_succ_of_le (movingOrbit_le p.2)) fun p hp q hq hpq => ?_
  have key : ∀ {p q : Pattern.leafFreeOrbit Γ n}, p < q →
      Pattern.movingOrbit p.1 < Pattern.movingOrbit q.1 :=
    fun h => Pattern.movingOrbit_strictMono h
  rcases ((mem_orderComplex_iff.1 hs).2.total hp hq).imp lt_or_eq_of_le lt_or_eq_of_le with
    (h | h) | (h | h)
  exacts [absurd hpq (key h).ne, h, absurd hpq (key h).ne', h.symm]

/-- **The homology of spaces of unordered points on graphs** (J. Świątkowski, *Estimates for
homological dimension of configuration spaces of graphs*, Colloq. Math. 89 (2001)). The homology of
the space of `n` unordered points on a finite graph vanishes, with arbitrary coefficients, in all
degrees above the number of points and in all degrees above the number of vertices of degree at
least two. -/
theorem isZero_singularHomology_unordered (Γ : Multigraph V E) (n : ℕ) {k : Type (max u v)}
    [Ring k] (M : ModuleCat.{max u v} k) {i : ℕ} (hi : min n {v | 2 ≤ Γ.degree v}.ncard < i) :
    Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor.{max u v} (ModuleCat.{max u v} k)
      i).obj M).obj (TopCat.of (Γ.UnorderedPoints n))) := by
  let K := orderComplex (Pattern.leafFreeOrbit Γ n)
  let : LinearOrder (Pattern.leafFreeOrbit Γ n) := IsWellOrder.linearOrder WellOrderingRel
  let := realizationCWComplex K
  refine ((nonempty_homotopyEquiv_unordered_leafFreeOrbit Γ n).some.trans
    (Homeomorph.Set.univ K.Realization).symm.toHomotopyEquiv)
    |>.isZero_singularHomology_of_isEmpty_cell_gt M (fun m hm => ⟨fun c => ?_⟩) hi
  have h1 := (realizationCellEquiv K m c).2
  have h2 := card_le_of_mem_orderComplex_leafFreeOrbit (realizationCellEquiv K m c).1.2
  omega

/-- **The homology of spaces of unordered points on graphs**, with the vertices of degree at least
three. For a connected finite graph with a vertex of degree at least three, the homology of the
space of `n` unordered points vanishes, with arbitrary coefficients, in all degrees above the number
of points and in all degrees above the number of vertices of degree at least three. -/
theorem isZero_singularHomology_unordered_of_degree (Γ : Multigraph V E)
    [ConnectedSpace Γ.Realization] (hw : ∃ w, 3 ≤ Γ.degree w) (n : ℕ) {k : Type (max u v)}
    [Ring k] (M : ModuleCat.{max u v} k) {i : ℕ} (hi : min n {v | 3 ≤ Γ.degree v}.ncard < i) :
    Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor.{max u v} (ModuleCat.{max u v} k)
      i).obj M).obj (TopCat.of (Γ.UnorderedPoints n))) := by
  obtain ⟨V', E', _, _, Γ', ⟨f⟩, h1, h2⟩ := exists_homeomorph_degree_ne_two Γ hw
  have h3 : {v | 2 ≤ Γ'.degree v} = {v | 3 ≤ Γ'.degree v} := by
    ext v
    have := h1 v
    simp only [mem_ofPred_eq]
    omega
  refine (isZero_singularHomology_unordered Γ' n M (i := i) (by rwa [h3, h2])).of_iso
    (((AlgebraicTopology.singularHomologyFunctor.{max u v} (ModuleCat.{max u v} k) i).obj M).mapIso
      (TopCat.isoOfHomeo (unorderedConfigurationCongr f n)))

/-- A graph with a vertex of degree at least three has an edge. -/
theorem nonempty_edge_of_degree {V : Type u} {E : Type v} {Γ : Multigraph V E}
    (hw : ∃ w, 3 ≤ Γ.degree w) : Nonempty E := by
  obtain ⟨w, hw⟩ := hw
  exact ⟨(Nat.card_pos_iff.1 (by rw [← degree]; omega :
    0 < Nat.card {h : E × Bool // Γ.ends h.1 h.2 = w})).1.some.1.1⟩

/-- **The homology of the braid groups of a graph vanishes** in all degrees above the number of
points and in all degrees above the number of vertices of degree at least three. -/
theorem isZero_groupHomology_braidGroup (Γ : Multigraph V E) [ConnectedSpace Γ.Realization]
    (hw : ∃ w, 3 ≤ Γ.degree w) (n : ℕ) (x : OrderedConfiguration Γ.Realization n)
    (k : Type (max u v)) [CommRing k] {i : ℕ} (hi : min n {v | 3 ≤ Γ.degree v}.ncard < i) :
    Limits.IsZero (groupHomology (Rep.trivial k (Γ.BraidGroup n x) k) i) := by
  have := nonempty_edge_of_degree hw
  have := pathConnectedSpace_unorderedPoints (Γ := Γ) n
  exact (isZero_singularHomology_unordered_of_degree Γ hw n (ModuleCat.of k k) hi).of_iso
    (nonempty_homology_iso_braidGroup Γ n x k i).some.symm

/-- **The homology of the pure braid groups of a graph vanishes** in all degrees above the number of
points and in all degrees above the number of vertices of degree at least three. -/
theorem isZero_groupHomology_pureBraidGroup (Γ : Multigraph V E) [ConnectedSpace Γ.Realization]
    (hw : ∃ w, 3 ≤ Γ.degree w) (n : ℕ) (x : OrderedConfiguration Γ.Realization n)
    (k : Type (max u v)) [CommRing k] {i : ℕ} (hi : min n {v | 3 ≤ Γ.degree v}.ncard < i) :
    Limits.IsZero (groupHomology (Rep.trivial k (Γ.PureBraidGroup n x) k) i) := by
  have := pathConnectedSpace_orderedPoints hw n
  exact (isZero_singularHomology_configuration_of_degree Γ hw n (ModuleCat.of k k) hi).of_iso
    (nonempty_homology_iso_pureBraidGroup Γ n x k i).some.symm

end TopComb.Multigraph
