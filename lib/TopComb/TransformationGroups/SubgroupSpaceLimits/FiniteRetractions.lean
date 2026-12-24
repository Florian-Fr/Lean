module

public import TopComb.TransformationGroups.SubgroupSpace.Classes
public import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.ClopenBox
import Mathlib.Topology.LocallyConstant.Basic
import TopComb.TransformationGroups.ToralSubgroups

/-!
# Countable compact spaces as inverse limits of finite subsets

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Exercise IV.(3.8) 7 (p. 251): the space
`φ(G)` is an inverse limit of continuous retractions `φ(G) → F_i` onto finite subsets
`F₁ ⊆ F₂ ⊆ …`, and the same holds for `ψ(G)`. This is true for every totally disconnected compact
metrizable space.

* `FiniteRetractions X`: an increasing sequence of finite subsets `F n` of `X` with continuous
  retractions `r n` of `X` onto `F n` such that `r m ∘ r n = r m` for `m ≤ n`;
* `FiniteRetractions.limit`, `FiniteRetractions.toLimit`: the inverse limit of the sets `F n` along
  the restrictions `F (n + 1) → F n` of `r n`, and the map `x ↦ (r n x)` of `X` to it;
* `exists_finiteRetractions`: every totally disconnected compact Hausdorff space with a countable
  basis has such a sequence for which `toLimit` is a homeomorphism;
* `exists_finiteRetractions_subgroupClassSpace`, `exists_finiteRetractions_finiteWeylClasses`: the
  spaces `ψ(G)` and `φ(G)` of a compact Lie group `G`.

For the proof choose a dense sequence `e` in `X` and enumerate the open and closed subsets of `X` as
`U 0, U 1, …`. Two points are equivalent for `n` if they lie in the same sets `U k` with `k < n`;
`r n x` is the first member of the sequence `e` which is equivalent to `x` for `n`.
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TopComb

/-- **Finite retractions**: an increasing sequence of finite subsets `F n` of a space `X` with
continuous retractions `r n` of `X` onto `F n` such that `r m (r n x) = r m x` for `m ≤ n` (tom
Dieck, *Transformation Groups*, Exercise IV.(3.8) 7 (p. 251)). -/
structure FiniteRetractions (X : Type*) [TopologicalSpace X] where
  /-- The finite subsets `F n`. -/
  carrier : ℕ → Set X
  /-- The retractions `r n`. -/
  retraction : ℕ → X → X
  /-- `F m ⊆ F n` for `m ≤ n`. -/
  monotone : Monotone carrier
  /-- `F n` is finite. -/
  finite : ∀ n, (carrier n).Finite
  /-- `r n` is continuous. -/
  continuous : ∀ n, Continuous (retraction n)
  /-- `r n` has values in `F n`. -/
  mem : ∀ n x, retraction n x ∈ carrier n
  /-- `r n` is the identity on `F n`. -/
  eq_self : ∀ n, ∀ x ∈ carrier n, retraction n x = x
  /-- `r m ∘ r n = r m` for `m ≤ n`. -/
  comp : ∀ m n, m ≤ n → ∀ x, retraction m (retraction n x) = retraction m x

namespace FiniteRetractions

variable {X : Type*} [TopologicalSpace X] (R : FiniteRetractions X)

/-- **The inverse limit** of the finite sets `F n` along the maps `F (n + 1) → F n`, `x ↦ r n x`, a
subspace of the product. -/
def limit : Set (∀ n, R.carrier n) :=
  {s | ∀ n, R.retraction n (s (n + 1)) = s n}

/-- The map `x ↦ (r n x)` of `X` to the inverse limit. -/
def toLimit (x : X) : R.limit :=
  ⟨fun n => ⟨R.retraction n x, R.mem n x⟩, fun n => R.comp n (n + 1) n.le_succ x⟩

/-- The component of index `n` of `toLimit x` is `r n x`. -/
@[simp]
theorem coe_toLimit (x : X) (n : ℕ) : (((R.toLimit x).1 n : R.carrier n) : X) = R.retraction n x :=
  rfl

/-- `X → lim F n` is continuous. -/
theorem continuous_toLimit : Continuous R.toLimit :=
  (continuous_pi fun n => (R.continuous n).subtype_mk _).subtype_mk _

/-- `X → lim F n` is surjective if `X` is compact Hausdorff: the sets `{y | r n y = s n}` form a
decreasing sequence of nonempty closed sets. -/
theorem surjective_toLimit [CompactSpace X] [T2Space X] : Function.Surjective R.toLimit := by
  rintro ⟨s, hs⟩
  let C : ℕ → Set X := fun n => {y | R.retraction n y = s n}
  have hcl : ∀ n, IsClosed (C n) := fun n => isClosed_singleton.preimage (R.continuous n)
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun n y hy => by
      change R.retraction n y = s n
      rw [← R.comp n (n + 1) n.le_succ, show R.retraction (n + 1) y = s (n + 1) from hy, hs n])
    (fun n => ⟨s n, R.eq_self n _ (s n).2⟩) (hcl 0).isCompact hcl
  exact ⟨y, Subtype.ext (funext fun n => Subtype.ext (mem_iInter.1 hy n))⟩

/-- `X → lim F n` is a homeomorphism if `X` is compact Hausdorff and the maps `r n` separate the
points of `X`. -/
theorem isHomeomorph_toLimit [CompactSpace X] [T2Space X]
    (h : ∀ x y, (∀ n, R.retraction n x = R.retraction n y) → x = y) : IsHomeomorph R.toLimit :=
  isHomeomorph_iff_continuous_bijective.2 ⟨R.continuous_toLimit, fun x y hxy => h x y fun n =>
    congrArg (fun s : R.limit => ((s.1 n : R.carrier n) : X)) hxy, R.surjective_toLimit⟩

end FiniteRetractions

/-- **Totally disconnected compact metrizable spaces are inverse limits of finite subsets**: every
totally disconnected compact Hausdorff space `X` with a countable basis has an increasing sequence
of finite subsets `F n` and compatible continuous retractions `X → F n` such that `X` is
homeomorphic to the inverse limit of the sets `F n`. -/
theorem exists_finiteRetractions (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] [SecondCountableTopology X] :
    ∃ R : FiniteRetractions X, IsHomeomorph R.toLimit := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · let R : FiniteRetractions X :=
      { carrier := fun _ => ∅
        retraction := fun _ x => x
        monotone := fun _ _ _ => le_rfl
        finite := fun _ => finite_empty
        continuous := fun _ => continuous_id
        mem := fun _ x => isEmptyElim x
        eq_self := fun _ _ _ => rfl
        comp := fun _ _ _ _ => rfl }
    exact ⟨R, R.isHomeomorph_toLimit fun x => isEmptyElim x⟩
  have : Countable (Clopens X) := Clopens.countable_iff_secondCountable.2 inferInstance
  obtain ⟨U, hU⟩ := exists_surjective_nat (Clopens X)
  let e := denseSeq X
  -- points in the same sets `U k` for `k < n`
  let E : ℕ → X → X → Prop := fun n x y => ∀ k < n, x ∈ U k ↔ y ∈ U k
  have hop : ∀ n x, IsOpen {y | E n y x} := fun n x => by
    have : {y | E n y x} = ⋂ k ∈ Finset.range n, {y | y ∈ U k ↔ x ∈ U k} := by
      ext y
      simp [E]
    rw [this]
    refine isOpen_biInter_finset fun k _ => ?_
    by_cases hx : x ∈ U k
    · simpa [hx] using (U k).isOpen
    · simp only [hx, iff_false]
      exact (U k).isClosed.isOpen_compl
  have hex : ∀ n x, ∃ j, E n (e j) x := fun n x => by
    exact (denseRange_denseSeq X).exists_mem_open (hop n x) ⟨x, fun k _ => Iff.rfl⟩
  let r : ℕ → X → X := fun n x => e (Nat.find (hex n x))
  have hr : ∀ n x, E n (r n x) x := fun n x => Nat.find_spec (hex n x)
  have hcongr : ∀ n x y, E n x y → r n x = r n y := fun n x y hxy =>
    congrArg e (Nat.find_congr' fun {j} => forall₂_congr fun k hk => by rw [hxy k hk])
  have hmono : ∀ m n, m ≤ n → ∀ x y, E n x y → E m x y := fun m n hmn x y h k hk =>
    h k (hk.trans_le hmn)
  have hloc : ∀ n, IsLocallyConstant (r n) := fun n =>
    (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
      filter_upwards [(hop n x).mem_nhds fun k _ => Iff.rfl] with y hy using hcongr n y x hy
  let R : FiniteRetractions X :=
    { carrier := fun n => range (r n)
      retraction := r
      monotone := by
        rintro m n hmn _ ⟨x, rfl⟩
        refine ⟨r m x, congrArg e (le_antisymm ?_ ?_)⟩
        · exact Nat.find_min' _ fun k _ => Iff.rfl
        · refine Nat.find_min' _ fun k hk => ?_
          exact (hr n (r m x) k (hk.trans_le hmn)).trans (hr m x k hk)
      finite := fun n => (hloc n).range_finite
      continuous := fun n => (hloc n).continuous
      mem := fun n x => mem_range_self x
      eq_self := by
        rintro n _ ⟨x, rfl⟩
        exact hcongr n _ _ (hr n x)
      comp := fun m n hmn x => hcongr m _ _ (hmono m n hmn _ _ (hr n x)) }
  refine ⟨R, R.isHomeomorph_toLimit fun x y h => ?_⟩
  by_contra hne
  obtain ⟨V, hV, hxV, hyV⟩ := exists_isClopen_of_totally_separated hne
  obtain ⟨k, hk⟩ := hU ⟨V, hV⟩
  have h1 := (hr (k + 1) x k k.lt_succ_self).symm.trans
    ((show r (k + 1) x = r (k + 1) y from h _) ▸ hr (k + 1) y k k.lt_succ_self)
  rw [hk] at h1
  exact hyV (h1.1 hxV)

section Lie

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **`ψ(G)` is an inverse limit of finite subsets** (tom Dieck, *Transformation Groups*,
Exercise IV.(3.8) 7 (p. 251)), for a compact Lie group `G`. -/
theorem exists_finiteRetractions_subgroupClassSpace
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ∃ R : FiniteRetractions (SubgroupClassSpace G), IsHomeomorph R.toLimit := by
  have := hG.t2Space
  have := secondCountableTopology_of_isFiniteDimRealLieGroup hG
  have := totallyDisconnectedSpace_subgroupClassSpace hG
  exact exists_finiteRetractions _

/-- **`φ(G)` is an inverse limit of finite subsets** (tom Dieck, *Transformation Groups*,
Exercise IV.(3.8) 7 (p. 251)), for a compact Lie group `G`. -/
theorem exists_finiteRetractions_finiteWeylClasses
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ∃ R : FiniteRetractions (finiteWeylClasses G), IsHomeomorph R.toLimit := by
  have := hG.t2Space
  have := secondCountableTopology_of_isFiniteDimRealLieGroup hG
  have := totallyDisconnectedSpace_subgroupClassSpace hG
  have : CompactSpace (finiteWeylClasses G) :=
    isCompact_iff_compactSpace.1 (isClosed_finiteWeylClasses hG).isCompact
  exact exists_finiteRetractions _

end Lie

end TopComb
