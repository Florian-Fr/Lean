module

public import TopComb.AlgebraicHelly.ShatterSingularChains
public import TopComb.Leray.Wegner

/-!
# Open approximation of a finite singular-chain diagram

For arbitrary subsets of a metric space, a finite bounded singular-chain
subdiagram has compact supports in each of its sets. Witness points keep
every nonempty intersection, and a finite union of small balls keeps every
empty intersection. Thus the open approximation has exactly the original
nerve and contains the finite chains in all degrees and intersections.
-/

@[expose] public section

noncomputable section

open TopComb.Leray

namespace TopComb.AlgebraicHelly

universe u

variable {X ι : Type u} [MetricSpace X] [Nonempty X] [Fintype ι]
variable (K : Type u) [Field K]

private def witnessPoints (A : ι → Set X) (i : ι) : Set X :=
  shatterWitness (TopCat.of X) A ''
    {T : ShatterNonemptyIntersections (TopCat.of X) A | i ∈ T.val}

omit [Nonempty X] in
/-- Compact supports for a bounded finite singular diagram, retaining exactly
the nerve of the prescribed arbitrary family. -/
theorem exists_compact_diagram_support (A : ι → Set X) (d : ℕ)
    (D : SubchainDiagram (K := K) (C := SingularChainSpace (TopCat.of X) K)
      (ι := Finset ι) (singularBoundary (TopCat.of X) K))
    (hA : ∀ S q, D.V S q ≤ (singularIntersectionDiagram (TopCat.of X) K A).V S q)
    (hF : ∀ S q, (D.V S q).FG)
    (hhigh : ∀ S q, d < q → D.V S q = ⊥) :
    ∃ L : ι → Set X, (∀ i, IsCompact (L i)) ∧ (∀ i, L i ⊆ A i) ∧
      nerveFaces L = nerveFaces A ∧
      (∀ S q, D.V S q ≤ (singularIntersectionDiagram (TopCat.of X) K L).V S q) := by
  classical
  have hcomp : ∀ (i : ι) (q : Fin (d+1)), ∃ L : Set X,
      IsCompact L ∧ L ⊆ A i ∧ D.V {i} q.val ≤
        supportedSingularChains (TopCat.of X) K L q.val := by
    intro i q
    apply exists_compact_singular_support (TopCat.of X) K _ (hF {i} q.val)
    have he : familyIntersection (TopCat.of X) A {i} = A i := by
      simp [familyIntersection]
    simpa only [singularIntersectionDiagram, he] using hA {i} q.val
  choose L hLc hLA hLD using hcomp
  let Kset : ι → Set X := fun i => (⋃ q : Fin (d+1), L i q) ∪ witnessPoints A i
  have hk : ∀ i, Kset i ⊆ A i := by
    intro i
    refine Set.union_subset (Set.iUnion_subset fun q => hLA i q) ?_
    rintro _ ⟨T,hT,rfl⟩
    exact Set.mem_iInter₂.mp (shatterWitness_mem (TopCat.of X) A T) i hT
  refine ⟨Kset, ?_, hk, ?_, ?_⟩
  · intro i
    have hw : (witnessPoints A i).Finite := (Set.toFinite _).image _
    exact (isCompact_iUnion (hLc i)).union hw.isCompact
  · ext S
    constructor
    · intro hS
      obtain ⟨x,hx⟩ := hS
      exact ⟨x, Set.mem_iInter₂.mpr fun i hi => hk i (Set.mem_iInter₂.mp hx i hi)⟩
    · intro hS
      let T : ShatterNonemptyIntersections (TopCat.of X) A := ⟨S,hS⟩
      refine ⟨shatterWitness (TopCat.of X) A T, Set.mem_iInter₂.mpr fun i hi => ?_⟩
      exact Or.inr (Set.mem_image_of_mem _ hi)
  · intro S q
    by_cases hd : q ≤ d
    · intro z hz
      change z ∈ supportedSingularChains (TopCat.of X) K
        (familyIntersection (TopCat.of X) Kset S) q
      refine (Finsupp.mem_supported K _).mpr fun σ hσ => ?_
      intro x hx
      refine Set.mem_iInter₂.mpr fun i hi => ?_
      let k : Fin (d+1) := ⟨q,by omega⟩
      have hz' := D.antitone (Finset.singleton_subset_iff.mpr hi) q hz
      have hzL : z ∈ supportedSingularChains (TopCat.of X) K (L i k) q := hLD i k hz'
      exact Or.inl (Set.mem_iUnion.mpr ⟨k, (Finsupp.mem_supported K _).mp hzL hσ hx⟩)
    · rw [hhigh S q (by omega)]
      exact bot_le

/-- A finite union of open balls contains the diagram and has the same nerve
as the arbitrary original family. No homological regularity of the original
sets or of the compact supports is assumed. -/
theorem exists_open_diagram_approximation (A : ι → Set X) (d : ℕ)
    (D : SubchainDiagram (K := K) (C := SingularChainSpace (TopCat.of X) K)
      (ι := Finset ι) (singularBoundary (TopCat.of X) K))
    (hA : ∀ S q, D.V S q ≤ (singularIntersectionDiagram (TopCat.of X) K A).V S q)
    (hF : ∀ S q, (D.V S q).FG)
    (hhigh : ∀ S q, d < q → D.V S q = ⊥) :
    ∃ U : ι → Set X,
      (∀ i, ∃ c : Set X, c.Finite ∧ ∃ ε > 0, U i = ⋃ x ∈ c, Metric.ball x ε) ∧
      (∀ i, IsOpen (U i)) ∧ nerveFaces U = nerveFaces A ∧
      (∀ S q, D.V S q ≤ (singularIntersectionDiagram (TopCat.of X) K U).V S q) := by
  obtain ⟨L,hLc,_,hnerve,hLD⟩ := exists_compact_diagram_support K A d D hA hF hhigh
  obtain ⟨ε,hε,hnerveε⟩ := exists_forall_nerveFaces_eq hLc
  have hb : ∀ i, ∃ s ⊆ L i, s.Finite ∧ L i ⊆ ⋃ x ∈ s, Metric.ball x ε :=
    fun i => (hLc i).finite_cover_balls hε
  choose s hsL hsF hscover using hb
  let U : ι → Set X := fun i => ⋃ x ∈ s i, Metric.ball x ε
  have hLU : ∀ i, L i ⊆ U i := hscover
  have hUth : ∀ i, U i ⊆ Metric.thickening ε (L i) := by
    intro i x hx
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hys, hxy⟩ := Set.mem_iUnion.mp hy
    exact Metric.mem_thickening_iff.mpr ⟨y, hsL i hys, hxy⟩
  refine ⟨U, fun i => ⟨s i,hsF i,ε,hε,rfl⟩,
    fun i => isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => Metric.isOpen_ball)),
    (hnerveε U hLU hUth).trans hnerve, ?_⟩
  intro S q
  refine (hLD S q).trans (supportedSingularChains_mono (TopCat.of X) K ?_ q)
  intro x hx
  exact Set.mem_iInter₂.mpr fun i hi => hLU i (Set.mem_iInter₂.mp hx i hi)

end TopComb.AlgebraicHelly
