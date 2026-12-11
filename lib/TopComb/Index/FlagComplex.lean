module

public import TopComb.Index.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map

@[expose] public section

/-!
# Flag complexes of graphs with a free involution

The probability simplex `simplex K`. `FlagComplex.Data V`: a graph on `V` with an involution that
preserves adjacency and never joins a vertex to its partner; its flag (clique) complex, as the set
`FlagComplex.points` of probability vectors supported on cliques and as an abstract simplicial
complex `FlagComplex.complex` with the induced action; `FlagComplex.RankLE` bounds the size of
antipodal cliques.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/Simplex.lean`
(general part), `TopologicalFLM/Flag.lean` (general part), `TopologicalFLM/FlagComplex.lean`
(general part).
-/

noncomputable section
open Finset Set
namespace TopComb

variable {I J : Type*} [Fintype I] [Fintype J]
/-- The closed probability simplex as a subset of the coordinate space. -/
def simplex (K : Type*) [Fintype K] : Set (K → ℝ) :=
  {p | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1}

theorem coord_le_one {p : J → ℝ} (h : p ∈ simplex J) (j : J) : p j ≤ 1 :=
  (Finset.single_le_sum (fun k _ => h.1 k) (Finset.mem_univ j)).trans_eq h.2

theorem closed_simplex (K : Type*) [Fintype K] : IsClosed (simplex K) := by
  have he : simplex K = Set.Ici 0 ∩ {p | ∑ j, p j = 1} := rfl
  rw [he]
  exact isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)

theorem compact_simplex (K : Type*) [Fintype K] : IsCompact (simplex K) :=
  (isCompact_Icc (a := (0 : K → ℝ)) (b := 1)).of_isClosed_subset (closed_simplex K)
    (fun _ hp => ⟨hp.1, coord_le_one hp⟩)

end TopComb

end

/-!
## Graphs with a free involution

Use the reflexive adjacency relation R of a graph. Its involution s
preserves adjacency and no vertex is adjacent to its partner. A finite
set of distinct representatives spans an antipodal crosspolytope in
the flag complex if all distinct representatives are adjacent to each
other and to each other's partners. The flag estimate of [2609.10402, Theorem 30]
(`TopologicalFLM.Flag.flag_bound` in `papers/2609.10402`) works on any source with equivariant
continuous probability coordinates supported on cliques.
-/

@[expose] public section

noncomputable section
open Finset
namespace TopComb.FlagComplex
variable {V : Type*} [Fintype V]

structure Data (V : Type*) where
  R : V → V → Prop
  s : Equiv.Perm V
  ss : Function.Involutive s
  symm : ∀ x y, R x y → R y x
  swap : ∀ x y, R (s x) y ↔ R x (s y)
  noPair : ∀ x, ¬ R x (s x)

variable (G : Data V) {k : ℕ}

def RankLE (k : ℕ) := ∀ C : Finset V,
  (∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.R x y ∧ G.R x (G.s y)) → C.card ≤ k

variable {X : Type*} [TopologicalSpace X]

/-- The barycentric realization of the clique complex with reflexive adjacency R. -/
def points : Set (V → ℝ) := {p | p ∈ simplex V ∧ ∀ i j, p i ≠ 0 → p j ≠ 0 → G.R i j}

def flip (p : points G) : points G := by
  refine ⟨p.val ∘ G.s, ⟨fun i => p.property.1.1 _, ?_⟩, ?_⟩
  · exact (Equiv.sum_comp G.s p.val).trans p.property.1.2
  · intro i j hi hj
    have h := (G.swap i (G.s j)).mp (p.property.2 _ _ hi hj)
    rw [G.ss] at h
    exact h

end TopComb.FlagComplex

end

end

@[expose] public section

noncomputable section
open Set Topology
namespace TopComb

namespace FlagComplex
open TauCeti.SetLike PreAbstractSimplicialComplex AbstractSimplicialComplex
attribute [local instance] Classical.decEq
variable {V W : Type*} (G : Data V) (H : Data W)
def Refl := ∀ i, G.R i i

def complex (h : Refl G) : AbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ∀ i ∈ s, ∀ j ∈ s, G.R i j}
  isRelLowerSet_faces := fun _ ha => ⟨ha.1,fun _ hb hn => ⟨hn,fun i hi j hj => ha.2 i (hb hi) j (hb hj)⟩⟩
  singleton_mem i := by simpa using h i

variable {G H} {h : Refl G} {l : Refl H}

def map (f : V → W) (hf : ∀ i j, G.R i j → H.R (f i) (f j)) :
    SimplicialMap (complex G h).toPreAbstractSimplicialComplex (complex H l).toPreAbstractSimplicialComplex where
  toFun := f
  map_face' := by
    intro σ hσ
    refine ⟨hσ.1.image _,?_⟩
    intro i hi j hj
    obtain ⟨_,ha,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨_,hb,rfl⟩ := Finset.mem_image.mp hj
    exact hf _ _ (hσ.2 _ ha _ hb)

def deck (h : Refl G) : SimplicialMap (complex G h).toPreAbstractSimplicialComplex
    (complex G h).toPreAbstractSimplicialComplex := map G.s (fun i j hij => (G.swap i (G.s j)).mpr (by rw [G.ss]; exact hij))

def action (h : Refl G) := (deck h).realizationMap

end FlagComplex

end TopComb

end

end
