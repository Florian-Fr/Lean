module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Infinitesimal rigidity of frameworks

Let `G` be a graph with the vertex set `V`, and let `p : V → Fin d → K` be a framework in `K^d`; for
`K = ℝ` this is a placement of the vertices in Euclidean space.

* `TopComb.Rigidity.motions G p`: the space of infinitesimal motions, the maps `m : V → K^d` with
  `(p u - p v) ⬝ (m u - m v) = 0` for each edge `uv`.
* `TopComb.Rigidity.trivialMotions p`: the motions `v ↦ A (p v) + b` with an alternating matrix `A`
  and a vector `b`; for `K = ℝ` these are the restrictions of the infinitesimal isometries of `ℝ^d`.
* `TopComb.Rigidity.IsInfinitesimallyRigid G p`: every infinitesimal motion is trivial.
* `TopComb.Rigidity.rigidityMatrix G p`: the rigidity matrix, with a row for each edge and `d`
  columns for each vertex; `TopComb.Rigidity.stresses G p` are the linear dependences of the rows.

The equilibrium condition for stresses, the rigidity of the complete graph, and the rank of the
rigidity matrix of a rigid framework are in `TopComb.Rigidity.Dimension`.

## References

* L. Asimow and B. Roth, *The rigidity of graphs*, Trans. Amer. Math. Soc. 245 (1978), 279–289.
* W. Whiteley, *Some matroids from discrete applied geometry*, in: Matroid Theory, Contemp. Math.
  197 (1996), 171–311.
-/

@[expose] public section

open Matrix Module

namespace TopComb.Rigidity

variable {V : Type*} {d : ℕ}

/-! ### Alternating matrices -/

section Alternating

variable {K : Type*} [CommRing K]

/-- The square matrices `A` with zero diagonal and `A i j = - A j i`. -/
def alternatingMatrices (d : ℕ) (K : Type*) [CommRing K] :
    Submodule K (Matrix (Fin d) (Fin d) K) where
  carrier := {A | (∀ i, A i i = 0) ∧ ∀ i j, A i j = -A j i}
  zero_mem' := ⟨fun _ => rfl, fun _ _ => by simp⟩
  add_mem' := fun ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩ => ⟨fun i => by simp [h₁ i, h₁' i], fun i j => by
    rw [Matrix.add_apply, h₂ i j, h₂' i j, Matrix.add_apply, neg_add]⟩
  smul_mem' := fun c A ⟨h₁, h₂⟩ => ⟨fun i => by simp [h₁ i], fun i j => by
    rw [Matrix.smul_apply, h₂ i j, Matrix.smul_apply, smul_neg]⟩

theorem mem_alternatingMatrices {A : Matrix (Fin d) (Fin d) K} :
    A ∈ alternatingMatrices d K ↔ (∀ i, A i i = 0) ∧ ∀ i j, A i j = -A j i := Iff.rfl

theorem sub_transpose_mem (A : Matrix (Fin d) (Fin d) K) : A - Aᵀ ∈ alternatingMatrices d K :=
  ⟨fun i => by simp, fun i j => by simp⟩

theorem exists_eq_sub_transpose {A : Matrix (Fin d) (Fin d) K} (hA : A ∈ alternatingMatrices d K) :
    ∃ B : Matrix (Fin d) (Fin d) K, A = B - Bᵀ := by
  refine ⟨Matrix.of fun i j => if i < j then A i j else 0, ?_⟩
  ext i j
  rw [Matrix.sub_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [ite_eq_left h, ite_eq_right h.not_gt, sub_zero]
  · simp [hA.1 i]
  · rw [ite_eq_right h.not_gt, ite_eq_left h, zero_sub, hA.2 i j]

theorem dotProduct_mulVec_comm {A : Matrix (Fin d) (Fin d) K} (hA : A ∈ alternatingMatrices d K)
    (x y : Fin d → K) : x ⬝ᵥ A *ᵥ y = -(y ⬝ᵥ A *ᵥ x) := by
  have h : Aᵀ = -A := by
    ext i j
    rw [Matrix.transpose_apply, hA.2 j i, Matrix.neg_apply]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h, Matrix.neg_mulVec, neg_dotProduct,
    dotProduct_comm]

theorem dotProduct_mulVec_self {A : Matrix (Fin d) (Fin d) K} (hA : A ∈ alternatingMatrices d K)
    (x : Fin d → K) : x ⬝ᵥ A *ᵥ x = 0 := by
  obtain ⟨B, rfl⟩ := exists_eq_sub_transpose hA
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.mulVec_transpose, dotProduct_comm x (x ᵥ* B),
    ← Matrix.dotProduct_mulVec, sub_self]

/-- A matrix is alternating if its quadratic form vanishes. -/
theorem mem_alternatingMatrices_iff_dotProduct {A : Matrix (Fin d) (Fin d) K} :
    A ∈ alternatingMatrices d K ↔ ∀ x : Fin d → K, x ⬝ᵥ A *ᵥ x = 0 := by
  refine ⟨fun hA x => dotProduct_mulVec_self hA x, fun h => ?_⟩
  have h₁ : ∀ i, A i i = 0 := fun i => by simpa using h (Pi.single i 1)
  refine ⟨h₁, fun i j => ?_⟩
  have h₂ := h (Pi.single i 1 + Pi.single j 1)
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, Matrix.mulVec_single_one,
    single_dotProduct, one_mul, Matrix.col_apply, h₁, zero_add, add_zero] at h₂
  exact eq_neg_of_add_eq_zero_right h₂

end Alternating

/-! ### Motions -/

section Motions

variable {K : Type*} [CommRing K]

/-- The infinitesimal motions of the framework `p` with the edges of the graph `G`: the maps
`m : V → K^d` with `(p u - p v) ⬝ (m u - m v) = 0` for each edge `uv`. -/
def motions (G : SimpleGraph V) (p : V → Fin d → K) : Submodule K (V → Fin d → K) where
  carrier := {m | ∀ u v, G.Adj u v → (p u - p v) ⬝ᵥ (m u - m v) = 0}
  zero_mem' := fun u v _ => by simp
  add_mem' := fun {m n} hm hn u v h => by
    have : (m + n) u - (m + n) v = (m u - m v) + (n u - n v) := by
      simp only [Pi.add_apply]; abel
    rw [this, dotProduct_add, hm u v h, hn u v h, add_zero]
  smul_mem' := fun c m hm u v h => by
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, dotProduct_smul, hm u v h, smul_zero]

theorem mem_motions {G : SimpleGraph V} {p m : V → Fin d → K} :
    m ∈ motions G p ↔ ∀ u v, G.Adj u v → (p u - p v) ⬝ᵥ (m u - m v) = 0 := Iff.rfl

theorem motions_anti {G H : SimpleGraph V} (h : G ≤ H) (p : V → Fin d → K) :
    motions H p ≤ motions G p := fun _ hm u v huv => hm u v (h huv)

/-- The trivial infinitesimal motions of the framework `p`: the maps `v ↦ A (p v) + b` with an
alternating matrix `A` and a vector `b`. -/
def trivialMotions (p : V → Fin d → K) : Submodule K (V → Fin d → K) where
  carrier := {m | ∃ A ∈ alternatingMatrices d K, ∃ b, ∀ v, m v = A *ᵥ p v + b}
  zero_mem' := ⟨0, zero_mem _, 0, fun v => by simp⟩
  add_mem' := by
    rintro _ _ ⟨A, hA, b, h⟩ ⟨A', hA', b', h'⟩
    refine ⟨A + A', add_mem hA hA', b + b', fun v => ?_⟩
    rw [Pi.add_apply, h, h', Matrix.add_mulVec]
    abel
  smul_mem' := by
    rintro c _ ⟨A, hA, b, h⟩
    refine ⟨c • A, Submodule.smul_mem _ c hA, c • b, fun v => ?_⟩
    rw [Pi.smul_apply, h, Matrix.smul_mulVec, smul_add]

theorem mem_trivialMotions {p m : V → Fin d → K} :
    m ∈ trivialMotions p ↔ ∃ A ∈ alternatingMatrices d K, ∃ b, ∀ v, m v = A *ᵥ p v + b := Iff.rfl

/-- The trivial motions are infinitesimal motions for every graph. -/
theorem trivialMotions_le (G : SimpleGraph V) (p : V → Fin d → K) :
    trivialMotions p ≤ motions G p := by
  rintro m ⟨A, hA, b, h⟩ u v -
  rw [h, h, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub, dotProduct_mulVec_self hA]

/-- A framework is **infinitesimally rigid** if its infinitesimal motions are trivial. -/
def IsInfinitesimallyRigid (G : SimpleGraph V) (p : V → Fin d → K) : Prop :=
  motions G p ≤ trivialMotions p

theorem isInfinitesimallyRigid_iff {G : SimpleGraph V} {p : V → Fin d → K} :
    IsInfinitesimallyRigid G p ↔ motions G p = trivialMotions p :=
  ⟨fun h => le_antisymm h (trivialMotions_le G p), fun h => h.le⟩

theorem IsInfinitesimallyRigid.mono {G H : SimpleGraph V} (h : G ≤ H) {p : V → Fin d → K}
    (hG : IsInfinitesimallyRigid G p) : IsInfinitesimallyRigid H p :=
  (motions_anti h p).trans hG

/-- The motions of a translated framework are the same. -/
theorem motions_add_const (G : SimpleGraph V) (p : V → Fin d → K) (c : Fin d → K) :
    motions G (fun v => p v + c) = motions G p := by
  ext m
  simp only [mem_motions, add_sub_add_right_eq_sub]

theorem trivialMotions_add_const (p : V → Fin d → K) (c : Fin d → K) :
    trivialMotions (fun v => p v + c) = trivialMotions p := by
  ext m
  constructor
  · rintro ⟨A, hA, b, h⟩
    exact ⟨A, hA, A *ᵥ c + b, fun v => by rw [h, Matrix.mulVec_add, add_assoc]⟩
  · rintro ⟨A, hA, b, h⟩
    exact ⟨A, hA, b - A *ᵥ c, fun v => by rw [h, Matrix.mulVec_add]; abel⟩

/-- Infinitesimal rigidity is invariant under translations. -/
theorem isInfinitesimallyRigid_add_const {G : SimpleGraph V} {p : V → Fin d → K} (c : Fin d → K) :
    IsInfinitesimallyRigid G (fun v => p v + c) ↔ IsInfinitesimallyRigid G p := by
  rw [IsInfinitesimallyRigid, motions_add_const, trivialMotions_add_const, IsInfinitesimallyRigid]

end Motions

/-! ### The rigidity matrix -/

section Matrix

variable [DecidableEq V] {R S : Type*} [CommRing R] [CommRing S]

/-- The row of the pair `uv` in the rigidity matrix: `p u - p v` in the columns of `u`, `p v - p u`
in the columns of `v` and `0` in the other columns. -/
def rigidityRow (p : V → Fin d → R) (e : Sym2 V) : V × Fin d → R :=
  Sym2.lift ⟨fun u v x => (if x.1 = u then (p u - p v) x.2 else 0) +
    if x.1 = v then (p v - p u) x.2 else 0, fun _ _ => funext fun _ => add_comm _ _⟩ e

theorem rigidityRow_mk (p : V → Fin d → R) (u v : V) (x : V × Fin d) :
    rigidityRow p s(u, v) x = (if x.1 = u then (p u - p v) x.2 else 0) +
      if x.1 = v then (p v - p u) x.2 else 0 := rfl

theorem rigidityRow_map (φ : R →+* S) (p : V → Fin d → R) (e : Sym2 V) (x : V × Fin d) :
    φ (rigidityRow p e x) = rigidityRow (fun v i => φ (p v i)) e x := by
  induction e with | _ u v => ?_
  rw [rigidityRow_mk, rigidityRow_mk, map_add, apply_ite φ, apply_ite φ]
  simp

/-- The rigidity matrix of a framework: the rows are the edges, the columns are the coordinates of
the vertices. -/
def rigidityMatrix (G : SimpleGraph V) (p : V → Fin d → R) : Matrix G.edgeSet (V × Fin d) R :=
  Matrix.of fun e => rigidityRow p e

theorem rigidityMatrix_apply (G : SimpleGraph V) (p : V → Fin d → R) (e : G.edgeSet)
    (x : V × Fin d) : rigidityMatrix G p e x = rigidityRow p e x := rfl

theorem rigidityMatrix_map (G : SimpleGraph V) (φ : R →+* S) (p : V → Fin d → R) :
    (rigidityMatrix G p).map φ = rigidityMatrix G fun v i => φ (p v i) := by
  ext e x
  exact rigidityRow_map φ p e x

variable [Fintype V]

theorem rigidityRow_dotProduct (p m : V → Fin d → R) (u v : V) :
    rigidityRow p s(u, v) ⬝ᵥ (fun x => m x.1 x.2) = (p u - p v) ⬝ᵥ (m u - m v) := by
  rw [dotProduct, Fintype.sum_prod_type]
  simp only [rigidityRow_mk, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single u (fun w _ hw => by simp [hw]) (by simp),
    Finset.sum_eq_single v (fun w _ hw => by simp [hw]) (by simp)]
  simp only [ite_true, dotProduct, ← Finset.sum_add_distrib, Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The infinitesimal motions are the vectors in the kernel of the rigidity matrix. -/
theorem rigidityMatrix_mulVec_eq_zero_iff {G : SimpleGraph V} {p m : V → Fin d → R} :
    rigidityMatrix G p *ᵥ (fun x => m x.1 x.2) = 0 ↔ m ∈ motions G p := by
  constructor
  · intro h u v huv
    rw [← rigidityRow_dotProduct]
    exact congrFun h ⟨s(u, v), huv⟩
  · intro h
    funext ⟨e, he⟩
    induction e with | _ u v => ?_
    exact (rigidityRow_dotProduct p m u v).trans (h u v he)

/-- The *stresses* of a framework: the functions on the edges that are linear dependences of the
rows of the rigidity matrix. -/
def stresses (G : SimpleGraph V) [Fintype G.edgeSet] (p : V → Fin d → R) :
    Submodule R (G.edgeSet → R) :=
  LinearMap.ker (rigidityMatrix G p).vecMulLinear

end Matrix

end TopComb.Rigidity
