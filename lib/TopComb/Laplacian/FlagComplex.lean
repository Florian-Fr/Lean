module

public import TopComb.Laplacian.DegreeZero
public import TopComb.Laplacian.MissingFaces
public import TopComb.Simplicial.Homology.FlagVanishing
public import TopComb.Simplicial.Homology.ColorfulFace
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas

/-!
# Eigenvalues and the homology of flag complexes and independence complexes

The results of R. Aharoni, E. Berger, R. Meshulam, *Eigenvalues and homology of flag complexes and
vector representations of graphs*, Geom. Funct. Anal. 15 (2005) (arXiv:math/0312482), for the clique
complex `cliqueFaces G univ` of a finite graph `G` on `N` vertices and for the independence complex
`cliqueFaces Gᶜ univ`:

* `hZero_cliqueFaces_of_lapGap`: if `λ₂(G) > k N / (k + 1)`, then `H̃_k = 0` for the clique complex;
* `acyc_indep_of_eigenvalue`: if all eigenvalues of the Laplacian matrix of `G` are at most `Λ` and
  `(k + 1) Λ < N`, then `H̃_k = 0` for the independence complex;
* `acyc_indep_of_degree`: the same for `2 (k + 1) Δ < N`, where `Δ` is the maximal degree;
* `acyc_indep_of_packing`, `acyc_indep_of_domination`: vector representations. Let `P` assign to the
  vertices vectors of a real inner product space with `⟨P u, P v⟩ ≥ 1` for adjacent `u`, `v` and
  `⟨P u, P v⟩ ≥ 0` for all `u`, `v`. If every `a ≥ 0` with `∑_u a u ⟨P u, P v⟩ ≥ 1` for all `v` has
  `∑ a > k + 1`, then `H̃_k = 0` for the independence complex;
* `exists_colorful_independent`: the Hall type theorem for independent sets with one vertex of each
  color.

The complexes are families of finite sets, and `Acyc ℝ S n` is `H̃_{n-1}(S; ℝ) = 0`. The results for
independence complexes hold for the subgraphs induced on arbitrary sets `U` of vertices.

The proof of the result on vector representations uses the vertex weights `a` directly: they turn
the inequality for the vectors into the bound `Q(φ) ≤ ‖φ‖²` for the nonface form in degree `0`
(`nonfaceForm_vertex_le`), and the theorem on complexes without large missing faces applies.
-/

@[expose] public section

noncomputable section

open Module Finset Matrix

namespace TopComb.Laplacian

open SetChain Expansion Cochain

variable {V : Type*} [LinearOrder V] [Fintype V]

omit [LinearOrder V] [Fintype V] in
theorem isLowerSet_cliqueFaces (G : SimpleGraph V) (U : Finset V) :
    IsLowerSet (cliqueFaces G U) := fun _ _ hts hs =>
  ⟨hts.trans hs.1, hs.2.subset (Finset.coe_subset.2 hts)⟩

omit [Fintype V] in
/-- The missing faces of a clique complex have at most two vertices. -/
theorem missingFacesLE_cliqueFaces (G : SimpleGraph V) (U : Finset V) :
    MissingFacesLE (cliqueFaces G U) 2 := by
  intro t ht
  by_cases h1 : t ⊆ U
  · have h2 : ¬ G.IsClique (t : Set V) := fun h => ht ⟨h1, h⟩
    rw [SimpleGraph.isClique_iff, Set.Pairwise] at h2
    push Not at h2
    obtain ⟨u, hu, v, hv, huv, hG⟩ := h2
    refine ⟨{u, v}, Finset.insert_subset hu (Finset.singleton_subset_iff.2 hv), fun h => ?_,
      Finset.card_le_two⟩
    exact hG (h.2 (by simp) (by simp) huv)
  · obtain ⟨v, hv, hvU⟩ := Finset.not_subset.1 h1
    exact ⟨{v}, Finset.singleton_subset_iff.2 hv,
      fun h => hvU (Finset.singleton_subset_iff.1 h.1), by simp⟩

omit [LinearOrder V] [Fintype V] in
theorem singleton_mem_cliqueFaces {G : SimpleGraph V} {U : Finset V} {v : V} :
    {v} ∈ cliqueFaces G U ↔ v ∈ U := by
  simp [cliqueFaces]

theorem skeletonGraph_cliqueFaces (G : SimpleGraph V) :
    skeletonGraph (cliqueFaces G univ) = G := by
  ext u v
  rw [skeletonGraph_adj]
  constructor
  · rintro ⟨h1, h2⟩
    exact h2.2 (by simp) (by simp) h1
  · intro h
    refine ⟨h.ne, Finset.subset_univ _, ?_⟩
    rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair]
    exact fun _ => h

/-- **Theorem of Aharoni, Berger and Meshulam**: if the second eigenvalue of the Laplacian matrix of
a graph `G` on `N` vertices is larger than `k N / (k + 1)`, then the reduced homology of the clique
complex of `G` with real coefficients vanishes in degree `k`. The bound for the second eigenvalue
is the inequality `LapGap G μ`. Theorem 1.2 of arXiv:math/0312482. -/
theorem hZero_cliqueFaces_of_lapGap (G : SimpleGraph V) {k : ℕ} {μ : ℝ} (h : LapGap G μ)
    (hμ : k * (Fintype.card V : ℝ) < (k + 1) * μ) : HZero ℝ (cliqueFaces G univ) k := by
  rcases isEmpty_or_nonempty V with h0 | h0
  · refine acyc_of_card_lt ℝ fun s _ => ?_
    rw [Finset.eq_empty_of_isEmpty s]
    simp
  have hl := isLowerSet_cliqueFaces G univ
  have hv : ∀ v, {v} ∈ cliqueFaces G univ := fun v =>
    singleton_mem_cliqueFaces.2 (Finset.mem_univ v)
  have hN : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have h1 : HasSpectralBound (FaceWeight.counting hl) 1 (min μ (Fintype.card V)) := by
    refine hasSpectralBound_vertex hl hv (min_le_right _ _) fun f hf => ?_
    rw [skeletonGraph_cliqueFaces]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Finset.sum_nonneg fun v _ => sq_nonneg _)).trans (h f hf)
  refine hZero_of_spectralBound (d := 1) (k := k) (FaceWeight.isProduct_counting hl)
    (missingFacesLE_cliqueFaces G univ) h1 ?_ (by omega) le_rfl
  have hk : (0 : ℝ) < k + 1 := by positivity
  rw [Nat.choose_one_right, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, lt_min_iff,
    Nat.cast_add, Nat.cast_one]
  have h2 : (1 - ((k : ℝ) + 1)⁻¹) * Fintype.card V = k * Fintype.card V / (k + 1) := by
    field_simp; ring
  rw [h2, div_lt_iff₀ hk, div_lt_iff₀ hk]
  constructor <;> nlinarith

/-! ### Independence complexes -/

variable {S : Set (Finset V)}

/-- The products of weights `a v` that are positive on the vertices of the faces. -/
def FaceWeight.ofVertexWeight (hS : IsLowerSet S) (a : V → ℝ) (ha : ∀ s ∈ S, ∀ v ∈ s, 0 < a v) :
    FaceWeight S := by
  classical exact
  { toFun := fun s => if s ∈ S then ∏ v ∈ s, a v else 0
    isLowerSet' := hS
    pos' := fun s hs => by rw [ite_eq_left hs]; exact Finset.prod_pos (ha s hs)
    zero' := fun s hs => ite_eq_right hs }

omit [LinearOrder V] [Fintype V] in
theorem FaceWeight.isProduct_ofVertexWeight (hS : IsLowerSet S) (a : V → ℝ)
    (ha : ∀ s ∈ S, ∀ v ∈ s, 0 < a v) (h0 : ∀ v, 0 ≤ a v) :
    (FaceWeight.ofVertexWeight hS a ha).IsProduct a :=
  ⟨h0, fun _ hs => ite_eq_left hs⟩

/-- A complex whose missing faces have at most two vertices, with products of vertex weights `a`: if
the nonface form in degree `0` is at most `c ‖φ‖²` and `n c < ∑_v a v`, then `H̃_{n-1} = 0`. -/
theorem acyc_of_nonfaceForm_le {W : FaceWeight S} {a : V → ℝ} (hW : W.IsProduct a)
    (hS : MissingFacesLE S 2) (hv : ∀ v, a v ≠ 0 → {v} ∈ S) {c : ℝ}
    (hc : ∀ φ : Cochain W 1, nonfaceForm S a φ ≤ c * W.sqNorm φ) {n : ℕ}
    (hn : n * c < ∑ v, a v) : Acyc ℝ S n := by
  cases n with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at hn
    obtain ⟨v, -, hv0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn.ne'
    exact acyc_zero ℝ (hv v hv0)
  | succ k =>
    have h1 : HasSpectralBound W 1 (∑ v, a v - c) := hasSpectralBound_iff.2 fun φ => by
      rw [sqNorm_add_sqNorm hW]
      have := hc φ
      linarith
    refine HasSpectralBound.hZero ?_ (h1.choose (d := 1) hW hS (by omega : 1 ≤ k + 1))
    rw [Nat.choose_one_right]
    linarith

open Classical in
/-- The nonface form of an independence complex in degree `0`. -/
theorem two_mul_nonfaceForm_indep (G : SimpleGraph V) (U : Finset V)
    {W : FaceWeight (cliqueFaces Gᶜ U)} {a : V → ℝ} (ha : ∀ v ∉ U, a v = 0) (φ : Cochain W 1) :
    2 * nonfaceForm (cliqueFaces Gᶜ U) a φ =
      ∑ u, ∑ v, if G.Adj u v then a u * a v * (φ {u} - φ {v}) ^ 2 else 0 := by
  rw [nonfaceForm, Finset.sum_filter, two_mul_sum_eq_sum_pair]
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : u = v
    · subst huv; simp
    rw [ite_eq_left huv, cobd_pair _ huv, mul_pow, sgn_sq_real, one_mul, Finset.prod_pair huv]
    by_cases hu : u ∈ U
    · by_cases hv : v ∈ U
      · have h1 : {u, v} ∉ cliqueFaces Gᶜ U ↔ G.Adj u v := by
          have h2 : {u, v} ∈ cliqueFaces Gᶜ U ↔ ¬ G.Adj u v := by
            change _ ∧ Gᶜ.IsClique (({u, v} : Finset V) : Set V) ↔ _
            rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair,
              SimpleGraph.compl_adj]
            simp [Finset.insert_subset_iff, hu, hv, huv]
          rw [h2, not_not]
        simp only [h1]
      · simp [ha v hv]
    · simp [ha u hu]
  · intro t ht
    rw [Cochain.cobd_eq_zero_of_card_ne φ ht]
    simp

theorem sqNorm_vertex_isProduct {W : FaceWeight S} {a : V → ℝ} (hW : W.IsProduct a)
    (φ : Cochain W 1) : W.sqNorm φ = ∑ v, a v * φ {v} ^ 2 := by
  rw [sqNorm_vertex]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : {v} ∈ S
  · rw [hW.eq_prod _ hv, Finset.prod_singleton]
  · rw [φ.apply_of_notMem hv, sq, zero_mul, mul_zero, mul_zero]

/-- The nonface form of an independence complex in degree `0` is at most `Λ ‖φ‖²` if the energy
satisfies `∑_{uv ∈ E} (f u - f v)² ≤ Λ ∑_v f(v)²`, for the weight `1`. In particular `H̃_{n-1} = 0`
if `n Λ < N`; here `Λ` is an upper bound for the eigenvalues of the Laplacian matrix of `G`.
Aharoni, Berger, Meshulam, arXiv:math/0312482. -/
theorem acyc_indep_of_eigenvalue (G : SimpleGraph V) {Λ : ℝ}
    (hΛ : ∀ f : V → ℝ, Spectral.energy G f ≤ Λ * ∑ v, f v ^ 2) {n : ℕ}
    (hn : n * Λ < Fintype.card V) : Acyc ℝ (cliqueFaces Gᶜ univ) n := by
  classical
  have hl := isLowerSet_cliqueFaces Gᶜ univ
  have hW := FaceWeight.isProduct_counting hl
  refine acyc_of_nonfaceForm_le hW (missingFacesLE_cliqueFaces _ _)
    (fun v _ => singleton_mem_cliqueFaces.2 (Finset.mem_univ v)) (c := Λ) (fun φ => ?_)
    (by simpa using hn)
  have h1 := two_mul_nonfaceForm_indep G univ (a := fun _ => 1) (by simp) φ
  have h2 := hΛ fun v => φ {v}
  rw [sqNorm_vertex_isProduct hW]
  simp only [one_mul] at h1 ⊢
  rw [Spectral.energy] at h2
  have h3 : (∑ u, ∑ v, if G.Adj u v then (φ {u} - φ {v}) ^ 2 else 0) =
      2 * nonfaceForm (cliqueFaces Gᶜ univ) (fun _ => 1) φ := by
    rw [h1]
  linarith

omit [LinearOrder V] in
/-- The eigenvalues of the Laplacian matrix are at most twice the maximal degree. -/
theorem energy_le_of_degree (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}
    (hD : ∀ v, G.degree v ≤ D) (f : V → ℝ) :
    Spectral.energy G f ≤ (2 * D) * ∑ v, f v ^ 2 := by
  classical
  have h1 : ∀ v, Spectral.deg G v = G.degree v := fun v => by
    rw [Spectral.deg, ← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter, Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun u _ => by congr
  have h2 : Spectral.degNormSq G f ≤ D * ∑ v, f v ^ 2 := by
    rw [Spectral.degNormSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [h1]; exact Nat.cast_le.2 (hD v)
  have h3 : 0 ≤ Spectral.degNormSq G f + Spectral.adjForm G f := by
    have h4 : 2 * (Spectral.degNormSq G f + Spectral.adjForm G f) =
        ∑ u, ∑ v, if G.Adj u v then (f u + f v) ^ 2 else 0 := by
      have h5 : ∑ u, ∑ v, (if G.Adj u v then f u ^ 2 else 0) = Spectral.degNormSq G f := by
        simp only [Spectral.degNormSq, Spectral.deg, Finset.sum_mul, ite_mul, one_mul, zero_mul]
      have h6 : ∑ u, ∑ v, (if G.Adj u v then f v ^ 2 else 0) = Spectral.degNormSq G f := by
        rw [Finset.sum_comm, ← h5]
        simp only [G.adj_comm]
      rw [mul_add, two_mul (Spectral.degNormSq G f)]
      nth_rewrite 1 [← h5]
      rw [← h6, Spectral.adjForm, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h : G.Adj u v
      · simp only [ite_eq_left h]; ring
      · simp only [ite_eq_right h]; ring
    have h5 : (0 : ℝ) ≤ ∑ u, ∑ v, if G.Adj u v then (f u + f v) ^ 2 else 0 :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by split_ifs <;> positivity
    linarith
  rw [Spectral.energy_eq]
  linarith

/-- If `2 n Δ < N` for a graph on `N` vertices with all degrees at most `Δ`, then `H̃_{n-1} = 0` for
its independence complex, with real coefficients. -/
theorem acyc_indep_of_degree (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}
    (hD : ∀ v, G.degree v ≤ D) {n : ℕ} (hn : 2 * n * D < Fintype.card V) :
    Acyc ℝ (cliqueFaces Gᶜ univ) n := by
  refine acyc_indep_of_eigenvalue G (energy_le_of_degree G hD) ?_
  have h := (Nat.cast_lt (α := ℝ)).2 hn
  push_cast at h
  linarith

/-! ### Vector representations -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector representation of the subgraph of `G` induced on `U`: the inner products of the vectors
are nonnegative, and at least `1` for adjacent vertices. -/
structure IsVectorRepresentation (G : SimpleGraph V) (U : Finset V) (P : V → E) : Prop where
  one_le : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → 1 ≤ inner ℝ (P u) (P v)
  nonneg : ∀ u ∈ U, ∀ v ∈ U, 0 ≤ inner ℝ (P u) (P v)

/-- The nonface form of an independence complex in degree `0` is at most `‖φ‖²` for the products of
vertex weights `a` with `∑_u a u ⟨P u, P v⟩ ≤ 1`, where `P` is a vector representation. -/
theorem nonfaceForm_vertex_le {G : SimpleGraph V} {U : Finset V} {P : V → E}
    (hP : IsVectorRepresentation G U P) {W : FaceWeight (cliqueFaces Gᶜ U)} {a : V → ℝ}
    (hW : W.IsProduct a) (ha : ∀ v ∉ U, a v = 0)
    (hsum : ∀ v ∈ U, ∑ u, a u * inner ℝ (P u) (P v) ≤ 1) (φ : Cochain W 1) :
    nonfaceForm (cliqueFaces Gᶜ U) a φ ≤ 1 * W.sqNorm φ := by
  classical
  have h1 := two_mul_nonfaceForm_indep G U ha φ
  rw [sqNorm_vertex_isProduct hW]
  set f : V → ℝ := fun v => φ {v} with hf
  have h2 : (∑ u, ∑ v, if G.Adj u v then a u * a v * (f u - f v) ^ 2 else 0) ≤
      ∑ u, ∑ v, a u * a v * inner ℝ (P u) (P v) * (f u - f v) ^ 2 := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    by_cases hu : u ∈ U
    · by_cases hv : v ∈ U
      · have h3 : 0 ≤ a u * a v * (f u - f v) ^ 2 :=
          mul_nonneg (mul_nonneg (hW.nonneg u) (hW.nonneg v)) (sq_nonneg _)
        rw [mul_right_comm (a u * a v)]
        split_ifs with h
        · exact le_mul_of_one_le_right h3 (hP.one_le u hu v hv h)
        · exact mul_nonneg h3 (hP.nonneg u hu v hv)
      · simp [ha v hv]
    · simp [ha u hu]
  have h3 : ∑ u, ∑ v, a u * a v * inner ℝ (P u) (P v) * f u ^ 2 ≤ ∑ v, a v * f v ^ 2 := by
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hu : u ∈ U
    · have h4 : ∑ v, a u * a v * inner ℝ (P u) (P v) * f u ^ 2 =
          (a u * f u ^ 2) * ∑ v, a v * inner ℝ (P v) (P u) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by rw [real_inner_comm]; ring
      rw [h4]
      exact mul_le_of_le_one_right (mul_nonneg (hW.nonneg u) (sq_nonneg _)) (hsum u hu)
    · simp [ha u hu]
  have h4 : ∑ u, ∑ v, a u * a v * inner ℝ (P u) (P v) * f v ^ 2 =
      ∑ u, ∑ v, a u * a v * inner ℝ (P u) (P v) * f u ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      rw [real_inner_comm]; ring
  have h5 : 0 ≤ ∑ u, ∑ v, a u * a v * inner ℝ (P u) (P v) * (f u * f v) := by
    have h6 : ∑ u, ∑ v, a u * a v * inner ℝ (P u) (P v) * (f u * f v) =
        inner ℝ (∑ u, (a u * f u) • P u) (∑ v, (a v * f v) • P v) := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [inner_smul_left, inner_smul_right, conj_trivial]
      ring
    rw [h6]
    exact real_inner_self_nonneg
  have h7 : ∑ u, ∑ v, a u * a v * inner ℝ (P u) (P v) * (f u - f v) ^ 2 =
      ∑ u, ∑ v, a u * a v * inner ℝ (P u) (P v) * f u ^ 2 +
      ∑ u, ∑ v, a u * a v * inner ℝ (P u) (P v) * f v ^ 2 -
      2 * ∑ u, ∑ v, a u * a v * inner ℝ (P u) (P v) * (f u * f v) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  rw [h7, h4] at h2
  rw [← h1] at h2
  linarith

/-- **Vector representations and independence complexes**, in terms of packings: let `P` be a vector
representation of the subgraph of `G` induced on `U`, and let `a ≥ 0` satisfy
`∑_{u ∈ U} a u ⟨P u, P v⟩ ≤ 1` for all `v ∈ U`. If `n < ∑_{u ∈ U} a u`, then the independence
complex of the subgraph has vanishing reduced homology in degree `n - 1`, with real coefficients.
-/
theorem acyc_indep_of_packing {G : SimpleGraph V} {U : Finset V} {P : V → E}
    (hP : IsVectorRepresentation G U P) {a : V → ℝ} (ha : ∀ v ∈ U, 0 ≤ a v)
    (hsum : ∀ v ∈ U, ∑ u ∈ U, a u * inner ℝ (P u) (P v) ≤ 1) {n : ℕ}
    (hn : (n : ℝ) < ∑ u ∈ U, a u) : Acyc ℝ (cliqueFaces Gᶜ U) n := by
  classical
  -- a small positive multiple of the constant function makes the weights positive on `U`
  set C := ∑ u ∈ U, ∑ v ∈ U, inner ℝ (P u) (P v) with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun u hu =>
    Finset.sum_nonneg fun v hv => hP.nonneg u hu v hv
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set ε := (∑ u ∈ U, a u - n) / (n * C + 1) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by positivity)
  have hε1 : ε * (n * C) < ∑ u ∈ U, a u - n := by
    have h1 : ε * (n * C + 1) = ∑ u ∈ U, a u - n := div_mul_cancel₀ _ (by positivity)
    linarith
  have hD : 0 < 1 + ε * C := by positivity
  let b : V → ℝ := fun v => if v ∈ U then (a v + ε) / (1 + ε * C) else 0
  have hb1 : ∀ v ∈ U, b v = (a v + ε) / (1 + ε * C) := fun v hv => ite_eq_left hv
  have hb2 : ∀ v ∉ U, b v = 0 := fun v hv => ite_eq_right hv
  have hb0 : ∀ v ∈ U, 0 < b v := fun v hv => by
    rw [hb1 v hv]; have := ha v hv; positivity
  have hb3 : ∀ v, 0 ≤ b v := fun v => by
    by_cases hv : v ∈ U
    · exact (hb0 v hv).le
    · rw [hb2 v hv]
  have hbsum : ∀ g : V → ℝ, ∑ v, b v * g v = (∑ v ∈ U, (a v + ε) * g v) / (1 + ε * C) := by
    intro g
    rw [← Finset.sum_subset (Finset.subset_univ U) fun v _ hv => by rw [hb2 v hv, zero_mul],
      Finset.sum_div]
    exact Finset.sum_congr rfl fun v hv => by rw [hb1 v hv]; ring
  have hl := isLowerSet_cliqueFaces Gᶜ U
  have hW := FaceWeight.isProduct_ofVertexWeight hl b (fun s hs v hv => hb0 v (hs.1 hv)) hb3
  refine acyc_of_nonfaceForm_le hW (missingFacesLE_cliqueFaces _ _)
    (fun v hv => singleton_mem_cliqueFaces.2 (by by_contra h; exact hv (hb2 v h)))
    (nonfaceForm_vertex_le hP hW hb2 fun v hv => ?_) ?_
  · rw [hbsum, div_le_one hD]
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add (hsum v hv) (mul_le_mul_of_nonneg_left ?_ hε0.le)
    rw [hC, Finset.sum_comm]
    exact Finset.single_le_sum (f := fun v => ∑ u ∈ U, inner ℝ (P u) (P v))
      (fun v hv => Finset.sum_nonneg fun u hu => hP.nonneg u hu v hv) hv
  · have h1 := hbsum fun _ => 1
    simp only [mul_one] at h1
    rw [h1, mul_one, lt_div_iff₀ hD, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have h2 : 0 ≤ (#U : ℝ) * ε := by positivity
    linarith

/-- Duality for the coverings and packings of a matrix `M`: if every `x ≥ 0` with
`∑_u x u M u v ≥ 1` for all `v` has `∑ x ≥ c`, then there is an `a ≥ 0` with
`∑_v M u v a v ≤ 1` for all `u` and `∑ a ≥ c`. -/
theorem exists_packing_of_forall_covering {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) {c : ℝ}
    (h : ∀ x : ι → ℝ, 0 ≤ x → (∀ v, 1 ≤ (x ᵥ* M) v) → c ≤ ∑ v, x v) :
    ∃ a : ι → ℝ, 0 ≤ a ∧ (∀ u, (M *ᵥ a) u ≤ 1) ∧ c ≤ ∑ v, a v := by
  classical
  let B : Matrix (ι ⊕ ι ⊕ Unit) ι ℝ := fromRows (-1) (fromRows M (Matrix.of fun _ _ => -1))
  let b : ι ⊕ ι ⊕ Unit → ℝ := Sum.elim 0 (Sum.elim 1 fun _ => -c)
  obtain ⟨a, ha⟩ := (Matrix.exists_mulVec_le_iff B b).2 fun y hy hyB => by
    obtain ⟨p, q, r, rfl⟩ : ∃ p q r, y = Sum.elim p (Sum.elim q r) :=
      ⟨y ∘ Sum.inl, y ∘ Sum.inr ∘ Sum.inl, y ∘ Sum.inr ∘ Sum.inr, by
        ext (i | i | i) <;> rfl⟩
    have hp : ∀ i, 0 ≤ p i := fun i => hy (Sum.inl i)
    have hq : ∀ i, 0 ≤ q i := fun i => hy (Sum.inr (Sum.inl i))
    have hr : 0 ≤ r () := hy (Sum.inr (Sum.inr ()))
    have h1 : ∀ v, (q ᵥ* M) v = p v + r () := fun v => by
      have h2 := congrFun hyB v
      simp only [B, sumElim_vecMul_fromRows, Pi.add_apply, Pi.zero_apply, vecMul_neg,
        vecMul_one, Pi.neg_apply] at h2
      have h3 : (r ᵥ* (Matrix.of fun _ _ => -1 : Matrix Unit ι ℝ)) v = -r () := by
        simp [vecMul, dotProduct]
      rw [h3] at h2
      linarith
    have h2 : (Sum.elim p (Sum.elim q r)) ⬝ᵥ b = ∑ v, q v - r () * c := by
      simp [b, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]
    rw [h2]
    rcases hr.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, sub_zero]
      exact Finset.sum_nonneg fun v _ => hq v
    · have h3 := h (fun v => q v / r ()) (fun v => div_nonneg (hq v) hr) fun v => by
        have h4 : ((fun v => q v / r ()) ᵥ* M) v = (q ᵥ* M) v / r () := by
          simp only [vecMul, dotProduct, Finset.sum_div]
          exact Finset.sum_congr rfl fun u _ => by ring
        rw [h4, h1, one_le_div h0]
        linarith [hp v]
      rw [← Finset.sum_div, le_div_iff₀ h0] at h3
      linarith
  refine ⟨a, fun v => ?_, fun u => ?_, ?_⟩
  · have h1 := ha (Sum.inl v)
    simpa [B, b, fromRows_mulVec, neg_mulVec] using h1
  · have h1 := ha (Sum.inr (Sum.inl u))
    simpa [B, b, fromRows_mulVec] using h1
  · have h1 := ha (Sum.inr (Sum.inr ()))
    simp only [B, b, fromRows_mulVec, Sum.elim_inr] at h1
    simp only [mulVec, dotProduct, Matrix.of_apply, neg_mul, one_mul,
      Finset.sum_neg_distrib] at h1
    linarith

/-- **Vector domination and independence complexes** (Aharoni, Berger, Meshulam,
arXiv:math/0312482): let `P` be a vector representation of the subgraph of `G` induced on `U`. If
every `x ≥ 0` on `U` with `∑_{u ∈ U} x u ⟨P u, P v⟩ ≥ 1` for all `v ∈ U` satisfies
`∑_{u ∈ U} x u ≥ c`, and `n < c`, then the independence complex of the subgraph has vanishing
reduced homology in degree `n - 1`, with real coefficients. -/
theorem acyc_indep_of_domination {G : SimpleGraph V} {U : Finset V} {P : V → E}
    (hP : IsVectorRepresentation G U P) {c : ℝ}
    (hc : ∀ x : V → ℝ, (∀ v, 0 ≤ x v) →
      (∀ v ∈ U, 1 ≤ ∑ u ∈ U, x u * inner ℝ (P u) (P v)) → c ≤ ∑ u ∈ U, x u) {n : ℕ}
    (hn : (n : ℝ) < c) : Acyc ℝ (cliqueFaces Gᶜ U) n := by
  classical
  have key : ∀ (y : U → ℝ) (g : V → ℝ), ∑ u ∈ U, (if h : u ∈ U then y ⟨u, h⟩ else 0) * g u =
      ∑ u : U, y u * g u := fun y g => by
    rw [← Finset.sum_coe_sort U]
    exact Finset.sum_congr rfl fun u _ => by rw [dite_eq_left u.2]
  obtain ⟨a, ha, h1, h2⟩ := exists_packing_of_forall_covering
    (Matrix.of fun u v : U => inner ℝ (P u) (P v)) (c := c) fun x hx h => by
      have h3 := hc (fun v => if h : v ∈ U then x ⟨v, h⟩ else 0)
        (fun v => by split_ifs with hv; exacts [hx _, le_rfl]) fun v hv => by
          rw [key x fun u => inner ℝ (P u) (P v)]
          exact h ⟨v, hv⟩
      have h4 := key x fun _ => 1
      simp only [mul_one] at h4
      rwa [h4] at h3
  refine acyc_indep_of_packing hP (a := fun v => if h : v ∈ U then a ⟨v, h⟩ else 0)
    (fun v hv => by rw [dite_eq_left hv]; exact ha _) (fun v hv => ?_) ?_
  · rw [key a fun u => inner ℝ (P u) (P v)]
    refine le_trans (le_of_eq ?_) (h1 ⟨v, hv⟩)
    exact Finset.sum_congr rfl fun u _ => by
      change _ = inner ℝ (P v) (P u) * a u
      rw [real_inner_comm, mul_comm]
  · have h4 := key a fun _ => 1
    simp only [mul_one] at h4
    rw [h4]
    exact hn.trans_le h2

/-- **A Hall type theorem for independent sets** (Aharoni, Berger, Meshulam, arXiv:math/0312482):
let the vertices of a finite graph `G` be colored by the finite set `ι`. Suppose that for every
nonempty set `I` of colors the subgraph induced on the vertices with colors in `I` has a vector
representation whose dominating functions `x` all satisfy `∑ x ≥ c I`, where `c I > |I| - 1`. Then
`G` has an independent set with exactly one vertex of each color. -/
theorem exists_colorful_independent {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGraph V)
    (f : V → ι) (P : Finset ι → V → E) (c : Finset ι → ℝ)
    (hP : ∀ I, I.Nonempty →
      IsVectorRepresentation G (univ.filter fun v => f v ∈ I) (P I))
    (hc : ∀ I, I.Nonempty → ∀ x : V → ℝ, (∀ v, 0 ≤ x v) →
      (∀ v, f v ∈ I → 1 ≤ ∑ u ∈ univ.filter (fun v => f v ∈ I), x u * inner ℝ (P I u) (P I v)) →
      c I ≤ ∑ u ∈ univ.filter (fun v => f v ∈ I), x u)
    (hI : ∀ I, I.Nonempty → (#I : ℝ) - 1 < c I) :
    ∃ s : Finset V, G.IsIndepSet (s : Set V) ∧ #s = Fintype.card ι ∧ s.image f = univ := by
  obtain ⟨s, hs, hs'⟩ := exists_colorful_clique ℝ Gᶜ f fun I hne =>
    acyc_indep_of_domination (hP I hne) (fun x hx h => hc I hne x hx fun v hv =>
      h v (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩)) (n := #I - 1) (by
        rw [Nat.cast_sub hne.card_pos, Nat.cast_one]; exact hI I hne)
  exact ⟨s, by rwa [SimpleGraph.isClique_compl] at hs, hs'⟩

end TopComb.Laplacian
