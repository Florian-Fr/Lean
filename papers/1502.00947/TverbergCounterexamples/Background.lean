module

public import TverbergCounterexamples.Defs
public import TopComb.Tverberg.Constraints.Affine
public import TopComb.Tverberg.VanKampenFlores
public import TopComb.Prescribable.Exact
public import TopComb.Basic.PGroupFixed
public import TopComb.Index.GIndexExtension
public import TopComb.CellAction.EquivariantExtension

@[expose] public section

/-!
# The background statements of the paper

Statements that arXiv:1502.00947 recalls in passing:

* **Introduction, the affine case** (`topTverberg_affine`): the conjecture holds for affine maps;
  this is Tverberg's theorem (the library's `TopComb.affine_tverberg`), for every `r ≥ 1`.
* **Introduction, `d = 1`** (`topTverberg_one`): the conjecture holds in dimension one, for every
  `r`. Affine Tverberg for the vertex values gives faces whose convex hulls of values share a point
  `y`; by the intermediate value theorem on each face, `f` attains `y` there.
* **After Corollary 3, Volovikov and Sarkaria** (`volovikov_sarkaria`): for `r` a prime power and
  `N ≥ (r−1)(rk+2)`, every continuous map `Δ_N → ℝ^{rk}` maps some `r` pairwise disjoint faces of
  dimension at most `(r−1)k` to sets with a common point, so no map as in Corollary 3 exists.
* **Proof of Corollary 3, Özaydin's Lemma 2.1** (`TopComb.exists_fixed_mem_SW_of_isPGroup`,
  `ozaydin_fixed_point`): for `r` not a prime power, `p`-subgroups of `𝔖_r` have fixed points in
  `S(W_r^{⊕rk})`.
* **After Corollary 3, Matoušek's Lemma 6.2.2** (`matousek_equivariant_map` for simplicial
  complexes and `matousek_equivariant_map_cw` for CW complexes, from the library's
  `TopComb.GIndex.nonempty_equivariantMap_of_isConnBelow` and
  `TopComb.CellAction.nonempty_equivariantMap_of_isConnBelow`): an `n`-dimensional, finite, free
  `𝔖_r`-complex admits an equivariant map into every `(n−1)`-connected `𝔖_r`-space.
-/

noncomputable section

open Finset TopComb

namespace TverbergCounterexamples

variable {r : ℕ}

/-- **The affine case** (the paper's introduction; Tverberg's theorem): the conclusion of the
topological Tverberg conjecture holds for every affine map `Δ_{(r−1)(d+1)} → ℝ^d`, for every
`r ≥ 1`. -/
theorem topTverberg_affine (hr : 1 ≤ r) {d : ℕ} (p : Fin ((r - 1) * (d + 1) + 1) → Fin d → ℝ) :
    ∃ σ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1)), (∀ i, (σ i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet (affMap p) σ :=
  affine_tverberg hr le_rfl p

/-- The vertex `e_v` of `Δ_N` lies in every face containing `v`. -/
theorem single_mem_face {N : ℕ} {σ : Finset (Fin (N + 1))} {v : Fin (N + 1)} (hv : v ∈ σ) :
    (Pi.single v 1 : Fin (N + 1) → ℝ) ∈ face σ := by
  refine ⟨⟨fun w => ?_, by simp⟩, fun w hw => ?_⟩
  · by_cases h : w = v
    · subst h
      simp
    · simp [h]
  · by_cases h : w = v
    · exact h ▸ hv
    · simp [supp, h] at hw

/-- In dimension one, a continuous map attains on a face every value between its values at the
vertices of the face: if `y` lies in the convex hull of the values `f(e_v)`, `v ∈ σ`, then
`y ∈ f(σ)`. -/
theorem mem_image_face_of_mem_convexHull {N : ℕ} {f : (Fin (N + 1) → ℝ) → Fin 1 → ℝ}
    (hf : ContinuousOn f (Simplex N)) {σ : Finset (Fin (N + 1))} (hσ : σ.Nonempty)
    {y : Fin 1 → ℝ}
    (hy : y ∈ convexHull ℝ ((fun v => f (Pi.single v 1)) '' (σ : Set (Fin (N + 1))))) :
    y ∈ f '' face σ := by
  obtain ⟨a, ha, hamin⟩ := σ.exists_min_image (fun v => f (Pi.single v 1) 0) hσ
  obtain ⟨b, hb, hbmax⟩ := σ.exists_max_image (fun v => f (Pi.single v 1) 0) hσ
  have hy0 : y 0 ∈ Set.Icc (f (Pi.single a 1) 0) (f (Pi.single b 1) 0) := by
    have hconv : Convex ℝ {z : Fin 1 → ℝ | z 0 ∈ Set.Icc (f (Pi.single a 1) 0)
        (f (Pi.single b 1) 0)} :=
      (convex_Icc _ _).linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)
    refine convexHull_min ?_ hconv hy
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨hamin v hv, hbmax v hv⟩
  have hconn : IsPreconnected ((fun x => f x 0) '' face σ) :=
    (PLApprox.convex_face σ).isPreconnected.image _
      ((continuous_apply 0).comp_continuousOn (hf.mono (face_subset_Simplex σ)))
  obtain ⟨x, hx, hxy⟩ := hconn.Icc_subset ⟨_, single_mem_face ha, rfl⟩
    ⟨_, single_mem_face hb, rfl⟩ hy0
  refine ⟨x, hx, funext fun j => ?_⟩
  rw [Subsingleton.elim j 0]
  exact hxy

/-- **The case `d = 1`** (the paper's introduction: "the conjecture is trivial for `d = 1`"): every
continuous map `Δ_{2(r−1)} → ℝ` maps some `r` pairwise disjoint faces to sets with a common
point, for every `r`. -/
theorem topTverberg_one (r : ℕ) : TopTverberg r 1 := by
  intro f hf
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, 0, fun i => i.elim0⟩
  obtain ⟨σ, hne, hdisj, y, hy⟩ :=
    affine_tverberg hr le_rfl (fun v : Fin ((r - 1) * (1 + 1) + 1) => f (Pi.single v 1))
  refine ⟨σ, hne, hdisj, y, fun i => mem_image_face_of_mem_convexHull hf (hne i) ?_⟩
  rw [← affMap_image_face]
  exact hy i

/-- **Volovikov and Sarkaria** (after Corollary 3, cited): if `r` is a prime power and
`N ≥ (r−1)(rk+2)`, then every continuous map `f : Δ_N → ℝ^{rk}` maps some `r` pairwise disjoint
faces of dimension at most `(r−1)k` to sets with a common point. So a map as in Corollary 3 does
not exist for prime powers `r`. -/
theorem volovikov_sarkaria (hpp : IsPrimePow r) {k N : ℕ} (hN : (r - 1) * (r * k + 2) ≤ N)
    (f : (Fin (N + 1) → ℝ) → Fin (r * k) → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), DisjFaces (fun _ => (r - 1) * k) σ ∧ ImagesMeet f σ :=
  ((van_kampen_flores_general hpp (d := r * k) (k := (r - 1) * k) (by ring_nf; rfl)).mono hN) f hf

/-- Volovikov and Sarkaria in the form of Corollary 3: for `r` a prime power and
`N ≥ (r−1)(rk+2)`, no continuous map `Δ_N → ℝ^{rk}` as in Corollary 3 exists. -/
theorem not_corollary_3_of_isPrimePow (hpp : IsPrimePow r) {k N : ℕ}
    (hN : (r - 1) * (r * k + 2) ≤ N) :
    ¬ ∃ f : (Fin (N + 1) → ℝ) → Fin (r * k) → ℝ, ContinuousOn f (Simplex N) ∧
      ∀ σ : Fin r → Finset (Fin (N + 1)), DisjFaces (fun _ => (r - 1) * k) σ →
        ¬ ImagesMeet f σ := by
  rintro ⟨f, hf, hno⟩
  obtain ⟨σ, hσ, hm⟩ := volovikov_sarkaria hpp hN f hf
  exact hno σ hσ hm

/-- **Özaydin's Lemma 2.1** (cited in the proof of Corollary 3): if `r ≥ 2` is not a prime power,
every `p`-subgroup of `𝔖_r` has a fixed point in `S(W_r^{⊕rk})`, `k ≥ 1`. -/
theorem ozaydin_fixed_point {k p : ℕ} [Fact p.Prime] (hr : 2 ≤ r) (hnpp : ¬ IsPrimePow r)
    (hk : 1 ≤ k) (H : Subgroup (Equiv.Perm (Fin r))) (hH : IsPGroup p H) :
    ∃ y ∈ SW r (r * k), ∀ π ∈ H, tupAct π y = y :=
  exists_fixed_mem_SW_of_isPGroup hr hnpp (Nat.one_le_iff_ne_zero.2 (by positivity)) H hH

/-- **Matoušek's Lemma 6.2.2** (cited after Corollary 3): an `n`-dimensional, finite, free
`𝔖_r`-complex admits an equivariant map into every `(n−1)`-connected `𝔖_r`-space. Here the
complex is a finite simplicial complex `K` on which `𝔖_r` acts simplicially, freely on the
realization `|K|`, and `(n−1)`-connected is `IsConnBelow n` (for `n = 0`: nonempty). -/
theorem matousek_equivariant_map {V : Type*} [Finite V] (K : AbstractSimplicialComplex V)
    [MulAction (Equiv.Perm (Fin r)) V] [K.IsSimplicialAction (Equiv.Perm (Fin r))]
    (hfree : let _ := K.realizationMulAction (Equiv.Perm (Fin r))
      IsFreeAction (Equiv.Perm (Fin r)) K.Realization)
    {n : ℕ} (hdim : K.dimension = (n : WithBot ℕ∞))
    {Y : Type*} [TopologicalSpace Y] [MulAction (Equiv.Perm (Fin r)) Y]
    [ContinuousConstSMul (Equiv.Perm (Fin r)) Y] (hY : TopologicalSpace.IsConnBelow n Y) :
    let _ := K.realizationMulAction (Equiv.Perm (Fin r))
    Nonempty (EquivariantMap (Equiv.Perm (Fin r)) K.Realization Y) :=
  GIndex.nonempty_equivariantMap_of_isConnBelow K hfree hdim.le hY

open Topology.RelCWComplex in
open scoped Pointwise in
/-- **Matoušek's Lemma 6.2.2** (cited after Corollary 3) for CW complexes: an `n`-dimensional,
finite, free `𝔖_r`-complex admits an equivariant map into every `(n−1)`-connected `𝔖_r`-space.
Here the complex is a finite Hausdorff CW complex `E` with an action of `𝔖_r` by homeomorphisms
that carries each open `m`-cell onto an open `m`-cell, such that only the identity carries an
open cell onto itself; it has `n`-cells and no cells of dimension above `n`. -/
theorem matousek_equivariant_map_cw {E : Type*} [TopologicalSpace E] [T2Space E]
    [Topology.CWComplex (Set.univ : Set E)] [Topology.RelCWComplex.Finite (Set.univ : Set E)]
    [MulAction (Equiv.Perm (Fin r)) E] [ContinuousConstSMul (Equiv.Perm (Fin r)) E]
    (hcell : ∀ (g : Equiv.Perm (Fin r)) (m : ℕ) (i : cell (Set.univ : Set E) m),
      ∃ j : cell (Set.univ : Set E) m, g • openCell m i = openCell m j)
    (hfree : ∀ (g : Equiv.Perm (Fin r)) (m : ℕ) (i : cell (Set.univ : Set E) m),
      g • openCell m i = openCell m i → g = 1)
    {n : ℕ} (hdim : Nonempty (cell (Set.univ : Set E) n) ∧
      ∀ m, n < m → IsEmpty (cell (Set.univ : Set E) m))
    {Y : Type*} [TopologicalSpace Y] [MulAction (Equiv.Perm (Fin r)) Y]
    [ContinuousConstSMul (Equiv.Perm (Fin r)) Y] (hY : TopologicalSpace.IsConnBelow n Y) :
    Nonempty (EquivariantMap (Equiv.Perm (Fin r)) E Y) :=
  CellAction.nonempty_equivariantMap_of_isConnBelow hcell hfree hdim.2 hY

end TverbergCounterexamples
