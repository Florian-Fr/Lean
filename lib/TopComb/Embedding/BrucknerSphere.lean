module

public import TopComb.Embedding.WeakSeparation
public import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableSphere
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Brückner's sphere

M. Brückner's sphere is a simplicial complex with 8 vertices and 20 tetrahedra in which any two
vertices are joined by an edge. Among the triangulations of the 3-sphere with at most 8 vertices,
only this one and Barnette's sphere are not boundary complexes of convex polytopes (B. Grünbaum and
V. P. Sreedharan, D. Barnette). J. Mihalisin and G. Williams, *Nonconvex embeddings of the
exceptional simplicial 3-spheres with 8 vertices*, J. Combin. Theory Ser. A 98 (2002), 74-86, embed
both spheres in `ℝ⁴` with straight simplices.

* `Bruckner.nonempty_homeomorph_sphere`: the realization of the complex is homeomorphic to the
  3-sphere. The order in which the facets are listed is a shelling, and every triangle lies in two
  tetrahedra.
* `Bruckner.isClosedEmbedding_realizationMap`: with vertices at the points of `{-1, 0, 1}⁴` listed
  in `Bruckner.position`, the map that is affine on every simplex is an embedding into `ℝ⁴`. The
  29 affine functionals of `Bruckner.functional` weakly separate the tetrahedra.
* `Bruckner.not_strictly_supported`: the complex is not the boundary complex of a convex
  4-polytope: there are no points `p 0, …, p 7` of a 4-dimensional space for which the four points
  of each tetrahedron span a hyperplane with the other four points strictly on one side. The proof
  uses eight of the tetrahedra. Six points of a 4-dimensional space have an affine dependence, and
  the supporting functional of a tetrahedron inside a set of six vertices gives opposite signs to
  the two coefficients off the tetrahedron. This determines signs in the dependences of the vertex
  sets `{0, 1, 2, 3, 5, 6}` and `{1, 2, 3, 4, 5, 6}`. Eliminating the vertex `3` gives a dependence
  of `{0, 1, 2, 4, 5, 6}` with opposite signs at `0` and `6`, while the tetrahedra `{2, 4, 5, 6}`
  and `{0, 2, 4, 5}` ask for equal signs there.
-/

@[expose] public section

noncomputable section

open Finset PreAbstractSimplicialComplex TopComb.WeakSeparation

namespace TopComb.Bruckner

/-- The twenty tetrahedra of Brückner's sphere on the vertices `0, …, 7`, in a shelling order. -/
def facet : Fin 20 → Finset (Fin 8) :=
  ![{0, 1, 2, 3}, {0, 1, 2, 6}, {0, 1, 3, 6}, {0, 2, 3, 7}, {0, 2, 4, 6}, {0, 2, 4, 5},
    {0, 2, 5, 7}, {0, 3, 4, 6}, {0, 3, 4, 7}, {0, 4, 5, 7}, {1, 2, 3, 7}, {1, 2, 6, 7},
    {1, 3, 4, 7}, {1, 4, 5, 7}, {1, 3, 4, 5}, {1, 3, 5, 6}, {1, 5, 6, 7}, {2, 5, 6, 7},
    {2, 4, 5, 6}, {3, 4, 5, 6}]

/-- Brückner's sphere, as a simplicial complex. -/
def sphere : AbstractSimplicialComplex (Fin 8) where
  toPreAbstractSimplicialComplex := ofFacets facet
  singleton_mem v := by
    have h : ∀ v : Fin 8, ∃ i, v ∈ facet i := by decide +kernel
    obtain ⟨i, hi⟩ := h v
    exact mem_ofFacets_iff.mpr ⟨singleton_nonempty v, i, singleton_subset_iff.mpr hi⟩

theorem mem_sphere_iff {σ : Finset (Fin 8)} : σ ∈ sphere ↔ σ.Nonempty ∧ ∃ i, σ ⊆ facet i :=
  mem_ofFacets_iff

/-- Any two vertices of Brückner's sphere are joined by an edge. -/
theorem pair_mem_sphere (v w : Fin 8) : {v, w} ∈ sphere := by
  have h : ∀ v w : Fin 8, ∃ i, {v, w} ⊆ facet i := by decide +kernel
  exact mem_sphere_iff.mpr ⟨insert_nonempty v {w}, h v w⟩

/-! ### The complex is a sphere -/

theorem isShellingOrder_facet : IsShellingOrder 3 facet := by
  have hcard : ∀ j, (facet j).card = 3 + 1 := by decide +kernel
  have h : ∀ j i : Fin 20, i < j → ∃ k : Fin 20, ∃ x : Fin 8, k < j ∧ x ∈ facet j ∧
      facet i ∩ facet j ⊆ facet k ∩ facet j ∧ facet k ∩ facet j = facet j \ {x} := by
    decide +kernel
  refine (isShellingOrder_def 3 facet).mpr ⟨hcard, fun i j hij => ?_⟩
  obtain ⟨k, x, h1, h2, h3, h4⟩ := h j i hij
  refine ⟨k, x, h1, h2, ?_, ?_⟩
  · rw [← coe_inter, ← coe_inter]
    exact coe_subset.mpr h3
  · rw [← coe_inter, h4, coe_sdiff, coe_singleton]

/-- **Brückner's complex is a triangulation of the 3-sphere.** -/
theorem nonempty_homeomorph_sphere :
    Nonempty (sphere.Realization ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  open AbstractSimplicialComplex in
  refine IsShellable.nonempty_homeomorph_sphere_of_isClosedWeakPseudomanifold (d := 3)
    (by norm_num) ?_ ?_
  · refine (AbstractSimplicialComplex.isShellable_def _ _).mpr ?_
    exact (PreAbstractSimplicialComplex.isShellable_def _ _).mpr
      ⟨20, facet, isShellingOrder_facet, rfl⟩
  · exact (AbstractSimplicialComplex.isClosedWeakPseudomanifold_def _ _).mpr
      (isClosedWeakPseudomanifold_ofFacets (by decide +kernel) (by decide +kernel)
        (by decide +kernel))

/-! ### The embedding into `ℝ⁴` -/

/-- The positions of the vertices in `ℝ⁴`. -/
def position : Fin 8 → Fin 4 → ℤ :=
  ![![-1, -1, 1, 0], ![0, 0, 0, 1], ![-1, 0, 1, -1], ![0, -1, 0, 1], ![1, -1, 0, 0],
    ![1, 1, 0, -1], ![0, 0, -1, 0], ![0, 1, 1, 0]]

/-- Affine functionals on `ℝ⁴` that separate the tetrahedra, with the constant term first. -/
def functional : Fin 29 → Fin 5 → ℤ :=
  ![![0, 1, 0, 0, 0], ![-1, 1, -3, -1, -3], ![-1, 2, 1, 0, 2], ![0, 1, -1, 1, 0],
    ![0, 1, -1, 0, 0], ![0, 2, -1, 1, -1], ![-1, 1, 0, 2, 1], ![-1, 1, 0, 2, 0], ![1, 1, 2, 1, 1],
    ![0, 0, 0, 0, 1], ![1, 3, 0, 1, -1], ![-1, 2, 2, -1, 3], ![0, 0, 0, 1, 0], ![1, 0, 1, -2, -1],
    ![0, 1, -1, 0, -1], ![-1, 2, -1, 2, 0], ![0, 1, 0, 1, 0], ![0, 1, 1, 0, 2],
    ![0, -1, -1, -2, -1], ![0, 1, 0, 0, -1], ![-1, 2, 0, 1, 1], ![-1, -3, 1, -1, 1],
    ![-2, 3, 1, 1, 2], ![1, -3, 2, -3, 1], ![-1, 2, -1, 2, -1], ![-1, 0, -1, -1, -2],
    ![0, -1, -1, -2, -2], ![-1, 0, -2, -1, -1], ![-1, -2, 0, -1, 1]]

theorem isWeaklySeparated : IsWeaklySeparated position facet functional where
  separates := by decide +kernel
  independent := by decide +kernel

/-- **Brückner's sphere embeds linearly into `ℝ⁴`** (J. Mihalisin and G. Williams, *Nonconvex
embeddings of the exceptional simplicial 3-spheres with 8 vertices*, J. Combin. Theory Ser. A 98
(2002), 74-86). The map to `ℝ⁴` that is affine on every simplex and sends the vertex `v` to
`position v` is an embedding of the realization of Brückner's sphere. -/
theorem isClosedEmbedding_realizationMap :
    Topology.IsClosedEmbedding (realizationMap position sphere) :=
  isWeaklySeparated.isEmbedding_realizationMap rfl

/-! ### The complex is not polytopal -/

section NotPolytopal

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- An affine dependence of the points `p v`, supported on the set `S`. -/
structure IsDependence (p : Fin 8 → E) (S : Finset (Fin 8)) (r : Fin 8 → ℝ) : Prop where
  supp : ∀ v, v ∉ S → r v = 0
  sum_eq : ∑ v, r v = 0
  sum_smul_eq : ∑ v, r v • p v = 0

/-- An affine functional that vanishes at the points of `S` and is positive at the other
points. -/
def IsSupporting (p : Fin 8 → E) (S : Finset (Fin 8)) (L : E →ₗ[ℝ] ℝ) (b : ℝ) : Prop :=
  (∀ v ∈ S, L (p v) + b = 0) ∧ ∀ v ∉ S, 0 < L (p v) + b

theorem IsDependence.sum_mul {p : Fin 8 → E} {S : Finset (Fin 8)} {r : Fin 8 → ℝ}
    (hr : IsDependence p S r) (L : E →ₗ[ℝ] ℝ) (b : ℝ) : ∑ v, r v * (L (p v) + b) = 0 := by
  have h := congrArg L hr.sum_smul_eq
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h
  simp only [mul_add, Finset.sum_add_distrib, h, ← Finset.sum_mul, hr.sum_eq, zero_mul, add_zero]

theorem sum_eq_sum_coe {M : Type*} [AddCommMonoid M] {S : Finset (Fin 8)} (f : Fin 8 → M)
    (hf : ∀ x, x ∉ S → f x = 0) : ∑ x, f x = ∑ x : S, f x := by
  rw [Finset.sum_coe_sort S f]
  exact (Finset.sum_subset (Finset.subset_univ S) fun x _ hx => hf x hx).symm

/-- Six points of a space of dimension at most four are affinely dependent. -/
theorem exists_isDependence [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E ≤ 4)
    (p : Fin 8 → E) {S : Finset (Fin 8)} (hS : S.card = 6) :
    ∃ r, IsDependence p S r ∧ r ≠ 0 := by
  let G : S → E × ℝ := fun v => (p v, 1)
  have hnot : ¬ LinearIndependent ℝ G := by
    intro hli
    have h := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_prod, Module.finrank_self, hS] at h
    omega
  obtain ⟨g, hg, v, hv⟩ := Fintype.not_linearIndependent_iff.mp hnot
  let r : Fin 8 → ℝ := fun x => if h : x ∈ S then g ⟨x, h⟩ else 0
  have hrg : ∀ x : S, r x = g x := fun x => dite_eq_left x.2
  have hr0 : ∀ x, x ∉ S → r x = 0 := fun x hx => dite_eq_right hx
  refine ⟨r, ⟨hr0, ?_, ?_⟩, fun h => hv ?_⟩
  · rw [sum_eq_sum_coe r hr0]
    have h2 := congrArg Prod.snd hg
    simpa [G, hrg, Prod.snd_sum] using h2
  · rw [sum_eq_sum_coe (fun x => r x • p x) fun x hx => by rw [hr0 x hx, zero_smul]]
    have h1 := congrArg Prod.fst hg
    simpa [G, hrg, Prod.fst_sum] using h1
  · rw [← hrg v, h, Pi.zero_apply]

theorem IsDependence.smul {p : Fin 8 → E} {S : Finset (Fin 8)} {r : Fin 8 → ℝ}
    (hr : IsDependence p S r) (c : ℝ) : IsDependence p S (c • r) where
  supp v hv := by rw [Pi.smul_apply, hr.supp v hv, smul_zero]
  sum_eq := by simp only [Pi.smul_apply, ← Finset.smul_sum, hr.sum_eq, smul_zero]
  sum_smul_eq := by
    simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, hr.sum_smul_eq, smul_zero]

/-- The coefficients of a dependence at the two points of its support off a supporting
functional have opposite signs. -/
theorem opposite {a b s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : a * s + b * t = 0) :
    (0 < a → b < 0) ∧ (a < 0 → 0 < b) ∧ (a = 0 → b = 0) := by
  refine ⟨fun ha => ?_, fun ha => ?_, fun ha => ?_⟩
  · nlinarith [mul_pos ha hs]
  · nlinarith [mul_neg_of_neg_of_pos ha hs]
  · rw [ha, zero_mul, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right ht.ne'

/-- **Brückner's sphere is not polytopal** (B. Grünbaum and V. P. Sreedharan). No placement of
the eight vertices in a real vector space of dimension at most four admits, for every tetrahedron,
an affine functional that vanishes on its vertices and is positive on the other four. -/
theorem not_strictly_supported [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E ≤ 4)
    (p : Fin 8 → E) : ¬ ∀ i, ∃ (L : E →ₗ[ℝ] ℝ) (b : ℝ), IsSupporting p (facet i) L b := by
  intro h
  -- a supporting functional whose tetrahedron contains the support of `r` up to `u` and `v`
  have key : ∀ i, ∃ t : Fin 8 → ℝ, (∀ v ∉ facet i, 0 < t v) ∧
      ∀ S r, IsDependence p S r → ∀ u v, u ≠ v → u ∉ facet i → v ∉ facet i →
        (∀ w ∈ S, w ∉ facet i → w = u ∨ w = v) → r u * t u + r v * t v = 0 := by
    intro i
    obtain ⟨L, b, h0, hpos⟩ := h i
    refine ⟨fun v => L (p v) + b, hpos, fun S r hr u v huv _ _ hS => ?_⟩
    have h1 := hr.sum_mul L b
    have h2 : ∑ w, r w * (L (p w) + b) = ∑ w ∈ {u, v}, r w * (L (p w) + b) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_).symm
      by_cases hwi : w ∈ facet i
      · rw [h0 w hwi, mul_zero]
      · by_cases hwS : w ∈ S
        · exact absurd (by simpa using hS w hwS hwi) hw
        · rw [hr.supp w hwS, zero_mul]
    rwa [h2, Finset.sum_pair huv] at h1
  have opp : ∀ i S r, IsDependence p S r → ∀ u v, (u ≠ v ∧ u ∉ facet i ∧ v ∉ facet i ∧
      ∀ w ∈ S, w ∉ facet i → w = u ∨ w = v) →
      (0 < r u → r v < 0) ∧ (r u < 0 → 0 < r v) ∧ (r u = 0 → r v = 0) := by
    intro i S r hr u v ⟨h1, h2, h3, h4⟩
    obtain ⟨t, ht, heq⟩ := key i
    exact opposite (ht u h2) (ht v h3) (heq S r hr u v h1 h2 h3 h4)
  -- a dependence can be normalized at a vertex where it does not vanish
  have norm : ∀ (S : Finset (Fin 8)), S.card = 6 → ∀ v,
      (∀ r, IsDependence p S r → r v = 0 → r = 0) → ∃ r, IsDependence p S r ∧ r v = 1 := by
    intro S hS v hv
    obtain ⟨r, hr, hr0⟩ := exists_isDependence hE p hS
    have hrv : r v ≠ 0 := fun h => hr0 (hv r hr h)
    exact ⟨(r v)⁻¹ • r, hr.smul _, by rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hrv]⟩
  -- the signs of a dependence of `0, 1, 2, 3, 5, 6`
  obtain ⟨r, hr, hr5⟩ := norm {0, 1, 2, 3, 5, 6} (by decide) 5 fun r hr h5 => by
    have h6 := (opp 0 _ r hr 5 6 (by decide)).2.2 h5
    have h3 := (opp 1 _ r hr 5 3 (by decide)).2.2 h5
    have h2 := (opp 2 _ r hr 5 2 (by decide)).2.2 h5
    have h0 := (opp 15 _ r hr 2 0 (by decide)).2.2 h2
    have h4 := hr.supp 4 (by decide)
    have h7 := hr.supp 7 (by decide)
    have h1 := hr.sum_eq
    simp only [Fin.sum_univ_eight, h0, h2, h3, h4, h5, h6, h7, zero_add, add_zero] at h1
    funext v
    fin_cases v <;> assumption
  have r5 : 0 < r 5 := hr5 ▸ one_pos
  have r6 := (opp 0 _ r hr 5 6 (by decide)).1 r5
  have r3 := (opp 1 _ r hr 5 3 (by decide)).1 r5
  have r0 := (opp 15 _ r hr 2 0 (by decide)).2.1 ((opp 2 _ r hr 5 2 (by decide)).1 r5)
  -- the signs of a dependence of `1, 2, 3, 4, 5, 6`
  obtain ⟨q, hq, hq2⟩ := norm {1, 2, 3, 4, 5, 6} (by decide) 2 fun q hq h2 => by
    have h6 := (opp 14 _ q hq 2 6 (by decide)).2.2 h2
    have h1 := (opp 19 _ q hq 2 1 (by decide)).2.2 h2
    have h3 := (opp 18 _ q hq 1 3 (by decide)).2.2 h1
    have h4 := (opp 15 _ q hq 2 4 (by decide)).2.2 h2
    have h0 := hq.supp 0 (by decide)
    have h7 := hq.supp 7 (by decide)
    have h5 := hq.sum_eq
    simp only [Fin.sum_univ_eight, h0, h1, h2, h3, h4, h6, h7, zero_add, add_zero] at h5
    funext v
    fin_cases v <;> assumption
  have q2 : 0 < q 2 := hq2 ▸ one_pos
  have q6 := (opp 14 _ q hq 2 6 (by decide)).1 q2
  have q3 := (opp 18 _ q hq 1 3 (by decide)).2.1 ((opp 19 _ q hq 2 1 (by decide)).1 q2)
  have q0 := hq.supp 0 (by decide)
  -- the combination without the vertex `3` is a dependence of `0, 1, 2, 4, 5, 6`
  have ht : IsDependence p {0, 1, 2, 4, 5, 6} (q 3 • r + (-r 3) • q) := by
    have h1 := hr.smul (q 3)
    have h2 := hq.smul (-r 3)
    refine ⟨fun v hv => ?_, ?_, ?_⟩
    · have hv' : v = 3 ∨ v = 7 := by revert v; decide
      rcases hv' with rfl | rfl
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · rw [Pi.add_apply, h1.supp 7 (by decide), h2.supp 7 (by decide), add_zero]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, h1.sum_eq, h2.sum_eq, add_zero]
    · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, h1.sum_smul_eq, h2.sum_smul_eq,
        add_zero]
  have t0 : 0 < (q 3 • r + (-r 3) • q) 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, q0, mul_zero, add_zero]
    exact mul_pos q3 r0
  have t6 := (opp 5 _ _ ht 1 6 (by decide)).2.1 ((opp 18 _ _ ht 0 1 (by decide)).1 t0)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at t6
  nlinarith [mul_neg_of_pos_of_neg q3 r6, mul_pos_of_neg_of_neg r3 q6]

end NotPolytopal

end TopComb.Bruckner
