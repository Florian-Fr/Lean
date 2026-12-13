module

public import TopComb.Simplicial.Garland
public import Mathlib.Combinatorics.SimpleGraph.Maps

@[expose] public section

/-!
# A criterion for the spectral gap

If the adjacency form `fᵀ A f = ∑_{u ~ v} f u f v` of a finite graph splits as `Q_r + Q_e`, where
`Q_r` is nonpositive on a hyperplane `{h | ∑ y · h = 0}` (for instance the form of an expected
adjacency matrix with at most one positive eigenvalue, `y` its eigenvector) and
`Q_e h ≤ θ ∑_v deg v · h v²` with `θ < 1`, then the spectral gap is at least `1 - θ`
(`Spectral.hasGap_of_split`).

The proof restricts to the plane spanned by the constant function `1` and a function `f` with
`∑ deg · f = 0`: the constant function is an eigenvector of the normalized adjacency operator with
eigenvalue `1`, so the plane contains a nonzero `h = a + b f` with `∑ y · h = 0`, on which the
adjacency form is at most `θ ∑ deg · h²`; expanding gives `fᵀ A f ≤ θ ∑ deg · f²`.
-/

noncomputable section

open Finset

namespace TopComb.Spectral

variable {W : Type*} [Fintype W] (G : SimpleGraph W)

open Classical in
/-- The adjacency form `fᵀ A f = ∑_{u ~ v} f u f v`, over ordered adjacent pairs. -/
def adjForm (f : W → ℝ) : ℝ := ∑ u, ∑ v, if G.Adj u v then f u * f v else 0

open Classical in
theorem sum_adj_left (f : W → ℝ) :
    ∑ u, ∑ v, (if G.Adj u v then f u else 0) = ∑ u, deg G u * f u := by
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [deg, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

open Classical in
theorem sum_adj_right (f : W → ℝ) :
    ∑ u, ∑ v, (if G.Adj u v then f v else 0) = ∑ u, deg G u * f u := by
  rw [Finset.sum_comm, ← sum_adj_left]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h : G.Adj u v
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]

/-- `∑_{uv ∈ E} (f u - f v)² = ∑ deg · f² - fᵀ A f`. -/
theorem energy_eq (f : W → ℝ) : energy G f = degNormSq G f - adjForm G f := by
  classical
  have h1 := sum_adj_left G (fun u => f u ^ 2)
  have h2 := sum_adj_right G (fun u => f u ^ 2)
  rw [energy, degNormSq, adjForm]
  have : ∀ u v, (if G.Adj u v then (f u - f v) ^ 2 else 0) =
      (if G.Adj u v then f u ^ 2 else 0) + (if G.Adj u v then f v ^ 2 else 0) -
        2 * (if G.Adj u v then f u * f v else 0) := by
    intro u v; split_ifs <;> ring
  simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1, h2]
  ring

/-- If all degrees vanish, the adjacency form vanishes. -/
theorem adjForm_eq_zero_of_deg (hD : ∑ v, deg G v = 0) (f : W → ℝ) : adjForm G f = 0 := by
  classical
  have hdeg : ∀ v, deg G v = 0 := fun v =>
    (Finset.sum_eq_zero_iff_of_nonneg fun v _ => deg_nonneg G v).1 hD v (Finset.mem_univ v)
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  rw [ite_eq_right]
  intro huv
  have := hdeg u
  rw [deg] at this
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => by
    split_ifs <;> norm_num).1 this v (Finset.mem_univ v)
  rw [ite_eq_left huv] at h0
  norm_num at h0

/-- **Spectral gap criterion.** If the adjacency form splits as `Q_r + Q_e`, with `Q_r ≤ 0` on
the hyperplane `∑ y · h = 0` and `Q_e h ≤ θ ∑ deg · h²` for every `h`, where `θ < 1`, then the
graph has spectral gap at least `1 - θ`. -/
theorem hasGap_of_split {θ : ℝ} (hθ : θ < 1) (y : W → ℝ) (Qr Qe : (W → ℝ) → ℝ)
    (hsplit : ∀ h, adjForm G h = Qr h + Qe h)
    (hr : ∀ h, ∑ v, y v * h v = 0 → Qr h ≤ 0)
    (he : ∀ h, Qe h ≤ θ * degNormSq G h) :
    HasGap G (1 - θ) := by
  classical
  intro f hf
  rw [energy_eq]
  suffices adjForm G f ≤ θ * degNormSq G f by linarith
  have hbound : ∀ h, ∑ v, y v * h v = 0 → adjForm G h ≤ θ * degNormSq G h := fun h hh => by
    rw [hsplit]; linarith [hr h hh, he h]
  set D := ∑ v, deg G v with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun v _ => deg_nonneg G v
  have hns0 : 0 ≤ degNormSq G f := degNormSq_nonneg G f
  -- the constant function
  have hconst : ∀ a : ℝ, adjForm G (fun _ => a) = a ^ 2 * D ∧
      degNormSq G (fun _ => a) = a ^ 2 * D := by
    intro a
    constructor
    · have := sum_adj_left G (fun _ => a ^ 2)
      rw [adjForm, hD, Finset.mul_sum]
      rw [← Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        (show (if G.Adj u v then a ^ 2 else 0) = if G.Adj u v then a * a else 0 by ring_nf)]
      rw [this]
      exact Finset.sum_congr rfl fun u _ => by ring
    · rw [degNormSq, hD, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
  by_cases hy : ∑ v, y v = 0
  · -- the constant function lies on the hyperplane, so `D = 0`
    have h1 := hbound (fun _ => 1) (by simp [hy])
    rw [(hconst 1).1, (hconst 1).2] at h1
    have hDz : D = 0 := by nlinarith
    have hdeg : ∀ v, deg G v = 0 := fun v =>
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ => deg_nonneg G v).1 hDz v (Finset.mem_univ v)
    rw [adjForm_eq_zero_of_deg G hDz, degNormSq]
    simp [hdeg]
  · set a := ∑ v, y v * f v
    set b := -∑ v, y v
    have hb : b ≠ 0 := neg_ne_zero.2 hy
    let h : W → ℝ := fun v => a + b * f v
    have hh : ∑ v, y v * h v = 0 := by
      simp only [h, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [show ∑ v, y v * (b * f v) = b * a by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring]
      simp only [b]; ring
    have hadj : adjForm G h = a ^ 2 * D + b ^ 2 * adjForm G f := by
      have e : ∀ u v, (if G.Adj u v then h u * h v else 0) =
          (if G.Adj u v then a * a else 0) + a * b * (if G.Adj u v then f v else 0) +
            a * b * (if G.Adj u v then f u else 0) +
              b ^ 2 * (if G.Adj u v then f u * f v else 0) := by
        intro u v; simp only [h]; split_ifs <;> ring
      rw [adjForm]
      simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [sum_adj_right G f, sum_adj_left G f, hf, sum_adj_left G (fun _ => a * a),
        ← Finset.sum_mul, adjForm]
      ring
    have hns : degNormSq G h = a ^ 2 * D + b ^ 2 * degNormSq G f := by
      rw [degNormSq, degNormSq, hD]
      have e : ∀ v, deg G v * h v ^ 2 =
          a ^ 2 * deg G v + 2 * a * b * (deg G v * f v) + b ^ 2 * (deg G v * f v ^ 2) := by
        intro v; simp only [h]; ring
      simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hf]
      ring
    have := hbound h hh
    rw [hadj, hns] at this
    have hb2 : 0 < b ^ 2 := by positivity
    nlinarith [sq_nonneg a, mul_nonneg (sq_nonneg a) hD0]

/-! ### Isomorphisms and isolated vertices -/

section Transfer

variable {W' : Type*} [Fintype W']

open Classical in
/-- The spectral gap is invariant under relabelling the vertices. -/
theorem hasGap_of_comap_equiv (e : W' ≃ W) {μ : ℝ} (h : HasGap (G.comap e.toEmbedding) μ) :
    HasGap G μ := by
  classical
  have hdeg : ∀ i, deg (G.comap e.toEmbedding) i = deg G (e i) := fun i => by
    simp only [deg, SimpleGraph.comap_adj, Equiv.coe_toEmbedding]
    exact Fintype.sum_equiv e _ _ fun j => rfl
  intro f hf
  have h1 : ∀ g : W → ℝ, ∑ i, g (e i) = ∑ v, g v := fun g => Fintype.sum_equiv e _ _ fun _ => rfl
  have key := h (f ∘ e) (by simpa only [Function.comp_apply, hdeg, h1 (fun v => deg G v * f v)]
    using hf)
  have hn : degNormSq (G.comap e.toEmbedding) (f ∘ e) = degNormSq G f := by
    simp only [degNormSq, hdeg, Function.comp_apply]
    exact h1 (fun v => deg G v * f v ^ 2)
  have hen : energy (G.comap e.toEmbedding) (f ∘ e) = energy G f := by
    simp only [energy, SimpleGraph.comap_adj, Equiv.coe_toEmbedding, Function.comp_apply]
    congr 1
    rw [← h1 (fun u => ∑ v, if G.Adj u v then (f u - f v) ^ 2 else 0)]
    exact Finset.sum_congr rfl fun i _ => h1 (fun v => if G.Adj (e i) v then (f (e i) - f v) ^ 2
      else 0)
  rwa [hn, hen] at key

/-- **Isolated vertices.** If every edge of `G` lies inside a set `S`, a spectral gap of the
subgraph induced on `S` is one of `G`: the vertices outside `S` are isolated and do not contribute
to the Rayleigh quotients. -/
theorem hasGap_of_induce (S : Finset W) (hS : ∀ u v, G.Adj u v → u ∈ S) {μ : ℝ}
    (h : HasGap (G.induce (S : Set W)) μ) : HasGap G μ := by
  classical
  have hsum : ∀ g : W → ℝ, (∀ v ∉ S, g v = 0) → ∑ v, g v = ∑ s : (S : Set W), g s := by
    intro g hg
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun v _ hv => hg v hv)]
    exact (Finset.sum_coe_sort S g).symm
  have hdeg0 : ∀ v ∉ S, deg G v = 0 := fun v hv =>
    Finset.sum_eq_zero fun u _ => by rw [ite_eq_right_iff]; exact fun h => absurd (hS v u h) hv
  have hdeg : ∀ s : (S : Set W), deg (G.induce (S : Set W)) s = deg G s := fun s => by
    simp only [deg, SimpleGraph.comap_adj, Function.Embedding.subtype_apply]
    refine (hsum (fun u => if G.Adj s u then 1 else 0) fun u hu => ?_).symm
    rw [ite_eq_right_iff]; exact fun h => absurd (hS u s h.symm) hu
  intro f hf
  have key := h (fun s => f s) (by
    rw [← hf]
    simp only [hdeg]
    exact (hsum (fun v => deg G v * f v) fun v hv => by rw [hdeg0 v hv, zero_mul]).symm)
  have hn : degNormSq (G.induce (S : Set W)) (fun s => f s) = degNormSq G f := by
    simp only [degNormSq, hdeg]
    exact (hsum (fun v => deg G v * f v ^ 2) fun v hv => by rw [hdeg0 v hv, zero_mul]).symm
  have hen : energy (G.induce (S : Set W)) (fun s => f s) = energy G f := by
    simp only [energy, SimpleGraph.comap_adj, Function.Embedding.subtype_apply]
    congr 1
    rw [hsum (fun u => ∑ v, if G.Adj u v then (f u - f v) ^ 2 else 0) fun u hu =>
      Finset.sum_eq_zero fun v _ => by
        rw [ite_eq_right_iff]; exact fun h => absurd (hS u v h) hu]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine (hsum (fun v => if G.Adj s v then (f s - f v) ^ 2 else 0) fun v hv => ?_).symm
    rw [ite_eq_right_iff]; exact fun h => absurd (hS v s h.symm) hv
  rwa [hn, hen] at key

/-- **Relabelling along an embedding.** A spectral gap of `H` is one of its image `H.map f` under
an embedding `f`: the vertices outside the range of `f` are isolated. -/
theorem hasGap_map {H : SimpleGraph W'} (f : W' ↪ W) {μ : ℝ} (h : HasGap H μ) :
    HasGap (H.map f) μ := by
  classical
  let S : Finset W := univ.map f
  refine hasGap_of_induce _ S (fun u v huv => ?_) ?_
  · rw [SimpleGraph.map_adj] at huv
    obtain ⟨a, b, _, rfl, rfl⟩ := huv
    exact mem_map_of_mem _ (mem_univ a)
  · have hmem : ∀ a, f a ∈ (S : Set W) := fun a => by simp [S]
    let e : W' ≃ (S : Set W) :=
      { toFun := fun a => ⟨f a, hmem a⟩
        invFun := fun x => (Finset.mem_map.1 (Finset.mem_coe.1 x.2)).choose
        left_inv := fun a => f.injective (Finset.mem_map.1 (Finset.mem_coe.1 (hmem a))).choose_spec.2
        right_inv := fun x => Subtype.ext (Finset.mem_map.1 (Finset.mem_coe.1 x.2)).choose_spec.2 }
    refine hasGap_of_comap_equiv _ e ?_
    have : ((H.map f).induce (S : Set W)).comap e.toEmbedding = H := by
      ext a b
      simp only [SimpleGraph.comap_adj, Equiv.coe_toEmbedding, Function.Embedding.subtype_apply]
      rw [SimpleGraph.map_adj]
      constructor
      · rintro ⟨a', b', h, ha, hb⟩
        have ha' : a' = a := f.injective ha
        have hb' : b' = b := f.injective hb
        subst ha' hb'; exact h
      · exact fun h => ⟨a, b, h, rfl, rfl⟩
    rwa [this]

end Transfer

end TopComb.Spectral
