module

public import TopComb.Index.Spaces

@[expose] public section

/-!
# Hom complexes from complete graphs

For finite graphs `H` and `G`, the Hom complex `Hom(H, G)` (Babson–Kozlov) is the polyhedral
complex whose cells are the products `∏_{v ∈ V(H)} Δ^{η(v)}` over the multihomomorphisms
`η : V(H) → 2^{V(G)} ∖ {∅}`, those with `η(a) × η(b) ⊆ E(G)` for every edge `ab` of `H`. Its
realization is the subspace `HomComplex.homSet H G` of `∏_{v ∈ V(H)} Δ^{V(G)}`: the tuples
`(x_v)` of probability vectors on `V(G)` with `supp x_a × supp x_b ⊆ E(G)` for every edge `ab`.

`HomComplex.HomK m G` is `Hom(K_{m+2}, G)` with the free involution that exchanges the vertices
`0` and `1` of `K_{m+2}` (`HomK.neg_one_smul_ne`); a graph homomorphism `G → G'` pushes the
probability vectors forward (`HomK.mapEquivariant`).

* `HomK.indexLE_complete`: for `n = m + d + 2` colours,
  `x ↦ ∑_c (x₀(c) - x₁(c)) (c, c², …, c^{d+1})` is an odd map `Hom(K_{m+2}, K_n) → ℝ^{d+1} ∖ 0`:
  `x₀ - x₁` sums to zero and vanishes on a colour of each of the other `m` vertices, so it has at
  most `d + 2` nonzero coordinates, and the moment map does not vanish on it
  (`Z2.momentMap_ne_zero`).
* `HomK.coindexGE_complete`: an odd map `S^d → Hom(K_{m+2}, K_n)`: the other `m` vertices sit on
  `m` fixed colours, and `x₀`, `x₁` are the normalized positive and negative parts of
  `(z₀, …, z_d, -∑ zᵢ)` on the remaining `d + 2` colours.
* `HomK.ind_complete`, `coind_complete`, `ht_complete`: `ind = coind = ht = n - m - 2` for
  `Hom(K_{m+2}, K_n)`, `n ≥ m + 2`.
* `HomK.le_of_heightGE_of_colorable`, `HomK.le_chromaticNumber_of_heightGE`: **Babson–Kozlov's
  bound for complete graphs**: `w₁^k(Hom(K_{m+2}, G)) ≠ 0` gives `χ(G) ≥ k + m + 2`; also through
  the index (`HomK.indexLE_of_colorable`) and the coindex (`HomK.le_chromaticNumber_of_coindexGE`).

## References

* E. Babson, D. N. Kozlov, *Complexes of graph homomorphisms*, Israel J. Math. 152 (2006),
  285–312, arXiv:math/0310056: Definition 1.2 (the Hom complex), the paragraph before Theorem 1.7
  (the involution of `K_m`), Theorem 1.7 (the bound), Proposition 4.5 (the homotopy type of
  `Hom(K_m, K_n)`, of dimension `n - m` by its proof).
* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Definition 9.23, p. 140 (the
  Hom complex in a product of simplices), Proposition 18.12, p. 318 (the action is free),
  Theorem 19.10, p. 331 (the homotopy type of `Hom(K_m, K_n)`), Theorem 19.12, p. 334 (the bound).
-/

noncomputable section

open Finset

namespace TopComb.HomComplex

open Examples

/-! ### The Hom complex -/

section Hom

variable {V W : Type} [Fintype W]

/-- The realization of the Hom complex `Hom(H, G)` inside `∏_{v ∈ V(H)} Δ^{V(G)}`: tuples of
probability vectors on `V(G)` whose supports at the ends of every edge of `H` are completely
joined in `G`. -/
def homSet (H : SimpleGraph V) (G : SimpleGraph W) : Set (V → W → ℝ) :=
  {x | (∀ v w, 0 ≤ x v w) ∧ (∀ v, ∑ w, x v w = 1) ∧
    ∀ a b, H.Adj a b → ∀ u w, x a u ≠ 0 → x b w ≠ 0 → G.Adj u w}

/-- A multihomomorphism stays one after a relabelling of `H` by a graph automorphism. -/
theorem comp_mem_homSet {H : SimpleGraph V} {G : SimpleGraph W} (σ : H ≃g H) {x : V → W → ℝ}
    (hx : x ∈ homSet H G) : (fun v => x (σ v)) ∈ homSet H G :=
  ⟨fun _ w => hx.1 _ w, fun _ => hx.2.1 _, fun _ _ hab u w hu hw =>
    hx.2.2 _ _ (σ.map_adj_iff.mpr hab) u w hu hw⟩

end Hom

/-! ### `Hom(K_{m+2}, G)` with its involution -/

variable {W W' : Type} [Fintype W] [Fintype W'] [DecidableEq W']

/-- `Hom(K_{m+2}, G)`; the action of `-1` exchanges the vertices `0` and `1` of `K_{m+2}`. -/
def HomK (m : ℕ) (G : SimpleGraph W) : Type :=
  homSet (⊤ : SimpleGraph (Fin (m + 2))) G

namespace HomK

variable {m : ℕ} {G : SimpleGraph W} {G' : SimpleGraph W'}

instance : TopologicalSpace (HomK m G) :=
  inferInstanceAs (TopologicalSpace (homSet (⊤ : SimpleGraph (Fin (m + 2))) G))

instance : T2Space (HomK m G) := inferInstanceAs (T2Space (homSet (⊤ : SimpleGraph _) G))

/-- The probability vectors of a point of `Hom(K_{m+2}, G)`. -/
def pt (x : HomK m G) : Fin (m + 2) → W → ℝ :=
  (x : homSet (⊤ : SimpleGraph (Fin (m + 2))) G).val

/-- The point of `Hom(K_{m+2}, G)` with given probability vectors. -/
def mk (x : Fin (m + 2) → W → ℝ) (hx : x ∈ homSet ⊤ G) : HomK m G :=
  (⟨x, hx⟩ : homSet (⊤ : SimpleGraph (Fin (m + 2))) G)

@[simp] theorem pt_mk (x : Fin (m + 2) → W → ℝ) (hx : x ∈ homSet ⊤ G) : (mk x hx).pt = x := rfl

theorem pt_mem (x : HomK m G) : x.pt ∈ homSet ⊤ G :=
  (x : homSet (⊤ : SimpleGraph (Fin (m + 2))) G).property

theorem ext {x y : HomK m G} (h : x.pt = y.pt) : x = y :=
  Subtype.ext (p := (· ∈ homSet (⊤ : SimpleGraph (Fin (m + 2))) G)) h

theorem continuous_pt : Continuous (pt (m := m) (G := G)) :=
  continuous_subtype_val (p := (· ∈ homSet (⊤ : SimpleGraph (Fin (m + 2))) G))

theorem continuous_of_continuous_pt {X : Type*} [TopologicalSpace X] {f : X → HomK m G}
    (hf : Continuous fun z => (f z).pt) : Continuous f :=
  hf.subtype_mk (p := (· ∈ homSet (⊤ : SimpleGraph (Fin (m + 2))) G)) _ |>.congr fun _ => rfl

theorem pt_nonneg (x : HomK m G) (i : Fin (m + 2)) (w : W) : 0 ≤ x.pt i w := x.pt_mem.1 i w

theorem sum_pt (x : HomK m G) (i : Fin (m + 2)) : ∑ w, x.pt i w = 1 := x.pt_mem.2.1 i

theorem adj (x : HomK m G) {i j : Fin (m + 2)} (hij : i ≠ j) {u w : W} (hu : x.pt i u ≠ 0)
    (hw : x.pt j w ≠ 0) : G.Adj u w :=
  x.pt_mem.2.2 i j hij u w hu hw

theorem exists_pt_ne_zero (x : HomK m G) (i : Fin (m + 2)) : ∃ w, x.pt i w ≠ 0 := by
  by_contra! h
  have := x.sum_pt i
  simp [h] at this

/-- The vectors of two different vertices have disjoint supports. -/
theorem pt_eq_zero_of_ne_zero (x : HomK m G) {i j : Fin (m + 2)} (hij : i ≠ j) {u : W}
    (hu : x.pt i u ≠ 0) : x.pt j u = 0 := by
  by_contra h
  exact G.loopless.irrefl u (x.adj hij hu h)

/-- The exchange of the vertices `0` and `1` of `K_{m+2}`. -/
def swap01 (m : ℕ) : (⊤ : SimpleGraph (Fin (m + 2))) ≃g (⊤ : SimpleGraph (Fin (m + 2))) :=
  ⟨Equiv.swap 0 1, by simp⟩

theorem swap01_apply (i : Fin (m + 2)) : swap01 m i = Equiv.swap 0 1 i := rfl

/-- The involution of `Hom(K_{m+2}, G)`: exchange the vectors of the vertices `0` and `1`. -/
def flip (x : HomK m G) : HomK m G :=
  mk (fun i => x.pt (swap01 m i)) (comp_mem_homSet (swap01 m) x.pt_mem)

@[simp] theorem pt_flip (x : HomK m G) (i : Fin (m + 2)) :
    (flip x).pt i = x.pt (Equiv.swap 0 1 i) := rfl

theorem flip_involutive : Function.Involutive (flip (m := m) (G := G)) := fun x =>
  ext <| funext fun i => by simp

theorem continuous_flip : Continuous (flip (m := m) (G := G)) :=
  continuous_of_continuous_pt <| continuous_pi fun i =>
    (continuous_apply (Equiv.swap 0 1 i)).comp continuous_pt

instance : MulAction ℤˣ (HomK m G) := Z2.ofInvolution flip flip_involutive

theorem neg_one_smul (x : HomK m G) : (-1 : ℤˣ) • x = flip x :=
  Z2.ofInvolution_neg_one_smul flip_involutive x

@[simp] theorem pt_neg_one_smul (x : HomK m G) (i : Fin (m + 2)) :
    ((-1 : ℤˣ) • x).pt i = x.pt (Equiv.swap 0 1 i) := by
  rw [neg_one_smul, pt_flip]

instance : ContinuousConstSMul ℤˣ (HomK m G) :=
  Z2.continuousConstSMul_ofInvolution flip_involutive continuous_flip

/-- **The involution is free**: the vectors of `0` and `1` have disjoint nonempty supports
(Kozlov, *Combinatorial Algebraic Topology*, Proposition 18.12). -/
theorem flip_ne (x : HomK m G) : flip x ≠ x := by
  intro h
  obtain ⟨u, hu⟩ := x.exists_pt_ne_zero 0
  have h1 : x.pt 1 u = x.pt 0 u := by
    have := congrFun (congrFun (congrArg pt h) 0) u
    simpa using this
  have h0 : x.pt 1 u = 0 := x.pt_eq_zero_of_ne_zero (j := 1) (by simp) hu
  exact hu (h1.symm.trans h0)

/-- **The involution of `Hom(K_{m+2}, G)` is free** (Kozlov, *Combinatorial Algebraic Topology*,
Proposition 18.12; the action of arXiv:math/0310056 before Theorem 1.7). -/
theorem neg_one_smul_ne (x : HomK m G) : (-1 : ℤˣ) • x ≠ x := by
  rw [neg_one_smul]
  exact flip_ne x

instance : IsCancelSMul ℤˣ (HomK m G) :=
  Z2.isCancelSMul_ofInvolution flip_involutive flip_ne

/-! ### Pushforward along graph homomorphisms -/

/-- The pushforward of a probability vector along a map of vertex sets. -/
def push (f : W → W') (y : W → ℝ) (w' : W') : ℝ :=
  ∑ w ∈ univ.filter (fun w => f w = w'), y w

theorem push_mem_homSet (f : G →g G') (x : HomK m G) :
    (fun i => push f (x.pt i)) ∈ homSet ⊤ G' := by
  refine ⟨fun i w' => sum_nonneg fun w _ => x.pt_nonneg i w, fun i => ?_, ?_⟩
  · simp only [push]
    rw [Finset.sum_fiberwise univ f (x.pt i)]
    exact x.sum_pt i
  · intro a b hab u' w' hu hw
    obtain ⟨u, hu1, hu2⟩ := exists_ne_zero_of_sum_ne_zero hu
    obtain ⟨w, hw1, hw2⟩ := exists_ne_zero_of_sum_ne_zero hw
    rw [mem_filter] at hu1 hw1
    rw [← hu1.2, ← hw1.2]
    exact f.map_adj (x.adj hab hu2 hw2)

/-- The map `Hom(K_{m+2}, G) → Hom(K_{m+2}, G')` induced by a graph homomorphism. -/
def map (f : G →g G') (x : HomK m G) : HomK m G' :=
  mk (fun i => push f (x.pt i)) (push_mem_homSet f x)

theorem continuous_map (f : G →g G') : Continuous (map (m := m) f) :=
  continuous_of_continuous_pt <| continuous_pi fun i => continuous_pi fun _ =>
    continuous_finsetSum _ fun w _ =>
      (continuous_apply w).comp ((continuous_apply i).comp continuous_pt)

theorem map_flip (f : G →g G') (x : HomK m G) : map f (flip x) = flip (map f x) := rfl

/-- **Functoriality**: a graph homomorphism `G → G'` gives an equivariant map
`Hom(K_{m+2}, G) → Hom(K_{m+2}, G')`. -/
def mapEquivariant (f : G →g G') : EquivariantMap ℤˣ (HomK m G) (HomK m G') where
  toFun := map f
  continuous_toFun := continuous_map f
  map_smul' g x := by
    rcases Int.units_eq_one_or g with rfl | rfl
    · simp only [one_smul]
    · simp only [neg_one_smul]
      exact map_flip f x

/-! ### Complete graphs -/

/-- `Hom(K_{m+2}, K_n)` is empty unless `m + 2 ≤ n`: the vertices of `K_{m+2}` have pairwise
disjoint nonempty supports. -/
theorem le_card {n : ℕ} (x : HomK m (SimpleGraph.completeGraph (Fin n))) : m + 2 ≤ n := by
  choose c hc using x.exists_pt_ne_zero
  have hinj : Function.Injective c := by
    intro i j hij
    by_contra hne
    exact (x.adj hne (hc i) (hij ▸ hc j)) rfl
  simpa using Fintype.card_le_of_injective c hinj

/-! ### The index of `Hom(K_{m+2}, K_n)` -/

/-- The difference `x₀ - x₁` of the vectors of the vertices `0` and `1`; it changes sign under the
involution. -/
def diff (x : HomK m G) : W → ℝ := fun w => x.pt 0 w - x.pt 1 w

omit [Fintype W'] [DecidableEq W'] in
theorem diff_neg_one_smul (x : HomK m G) : diff ((-1 : ℤˣ) • x) = -diff x := by
  ext w
  simp [diff]

omit [Fintype W'] [DecidableEq W'] in
theorem sum_diff (x : HomK m G) : ∑ w, diff x w = 0 := by
  simp [diff, sum_sub_distrib, sum_pt]

omit [Fintype W'] [DecidableEq W'] in
theorem diff_ne_zero (x : HomK m G) : diff x ≠ 0 := by
  obtain ⟨u, hu⟩ := x.exists_pt_ne_zero 0
  have h1 : x.pt 1 u = 0 := x.pt_eq_zero_of_ne_zero (by simp) hu
  intro h
  have := congrFun h u
  simp only [diff, h1, sub_zero, Pi.zero_apply] at this
  exact hu this

omit [Fintype W'] [DecidableEq W'] in
/-- `x₀ - x₁` vanishes on a colour of each of the other `m` vertices of `K_{m+2}`, so it has at
most `n - m` nonzero coordinates. -/
private theorem card_supp_diff {d : ℕ}
    (x : HomK m (SimpleGraph.completeGraph (Fin (m + d + 2)))) :
    (supp (diff x)).card ≤ d + 2 := by
  choose c hc using x.exists_pt_ne_zero
  let g : Fin m → Fin (m + d + 2) := fun i => c ⟨i + 2, by omega⟩
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have hne' : (⟨i + 2, by omega⟩ : Fin (m + 2)) ≠ ⟨j + 2, by omega⟩ := by
      intro h
      exact hne (Fin.ext (by simpa using h))
    have hj := hc ⟨j + 2, by omega⟩
    simp only [g] at hij
    rw [← hij] at hj
    exact (x.adj hne' (hc _) hj) rfl
  have hsub : supp (diff x) ⊆ univ \ univ.image g := by
    intro w hw
    simp only [mem_sdiff, mem_univ, mem_image, true_and, not_exists]
    rintro i rfl
    have h0 : x.pt 0 (g i) = 0 :=
      x.pt_eq_zero_of_ne_zero (i := ⟨i + 2, by omega⟩) (by simp [Fin.ext_iff]) (hc _)
    have h1 : x.pt 1 (g i) = 0 :=
      x.pt_eq_zero_of_ne_zero (i := ⟨i + 2, by omega⟩) (by simp [Fin.ext_iff]) (hc _)
    exact mem_supp.1 hw (by simp [diff, h0, h1])
  refine (card_le_card hsub).trans ?_
  rw [card_univ_sdiff, card_image_of_injective _ hinj, card_univ, Fintype.card_fin,
    Fintype.card_fin]
  omega

/-- **`ind Hom(K_{m+2}, K_n) ≤ n - m - 2`**, for `n = m + d + 2`: the moment map
`(∑_c (x₀(c) - x₁(c)) cʲ)_{1 ≤ j ≤ d+1}` is an odd map to `ℝ^{d+1} ∖ 0`. Its coordinate `j = 0` is
`∑_c (x₀(c) - x₁(c)) = 0`, and the full moment map does not vanish on the vector `x₀ - x₁`, which
has at most `d + 2` nonzero coordinates. -/
theorem indexLE_complete (m d : ℕ) :
    Z2.IndexLE (HomK m (SimpleGraph.completeGraph (Fin (m + d + 2)))) d := by
  refine Z2.indexLE_of_forall_ne_zero
    (f := fun x j => Z2.momentMap (m + d + 2) (d + 1) (diff x) j.succ) ?_ ?_ ?_
  · refine continuous_pi fun j => ?_
    have : Continuous fun x : HomK m (SimpleGraph.completeGraph (Fin (m + d + 2))) => diff x :=
      continuous_pi fun w =>
        ((continuous_apply w).comp ((continuous_apply 0).comp continuous_pt)).sub
          ((continuous_apply w).comp ((continuous_apply 1).comp continuous_pt))
    exact (continuous_apply _).comp ((Z2.continuous_momentMap _ _).comp this)
  · intro x
    ext j
    simp [diff_neg_one_smul, Z2.momentMap_neg]
  · intro x h
    refine Z2.momentMap_ne_zero (diff_ne_zero x) (card_supp_diff x) (funext fun j => ?_)
    refine Fin.cases ?_ (fun j => congrFun h j) j
    simp [Z2.momentMap, sum_diff]

/-! ### The coindex of `Hom(K_{m+2}, K_n)` -/

section Coindex

variable {d : ℕ}

/-- The linear form `(z₀, …, z_d, -∑ zᵢ)` on `S^d`: its coordinates sum to zero. -/
def lin (z : Sphere d) : Fin (d + 2) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (fun i => z.val i) (-∑ i, z.val i)

theorem continuous_lin : Continuous (lin (d := d)) := by
  refine continuous_pi fun c => ?_
  refine Fin.lastCases ?_ (fun i => ?_) c
  · simp only [lin, Fin.snoc_last]
    fun_prop
  · simp only [lin, Fin.snoc_castSucc]
    fun_prop

theorem lin_neg (z : Sphere d) : lin (-z) = -lin z := by
  ext c
  refine Fin.lastCases ?_ (fun i => ?_) c
  · simp [lin, Fin.snoc_last, sum_neg_distrib]
  · simp [lin, Fin.snoc_castSucc]

theorem sum_lin (z : Sphere d) : ∑ c, lin z c = 0 := by
  simp [lin, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private theorem lin_ne_zero (z : Sphere d) : lin z ≠ 0 := by
  intro h
  refine sphere_coords_ne_zero z (funext fun i => ?_)
  have := congrFun h (Fin.castSucc i)
  simpa [lin, Fin.snoc_castSucc] using this

/-- Some coordinate of `(z₀, …, z_d, -∑ zᵢ)` is positive. -/
theorem exists_lin_pos (z : Sphere d) : ∃ c, 0 < lin z c := by
  by_contra! h
  refine lin_ne_zero z (funext fun c => ?_)
  exact (sum_eq_zero_iff_of_nonpos fun c _ => h c).1 (sum_lin z) c (mem_univ c)

variable (m) in
/-- The positive part of `(z₀, …, z_d, -∑ zᵢ)` on the first `d + 2` of `m + d + 2` colours. -/
private def blk (z : Sphere d) : Fin (m + d + 2) → ℝ :=
  Z2.extendZero (k := d + 1) (N := m + d + 1) fun c => max (lin z c) 0

private theorem continuous_blk : Continuous (blk m (d := d)) :=
  (Z2.continuous_extendZero _ _).comp
    (continuous_pi fun c => ((continuous_apply c).comp continuous_lin).max continuous_const)

private theorem blk_nonneg (z : Sphere d) (w : Fin (m + d + 2)) : 0 ≤ blk m z w := by
  simp only [blk, Z2.extendZero]
  split_ifs
  exacts [le_max_right _ _, le_rfl]

private theorem blk_ne_zero {z : Sphere d} {w : Fin (m + d + 2)} (h : blk m z w ≠ 0) :
    ∃ hw : w.val < d + 2, 0 < lin z ⟨w.val, hw⟩ := by
  simp only [blk, Z2.extendZero] at h
  split_ifs at h with hw
  · exact ⟨hw, by by_contra! h'; exact h (max_eq_right h')⟩
  · exact (h rfl).elim

private theorem sum_blk_pos (z : Sphere d) : 0 < ∑ w, blk m z w := by
  obtain ⟨c, hc⟩ := exists_lin_pos z
  have hw : (⟨c.val, by omega⟩ : Fin (m + d + 2)).val < d + 2 := c.isLt
  refine lt_of_lt_of_le ?_ (single_le_sum (fun w _ => blk_nonneg z w) (mem_univ ⟨c.val, by omega⟩))
  simp only [blk, Z2.extendZero, hw, dite_true]
  exact lt_max_of_lt_left hc

variable (m) in
/-- The point of `Hom(K_{m+2}, K_{m+d+2})` over `z ∈ S^d`: the normalized positive parts of
`±(z₀, …, z_d, -∑ zᵢ)` at the vertices `0` and `1`, and the colour `d + i` at the vertex `i ≥ 2`. -/
private def coindPt (z : Sphere d) (i : Fin (m + 2)) (w : Fin (m + d + 2)) : ℝ :=
  if i = 0 then blk m z w / ∑ w', blk m z w'
  else if i = 1 then blk m (-z) w / ∑ w', blk m (-z) w'
  else if w.val = d + i.val then 1 else 0

/-- Where `coindPt` is nonzero. -/
private theorem coindPt_ne_zero {z : Sphere d} {i : Fin (m + 2)} {w : Fin (m + d + 2)}
    (h : coindPt m z i w ≠ 0) :
    (i = 0 ∧ ∃ hw : w.val < d + 2, 0 < lin z ⟨w.val, hw⟩) ∨
      (i = 1 ∧ ∃ hw : w.val < d + 2, lin z ⟨w.val, hw⟩ < 0) ∨ (2 ≤ i.val ∧ w.val = d + i.val) := by
  unfold coindPt at h
  split_ifs at h with h0 h1 h2
  · exact Or.inl ⟨h0, blk_ne_zero (left_ne_zero_of_mul h)⟩
  · obtain ⟨hw, hpos⟩ := blk_ne_zero (left_ne_zero_of_mul h)
    refine Or.inr (Or.inl ⟨h1, hw, ?_⟩)
    rw [lin_neg] at hpos
    simpa using hpos
  · refine Or.inr (Or.inr ⟨?_, h2⟩)
    by_contra hlt
    have : i.val = 0 ∨ i.val = 1 := by omega
    rcases this with h | h
    · exact h0 (Fin.ext h)
    · exact h1 (Fin.ext (by simpa using h))
  · exact (h rfl).elim

private theorem coindPt_mem (z : Sphere d) :
    coindPt m z ∈ homSet ⊤ (SimpleGraph.completeGraph (Fin (m + d + 2))) := by
  refine ⟨fun i w => ?_, fun i => ?_, ?_⟩
  · unfold coindPt
    split_ifs
    · exact div_nonneg (blk_nonneg z w) (sum_blk_pos z).le
    · exact div_nonneg (blk_nonneg _ w) (sum_blk_pos _).le
    · exact zero_le_one
    · exact le_rfl
  · unfold coindPt
    split_ifs with h0 h1
    · rw [← sum_div, div_self (sum_blk_pos z).ne']
    · rw [← sum_div, div_self (sum_blk_pos _).ne']
    · have hlt : d + i.val < m + d + 2 := by omega
      rw [sum_eq_single_of_mem (⟨d + i.val, hlt⟩ : Fin (m + d + 2)) (mem_univ _)]
      · simp
      · intro w _ hw
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        exact fun h => hw (Fin.ext h)
  · intro i j hij u w hu hw
    simp only [SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj]
    rintro rfl
    rcases coindPt_ne_zero hu with ⟨rfl, hu', hu''⟩ | ⟨rfl, hu', hu''⟩ | ⟨hi, hu'⟩ <;>
      rcases coindPt_ne_zero hw with ⟨rfl, hw', hw''⟩ | ⟨rfl, hw', hw''⟩ | ⟨hj, hw''⟩
    · exact hij rfl
    · exact lt_asymm hu'' hw''
    · omega
    · exact lt_asymm hu'' hw''
    · exact hij rfl
    · omega
    · omega
    · omega
    · exact hij (Fin.ext (by omega))

private theorem coindPt_neg (z : Sphere d) (i : Fin (m + 2)) :
    coindPt m (-z) i = coindPt m z (Equiv.swap 0 1 i) := by
  ext w
  by_cases h0 : i = 0
  · subst h0
    simp [coindPt]
  by_cases h1 : i = 1
  · subst h1
    simp [coindPt]
  · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
    simp [coindPt, h0, h1]

private theorem continuous_coindPt : Continuous (coindPt m (d := d)) := by
  refine continuous_pi fun i => continuous_pi fun w => ?_
  unfold coindPt
  split_ifs
  · exact ((continuous_apply w).comp continuous_blk).div
      (continuous_finsetSum _ fun w' _ => (continuous_apply w').comp continuous_blk)
      fun z => (sum_blk_pos z).ne'
  · have hn : Continuous fun z : Sphere d => -z := continuous_neg
    exact ((continuous_apply w).comp (continuous_blk.comp hn)).div
      (continuous_finsetSum _ fun w' _ => (continuous_apply w').comp (continuous_blk.comp hn))
      fun z => (sum_blk_pos _).ne'
  · exact continuous_const
  · exact continuous_const

end Coindex

/-- **`coind Hom(K_{m+2}, K_n) ≥ n - m - 2`**, for `n = m + d + 2`: the other `m` vertices sit on
the last `m` colours, and the vertices `0` and `1` carry the normalized positive and negative parts
of `(z₀, …, z_d, -∑ zᵢ)` on the first `d + 2` colours. -/
theorem coindexGE_complete (m d : ℕ) :
    Z2.CoindexGE (HomK m (SimpleGraph.completeGraph (Fin (m + d + 2)))) d := by
  refine ⟨⟨fun z => mk (coindPt m z) (coindPt_mem z),
    continuous_of_continuous_pt continuous_coindPt⟩, fun z => ext ?_⟩
  funext i
  simp only [ContinuousMap.coe_mk, pt_mk, pt_neg_one_smul]
  exact coindPt_neg z i

/-- **`ind Hom(K_{m+2}, K_{m+d+2}) = d`**: with the dimension `n - m` of `Hom(K_m, K_n)`, this
also follows from Proposition 4.5 of arXiv:math/0310056 (Kozlov, *Combinatorial Algebraic
Topology*, Theorem 19.10). -/
theorem ind_complete (m d : ℕ) :
    Z2.ind (HomK m (SimpleGraph.completeGraph (Fin (m + d + 2)))) = d :=
  Z2.ind_eq_of_indexLE_of_coindexGE (indexLE_complete m d) (coindexGE_complete m d)

/-- **`coind Hom(K_{m+2}, K_{m+d+2}) = d`** (Proposition 4.5 of arXiv:math/0310056 with the
dimension `n - m`; Kozlov, *Combinatorial Algebraic Topology*, Theorem 19.10). -/
theorem coind_complete (m d : ℕ) :
    Z2.coind (HomK m (SimpleGraph.completeGraph (Fin (m + d + 2)))) = d :=
  Z2.coind_eq_of_indexLE_of_coindexGE (indexLE_complete m d) (coindexGE_complete m d)

/-- **`ht Hom(K_{m+2}, K_{m+d+2}) = d`**: `w₁^d ≠ 0` and `w₁^{d+1} = 0` (Proposition 4.5 of
arXiv:math/0310056 with the dimension `n - m`; Kozlov, *Combinatorial Algebraic Topology*,
Theorem 19.10). -/
theorem ht_complete (m d : ℕ) :
    Z2.ht (HomK m (SimpleGraph.completeGraph (Fin (m + d + 2)))) = d :=
  Z2.ht_eq_of_indexLE_of_coindexGE (indexLE_complete m d) (coindexGE_complete m d)

/-! ### Babson–Kozlov's bound for complete graphs -/

/-- A colouring with `m + d + 2` colours bounds `ind Hom(K_{m+2}, G)` by `d`: it is a homomorphism
to `K_{m+d+2}`. -/
theorem indexLE_of_colorable {d : ℕ} (h : G.Colorable (m + d + 2)) : Z2.IndexLE (HomK m G) d :=
  (indexLE_complete m d).pullback (mapEquivariant h.some)

/-- **Babson–Kozlov's bound, colouring form**: if `w₁^k(Hom(K_{m+2}, G)) ≠ 0`, then every colouring
of `G` uses at least `k + m + 2` colours. -/
theorem le_of_heightGE_of_colorable {k n : ℕ} (h : Z2.HeightGE (HomK m G) k)
    (hc : G.Colorable n) : k + m + 2 ≤ n := by
  obtain ⟨x⟩ := h.nonempty
  have hn := le_card (map hc.some x)
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d + 2 := ⟨n - m - 2, by omega⟩
  have := h.le_of_heightLE (indexLE_of_colorable hc).heightLE
  omega

/-- **Babson–Kozlov's bound for complete graphs** (Theorem 1.7 of arXiv:math/0310056; Kozlov,
*Combinatorial Algebraic Topology*, Theorem 19.12): if `w₁^k(Hom(K_{m+2}, G)) ≠ 0`, then
`χ(G) ≥ k + m + 2`. -/
theorem le_chromaticNumber_of_heightGE {k : ℕ} (h : Z2.HeightGE (HomK m G) k) :
    ((k + m + 2 : ℕ) : ℕ∞) ≤ G.chromaticNumber :=
  SimpleGraph.le_chromaticNumber_iff_colorable.mpr fun _ hn => by
    exact_mod_cast le_of_heightGE_of_colorable h hn

/-- **`χ(G) ≥ ht Hom(K_{m+2}, G) + m + 2`.** -/
theorem le_chromaticNumber_of_le_ht {k : ℕ} (h : (k : WithBot ℕ∞) ≤ Z2.ht (HomK m G)) :
    ((k + m + 2 : ℕ) : ℕ∞) ≤ G.chromaticNumber :=
  le_chromaticNumber_of_heightGE (Z2.le_ht_iff.mp h)

/-- **`χ(G) ≥ coind Hom(K_{m+2}, G) + m + 2`**, through `coind ≤ ht`. -/
theorem le_chromaticNumber_of_coindexGE {k : ℕ} (h : Z2.CoindexGE (HomK m G) k) :
    ((k + m + 2 : ℕ) : ℕ∞) ≤ G.chromaticNumber :=
  le_chromaticNumber_of_heightGE h.heightGE

end HomK

end TopComb.HomComplex
