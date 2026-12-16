module

public import TopComb.Index.BoxComplex
public import TopComb.Index.BoxComplexB
public import TopComb.Index.Spaces
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
public import PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic

@[expose] public section

/-!
# Box complexes of Schrijver graphs

The Schrijver graph `SG(n, k)` (`SimpleGraph.schrijverGraph n k`) is the induced subgraph of the
Kneser graph `KG(n, k)` on the `k`-subsets of `ℤ/n` without two cyclically consecutive elements.
For `k ≥ 1` and `n = d + 2k`, Gale's lemma in its stable form
(`exists_cyclicallyStable_in_open_hemisphere`: every open hemisphere of `S^d` contains the
alternating moment points `wᵢ` of a stable `k`-set; J. Matoušek, *Using the Borsuk–Ulam Theorem*,
Lemma 3.5.1, p. 64, and the proof of Theorem 3.5.3, p. 66) gives equivariant maps from spheres to
both box complexes of `SG(n, k)`:

* `BoxComplex.coindexGE_schrijverGraph`: an odd map `S^{n-2k+1} → B₀(SG(n, k))`, through the
  lifted points `(wᵢ, 1) ∈ ℝ^{d+2}`;
* `Lovasz.coindexGE_boxComplex_schrijverGraph`: an equivariant map `S^{n-2k} → |B(SG(n, k))|`,
  for Matoušek's box complex `B(G)` (Definition 5.9.1 of *Using the Borsuk–Ulam Theorem*). This
  is the map of C. Schultz, *The equivariant topology of stable Kneser graphs*, arXiv:1003.5688,
  Proposition and Definition 3.3, with `B(G)` in place of `Hom(K₂, G)`.

The point of a box complex over `x ∈ S^d` gives the stable set `A` the weight
`∏_{i ∈ A} max(⟪x, wᵢ⟫, 0)` on the first shore and `∏_{i ∈ A} max(-⟪x, wᵢ⟫, 0)` on the second,
normalized by the total weight. Sets with positive weight on different shores lie in opposite open
hemispheres, so they are disjoint and adjacent; in `B(G)` the sets on one shore are then common
neighbours of those on the other. Both maps are built from the general constructions
`BoxComplex.coindexGE_of_weights` and `Lovasz.coindexGE_boxComplex_of_weights`.

With the colourings by `n - 2k + 2` colours (`SimpleGraph.colorable_schrijverGraph`), both
bounds are sharp: `ind B₀(SG(n, k)) = coind B₀(SG(n, k)) = n - 2k + 1` and
`ind B(SG(n, k)) = coind B(SG(n, k)) = ht B(SG(n, k)) = n - 2k` (the action on `|B(G)|` is free,
`Lovasz.boxComplex_neg_one_smul_ne`). A graph homomorphism pushes `B₀` forward
(`BoxComplex.coindexGE_of_hom`, and `Lovasz.boxEquivariantMap` for `B`), so the embedding
`SG(n, k) → KG(n, k)` transports both maps to the Kneser graph: the map of Gale's lemma with the
lifted points, followed by `SG(n, k) → KG(n, k)`, gives `S^{n-2k+1} → B₀(KG(n, k))`
(`BoxComplex.coindexGE_kneserGraph_gale`), and Bárány's map `S^{n-2k} → |B(KG(n, k))|`
(Schultz, Remark 3.4) gives `ind B(KG(n, k)) = coind B(KG(n, k)) = ht B(KG(n, k)) = n - 2k`.
With `χ(G) ≥ coind B(G) + 2` (`Lovasz.le_chromaticNumber_of_coindexGE`) this gives the theorems of
Schrijver and Lovász,
`χ(SG(n, k)) ≥ n - 2k + 2` and `χ(KG(n, k)) ≥ n - 2k + 2`.
-/

noncomputable section

open Finset

namespace TopComb

open Examples

/-! ### Odd maps from weights -/

namespace BoxComplex

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- **An odd map to `B₀(G)` from weights.** Nonnegative continuous weights `w v` on `Sᵉ` with
`w u x ≠ 0 ≠ w v (-x)` only for adjacent `u, v`, and with some weight nonzero at `x` or at `-x`,
give the odd map `x ↦ (w(x), w(-x)) / ∑ (w(x) + w(-x))` from `Sᵉ` to `B₀(G)`. -/
theorem coindexGE_of_weights {e : ℕ} (w : V → Sphere e → ℝ) (hc : ∀ v, Continuous (w v))
    (h0 : ∀ v x, 0 ≤ w v x) (hadj : ∀ u v x, w u x ≠ 0 → w v (-x) ≠ 0 → G.Adj u v)
    (hpos : ∀ x, ∃ v, w v x ≠ 0 ∨ w v (-x) ≠ 0) : CoindexGE (involution G) e := by
  classical
  set W : Sphere e → ℝ := fun x => ∑ v, (w v x + w v (-x)) with hW
  have hWpos (x : Sphere e) : 0 < W x := by
    obtain ⟨v, hv⟩ := hpos x
    have hlt : 0 < w v x + w v (-x) := by
      rcases hv with hv | hv
      · linarith [(h0 v x).lt_of_ne' hv, h0 v (-x)]
      · linarith [(h0 v (-x)).lt_of_ne' hv, h0 v x]
    exact hlt.trans_le (single_le_sum (f := fun v => w v x + w v (-x))
      (fun u _ => add_nonneg (h0 u x) (h0 u (-x))) (mem_univ v))
  have hWneg (x : Sphere e) : W (-x) = W x := by
    simp only [hW, neg_neg, add_comm]
  let q (x : Sphere e) : Signed.Label V → ℝ :=
    Sum.elim (fun v => w v x / W x) (fun v => w v (-x) / W x)
  have hq (x : Sphere e) : q x ∈ FlagComplex.points (graph G) := by
    refine ⟨⟨fun l => ?_, ?_⟩, fun l m hl hm => ?_⟩
    · rcases l with v | v
      · exact div_nonneg (h0 v x) (hWpos x).le
      · exact div_nonneg (h0 v (-x)) (hWpos x).le
    · rw [Fintype.sum_sum_type]
      simp only [q, Sum.elim_inl, Sum.elim_inr]
      rw [← Finset.sum_div, ← Finset.sum_div, ← add_div, ← sum_add_distrib]
      exact div_self (hWpos x).ne'
    · rcases l with u | u <;> rcases m with v | v
      · exact trivial
      · exact hadj u v x (div_ne_zero_iff.1 hl).1 (div_ne_zero_iff.1 hm).1
      · exact (hadj v u x (div_ne_zero_iff.1 hm).1 (div_ne_zero_iff.1 hl).1).symm
      · exact trivial
  have hcont : Continuous fun x : Sphere e => q x := by
    have hWc : Continuous W := continuous_finsetSum _ fun v _ =>
      (hc v).add ((hc v).comp continuous_neg)
    refine continuous_pi fun l => ?_
    rcases l with v | v
    · exact (hc v).div hWc fun x => (hWpos x).ne'
    · exact ((hc v).comp continuous_neg).div hWc fun x => (hWpos x).ne'
  refine ⟨⟨fun x => ⟨q x, hq x⟩, hcont.subtype_mk _⟩, fun x => Subtype.ext (funext fun l => ?_)⟩
  rcases l with v | v
  · change q (-x) (.inl v) = q x (.inr v)
    simp only [q, Sum.elim_inl, Sum.elim_inr, hWneg]
  · change q (-x) (.inr v) = q x (.inl v)
    simp only [q, Sum.elim_inl, Sum.elim_inr, hWneg, neg_neg]

/-- **Functoriality of `B₀`**: a graph homomorphism `f : G → H` pushes the points of `B₀(G)`
forward to `B₀(H)` (each signed vertex of `H` receives the weights of its preimages), equivariantly;
so `coind B₀(G) ≤ coind B₀(H)`. -/
theorem coindexGE_of_hom {W : Type*} [Fintype W] {H : SimpleGraph W} (f : G →g H) {e : ℕ}
    (h : CoindexGE (involution G) e) : CoindexGE (involution H) e := by
  classical
  obtain ⟨g, hg⟩ := h
  let φ : Signed.Label V → Signed.Label W := Sum.map f f
  have hφswap (l : Signed.Label V) : φ (Sum.swap l) = Sum.swap (φ l) := by
    rcases l with v | v <;> rfl
  let push (p : Signed.Label V → ℝ) : Signed.Label W → ℝ :=
    fun m => ∑ l ∈ univ.filter (fun l => φ l = m), p l
  have hpush (p : FlagComplex.points (graph G)) : push p.val ∈ FlagComplex.points (graph H) := by
    refine ⟨⟨fun m => sum_nonneg fun l _ => p.property.1.1 l, ?_⟩, fun m m' hm hm' => ?_⟩
    · change ∑ m, ∑ l ∈ univ.filter (fun l => φ l = m), p.val l = 1
      rw [sum_fiberwise (univ : Finset (Signed.Label V)) φ p.val]
      exact p.property.1.2
    · obtain ⟨l, hl, hl0⟩ := exists_ne_zero_of_sum_ne_zero hm
      obtain ⟨l', hl', hl0'⟩ := exists_ne_zero_of_sum_ne_zero hm'
      rw [mem_filter] at hl hl'
      rw [← hl.2, ← hl'.2]
      have hR := p.property.2 l l' hl0 hl0'
      rcases l with u | u <;> rcases l' with v | v
      · exact trivial
      · exact f.map_rel hR
      · exact f.map_rel hR
      · exact trivial
  have hcont : Continuous fun x : Sphere e => push (g x).val :=
    continuous_pi fun m => continuous_finsetSum _ fun l _ =>
      (continuous_apply l).comp (continuous_subtype_val.comp g.continuous)
  refine ⟨⟨fun x => ⟨push (g x).val, hpush (g x)⟩, hcont.subtype_mk _⟩,
    fun x => Subtype.ext (funext fun m => ?_)⟩
  change push (g (-x)).val m = push (g x).val (Sum.swap m)
  rw [hg x]
  change ∑ l ∈ univ.filter (fun l => φ l = m), (g x).val (Sum.swap l) =
    ∑ l ∈ univ.filter (fun l => φ l = Sum.swap m), (g x).val l
  refine sum_equiv (Equiv.sumComm V V) (fun l => ?_) fun l _ => rfl
  simp only [mem_filter, mem_univ, true_and, Equiv.sumComm_apply, hφswap]
  exact ⟨fun h => h ▸ rfl, fun h => by simpa using congrArg Sum.swap h⟩

end BoxComplex

namespace Lovasz

open AbstractSimplicialComplex Shores

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- **An equivariant map to `|B(G)|` from weights.** Nonnegative continuous weights `w v` on `Sᵉ`
with `w u x ≠ 0 ≠ w v (-x)` only for adjacent `u, v`, and with some weight nonzero at every
point, give the equivariant map `x ↦ (w(x), w(-x)) / ∑ (w(x) + w(-x))` from `Sᵉ` to `|B(G)|`:
both shores of the image of `x` are nonempty, so each vertex of one shore is a common neighbour of
the other. -/
theorem coindexGE_boxComplex_of_weights {e : ℕ} (w : V → Sphere e → ℝ)
    (hc : ∀ v, Continuous (w v)) (h0 : ∀ v x, 0 ≤ w v x)
    (hadj : ∀ u v x, w u x ≠ 0 → w v (-x) ≠ 0 → G.Adj u v)
    (hpos : ∀ x, ∃ v, w v x ≠ 0) : Z2.CoindexGE (boxComplex G).Realization e := by
  classical
  -- a vertex with nonzero weight is not isolated
  have hvert (v : V) (x : Sphere e) (hv : w v x ≠ 0) : ∃ u, G.Adj v u := by
    obtain ⟨u, hu⟩ := hpos (-x)
    exact ⟨u, hadj v u x hv hu⟩
  have hvert' (v : V) (x : Sphere e) (hv : w v (-x) ≠ 0) : ∃ u, G.Adj v u := by
    obtain ⟨u, hu⟩ := hpos x
    exact ⟨u, (hadj u v x hu hv).symm⟩
  set W : Sphere e → ℝ := fun x => ∑ v : Vert G, (w v.1 x + w v.1 (-x)) with hW
  have hWpos (x : Sphere e) : 0 < W x := by
    obtain ⟨v, hv⟩ := hpos x
    have hlt : 0 < w v x + w v (-x) := by linarith [(h0 v x).lt_of_ne' hv, h0 v (-x)]
    exact hlt.trans_le (single_le_sum (f := fun v : Vert G => w v.1 x + w v.1 (-x))
      (fun u _ => add_nonneg (h0 u.1 x) (h0 u.1 (-x))) (mem_univ ⟨v, hvert v x hv⟩))
  have hWneg (x : Sphere e) : W (-x) = W x := by
    simp only [hW, neg_neg, add_comm]
  let z (x : Sphere e) : Shores (Vert G) → ℝ :=
    Sum.elim (fun v => w v.1 x / W x) (fun v => w v.1 (-x) / W x)
  have hz_inl (x : Sphere e) (v : Vert G) : z x (inl v) = w v.1 x / W x := rfl
  have hz_inr (x : Sphere e) (v : Vert G) : z x (inr v) = w v.1 (-x) / W x := rfl
  set K := boxComplex G
  have hfin : K.faces.Finite := Set.toFinite _
  have hz (x : Sphere e) :
      z x ∈ Set.range fun y : K.Realization => (y.1 : Shores (Vert G) → ℝ) := by
    rw [mem_range_realization_coe_iff]
    refine ⟨fun l => ?_, ?_, ?_⟩
    · induction l using Shores.rec' with
      | hl v => exact div_nonneg (h0 v.1 x) (hWpos x).le
      | hr v => exact div_nonneg (h0 v.1 (-x)) (hWpos x).le
    · change ∑ l : Vert G ⊕ Vert G, z x l = 1
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← Finset.sum_div, ← Finset.sum_div, ← add_div, ← sum_add_distrib]
      exact div_self (hWpos x).ne'
    · have hl {v : Vert G} : v ∈ left (Finsupp.equivFunOnFinite.symm (z x)).support →
          w v.1 x ≠ 0 := by
        intro hv
        rw [mem_left, Finsupp.mem_support_iff, Finsupp.coe_equivFunOnFinite_symm,
          hz_inl] at hv
        exact (div_ne_zero_iff.1 hv).1
      have hr {v : Vert G} : v ∈ right (Finsupp.equivFunOnFinite.symm (z x)).support →
          w v.1 (-x) ≠ 0 := by
        intro hv
        rw [mem_right, Finsupp.mem_support_iff, Finsupp.coe_equivFunOnFinite_symm,
          hz_inr] at hv
        exact (div_ne_zero_iff.1 hv).1
      obtain ⟨u, hu⟩ := hpos x
      obtain ⟨u', hu'⟩ := hpos (-x)
      refine ⟨⟨inl ⟨u, hvert u x hu⟩, ?_⟩, fun a ha b hb => hadj a.1 b.1 x (hl ha) (hr hb),
        ⟨u', fun a ha => hadj a.1 u' x (hl ha) hu'⟩,
        ⟨u, fun b hb => (hadj u b.1 x hu (hr hb)).symm⟩⟩
      rw [Finsupp.mem_support_iff, Finsupp.coe_equivFunOnFinite_symm, hz_inl]
      exact div_ne_zero hu (hWpos x).ne'
  have hzc : Continuous fun x : Sphere e => z x := by
    have hWc : Continuous W := continuous_finsetSum _ fun v _ =>
      (hc v.1).add ((hc v.1).comp continuous_neg)
    refine continuous_pi fun l => ?_
    induction l using Shores.rec' with
    | hl v => exact (hc v.1).div hWc fun x => (hWpos x).ne'
    | hr v => exact ((hc v.1).comp continuous_neg).div hWc fun x => (hWpos x).ne'
  let f : C(Sphere e, K.Realization) :=
    ⟨fun x => (K.realizationHomeomorphRange hfin).symm ⟨z x, hz x⟩,
      (K.realizationHomeomorphRange hfin).symm.continuous.comp (hzc.subtype_mk _)⟩
  have hf (x : Sphere e) (l : Shores (Vert G)) : (f x).1 l = z x l :=
    congrFun (coe_realizationHomeomorphRange_symm_apply K hfin ⟨z x, hz x⟩) l
  refine ⟨f, fun x => Subtype.ext (Finsupp.ext fun l => ?_)⟩
  change (f (-x)).1 l = ((-1 : ℤˣ) • f x).1 l
  rw [boxComplex_neg_one_smul_apply, hf, hf]
  induction l using Shores.rec' with
  | hl v =>
    rw [swap_inl, hz_inl, hz_inr, hWneg]
  | hr v =>
    rw [swap_inr, hz_inl, hz_inr, hWneg, neg_neg]

omit [Fintype V] in
/-- **The action on `|B(G)|` is free**: a point fixed by the exchange of the shores would have a
vertex on both shores of its support. -/
theorem boxComplex_neg_one_smul_ne (x : (boxComplex G).Realization) : (-1 : ℤˣ) • x ≠ x := by
  intro h
  obtain ⟨-, hsum, hsupp⟩ := TauCeti.mem_standardGeometricComplex_space_iff.mp x.2
  obtain ⟨l, hl⟩ : x.1.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    rintro h0
    simp [h0] at hsum
  have hswap : x.1 (swap l) = x.1 l := by
    have := congrArg (fun y : (boxComplex G).Realization => y.1 l) h
    simp only [boxComplex_neg_one_smul_apply] at this
    exact this
  have hl' : swap l ∈ x.1.support := by
    rw [Finsupp.mem_support_iff, hswap]
    exact Finsupp.mem_support_iff.1 hl
  induction l using Shores.rec' with
  | hl v => exact disjoint_left.1 (disjoint_left_right hsupp) (mem_left.2 hl) (mem_right.2 hl')
  | hr v => exact disjoint_left.1 (disjoint_left_right hsupp) (mem_left.2 hl') (mem_right.2 hl)

instance : IsCancelSMul ℤˣ (boxComplex G).Realization :=
  Z2.isCancelSMul_of_ne boxComplex_neg_one_smul_ne

omit [Fintype V] in
/-- **The action of `ℤˣ` on `|B(G)|` is free**, as an `IsFreeAction`. -/
theorem isFreeAction_boxComplex : IsFreeAction ℤˣ (boxComplex G).Realization := by
  intro g x hg
  rcases Int.units_eq_one_or g with rfl | rfl
  · rfl
  · exact (boxComplex_neg_one_smul_ne x hg).elim

omit [Fintype V] in
/-- **A colouring with `d + 2` colours bounds `ind B(G)` by `d`** (Lemma 5.9.2 and Theorem 5.9.3 of
*Using the Borsuk–Ulam Theorem*, as an odd map): the colouring is a homomorphism to `K_{d+2}`. -/
theorem indexLE_boxComplex_of_colorable {d : ℕ} (h : G.Colorable (d + 2)) :
    Z2.IndexLE (boxComplex G).Realization d :=
  (indexLE_boxComplex_top d).pullback (boxEquivariantMap h.some)

omit [Fintype V] in
/-- **`χ(G) ≥ coind B(G) + 2`**: an equivariant map `S^d → |B(G)|` gives `χ(G) ≥ d + 2`, through
`χ(G) ≥ ind B(G) + 2` (Theorem 5.9.3 of *Using the Borsuk–Ulam Theorem*). -/
theorem le_chromaticNumber_of_coindexGE [Nonempty V] {d : ℕ}
    (h : Z2.CoindexGE (boxComplex G).Realization d) : ((d + 2 : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
  have h1 : (d : WithBot ℕ∞) ≤ Z2.ind (boxComplex G).Realization :=
    h.le_coind.trans Z2.coind_le_ind
  refine le_trans ?_ succ_ind_boxComplex_add_one_le_chromaticNumber
  have h2 := WithBot.succ_mono h1
  rw [← WithBot.coe_natCast, WithBot.succ_coe, Order.succ_eq_add_one] at h2
  calc ((d + 2 : ℕ) : ℕ∞) = ((d : ℕ∞) + 1) + 1 := by push_cast; ring
    _ ≤ _ := add_le_add_left h2 1

end Lovasz

/-! ### Stable sets in open hemispheres -/

namespace SchrijverBox

variable {n e : ℕ}

/-- The weight `∏_{i ∈ A} max(ℓᵢ(x), 0)` of a set `A` at `x`, for values `ℓᵢ : Sᵉ → ℝ`. -/
private def weight (ℓ : Fin n → Sphere e → ℝ) (A : Finset (Fin n)) (x : Sphere e) : ℝ :=
  ∏ i ∈ A, max (ℓ i x) 0

private theorem weight_nonneg (ℓ : Fin n → Sphere e → ℝ) (A : Finset (Fin n)) (x : Sphere e) :
    0 ≤ weight ℓ A x :=
  prod_nonneg fun _ _ => le_max_right _ _

private theorem continuous_weight {ℓ : Fin n → Sphere e → ℝ} (hc : ∀ i, Continuous (ℓ i))
    (A : Finset (Fin n)) : Continuous (weight ℓ A) :=
  continuous_finsetProd _ fun i _ => (hc i).max continuous_const

private theorem weight_ne_zero_iff {ℓ : Fin n → Sphere e → ℝ} {A : Finset (Fin n)} {x : Sphere e} :
    weight ℓ A x ≠ 0 ↔ ∀ i ∈ A, 0 < ℓ i x := by
  refine ⟨fun h i hi => ?_, fun h => (prod_pos fun i hi => lt_max_of_lt_left (h i hi)).ne'⟩
  by_contra! hle
  exact h (prod_eq_zero hi (max_eq_right hle))

/-- For odd values, two stable sets with nonzero weights at `x` and at `-x` are adjacent in the
Schrijver graph: they lie in `{ℓ > 0}` and `{ℓ < 0}`. -/
private theorem adj_of_weight_ne_zero {k : ℕ} (hk : 1 ≤ k) {ℓ : Fin n → Sphere e → ℝ}
    (hneg : ∀ i x, ℓ i (-x) = -ℓ i x) {A B : Finset.cyclicallyStableFinsets n k} {x : Sphere e}
    (hA : weight ℓ A.1 x ≠ 0) (hB : weight ℓ B.1 (-x) ≠ 0) :
    (SimpleGraph.schrijverGraph n k).Adj A B := by
  rw [SimpleGraph.schrijverGraph_adj_iff_disjoint hk]
  refine disjoint_left.2 fun i hiA hiB => ?_
  have h1 := weight_ne_zero_iff.1 hA i hiA
  have h2 := weight_ne_zero_iff.1 hB i hiB
  rw [hneg] at h2
  linarith

/-- `⟪x, wᵢ⟫` for the alternating moment points `wᵢ = (-1)^i (1, i, …, i^d)` of Gale's lemma:
`⟪x, galeVec d i⟫` with `galeVec` of `Kneser/GaleHemisphere.lean`. -/
def galeValue (d : ℕ) (i : Fin n) (x : Sphere d) : ℝ :=
  ∑ j, x.val j * galeMomentVec d i.1 j

theorem continuous_galeValue (d : ℕ) (i : Fin n) : Continuous (galeValue d i) := by
  unfold galeValue
  fun_prop

theorem galeValue_neg (d : ℕ) (i : Fin n) (x : Sphere d) :
    galeValue d i (-x) = -galeValue d i x := by
  simp [galeValue, ← Finset.sum_neg_distrib, neg_mul]

/-- `⟪x', wᵢ⟫ + s` for `x = (x', s) ∈ S^{d+1}`: the lifted points `(wᵢ, 1)`. -/
def liftedGaleValue (d : ℕ) (i : Fin n) (x : Sphere (d + 1)) : ℝ :=
  ∑ j : Fin (d + 1), x.val j.castSucc * galeMomentVec d i.1 j + x.val (Fin.last (d + 1))

theorem continuous_liftedGaleValue (d : ℕ) (i : Fin n) : Continuous (liftedGaleValue d i) := by
  unfold liftedGaleValue
  fun_prop

theorem liftedGaleValue_neg (d : ℕ) (i : Fin n) (x : Sphere (d + 1)) :
    liftedGaleValue d i (-x) = -liftedGaleValue d i x := by
  simp [liftedGaleValue, ← Finset.sum_neg_distrib, neg_mul]
  ring

/-- **Lifted Gale's lemma**: if the last coordinate of `x ∈ S^{d+1}` is nonnegative, a stable
`k`-subset of `ℤ/(d + 2k)` has all its lifted values at `x` positive. -/
theorem exists_stable_liftedGaleValue_pos {d k : ℕ} (hk : 1 ≤ k) {x : Sphere (d + 1)}
    (hs : 0 ≤ x.val (Fin.last (d + 1))) :
    ∃ A ∈ Finset.cyclicallyStableFinsets (d + 2 * k) k,
      ∀ i ∈ A, 0 < liftedGaleValue d i x := by
  set y : Fin (d + 1) → ℝ := fun j => x.val j.castSucc with hy_def
  by_cases hy : y = 0
  · have hs' : 0 < x.val (Fin.last (d + 1)) := by
      refine hs.lt_of_ne fun h0 => sphere_coords_ne_zero x (funext fun j => ?_)
      refine Fin.lastCases ?_ (fun j => ?_) j
      · exact h0.symm
      · exact congrFun hy j
    obtain ⟨A, hA, -⟩ := exists_cyclicallyStable_in_open_hemisphere (d := d) hk
      (x := fun _ => (1 : ℝ)) (fun h => one_ne_zero (congrFun h 0))
    refine ⟨A, hA, fun i _ => ?_⟩
    have hz (j : Fin (d + 1)) : x.val j.castSucc = 0 := congrFun hy j
    simp only [liftedGaleValue, hz, zero_mul, sum_const_zero, zero_add]
    exact hs'
  · obtain ⟨A, hA, hpos⟩ := exists_cyclicallyStable_in_open_hemisphere hk hy
    exact ⟨A, hA, fun i hi => by
      have := hpos i hi
      simp only [liftedGaleValue]
      linarith⟩

end SchrijverBox

/-! ### The box complexes of Schrijver graphs -/

open SchrijverBox

namespace BoxComplex

/-- **An odd map `S^{n-2k+1} → B₀(SG(n, k))`** for `n = d + 2k`, `k ≥ 1`: the weights of the
stable sets at the lifted Gale points `(wᵢ, 1)`. So `coind B₀(SG(n, k)) ≥ n - 2k + 1`. -/
theorem coindexGE_schrijverGraph {d k : ℕ} (hk : 1 ≤ k) :
    CoindexGE (involution (SimpleGraph.schrijverGraph (d + 2 * k) k)) (d + 1) := by
  refine coindexGE_of_weights (fun A x => weight (liftedGaleValue d) A.1 x)
    (fun A => continuous_weight (continuous_liftedGaleValue d) A.1)
    (fun A x => weight_nonneg _ A.1 x)
    (fun A B x hA hB => adj_of_weight_ne_zero hk (liftedGaleValue_neg d) hA hB) fun x => ?_
  rcases le_or_gt 0 (x.val (Fin.last (d + 1))) with hs | hs
  · obtain ⟨A, hA, hpos⟩ := exists_stable_liftedGaleValue_pos hk hs
    exact ⟨⟨A, hA⟩, Or.inl (weight_ne_zero_iff.2 hpos)⟩
  · have hs' : 0 ≤ (-x).val (Fin.last (d + 1)) := by
      have : (-x).val (Fin.last (d + 1)) = -x.val (Fin.last (d + 1)) := by simp
      linarith
    obtain ⟨A, hA, hpos⟩ := exists_stable_liftedGaleValue_pos hk hs'
    exact ⟨⟨A, hA⟩, Or.inr (weight_ne_zero_iff.2 hpos)⟩

/-- **A colouring with `n - 2k + 2` colours gives an odd map `B₀(SG(n, k)) → S^{n-2k+1}`**, for
`n = d + 2k`, `k ≥ 1`. -/
theorem indexLE_schrijverGraph {d k : ℕ} (hk : 1 ≤ k) :
    IndexLE (involution (SimpleGraph.schrijverGraph (d + 2 * k) k)) (d + 1) :=
  coloring_index _ ((SimpleGraph.colorable_schrijverGraph hk (by omega)).mono
    (by omega)).some

/-- **An odd map `S^{n-2k+1} → B₀(KG(n, k))`** for `n = d + 2k`, `k ≥ 1`: the map of Gale's lemma
with the lifted points to `B₀(SG(n, k))`, followed by the embedding `SG(n, k) → KG(n, k)`. -/
theorem coindexGE_kneserGraph_gale {d k : ℕ} (hk : 1 ≤ k) :
    CoindexGE (involution (SimpleGraph.kneserGraph (Fin (d + 2 * k)) k)) (d + 1) :=
  coindexGE_of_hom (SimpleGraph.schrijverGraphEmbeddingKneser (d + 2 * k) k).toHom
    (coindexGE_schrijverGraph hk)

end BoxComplex

namespace Lovasz

/-- **An equivariant map `S^{n-2k} → |B(SG(n, k))|`** for `n = d + 2k`, `k ≥ 1`: the weights of
the stable sets at the Gale points `wᵢ`. So `coind B(SG(n, k)) ≥ n - 2k`. -/
theorem coindexGE_boxComplex_schrijverGraph {d k : ℕ} (hk : 1 ≤ k) :
    Z2.CoindexGE (boxComplex (SimpleGraph.schrijverGraph (d + 2 * k) k)).Realization d := by
  refine coindexGE_boxComplex_of_weights (fun A x => weight (galeValue d) A.1 x)
    (fun A => continuous_weight (continuous_galeValue d) A.1)
    (fun A x => weight_nonneg _ A.1 x)
    (fun A B x hA hB => adj_of_weight_ne_zero hk (galeValue_neg d) hA hB) fun x => ?_
  obtain ⟨A, hA, hpos⟩ := exists_cyclicallyStable_in_open_hemisphere hk (sphere_coords_ne_zero x)
  exact ⟨⟨A, hA⟩, weight_ne_zero_iff.2 hpos⟩

/-- **A colouring with `n - 2k + 2` colours gives `ind B(SG(n, k)) ≤ n - 2k`**, for
`n = d + 2k`, `k ≥ 1`. -/
theorem indexLE_boxComplex_schrijverGraph {d k : ℕ} (hk : 1 ≤ k) :
    Z2.IndexLE (boxComplex (SimpleGraph.schrijverGraph (d + 2 * k) k)).Realization d :=
  indexLE_boxComplex_of_colorable ((SimpleGraph.colorable_schrijverGraph hk (by omega)).mono
    (by omega))

/-- **`ind B(SG(n, k)) = n - 2k`** for `n = d + 2k`, `k ≥ 1`. -/
theorem ind_boxComplex_schrijverGraph {d k : ℕ} (hk : 1 ≤ k) :
    Z2.ind (boxComplex (SimpleGraph.schrijverGraph (d + 2 * k) k)).Realization = d :=
  Z2.ind_eq_of_indexLE_of_coindexGE (indexLE_boxComplex_schrijverGraph hk)
    (coindexGE_boxComplex_schrijverGraph hk)

/-- **`coind B(SG(n, k)) = n - 2k`** for `n = d + 2k`, `k ≥ 1`. -/
theorem coind_boxComplex_schrijverGraph {d k : ℕ} (hk : 1 ≤ k) :
    Z2.coind (boxComplex (SimpleGraph.schrijverGraph (d + 2 * k) k)).Realization = d :=
  Z2.coind_eq_of_indexLE_of_coindexGE (indexLE_boxComplex_schrijverGraph hk)
    (coindexGE_boxComplex_schrijverGraph hk)

/-- **`ht B(SG(n, k)) = n - 2k`** for `n = d + 2k`, `k ≥ 1`: the Stiefel–Whitney height. -/
theorem ht_boxComplex_schrijverGraph {d k : ℕ} (hk : 1 ≤ k) :
    Z2.ht (boxComplex (SimpleGraph.schrijverGraph (d + 2 * k) k)).Realization = d :=
  Z2.ht_eq_of_indexLE_of_coindexGE (indexLE_boxComplex_schrijverGraph hk)
    (coindexGE_boxComplex_schrijverGraph hk)

/-- **Bárány's map `S^{n-2k} → |B(KG(n, k))|`** for `n = d + 2k`, `k ≥ 1`, through the embedding
`SG(n, k) → KG(n, k)` (C. Schultz, arXiv:1003.5688, Remark 3.4, reads Bárány's covering as an
equivariant map `S^{n-2k} → Hom(K₂, KG(n, k))`). -/
theorem coindexGE_boxComplex_kneserGraph {d k : ℕ} (hk : 1 ≤ k) :
    Z2.CoindexGE (boxComplex (SimpleGraph.kneserGraph (Fin (d + 2 * k)) k)).Realization d :=
  (coindexGE_boxComplex_schrijverGraph hk).map
    (boxEquivariantMap (SimpleGraph.schrijverGraphEmbeddingKneser (d + 2 * k) k).toHom)

/-- **A colouring with `n - 2k + 2` colours gives `ind B(KG(n, k)) ≤ n - 2k`**, for
`n = d + 2k`, `k ≥ 1`. -/
theorem indexLE_boxComplex_kneserGraph {d k : ℕ} (hk : 1 ≤ k) :
    Z2.IndexLE (boxComplex (SimpleGraph.kneserGraph (Fin (d + 2 * k)) k)).Realization d :=
  indexLE_boxComplex_of_colorable ((SimpleGraph.colorable_kneserGraph_fin hk (by omega)).mono
    (by omega))

/-- **`ind B(KG(n, k)) = n - 2k`** for `n = d + 2k`, `k ≥ 1`. -/
theorem ind_boxComplex_kneserGraph {d k : ℕ} (hk : 1 ≤ k) :
    Z2.ind (boxComplex (SimpleGraph.kneserGraph (Fin (d + 2 * k)) k)).Realization = d :=
  Z2.ind_eq_of_indexLE_of_coindexGE (indexLE_boxComplex_kneserGraph hk)
    (coindexGE_boxComplex_kneserGraph hk)

/-- **`coind B(KG(n, k)) = n - 2k`** for `n = d + 2k`, `k ≥ 1`. -/
theorem coind_boxComplex_kneserGraph {d k : ℕ} (hk : 1 ≤ k) :
    Z2.coind (boxComplex (SimpleGraph.kneserGraph (Fin (d + 2 * k)) k)).Realization = d :=
  Z2.coind_eq_of_indexLE_of_coindexGE (indexLE_boxComplex_kneserGraph hk)
    (coindexGE_boxComplex_kneserGraph hk)

/-- **`ht B(KG(n, k)) = n - 2k`** for `n = d + 2k`, `k ≥ 1`. -/
theorem ht_boxComplex_kneserGraph {d k : ℕ} (hk : 1 ≤ k) :
    Z2.ht (boxComplex (SimpleGraph.kneserGraph (Fin (d + 2 * k)) k)).Realization = d :=
  Z2.ht_eq_of_indexLE_of_coindexGE (indexLE_boxComplex_kneserGraph hk)
    (coindexGE_boxComplex_kneserGraph hk)

/-- **Schrijver's theorem through the box complex**: `χ(SG(n, k)) ≥ n - 2k + 2` for `n = d + 2k`,
`k ≥ 1`, from `coind B(SG(n, k)) ≥ n - 2k`. The exact value is
`SimpleGraph.chromaticNumber_schrijverGraph`. -/
theorem le_chromaticNumber_schrijverGraph {d k : ℕ} (hk : 1 ≤ k) :
    ((d + 2 : ℕ) : ℕ∞) ≤ (SimpleGraph.schrijverGraph (d + 2 * k) k).chromaticNumber := by
  obtain ⟨A, hA, -⟩ := exists_cyclicallyStable_in_open_hemisphere (d := d) hk
    (x := fun _ => (1 : ℝ)) (fun h => one_ne_zero (congrFun h 0))
  have : Nonempty (Finset.cyclicallyStableFinsets (d + 2 * k) k) := ⟨⟨A, hA⟩⟩
  exact le_chromaticNumber_of_coindexGE (coindexGE_boxComplex_schrijverGraph hk)

/-- **Lovász's theorem through the box complex**: `χ(KG(n, k)) ≥ n - 2k + 2` for `n = d + 2k`,
`k ≥ 1`, from `coind B(KG(n, k)) ≥ n - 2k`. The exact value is
`SimpleGraph.chromaticNumber_kneserGraph_fin`. -/
theorem le_chromaticNumber_kneserGraph {d k : ℕ} (hk : 1 ≤ k) :
    ((d + 2 : ℕ) : ℕ∞) ≤ (SimpleGraph.kneserGraph (Fin (d + 2 * k)) k).chromaticNumber := by
  obtain ⟨A, hA, -⟩ := exists_cyclicallyStable_in_open_hemisphere (d := d) hk
    (x := fun _ => (1 : ℝ)) (fun h => one_ne_zero (congrFun h 0))
  have : Nonempty {s : Finset (Fin (d + 2 * k)) // s.card = k} :=
    ⟨⟨A, (Finset.mem_cyclicallyStableFinsets.mp hA).1⟩⟩
  exact le_chromaticNumber_of_coindexGE (coindexGE_boxComplex_kneserGraph hk)

end Lovasz

end TopComb
