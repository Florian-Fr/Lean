module

public import TopComb.GraphPowers.BoxComplex
public import TopComb.GraphPowers.Product
public import TopComb.Hom.Coproduct
public import TopComb.Index.SchrijverBoxComplex

/-!
# Equivariant maps of box complexes and graph homomorphisms

Let `G` and `H` be finite graphs, and let `H` have a vertex. If there is a `ℤ/2`-map from the box
complex of `G` to that of `H`, then there is a homomorphism `Ω_{2ℓ+1}(G) → H` for every sufficiently
large `ℓ` (`exists_forall_nonempty_hom_omegaGraph`), and conversely
(`nonempty_equivariantMap_boxComplex_iff`). This is the approximation theorem, Theorem 1.2 of
M. Wrochna, *On inverse powers of graphs and topological implications of Hedetniemi's conjecture*.

The proof here uses the space `Hom(K₂, G)` of the pairs of probability vectors with completely
joined supports. A vertex `A = (A₀, …, A_{2k+1})` of `Ω_{4k+3}(G)` that is not isolated gives the
point `meanPt A`, whose first vector is the mean of the uniform distributions on the sets `A_{2i}`
and whose second vector is the mean of those on the sets `A_{2i+1}`. If `A` and `B` are adjacent,
the sequence `A₀ ⊆ B₁ ⊆ A₂ ⊆ …` has at most `|V|` proper inclusions, and so `meanPt A` has distance
at most `|V| / (k + 1)` from the image of `meanPt B` under the involution (`abs_meanPt_sub_le`).
Since equivariant maps `F : Hom(K₂, G) → Hom(K₂, H)` are uniformly continuous, the choice of a
vertex of large weight in the first vector of `F (meanPt A)` is a homomorphism for large `k`.

## References

* M. Wrochna, *On inverse powers of graphs and topological implications of Hedetniemi's conjecture*,
  J. Combin. Theory Ser. B 139 (2019), arXiv:1712.03196, Theorem 1.2.
-/

@[expose] public section

noncomputable section

open Finset AbstractSimplicialComplex

namespace TopComb.GraphPowers

open HomComplex Lovasz Examples

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

/-! ### Uniform distributions -/

section Uniform

variable {V : Type*}

open Classical in
/-- The uniform distribution on a finite set. -/
def unif (S : Finset V) (v : V) : ℝ := if v ∈ S then (S.card : ℝ)⁻¹ else 0

theorem unif_nonneg (S : Finset V) (v : V) : 0 ≤ unif S v := by
  unfold unif
  split_ifs <;> positivity

theorem unif_le_one (S : Finset V) (v : V) : unif S v ≤ 1 := by
  unfold unif
  split_ifs
  · exact Nat.cast_inv_le_one _
  · exact zero_le_one

theorem mem_of_unif_ne_zero {S : Finset V} {v : V} (h : unif S v ≠ 0) : v ∈ S := by
  by_contra hv
  exact h (ite_eq_right hv)

theorem sum_unif [Fintype V] {S : Finset V} (hS : S.Nonempty) : ∑ v, unif S v = 1 := by
  classical
  have h0 : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  simp only [unif, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ h0

/-- The uniform distributions on nested sets differ by at most the difference of the cardinalities:
if the sets are different, this difference is at least one. -/
theorem abs_unif_sub_le {S T : Finset V} (h : S ⊆ T) (v : V) :
    |unif S v - unif T v| ≤ (T.card : ℝ) - S.card := by
  rcases h.eq_or_ssubset with rfl | h'
  · simp
  · have h1 : (S.card : ℝ) + 1 ≤ T.card := by exact_mod_cast card_lt_card h'
    have h2 : |unif S v - unif T v| ≤ 1 := abs_sub_le_iff.mpr
      ⟨by linarith [unif_le_one S v, unif_nonneg T v],
        by linarith [unif_le_one T v, unif_nonneg S v]⟩
    linarith

end Uniform

/-! ### Sequences that are not isolated -/

section NestedSets

variable {V : Type*} {r : V → V → Prop} {ℓ : ℕ} {A B : OmegaVert r ℓ}

/-- The sets of a sequence that is not isolated are nested in steps of two. -/
theorem sets_subset_add_two (h : omegaRel r ℓ A B) {i j : ℕ} (hj : i + 2 * j ≤ ℓ) :
    A.sets i ⊆ A.sets (i + 2 * j) := by
  induction j with
  | zero => exact Subset.rfl
  | succ j ih =>
    refine (ih (by omega)).trans ((h.1 (i + 2 * j) (by omega)).1.trans ?_)
    exact (h.1 (i + 2 * j + 1) (by omega)).2

/-- The sets of a sequence that is not isolated are nonempty. -/
theorem sets_nonempty (h : omegaRel r ℓ A B) {i : ℕ} (hi : i ≤ ℓ) : (A.sets i).Nonempty := by
  rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
  · have := sets_subset_add_two h (i := 0) (j := j) (by omega)
    rw [zero_add] at this
    exact ⟨_, this A.base_mem⟩
  · have := sets_subset_add_two h (i := 1) (j := j) (by omega)
    rw [add_comm] at this
    exact ⟨_, this ((h.1 0 (by omega)).2 B.base_mem)⟩

/-- Two sets of a sequence that is not isolated are completely joined if their indices have
different parity. -/
theorem sets_joined [Std.Symm r] (h : omegaRel r ℓ A B) {i j : ℕ} (hi : i ≤ ℓ) (hj : j ≤ ℓ)
    (hij : i % 2 ≠ j % 2) : ∀ a ∈ A.sets i, ∀ b ∈ A.sets j, r a b := by
  have key {i j : ℕ} (hj : j ≤ ℓ) (hij : i % 2 ≠ j % 2) (hlt : i < j) :
      ∀ a ∈ A.sets i, ∀ b ∈ A.sets j, r a b := fun a ha b hb => by
    obtain ⟨m, rfl⟩ : ∃ m, j = i + 2 * m + 1 := ⟨(j - i - 1) / 2, by omega⟩
    exact A.joined _ a (sets_subset_add_two h (by omega) ha) b hb
  rcases lt_or_gt_of_ne (show i ≠ j from fun h => hij (h ▸ rfl)) with hlt | hlt
  · exact key hj hij hlt
  · exact fun a ha b hb => Std.Symm.symm _ _ (key hi hij.symm hlt b hb a ha)

/-- In a sequence `c₀ ≤ d₀ ≤ c₁ ≤ d₁ ≤ …` of nonnegative numbers the sum of the differences
`d_i - c_i` is at most the last number. -/
theorem sum_sub_le_of_interlacing {c d : ℕ → ℝ} (h0 : 0 ≤ c 0) (k : ℕ)
    (hdc : ∀ i < k, d i ≤ c (i + 1)) : ∑ i ∈ range (k + 1), (d i - c i) ≤ d k := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    rw [sum_range_succ]
    have h1 := ih fun i hi => hdc i (by omega)
    have h2 := hdc k (by omega)
    linarith

end NestedSets

/-! ### The point of a sequence -/

section MeanPoint

variable {V : Type} [Fintype V] {r : V → V → Prop} [Std.Symm r] {k : ℕ}

/-- The two mean values of the uniform distributions on the sets of even and of odd index. -/
def meanVec (A : OmegaVert r (2 * k + 1)) (j : Fin 2) (v : V) : ℝ :=
  ((k : ℝ) + 1)⁻¹ * ∑ i ∈ range (k + 1), unif (A.sets (2 * i + j)) v

theorem meanVec_mem {A B : OmegaVert r (2 * k + 1)} (h : omegaRel r _ A B) :
    meanVec A ∈ homRelSet (⊤ : SimpleGraph (Fin (0 + 2))).Adj r := by
  refine ⟨fun j v => mul_nonneg (by positivity) (sum_nonneg fun i _ => unif_nonneg _ v),
    fun j => ?_, fun a b hab u w hu hw => ?_⟩
  · simp only [meanVec]
    rw [← mul_sum, sum_comm, sum_congr rfl fun i hi => sum_unif (sets_nonempty h
      (show 2 * i + (j : ℕ) ≤ 2 * k + 1 by have := mem_range.mp hi; omega))]
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    simp [this]
  · obtain ⟨i, hi, hi'⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hu)
    obtain ⟨j, hj, hj'⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hw)
    have hab' : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
    have := mem_range.mp hi
    have := mem_range.mp hj
    exact sets_joined h (by omega) (by omega) (by omega) u (mem_of_unif_ne_zero hi') w
      (mem_of_unif_ne_zero hj')

/-- The point of `Hom(K₂, r)` that is given by a sequence that is not isolated. -/
def meanPt {A B : OmegaVert r (2 * k + 1)} (h : omegaRel r _ A B) :
    HomInv (swapInvolution 0) r := HomSp.mk (meanVec A) (meanVec_mem h)

omit [Std.Symm r] in
theorem abs_meanVec_sub_le {A B : OmegaVert r (2 * k + 1)} (h : omegaRel r _ A B) (v : V) :
    |meanVec A 0 v - meanVec B 1 v| ≤ Fintype.card V / ((k : ℝ) + 1) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  simp only [meanVec]
  rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hk), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hk).le
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun i hi => abs_unif_sub_le (h.1 (2 * i) ?_).1 v).trans ?_
  · have := mem_range.mp hi
    omega
  · refine (sum_sub_le_of_interlacing (c := fun i => ((A.sets (2 * i)).card : ℝ))
      (d := fun i => ((B.sets (2 * i + 1)).card : ℝ)) (Nat.cast_nonneg _) k fun i hi => ?_).trans ?_
    · exact Nat.cast_le.mpr (card_le_card (h.1 (2 * i + 1) (by omega)).2)
    · exact Nat.cast_le.mpr (card_le_univ _)

/-- **The points of adjacent sequences are close up to the involution**: the distance is at most
`|V| / (k + 1)`. -/
theorem abs_meanPt_sub_le {A B : OmegaVert r (2 * k + 1)} (h : omegaRel r _ A B)
    (h' : omegaRel r _ B A) (j : Fin 2) (v : V) :
    |(meanPt h).pt j v - ((-1 : ℤˣ) • meanPt h').pt j v| ≤ Fintype.card V / ((k : ℝ) + 1) := by
  rw [HomInv.pt_neg_one_smul]
  fin_cases j
  · exact abs_meanVec_sub_le h v
  · rw [abs_sub_comm]
    exact abs_meanVec_sub_le h' v

end MeanPoint

/-! ### The approximation theorem -/

section Approximation

variable {V W : Type}

/-- **The approximation theorem for `Hom(K₂, ·)`.** An equivariant map `Hom(K₂, G) → Hom(K₂, H)`
gives homomorphisms `Ω_{2ℓ+1}(G) → H` for all sufficiently large `ℓ`. -/
theorem exists_forall_nonempty_hom_of_homInv [Fintype V] [Fintype W] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (F : EquivariantMap ℤˣ (HomInv (swapInvolution 0) G.Adj) (HomInv (swapInvolution 0) H.Adj)) :
    ∃ ℓ₀, ∀ ℓ ≥ ℓ₀, Nonempty (omegaGraph G ℓ →g H) := by
  classical
  have hW : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  -- uniform continuity
  let Φ : homRelSet (⊤ : SimpleGraph (Fin (0 + 2))).Adj G.Adj → Fin (0 + 2) → W → ℝ :=
    fun x => (F x).pt
  have : CompactSpace (homRelSet (⊤ : SimpleGraph (Fin (0 + 2))).Adj G.Adj) :=
    HomSp.instCompactSpace (r := (⊤ : SimpleGraph (Fin (0 + 2))).Adj) (s := G.Adj)
  have hΦ : UniformContinuous Φ := CompactSpace.uniformContinuous_of_continuous
    ((HomInv.continuous_pt _).comp F.continuous)
  obtain ⟨δ, hδ, hΦδ⟩ := Metric.uniformContinuous_iff.mp hΦ (Fintype.card W : ℝ)⁻¹ (inv_pos.mpr hW)
  obtain ⟨k, hk⟩ := exists_nat_gt ((Fintype.card V : ℝ) / δ)
  have hk' : (Fintype.card V : ℝ) / ((k : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hk
    nlinarith
  -- a colour of large weight in the first vector
  have hex (x : HomInv (swapInvolution 0) H.Adj) :
      ∃ w, (Fintype.card W : ℝ)⁻¹ ≤ x.pt 0 w := by
    by_contra! hlt
    have h1 : ∑ w, x.pt 0 w = 1 := HomSp.sum_pt (HomInv.toHomSp _ x) 0
    have h2 := sum_lt_sum_of_nonempty univ_nonempty fun w (_ : w ∈ univ) => hlt w
    rw [h1, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hW.ne'] at h2
    exact lt_irrefl _ h2
  choose c hc using hex
  let f (A : OmegaVert G.Adj (2 * k + 1)) : W :=
    if h : ∃ B, omegaRel G.Adj _ A B then c (F (meanPt h.choose_spec)) else Classical.arbitrary W
  have hf : ∀ A B, omegaRel G.Adj (2 * k + 1) A B → H.Adj (f A) (f B) := fun A B hAB => by
    have hA : ∃ B, omegaRel G.Adj _ A B := ⟨B, hAB⟩
    have hB : ∃ A, omegaRel G.Adj _ B A := ⟨A, Std.Symm.symm _ _ hAB⟩
    have hfA : f A = c (F (meanPt hAB)) := dite_eq_left hA
    have hfB : f B = c (F (meanPt (Std.Symm.symm _ _ hAB))) := dite_eq_left hB
    set x := meanPt hAB
    set y := meanPt (Std.Symm.symm _ _ hAB : omegaRel G.Adj _ B A)
    rw [hfA, hfB]
    have hd : dist (Φ x) (Φ ((-1 : ℤˣ) • y : HomInv (swapInvolution 0) G.Adj)) <
        (Fintype.card W : ℝ)⁻¹ := by
      refine hΦδ ((dist_pi_lt_iff hδ).mpr fun j => (dist_pi_lt_iff hδ).mpr fun v => ?_)
      exact (abs_meanPt_sub_le hAB (Std.Symm.symm _ _ hAB) j v).trans_lt hk'
    have hd' := (dist_pi_lt_iff (inv_pos.mpr hW)).mp
      ((dist_pi_lt_iff (inv_pos.mpr hW)).mp hd 1) (c (F y))
    have hΦy : Φ ((-1 : ℤˣ) • y : HomInv (swapInvolution 0) G.Adj) 1 (c (F y)) =
        (F y).pt 0 (c (F y)) := by
      change (F ((-1 : ℤˣ) • y)).pt 1 (c (F y)) = _
      rw [F.map_smul, HomInv.pt_neg_one_smul]
      rfl
    rw [hΦy, Real.dist_eq] at hd'
    have h1 : (F x).pt 1 (c (F y)) ≠ 0 := by
      intro h0
      have : |Φ x 1 (c (F y)) - (F y).pt 0 (c (F y))| = (F y).pt 0 (c (F y)) := by
        rw [show Φ x 1 (c (F y)) = 0 from h0, zero_sub, abs_neg]
        exact abs_of_nonneg (HomSp.pt_nonneg _ _ _)
      rw [this] at hd'
      exact absurd (hc (F y)) (not_le.mpr hd')
    have h0 : (F x).pt 0 (c (F x)) ≠ 0 := ((inv_pos.mpr hW).trans_le (hc (F x))).ne'
    exact HomSp.rel (HomInv.toHomSp _ (F x)) (show (0 : Fin 2) ≠ 1 by decide) h0 h1
  refine ⟨2 * k + 1, fun ℓ hℓ => ?_⟩
  obtain ⟨t⟩ := omegaRel.nonempty_hom_of_le (r := G.Adj) hℓ
  exact ⟨⟨fun A => f (t A), fun h => hf _ _ (t.map_rel h)⟩⟩

/-- **The approximation theorem.** Let `G` and `H` be finite graphs, and let `H` have a vertex. An
equivariant map `B(G) → B(H)` of the box complexes gives homomorphisms `Ω_{2ℓ+1}(G) → H` for all
sufficiently large `ℓ`. This is Theorem 1.2 of M. Wrochna, *On inverse powers of graphs and
topological implications of Hedetniemi's conjecture*, arXiv:1712.03196. (If `H` has no vertex and
`G` has vertices but no edge, the empty map is an equivariant map, but there is no homomorphism.) -/
theorem exists_forall_nonempty_hom_omegaGraph [Finite V] [Finite W] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (F : EquivariantMap ℤˣ (boxComplex G).Realization (boxComplex H).Realization) :
    ∃ ℓ₀, ∀ ℓ ≥ ℓ₀, Nonempty (omegaGraph G ℓ →g H) := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  obtain ⟨e₁⟩ := nonempty_equivariantHomotopyEquiv_homInv_boxComplex G
  obtain ⟨e₂⟩ := nonempty_equivariantHomotopyEquiv_homInv_boxComplex H
  exact exists_forall_nonempty_hom_of_homInv (e₂.invFun.comp (F.comp e₁.toFun))

/-- **Equivariant maps of box complexes and homomorphisms**: for finite graphs `G` and `H`, where
`H` has a vertex, there is an equivariant map `B(G) → B(H)` if and only if there is a homomorphism
`Ω_{2ℓ+1}(G) → H` for some `ℓ`. -/
theorem nonempty_equivariantMap_boxComplex_iff [Finite V] [Finite W] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} :
    Nonempty (EquivariantMap ℤˣ (boxComplex G).Realization (boxComplex H).Realization) ↔
      ∃ ℓ, Nonempty (omegaGraph G ℓ →g H) := by
  refine ⟨fun ⟨F⟩ => ?_, fun ⟨ℓ, ⟨f⟩⟩ => ?_⟩
  · obtain ⟨ℓ, h⟩ := exists_forall_nonempty_hom_omegaGraph F
    exact ⟨ℓ, h ℓ le_rfl⟩
  · obtain ⟨e⟩ := nonempty_equivariantHomotopyEquiv_boxComplex_omegaGraph G ℓ
    exact ⟨(boxEquivariantMap f).comp e.invFun⟩

/-- If the index of `B(G)` is at most `d`, then `Ω_{2ℓ+1}(G)` has a proper colouring with `d + 2`
colours for all sufficiently large `ℓ`. -/
theorem exists_forall_colorable_omegaGraph [Finite V] {G : SimpleGraph V} {d : ℕ}
    (h : Z2.IndexLE (boxComplex G).Realization d) :
    ∃ ℓ₀, ∀ ℓ ≥ ℓ₀, (omegaGraph G ℓ).Colorable (d + 2) := by
  have h2 : (SimpleGraph.kneserGraph (Fin (d + 2 * 1)) 1).Colorable (d + 2) :=
    (SimpleGraph.colorable_kneserGraph_fin le_rfl (by omega)).mono (by omega)
  obtain ⟨u, hu, hodd⟩ := h
  obtain ⟨v, hv⟩ := (coindexGE_boxComplex_kneserGraph (d := d) (k := 1) le_rfl).map
    (boxEquivariantMap h2.some)
  let u' : C((boxComplex G).Realization, Sphere d) :=
    ⟨fun x => ⟨u x, mem_sphere_zero_iff_norm.mpr (hu x)⟩, u.continuous.subtype_mk _⟩
  have hu' (x) : u' ((-1 : ℤˣ) • x) = -u' x := Subtype.ext (hodd x)
  exact exists_forall_nonempty_hom_omegaGraph (H := (⊤ : SimpleGraph (Fin (d + 2))))
    (HomInv.equivariantMap (v.comp u') fun x => by
      rw [ContinuousMap.comp_apply, hu', hv, ContinuousMap.comp_apply])

end Approximation

end TopComb.GraphPowers
