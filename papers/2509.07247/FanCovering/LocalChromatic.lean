module

public import FanCovering.LabelingComplex
public import FanCovering.Cyclic
public import TopComb.Index.BoxCone
public import TopComb.AntipodalCoincidence.Rainbow

@[expose] public section

/-!
# The box complex `B(G)`: Remark 4.1 and Theorem 4.8

A point of the box complex `B(G)` has its two signed halves completely joined in `G`, and each
nonempty half has a common neighbor. From a `ℤ/2`-map `g : Sᵈ → B(G)` we build a `ℤ/2`-map
`f : Sᵈ → B₀(G)` whose two halves both carry the weight `1/2` (`exists_balanced_map`). Before
normalization, a vertex `v` gets on the `+1` half the weight
`max(p(v, +1) − θ, 0) + max(N − 3/4, 0) · max(θ − ∑_{w ≁ v} p(w, −1), 0)`, where `N` is the weight
of the `−1` half of the point `p` of `B(G)`; for `θ = 1/(8n)` some vertex gets a positive weight,
and the vertices of positive weight on the two halves are adjacent. The points of `B₀(G)` whose
halves both carry the weight `1/2` form a copy of the Hom complex `Hom(K₂, G)`.

* Remark 4.1 (the consequence stated there): suspending `f` gives a `ℤ/2`-map
  `S^{d+1} → B₀(G)` (`remark_4_1`), with the masses of `TopComb.BoxComplex.radialPart`.
* Theorem 4.8 (Simonyi–Tardos–Vrećica): the sets of points of `Sᵈ` where a color carries the
  weight at least `1/(2n)` on the `+1` half of `f` are closed, cover `Sᵈ` and contain no pair of
  antipodes; by the theorem of Chase, Chornomaz, Moran and Yehudayoff
  (`TopComb.AntipodalCoincidence.exists_common_point_of_antipodeFree_cover`), `⌊d/2⌋ + 2` of
  them meet, and a vertex of the `−1` half at the common point sees all these colors.
-/

noncomputable section

open Set TopComb TopComb.Examples

namespace FanCovering

namespace BoxB

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The conditions on the barycentric coordinates `q` of a point of `B(G)` that are used here:
nonnegative with sum `1`, the two halves completely joined, each nonempty half with a common
neighbor. -/
structure IsBoxPoint (G : SimpleGraph V) (q : V ⊕ V → ℝ) : Prop where
  nonneg : ∀ l, 0 ≤ q l
  sum_eq : ∑ l, q l = 1
  adj : ∀ v w, q (.inl v) ≠ 0 → q (.inr w) ≠ 0 → G.Adj v w
  left_nbr : (∃ v, q (.inl v) ≠ 0) → ∃ u, ∀ v, q (.inl v) ≠ 0 → G.Adj u v
  right_nbr : (∃ w, q (.inr w) ≠ 0) → ∃ u, ∀ w, q (.inr w) ≠ 0 → G.Adj u w

theorem IsBoxPoint.swap {q : V ⊕ V → ℝ} (h : IsBoxPoint G q) : IsBoxPoint G (q ∘ Sum.swap) where
  nonneg l := h.nonneg _
  sum_eq := by
    rw [← h.sum_eq]
    exact Equiv.sum_comp (Equiv.sumComm V V) q
  adj v w hv hw := (h.adj w v hw hv).symm
  left_nbr := h.right_nbr
  right_nbr := h.left_nbr

open AbstractSimplicialComplex in
/-- The barycentric coordinates of a point of the realization of `B(G)`. -/
theorem isBoxPoint_realization (hG : ∀ v, ∃ w, G.Adj v w) (y : (boxComplex G hG).Realization) :
    IsBoxPoint G fun l => y.1 l := by
  obtain ⟨-, hl, hr, hadj⟩ := support_mem _ y
  have hL : ∀ v, y.1 (.inl v) ≠ 0 → v ∈ y.1.support.toLeft := fun v hv =>
    Finset.mem_toLeft.2 (Finsupp.mem_support_iff.2 hv)
  have hR : ∀ v, y.1 (.inr v) ≠ 0 → v ∈ y.1.support.toRight := fun v hv =>
    Finset.mem_toRight.2 (Finsupp.mem_support_iff.2 hv)
  refine ⟨fun l => Realization.nonneg _ y l, ?_, fun v w hv hw => hadj v (hL v hv) w (hR w hw),
    ?_, ?_⟩
  · have h := Realization.sum_eq_one _ y
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h
  · rintro ⟨v, hv⟩
    rcases hl with h | h
    · exact absurd (h ▸ hL v hv) (Finset.notMem_empty v)
    · obtain ⟨-, u, hu⟩ := mem_neighborhoodComplex.mp h
      exact ⟨u, fun v' hv' => hu v' (hL v' hv')⟩
  · rintro ⟨v, hv⟩
    rcases hr with h | h
    · exact absurd (h ▸ hR v hv) (Finset.notMem_empty v)
    · obtain ⟨-, u, hu⟩ := mem_neighborhoodComplex.mp h
      exact ⟨u, fun v' hv' => hu v' (hR v' hv')⟩

/-- The threshold `θ = 1/(8n)`, `n = |V|`. -/
def thr (V : Type*) [Fintype V] : ℝ := 1 / (8 * Fintype.card V)

theorem thr_nonneg : 0 ≤ thr V := by unfold thr; positivity

/-- The weight of the `−1` half. -/
def rightMass (q : V ⊕ V → ℝ) : ℝ := ∑ w, q (.inr w)

open scoped Classical

/-- The weight of the vertex `v` on the `+1` half of the balanced point. -/
def shoreWeight (G : SimpleGraph V) (q : V ⊕ V → ℝ) (v : V) : ℝ :=
  max (q (.inl v) - thr V) 0 + max (rightMass q - 3 / 4) 0 *
    max (thr V - ∑ w ∈ Finset.univ.filter (fun w => ¬ G.Adj v w), q (.inr w)) 0

theorem shoreWeight_nonneg (q : V ⊕ V → ℝ) (v : V) : 0 ≤ shoreWeight G q v :=
  add_nonneg (le_max_right _ _) (mul_nonneg (le_max_right _ _) (le_max_right _ _))

theorem continuous_shoreWeight (v : V) : Continuous fun q : V ⊕ V → ℝ => shoreWeight G q v := by
  unfold shoreWeight rightMass
  fun_prop

theorem sum_inl_add_rightMass (q : V ⊕ V → ℝ) : ∑ v, q (.inl v) + rightMass q = ∑ l, q l :=
  (Fintype.sum_sum_type q).symm

/-- A positive weight on the `+1` half comes from a large coordinate `p(v, +1)`, or from a
heavy `−1` half with little weight off the neighborhood of `v`. -/
theorem shoreWeight_pos_cases {q : V ⊕ V → ℝ} {v : V} (h : 0 < shoreWeight G q v) :
    thr V < q (.inl v) ∨ (3 / 4 < rightMass q ∧
      ∑ w ∈ Finset.univ.filter (fun w => ¬ G.Adj v w), q (.inr w) < thr V) := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have e1 : max (q (.inl v) - thr V) 0 = 0 := max_eq_right (by linarith)
  have e2 : max (rightMass q - 3 / 4) 0 *
      max (thr V - ∑ w ∈ Finset.univ.filter (fun w => ¬ G.Adj v w), q (.inr w)) 0 = 0 := by
    rcases le_or_gt (rightMass q) (3 / 4) with h | h
    · rw [show max (rightMass q - 3 / 4) 0 = 0 from max_eq_right (by linarith), zero_mul]
    · rw [show max (thr V - ∑ w ∈ Finset.univ.filter (fun w => ¬ G.Adj v w), q (.inr w)) 0 = 0
        from max_eq_right (by linarith [h2 h]), mul_zero]
  have : shoreWeight G q v = 0 := by
    unfold shoreWeight
    convert (show (0 : ℝ) + 0 = 0 by simp) using 2
  linarith

theorem card_pos_of_isBoxPoint {q : V ⊕ V → ℝ} (h : IsBoxPoint G q) : 0 < Fintype.card V := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have := h.sum_eq
    simp at this
  · exact Fintype.card_pos

/-- Every point of `B(G)` has a vertex of positive weight on the `+1` half. -/
theorem exists_shoreWeight_pos {q : V ⊕ V → ℝ} (h : IsBoxPoint G q) :
    ∃ v, 0 < shoreWeight G q v := by
  classical
  have hn := card_pos_of_isBoxPoint h
  have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hthr : 0 < thr V := by unfold thr; positivity
  rcases lt_or_ge (3 / 4) (rightMass q) with hN | hN
  · obtain ⟨w₀, hw₀⟩ : ∃ w, q (.inr w) ≠ 0 := by
      by_contra hc
      push Not at hc
      have : rightMass q = 0 := Finset.sum_eq_zero fun w _ => hc w
      linarith
    obtain ⟨u, hu⟩ := h.right_nbr ⟨w₀, hw₀⟩
    have hs : ∑ w ∈ Finset.univ.filter (fun w => ¬ G.Adj u w), q (.inr w) = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      by_contra hq
      exact (Finset.mem_filter.1 hw).2 (hu w hq)
    refine ⟨u, ?_⟩
    have e3 : max (thr V - ∑ w ∈ Finset.univ.filter (fun w => ¬ G.Adj u w), q (.inr w)) 0 =
        thr V := by
      rw [hs, sub_zero]
      exact max_eq_left hthr.le
    have e4 : max (rightMass q - 3 / 4) 0 = rightMass q - 3 / 4 := max_eq_left (by linarith)
    unfold shoreWeight
    rw [e3, e4]
    have := le_max_right (q (.inl u) - thr V) 0
    nlinarith [mul_pos (sub_pos.2 hN) hthr]
  · have hsum := sum_inl_add_rightMass q
    rw [h.sum_eq] at hsum
    have : Nonempty V := Fintype.card_pos_iff.1 hn
    obtain ⟨v, -, hv⟩ : ∃ v ∈ (Finset.univ : Finset V),
        (fun _ => 1 / (4 * (Fintype.card V : ℝ))) v ≤ q (.inl v) := by
      refine Finset.exists_le_of_sum_le Finset.univ_nonempty ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have : (Fintype.card V : ℝ) * (1 / (4 * (Fintype.card V : ℝ))) = 1 / 4 := by
        field_simp
      rw [this]
      linarith
    refine ⟨v, ?_⟩
    have h1 : 0 < q (.inl v) - thr V := by
      have : thr V < 1 / (4 * (Fintype.card V : ℝ)) := by
        unfold thr
        apply one_div_lt_one_div_of_lt <;> nlinarith
      simp only at hv
      linarith
    unfold shoreWeight
    rw [max_eq_left h1.le]
    have := mul_nonneg (le_max_right (rightMass q - 3 / 4) 0)
      (le_max_right (thr V - ∑ w ∈ Finset.univ.filter (fun w => ¬ G.Adj v w), q (.inr w)) 0)
    linarith

/-- Vertices of positive weight on the two halves are adjacent. -/
theorem adj_of_shoreWeight_pos {q : V ⊕ V → ℝ} (h : IsBoxPoint G q) {v w : V}
    (hv : 0 < shoreWeight G q v) (hw : 0 < shoreWeight G (q ∘ Sum.swap) w) : G.Adj v w := by
  classical
  have h0 := thr_nonneg (V := V)
  have hsum := sum_inl_add_rightMass q
  rw [h.sum_eq] at hsum
  have hw' := shoreWeight_pos_cases hw
  simp only [Function.comp_apply, Sum.swap_inl, Sum.swap_inr, rightMass] at hw'
  rcases shoreWeight_pos_cases hv with hv | ⟨hN, hS⟩ <;>
    rcases hw' with hw | ⟨hP, hT⟩
  · exact h.adj v w (by linarith) (by linarith)
  · by_contra hvw
    have hmem : v ∈ Finset.univ.filter (fun u => ¬ G.Adj w u) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h' => hvw h'.symm⟩
    have := Finset.single_le_sum (f := fun u => q (.inl u)) (fun u _ => h.nonneg _) hmem
    linarith
  · by_contra hvw
    have hmem : w ∈ Finset.univ.filter (fun u => ¬ G.Adj v u) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hvw⟩
    have := Finset.single_le_sum (f := fun u => q (.inr u)) (fun u _ => h.nonneg _) hmem
    linarith
  · unfold rightMass at hsum hN
    linarith

/-- The balanced point: the weights of the two halves, each normalized to `1/2`. -/
def balanced (G : SimpleGraph V) (q : V ⊕ V → ℝ) : V ⊕ V → ℝ :=
  Sum.elim (fun v => shoreWeight G q v / (2 * ∑ u, shoreWeight G q u))
    (fun v => shoreWeight G (q ∘ Sum.swap) v / (2 * ∑ u, shoreWeight G (q ∘ Sum.swap) u))

theorem sum_shoreWeight_pos {q : V ⊕ V → ℝ} (h : IsBoxPoint G q) :
    0 < ∑ u, shoreWeight G q u := by
  obtain ⟨v, hv⟩ := exists_shoreWeight_pos h
  exact lt_of_lt_of_le hv (Finset.single_le_sum (fun u _ => shoreWeight_nonneg q u)
    (Finset.mem_univ v))

theorem sum_balanced_inl {q : V ⊕ V → ℝ} (h : IsBoxPoint G q) :
    ∑ v, balanced G q (.inl v) = 1 / 2 := by
  have hp := sum_shoreWeight_pos h
  simp only [balanced, Sum.elim_inl, ← Finset.sum_div]
  field_simp

theorem balanced_swap (q : V ⊕ V → ℝ) : balanced G (q ∘ Sum.swap) = balanced G q ∘ Sum.swap := by
  have hq : (q ∘ Sum.swap) ∘ Sum.swap = q := by
    funext l
    simp
  funext l
  rcases l with v | v <;> simp [balanced, hq]

theorem balanced_mem {q : V ⊕ V → ℝ} (h : IsBoxPoint G q) :
    balanced G q ∈ FlagComplex.points (BoxComplex.graph G) := by
  have hp := sum_shoreWeight_pos h
  have hp' := sum_shoreWeight_pos h.swap
  refine ⟨⟨fun l => ?_, ?_⟩, fun l m hl hm => ?_⟩
  · rcases l with v | v
    · exact div_nonneg (shoreWeight_nonneg _ _) (by positivity)
    · exact div_nonneg (shoreWeight_nonneg _ _) (by positivity)
  · rw [Fintype.sum_sum_type, sum_balanced_inl h]
    have := sum_balanced_inl h.swap
    rw [balanced_swap] at this
    simp only [Function.comp_apply, Sum.swap_inl] at this
    rw [this]
    norm_num
  · have hpos : ∀ q' : V ⊕ V → ℝ, IsBoxPoint G q' → ∀ v,
        shoreWeight G q' v / (2 * ∑ u, shoreWeight G q' u) ≠ 0 → 0 < shoreWeight G q' v :=
      fun q' _ v hv => lt_of_le_of_ne (shoreWeight_nonneg _ _) (Ne.symm (left_ne_zero_of_mul hv))
    rcases l with v | v <;> rcases m with w | w
    · exact trivial
    · exact adj_of_shoreWeight_pos h (hpos q h v hl) (hpos _ h.swap w hm)
    · exact (adj_of_shoreWeight_pos h (hpos q h w hm) (hpos _ h.swap v hl)).symm
    · exact trivial

variable (hG : ∀ v, ∃ w, G.Adj v w)

/-- **A `ℤ/2`-map into the balanced part of `B₀(G)`.** A `ℤ/2`-map `Sⁿ → B(G)` gives a
`ℤ/2`-map `f : Sⁿ → B₀(G)` whose `+1` half carries the weight `1/2` at every point; the vertices
of the two halves of `f(x)` are completely joined in `G`. -/
theorem exists_balanced_map {n : ℕ} (g : C(Sphere n, (boxComplex G hG).Realization))
    (hg : ∀ y l, (g (-y)).1 l = (g y).1 l.swap) :
    ∃ f : C(Sphere n, FlagComplex.points (BoxComplex.graph G)),
      (∀ x, f (-x) = BoxComplex.involution G (f x)) ∧ ∀ x, ∑ v, (f x).1 (.inl v) = 1 / 2 := by
  set q : Sphere n → V ⊕ V → ℝ := fun x l => (g x).1 l
  have hqc : Continuous q := (AbstractSimplicialComplex.continuous_realization_coe _).comp
    g.continuous
  have hqb : ∀ x, IsBoxPoint G (q x) := fun x => isBoxPoint_realization hG (g x)
  have hqneg : ∀ x, q (-x) = q x ∘ Sum.swap := fun x => funext fun l => hg x l
  have hcont : Continuous fun x => balanced G (q x) := by
    refine continuous_pi fun l => ?_
    rcases l with v | v
    · refine ((continuous_shoreWeight v).comp hqc).div ?_ fun x => (by
        have := sum_shoreWeight_pos (hqb x); positivity)
      exact continuous_const.mul
        (continuous_finsetSum _ fun u _ => (continuous_shoreWeight u).comp hqc)
    · have hqs : Continuous fun x => q x ∘ Sum.swap :=
        continuous_pi fun l => (continuous_apply _).comp hqc
      refine ((continuous_shoreWeight v).comp hqs).div ?_ fun x => (by
        have := sum_shoreWeight_pos (hqb x).swap; positivity)
      exact continuous_const.mul
        (continuous_finsetSum _ fun u _ => (continuous_shoreWeight u).comp hqs)
  refine ⟨⟨fun x => ⟨balanced G (q x), balanced_mem (hqb x)⟩, hcont.subtype_mk _⟩,
    fun x => Subtype.ext ?_, fun x => sum_balanced_inl (hqb x)⟩
  change balanced G (q (-x)) = balanced G (q x) ∘ Signed.flip V
  rw [hqneg, balanced_swap]
  rfl

end BoxB

open BoxB

variable {V : Type*} [Fintype V]

/-- The weight `‖y‖/2` of the `+1` half of `‖y‖ f(y/‖y‖)` for a balanced `f`. -/
theorem sum_radialPart_inl {G : SimpleGraph V} {n : ℕ}
    {f : Sphere n → FlagComplex.points (BoxComplex.graph G)}
    (hf : ∀ x, ∑ v, (f x).1 (.inl v) = 1 / 2) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ v, BoxComplex.radialPart f y (.inl v) = ‖y‖ / 2 := by
  by_cases h : 0 < ‖y‖
  · rw [BoxComplex.radialPart_of_pos f h]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf]
    ring
  · rw [BoxComplex.radialPart_of_not_pos f h]
    simp only [Pi.zero_apply, Finset.sum_const_zero]
    rw [le_antisymm (not_lt.mp h) (norm_nonneg _)]
    norm_num

/-- The unnormalized point of `B₀(G)` over `(y, s)`: `(‖y‖ ± s)⁺ ‖y‖ f(y/‖y‖)` on the two
halves, and `(±s − ‖y‖)⁺` on every vertex of the `±1` half. -/
def suspMass {G : SimpleGraph V} {n : ℕ} (f : Sphere n → FlagComplex.points (BoxComplex.graph G))
    (y : EuclideanSpace ℝ (Fin (n + 1))) (s : ℝ) : V ⊕ V → ℝ :=
  Sum.elim (fun v => max (‖y‖ + s) 0 * BoxComplex.radialPart f y (.inl v) + max (s - ‖y‖) 0)
    (fun v => max (‖y‖ - s) 0 * BoxComplex.radialPart f y (.inr v) + max (-s - ‖y‖) 0)

theorem suspMass_nonneg {G : SimpleGraph V} {n : ℕ}
    (f : Sphere n → FlagComplex.points (BoxComplex.graph G)) (y : EuclideanSpace ℝ (Fin (n + 1)))
    (s : ℝ) (l : V ⊕ V) : 0 ≤ suspMass f y s l := by
  rcases l with v | v
  · exact add_nonneg (mul_nonneg (le_max_right _ _) (BoxComplex.radialPart_nonneg f y _))
      (le_max_right _ _)
  · exact add_nonneg (mul_nonneg (le_max_right _ _) (BoxComplex.radialPart_nonneg f y _))
      (le_max_right _ _)

theorem sum_suspMass_pos {G : SimpleGraph V} [Nonempty V] {n : ℕ}
    {f : Sphere n → FlagComplex.points (BoxComplex.graph G)}
    (hf : ∀ x, ∑ v, (f x).1 (.inl v) = 1 / 2) (hodd : ∀ x, f (-x) = BoxComplex.involution G (f x))
    (y : EuclideanSpace ℝ (Fin (n + 1))) (s : ℝ) (hys : 0 < ‖y‖ + |s|) :
    0 < ∑ l, suspMass f y s l := by
  have hL := sum_radialPart_inl hf y
  have hR : ∑ v, BoxComplex.radialPart f y (.inr v) = ‖y‖ / 2 := by
    have h' := sum_radialPart_inl hf (-y)
    rw [norm_neg] at h'
    rw [← h']
    exact Finset.sum_congr rfl fun v _ => (BoxComplex.radialPart_neg hodd y (.inl v)).symm
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_sum_type]
  simp only [suspMass, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib, ← Finset.mul_sum, hL,
    hR, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hy := norm_nonneg y
  have a1 := le_max_right (‖y‖ + s) 0
  have a2 := le_max_right (‖y‖ - s) 0
  have a3 := le_max_right (s - ‖y‖) 0
  have a4 := le_max_right (-s - ‖y‖) 0
  rcases lt_or_ge ‖y‖ s with h | h
  · have : 0 < max (s - ‖y‖) 0 := lt_max_of_lt_left (by linarith)
    nlinarith
  rcases lt_or_ge ‖y‖ (-s) with h' | h'
  · have : 0 < max (-s - ‖y‖) 0 := lt_max_of_lt_left (by linarith)
    nlinarith
  have hy0 : 0 < ‖y‖ := by
    rcases abs_cases s with ⟨hs, -⟩ | ⟨hs, -⟩ <;> linarith
  rw [max_eq_left (by linarith : 0 ≤ ‖y‖ + s), max_eq_left (by linarith : 0 ≤ ‖y‖ - s)]
  nlinarith

/-- **Remark 4.1**, the consequence stated there: if there is a `ℤ/2`-map `Sᵈ → B(G)`, then there
is a `ℤ/2`-map `S^{d+1} → B₀(G)`. Here `G` has no isolated vertices (`hG`), the map `g` into the
realization of `B(G)` is equivariant in barycentric coordinates, and `B₀(G)` is the library's box
complex `TopComb.BoxComplex.graph`. -/
theorem remark_4_1 {G : SimpleGraph V} (hG : ∀ v, ∃ w, G.Adj v w) {n : ℕ}
    (g : C(Sphere n, (boxComplex G hG).Realization))
    (hg : ∀ y l, (g (-y)).1 l = (g y).1 l.swap) :
    CoindexGE (BoxComplex.involution G) (n + 1) := by
  classical
  obtain ⟨f, hodd, hf⟩ := exists_balanced_map hG g hg
  have hV : Nonempty V := by
    have hx : Nonempty (Sphere n) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    have := hf hx.some
    rcases isEmpty_or_nonempty V with h | h
    · simp at this
    · exact h
  set y : Sphere (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := fun x => BoxComplex.headPart x.val
  set s : Sphere (n + 1) → ℝ := fun x => x.val (Fin.last _)
  have hD : ∀ x, 0 < ∑ l, suspMass f (y x) (s x) l := fun x =>
    sum_suspMass_pos hf hodd (y x) (s x) (BoxComplex.head_last_ne_zero x)
  let P : Sphere (n + 1) → V ⊕ V → ℝ := fun x l =>
    suspMass f (y x) (s x) l / ∑ l', suspMass f (y x) (s x) l'
  have hy : Continuous y := BoxComplex.continuous_headPart.comp continuous_subtype_val
  have hs : Continuous s := by fun_prop
  have hR := BoxComplex.continuous_radialPart f.continuous
  have hM : ∀ l, Continuous fun x => suspMass f (y x) (s x) l := by
    rintro (v | v)
    · exact (((continuous_norm.comp hy).add hs).max continuous_const).mul
        ((continuous_apply (Sum.inl v : V ⊕ V)).comp (hR.comp hy)) |>.add
        ((hs.sub (continuous_norm.comp hy)).max continuous_const)
    · exact (((continuous_norm.comp hy).sub hs).max continuous_const).mul
        ((continuous_apply (Sum.inr v : V ⊕ V)).comp (hR.comp hy)) |>.add
        ((hs.neg.sub (continuous_norm.comp hy)).max continuous_const)
  have hPc : Continuous P := continuous_pi fun l =>
    (hM l).div (continuous_finsetSum _ fun l' _ => hM l') fun x => (hD x).ne'
  have hPmem : ∀ x, P x ∈ FlagComplex.points (BoxComplex.graph G) := by
    intro x
    have hx := hD x
    refine ⟨⟨fun l => div_nonneg (suspMass_nonneg f _ _ l) hx.le, ?_⟩, fun l m hl hm => ?_⟩
    · simp only [P, ← Finset.sum_div]
      exact div_self hx.ne'
    · have hl' := (div_ne_zero_iff.mp hl).1
      have hm' := (div_ne_zero_iff.mp hm).1
      -- a vertex of each half: the masses `(±s − ‖y‖)⁺` vanish
      have key : ∀ v w, suspMass f (y x) (s x) (.inl v) ≠ 0 →
          suspMass f (y x) (s x) (.inr w) ≠ 0 → G.Adj v w := by
        intro v w hv hw
        simp only [suspMass, Sum.elim_inl, Sum.elim_inr] at hv hw
        set r := ‖y x‖
        set t := s x
        have hr := norm_nonneg (y x)
        rcases lt_or_ge r t with h1 | h1
        · rw [max_eq_right (by linarith : r - t ≤ 0), max_eq_right (by linarith : -t - r ≤ 0),
            zero_mul, add_zero] at hw
          exact absurd rfl hw
        rcases lt_or_ge r (-t) with h2 | h2
        · rw [max_eq_right (by linarith : r + t ≤ 0), max_eq_right (by linarith : t - r ≤ 0),
            zero_mul, add_zero] at hv
          exact absurd rfl hv
        rw [max_eq_right (by linarith : t - r ≤ 0), add_zero] at hv
        rw [max_eq_right (by linarith : -t - r ≤ 0), add_zero] at hw
        exact BoxComplex.radialPart_compatible f (y x) (right_ne_zero_of_mul hv)
          (right_ne_zero_of_mul hw)
      rcases l with v | v <;> rcases m with w | w
      · exact trivial
      · exact key v w hl' hm'
      · exact (key w v hm' hl').symm
      · exact trivial
  refine ⟨⟨fun x => ⟨P x, hPmem x⟩, hPc.subtype_mk _⟩, fun x => Subtype.ext (funext fun l => ?_)⟩
  change P (-x) l = P x (Signed.flip V l)
  have hyn : y (-x) = -y x := by
    simp only [y, coe_neg_sphere, BoxComplex.headPart_neg]
  have hsn : s (-x) = -s x := by
    simp only [s, coe_neg_sphere]
    rfl
  have hmass : ∀ l, suspMass f (y (-x)) (s (-x)) l = suspMass f (y x) (s x) (Signed.flip V l) := by
    rintro (v | v)
    · simp only [suspMass, hyn, hsn, norm_neg, Sum.elim_inl, Signed.flip, Equiv.sumComm_apply,
        Sum.swap_inl, Sum.elim_inr, BoxComplex.radialPart_neg hodd]
      ring_nf
    · simp only [suspMass, hyn, hsn, norm_neg, Sum.elim_inr, Signed.flip, Equiv.sumComm_apply,
        Sum.swap_inr, Sum.elim_inl, BoxComplex.radialPart_neg hodd]
      ring_nf
  simp only [P, hmass]
  congr 1
  exact Equiv.sum_comp (Signed.flip V) _

/-- **Theorem 4.8 (Simonyi–Tardos–Vrećica)**, for colorings: if there is a `ℤ/2`-map
`Sᵈ → B(G)` (`d = e + 1 ≥ 1`), then every proper coloring of `G` has a vertex with at least
`⌊d/2⌋ + 2` colors in its neighborhood. -/
theorem theorem_4_8_coloring {G : SimpleGraph V} (hG : ∀ v, ∃ w, G.Adj v w) {e : ℕ}
    (g : C(Sphere (e + 1), (boxComplex G hG).Realization))
    (hg : ∀ y l, (g (-y)).1 l = (g y).1 l.swap) (c : G.Coloring ℕ) :
    ∃ v, (e + 1) / 2 + 2 ≤ (c '' G.neighborSet v).ncard := by
  classical
  obtain ⟨f, hodd, hf⟩ := exists_balanced_map hG g hg
  have hx0 : Nonempty (Sphere (e + 1)) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hn : (0 : ℝ) < Fintype.card V := by
    have := hf hx0.some
    rcases isEmpty_or_nonempty V with h | h
    · simp at this
    · exact_mod_cast Fintype.card_pos
  have hneg : ∀ x l, (f (-x)).1 l = (f x).1 (Signed.flip V l) := fun x l => by
    rw [hodd]
    rfl
  set θ : ℝ := 1 / (2 * Fintype.card V) with hθdef
  have hθ : 0 < θ := by positivity
  have hnθ : (Fintype.card V : ℝ) * θ = 1 / 2 := by
    rw [hθdef]
    field_simp
  -- a vertex with weight at least `θ` on each half
  have hbig : ∀ x, ∃ v, θ ≤ (f x).1 (.inl v) := by
    intro x
    obtain ⟨v, -, hv⟩ := Finset.exists_le_of_sum_le (s := Finset.univ)
      (f := fun _ => θ) (g := fun v => (f x).1 (.inl v))
      ⟨Classical.choice (Fintype.card_pos_iff.1 (by exact_mod_cast hn)), Finset.mem_univ _⟩
      (by
        rw [hf x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hnθ])
    exact ⟨v, hv⟩
  set N := Finset.univ.sup fun v => c v
  have hcN : ∀ v, c v < N + 1 := fun v =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun v => c v) (Finset.mem_univ v))
  let B : Fin (N + 1) → Set (Sphere (e + 1)) := fun i =>
    ⋃ v, {x | c v = (i : ℕ) ∧ θ ≤ (f x).1 (.inl v)}
  have hcompat : ∀ x v w, (f x).1 (.inl v) ≠ 0 → (f x).1 (.inr w) ≠ 0 → G.Adj v w :=
    fun x v w hv hw => (f x).2.2 (.inl v) (.inr w) hv hw
  obtain ⟨S, hS, z, hz⟩ := TopComb.AntipodalCoincidence.exists_common_point_of_antipodeFree_cover
    (Nat.succ_le_succ (Nat.zero_le e)) B
    (fun i => isClosed_iUnion_of_finite fun v => by
      rw [Set.ofPred_and]
      exact isClosed_const.inter (isClosed_le continuous_const
        ((continuous_apply (Sum.inl v : V ⊕ V)).comp (continuous_subtype_val.comp f.continuous))))
    (fun x => by
      obtain ⟨v, hv⟩ := hbig x
      exact ⟨⟨c v, hcN v⟩, Set.mem_iUnion.2 ⟨v, rfl, hv⟩⟩)
    (fun i x hx hx' => by
      obtain ⟨v, hcv, hv⟩ := Set.mem_iUnion.1 hx
      obtain ⟨w, hcw, hw⟩ := Set.mem_iUnion.1 hx'
      rw [hneg] at hw
      have hadj := hcompat x v w (by linarith) (by
        change θ ≤ (f x).1 (.inr w) at hw
        linarith)
      exact c.valid hadj (hcv.trans hcw.symm))
  -- a vertex of the `−1` half at `z`
  obtain ⟨w, hw⟩ := hbig (-z)
  rw [hneg] at hw
  change θ ≤ (f z).1 (.inr w) at hw
  refine ⟨w, ?_⟩
  have hsub : ((S.image fun i : Fin (N + 1) => (i : ℕ)) : Set ℕ) ⊆ c '' G.neighborSet w := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨v, hcv, hv⟩ := Set.mem_iUnion.1 (hz i hi)
    exact ⟨v, (hcompat z v w (by linarith) (by linarith)).symm, hcv⟩
  calc (e + 1) / 2 + 2 = (S.image fun i : Fin (N + 1) => (i : ℕ)).card := by
        rw [Finset.card_image_of_injective _ Fin.val_injective, hS]
    _ = ((S.image fun i : Fin (N + 1) => (i : ℕ)) : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ (c '' G.neighborSet w).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- **Theorem 4.8 (Simonyi–Tardos–Vrećica).** Let `G` be a graph without isolated vertices such
that there is a `ℤ/2`-map `Sᵈ → B(G)`, `d = e + 1 ≥ 1`. Then `ψ(G) ≥ ⌊d/2⌋ + 3`. Theorem 4.8 of
arXiv:2509.07247. -/
theorem theorem_4_8 {G : SimpleGraph V} (hG : ∀ v, ∃ w, G.Adj v w) {e : ℕ}
    (g : C(Sphere (e + 1), (boxComplex G hG).Realization))
    (hg : ∀ y l, (g (-y)).1 l = (g y).1 l.swap) :
    (e + 1) / 2 + 3 ≤ localChromaticNumber G :=
  exists_le_ncard_of_le_localChromaticNumber (theorem_4_8_coloring hG g hg)


namespace BoxB

theorem sphere_zero_cases (x : Sphere 0) : x.val 0 = 1 ∨ x.val 0 = -1 := by
  have h : (x.val 0) ^ 2 = 1 := by
    simpa using (EuclideanSpace.real_norm_sq_eq x.val).symm
  exact sq_eq_one_iff.mp h

theorem sphere_zero_ext {x y : Sphere 0} (h : x.val 0 = y.val 0) : x = y := by
  ext i
  rw [Fin.eq_zero i]
  exact h

theorem finite_sphere_zero : Finite (Sphere 0) :=
  Finite.of_injective (fun x : Sphere 0 => decide (0 ≤ x.val 0)) fun x y h => by
    apply sphere_zero_ext
    have hh : (0 ≤ x.val 0) ↔ (0 ≤ y.val 0) := by simpa using h
    rcases sphere_zero_cases x with hx | hx <;> rcases sphere_zero_cases y with hy | hy <;>
      rw [hx, hy] at hh ⊢ <;> norm_num at hh

end BoxB

/-- Theorem 4.8 needs `d ≥ 1`: for `d = 0` and the complete graph `K₂`, there is a `ℤ/2`-map
`S⁰ → B(K₂)`, while `ψ(K₂) = 2 < ⌊0/2⌋ + 3`. -/
theorem theorem_4_8_zero :
    ∃ hG : ∀ v : Fin 2, ∃ w, (⊤ : SimpleGraph (Fin 2)).Adj v w,
      ∃ g : C(Sphere 0, (boxComplex (⊤ : SimpleGraph (Fin 2)) hG).Realization),
        (∀ y l, (g (-y)).1 l = (g y).1 l.swap) ∧
          localChromaticNumber (⊤ : SimpleGraph (Fin 2)) < 0 / 2 + 3 := by
  classical
  have hG : ∀ v : Fin 2, ∃ w, (⊤ : SimpleGraph (Fin 2)).Adj v w := fun v =>
    ⟨v + 1, by fin_cases v <;> decide⟩
  have := BoxB.finite_sphere_zero
  set K := boxComplex (⊤ : SimpleGraph (Fin 2)) hG
  let g0 : Sphere 0 → K.Realization := fun x =>
    if 0 ≤ x.val 0 then AbstractSimplicialComplex.vertex K (.inl 0)
    else AbstractSimplicialComplex.vertex K (.inr 0)
  refine ⟨hG, ⟨g0, continuous_of_discreteTopology⟩, fun y l => ?_, ?_⟩
  · have hneg : (-y).val 0 = -y.val 0 := rfl
    change (g0 (-y)).1 l = (g0 y).1 l.swap
    rcases BoxB.sphere_zero_cases y with h | h <;>
      simp only [g0, hneg, h] <;> norm_num <;>
      rcases l with (i | i) <;> simp [Finsupp.single_apply]
  · suffices h2 : localChromaticNumber (⊤ : SimpleGraph (Fin 2)) ≤ 2 by omega
    refine Nat.sInf_le ⟨SimpleGraph.Coloring.mk (fun v => (v : ℕ))
      fun {u w} huw h => huw (Fin.ext h), fun v => ?_⟩
    have : (⊤ : SimpleGraph (Fin 2)).neighborSet v = {v + 1} := by
      ext w
      fin_cases v <;> fin_cases w <;> simp
    rw [this, Set.image_singleton, Set.ncard_singleton]

end FanCovering
