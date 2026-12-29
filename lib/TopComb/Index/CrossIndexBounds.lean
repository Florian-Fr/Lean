module

public import TopComb.Index.CrossIndex
public import TopComb.Index.HomComplex
public import TopComb.Kneser.ColorabilityDefect
public import TopComb.Kneser.Family

/-!
# The cross-index and other topological lower bounds

Three lower bounds on the chromatic number of a finite graph `G` are at most `Xind(Hom(K₂, G)) + 2`,
the bound that the cross-index gives (G. Simonyi, C. Tardif, A. Zsbán).

* `indexLE_crossLevels`: the ℤ/2-index of the space `Hom(K₂, G)` is at most `Xind(Hom(K₂, G))`.
* `colorabilityDefect_le_crossIndex`: if `G` is the Kneser graph of a family `F` of nonempty sets,
  then the 2-colorability defect of `F` is at most `Xind(Hom(K₂, G)) + 2`.
* `le_crossIndex_of_hemispheres`: **Bárány's bound.** If in addition the elements of the ground set
  can be placed in `ℝ ^ (d + 1)` such that each open half-space with the origin on its boundary
  contains the points of a member of `F`, then `d + 2 ≤ Xind(Hom(K₂, G)) + 2`.

The proofs use one construction. Let `f` be an equivariant order-preserving map from the poset
`Hom(K₂, G)` to the signed levels `±1, …, ±m`, and let `g` and `h` be nonnegative functions on the
vertices. For a pair `q = (X, Y)` let `weight q g h` be the product of the positive parts of the
differences of a value of `(g, h)` on `(X, Y)` and a value outside of `(X, Y)`. Two pairs of
positive weight are comparable. Hence the sum of the unit vectors `± e i`, where `±(i + 1) = f q`,
with these weights does not vanish if the supports of `g` and `h` are a pair in `Hom(K₂, G)`, and it
changes the sign if `g` and `h` are exchanged. The Borsuk–Ulam theorem then bounds `m` from below.

## References

* M. Alishahi, F. Meunier, *Topological bounds for graph representations over any field*,
  arXiv:1909.06823.
* G. Simonyi, C. Tardif, A. Zsbán, *Colourful theorems and indices of homomorphism complexes*,
  Electron. J. Combin. 20 (2013), Paper 10.
-/

@[expose] public section

open Finset TopComb.Examples

namespace TopComb.CrossIndex

variable {W : Type*} [Fintype W] {G : SimpleGraph W}

/-! ### The weights -/

/-- The element `a` of the disjoint union of two copies of the vertex set lies in the pair `q`. -/
def InPair (q : HomPair G) : W ⊕ W → Prop := Sum.elim (· ∈ q.left) (· ∈ q.right)

omit [Fintype W] in
theorem inPair_swap (q : HomPair G) (a : W ⊕ W) : InPair q.swap a.swap ↔ InPair q a := by
  rcases a with a | a <;> rfl

omit [Fintype W] in
theorem le_of_inPair {p q : HomPair G} (h : ∀ a, InPair p a → InPair q a) : p ≤ q :=
  HomPair.le_def.2 ⟨fun w hw ↦ h (.inl w) hw, fun w hw ↦ h (.inr w) hw⟩

open Classical in
/-- The product of the positive parts of the differences of a value of `(g, h)` on the pair `q` and
a value outside of `q`. -/
noncomputable def weight (q : HomPair G) (g h : W → ℝ) : ℝ :=
  ∏ a : W ⊕ W, ∏ b : W ⊕ W, if InPair q a ∧ ¬InPair q b then
    max (Sum.elim g h a - Sum.elim g h b) 0 else 1

theorem weight_nonneg (q : HomPair G) (g h : W → ℝ) : 0 ≤ weight q g h :=
  prod_nonneg fun a _ ↦ prod_nonneg fun b _ ↦ by
    split_ifs
    exacts [le_max_right _ _, zero_le_one]

theorem weight_ne_zero_iff {q : HomPair G} {g h : W → ℝ} : weight q g h ≠ 0 ↔
    ∀ a b, InPair q a → ¬InPair q b → Sum.elim g h b < Sum.elim g h a := by
  simp only [weight, prod_ne_zero_iff, mem_univ, true_implies]
  refine forall₂_congr fun a b ↦ ?_
  split_ifs with hab
  · simp only [hab.1, hab.2, not_false_eq_true, true_implies]
    constructor
    · intro hne
      by_contra! hle
      exact hne (max_eq_right (by linarith))
    · exact fun hlt ↦ (lt_max_of_lt_left (by linarith)).ne'
  · simp only [ne_eq, one_ne_zero, not_false_eq_true, true_iff]
    exact fun ha hb ↦ absurd ⟨ha, hb⟩ hab

theorem weight_swap (q : HomPair G) (g h : W → ℝ) : weight q.swap h g = weight q g h := by
  classical
  have hs : ∀ a : W ⊕ W, Sum.elim h g a.swap = Sum.elim g h a := by rintro (a | a) <;> rfl
  refine (Fintype.prod_equiv (Equiv.sumComm W W) _ _ fun a ↦ ?_).symm
  refine Fintype.prod_equiv (Equiv.sumComm W W) _ _ fun b ↦ ?_
  simp only [Equiv.sumComm_apply, inPair_swap, hs]

theorem continuous_weight (q : HomPair G) {X : Type*} [TopologicalSpace X] {g h : X → W → ℝ}
    (hg : Continuous g) (hh : Continuous h) : Continuous fun x ↦ weight q (g x) (h x) := by
  have he : ∀ a : W ⊕ W, Continuous fun x ↦ Sum.elim (g x) (h x) a := by
    rintro (a | a)
    exacts [(continuous_apply a).comp hg, (continuous_apply a).comp hh]
  refine continuous_finsetProd _ fun a _ ↦ continuous_finsetProd _ fun b _ ↦ ?_
  split_ifs
  exacts [((he a).sub (he b)).max continuous_const, continuous_const]

/-- Two pairs of positive weight are comparable. -/
theorem le_or_le_of_weight_ne_zero {p q : HomPair G} {g h : W → ℝ} (hp : weight p g h ≠ 0)
    (hq : weight q g h ≠ 0) : p ≤ q ∨ q ≤ p := by
  by_contra! hcon
  obtain ⟨a, ha, ha'⟩ : ∃ a, InPair p a ∧ ¬InPair q a := by
    by_contra! hc
    exact hcon.1 (le_of_inPair hc)
  obtain ⟨b, hb, hb'⟩ : ∃ b, InPair q b ∧ ¬InPair p b := by
    by_contra! hc
    exact hcon.2 (le_of_inPair hc)
  exact lt_asymm (weight_ne_zero_iff.1 hp a b ha hb') (weight_ne_zero_iff.1 hq b a hb ha')

/-! ### The map to Euclidean space -/

/-- The sign of a signed level as a real number. -/
def SignedLevel.toReal {m : ℕ} (p : SignedLevel m) : ℝ := if p.positive then 1 else -1

theorem SignedLevel.toReal_neg {m : ℕ} (p : SignedLevel m) : p.neg.toReal = -p.toReal := by
  rcases p with ⟨i, _ | _⟩ <;> simp [toReal]

variable {m : ℕ} (f : HomPair G →o SignedLevel m)

open Classical in
/-- The sum of the vectors `± e i` with `±(i + 1) = f q` over the pairs `q`, with the weights of the
pairs. -/
noncomputable def levelVector (g h : W → ℝ) (i : Fin m) : ℝ :=
  letI := Fintype.ofFinite (HomPair G)
  ∑ q : HomPair G, if (f q).level = i then weight q g h * (f q).toReal else 0

theorem continuous_levelVector {X : Type*} [TopologicalSpace X] {g h : X → W → ℝ}
    (hg : Continuous g) (hh : Continuous h) : Continuous fun x ↦ levelVector f (g x) (h x) := by
  refine continuous_pi fun i ↦ continuous_finsetSum _ fun q _ ↦ ?_
  split_ifs
  exacts [(continuous_weight q hg hh).mul continuous_const, continuous_const]

variable {f}

theorem levelVector_swap (hf : ∀ q, f q.swap = (f q).neg) (g h : W → ℝ) :
    levelVector f h g = -levelVector f g h := by
  ext i
  let := Fintype.ofFinite (HomPair G)
  let e : HomPair G ≃ HomPair G := ⟨HomPair.swap, HomPair.swap, fun _ ↦ rfl, fun _ ↦ rfl⟩
  simp only [levelVector, Pi.neg_apply, ← sum_neg_distrib]
  refine (Fintype.sum_equiv e _ _ fun q ↦ ?_).symm
  have he : f (e q) = (f q).neg := hf q
  have hw : weight (e q) h g = weight q g h := weight_swap q g h
  rw [he, hw, SignedLevel.neg_level, SignedLevel.toReal_neg]
  split_ifs <;> simp

/-- The vector does not vanish if the supports of `g` and `h` are the sides of a complete bipartite
subgraph. -/
theorem levelVector_ne_zero {g h : W → ℝ} (hg : ∀ w, 0 ≤ g w) (hh : ∀ w, 0 ≤ h w)
    (hg' : ∃ w, g w ≠ 0) (hh' : ∃ w, h w ≠ 0) (hadj : ∀ v w, g v ≠ 0 → h w ≠ 0 → G.Adj v w) :
    levelVector f g h ≠ 0 := by
  classical
  let := Fintype.ofFinite (HomPair G)
  let q : HomPair G := HomPair.mk {w | g w ≠ 0} {w | h w ≠ 0}
    (hg'.imp fun w hw ↦ by simpa using hw) (hh'.imp fun w hw ↦ by simpa using hw)
    fun v hv w hw ↦ hadj v w (by simpa using hv) (by simpa using hw)
  have hq : weight q g h ≠ 0 := by
    refine weight_ne_zero_iff.2 fun a b ha hb ↦ ?_
    have hb0 : Sum.elim g h b = 0 := by
      rcases b with b | b <;> simpa [InPair, q] using hb
    rw [hb0]
    rcases a with a | a
    · exact (hg a).lt_of_ne' (by simpa [InPair, q] using ha)
    · exact (hh a).lt_of_ne' (by simpa [InPair, q] using ha)
  -- pairs of positive weight on the level of `q` have the same sign
  have hsame : ∀ p, weight p g h ≠ 0 → (f p).level = (f q).level → f p = f q := fun p hp hl ↦ by
    rcases le_or_le_of_weight_ne_zero hp hq with hpq | hpq
    · rcases SignedLevel.le_iff.1 (f.monotone hpq) with h' | h'
      exacts [h', absurd hl h'.ne]
    · rcases SignedLevel.le_iff.1 (f.monotone hpq) with h' | h'
      exacts [h'.symm, absurd hl h'.ne']
  intro h0
  have h₁ := congrFun h0 (f q).level
  have h₂ : levelVector f g h (f q).level =
      (∑ p : HomPair G, if (f p).level = (f q).level then weight p g h else 0) * (f q).toReal := by
    rw [levelVector, sum_mul]
    refine sum_congr rfl fun p _ ↦ ?_
    split_ifs with hl
    · by_cases hp : weight p g h = 0
      · rw [hp, zero_mul, zero_mul]
      · rw [hsame p hp hl]
    · rw [zero_mul]
  have h₃ : 0 < ∑ p : HomPair G, if (f p).level = (f q).level then weight p g h else 0 := by
    refine sum_pos' (fun p _ ↦ ?_) ⟨q, mem_univ q, ?_⟩
    · split_ifs
      exacts [weight_nonneg _ _ _, le_rfl]
    · rw [ite_eq_left rfl]
      exact (weight_nonneg _ _ _).lt_of_ne' hq
  rw [h₂, Pi.zero_apply] at h₁
  have h₄ : (f q).toReal ≠ 0 := by
    rw [SignedLevel.toReal]
    split_ifs <;> norm_num
  exact mul_ne_zero h₃.ne' h₄ h₁

/-! ### The index of the space `Hom(K₂, G)` -/

/-- An equivariant order-preserving map from the poset `Hom(K₂, G)` to the signed levels
`±1, …, ±(k + 1)` gives an odd map from the space `Hom(K₂, G)` to `ℝ ^ (k + 1)` without zeros. -/
theorem HasLevelMap.indexLE {W : Type} [Fintype W] {G : SimpleGraph W} {k : ℕ}
    (hG : HasLevelMap (HomPair.swap (G := G)) (k + 1)) : Z2.IndexLE (HomComplex.HomK 0 G) k := by
  obtain ⟨f, hf⟩ := hG
  have hc : ∀ i : Fin 2, Continuous fun x : HomComplex.HomK 0 G ↦ x.pt i := fun i ↦
    (continuous_apply i).comp HomComplex.HomK.continuous_pt
  refine Z2.indexLE_of_forall_ne_zero (continuous_levelVector f (hc 0) (hc 1)) (fun x ↦ ?_)
    fun x ↦ levelVector_ne_zero (x.pt_nonneg 0) (x.pt_nonneg 1) (x.exists_pt_ne_zero 0)
      (x.exists_pt_ne_zero 1) fun v w ↦ x.adj (by simp)
  simpa using levelVector_swap hf (x.pt 0) (x.pt 1)

/-- **The topological index is at most the cross-index** (G. Simonyi, C. Tardif, A. Zsbán): for a
finite graph `G` with an edge the ℤ/2-index of the space `Hom(K₂, G)` is at most the cross-index
`crossLevels - 1` of the poset `Hom(K₂, G)`. -/
theorem indexLE_crossLevels {W : Type} [Fintype W] {G : SimpleGraph W} (hG : ∃ v w, G.Adj v w) :
    Z2.IndexLE (HomComplex.HomK 0 G) (crossLevels (HomPair.swap (G := G)) - 1) := by
  have := HomPair.nonempty_iff.2 hG
  have hpos := crossLevels_pos (HomPair.strictMono_swap (G := G)) HomPair.swap_swap
    HomPair.not_le_swap
  apply HasLevelMap.indexLE
  rw [Nat.sub_add_cancel hpos]
  exact hasLevelMap_crossLevels HomPair.strictMono_swap HomPair.swap_swap HomPair.not_le_swap

/-! ### Kneser representations -/

section Kneser

variable {α : Type*} {F : Set (Finset α)} (e : G ≃g kneserGraph F)

/-- The product of the positive parts of the values of `u` on the set that represents the vertex. -/
noncomputable def posProd (u : α → ℝ) (w : W) : ℝ := ∏ a ∈ (e w).1, max (u a) 0

omit [Fintype W] in
theorem posProd_nonneg (u : α → ℝ) (w : W) : 0 ≤ posProd e u w :=
  prod_nonneg fun _ _ ↦ le_max_right _ _

omit [Fintype W] in
theorem posProd_ne_zero_iff {u : α → ℝ} {w : W} :
    posProd e u w ≠ 0 ↔ ∀ a ∈ (e w).1, 0 < u a := by
  rw [posProd, prod_ne_zero_iff]
  refine forall₂_congr fun a _ ↦ ⟨fun h ↦ ?_, fun h ↦ (lt_max_of_lt_left h).ne'⟩
  by_contra! hle
  exact h (max_eq_right hle)

omit [Fintype W] in
theorem continuous_posProd {X : Type*} [TopologicalSpace X] {u : X → α → ℝ} (hu : Continuous u) :
    Continuous fun x ↦ posProd e (u x) :=
  continuous_pi fun _ ↦ continuous_finsetProd _ fun a _ ↦
    ((continuous_apply a).comp hu).max continuous_const

omit [Fintype W] in
theorem adj_of_posProd_ne_zero (hF : ∅ ∉ F) {u : α → ℝ} {v w : W} (hv : posProd e u v ≠ 0)
    (hw : posProd e (-u) w ≠ 0) : G.Adj v w := by
  rw [posProd_ne_zero_iff] at hv hw
  have hd : Disjoint (e v).1 (e w).1 := disjoint_left.2 fun a ha hb ↦ by
    have h₁ := hv a ha
    have h₂ := hw a hb
    rw [Pi.neg_apply] at h₂
    linarith
  refine e.map_adj_iff.1 ⟨fun h ↦ ?_, hd⟩
  rw [h, disjoint_self] at hd
  have hw' := (e w).2
  rw [hd] at hw'
  exact hF hw'

include e in
/-- **Bárány's bound and the cross-index**, stated in Section 2 of M. Alishahi, F. Meunier,
*Topological bounds for graph representations over any field*, arXiv:1909.06823. Let the finite
graph `G` be the Kneser graph of a family `F` of nonempty sets, and place the elements of the ground
set in `ℝ ^ (d + 1)` such that for each unit vector `x` some member of `F` lies in the open
half-space of the points with a positive scalar product with `x`. Then `d + 2 ≤ Xind(Hom(K₂, G)) +
2`. In the paper `d` is `t - 2`, and the points lie on the unit sphere. -/
theorem le_crossIndex_of_hemispheres (hF : ∅ ∉ F) {d : ℕ}
    (y : α → EuclideanSpace ℝ (Fin (d + 1)))
    (hy : ∀ x : Sphere d, ∃ s ∈ F, ∀ a ∈ s, 0 < inner ℝ x.1 (y a)) :
    ((d + 2 : ℕ) : ℤ) ≤ crossIndex (HomPair.swap (G := G)) + 2 := by
  obtain ⟨f, hf⟩ := hasLevelMap_crossLevels (HomPair.strictMono_swap (G := G)) HomPair.swap_swap
    HomPair.not_le_swap
  suffices h : d + 1 ≤ crossLevels (HomPair.swap (G := G)) by
    rw [crossIndex]
    omega
  by_contra! hlt
  let u : Sphere d → α → ℝ := fun x a ↦ inner ℝ x.1 (y a)
  have hu : Continuous u := continuous_pi fun a ↦ continuous_subtype_val.inner continuous_const
  have huneg : ∀ x, u (-x) = -u x := fun x ↦ by
    ext a
    exact inner_neg_left _ _
  have hex : ∀ x, ∃ w, posProd e (u x) w ≠ 0 := fun x ↦ by
    obtain ⟨s, hs, hpos⟩ := hy x
    exact ⟨e.symm ⟨s, hs⟩, (posProd_ne_zero_iff e).2 (by simpa using hpos)⟩
  obtain ⟨x, hx⟩ := BorsukUlam.exists_zero_of_odd (n := d) (Nat.lt_succ_iff.1 hlt)
    (f := fun x ↦ levelVector f (posProd e (u x)) (posProd e (-u x)))
    (continuous_levelVector f (continuous_posProd e hu) (continuous_posProd e hu.neg))
    fun x ↦ by simpa only [huneg, neg_neg] using levelVector_swap hf _ _
  refine levelVector_ne_zero (posProd_nonneg e _) (posProd_nonneg e _) (hex x) ?_
    (fun v w ↦ adj_of_posProd_ne_zero e hF) hx
  simpa only [huneg] using hex (-x)

/-- The moments of order less than `k` do not all vanish for a nonzero vector with at most `k`
nonzero coordinates. -/
theorem exists_moment_ne_zero {n k : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) (hk : (supp x).card ≤ k) :
    (fun j : Fin k ↦ ∑ i, x i * ((i : ℕ) : ℝ) ^ (j : ℕ)) ≠ 0 := by
  rcases k with _ | k
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact absurd (card_pos.2 ⟨i, mem_supp.2 hi⟩) (by omega)
  · exact Z2.momentMap_ne_zero hx hk

include e in
/-- **The 2-colorability defect and the cross-index**, stated in Section 2 of M. Alishahi,
F. Meunier, *Topological bounds for graph representations over any field*, arXiv:1909.06823: if the
finite graph `G` is the Kneser graph of a family `F` of nonempty subsets of a finite set, then the
2-colorability defect of `F` is at most `Xind(Hom(K₂, G)) + 2`. -/
theorem colorabilityDefect_le_crossIndex [Fintype α] (hF : ∅ ∉ F) :
    (colorabilityDefect 2 F : ℤ) ≤ crossIndex (HomPair.swap (G := G)) + 2 := by
  classical
  obtain ⟨f, hf⟩ := hasLevelMap_crossLevels (HomPair.strictMono_swap (G := G)) HomPair.swap_swap
    HomPair.not_le_swap
  suffices h : colorabilityDefect 2 F ≤ crossLevels (HomPair.swap (G := G)) + 1 by
    rw [crossIndex]
    omega
  by_contra! hlt
  generalize crossLevels (HomPair.swap (G := G)) = m at f hf hlt
  have hcd := colorabilityDefect_le_card 2 F
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card α = n + 1 := ⟨Fintype.card α - 1, by omega⟩
  let ε : α ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
  let k := n + 1 - colorabilityDefect 2 F
  let u : Sphere n → α → ℝ := fun x a ↦ x.1 (ε a)
  have hu : Continuous u := by fun_prop
  have huneg : ∀ x, u (-x) = -u x := fun x ↦ rfl
  let M : Sphere n → Fin k → ℝ := fun x j ↦ ∑ i, x.1 i * ((i : ℕ) : ℝ) ^ (j : ℕ)
  have hM : Continuous M := by fun_prop
  have hMneg : ∀ x, M (-x) = -M x := fun x ↦ by
    ext j
    simp [M, sum_neg_distrib]
  have hg := continuous_posProd e hu
  have hh := continuous_posProd e hu.neg
  obtain ⟨x, hx⟩ := BorsukUlam.exists_zero_of_odd_finrank (n := n)
    (E := (Fin k → ℝ) × ℝ × (Fin m → ℝ)) (by simp; omega)
    (f := fun x ↦ (M x, ∑ w, posProd e (u x) w - ∑ w, posProd e (-u x) w,
      levelVector f (posProd e (u x)) (posProd e (-u x))))
    (hM.prodMk (((continuous_finsetSum _ fun w _ ↦ (continuous_apply w).comp hg).sub
      (continuous_finsetSum _ fun w _ ↦ (continuous_apply w).comp hh)).prodMk
        (continuous_levelVector f hg hh)))
    fun x ↦ by
      refine Prod.ext (hMneg x) (Prod.ext ?_ ?_)
      · simp [huneg]
      · change levelVector f (posProd e (u (-x))) (posProd e (-u (-x))) =
          -levelVector f (posProd e (u x)) (posProd e (-u x))
        simpa only [huneg, neg_neg] using levelVector_swap hf _ _
  simp only [Prod.mk_eq_zero, sub_eq_zero] at hx
  obtain ⟨hx₁, hx₂, hx₃⟩ := hx
  -- no member of the family lies in the positive or in the negative support of `x`
  have hex : ∀ v : α → ℝ, 0 < ∑ w, posProd e v w ↔ ∃ w, posProd e v w ≠ 0 := fun v ↦ by
    rw [sum_pos_iff_of_nonneg fun w _ ↦ posProd_nonneg e v w]
    simp only [mem_univ, true_and]
    exact exists_congr fun w ↦ (posProd_nonneg e v w).lt_iff_ne'
  have hnot : ¬∃ w, posProd e (u x) w ≠ 0 := fun h ↦
    levelVector_ne_zero (posProd_nonneg e _) (posProd_nonneg e _) h
      ((hex _).1 (hx₂ ▸ (hex _).2 h)) (fun v w ↦ adj_of_posProd_ne_zero e hF) hx₃
  have hnot' : ¬∃ w, posProd e (-u x) w ≠ 0 := fun h ↦ hnot ((hex _).1 (hx₂ ▸ (hex _).2 h))
  let A : Fin 2 → Finset α := 
    ![univ.filter fun a ↦ 0 < u x a, univ.filter fun a ↦ u x a < 0]
  have hA := sum_card_le_card_sub_colorabilityDefect (r := 2) (F := F) (A := A) (by
      have h₁ : Disjoint (A 0) (A 1) := disjoint_left.2 fun a ha hb ↦ by
        simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one, mem_filter] at ha hb
        exact lt_asymm ha.2 hb.2
      intro i j hij
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, h₁, h₁.symm, absurd rfl hij]) (by
      intro i s hs hsub
      fin_cases i
      · refine hnot ⟨e.symm ⟨s, hs⟩, (posProd_ne_zero_iff e).2 fun a ha ↦ ?_⟩
        have := hsub (by simpa using ha)
        simpa [A] using this
      · refine hnot' ⟨e.symm ⟨s, hs⟩, (posProd_ne_zero_iff e).2 fun a ha ↦ ?_⟩
        have := hsub (by simpa using ha)
        simpa [A] using this)
  refine exists_moment_ne_zero (x := x.1) (fun h ↦ ?_) ?_ hx₁
  · have := x.2
    rw [mem_sphere_zero_iff_norm, show x.1 = 0 from PiLp.ext fun i ↦ congrFun h i,
      norm_zero] at this
    exact zero_ne_one this
  · refine le_trans ?_ (hA.trans (by omega))
    have hsub : supp x.1 ⊆ (A 0 ∪ A 1).image ε := fun i hi ↦ by
      refine mem_image.2 ⟨ε.symm i, ?_, ε.apply_symm_apply i⟩
      rcases lt_or_gt_of_ne (mem_supp.1 hi) with h | h
      · exact mem_union_right _ (by simpa [A, u] using h)
      · exact mem_union_left _ (by simpa [A, u] using h)
    rw [Fin.sum_univ_two]
    exact (card_le_card hsub).trans (card_image_le.trans (card_union_le _ _))

end Kneser

end TopComb.CrossIndex
