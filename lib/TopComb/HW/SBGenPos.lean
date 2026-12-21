module

public import TopComb.HW.SBGenPosSit
public import TopComb.HW.FKTW8PerturbMain
public import TopComb.HW.FKTW8RelMoved
public import TopComb.PLTop.Codim

@[expose] public section

/-!
# Step B by the single ball: general position

General position for the single-ball proof of Step B.

* `InjTestStmt`, `injTest`: **the injectivity test.** For a map affine on the simplices of `L`,
  injectivity on a union `Y` of closed simplices of `L` is equivalent to disjoint images of
  vertex-disjoint simplices in `Y` (cancel the common barycentric mass, `eq_of_disjoint_images`).
* `RelCoincDimStmt`, `relCoincDim`: **the coincidence bound with a fixed full subcomplex.** If
  the values at the vertices in `V₀` are fixed with `f` injective on the simplices spanned by
  `V₀`, and the other values are generic relative to them and among themselves, the values of the
  unequal coincidences of two simplices `α`, `β` have dimension `≤ #α + #β - 2 - d`. The
  adapter `eq_of_forall_affOn_eq`: a coincidence that persists under every change of the free
  values is not a double point.
* `GPPerturbStmt`, `gpPerturb`: **the perturbation keeping finitely many embedded subcomplexes**,
  into general position on all pairs of faces; `clean_iff_injOn_union`: a pair of faces is clean
  iff the map is injective on their union.
-/

noncomputable section

open Set Finset Module Geometry

namespace TopComb.HW

variable {N d : ℕ}

/-- A sum of `a e • p e` over `s ⊆ t` is the sum over `t` when `a` vanishes on `t \ s`. -/
theorem sum_smul_eq_of_vanish {ι M : Type*} [AddCommMonoid M] [Module ℝ M] {s t : Finset ι}
    (hst : s ⊆ t) {a : ι → ℝ} (ha : ∀ e ∈ t, e ∉ s → a e = 0) (p : ι → M) :
    ∑ e ∈ s, a e • p e = ∑ e ∈ t, a e • p e :=
  Finset.sum_subset hst fun e het hes => by rw [ha e het hes, zero_smul]

/-- Dividing the weights by `m`. -/
theorem sum_div_smul {ι M : Type*} [AddCommMonoid M] [Module ℝ M] (s : Finset ι) (g : ι → ℝ)
    (m : ℝ) (p : ι → M) : ∑ e ∈ s, (g e / m) • p e = m⁻¹ • ∑ e ∈ s, g e • p e := by
  rw [Finset.smul_sum]
  exact sum_congr rfl fun e _ => by rw [div_eq_inv_mul, mul_smul]

/-! ### The injectivity test -/

section InjTest

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- **Cancelling the common barycentric mass.** If `f` is affine on the simplices of `L` and the
faces of `α`, `β` with disjoint vertex sets have disjoint images, then `f x = f y` for `x ∈ α`,
`y ∈ β` forces `x = y`. -/
theorem eq_of_disjoint_images {L : SimplicialComplex ℝ E} {f : E → Fin d → ℝ} (hf : AffOn L f)
    {α β : Finset E} (hα : α ∈ L.faces) (hβ : β ∈ L.faces)
    (htest : ∀ α' ∈ L.faces, ∀ β' ∈ L.faces, α' ⊆ α → β' ⊆ β → Disjoint α' β' →
      Disjoint (f '' convexHull ℝ (α' : Set E)) (f '' convexHull ℝ (β' : Set E)))
    {x y : E} (hx : x ∈ convexHull ℝ (α : Set E)) (hy : y ∈ convexHull ℝ (β : Set E))
    (hxy : f x = f y) : x = y := by
  classical
  obtain ⟨a, ha0, haα, ha1, rfl⟩ := exists_weights hx
  obtain ⟨b, hb0, hbβ, hb1, rfl⟩ := exists_weights hy
  set U := α ∪ β with hUdef
  have hαU : α ⊆ U := subset_union_left
  have hβU : β ⊆ U := subset_union_right
  let c : E → ℝ := fun e => min (a e) (b e)
  have hca : ∀ e, c e ≤ a e := fun e => min_le_left _ _
  have hcb : ∀ e, c e ≤ b e := fun e => min_le_right _ _
  have hcα : ∀ e ∉ α, c e = 0 := fun e he => by
    simp only [c, haα e he]; exact min_eq_left (hb0 e)
  have hcβ : ∀ e ∉ β, c e = 0 := fun e he => by
    simp only [c, hbβ e he]; exact min_eq_right (ha0 e)
  have haU : ∑ e ∈ U, a e = 1 := by rw [← sum_eq_of_subset hαU haα]; exact ha1
  have hbU : ∑ e ∈ U, b e = 1 := by rw [← sum_eq_of_subset hβU hbβ]; exact hb1
  have hxU : ∑ e ∈ α, a e • e = ∑ e ∈ U, a e • e :=
    sum_eq_of_subset hαU fun e he => by rw [haα e he, zero_smul]
  have hyU : ∑ e ∈ β, b e • e = ∑ e ∈ U, b e • e :=
    sum_eq_of_subset hβU fun e he => by rw [hbβ e he, zero_smul]
  have hfx : f (∑ e ∈ α, a e • e) = ∑ e ∈ U, a e • f e := by
    rw [eq_sum_of_affOn hf hα ha0 ha1]
    exact sum_eq_of_subset hαU fun e he => by rw [haα e he, zero_smul]
  have hfy : f (∑ e ∈ β, b e • e) = ∑ e ∈ U, b e • f e := by
    rw [eq_sum_of_affOn hf hβ hb0 hb1]
    exact sum_eq_of_subset hβU fun e he => by rw [hbβ e he, zero_smul]
  set m := ∑ e ∈ U, c e with hmdef
  have hm1 : m ≤ 1 := haU ▸ sum_le_sum fun e _ => hca e
  rcases hm1.lt_or_eq with hm | hm
  · exfalso
    have hpos : 0 < 1 - m := sub_pos.2 hm
    -- the normalized remainders
    let a' : E → ℝ := fun e => (a e - c e) / (1 - m)
    let b' : E → ℝ := fun e => (b e - c e) / (1 - m)
    set α' := α.filter fun e => c e < a e with hα'def
    set β' := β.filter fun e => c e < b e with hβ'def
    have hα'U : α' ⊆ U := (filter_subset _ _).trans hαU
    have hβ'U : β' ⊆ U := (filter_subset _ _).trans hβU
    have ha'0 : ∀ e, 0 ≤ a' e := fun e => div_nonneg (sub_nonneg.2 (hca e)) hpos.le
    have hb'0 : ∀ e, 0 ≤ b' e := fun e => div_nonneg (sub_nonneg.2 (hcb e)) hpos.le
    have ha'z : ∀ e ∉ α', a' e = 0 := by
      intro e he
      simp only [hα'def, Finset.mem_filter, not_and, not_lt] at he
      by_cases heα : e ∈ α
      · simp only [a', le_antisymm (hca e) (he heα), sub_self, zero_div]
      · simp only [a', haα e heα, hcα e heα, sub_self, zero_div]
    have hb'z : ∀ e ∉ β', b' e = 0 := by
      intro e he
      simp only [hβ'def, Finset.mem_filter, not_and, not_lt] at he
      by_cases heβ : e ∈ β
      · simp only [b', le_antisymm (hcb e) (he heβ), sub_self, zero_div]
      · simp only [b', hbβ e heβ, hcβ e heβ, sub_self, zero_div]
    have ha'1 : ∑ e ∈ α', a' e = 1 := by
      rw [sum_eq_of_subset hα'U ha'z, ← Finset.sum_div, Finset.sum_sub_distrib, haU]
      exact div_self hpos.ne'
    have hb'1 : ∑ e ∈ β', b' e = 1 := by
      rw [sum_eq_of_subset hβ'U hb'z, ← Finset.sum_div, Finset.sum_sub_distrib, hbU]
      exact div_self hpos.ne'
    have hα'ne : α'.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, sum_empty] at ha'1
      exact zero_ne_one ha'1
    have hβ'ne : β'.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, sum_empty] at hb'1
      exact zero_ne_one hb'1
    have hα'L : α' ∈ L.faces := L.down_closed hα (filter_subset _ _) hα'ne
    have hβ'L : β' ∈ L.faces := L.down_closed hβ (filter_subset _ _) hβ'ne
    have hdis : Disjoint α' β' := by
      rw [Finset.disjoint_left]
      intro e he he'
      rw [hα'def, Finset.mem_filter] at he
      rw [hβ'def, Finset.mem_filter] at he'
      exact absurd (lt_min he.2 he'.2) (lt_irrefl _)
    have hx' : ∑ e ∈ α', a' e • e ∈ convexHull ℝ (α' : Set E) :=
      (convex_convexHull ℝ _).sum_mem (fun e _ => ha'0 e) ha'1 fun e he => subset_convexHull ℝ _ he
    have hy' : ∑ e ∈ β', b' e • e ∈ convexHull ℝ (β' : Set E) :=
      (convex_convexHull ℝ _).sum_mem (fun e _ => hb'0 e) hb'1 fun e he => subset_convexHull ℝ _ he
    have key : ∀ g : E → ℝ, ∑ e ∈ U, ((g e - c e) / (1 - m)) • f e =
        (1 - m)⁻¹ • (∑ e ∈ U, g e • f e - ∑ e ∈ U, c e • f e) := by
      intro g
      rw [← Finset.sum_sub_distrib, Finset.smul_sum]
      refine sum_congr rfl fun e _ => ?_
      rw [div_eq_inv_mul, mul_smul, sub_smul]
    have himg : f (∑ e ∈ α', a' e • e) = f (∑ e ∈ β', b' e • e) := by
      rw [eq_sum_of_affOn hf hα'L ha'0 ha'1, eq_sum_of_affOn hf hβ'L hb'0 hb'1,
        sum_eq_of_subset hα'U fun e he => by rw [ha'z e he, zero_smul],
        sum_eq_of_subset hβ'U fun e he => by rw [hb'z e he, zero_smul]]
      simp only [a', b']
      rw [key a, key b, ← hfx, ← hfy, hxy]
    exact Set.disjoint_left.1 (htest α' hα'L β' hβ'L (filter_subset _ _) (filter_subset _ _) hdis)
      ⟨_, hx', rfl⟩ ⟨_, hy', himg.symm⟩
  · -- all the mass is common
    have hac : ∀ e ∈ U, a e = c e := by
      have h0 : ∑ e ∈ U, (a e - c e) = 0 := by rw [Finset.sum_sub_distrib, haU, ← hmdef, hm]; ring
      intro e he
      have := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => sub_nonneg.2 (hca e)).1 h0 e he
      linarith
    have hbc : ∀ e ∈ U, b e = c e := by
      have h0 : ∑ e ∈ U, (b e - c e) = 0 := by rw [Finset.sum_sub_distrib, hbU, ← hmdef, hm]; ring
      intro e he
      have := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => sub_nonneg.2 (hcb e)).1 h0 e he
      linarith
    rw [hxU, hyU]
    exact sum_congr rfl fun e he => by rw [hac e he, hbc e he]

end InjTest

/-- **The injectivity test**. On a complex `L` on whose simplices `f`
is affine, injectivity on a union `Y` of closed simplices of `L` is equivalent to disjoint images
of vertex-disjoint simplices in `Y`. -/
def InjTestStmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] (d : ℕ)
    (L : SimplicialComplex ℝ E) (f : E → Fin d → ℝ) (Y : Set E), AffOn L f →
    (∀ x ∈ Y, ∃ α ∈ L.faces, x ∈ convexHull ℝ (α : Set E) ∧ convexHull ℝ (α : Set E) ⊆ Y) →
    (InjOn f Y ↔ ∀ α ∈ L.faces, ∀ β ∈ L.faces, convexHull ℝ (α : Set E) ⊆ Y →
      convexHull ℝ (β : Set E) ⊆ Y → Disjoint α β →
        Disjoint (f '' convexHull ℝ (α : Set E)) (f '' convexHull ℝ (β : Set E)))

theorem injTest : InjTestStmt := by
  intro E _ _ _ d L f Y hf hY
  constructor
  · intro hinj α hα β hβ hαY hβY hdis
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hxy' := hinj (hαY hx) (hβY hy) hxy.symm
    subst hxy'
    have hx' := L.inter_subset_convexHull hα hβ ⟨hx, hy⟩
    rw [← Finset.coe_inter, Finset.disjoint_iff_inter_eq_empty.1 hdis, Finset.coe_empty,
      convexHull_empty] at hx'
    exact hx'
  · intro htest x hx y hy hxy
    obtain ⟨α, hα, hxα, hαY⟩ := hY x hx
    obtain ⟨β, hβ, hyβ, hβY⟩ := hY y hy
    refine eq_of_disjoint_images hf hα hβ (fun α' hα' β' hβ' hα'α hβ'β hdis => ?_) hxα hyβ hxy
    exact htest α' hα' β' hβ'
      ((convexHull_mono (Finset.coe_subset.2 hα'α)).trans hαY)
      ((convexHull_mono (Finset.coe_subset.2 hβ'β)).trans hβY) hdis

/-! ### The coincidence bound with a fixed full subcomplex -/

section RelCoinc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

/-- **A coincidence that persists under every change of the free values is not a double point**
(the remaining equal-mass parts lie on fixed faces by fullness and, after
normalization if nonzero, agree by injectivity on `L`). If `f` is affine on the simplices of the
finite complex `L` and injective on the simplices spanned by `V₀`, and `h x = h y` for every map
`h` affine on `L` with the values of `f` on `V₀`, then `f x = f y` forces `x = y`. -/
theorem eq_of_forall_affOn_eq {L : SimplicialComplex ℝ E} (hL : L.faces.Finite)
    {f : E → Fin d → ℝ} (hf : AffOn L f) {V₀ : Set E} (hV₀ : V₀ ⊆ L.vertices)
    (hinj : InjOn f (⋃ α ∈ L.faces, ⋃ (_ : (α : Set E) ⊆ V₀), convexHull ℝ (α : Set E)))
    (hd : 0 < d) {α β : Finset E} (hα : α ∈ L.faces) (hβ : β ∈ L.faces) {x y : E}
    (hx : x ∈ convexHull ℝ (α : Set E)) (hy : y ∈ convexHull ℝ (β : Set E)) (hxy : f x = f y)
    (hall : ∀ h : E → Fin d → ℝ, AffOn L h → (∀ v ∈ V₀, h v = f v) → h x = h y) : x = y := by
  classical
  obtain ⟨a, ha0, haα, ha1, rfl⟩ := exists_weights hx
  obtain ⟨b, hb0, hbβ, hb1, rfl⟩ := exists_weights hy
  set U := α ∪ β with hUdef
  have hαU : α ⊆ U := subset_union_left
  have hβU : β ⊆ U := subset_union_right
  have hfx : f (∑ e ∈ α, a e • e) = ∑ e ∈ U, a e • f e := by
    rw [eq_sum_of_affOn hf hα ha0 ha1]
    exact sum_eq_of_subset hαU fun e he => by rw [haα e he, zero_smul]
  have hfy : f (∑ e ∈ β, b e • e) = ∑ e ∈ U, b e • f e := by
    rw [eq_sum_of_affOn hf hβ hb0 hb1]
    exact sum_eq_of_subset hβU fun e he => by rw [hbβ e he, zero_smul]
  -- step 1: equal weights at the free vertices
  have hfree : ∀ w, w ∉ V₀ → a w = b w := by
    intro w hwV
    let u : Fin d → ℝ := fun _ => 1
    have : Finite L.faces := hL.to_subtype
    obtain ⟨h, -, hhv, hhA⟩ := L.exists_continuousOn_simplexwise_affine (locallyFinite_of_finite _)
      (fun e => f e + if e = w then u else 0)
    have hAff : AffOn L h := fun s hs => by
      obtain ⟨A, -, hA⟩ := hhA s hs
      exact ⟨A.toAffineMap, hA⟩
    have hfix : ∀ v ∈ V₀, h v = f v := fun v hv => by
      rw [hhv (hV₀ hv)]
      simp only [show v ≠ w from fun h => hwV (h ▸ hv), ite_false, add_zero]
    have hsum : ∀ (s : Finset E) (g : E → ℝ), s ∈ L.faces → (∀ e ∉ s, g e = 0) →
        ∑ e ∈ s, g e • h e = ∑ e ∈ s, g e • f e + g w • u := by
      intro s g hs hg
      have hh : ∀ e ∈ s, g e • h e = g e • f e + if e = w then g w • u else 0 := fun e he => by
        rw [hhv (mem_vertices_of_mem hs he), smul_add]
        split_ifs with hew
        · rw [hew]
        · rw [smul_zero]
      rw [sum_congr rfl hh, sum_add_distrib, Finset.sum_ite_eq']
      split_ifs with hws
      · rfl
      · rw [hg w hws, zero_smul]
    have h1 := hall h hAff hfix
    rw [eq_sum_of_affOn hAff hα ha0 ha1, eq_sum_of_affOn hAff hβ hb0 hb1, hsum α a hα haα,
      hsum β b hβ hbβ, ← eq_sum_of_affOn hf hα ha0 ha1, ← eq_sum_of_affOn hf hβ hb0 hb1, hxy,
      add_right_inj] at h1
    have := congrFun h1 ⟨0, hd⟩
    simpa [u] using this
  -- step 2: the fixed parts
  set U₀ := U.filter (· ∈ V₀) with hU₀def
  set U₁ := U.filter (· ∉ V₀) with hU₁def
  have hsplitR : ∀ g : E → ℝ, ∑ e ∈ U, g e = ∑ e ∈ U₀, g e + ∑ e ∈ U₁, g e := fun g =>
    (Finset.sum_filter_add_sum_filter_not U (· ∈ V₀) g).symm
  have hsplitF : ∀ g : E → Fin d → ℝ, ∑ e ∈ U, g e = ∑ e ∈ U₀, g e + ∑ e ∈ U₁, g e := fun g =>
    (Finset.sum_filter_add_sum_filter_not U (· ∈ V₀) g).symm
  have hsplitE : ∀ g : E → E, ∑ e ∈ U, g e = ∑ e ∈ U₀, g e + ∑ e ∈ U₁, g e := fun g =>
    (Finset.sum_filter_add_sum_filter_not U (· ∈ V₀) g).symm
  have hfreeF : ∑ e ∈ U₁, a e • f e = ∑ e ∈ U₁, b e • f e :=
    sum_congr rfl fun e he => by rw [hfree e (Finset.mem_filter.1 he).2]
  have hfreeE : ∑ e ∈ U₁, a e • e = ∑ e ∈ U₁, b e • e :=
    sum_congr rfl fun e he => by rw [hfree e (Finset.mem_filter.1 he).2]
  have haU : ∑ e ∈ U, a e = 1 := by rw [← sum_eq_of_subset hαU haα]; exact ha1
  have hbU : ∑ e ∈ U, b e = 1 := by rw [← sum_eq_of_subset hβU hbβ]; exact hb1
  have hm : ∑ e ∈ U₀, a e = ∑ e ∈ U₀, b e := by
    have h1 : ∑ e ∈ U₁, a e = ∑ e ∈ U₁, b e := sum_congr rfl fun e he => hfree e
      (Finset.mem_filter.1 he).2
    have := haU.trans hbU.symm
    rw [hsplitR a, hsplitR b, h1] at this
    linarith
  have hF : ∑ e ∈ U₀, a e • f e = ∑ e ∈ U₀, b e • f e := by
    have := hfx.symm.trans (hxy.trans hfy)
    rw [hsplitF (fun e => a e • f e), hsplitF (fun e => b e • f e), hfreeF] at this
    exact add_right_cancel this
  suffices hs : ∑ e ∈ U₀, a e • e = ∑ e ∈ U₀, b e • e by
    rw [sum_eq_of_subset hαU fun e he => by rw [haα e he, zero_smul],
      sum_eq_of_subset hβU fun e he => by rw [hbβ e he, zero_smul], hsplitE (fun e => a e • e),
      hsplitE (fun e => b e • e), hs, hfreeE]
  set m := ∑ e ∈ U₀, a e with hmdef
  rcases (sum_nonneg fun e _ => ha0 e : (0 : ℝ) ≤ m).lt_or_eq with hmpos | hm0
  · -- normalize the fixed parts
    set α₀ := α.filter (· ∈ V₀) with hα₀def
    set β₀ := β.filter (· ∈ V₀) with hβ₀def
    have hα₀U : α₀ ⊆ U₀ := fun e he => by
      rw [hα₀def, Finset.mem_filter] at he
      exact Finset.mem_filter.2 ⟨hαU he.1, he.2⟩
    have hβ₀U : β₀ ⊆ U₀ := fun e he => by
      rw [hβ₀def, Finset.mem_filter] at he
      exact Finset.mem_filter.2 ⟨hβU he.1, he.2⟩
    have haz : ∀ e ∉ α₀, e ∈ U₀ → a e = 0 := fun e he heU => by
      by_contra hne
      exact he (Finset.mem_filter.2 ⟨by_contra fun h => hne (haα e h),
        (Finset.mem_filter.1 heU).2⟩)
    have hbz : ∀ e ∉ β₀, e ∈ U₀ → b e = 0 := fun e he heU => by
      by_contra hne
      exact he (Finset.mem_filter.2 ⟨by_contra fun h => hne (hbβ e h),
        (Finset.mem_filter.1 heU).2⟩)
    have hma : ∑ e ∈ α₀, a e = m :=
      Finset.sum_subset hα₀U fun e heU he => haz e he heU
    have hmb : ∑ e ∈ β₀, b e = m :=
      (Finset.sum_subset hβ₀U fun e heU he => hbz e he heU).trans hm.symm
    have hα₀ne : α₀.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, sum_empty] at hma
      exact hmpos.ne hma
    have hβ₀ne : β₀.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, sum_empty] at hmb
      exact hmpos.ne hmb
    have hα₀L : α₀ ∈ L.faces := L.down_closed hα (filter_subset _ _) hα₀ne
    have hβ₀L : β₀ ∈ L.faces := L.down_closed hβ (filter_subset _ _) hβ₀ne
    have hα₀V : (α₀ : Set E) ⊆ V₀ := fun e he => (Finset.mem_filter.1 he).2
    have hβ₀V : (β₀ : Set E) ⊆ V₀ := fun e he => (Finset.mem_filter.1 he).2
    let a₀ : E → ℝ := fun e => a e / m
    let b₀ : E → ℝ := fun e => b e / m
    have ha₀0 : ∀ e, 0 ≤ a₀ e := fun e => div_nonneg (ha0 e) hmpos.le
    have hb₀0 : ∀ e, 0 ≤ b₀ e := fun e => div_nonneg (hb0 e) hmpos.le
    have ha₀1 : ∑ e ∈ α₀, a₀ e = 1 := by
      rw [← Finset.sum_div, hma]; exact div_self hmpos.ne'
    have hb₀1 : ∑ e ∈ β₀, b₀ e = 1 := by
      rw [← Finset.sum_div, hmb]; exact div_self hmpos.ne'
    have haz' : ∀ e ∈ U₀, e ∉ α₀ → a e = 0 := fun e heU he => haz e he heU
    have hbz' : ∀ e ∈ U₀, e ∉ β₀ → b e = 0 := fun e heU he => hbz e he heU
    have hx₀ : ∑ e ∈ α₀, a₀ e • e ∈ convexHull ℝ (α₀ : Set E) :=
      (convex_convexHull ℝ _).sum_mem (fun e _ => ha₀0 e) ha₀1 fun e he => subset_convexHull ℝ _ he
    have hy₀ : ∑ e ∈ β₀, b₀ e • e ∈ convexHull ℝ (β₀ : Set E) :=
      (convex_convexHull ℝ _).sum_mem (fun e _ => hb₀0 e) hb₀1 fun e he => subset_convexHull ℝ _ he
    have hfeq : f (∑ e ∈ α₀, a₀ e • e) = f (∑ e ∈ β₀, b₀ e • e) := by
      rw [eq_sum_of_affOn hf hα₀L ha₀0 ha₀1, eq_sum_of_affOn hf hβ₀L hb₀0 hb₀1]
      simp only [a₀, b₀]
      rw [sum_div_smul, sum_div_smul, sum_smul_eq_of_vanish hα₀U haz' f,
        sum_smul_eq_of_vanish hβ₀U hbz' f, hF]
    have heq := hinj (mem_iUnion₂.2 ⟨α₀, hα₀L, mem_iUnion.2 ⟨hα₀V, hx₀⟩⟩)
      (mem_iUnion₂.2 ⟨β₀, hβ₀L, mem_iUnion.2 ⟨hβ₀V, hy₀⟩⟩) hfeq
    simp only [a₀, b₀] at heq
    rw [show ∑ e ∈ α₀, (a e / m) • e = m⁻¹ • ∑ e ∈ α₀, a e • e from sum_div_smul α₀ a m id,
      show ∑ e ∈ β₀, (b e / m) • e = m⁻¹ • ∑ e ∈ β₀, b e • e from sum_div_smul β₀ b m id,
      show ∑ e ∈ α₀, a e • e = ∑ e ∈ U₀, a e • e from sum_smul_eq_of_vanish hα₀U haz' id,
      show ∑ e ∈ β₀, b e • e = ∑ e ∈ U₀, b e • e from sum_smul_eq_of_vanish hβ₀U hbz' id] at heq
    exact smul_right_injective E (inv_ne_zero hmpos.ne') heq
  · -- no fixed mass
    have ha00 : ∀ e ∈ U₀, a e = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun e _ => ha0 e).1 hm0.symm
    have hb00 : ∀ e ∈ U₀, b e = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun e _ => hb0 e).1 (hm ▸ hm0.symm)
    rw [sum_eq_zero fun e he => by rw [ha00 e he, zero_smul],
      sum_eq_zero fun e he => by rw [hb00 e he, zero_smul]]

end RelCoinc

/-- **The coincidence bound with a fixed full subcomplex** . The
vertices in `V₀` are fixed, `f` is injective on the simplices spanned by `V₀`, and the other
values are generic relative to those on `V₀` and among themselves. Then for two simplices `α`,
`β` the values `f x = f y` of the unequal coincidences `x ∈ α`, `y ∈ β`, `x ≠ y`, form a set of
dimension `≤ #α + #β - 2 - d` (empty if the bound is negative). -/
def RelCoincDimStmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    (d : ℕ) (L : SimplicialComplex ℝ E) (f : E → Fin d → ℝ) (V₀ : Set E),
    L.faces.Finite → AffOn L f → V₀ ⊆ L.vertices →
    InjOn f (⋃ α ∈ L.faces, ⋃ (_ : (α : Set E) ⊆ V₀), convexHull ℝ (α : Set E)) →
    RelGeneric V₀ (L.vertices \ V₀) f → VertexGeneric (L.vertices \ V₀) f →
    ∀ α ∈ L.faces, ∀ β ∈ L.faces,
      DimLE {z | ∃ x ∈ convexHull ℝ (α : Set E), ∃ y ∈ convexHull ℝ (β : Set E),
        x ≠ y ∧ f x = f y ∧ z = f x} ((#α : ℤ) + #β - 2 - d)

theorem relCoincDim : RelCoincDimStmt := by
  intro E _ _ _ _ d L f V₀ hL hf hV₀ hinj hrel hvg α hα β hβ
  by_cases hex : ∃ x ∈ convexHull ℝ (α : Set E), ∃ y ∈ convexHull ℝ (β : Set E),
      x ≠ y ∧ f x = f y
  · obtain ⟨x, hx, y, hy, hne, hxy⟩ := hex
    rcases Nat.eq_zero_or_pos d with hd0 | hd
    · -- `d = 0`: one point
      subst hd0
      have hαne : α.Nonempty := L.nonempty_of_mem_faces hα
      have hβne : β.Nonempty := L.nonempty_of_mem_faces hβ
      refine dimLE_of_subset (P := ⊤) (fun _ _ => AffineSubspace.mem_top ℝ _ _) ?_
      rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun]
      have := hαne.card_pos
      have := hβne.card_pos
      push_cast
      omega
    rcases finrank_inf_le_of_relGeneric hf hrel hvg hα hβ hx hy hxy with hall | ⟨-, hrk⟩
    · exact absurd (eq_of_forall_affOn_eq hL hf hV₀ hinj hd hα hβ hx hy hxy hall) hne
    · refine dimLE_of_subset ?_ hrk
      rintro _ ⟨x', hx', y', hy', -, hxy', rfl⟩
      exact (AffineSubspace.mem_inf_iff _ _ _).2 ⟨mem_affineSpan_image_of_affOn hf hα hx',
        hxy' ▸ mem_affineSpan_image_of_affOn hf hβ hy'⟩
  · refine (dimLE_empty _).mono ?_ le_rfl
    rintro _ ⟨x, hx, y, hy, hne, hxy, rfl⟩
    exact hex ⟨x, hx, y, hy, hne, hxy⟩

/-! ### The perturbation keeping embedded subcomplexes -/

/-- A pair of faces on which `f` is injective is clean iff `f` is injective on their union. -/
theorem clean_iff_injOn_union {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {σ η : Finset (Fin (N + 1))}
    (hσ : InjOn f (face σ)) (hη : InjOn f (face η)) :
    Clean f σ η ↔ InjOn f (face σ ∪ face η) := by
  have hsp : spaceOf ({η} : Set (Finset (Fin (N + 1)))) = face η := by simp [spaceOf]
  constructor
  · intro hc
    have := injOn_union_of_clean (S := {η}) hσ (hsp ▸ hη) (by simpa using hc)
    rwa [hsp, union_comm] at this
  · intro hinj
    rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
    have hxy' := hinj (Or.inl hx) (Or.inr hy) hxy.symm
    subst hxy'
    exact ⟨x, by rw [face_inter]; exact ⟨hx, hy⟩, rfl⟩

/-- **The perturbation keeping finitely many embedded subcomplexes** .
A map with Weber's invariant can be moved by less than `ε` into general position on all pairs of
faces, keeping the invariant and the injectivity on finitely many given unions of faces. -/
def GPPerturbStmt : Prop :=
  ∀ (N d : ℕ) (K : Cx N) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ), WInv K f →
  ∀ (ι : Type) [Finite ι] (T : ι → Set (Finset (Fin (N + 1)))), (∀ i, T i ⊆ K.faces) →
    (∀ i, InjOn f (spaceOf (T i))) → ∀ ε > 0,
    ∃ g : (Fin (N + 1) → ℝ) → Fin d → ℝ, WInv K g ∧ GenPosAll K g ∧
      (∀ i, InjOn g (spaceOf (T i))) ∧ ∀ x ∈ K.space, dist (g x) (f x) < ε

theorem gpPerturb : GPPerturbStmt := by
  intro N d K f hf ι _ T hTK hTinj ε hε
  obtain ⟨L, hL, hfL⟩ := exists_subdiv_affOn hf.1
  obtain ⟨g, hgL, -, -, hgvg, hgd, hinj, hdis⟩ :=
    exists_relGeneric_perturb_union (V₀ := ∅) hL hfL (empty_subset _) hε
  have hspace : ∀ S : Set (Finset (Fin (N + 1))), S ⊆ K.faces → InjOn f (spaceOf S) →
      InjOn g (spaceOf S) := by
    intro S hS hinjS
    refine hinj _ (fun x hx => ?_) hinjS
    obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.1 hx
    obtain ⟨α, hα, hxα, hασ⟩ := hL.exists_carrier (hS hσ) hxσ
    exact ⟨α, hα, hxα, hασ.trans (subset_biUnion_of_mem (u := fun τ => face τ) hσ)⟩
  have hsp : ∀ σ : Finset (Fin (N + 1)), spaceOf ({σ} : Set (Finset (Fin (N + 1)))) = face σ :=
    fun σ => by simp [spaceOf]
  refine ⟨g, ⟨hL.isPLOn hgL, fun σ hσ => ?_, fun σ hσ τ hτ hστ =>
    hdis σ hσ τ hτ (hf.2.2 σ hσ τ hτ hστ)⟩, fun T' hT' τ hτ hτT' => ?_,
    fun i => hspace _ (hTK i) (hTinj i), hgd⟩
  · have := hspace {σ} (singleton_subset_iff.2 hσ) (by rw [hsp]; exact hf.2.1 σ hσ)
    rwa [hsp] at this
  · rw [Set.sdiff_empty] at hgvg
    exact genPos_of_vertexGeneric hL hgL hgvg hT' hτ hτT'

end TopComb.HW
