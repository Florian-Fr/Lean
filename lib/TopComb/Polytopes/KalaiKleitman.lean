module

public import TopComb.Polytopes.ActiveConstraints
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# The recursion of Kalai and Kleitman for increasing edge paths

Let `P` be the set of the solutions of finitely many inequalities in an affine subspace of dimension
`d`, and let `v` be a vertex of `P`. The number of steps of an increasing edge path from `v` to the
top of `P` is bounded in terms of `d` and of the number of the inequalities that are active for `v`.

* `TopComb.Polytopes.StepsSuffice g c d n k`: in dimension `d`, for every vertex with at most `n`
  active inequalities `k` steps suffice. In the book of G. M. Ziegler the least such `k` is called
  `H̄(d, n)`.
* `TopComb.Polytopes.StepsSuffice.succ`: **the recursion of G. Kalai and D. J. Kleitman**:
  `H̄(d + 1, n + 1) ≤ H̄(d + 1, a) + H̄(d, n) + H̄(d + 1, b)` for `n ≤ a + b`.
* `TopComb.Polytopes.stepBound`: the numbers that the recursion gives for `a = ⌊(n + 1) / 2⌋` and
  `b = ⌊n / 2⌋`; `TopComb.Polytopes.stepsSuffice_stepBound`: they are upper bounds.

## References

* G. Kalai, D. J. Kleitman, *A quasi-polynomial bound for the diameter of graphs of polyhedra*,
  Bull. Amer. Math. Soc. 26 (1992), 315–316.
* G. Kalai, *A subexponential randomized simplex algorithm*, Proc. 24th ACM Symposium on the Theory
  of Computing (1992), 475–482.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Theorem 3.10.
-/

@[expose] public section

open Set Module

namespace TopComb.Polytopes

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} {A : AffineSubspace ℝ E}
  {g : ι → (E →ᵃ[ℝ] ℝ)} {c : E →ₗ[ℝ] ℝ} {I : Finset ι} {u v : E}

/-! ### Dimension at most one, and vertices without active inequalities -/

/-- A vertex is not the midpoint of a segment in the set. -/
theorem eq_zero_of_add_mem_sub_mem {P : Set E} (hv : v ∈ P.extremePoints ℝ) {w : E}
    (h : v + w ∈ P) (h' : v - w ∈ P) : w = 0 := by
  have := hv.2 h h' ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  exact add_eq_left.1 this

/-- In dimension at least two a vertex without active inequalities is at the top. -/
theorem le_of_forall_not_isActive [FiniteDimensional ℝ E] (hd : 2 ≤ finrank ℝ A.direction)
    (hv : v ∈ (rowPolyhedron A g I).extremePoints ℝ)
    (h : ∀ i ∈ I, ¬IsActive (rowPolyhedron A g I) g c v i) :
    ∀ x ∈ rowPolyhedron A g I, c x ≤ c v := by
  intro x hx
  by_contra! hcx
  obtain ⟨⟨w, hwA⟩, hw, hw0⟩ : ∃ w : A.direction, w ∈ LinearMap.ker (c.domRestrict A.direction) ∧
      w ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun h0 => ?_
    have h1 := (c.domRestrict A.direction).finrank_range_add_finrank_ker
    have h2 := Submodule.finrank_le (LinearMap.range (c.domRestrict A.direction))
    rw [h0, finrank_bot, finrank_self] at *
    omega
  replace hw : c w = 0 := hw
  replace hw0 : w ≠ 0 := fun h => hw0 (Subtype.ext h)
  -- the line through `x` in the direction `w` is contained in the polyhedron
  have hline : ∀ s : ℝ, x + s • w ∈ rowPolyhedron A g I := by
    intro s
    by_contra hs
    have hA : x + s • w ∈ A := by
      rw [add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction (A.direction.smul_mem s hwA) hx.1
    obtain ⟨t, -, -, hz, i, hi, -, hiz⟩ := exists_first_row hx hA hs
    refine h i hi ⟨_, hz, ?_, hiz⟩
    simpa [hw] using hcx
  have hlin : ∀ i ∈ I, (g i).linear w = 0 := by
    intro i hi
    by_contra h0
    have h1 := (hline ((1 - g i x) / (g i).linear w)).2 i hi
    have h2 := (g i).map_vadd x (((1 - g i x) / (g i).linear w) • w)
    rw [vadd_eq_add, vadd_eq_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ h0, add_comm] at h2
    linarith
  have hmem : ∀ s : ℝ, v + s • w ∈ rowPolyhedron A g I := fun s => by
    refine ⟨?_, fun i hi => ?_⟩
    · rw [add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction (A.direction.smul_mem s hwA) hv.1.1
    · have h2 := (g i).map_vadd v (s • w)
      rw [vadd_eq_add, vadd_eq_add, map_smul, hlin i hi, smul_zero, zero_add, add_comm] at h2
      exact h2.trans_le (hv.1.2 i hi)
  exact hw0 (eq_zero_of_add_mem_sub_mem hv (by simpa using hmem 1)
    (by simpa [sub_eq_add_neg] using hmem (-1)))

/-- In dimension one the top is reached with at most one step. -/
theorem reachesTop_one_of_finrank_eq_one (hd : finrank ℝ A.direction = 1)
    (hv : v ∈ (rowPolyhedron A g I).extremePoints ℝ) : ReachesTop (rowPolyhedron A g I) c 1 v := by
  by_cases htop : ∀ x ∈ rowPolyhedron A g I, c x ≤ c v
  · exact .top 1 htop
  push Not at htop
  obtain ⟨x, hx, hcx⟩ := htop
  have hxv : x - v ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h] at hcx
    exact hcx.false
  have hc0 : 0 < c (x - v) := by
    rw [map_sub]
    linarith
  have hray : ∀ q ∈ rowPolyhedron A g I, ∃ s : ℝ, 0 ≤ s ∧ v + s • (x - v) = q := by
    intro q hq
    have h1 : (⟨x - v, A.vsub_mem_direction hx.1 hv.1.1⟩ : A.direction) ≠ 0 :=
      fun h => hxv (congrArg Subtype.val h)
    obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_ne_zero' _ h1).1 hd
      ⟨q - v, A.vsub_mem_direction hq.1 hv.1.1⟩
    have hs' : s • (x - v) = q - v := congrArg Subtype.val hs
    have hq' : v + s • (x - v) = q := by rw [hs', add_sub_cancel]
    refine ⟨s, ?_, hq'⟩
    by_contra! hs0
    have h2 := hv.2 hx hq ⟨-s / (1 - s), 1 / (1 - s), div_pos (by linarith) (by linarith),
      div_pos one_pos (by linarith), by rw [← add_div, div_eq_one_iff_eq (by linarith)]; ring, ?_⟩
    · exact hxv (sub_eq_zero.2 h2)
    · have h3 : (1 - s) ≠ 0 := by linarith
      have h4 : (-s / (1 - s)) • x + (1 / (1 - s)) • q =
          (1 - s)⁻¹ • ((-s) • x + (v + s • (x - v))) := by
        rw [hq', smul_add, smul_smul, div_eq_inv_mul, div_eq_inv_mul, mul_one]
      rw [h4, show (-s) • x + (v + s • (x - v)) = (1 - s) • v by module, smul_smul,
        inv_mul_cancel₀ h3, one_smul]
  by_cases hall : ∀ s : ℝ, 0 ≤ s → v + s • (x - v) ∈ rowPolyhedron A g I
  · refine .ray 0 hc0 ?_
    have : (fun t : ℝ => v + t • (x - v)) '' Ici 0 = rowPolyhedron A g I :=
      Subset.antisymm (by rintro _ ⟨s, hs, rfl⟩; exact hall s hs) hray
    rw [this]
  · push Not at hall
    obtain ⟨s, hs, hy⟩ := hall
    have hs0 : 0 < s := hs.lt_of_ne fun h => hy (by rw [← h, zero_smul, add_zero]; exact hv.1)
    have hyA : v + s • (x - v) ∈ A := by
      rw [add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (A.direction.smul_mem s (A.vsub_mem_direction hx.1 hv.1.1)) hv.1.1
    obtain ⟨t, ht, hz, -, hseg⟩ := exists_segment hv.1 hyA hy fun i hi hiy => by
      refine (hv.1.2 i hi).lt_of_ne fun h0 => ?_
      have := hx.2 i hi
      rw [affineMap_add_smul_sub, h0] at hiy
      nlinarith
    rw [add_sub_cancel_left, smul_smul] at hz hseg
    have heq : rowPolyhedron A g I = segment ℝ v (v + (t * s) • (x - v)) := by
      refine Subset.antisymm (fun q hq => ?_) (convex_rowPolyhedron.segment_subset hv.1 hz)
      obtain ⟨r, hr, rfl⟩ := hray q hq
      have := hseg (r / s) (div_nonneg hr hs)
      rw [smul_smul, div_mul_cancel₀ _ hs0.ne'] at this
      exact this hq
    have hts : 0 < t * s := mul_pos ht hs0
    refine .step (v := v + (t * s) • (x - v)) ?_ (heq ▸ .refl ℝ _) (.top 0 fun q hq => ?_)
    · rw [map_add, map_smul, smul_eq_mul]
      nlinarith
    · rw [heq, segment_eq_image'] at hq
      obtain ⟨r, ⟨hr0, hr1⟩, rfl⟩ := hq
      simp only [add_sub_cancel_left, map_add, map_smul, smul_eq_mul]
      nlinarith [mul_pos hts hc0]

/-! ### The recursion -/

open scoped Classical in
/-- **`k` steps suffice** in dimension `d` with at most `n` active inequalities: let `P` be the set
of the solutions of finitely many of the inequalities `g i x ≤ 0` in an affine subspace of dimension
`d` on which none of them is constant. From every vertex of `P` with at most `n` active inequalities
an increasing edge path with at most `k` steps leads to the top. -/
def StepsSuffice (g : ι → (E →ᵃ[ℝ] ℝ)) (c : E →ₗ[ℝ] ℝ) (d n k : ℕ) : Prop :=
  ∀ (A : AffineSubspace ℝ E) (I : Finset ι), finrank ℝ A.direction = d →
    (∀ i ∈ I, ∃ w ∈ A.direction, (g i).linear w ≠ 0) →
      ∀ v ∈ (rowPolyhedron A g I).extremePoints ℝ,
        (I.filter (IsActive (rowPolyhedron A g I) g c v)).card ≤ n →
          ReachesTop (rowPolyhedron A g I) c k v

variable {d n k l m a b : ℕ}

theorem StepsSuffice.mono (h : StepsSuffice g c d n k) (hkl : k ≤ l) : StepsSuffice g c d n l :=
  fun A I hd hI v hv hn => (h A I hd hI v hv hn).mono hkl

theorem StepsSuffice.anti (h : StepsSuffice g c d n k) (hmn : m ≤ n) : StepsSuffice g c d m k :=
  fun A I hd hI v hv hn => h A I hd hI v hv (hn.trans hmn)

/-- In dimension zero no step is necessary. -/
theorem stepsSuffice_zero [FiniteDimensional ℝ E] : StepsSuffice g c 0 n 0 := by
  intro A I hd _ v hv _
  refine .top 0 fun x hx => ?_
  have h := A.vsub_mem_direction hx.1 hv.1.1
  rw [Submodule.finrank_eq_zero.1 hd, Submodule.mem_bot, vsub_eq_sub, sub_eq_zero] at h
  rw [h]

/-- In dimension one a step suffices. -/
theorem stepsSuffice_one : StepsSuffice g c 1 n 1 := fun _ _ hd _ _ hv _ =>
  reachesTop_one_of_finrank_eq_one hd hv

/-- In dimension at least two no step is necessary if there are no active inequalities. -/
theorem stepsSuffice_no_active [FiniteDimensional ℝ E] (hd : 2 ≤ d) : StepsSuffice g c d 0 0 := by
  classical
  intro A I hdA _ v hv hn
  refine .top 0 (le_of_forall_not_isActive (hd.trans_eq hdA.symm) hv fun i hi h => ?_)
  rw [Nat.le_zero, Finset.card_eq_zero] at hn
  exact Finset.notMem_empty i (hn ▸ Finset.mem_filter.2 ⟨hi, by convert h⟩)

/-- The points of a polyhedron at which an inequality is an equation form an extreme subset. -/
theorem isExtreme_row {i : ι} (hi : i ∈ I) :
    IsExtreme ℝ (rowPolyhedron A g I) {x ∈ rowPolyhedron A g I | g i x = 0} := by
  refine ⟨fun x hx => hx.1, ?_⟩
  rintro x hx y hy z ⟨-, hz⟩ ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨hx, ?_⟩
  rw [Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul] at hz
  have h1 := hx.2 i hi
  have h2 := hy.2 i hi
  nlinarith [mul_nonneg ha.le (neg_nonneg.2 h1), mul_nonneg hb.le (neg_nonneg.2 h2)]

/-- **A facet as a polyhedron of smaller dimension**: from a vertex of `P` at which the inequality
`i` is an equation, an increasing path leads to the top of `P`, or to a point at which `c` is
maximal on the set of the points of `P` with `g i x = 0`. -/
theorem StepsSuffice.exists_max_row [FiniteDimensional ℝ E] (h : StepsSuffice g c d n k)
    (hd : finrank ℝ A.direction = d + 1) (hI : ∀ i ∈ I, ∃ w ∈ A.direction, (g i).linear w ≠ 0)
    {i : ι} (hi : i ∈ I) (hu : u ∈ (rowPolyhedron A g I).extremePoints ℝ) (h0 : g i u = 0)
    {S : Finset ι} (hS : S.card ≤ n + 1) (hiS : i ∈ S)
    (hact : ∀ j ∈ I, IsActive (rowPolyhedron A g I) g c u j → j ∈ S) :
    ReachesTop (rowPolyhedron A g I) c k u ∨
      ∃ w ∈ {x ∈ rowPolyhedron A g I | g i x = 0}, IncreasingPath (rowPolyhedron A g I) c k u w ∧
        ∀ x ∈ {x ∈ rowPolyhedron A g I | g i x = 0}, c x ≤ c w := by
  classical
  let B : AffineSubspace ℝ E := A ⊓ AffineSubspace.mk' u (LinearMap.ker (g i).linear)
  have hval : ∀ (j : ι) (x : E), (g j).linear (x - u) = g j x - g j u := fun j x =>
    (g j).linear_apply_vsub x u
  have hB : ∀ x, x ∈ B ↔ x ∈ A ∧ g i x = 0 := by
    intro x
    rw [AffineSubspace.mem_inf_iff, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, hval,
      h0,
      sub_zero]
  have huB : u ∈ B := (hB u).2 ⟨hu.1.1, h0⟩
  have hdir : B.direction = A.direction ⊓ LinearMap.ker (g i).linear := by
    rw [AffineSubspace.direction_inf_of_mem hu.1.1 (AffineSubspace.self_mem_mk' _ _),
      AffineSubspace.direction_mk']
  have hBd : finrank ℝ B.direction = d := by
    obtain ⟨w, hw, hw0⟩ := hI i hi
    have hne : (g i).linear.domRestrict A.direction ≠ 0 := fun h =>
      hw0 (LinearMap.congr_fun h ⟨w, hw⟩)
    have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero hne
    have h2 : B.direction = (LinearMap.ker ((g i).linear.domRestrict A.direction)).map
        A.direction.subtype := by
      rw [hdir, LinearMap.domRestrict, LinearMap.ker_comp, Submodule.map_comap_subtype]
    rw [h2, LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
      A.direction.injective_subtype _).symm]
    omega
  let J := I.filter fun j => ∃ w ∈ B.direction, (g j).linear w ≠ 0
  have hF : {x ∈ rowPolyhedron A g I | g i x = 0} = rowPolyhedron B g J := by
    ext x
    constructor
    · rintro ⟨hx, hx0⟩
      exact ⟨(hB x).2 ⟨hx.1, hx0⟩, fun j hj => hx.2 j (Finset.mem_filter.1 hj).1⟩
    · intro hx
      have hxA := (hB x).1 hx.1
      refine ⟨⟨hxA.1, fun j hj => ?_⟩, hxA.2⟩
      by_cases hjJ : ∃ w ∈ B.direction, (g j).linear w ≠ 0
      · exact hx.2 j (Finset.mem_filter.2 ⟨hj, hjJ⟩)
      · push Not at hjJ
        have h1 := hjJ (x - u) (B.vsub_mem_direction hx.1 huB)
        rw [hval, sub_eq_zero] at h1
        exact h1.trans_le (hu.1.2 j hj)
  have hext := isExtreme_row (A := A) (g := g) hi
  have huF : u ∈ {x ∈ rowPolyhedron A g I | g i x = 0} := ⟨hu.1, h0⟩
  refine ReachesTop.of_isExtreme hext huF ?_
  rw [hF]
  refine h B J hBd (fun j hj => (Finset.mem_filter.1 hj).2) u ?_ ?_
  · rw [← hF, hext.extremePoints_eq]
    exact ⟨huF, hu⟩
  · rw [← Nat.lt_succ_iff]
    refine lt_of_lt_of_le
      (Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨i, hiS, ?_⟩)) hS
    · intro j hj
      obtain ⟨hjJ, x, hx, hcx, hjx⟩ := Finset.mem_filter.1 hj
      rw [← hF] at hx
      exact hact j (Finset.mem_filter.1 hjJ).1 ⟨x, hx.1, hcx, hjx⟩
    · intro hiJ
      obtain ⟨w, hw, hw0⟩ := (Finset.mem_filter.1 (Finset.mem_filter.1 hiJ).1).2
      rw [hdir] at hw
      exact hw0 hw.2

/-- **The recursion of Kalai and Kleitman.** Let `n ≤ a + b`. If in dimension `d + 1` with at most
`a` active inequalities `k` steps suffice, in dimension `d` with at most `n` active inequalities `l`
steps, and in dimension `d + 1` with at most `b` active inequalities `m` steps, then in dimension
`d + 1` with at most `n + 1` active inequalities `k + l + m` steps suffice. -/
theorem StepsSuffice.succ [FiniteDimensional ℝ E] (hk : StepsSuffice g c (d + 1) a k)
    (hl : StepsSuffice g c d n l) (hm : StepsSuffice g c (d + 1) b m) (hn : n ≤ a + b) :
    StepsSuffice g c (d + 1) (n + 1) (k + l + m) := by
  classical
  intro A I hd hI v hv hcard
  set P := rowPolyhedron A g I with hP
  let G := I.filter (IsActive P g c v)
  replace hcard : G.card ≤ n + 1 := by convert hcard
  -- the active inequalities that are equations at the end of a path with at most `k` steps
  let R := G.filter fun i => ∃ u, IncreasingPath P c k v u ∧ g i u = 0
  by_cases hR : R.card ≤ a
  · -- omit the inequalities in `G \ R` and those that are not active and strict at `v`
    let J := I.filter fun i => i ∈ R ∨ i ∉ G ∧ g i v = 0
    have hJ : J ⊆ I := Finset.filter_subset _ _
    by_cases hv0 : ∃ i ∈ G, i ∉ R ∧ g i v = 0
    · obtain ⟨i, hi, hiR, h0⟩ := hv0
      exact (hiR (Finset.mem_filter.2 ⟨hi, v, .refl _ _, h0⟩)).elim
    push Not at hv0
    have hlt : ∀ i ∈ I, i ∉ J → g i v < 0 := by
      intro i hi hiJ
      refine (hv.1.2 i hi).lt_of_ne fun h0 => hiJ (Finset.mem_filter.2 ⟨hi, ?_⟩)
      by_cases hiG : i ∈ G
      · by_contra h
        push Not at h
        exact hv0 i hiG h.1 h0
      · exact Or.inr ⟨hiG, h0⟩
    -- points of the larger polyhedron give points of `P` near `v`
    have hnear : ∀ y ∈ rowPolyhedron A g J, ∃ t : ℝ, 0 < t ∧ v + t • (y - v) ∈ P := by
      intro y hy
      by_cases hyP : y ∈ P
      · exact ⟨1, one_pos, by rwa [one_smul, add_sub_cancel]⟩
      · obtain ⟨t, ht, hz, -⟩ := exists_segment hv.1 hy.1 hyP fun i hi hiy =>
          hlt i hi fun h => (hy.2 i h).not_gt hiy
        exact ⟨t, ht, hz⟩
    have hvJ : v ∈ (rowPolyhedron A g J).extremePoints ℝ := by
      refine ⟨rowPolyhedron_anti hJ hv.1, ?_⟩
      rintro x hx y hy ⟨p, q, hp, hq, hpq, hxy⟩
      obtain ⟨s, hs, hxs⟩ := hnear x hx
      obtain ⟨t, ht, hyt⟩ := hnear y hy
      -- a common step length
      have hr : 0 < min s t := lt_min hs ht
      have hshort : ∀ (z : E) (s : ℝ), v + s • (z - v) ∈ P → ∀ r, 0 < r → r ≤ s →
          v + r • (z - v) ∈ P := by
        intro z s hz r hr hrs
        refine convex_rowPolyhedron.segment_subset hv.1 hz ?_
        rw [segment_eq_image']
        refine ⟨r / s,
          ⟨div_nonneg hr.le (hr.le.trans hrs), (div_le_one (hr.trans_le hrs)).2 hrs⟩, ?_⟩
        simp only [add_sub_cancel_left, smul_smul]
        rw [div_mul_cancel₀ _ (hr.trans_le hrs).ne']
      have h1 := hv.2 (hshort x s hxs _ hr (min_le_left _ _))
        (hshort y t hyt _ hr (min_le_right _ _))
        ⟨p, q, hp, hq, hpq, by
          have h2 : p • (v + min s t • (x - v)) + q • (v + min s t • (y - v)) =
              (p + q) • v + min s t • ((p • x + q • y) - (p + q) • v) := by module
          rw [h2, hpq, hxy, one_smul, sub_self, smul_zero, add_zero]⟩
      rw [add_eq_left, smul_eq_zero, sub_eq_zero] at h1
      exact h1.resolve_left hr.ne'
    have hact : (J.filter (IsActive (rowPolyhedron A g J) g c v)).card ≤ a := by
      refine (Finset.card_le_card fun i hi => ?_).trans hR
      obtain ⟨hiJ, x, hx, hcx, h0⟩ := Finset.mem_filter.1 hi
      obtain ⟨hiI, hiR | ⟨hiG, hiv⟩⟩ := Finset.mem_filter.1 hiJ
      · exact hiR
      · refine (hiG (Finset.mem_filter.2 ⟨hiI, ?_⟩)).elim
        obtain ⟨t, ht, hz⟩ := hnear x hx
        refine ⟨_, hz, ?_, by rw [affineMap_add_smul_sub, h0, hiv]; ring⟩
        rw [map_add, map_smul, map_sub, smul_eq_mul]
        nlinarith
    have hpath := hk A J hd (fun i hi => hI i (hJ hi)) v hvJ (by convert hact)
    have hK : ∀ i ∈ I, i ∉ J → IsActive P g c v i → i ∈ ((G \ R : Finset ι) : Set ι) := by
      intro i hi hiJ hia
      have hiG : i ∈ G := Finset.mem_filter.2 ⟨hi, hia⟩
      exact Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hiG, fun hiR =>
        hiJ (Finset.mem_filter.2 ⟨hi, Or.inl hiR⟩)⟩)
    rcases hpath.of_subset hJ hv.1 hK
        (fun i hi hiJ h0 => ((hlt i hi hiJ).ne h0).elim) with h | ⟨i, hi, z, -, hz, h0⟩
    · exact h.mono (by omega)
    · obtain ⟨hiG, hiR⟩ := Finset.mem_sdiff.1 (Finset.mem_coe.1 hi)
      exact (hiR (Finset.mem_filter.2 ⟨hiG, z, hz, h0⟩)).elim
  · push Not at hR
    by_cases htop : ReachesTop P c (k + l) v
    · exact htop.mono (Nat.le_add_right _ _)
    -- in every facet that can be reached there is a highest point that can be reached
    have hmax : ∀ i ∈ R, ∃ w, IncreasingPath P c (k + l) v w ∧ ∀ x ∈ P, g i x = 0 → c x ≤ c w := by
      intro i hi
      obtain ⟨hiG, u, hu, h0⟩ := Finset.mem_filter.1 hi
      have hiI := (Finset.mem_filter.1 hiG).1
      rcases hl.exists_max_row hd hI hiI (hu.mem_extremePoints hv) h0 hcard hiG
        (fun j hj ⟨x, hx, hcx, hjx⟩ =>
          Finset.mem_filter.2 ⟨hj, x, hx, hu.le.trans_lt hcx, hjx⟩) with
        h | ⟨w, -, hw, hwmax⟩
      · exact (htop (hu.reachesTop h)).elim
      · exact ⟨w, hu.trans hw, fun x hx hx0 => hwmax x ⟨hx, hx0⟩⟩
    choose! f hf hfmax using hmax
    obtain ⟨i, hi, himax⟩ := R.exists_max_image (fun i => c (f i))
      (Finset.card_pos.1 (Nat.zero_le _ |>.trans_lt hR))
    refine (hf i hi).reachesTop (hm A I hd hI _ ((hf i hi).mem_extremePoints hv) ?_)
    -- the inequalities in `R` are not active for the highest of these points
    have hsub : (I.filter (IsActive P g c (f i))) ⊆ G \ R := by
      intro j hj
      obtain ⟨hjI, x, hx, hcx, h0⟩ := Finset.mem_filter.1 hj
      refine Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hjI, x, hx, (hf i hi).le.trans_lt hcx, h0⟩,
        fun hjR => ?_⟩
      exact ((hfmax j hjR x hx h0).trans (himax j hjR)).not_gt hcx
    have h1 := Finset.card_le_card hsub
    have h2 : (G \ R).card + R.card = G.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have h3 : (I.filter (IsActive P g c (f i))).card ≤ b := by omega
    convert h3

/-! ### The numbers of the recursion -/

/-- The numbers that the recursion of Kalai and Kleitman gives for the number of steps in dimension
`d` with at most `n` active inequalities. -/
def stepBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, _ => 1
  | _ + 2, 0 => 0
  | d + 2, n + 1 =>
    stepBound (d + 2) ((n + 1) / 2) + stepBound (d + 1) n + stepBound (d + 2) (n / 2)
termination_by d n => (d, n)
decreasing_by all_goals simp_wf; omega

/-- **`stepBound d n` steps suffice** in dimension `d` with at most `n` active inequalities. -/
theorem stepsSuffice_stepBound [FiniteDimensional ℝ E] (g : ι → (E →ᵃ[ℝ] ℝ)) (c : E →ₗ[ℝ] ℝ)
    (d n : ℕ) : StepsSuffice g c d n (stepBound d n) := by
  induction d, n using stepBound.induct with
  | case1 n => rw [stepBound]; exact stepsSuffice_zero
  | case2 n => rw [stepBound]; exact stepsSuffice_one
  | case3 d => rw [stepBound]; exact stepsSuffice_no_active (Nat.le_add_left 2 d)
  | case4 d n h1 h2 h3 =>
    rw [stepBound]
    exact h1.succ h2 h3 (by omega)

end TopComb.Polytopes
