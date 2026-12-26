module

public import TopComb.PointedConvergence.Limits
public import Mathlib.Topology.MetricSpace.Completion

/-!
# Gromov's precompactness theorem for pointed spaces

Let `(X i, p i)` be pointed metric spaces whose balls are uniformly totally bounded along an
ultrafilter `U`: for all `r` and `ε > 0` there is a number `N` such that the balls of radius `r`
about `p i` have an `ε`-net of at most `N` points, for all `i` in a set of `U`. Then the spaces
converge along `U` to a proper metric space. The limit is constructed from finite nets: for every
`k` choose `N k` points `x i k 0, x i k 1, …` in the ball of radius `k` about `p i` that form a
`1 / (k + 1)`-net. The limits along `U` of the distances of these points define a pseudometric on
the countable set of the labels `(k, j)`, and the limit is the completion of this space.

For a sequence of spaces and an ultrafilter that contains the complements of finite sets, the
definition of convergence yields a subsequence that converges to the same limit. This is the theorem
of M. Gromov for pointed spaces.

## Main results

* `UniformNets.exists_tendstoPointed`: limits along ultrafilters.
* `UniformNets.exists_subseq_tendstoPointed`: convergent subsequences.
* `uniformNets_iff_forall_subseq`: a sequence of spaces has uniformly totally bounded balls if and
  only if every subsequence has a further subsequence that converges to a proper space.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 8.1.10
-/

@[expose] public section

open Filter Metric Set Topology TopComb.MetricConvergence

namespace TopComb.PointedConvergence

/-! ### The space of labels -/

section Labels

variable {ι : Type*} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]

/-- Families of points in the spaces `X i`, indexed by a set `A`, whose distances are bounded for
each pair of indices, have distances that converge along every ultrafilter. -/
private theorem exists_tendsto_dist (U : Ultrafilter ι) {A : Type*} (x : ∀ i, A → X i)
    (hx : ∀ a b, ∃ D : ℝ, ∀ᶠ i in U, dist (x i a) (x i b) ≤ D) (a b : A) :
    ∃ d, Tendsto (fun i ↦ dist (x i a) (x i b)) U (𝓝 d) := by
  obtain ⟨D, hD⟩ := hx a b
  obtain ⟨d, -, hd⟩ := (isCompact_Icc (a := 0) (b := D)).ultrafilter_le_nhds
    (U.map fun i ↦ dist (x i a) (x i b)) (by
      rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      exact hD.mono fun i hi ↦ ⟨dist_nonneg, hi⟩)
  exact ⟨d, hd⟩

/-- **Limits of configurations of points.** Families of points in the spaces `X i`, indexed by a
set `A`, whose distances are bounded for each pair of indices, have a limit along every ultrafilter:
a pseudometric on `A`. -/
theorem exists_pseudoMetricSpace_tendsto_dist (U : Ultrafilter ι) {A : Type*} (x : ∀ i, A → X i)
    (hx : ∀ a b, ∃ D : ℝ, ∀ᶠ i in U, dist (x i a) (x i b) ≤ D) :
    ∃ m : PseudoMetricSpace A,
      ∀ a b, Tendsto (fun i ↦ dist (x i a) (x i b)) U (𝓝 (m.dist a b)) := by
  choose d hd using exists_tendsto_dist U x hx
  refine ⟨{
    dist := d
    dist_self := fun a ↦ tendsto_nhds_unique (hd a a) (by simp)
    dist_comm := fun a b ↦ tendsto_nhds_unique (hd a b) (by simpa only [dist_comm] using hd b a)
    dist_triangle := fun a b c ↦ le_of_tendsto_of_tendsto (hd a c) ((hd a b).add (hd b c))
      (.of_forall fun _ ↦ dist_triangle _ _ _) }, hd⟩

end Labels

/-! ### The theorem -/

section Precompactness

variable {ι : Type*} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)] {p : ∀ i, X i}

/-- **Limits along ultrafilters.** If the balls about `p i` are uniformly totally bounded along the
ultrafilter `U`, then the pointed spaces `(X i, p i)` converge along `U` to a proper metric
space. -/
theorem UniformNets.exists_tendstoPointed {U : Ultrafilter ι} (h : UniformNets p U) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y) (q : Y), TendstoPointed p U q := by
  classical
  choose N hN using fun k : ℕ ↦ h k (1 / (2 * ((k : ℝ) + 1))) (by positivity)
  -- points `z i k j` of the ball of radius `k`, for `j < N k`, which form a net
  have hz (i : ι) (k : ℕ) : ∃ z : Fin (N k) → X i, (∀ j, z j ∈ closedBall (p i) k) ∧
      (BallHasNet (p i) k (1 / (2 * ((k : ℝ) + 1))) (N k) →
        ∀ x ∈ closedBall (p i) k, ∃ j, dist x (z j) ≤ 1 / ((k : ℝ) + 1)) := by
    by_cases hnet : BallHasNet (p i) k (1 / (2 * ((k : ℝ) + 1))) (N k)
    · obtain ⟨s, hs, hsub, hd⟩ := hnet.exists_subset k.cast_nonneg
      let e := s.equivFin
      refine ⟨fun j ↦ if hj : (j : ℕ) < s.card then e.symm ⟨j, hj⟩ else p i, fun j ↦ ?_,
        fun _ x hx ↦ ?_⟩
      · by_cases hj : (j : ℕ) < s.card
        · simp only [dite_eq_left hj]
          exact hsub _ (e.symm ⟨j, hj⟩).2
        · simp only [dite_eq_right hj]
          exact mem_closedBall_self k.cast_nonneg
      · obtain ⟨y, hy, hxy⟩ := hd x hx
        refine ⟨⟨e ⟨y, hy⟩, (e ⟨y, hy⟩).2.trans_le hs⟩, ?_⟩
        simp only [Fin.is_lt, dite_eq_left, Fin.eta, Equiv.symm_apply_apply]
        refine hxy.trans (le_of_eq ?_)
        field_simp
    · exact ⟨fun _ ↦ p i, fun _ ↦ mem_closedBall_self k.cast_nonneg, fun h ↦ absurd h hnet⟩
  choose z hz1 hz2 using hz
  -- the labels, with an additional label for the base point
  let A : Type := Option (Σ k, Fin (N k))
  let R (a : A) : ℝ := a.elim 0 fun c ↦ c.1
  let x (i : ι) (a : A) : X i := a.elim (p i) fun c ↦ z i c.1 c.2
  have hx (i : ι) : ∀ a, dist (x i a) (p i) ≤ R a := by
    rintro (_ | ⟨k, j⟩)
    · exact (dist_self _).le
    · exact hz1 i k j
  obtain ⟨m, hm⟩ := exists_pseudoMetricSpace_tendsto_dist U x fun a b ↦
    ⟨R a + R b, .of_forall fun i ↦ (dist_triangle_right _ _ (p i)).trans
      (add_le_add (hx i a) (hx i b))⟩
  let _ := m
  let Y : Type := UniformSpace.Completion A
  let o : A := none
  -- every label in the open ball of radius `k` is close to a label `(k, j)`
  have hclose (k : ℕ) (a : A) (ha : dist a o < k) :
      ∃ j, dist a (some ⟨k, j⟩) ≤ 1 / ((k : ℝ) + 1) := by
    have h1 : ∀ᶠ i in U, ∃ j, dist (x i a) (z i k j) ≤ 1 / ((k : ℝ) + 1) := by
      filter_upwards [hN k, (hm a o).eventually_lt_const ha] with i hi hia
      exact hz2 i k hi _ (mem_closedBall.2 hia.le)
    obtain ⟨j, hj⟩ := (Ultrafilter.eventually_exists_iff).1 h1
    exact ⟨j, le_of_tendsto (hm a (some ⟨k, j⟩)) hj⟩
  have hproper : ProperSpace Y := by
    refine properSpace_of_totallyBounded (q := (o : Y)) (totallyBounded_closedBall_iff.2
      fun r ε hε ↦ ?_)
    obtain ⟨k, hk⟩ := exists_nat_gt (max (r + 1) (2 / ε))
    have hk1 := (le_max_left _ _).trans_lt hk
    have hk2 := (le_max_right _ _).trans_lt hk
    refine ⟨(Finset.univ.image fun j : Fin (N k) ↦ ((some ⟨k, j⟩ : A) : Y)).card,
      Finset.univ.image fun j : Fin (N k) ↦ ((some ⟨k, j⟩ : A) : Y), le_rfl, fun y hy ↦ ?_⟩
    obtain ⟨a, ha⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt y
      (lt_min one_pos (half_pos hε))
    have ha1 := ha.trans_le (min_le_left _ _)
    have ha2 := ha.trans_le (min_le_right _ _)
    have hao : dist a o < k := by
      rw [← UniformSpace.Completion.dist_eq]
      linarith [dist_triangle_left (a : Y) o y, mem_closedBall.1 hy]
    obtain ⟨j, hj⟩ := hclose k a hao
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), ?_⟩
    rw [← UniformSpace.Completion.dist_eq] at hj
    have h3 : 1 / ((k : ℝ) + 1) ≤ ε / 2 := by
      rw [div_lt_iff₀ hε] at hk2
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith [dist_triangle y (a : Y) (some ⟨k, j⟩ : A)]
  refine ⟨Y, inferInstance, hproper, (o : Y),
    tendstoPointed_of_forall_ge 8 0 fun r hr ε hε hε1 ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max (r + 1) (1 / ε))
  have hk1 := (le_max_left _ _).trans_lt hk
  have hk2 := (le_max_right _ _).trans_lt hk
  have hkε : 1 / ((k : ℝ) + 1) ≤ ε := by
    rw [div_lt_iff₀ hε] at hk2
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- the labels in use form a finite set
  let F (j : Option (Fin (N k))) : A := j.map (Sigma.mk k)
  have hfin : ∀ᶠ i in U, ∀ j j', |dist (x i (F j)) (x i (F j')) - dist (F j) (F j')| ≤ ε := by
    refine eventually_all.2 fun j ↦ eventually_all.2 fun j' ↦ ?_
    exact (hm (F j) (F j')).eventually (closedBall_mem_nhds _ hε)
  filter_upwards [hN k, hfin] with i hi hij
  have hex (y : X i) (hy : y ∈ closedBall (p i) k) : ∃ j, dist y (x i (F j)) ≤ ε :=
    (hz2 i k hi y hy).elim fun j hj ↦ ⟨some j, hj.trans hkε⟩
  choose! g hg using hex
  have hsub : closedBall (p i) r ⊆ closedBall (p i) k := closedBall_subset_closedBall (by linarith)
  let f (y : X i) : Y := (F (g y) : A)
  have hd (a b : A) : dist (a : Y) (b : Y) = dist a b := UniformSpace.Completion.dist_eq a b
  have h0 : dist (f (p i)) (o : Y) ≤ 4 * ε := by
    have h1 := hg (p i) (mem_closedBall_self k.cast_nonneg)
    have h2 := (abs_le.1 (hij (g (p i)) none)).1
    rw [hd, dist_comm]
    change _ ≤ dist (x i (F (g (p i)))) (p i) - dist (F (g (p i))) o at h2
    rw [dist_comm (x i _)] at h2
    linarith [dist_comm o (F (g (p i)))]
  have h1 : ∀ ⦃y⦄, y ∈ closedBall (p i) r → ∀ ⦃y'⦄, y' ∈ closedBall (p i) r →
      |dist (f y) (f y') - dist y y'| ≤ 4 * ε := fun y hy y' hy' ↦ by
    have h1 := hg y (hsub hy)
    have h2 := hg y' (hsub hy')
    have h3 := abs_le.1 (hij (g y) (g y'))
    have h4 : dist (f y) (f y') = dist (F (g y)) (F (g y')) := hd _ _
    have h5 := dist_triangle4 y (x i (F (g y))) (x i (F (g y'))) y'
    have h6 := dist_triangle4 (x i (F (g y))) y y' (x i (F (g y')))
    rw [dist_comm (x i (F (g y'))) y'] at h5
    rw [dist_comm (x i (F (g y))) y] at h6
    rw [h4]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : ∀ ⦃y⦄, y ∈ closedBall (o : Y) (r - 2 * (4 * ε)) →
      ∃ w ∈ closedBall (p i) r, dist (f w) y ≤ 4 * ε := fun y hy ↦ by
    have hy' : dist y (o : Y) ≤ r - 2 * (4 * ε) := hy
    obtain ⟨a, ha⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt y hε
    have hao : dist a o ≤ r - 7 * ε := by
      rw [← hd]
      linarith [dist_triangle_left (a : Y) o y]
    obtain ⟨j, hj⟩ := hclose k a (by linarith)
    -- the point with the label `(k, j)` lies in the ball, and its image is close to `y`
    have h1 := (abs_le.1 (hij (some j) none)).2
    change dist (x i (F (some j))) (p i) - dist (F (some j)) o ≤ ε at h1
    have h2 : dist (F (some j)) o ≤ r - 6 * ε := by
      change dist (some ⟨k, j⟩ : A) o ≤ _
      linarith [dist_triangle_left (some ⟨k, j⟩ : A) o a]
    have hw : x i (F (some j)) ∈ closedBall (p i) r := by
      rw [mem_closedBall]
      linarith
    refine ⟨x i (F (some j)), hw, ?_⟩
    have h4 := hg _ (hsub hw)
    have h5 := (abs_le.1 (hij (g (x i (F (some j)))) (some j))).1
    have h6 : dist (f (x i (F (some j)))) ((F (some j) : A) : Y) =
      dist (F (g (x i (F (some j))))) (F (some j)) := hd _ _
    have h7 : dist ((F (some j) : A) : Y) (a : Y) ≤ ε := by
      rw [hd, dist_comm]
      exact hj.trans hkε
    rw [dist_comm] at h4
    linarith [dist_triangle4 (f (x i (F (some j)))) ((F (some j) : A) : Y) (a : Y) y,
      dist_comm y (a : Y)]
  refine ⟨Function.update f (p i) (o : Y), ?_⟩
  convert IsPointedApprox.of_dist_base_le h0 h1 h2 using 1
  ring

/-- A sequence of pointed spaces that converges along a filter that contains the complements of the
finite sets, for example an ultrafilter, has a subsequence that converges to the same limit. -/
theorem TendstoPointed.exists_subseq {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)] {p : ∀ n, X n}
    {Y : Type*} [PseudoMetricSpace Y] {q : Y} {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (h : TendstoPointed p l q) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoPointed (fun n ↦ p (φ n)) atTop q := by
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_frequently fun n : ℕ ↦
    ((tendstoPointed_iff_nat.1 h n).frequently.filter_mono hl)
  refine ⟨φ, hφ, fun r ε hε ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max r (2 / ε))
  have hm1 := (le_max_left _ _).trans_lt hm
  have hm2 := (le_max_right _ _).trans_lt hm
  filter_upwards [eventually_ge_atTop m] with n hn
  have hn' : (m : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨f, hf⟩ := hP n
  refine ⟨f, hf.mono (by linarith) ?_ (by positivity)⟩
  rw [div_lt_iff₀ hε] at hm2
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- **Gromov's precompactness theorem for pointed spaces.** Let `(X n, p n)` be a sequence of
pointed metric spaces such that for all `r` and `ε > 0` there is a number `N` such that for all
large `n` the ball of radius `r` about `p n` has an `ε`-net of at most `N` points. Then a
subsequence converges to a proper metric space (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Theorem 8.1.10). -/
theorem UniformNets.exists_subseq_tendstoPointed {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)]
    {p : ∀ n, X n} (h : UniformNets p atTop) :
    ∃ (φ : ℕ → ℕ) (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y) (q : Y),
      StrictMono φ ∧ TendstoPointed (fun n ↦ p (φ n)) atTop q := by
  have hU : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨Y, _, _, q, hq⟩ := (h.mono_filter hU).exists_tendstoPointed
  obtain ⟨φ, hφ, hlim⟩ := hq.exists_subseq hU
  exact ⟨φ, Y, _, ‹_›, q, hφ, hlim⟩

/-- **Precompact sequences.** A sequence of pointed spaces has uniformly totally bounded balls if
and only if every subsequence has a further subsequence that converges to a proper space. -/
theorem uniformNets_iff_forall_subseq {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)]
    {p : ∀ n, X n} :
    UniformNets p atTop ↔ ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ (φ : ℕ → ℕ) (Y : Type)
      (_ : MetricSpace Y) (_ : ProperSpace Y) (q : Y),
        StrictMono φ ∧ TendstoPointed (fun n ↦ p (ψ (φ n))) atTop q := by
  refine ⟨fun h ψ hψ ↦ UniformNets.exists_subseq_tendstoPointed (p := fun n ↦ p (ψ n))
    (h.comp hψ.tendsto_atTop), fun h r ε hε ↦ ?_⟩
  by_contra! hcon
  obtain ⟨ψ, hψ, hbad⟩ := extraction_forall_of_frequently fun N : ℕ ↦ hcon N
  obtain ⟨φ, Y, _, _, q, hφ, hlim⟩ := h ψ hψ
  obtain ⟨N, hN⟩ := hlim.uniformNets (fun r ↦ (isCompact_closedBall q r).totallyBounded) r ε hε
  obtain ⟨n, hn, hNn⟩ := (hN.and (eventually_ge_atTop N)).exists
  exact hbad (φ n) (hn.mono le_rfl le_rfl (hNn.trans (hφ.id_le n)))

end Precompactness

end TopComb.PointedConvergence
