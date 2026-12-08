module

public import TopologicalFLM.OrthogonalFlags
public import TopologicalFLM.FlagPresentation
public import TopologicalFLM.IntegralCupPolarization

/-! Unconditional full-dimensional vertex bounds for full complex flags
and flags given by a sequence of mutually orthogonal lines. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry
open CategoryTheory TauCeti ContinuousMap Postnikov LineConfigurations IntegralCup

/-- Total cohomological degree of the orthogonal-line staircase. -/
theorem staircase_degree (D m : ℕ) (hm : m ≤ D+1) :
    2*(indices (fun i : Fin m => D-(m-1-i.val))).length = m*(2*(D+1)-m-1) := by
  rw [indices_length]
  have hi (i : Fin m) : D-(m-1-i.val) = (D+1-m)+i.val := by have := i.isLt; omega
  simp_rw [hi]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Fin.sum_univ_eq_sum_range (fun i => i), Nat.mul_add, Nat.mul_comm 2 (∑ i ∈ Finset.range m,i),
    Finset.sum_range_id_mul_two]
  cases m with
  | zero => simp
  | succ k =>
    have h : D = (D-k)+k := by omega
    have h₁ : D+1-(k+1) = D-k := by omega
    have h₂ : 2*(D+1)-(k+1)-1 = 2*(D-k)+k := by omega
    rw [h₁,h₂,Nat.add_sub_cancel]
    ring

private theorem word_bound {X V : Type} [TopologicalSpace X] [Fintype V] (K : AbstractSimplicialComplex V)
    {ι : Type} (e : HomotopyEquiv K.Realization X) (a : ι → IH X 2) (w : List ι) (h : word a w ≠ 0) :
    Estimates 2 (2*w.length) (Fintype.card V) := by
  by_cases hz : 2*w.length = 0
  · have : Nonempty X := by
      by_contra! hn
      have : IsEmpty X := hn
      exact h ((ModuleCat.subsingleton_of_isZero
        (isZero_singularCohomology_of_isEmpty integers ℤ integers (_root_.TopCat.of X) _)).elim _ _)
    rw [hz]; exact estimate_zero K 2 e
  exact homotopy_generated_bound K (nodes K (Nat.pos_of_ne_zero hz) (pull_ne e h)) e (word_generated a w) h

/-- The full-dimensional degree-two estimate for the manifold of `m`
ordered orthogonal lines in complex `(D+1)`-space. -/
theorem orthogonal_partial_flag_vertices {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (D m : ℕ) (hm : m ≤ D+1) (e : HomotopyEquiv K.Realization (OrthogonalLines (D+1) m)) :
    Estimates 2 (m*(2*(D+1)-m-1)) (Fintype.card V) := by
  obtain ⟨x,h⟩ := staircase_nonzero D m hm
  rw [← staircase_degree D m hm]
  exact word_bound K e _ _ h

/-- The full flag manifold has a nonzero integral cup product of `n(n−1)/2`
degree-two classes. The powers in the staircase are those of the successive
orthogonal lines of the flag. -/
theorem full_flag_staircase (n : ℕ) :
    ∃ (a : Fin (n-1) → IH (Flags n) 2) (w : List (Fin (n-1))),
      w.length = n*(n-1)/2 ∧ ∀ c : ℤ, c ≠ 0 → c • word a w ≠ 0 := by
  cases n with
  | zero =>
    let f := (flags_nonempty 0).some
    have hu := singularCohomologyZeroEval_singularCohomologyZeroOne (k := ℤ) (X := _root_.TopCat.of (Flags 0)) f
    refine ⟨Fin.elim0,[],rfl,fun c hc hz => ?_⟩
    change c • (_root_.TopCat.of (Flags 0)).singularCohomologyZeroOne (k := ℤ) = 0 at hz
    have eq := congrArg (fun b => singularCohomologyZeroEval (X := _root_.TopCat.of (Flags 0)) (k := ℤ) f b) hz
    rw [map_zsmul,hu,map_zero] at eq
    exact hc (by simpa using eq)
  | succ m =>
    let f := (orthogonalLinesFlags m).symm.toHomotopyEquiv
    obtain ⟨x,hx⟩ := staircase_infinite_order m m (Nat.le_succ m)
    let b := cls (fun i j : Fin m => i<j) x
    let w := indices fun i : Fin m => m-(m-1-i.val)
    refine ⟨fun i => pull f.toFun integers 2 (b i),w,?_,?_⟩
    · have eq := staircase_degree m m (Nat.le_succ m)
      have side : 2*(m+1)-m-1 = m+1 := by omega
      rw [side,Nat.mul_comm m (m+1)] at eq
      change w.length = (m+1)*m/2
      change 2*w.length = (m+1)*m at eq
      omega
    · intro c hc
      rw [← word_map, ←map_zsmul]
      exact pull_ne f (hx c hc)

theorem full_flag_top_product (n : ℕ) :
    ∃ (a : Fin (n-1) → IH (Flags n) 2) (w : List (Fin (n-1))),
      w.length = n*(n-1)/2 ∧ word a w ≠ 0 := by
  obtain ⟨a,w,hw,h⟩ := full_flag_staircase n
  exact ⟨a,w,hw,by simpa only [one_zsmul] using h 1 one_ne_zero⟩

/-- A single integral class on the full flag manifold has top cup power
of infinite additive order. -/
theorem full_flag_top_power (n : ℕ) :
    ∃ b : IH (Flags n) 2, ¬ IsOfFinAddOrder (powerClass b (n*(n-1)/2)) := by
  obtain ⟨a,w,hw,h⟩ := full_flag_staircase n
  rw [← hw]
  exact pure_power_of_word a w h

/-- The full flag vertex bound of the paper, in every rank and with no
cohomology-presentation hypothesis. -/
theorem flags_vertices_verified {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (n : ℕ) (e : HomotopyEquiv K.Realization (Flags n)) :
    Estimates 2 (2*(n*(n-1)/2)) (Fintype.card V) := by
  obtain ⟨a,w,hw,h⟩ := full_flag_top_product n
  rw [←hw]
  exact word_bound K e a w h

end TopologicalFLM.Geometry
