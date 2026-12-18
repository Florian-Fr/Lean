module

public import MetricReconstruction.OpenHomotopyEquivalence

@[expose] public section

/-!
# Open comparison for separable pieces

A separable metric space admits fine star-finite covers formed from layers of
an exhaustion by finite unions of balls. The disjoint union of these covers
works for any open partition into separable pieces, even when a face meets
more than one piece.
-/

noncomputable section

open AbstractSimplicialComplex Metric Real Set TopologicalSpace TopComb
open scoped Classical ContinuousMap

namespace MetricReconstruction

universe u

private theorem exists_small_starFinite_open_cover {X : Type u} [MetricSpace X]
    [SeparableSpace X] {ε : ℝ} (hε : 0 < ε) :
    ∃ W : (ℕ × ℕ) → Set X, (∀ i, IsOpen (W i)) ∧ (∀ x, ∃ i, x ∈ W i) ∧
      (∀ i, {j | (W i ∩ W j).Nonempty}.Finite) ∧
      ∀ i x y, x ∈ W i → y ∈ W i → dist x y < ε := by
  by_cases hX : Nonempty X
  · have : Nonempty X := hX
    let c := denseSeq X
    let R (n : ℕ) := ε / 3 * ((n + 1 : ℝ) / (n + 2 : ℝ))
    have hRmono : StrictMono R := by
      apply strictMono_nat_of_lt_succ
      intro n
      dsimp [R]
      push_cast
      apply mul_lt_mul_of_pos_left _ (by positivity)
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hmin : ε / 6 ≤ R 0 := by dsimp [R]; norm_num; linarith
    have hR (n : ℕ) : R n ≤ ε / 3 := by
      apply mul_le_of_le_one_right (by positivity)
      exact (div_le_one (by positivity)).mpr (by linarith)
    let G (n : ℕ) := ⋃ k ≤ n, ball (c k) (R n)
    have hGmono : Monotone G := by
      intro m n hmn x hx
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨k, hk.trans hmn, ball_subset_ball (hRmono.monotone hmn) hxk⟩
    have hclosure (n : ℕ) : closure (G n) ⊆ G (n + 1) := by
      dsimp only [G]
      rw [closure_iUnion₂_le_nat]
      intro x hx
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨k, by omega,
        closedBall_subset_ball (hRmono (Nat.lt_succ_self n)) (closure_ball_subset_closedBall hxk)⟩
    have hGcov (x : X) : ∃ n, x ∈ G n := by
      obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq X) x (ε / 6) (by positivity)
      exact ⟨j, mem_iUnion₂.mpr ⟨j, le_rfl,
        mem_ball.mpr (hj.trans_le (hmin.trans (hRmono.monotone (Nat.zero_le j))))⟩⟩
    let L (n : ℕ) : Set X := if 2 ≤ n then (closure (G (n - 2)))ᶜ else univ
    let W (i : ℕ × ℕ) : Set X :=
      if i.2 ≤ i.1 then ball (c i.2) (R i.1) ∩ L i.1 else ∅
    have hWsub (i : ℕ × ℕ) : W i ⊆ G i.1 := by
      intro x hx
      dsimp only [W] at hx
      by_cases h : i.2 ≤ i.1
      · rw [ite_eq_left h] at hx
        exact mem_iUnion₂.mpr ⟨i.2, h, hx.1⟩
      · rw [ite_eq_right h] at hx
        exact False.elim hx
    refine ⟨W, fun i => ?_, fun x => ?_, fun i => ?_, fun i x y hx hy => ?_⟩
    · have hL (n : ℕ) : IsOpen (L n) := by
        dsimp only [L]
        split
        · exact isClosed_closure.isOpen_compl
        · exact isOpen_univ
      dsimp only [W]
      split
      · exact isOpen_ball.inter (hL _)
      · exact isOpen_empty
    · let n := Nat.find (hGcov x)
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp (Nat.find_spec (hGcov x))
      refine ⟨(n, k), ?_⟩
      change x ∈ (if k ≤ n then ball (c k) (R n) ∩ L n else ∅)
      rw [ite_eq_left hk]
      refine ⟨hxk, ?_⟩
      dsimp only [L]
      split
      · intro hxC
        have hle : n - 2 + 1 < n := by omega
        exact Nat.find_min (hGcov x) hle (hclosure (n - 2) hxC)
      · exact mem_univ _
    · apply ((finite_lt_nat (i.1 + 2)).prod (finite_lt_nat (i.1 + 2))).subset
      rintro j ⟨x, hx, hy⟩
      have hGx := hWsub i hx
      dsimp only [W] at hy
      by_cases hj : j.2 ≤ j.1
      · rw [ite_eq_left hj] at hy
        have hlt : j.1 < i.1 + 2 := by
          by_contra! hge
          have h2 : 2 ≤ j.1 := by omega
          have hle : i.1 ≤ j.1 - 2 := by omega
          have hL := hy.2
          dsimp only [L] at hL
          rw [ite_eq_left h2] at hL
          exact hL (subset_closure (hGmono hle hGx))
        exact ⟨hlt, hj.trans_lt hlt⟩
      · rw [ite_eq_right hj] at hy
        exact False.elim hy
    · dsimp only [W] at hx hy
      by_cases hi : i.2 ≤ i.1
      · rw [ite_eq_left hi] at hx hy
        linarith [dist_triangle x (c i.2) y, mem_ball.mp hx.1, mem_ball.mp hy.1,
          dist_comm (c i.2) y, hR i.1]
      · rw [ite_eq_right hi] at hx
        exact False.elim hx
  · have : IsEmpty X := ⟨fun x => hX ⟨x⟩⟩
    refine ⟨fun _ => ∅, fun _ => isOpen_empty, fun x => isEmptyElim x, fun _ => ?_, ?_⟩
    · convert Set.finite_empty using 1
      ext i
      simp
    · intro i x
      exact isEmptyElim x

/-- An open partition into separable metric subspaces admits arbitrarily fine star-finite
open covers. No single cover member has to contain an entire Rips face. -/
theorem exists_fine_starFinite_open_covers_of_open_separable_pieces {X : Type u} [MetricSpace X]
    {J : Type u} (P : J → Set X) (ho : ∀ j, IsOpen (P j))
    (hd : Pairwise (fun i j => Disjoint (P i) (P j))) (hcover : ∀ x, ∃ j, x ∈ P j)
    (hs : ∀ j, SeparableSpace (P j)) :
    ∃ W : ℕ → (J × (ℕ × ℕ)) → Set X,
      (∀ n i, IsOpen (W n i)) ∧ (∀ n x, ∃ i, x ∈ W n i) ∧
      (∀ n i, {j | (W n i ∩ W n j).Nonempty}.Finite) ∧
      ∀ ε > (0 : ℝ), ∃ n, ∀ i x y, x ∈ W n i → y ∈ W n i → dist x y < ε := by
  choose U hUo hUcov hUstar hUdiam using fun (n : ℕ) (j : J) =>
    @exists_small_starFinite_open_cover (P j) inferInstance (hs j) ((1 / 2 : ℝ) ^ n)
      (by positivity)
  let W (n : ℕ) (i : J × (ℕ × ℕ)) : Set X := Subtype.val '' U n i.1 i.2
  refine ⟨W, (fun n i => ?_), (fun n x => ?_), (fun n i => ?_), ?_⟩
  · exact (ho i.1).isOpenEmbedding_subtypeVal.isOpenMap _ (hUo n i.1 i.2)
  · obtain ⟨j, hj⟩ := hcover x
    obtain ⟨i, hi⟩ := hUcov n j ⟨x, hj⟩
    exact ⟨⟨j, i⟩, ⟨⟨x, hj⟩, hi, rfl⟩⟩
  · apply ((hUstar n i.1 i.2).image (fun j => (i.1, j))).subset
    rintro ⟨j, k⟩ ⟨x, ⟨a, ha, rfl⟩, b, hb, hab⟩
    have heq : i.1 = j := by
      by_contra h
      exact Set.disjoint_left.mp (hd h) a.2 (hab ▸ b.2)
    subst j
    have hba : b = a := Subtype.ext hab
    exact ⟨k, ⟨a, ha, hba ▸ hb⟩, rfl⟩
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨n, fun i _ _ hx hy => ?_⟩
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact (hUdiam n i.1 i.2 a b ha hb).trans hn

/-- Open Rips comparison at any positive scale on a metric space partitioned into separable
open subspaces. The components of a Rips face may belong to different subspaces. -/
theorem toThickening_openRips_homotopyEquiv_of_open_separable_pieces {X : Type u} [MetricSpace X]
    {r : ℝ} (hr : 0 < r) {J : Type u} (P : J → Set X) (ho : ∀ j, IsOpen (P j))
    (hd : Pairwise (fun i j => Disjoint (P i) (P j))) (hcover : ∀ x, ∃ j, x ∈ P j)
    (hs : ∀ j, SeparableSpace (P j)) :
    ∃ e : (vietorisRipsLtComplex X hr).Realization ≃ₕ
      ComplexThickening (vietorisRipsLtComplex X hr),
      e.toFun = ComplexThickening.toThickening (vietorisRipsLtComplex X hr) := by
  obtain ⟨W, hWo, hWcov, hstar, hmesh⟩ :=
    exists_fine_starFinite_open_covers_of_open_separable_pieces P ho hd hcover hs
  exact toThickening_openRips_homotopyEquiv_of_fine_starFinite_open_covers
    hr W hWo hWcov hstar hmesh

/-- Open Čech comparison at any positive scale on a metric space partitioned into separable
open subspaces. -/
theorem toThickening_openCech_homotopyEquiv_of_open_separable_pieces {X : Type u} [MetricSpace X]
    {r : ℝ} (hr : 0 < r) {J : Type u} (P : J → Set X) (ho : ∀ j, IsOpen (P j))
    (hd : Pairwise (fun i j => Disjoint (P i) (P j))) (hcover : ∀ x, ∃ j, x ∈ P j)
    (hs : ∀ j, SeparableSpace (P j)) :
    ∃ e : (cechLtComplex X hr).Realization ≃ₕ ComplexThickening (cechLtComplex X hr),
      e.toFun = ComplexThickening.toThickening (cechLtComplex X hr) := by
  obtain ⟨W, hWo, hWcov, hstar, hmesh⟩ :=
    exists_fine_starFinite_open_covers_of_open_separable_pieces P ho hd hcover hs
  exact toThickening_openCech_homotopyEquiv_of_fine_starFinite_open_covers
    hr W hWo hWcov hstar hmesh

end MetricReconstruction
