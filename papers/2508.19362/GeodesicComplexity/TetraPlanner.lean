module

public import GeodesicComplexity.Defs

@[expose] public section

/-! # A local obstruction to continuous motion planning

Near a parameter where `n` distinct choices tie, suppose a choice is available only while its
coordinate is minimal. Starting at the tie, perturb the coordinate of the choice made there.
Continuity excludes its entire domain near the perturbed parameter. Iteration gives `n` domains.
-/

noncomputable section

namespace GeodesicComplexity

open Set Topology

private theorem exists_update_mem_open {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) {x : Fin n → ℝ} (hx : x ∈ U) (i : Fin n) (hi : x i = 0) :
    ∃ t : ℝ, 0 < t ∧ Function.update x i t ∈ U := by
  classical
  have hc : Continuous (Function.update x i : ℝ → Fin n → ℝ) := by
    apply continuous_pi
    intro j
    by_cases h : j = i
    · subst j
      simp only [Function.update_self]; fun_prop
    · simpa [Function.update_of_ne h] using (continuous_const : Continuous fun _ : ℝ => x j)
  have hmem : (0 : ℝ) ∈ Function.update x i ⁻¹' U := by
    change Function.update x i 0 ∈ U
    rw [← hi, Function.update_eq_self]
    exact hx
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp (hU.preimage hc) 0 hmem
  refine ⟨r / 2, by linarith, hs ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < r / 2)]
  linarith

/-- A finite continuous choice among distinct local branches requires at least as many domains
as branches if a branch can be chosen only at a minimum of its coordinate. -/
theorem card_le_of_local_minimum_choices {n m : ℕ} {Y : Type*} [MetricSpace Y]
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (h0 : 0 ∈ U)
    (E : Fin m → Set (Fin n → ℝ)) (hE : ∀ x, ∃ j, x ∈ E j)
    (f : ∀ j, E j → Y) (hf : ∀ j, Continuous (f j))
    (b : Fin n → (Fin n → ℝ) → Y) (hb : ∀ i, Continuous (b i))
    (hd : ∀ x ∈ U, Function.Injective fun i => b i x)
    (hmin : ∀ x ∈ U, ∀ j (hx : x ∈ E j),
      ∃ i, f j ⟨x, hx⟩ = b i x ∧ ∀ k, x i ≤ x k) :
    n ≤ m := by
  classical
  suffices hstep : ∀ k < n, ∃ (S : Finset (Fin m)) (A : Finset (Fin n))
      (V : Set (Fin n → ℝ)) (x : Fin n → ℝ),
      S.card = k ∧ A.card = k ∧ IsOpen V ∧ V ⊆ U ∧ x ∈ V ∧
      (∀ j ∈ S, Disjoint V (E j)) ∧ (∀ i ∈ A, 0 < x i) ∧ (∀ i ∉ A, x i = 0) by
    by_cases hn : n = 0
    · omega
    obtain ⟨S, _, V, x, hS, _, _, _, hx, hSV, _⟩ := hstep (n - 1) (by omega)
    obtain ⟨j, hj⟩ := hE x
    have hjS : j ∉ S := fun hjS => Set.disjoint_left.mp (hSV j hjS) hx hj
    have hc : (insert j S).card ≤ m := by simpa using Finset.card_le_univ (insert j S)
    rw [Finset.card_insert_of_notMem hjS, hS] at hc
    omega
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨∅, ∅, U, 0, rfl, rfl, hU, Subset.rfl, h0, by simp, by simp, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨S, A, V, x, hS, hA, hV, hVU, hx, hSV, hpos, hzero⟩ := ih (by omega)
    obtain ⟨j, hj⟩ := hE x
    have hjS : j ∉ S := fun hjS => Set.disjoint_left.mp (hSV j hjS) hx hj
    obtain ⟨i, hi, hle⟩ := hmin x (hVU hx) j hj
    obtain ⟨l, hl⟩ : ∃ l, l ∉ A := by
      by_contra! hn
      have hc : n ≤ A.card := by simpa using Finset.card_le_card (show Finset.univ ⊆ A from
        fun a _ => hn a)
      omega
    have hiA : i ∉ A := by
      intro h
      have := hle l
      rw [hzero l hl] at this
      exact (not_lt_of_ge this) (hpos i h)
    let W : Set (E j) := ⋂ (s : Fin n) (_ : s ≠ i),
      {y | f j y ≠ b s y.1}
    have hW : IsOpen W := by
      apply isOpen_iInter_of_finite
      intro s
      apply isOpen_iInter_of_finite
      intro _
      exact isOpen_ne_fun (hf j) ((hb s).comp continuous_subtype_val)
    obtain ⟨N, hN, hNW⟩ := isOpen_induced_iff.mp hW
    have hxN : x ∈ N := by
      have hmem : (⟨x, hj⟩ : E j) ∈ W := by
        simp only [W, mem_iInter, mem_ofPred_eq]
        exact fun s hs he => hs ((hd x (hVU hx)) (he.symm.trans hi))
      exact show (⟨x, hj⟩ : E j) ∈ Subtype.val ⁻¹' N from hNW ▸ hmem
    obtain ⟨l', hl'⟩ : ∃ l', l' ∉ insert i A := by
      by_contra! hn
      have hc : n ≤ (insert i A).card := by
        simpa using Finset.card_le_card (show Finset.univ ⊆ insert i A from fun a _ => hn a)
      rw [Finset.card_insert_of_notMem hiA, hA] at hc
      omega
    obtain ⟨t, ht, hxt⟩ := exists_update_mem_open (hV.inter hN) ⟨hx, hxN⟩ i (hzero i hiA)
    let x' := Function.update x i t
    let V' := V ∩ N ∩ {z | z l' < z i}
    have hix' : x' i = t := Function.update_self i t x
    have hl'x' : x' l' = 0 := by
      simp only [Finset.mem_insert, not_or] at hl'
      change Function.update x i t l' = 0
      rw [Function.update_of_ne hl'.1, hzero l' hl'.2]
    refine ⟨insert j S, insert i A, V', x', by simp [hjS, hS], by simp [hiA, hA],
      (hV.inter hN).inter (isOpen_lt (continuous_apply _) (continuous_apply _)),
      fun _ hz => hVU hz.1.1, ⟨hxt, by change x' l' < x' i; linarith⟩, ?_, ?_, ?_⟩
    · intro j' hj'
      rcases Finset.mem_insert.mp hj' with he | hj'
      · subst j'
        apply Set.disjoint_left.mpr
        intro y hy hyj
        have hyW : (⟨y, hyj⟩ : E j) ∈ W := by
          rw [← hNW]
          exact hy.1.2
        obtain ⟨s, hs, hsle⟩ := hmin y (hVU hy.1.1) j hyj
        have hsi : s = i := by
          by_contra hne
          simp only [W, mem_iInter, mem_ofPred_eq] at hyW
          exact hyW s hne hs
        exact (not_lt_of_ge (hsi ▸ hsle l')) hy.2
      · exact (hSV j' hj').mono_left fun _ hz => hz.1.1
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · rwa [hix']
      · have hsi : s ≠ i := fun h => hiA (h ▸ hs)
        change 0 < Function.update x i t s
        rw [Function.update_of_ne hsi]
        exact hpos s hs
    · intro s hs
      simp only [Finset.mem_insert, not_or] at hs
      change Function.update x i t s = 0
      rw [Function.update_of_ne hs.1]
      exact hzero s hs.2

end GeodesicComplexity
