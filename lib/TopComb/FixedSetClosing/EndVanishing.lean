module

public import TopComb.FixedSetClosing.EndSums
public import TopComb.FramedManifolds.EndDuality
public import TopComb.FramedManifolds.AcyclicFibre
public import TopComb.FramedManifolds.PathPairs

@[expose] public section

/-!
# The cohomology of an acyclic manifold relative to its end

Let `N` be an oriented connected manifold of dimension `m + 1` with a cylindrical end `c`, and let
`k` be a field with `H^q(N; k) = 0` for `q > 0`. Then `Hⁱ(N, c; k) = 0` for all `i ≤ m`
(`TopComb.FixedSetClosing.IsCylinderEnd.subsingleton_pairH`).
-/

noncomputable section

open Set Function Topology Manifold TauCeti Module

open TopComb.FramedManifolds

open scoped ContDiff Manifold

namespace TopComb.FixedSetClosing

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N S : Type} [TopologicalSpace N] [ChartedSpace E N] [TopologicalSpace S]
  [ChartedSpace (Euc d) S] {c : ℝ × S → N} {H : N → ℝ}

namespace IsCylinderEnd

variable (hc : IsCylinderEnd d E c H)

include hc

/-- **Pushing the end out of compact sets.** -/
theorem exists_push_out {K : Set N} (hK : IsCompact K) :
    ∃ (g : C(N, N)) (F : (ContinuousMap.id N).Homotopy g),
      (∀ t, ∀ x, 0 < H x → 0 < H (F (t, x))) ∧ ∀ x, 0 < H x → g x ∉ K := by
  obtain ⟨T, hT⟩ := (hK.image hc.continuous).bddAbove
  let β : ℝ → ℝ := fun t ↦ min (max (t + 1) 0) 1
  let f : unitInterval → ℝ → ℝ := fun τ t ↦ t + (τ : ℝ) * (β t * |T|)
  have hf : Continuous fun p : unitInterval × ℝ ↦ f p.1 p.2 := by fun_prop
  have hβ : ∀ t, 0 < t → β t = 1 := fun t ht ↦ by
    simp only [β]
    rw [max_eq_left (by linarith), min_eq_right (by linarith)]
  have hf' : ∀ τ, ∀ t ≤ -5 / 2, f τ t = t := fun τ t ht ↦ by
    simp only [f, β]
    rw [max_eq_right (by linarith), min_eq_left zero_le_one]
    ring
  have hF := hc.continuous_push hf hf'
  have hf0 : ∀ x, push c (f 0) x = x := fun x ↦ by
    by_cases h : x ∈ range c
    · obtain ⟨q, rfl⟩ := h
      simp [push_apply hc.injective, f]
    · exact push_of_notMem h
  have hH : ∀ τ x, 0 < H x → H (push c (f τ) x) = H x + τ * |T| := fun τ x hx ↦ by
    obtain ⟨q, rfl⟩ := hc.exists_of_lt x (by linarith)
    have hq : 0 < q.1 := by
      rw [hc.height_apply] at hx
      exact (lt_max_iff.1 hx).resolve_right (by norm_num)
    have h1 : f τ q.1 = q.1 + τ * |T| := by simp only [f, hβ _ hq, one_mul]
    have h2 : 0 ≤ (τ : ℝ) * |T| := mul_nonneg τ.2.1 (abs_nonneg _)
    rw [push_apply hc.injective, hc.height_of_le (q := q) (by linarith),
      hc.height_of_le (q := (f τ q.1, q.2)) (by simp only [h1]; linarith)]
    exact h1
  refine ⟨⟨push c (f 1), hF.comp (Continuous.prodMk_right (1 : unitInterval))⟩,
    ⟨⟨fun p ↦ push c (f p.1) p.2, hF⟩, hf0, fun _ ↦ rfl⟩,
    fun t x hx ↦ ?_, fun x hx hxK ↦ ?_⟩
  · refine hx.trans_le ?_
    refine le_trans ?_ (hH t x hx).ge
    exact le_add_of_nonneg_right (mul_nonneg t.2.1 (abs_nonneg _))
  · have h1 : H (push c (f 1) x) ≤ T := hT ⟨_, hxK, rfl⟩
    have h2 := hH 1 x hx
    rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, one_mul] at h2
    linarith [le_abs_self T]

/-- A class of the end that vanishes on `{H > 0}` is zero. -/
theorem eq_zero_of_absPull_inclusion {k : Type} [Field k] {p : ℕ} (x : AbsH k (range c) p)
    (i : C({y | 0 < H y}, range c)) (hi : ∀ y, (i y : N) = y) (hx : absPull i p x = 0) : x = 0 := by
  let F : ℝ × S ≃ₜ range c := hc.isOpenEmbedding.toIsEmbedding.toHomeomorph
  let ρ : C(range c, {y | 0 < H y}) := ⟨fun y ↦ ⟨c (max (F.symm y).1 0 + 1, (F.symm y).2), by
    have h1 : 0 < max (F.symm y).1 0 + 1 := by positivity
    exact h1.trans_eq (hc.height_of_le (q := (_, _)) (by
      change -3 ≤ max (F.symm y).1 0 + 1
      linarith)).symm⟩, by
      have := hc.isOpenEmbedding.continuous
      fun_prop⟩
  have h1 : (ContinuousMap.id (range c)).Homotopy (i.comp ρ) :=
    { toFun := fun p ↦ F ((1 - (p.1 : ℝ)) * (F.symm p.2).1 + p.1 * (max (F.symm p.2).1 0 + 1),
        (F.symm p.2).2)
      continuous_toFun := by fun_prop
      map_zero_left := fun y ↦ by simp
      map_one_left := fun y ↦ by
        refine Subtype.ext (Eq.trans ?_ (hi (ρ y)).symm)
        simp [F, ρ] }
  rw [← absPull_id p x, absPull_eq_of_homotopy h1, ← absPull_absPull, hx, map_zero]

/-- **The cohomology relative to the end** of an acyclic manifold of dimension `m + 1` vanishes in
the degrees `i ≤ m`. -/
theorem subsingleton_pairH [T2Space N] [FiniteDimensional ℝ E] {n : ℕ}
    (o : HomologicalOrientation N E n) (hn : finrank ℝ E = n)
    [PathConnectedSpace N] [Nonempty S] {k : Type} [Field k]
    (hN : ∀ q, 0 < q → Subsingleton (AbsH k N q)) {i : ℕ} (hi : i < n) :
    Subsingleton (PairH k N (range c) i) := by
  obtain ⟨a₀⟩ := (inferInstance : Nonempty S)
  have : Nonempty (range c) := ⟨⟨_, mem_range_self (0, a₀)⟩⟩
  rcases i with _ | p
  · exact subsingleton_pairH_zero _
  let K : TopologicalSpace.Compacts N := ⟨{x | H x ≤ 0}, hc.isCompact 0⟩
  have hK : ∀ x, x ∉ K ↔ 0 < H x := fun x ↦ not_le (a := H x)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨z, hz⟩ := exists_endClass (k := k) o hn K (fun K' hK' ↦ by
    obtain ⟨g, F, h1, h2⟩ := hc.exists_push_out hK'
    exact ⟨g, F, fun t x hx ↦ (hK _).2 (h1 t x ((hK x).1 hx)), fun x hx ↦ h2 x ((hK x).1 hx)⟩)
    (m := m) rfl
  let i : C(((K : Set N)ᶜ : Set N), range c) := ⟨fun y ↦ ⟨y, hc.exists_of_lt y
    (lt_trans (by norm_num) ((hK y).1 y.2))⟩, by fun_prop⟩
  have hs : ∀ a : AbsH k (range c) p, ∃ b, absPull (ContinuousMap.subtypeVal (range c)) p b = a :=
    fun a ↦ by
      obtain ⟨b, hb⟩ := hz (p := p) (q := m - p) (by omega) (absPull i p a) fun b ↦ by
        have := hN (m - p) (by omega)
        rw [Subsingleton.elim b 0, map_zero, map_zero, map_zero]
      refine ⟨b, sub_eq_zero.1 ?_⟩
      have hset : {y | 0 < H y} = ((K : Set N)ᶜ : Set N) := ext fun y ↦ (hK y).symm
      refine hc.eq_zero_of_absPull_inclusion _ (i.comp ⟨fun y ↦ ⟨y, hset ▸ y.2⟩, by fun_prop⟩)
        (fun _ ↦ rfl) ?_
      rw [← absPull_absPull, map_sub, absPull_absPull]
      refine (congrArg _ (sub_eq_zero.2 ?_)).trans (map_zero _)
      exact hb
  have := hN (p + 1) p.succ_pos
  exact (injective_toAbs_of_surjective (k := k) (range c) (i := p) rfl hs).subsingleton

end IsCylinderEnd

end TopComb.FixedSetClosing
