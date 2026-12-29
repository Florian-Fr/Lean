module

public import TopComb.Expansion.Multipartite
public import TopComb.Expansion.OverlapChain

/-!
# The chain-cochain overlap argument

The algebraic argument of Dotterrer--Kaufman--Wagner for a target without boundary
(arXiv:1506.04558, Section 3), in the case where the cochains associated to target vertices
are coboundaries. Unlike the argument using a chain map to a Euclidean triangulation, this
argument uses the boundary of target simplices; the constants do not depend on their
coface degrees.

Here the intersection cochain is data, with the chain-to-cochain identity, low-dimensional
intersection bounds, and evaluation on a fundamental cycle as hypotheses. This theorem does
not construct the geometric intersection cochains of a map into a PL manifold.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.TopologicalPach

open Expansion

variable {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]

/-- The algebraic overlap lemma for a mod-two fundamental cycle. A target face with
`i + 1` vertices is assigned a cochain of the source on faces with `d + 1 - i` vertices.
The assignment commutes with boundary and coboundary on positive-dimensional target
simplices. The sum of its evaluations on a target fundamental cycle takes value one
on each source vertex. Under the indicated hypotheses, some target vertex has a
large associated cochain. -/
theorem exists_large_vertex_intersection {S : Set (Finset α)} {N : FaceNorm α}
    {T : Finset (Finset β)} {d : ℕ}
    (hT : ∀ t ∈ T, ∀ u ⊆ t, u ∈ T)
    (hN : N.norm S 1 1 = 1)
    {L θ μ : ℝ} (hL : 0 ≤ L) (hθ : 0 ≤ θ) (hμ : 0 ≤ μ)
    (hcof : ∀ n, 1 ≤ n → n ≤ d → IsCofilling N S n L)
    (hvan : ∀ n, 1 ≤ n → n ≤ d → CohomologyVanishes S n)
    (I : Finset β → Finset α → ZMod 2)
    (hchain : ∀ t ∈ T, 2 ≤ #t → #t ≤ d + 1 →
      ∀ s ∈ S, #s = d + 3 - #t →
      cobdTwo (I t) s = ∑ v ∈ t, I (t.erase v) s)
    (hvertices : ∀ t ∈ T, #t = 1 → IsCoboundary S (d + 1) (I t))
    (hsmall : ∀ t ∈ T, 2 ≤ #t → #t ≤ d + 1 →
      N.norm S (d + 2 - #t) (I t) ≤ θ)
    (hcycle : ∀ g : Finset β → ZMod 2,
      ∑ t ∈ T.filter (fun t => #t = d + 1), ∑ v ∈ t, g (t.erase v) = 0)
    (hdegree : ∀ s ∈ S, #s = 1 →
      ∑ t ∈ T.filter (fun t => #t = d + 1), I t s = 1)
    (hconst : max 1 ((d + 1 : ℝ) * L) ^ d * (μ + d * θ) < 1) :
    ∃ t ∈ T, #t = 1 ∧ μ < N.norm S (d + 1) (I t) := by
  classical
  by_contra! hno
  set B : ℝ := max 1 ((d + 1 : ℝ) * L) with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  let r : ℕ → ℝ := fun i => B ^ i * (μ + i * θ)
  have hr0 : ∀ i, 0 ≤ r i := fun i => by positivity
  have hrlt : ∀ i ≤ d, r i < 1 := by
    intro i hi
    refine lt_of_le_of_lt ?_ hconst
    have : (i : ℝ) ≤ d := by exact_mod_cast hi
    exact mul_le_mul (pow_le_pow_right₀ hB1 hi) (by gcongr) (by positivity) (by positivity)
  have hrsucc : ∀ i, θ + (d + 1 : ℝ) * (L * r i) ≤ r (i + 1) := by
    intro i
    have h1 : (d + 1 : ℝ) * (L * r i) ≤ B * r i := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hr0 i)
    have h2 : θ ≤ B ^ (i + 1) * θ := le_mul_of_one_le_left hθ (one_le_pow₀ hB1)
    calc
      _ ≤ B ^ (i + 1) * θ + B * r i := add_le_add h2 h1
      _ = _ := by simp only [r, pow_succ]; push_cast; ring
  have key : ∀ i ≤ d, ∃ g : Finset β → Finset α → ZMod 2,
      ∀ t ∈ T, #t = i + 1 →
        IsCoboundary S (d + 1 - i) (I t + ∑ v ∈ t, g (t.erase v)) ∧
        N.norm S (d + 1 - i) (I t + ∑ v ∈ t, g (t.erase v)) ≤ r i := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨0, fun t ht htc => ?_⟩
      simp only [Nat.zero_add, Nat.sub_zero, Pi.zero_apply, Finset.sum_const_zero,
        add_zero] at htc ⊢
      exact ⟨hvertices t ht htc, (hno t ht htc).trans (by simp [r])⟩
    | succ i ih =>
      intro hi
      obtain ⟨g', hg'⟩ := ih (by omega)
      set j := d - i with hj
      have hj1 : 1 ≤ j := by omega
      have hjd : j ≤ d := by omega
      have hij : d + 1 - i = j + 1 := by omega
      rw [hij] at hg'
      have hfill : ∀ u, ∃ x : Finset α → ZMod 2, u ∈ T → #u = i + 1 →
          (∀ s ∈ S, #s = j + 1 →
            cobdTwo x s = (I u + ∑ w ∈ u, g' (u.erase w)) s) ∧
          N.norm S j x ≤ L * r i := by
        intro u
        by_cases hu : u ∈ T ∧ #u = i + 1
        · obtain ⟨⟨ψ, hψ⟩, hnorm⟩ := hg' u hu.1 hu.2
          obtain ⟨x, hx1, hx2⟩ := hcof j hj1 hjd ψ
          refine ⟨x, fun _ _ => ⟨fun s hs hsc => (hx1 s hs hsc).trans (hψ s hs hsc).symm,
            hx2.trans (mul_le_mul_of_nonneg_left ?_ hL)⟩⟩
          rw [← N.norm_congr hψ]
          exact hnorm
        · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hu⟩
      choose g hg using hfill
      refine ⟨g, fun t ht htc => ?_⟩
      have htc' : #t = i + 2 := by omega
      have hface : ∀ v ∈ t, t.erase v ∈ T ∧ #(t.erase v) = i + 1 := by
        intro v hv
        exact ⟨hT t ht _ (Finset.erase_subset _ _), by rw [Finset.card_erase_of_mem hv]; omega⟩
      have hsize : d + 1 - (i + 1) = j := by omega
      rw [hsize]
      have hnorm : N.norm S j (I t + ∑ v ∈ t, g (t.erase v)) ≤ r (i + 1) := by
        refine ((N.norm_add_le _ _).trans (add_le_add ?_ ?_)).trans (hrsucc i)
        · have h := hsmall t ht (by omega) (by omega)
          rw [show d + 2 - #t = j by omega] at h
          exact h
        · refine (N.norm_sum_le _ _).trans ?_
          calc
            ∑ v ∈ t, N.norm S j (g (t.erase v)) ≤ ∑ _v ∈ t, L * r i :=
              Finset.sum_le_sum fun v hv => (hg _ (hface v hv).1 (hface v hv).2).2
            _ = #t * (L * r i) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (d + 1 : ℝ) * (L * r i) := by
              have : (#t : ℝ) ≤ d + 1 := by exact_mod_cast (show #t ≤ d + 1 by omega)
              exact mul_le_mul_of_nonneg_right this (mul_nonneg hL (hr0 i))
      refine ⟨hvan j hj1 hjd _ ?_, hnorm⟩
      intro s hs hsc
      rw [map_add, Pi.add_apply, map_sum, Finset.sum_apply,
        hchain t ht (by omega) (by omega) s hs (by omega), ← Finset.sum_add_distrib]
      have h1 : ∀ v ∈ t, I (t.erase v) s + cobdTwo (g (t.erase v)) s =
          ∑ w ∈ t.erase v, g' ((t.erase v).erase w) s := by
        intro v hv
        rw [(hg _ (hface v hv).1 (hface v hv).2).1 s hs hsc, Pi.add_apply, ← add_assoc,
          show I (t.erase v) s + I (t.erase v) s = 0 from CharTwo.add_self_eq_zero _, zero_add,
          Finset.sum_apply]
      rw [Finset.sum_congr rfl h1]
      exact congrFun (cobdTwo_cobdTwo (fun u => g' u s)) t
  obtain ⟨g, hg⟩ := key d le_rfl
  simp only [Nat.add_sub_cancel_left] at hg
  obtain ⟨x, hx, hxc⟩ : ∃ x ∈ S, #x = 1 := by
    by_contra! hnone
    rw [N.norm_eq_zero fun s hs hsc => absurd hsc (hnone s hs)] at hN
    exact zero_ne_one hN
  have hzero : ∀ t ∈ T, #t = d + 1 → (I t + ∑ v ∈ t, g (t.erase v)) x = 0 := by
    intro t ht htc
    obtain ⟨⟨ψ, hψ⟩, hnorm⟩ := hg t ht htc
    have hψ' : ∀ s ∈ S, #s = 1 → (I t + ∑ v ∈ t, g (t.erase v)) s = ψ ∅ := by
      intro s hs hsc
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hsc
      rw [hψ _ hs hsc, cobdTwo_apply]
      simp
    rw [hψ' x hx hxc]
    by_contra hne
    have h1 : ψ ∅ = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hne
    rw [N.norm_congr (ψ := 1) fun s hs hsc => (hψ' s hs hsc).trans h1, hN] at hnorm
    exact absurd hnorm (not_le.2 (hrlt d le_rfl))
  have hsum : ∑ t ∈ T.filter (fun t => #t = d + 1),
      (I t + ∑ v ∈ t, g (t.erase v)) x = 0 :=
    Finset.sum_eq_zero fun t ht => hzero t (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht).2
  simp only [Pi.add_apply, Finset.sum_apply] at hsum
  rw [Finset.sum_add_distrib, hdegree x hx hxc, hcycle (fun u => g u x), add_zero] at hsum
  exact one_ne_zero hsum

/-- The fundamental cycle condition holds for a finite closed pseudomanifold:
each ridge has two incident facets. -/
theorem sum_fundamental_boundary_eq_zero {T : Finset (Finset β)} {d : ℕ}
    (hT : ∀ t ∈ T, ∀ u ⊆ t, u ∈ T)
    (hridge : ∀ u ∈ T, #u = d → #(cofaces T u) = 2)
    (g : Finset β → ZMod 2) :
    ∑ t ∈ T.filter (fun t => #t = d + 1), ∑ v ∈ t, g (t.erase v) = 0 := by
  classical
  let P := T.filter (fun t => #t = d + 1)
  let Q := T.filter (fun t => #t = d)
  have hsum : ∀ t ∈ P, ∑ v ∈ t, g (t.erase v) =
      ∑ u ∈ t.powersetCard d, g u := by
    intro t ht
    have htc := (Finset.mem_filter.1 ht).2
    refine Finset.sum_bij (fun v _ => t.erase v) (fun v hv => ?_)
      (fun v hv w hw he => ?_) (fun u hu => ?_) (fun _ _ => rfl)
    · exact Finset.mem_powersetCard.2 ⟨Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem hv, htc]; omega⟩
    · by_contra hne
      have hmem : v ∈ t.erase w := Finset.mem_erase.2 ⟨hne,hv⟩
      rw [← he] at hmem
      exact (Finset.notMem_erase v t) hmem
    · obtain ⟨hut, hud⟩ := Finset.mem_powersetCard.1 hu
      obtain ⟨v, hv, h⟩ := Finset.exists_eq_insert_iff.2 ⟨hut, by omega⟩
      refine ⟨v, by rw [← h]; simp, ?_⟩
      rw [← h, Finset.erase_insert hv]
  change ∑ t ∈ P, ∑ v ∈ t, g (t.erase v) = 0
  rw [Finset.sum_congr rfl hsum]
  rw [Finset.sum_comm' (t' := Q) (s' := fun u => cofaces T u)]
  · refine Finset.sum_eq_zero fun u hu => ?_
    rw [Finset.sum_const, hridge u (Finset.mem_filter.1 hu).1 (Finset.mem_filter.1 hu).2,
      two_nsmul, CharTwo.add_self_eq_zero]
  · intro t u
    simp only [P, Q, Finset.mem_filter, Finset.mem_powersetCard, mem_cofaces]
    constructor
    · rintro ⟨⟨ht, htc⟩, hut, huc⟩
      exact ⟨⟨ht, hut, by omega⟩, hT t ht u hut, huc⟩
    · rintro ⟨⟨ht, hut, htc⟩, _, huc⟩
      exact ⟨⟨ht, by omega⟩, hut, huc⟩

end TopComb.TopologicalPach
