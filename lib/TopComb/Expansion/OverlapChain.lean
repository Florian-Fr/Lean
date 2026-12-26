module

public import TopComb.Expansion.Cochain

/-!
# The algebraic part of the topological overlap theorem

Let `T` be a finite complex in which every `d`-face is a coboundary (the indicator function of the
face is `δy` on the `d`-faces), and in which every nonempty face lies in at most `D` faces with one
vertex more. Let `c` be a chain map from the chains of a complex `S` to those of `T`, with
coefficients `ℤ/2`, that respects the empty face. For a face `t` of `T` let
`pullCochain c t` be the cochain `s ↦ c s t` on `S`: this is the pullback of the indicator function
of `t`. If `T` triangulates a region of `ℝ^d` and `c` comes from a map `f` of `S` to `ℝ^d`, then
`pullCochain c t` counts modulo `2` the intersections of `f(s)` with the cell dual to `t`.

`exists_pullCochain_ge` states: if `S` satisfies cofilling inequalities, has large cosystoles, and
`‖pullCochain c t‖ ≤ θ` for a small `θ` and all faces `t` of `T` with at most `d` vertices, then
`‖pullCochain c t‖ > μ` for some `d`-face `t`, with an explicit positive constant `μ`.

The proof is the argument of M. Gromov (2010) as presented by D. Dotterrer, T. Kaufman and
U. Wagner, *On expansion and topological overlap* (arXiv:1506.04558). If all `‖pullCochain c t‖` are
small, one constructs by descending induction on the dimension of the faces of `T`, using the
cofilling inequality, cochains `g t` on `S` of small norm with
`δ(g t) = pullCochain c t + ∑_{u ⊃ t} g u`. In degree `0` the right hand side is a cocycle of small
norm, hence `0`, and the sum over all vertices of `T` gives `1 = 0`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Expansion

variable {α β : Type*} [DecidableEq β]

/-- The faces of `T` that contain `t` and have one vertex more. -/
def cofaces (T : Finset (Finset β)) (t : Finset β) : Finset (Finset β) :=
  T.filter fun u => t ⊆ u ∧ #u = #t + 1

theorem mem_cofaces {T : Finset (Finset β)} {t u : Finset β} :
    u ∈ cofaces T t ↔ u ∈ T ∧ t ⊆ u ∧ #u = #t + 1 := by
  simp [cofaces]

/-- A face `w ⊇ t` with two vertices more than `t` contains exactly two cofaces of `t`, so sums over
cofaces of cofaces vanish modulo `2`. -/
theorem sum_cofaces_cofaces {T : Finset (Finset β)} (hT : ∀ s ∈ T, ∀ t ⊆ s, t ∈ T) (t : Finset β)
    (g : Finset β → ZMod 2) : ∑ u ∈ cofaces T t, ∑ w ∈ cofaces T u, g w = 0 := by
  classical
  rw [Finset.sum_comm' (t' := T.filter fun w => t ⊆ w ∧ #w = #t + 2)
    (s' := fun w => (w \ t).image fun x => insert x t)]
  · refine Finset.sum_eq_zero fun w hw => ?_
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hw
    rw [Finset.sum_const, Finset.card_image_of_injOn, Finset.card_sdiff_of_subset h1, h2,
      Nat.add_sub_cancel_left, two_nsmul]
    · exact CharTwo.add_self_eq_zero _
    · intro x hx y _ hxy
      have hx' := (Finset.mem_sdiff.1 hx).2
      have : x ∈ insert y t := by
        have hxy' : insert x t = insert y t := hxy
        rw [← hxy']; exact Finset.mem_insert_self x t
      exact (Finset.mem_insert.1 this).resolve_right hx'
  · intro u w
    rw [mem_cofaces, mem_cofaces, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
      obtain ⟨x, hx, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨h2, h3.symm⟩
      exact ⟨⟨x, Finset.mem_sdiff.2 ⟨h5 (Finset.mem_insert_self _ _), hx⟩, rfl⟩, h4, h2.trans h5,
        by omega⟩
    · rintro ⟨⟨x, hx, rfl⟩, h4, h5, h6⟩
      obtain ⟨hxw, hxt⟩ := Finset.mem_sdiff.1 hx
      have h7 : insert x t ⊆ w := Finset.insert_subset hxw h5
      have h8 := Finset.card_insert_of_notMem hxt
      exact ⟨⟨hT w h4 _ h7, Finset.subset_insert _ _, h8⟩, h4, h7, by omega⟩

/-- The coboundary of the indicator function of a face `t`: on the sets with one element more it is
the indicator function of the supersets of `t`. -/
theorem cobdTwo_indicator {t u : Finset β} (h : #u = #t + 1) :
    cobdTwo (fun s => if s ∈ ({t} : Finset (Finset β)) then 1 else 0) u =
      if t ⊆ u then 1 else 0 := by
  rw [cobdTwo_apply]
  simp only [Finset.mem_singleton]
  split_ifs with htu
  · obtain ⟨x, hx, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨htu, h.symm⟩
    rw [Finset.sum_insert hx, Finset.erase_insert hx, ite_eq_left rfl, Finset.sum_eq_zero, add_zero]
    intro v hv
    refine ite_eq_right fun h => ?_
    have := h ▸ hv
    simp at this
  · exact Finset.sum_eq_zero fun v _ => ite_eq_right fun h => htu (by
      rw [← h]; exact Finset.erase_subset _ _)

/-- The pullback of the indicator function of `t` under the chain map `c`. -/
def pullCochain (c : Finset α → Finset β →₀ ZMod 2) (t : Finset β) : Finset α → ZMod 2 :=
  fun s => c s t

variable [DecidableEq α]

/-- `c` is a chain map from the chains on `α` to the chains on `β`, with coefficients `ℤ/2`: this is
`∂(c s) = ∑_{v ∈ s} c (s \ {v})`, stated in the dual form for cochains. -/
def IsChainMapTwo (c : Finset α → Finset β →₀ ZMod 2) : Prop :=
  ∀ (φ : Finset β → ZMod 2) (s : Finset α),
    ∑ v ∈ s, evalTwo φ (c (s.erase v)) = evalTwo (cobdTwo φ) (c s)

section ChainMap

variable {S : Set (Finset α)} {T : Finset (Finset β)} {c : Finset α → Finset β →₀ ZMod 2}

omit [DecidableEq β] [DecidableEq α] in
theorem evalTwo_congr {φ ψ : Finset β → ZMod 2} {x : Finset β →₀ ZMod 2}
    (h : ∀ t, x t ≠ 0 → φ t = ψ t) : evalTwo φ x = evalTwo ψ x := by
  simp only [evalTwo, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun t ht => by rw [h t (Finsupp.mem_support_iff.1 ht)]

omit [DecidableEq α] in
theorem evalTwo_indicator (x : Finset β →₀ ZMod 2) (A : Finset (Finset β)) :
    evalTwo (fun t => if t ∈ A then 1 else 0) x = ∑ t ∈ A, x t := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, Finset.sum_add_distrib]
  | single s a => simp [Finsupp.single_apply]

/-- The coboundary of a pullback: `δ(c^* 1_t) = ∑_{u ⊃ t} c^* 1_u`. -/
theorem cobdTwo_pullCochain (hc : IsChainMapTwo c)
    (hcT : ∀ s ∈ S, ∀ t, c s t ≠ 0 → t ∈ T ∧ #t = #s) (t : Finset β) {s : Finset α} (hs : s ∈ S)
    (hst : #s = #t + 1) :
    cobdTwo (pullCochain c t) s = ∑ u ∈ cofaces T t, pullCochain c u s := by
  have h1 : ∀ x : Finset β →₀ ZMod 2, x t =
      evalTwo (fun u => if u ∈ ({t} : Finset _) then 1 else 0) x
      := fun x => by rw [evalTwo_indicator, Finset.sum_singleton]
  rw [cobdTwo_apply]
  simp only [pullCochain]
  rw [Finset.sum_congr rfl fun v _ => h1 _, hc, ← evalTwo_indicator]
  refine evalTwo_congr fun u hu => ?_
  obtain ⟨hu1, hu2⟩ := hcT s hs u hu
  rw [cobdTwo_indicator (hu2.trans hst)]
  by_cases htu : t ⊆ u
  · rw [ite_eq_left (mem_cofaces.2 ⟨hu1, htu, by omega⟩), ite_eq_left htu]
  · rw [ite_eq_right fun h => htu (mem_cofaces.1 h).2.1, ite_eq_right htu]

end ChainMap

/-- **The algebraic part of the topological overlap theorem.** Let `S` be a complex with a norm `N`
on its cochains such that all vertices together have norm `1`. Suppose that `S` satisfies the
cofilling inequality with constant `L` and has cosystoles of norm at least `η` in the degrees
`0, …, d - 1`. Let `T` be a finite complex such that the indicator function of every `d`-face is a
coboundary on the `d`-faces and every nonempty face has at most `D` cofaces, and let `c` be a chain
map from `S` to `T` with `c ∅ = ∅`. If `‖pullCochain c t‖ ≤ θ` for the nonempty faces `t` of
dimension less than `d`, where `max(1, D L)^d (μ + d θ) < min(η, 1)`, then `‖pullCochain c t‖ > μ`
for some `d`-face `t`. -/
theorem exists_pullCochain_ge [Fintype α] {N : FaceNorm α} {S : Set (Finset α)}
    {d D : ℕ} {L η θ μ : ℝ} (hL : 0 ≤ L) (hθ : 0 ≤ θ) (hμ : 0 ≤ μ)
    (hN : N.norm S 1 1 = 1) (hcof : ∀ n, 1 ≤ n → n ≤ d → IsCofilling N S n L)
    (hsys : ∀ n, 1 ≤ n → n ≤ d → IsCosystolic N S n η) {T : Finset (Finset β)}
    (hT : ∀ s ∈ T, ∀ t ⊆ s, t ∈ T)
    (hTD : ∀ t ∈ T, t.Nonempty → #(cofaces T t) ≤ D)
    (hTtop : ∀ t ∈ T, #t = d + 1 →
      ∃ y, ∀ u ∈ T, #u = d + 1 → cobdTwo y u = if u = t then 1 else 0)
    {c : Finset α → Finset β →₀ ZMod 2} (hc : IsChainMapTwo c)
    (hcT : ∀ s ∈ S, ∀ t, c s t ≠ 0 → t ∈ T ∧ #t = #s) (hc0 : c ∅ = Finsupp.single ∅ 1)
    (hθt : ∀ t ∈ T, t.Nonempty → #t ≤ d → N.norm S #t (pullCochain c t) ≤ θ)
    (hconst : max 1 (D * L) ^ d * (μ + d * θ) < min η 1) :
    ∃ t ∈ T, #t = d + 1 ∧ μ < N.norm S (d + 1) (pullCochain c t) := by
  by_contra! hsmall
  set B : ℝ := max 1 (D * L) with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  -- the bound in codimension `i`
  let r : ℕ → ℝ := fun i => B ^ i * (μ + i * θ)
  have hr0 : ∀ i, 0 ≤ r i := fun i => by positivity
  have hrle : ∀ i ≤ d, r i < min η 1 := fun i hi => by
    refine lt_of_le_of_lt ?_ hconst
    have : (i : ℝ) ≤ d := by exact_mod_cast hi
    exact mul_le_mul (pow_le_pow_right₀ hB1 hi) (by gcongr) (by positivity) (by positivity)
  have hrsucc : ∀ i, θ + D * (L * r i) ≤ r (i + 1) := fun i => by
    have h1 : (D : ℝ) * (L * r i) ≤ B * r i := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hr0 i)
    have h2 : θ ≤ B ^ (i + 1) * θ := le_mul_of_one_le_left hθ (one_le_pow₀ hB1)
    calc θ + D * (L * r i) ≤ B ^ (i + 1) * θ + B * r i := add_le_add h2 h1
      _ = r (i + 1) := by simp only [r]; push_cast; ring
  -- descending induction on the number `d + 1 - i` of vertices
  have key : ∀ i ≤ d, ∃ g : Finset β → Finset α → ZMod 2, ∀ t ∈ T, #t = d + 1 - i →
      IsCoboundary S (d + 1 - i) (pullCochain c t + ∑ u ∈ cofaces T t, g u) ∧
      N.norm S (d + 1 - i) (pullCochain c t + ∑ u ∈ cofaces T t, g u) ≤ r i := by
    intro i
    induction i with
    | zero =>
      refine fun _ => ⟨0, fun t ht htc => ?_⟩
      simp only [Nat.sub_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero] at htc ⊢
      refine ⟨?_, (hsmall t ht htc).trans (by simp [r])⟩
      obtain ⟨y, hy⟩ := hTtop t ht htc
      refine ⟨fun s => evalTwo y (c s), fun s hs hsc => ?_⟩
      rw [cobdTwo_apply, hc, pullCochain, ← Finset.sum_singleton (fun t => c s t) t,
        ← evalTwo_indicator]
      refine evalTwo_congr fun u hu => ?_
      obtain ⟨hu1, hu2⟩ := hcT s hs u hu
      simp only [hy u hu1 (hu2.trans hsc), Finset.mem_singleton]
    | succ i ih =>
      intro hi
      obtain ⟨g', hg'⟩ := ih (by omega)
      set j := d + 1 - (i + 1) with hj
      have hj1 : 1 ≤ j := by omega
      have hjd : j ≤ d := by omega
      have hij : d + 1 - i = j + 1 := by omega
      rw [hij] at hg'
      -- cofillings of the cochains one dimension higher
      have hfill : ∀ u, ∃ x : Finset α → ZMod 2, u ∈ T → #u = j + 1 →
          (∀ s ∈ S, #s = j + 1 →
            cobdTwo x s = (pullCochain c u + ∑ w ∈ cofaces T u, g' w) s) ∧
          N.norm S j x ≤ L * r i := by
        intro u
        by_cases hu : u ∈ T ∧ #u = j + 1
        · obtain ⟨⟨ψ, hψ⟩, hnorm⟩ := hg' u hu.1 hu.2
          obtain ⟨x, hx1, hx2⟩ := hcof j hj1 hjd ψ
          refine ⟨x, fun _ _ => ⟨fun s hs hsc => (hx1 s hs hsc).trans (hψ s hs hsc).symm,
            hx2.trans (mul_le_mul_of_nonneg_left ?_ hL)⟩⟩
          rw [← N.norm_congr hψ]
          exact hnorm
        · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hu⟩
      choose g hg using hfill
      refine ⟨g, fun t ht htc => ?_⟩
      have htne : t.Nonempty := Finset.card_pos.1 (by omega)
      have hcofT : ∀ u ∈ cofaces T t, u ∈ T ∧ #u = j + 1 := fun u hu => by
        obtain ⟨h1, -, h2⟩ := mem_cofaces.1 hu
        exact ⟨h1, by omega⟩
      have hnorm : N.norm S j (pullCochain c t + ∑ u ∈ cofaces T t, g u) ≤ r (i + 1) := by
        refine le_trans ((N.norm_add_le _ _).trans (add_le_add ?_ ?_)) (hrsucc i)
        · have := hθt t ht htne (by omega)
          rwa [htc] at this
        · refine (N.norm_sum_le _ _).trans ?_
          calc ∑ u ∈ cofaces T t, N.norm S j (g u) ≤ ∑ _u ∈ cofaces T t, L * r i :=
                Finset.sum_le_sum fun u hu => (hg u (hcofT u hu).1 (hcofT u hu).2).2
            _ = #(cofaces T t) * (L * r i) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ D * (L * r i) := by
                have : (#(cofaces T t) : ℝ) ≤ D := by exact_mod_cast hTD t ht htne
                exact mul_le_mul_of_nonneg_right this (mul_nonneg hL (hr0 i))
      refine ⟨?_, hnorm⟩
      by_contra hcob
      refine absurd (hsys j hj1 hjd _ ?_ hcob) (not_le.2 (hnorm.trans_lt
        ((hrle (i + 1) hi).trans_le (min_le_left _ _))))
      -- the cochain is a cocycle
      intro s hs hsc
      rw [map_add, Pi.add_apply, map_sum, Finset.sum_apply,
        cobdTwo_pullCochain hc hcT t hs (by omega), ← Finset.sum_add_distrib]
      have h1 : ∀ u ∈ cofaces T t, pullCochain c u s + cobdTwo (g u) s =
          ∑ w ∈ cofaces T u, g' w s := fun u hu => by
        rw [(hg u (hcofT u hu).1 (hcofT u hu).2).1 s hs hsc, Pi.add_apply, ← add_assoc,
          show pullCochain c u s + pullCochain c u s = 0 from CharTwo.add_self_eq_zero _, zero_add,
          Finset.sum_apply]
      rw [Finset.sum_congr rfl h1]
      exact sum_cofaces_cofaces hT t fun w => g' w s
  -- in degree `0` the cochains vanish
  obtain ⟨g, hg⟩ := key d le_rfl
  simp only [Nat.add_sub_cancel_left] at hg
  obtain ⟨x, hx, hxc⟩ : ∃ x ∈ S, #x = 1 := by
    by_contra! hno
    rw [N.norm_eq_zero fun s hs hsc => absurd hsc (hno s hs)] at hN
    exact zero_ne_one hN
  have hzero : ∀ t ∈ T, #t = 1 → (pullCochain c t + ∑ u ∈ cofaces T t, g u) x = 0 := by
    intro t ht htc
    obtain ⟨⟨ψ, hψ⟩, hnorm⟩ := hg t ht htc
    have hψ' : ∀ s ∈ S, #s = 1 → (pullCochain c t + ∑ u ∈ cofaces T t, g u) s = ψ ∅ := by
      intro s hs hsc
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hsc
      rw [hψ _ hs hsc, cobdTwo_apply]
      simp
    rw [hψ' x hx hxc]
    by_contra hne
    have h1 : ψ ∅ = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hne
    rw [N.norm_congr (ψ := 1) fun s hs hsc => (hψ' s hs hsc).trans h1, hN] at hnorm
    exact absurd hnorm (not_le.2 ((hrle d le_rfl).trans_le (min_le_right _ _)))
  -- the sum over the vertices of `T`
  have hsum : ∑ t ∈ cofaces T ∅, (pullCochain c t + ∑ u ∈ cofaces T t, g u) x = 0 :=
    Finset.sum_eq_zero fun t ht => by
      obtain ⟨h1, -, h2⟩ := mem_cofaces.1 ht
      exact hzero t h1 (by simpa using h2)
  simp only [Pi.add_apply, Finset.sum_apply] at hsum
  rw [Finset.sum_add_distrib, sum_cofaces_cofaces hT ∅ fun u => g u x, add_zero,
    ← cobdTwo_pullCochain hc hcT ∅ hx (by simpa using hxc)] at hsum
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hxc
  rw [cobdTwo_apply] at hsum
  simp [pullCochain, hc0] at hsum

end TopComb.Expansion
