module

public import TopComb.MatroidGeometry.BergmanFan
public import TopComb.MatroidGeometry.FanComplex
public import TopComb.MatroidGeometry.FlatLattice
public import TopComb.MatroidGeometry.NestedSetComplex

/-!
# The Bergman complex of a matroid

Let `M` be a matroid without loops on a finite set. The Bergman complex of `M` is the link of the
Bergman fan: the set of the vectors in the Bergman fan with coordinate sum `0` and Euclidean norm
`1` (`TopComb.MatroidGeometry.bergmanComplex`). The normalization of the sum removes the line of the
constant vectors, which lies in the fan.

* `TopComb.MatroidGeometry.isFanComplex_chainComplex`: **the fine subdivision of the Bergman fan**:
  every vector of the fan is in exactly one way the sum of a constant vector and of a nonnegative
  combination of the indicator vectors of a chain of flats different from the empty set and from the
  ground set.
* `TopComb.MatroidGeometry.exists_homeomorph_orderComplex_bergmanComplex`: **the theorem of Ardila
  and Klivans**: the Bergman complex is homeomorphic to the order complex of the proper part of the
  lattice of flats.
* `TopComb.MatroidGeometry.nonempty_homotopyEquiv_sphereWedge_bergmanComplex`: the Bergman complex
  of a matroid of rank `d + 2` is homotopy equivalent to a wedge of `|μ(∅, E)|` spheres of dimension
  `d`.

## References

* F. Ardila and C. J. Klivans, *The Bergman complex of a matroid and phylogenetic trees*, 2006.
-/

@[expose] public section

open Set Matroid
open scoped ContinuousMap

namespace TopComb.MatroidGeometry

universe v

variable {α : Type v} {M : Matroid α}

/-- The indicator vector of a flat. -/
noncomputable def flatVec (M : Matroid α) (F : Flats M) : α → ℝ := (F : Set α).indicator 1

theorem flatVec_of_mem {F : Flats M} {a : α} (h : a ∈ (F : Set α)) : flatVec M F a = 1 := by
  simp [flatVec, h]

theorem flatVec_of_notMem {F : Flats M} {a : α} (h : a ∉ (F : Set α)) : flatVec M F a = 0 := by
  simp [flatVec, h]

theorem linearCombination_flatVec [Fintype (Flats M)] (x : Flats M →₀ ℝ) (a : α) :
    Finsupp.linearCombination ℝ (flatVec M) x a = ∑ F, x F * flatVec M F a := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun i => by simp), Finset.sum_apply]
  rfl

variable [Finite α]

/-! ### Combinations along a chain -/

section Chain

variable {x : Flats M →₀ ℝ}

omit [Finite α] in
private theorem comparable (hx : IsConePoint (chainComplex {F : Flats M | F ≠ ⊥ ∧ F ≠ ⊤}) x)
    {F G : Flats M} (hF : x F ≠ 0) (hG : x G ≠ 0) : F ≤ G ∨ G ≤ F := by
  rcases hx.2 with rfl | h
  · simp at hF
  · exact h.2.1.total (Finsupp.mem_support_iff.2 hF) (Finsupp.mem_support_iff.2 hG)

/-- For a combination of the indicator vectors of a chain of flats, the values on a flat `F` of the
chain exceed the other values by at least the coefficient of `F`. -/
theorem linearCombination_flatVec_add_le
    (hx : IsConePoint (chainComplex {F : Flats M | F ≠ ⊥ ∧ F ≠ ⊤}) x)
    {F : Flats M} (hF : x F ≠ 0) {a b : α} (ha : a ∈ (F : Set α)) (hb : b ∉ (F : Set α)) :
    Finsupp.linearCombination ℝ (flatVec M) x b + x F ≤
      Finsupp.linearCombination ℝ (flatVec M) x a := by
  classical
  have := Fintype.ofFinite (Flats M)
  rw [linearCombination_flatVec, linearCombination_flatVec]
  calc ∑ G, x G * flatVec M G b + x F
      = ∑ G, (x G * flatVec M G b + if G = F then x F else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
    _ ≤ _ := Finset.sum_le_sum fun G _ => by
        by_cases hGF : G = F
        · subst hGF
          rw [flatVec_of_mem ha, flatVec_of_notMem hb]
          simp
        · rw [ite_eq_right hGF, add_zero]
          by_cases hG : x G = 0
          · simp [hG]
          · refine mul_le_mul_of_nonneg_left ?_ (hx.1 G)
            by_cases hbG : b ∈ (G : Set α)
            · have haG : a ∈ (G : Set α) := (comparable hx hF hG).elim (fun h => h ha)
                fun h => absurd (h hbG) hb
              rw [flatVec_of_mem hbG, flatVec_of_mem haG]
            · rw [flatVec_of_notMem hbG]
              exact indicator_nonneg (fun _ _ => zero_le_one) _

/-- A set that is separated from its complement by the values of the combination is a flat of the
chain. -/
private theorem exists_flat_eq (hx : IsConePoint (chainComplex {F : Flats M | F ≠ ⊥ ∧ F ≠ ⊤}) x)
    (F : Flats M) {S : Set α} {a b : α}
    (hS : ∀ e ∈ S, Finsupp.linearCombination ℝ (flatVec M) x a ≤
      Finsupp.linearCombination ℝ (flatVec M) x e)
    (hS' : ∀ e ∉ S, Finsupp.linearCombination ℝ (flatVec M) x e ≤
      Finsupp.linearCombination ℝ (flatVec M) x b)
    (hab : Finsupp.linearCombination ℝ (flatVec M) x b + x F <
      Finsupp.linearCombination ℝ (flatVec M) x a) : ∃ G ≠ F, x G ≠ 0 ∧ (G : Set α) = S := by
  classical
  have := Fintype.ofFinite (Flats M)
  obtain ⟨G, hGF, hG0, haG, hbG⟩ : ∃ G ≠ F, x G ≠ 0 ∧ a ∈ (G : Set α) ∧ b ∉ (G : Set α) := by
    by_contra! hcon
    refine absurd hab (not_lt.2 ?_)
    rw [linearCombination_flatVec, linearCombination_flatVec]
    calc ∑ G, x G * flatVec M G a
        ≤ ∑ G, (x G * flatVec M G b + if G = F then x F else 0) := Finset.sum_le_sum fun G _ => by
          have h1 : flatVec M G a ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) a
          have h2 : 0 ≤ flatVec M G b := indicator_nonneg (fun _ _ => zero_le_one) _
          have h3 := hx.1 G
          by_cases hGF : G = F
          · subst hGF
            rw [ite_eq_left rfl]
            nlinarith
          · rw [ite_eq_right hGF, add_zero]
            by_cases hG : x G = 0
            · simp [hG]
            · by_cases haG : a ∈ (G : Set α)
              · rw [flatVec_of_mem haG, flatVec_of_mem (hcon G hGF hG haG)]
              · rw [flatVec_of_notMem haG, mul_zero]
                exact mul_nonneg h3 h2
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
  have hpos : 0 < x G := lt_of_le_of_ne (hx.1 G) hG0.symm
  refine ⟨G, hGF, hG0, Subset.antisymm (fun e he => ?_) fun e he => ?_⟩
  · by_contra heS
    linarith [linearCombination_flatVec_add_le hx hG0 he hbG, hS' e heS]
  · by_contra heG
    linarith [linearCombination_flatVec_add_le hx hG0 haG heG, hS e he]

omit [Finite α] in
private theorem coe_ne_empty [M.Loopless] {F : Flats M} (h : F ≠ ⊥) : (F : Set α).Nonempty := by
  rw [nonempty_iff_ne_empty]
  exact fun h' => h (Subtype.ext (h'.trans coe_bot_flats_of_loopless.symm))

omit [Finite α] in
private theorem exists_notMem (hE : M.E = univ) {F : Flats M} (h : F ≠ ⊤) :
    ∃ b, b ∉ (F : Set α) := by
  by_contra! h'
  exact h (Subtype.ext ((eq_univ_of_forall h').trans hE.symm))

private theorem exists_le_add [M.Loopless] (hE : M.E = univ)
    (hx : IsConePoint (chainComplex {F : Flats M | F ≠ ⊥ ∧ F ≠ ⊤}) x) {F : Flats M} (h : F ≠ ⊥)
    (h' : F ≠ ⊤) : ∃ a ∈ (F : Set α), ∃ b ∉ (F : Set α),
      Finsupp.linearCombination ℝ (flatVec M) x a ≤
        Finsupp.linearCombination ℝ (flatVec M) x b + x F := by
  obtain ⟨a, ha, hmin⟩ := (toFinite (F : Set α)).exists_minimalFor
    (Finsupp.linearCombination ℝ (flatVec M) x) _ (coe_ne_empty h)
  obtain ⟨b, hb, hmax⟩ := (toFinite (F : Set α)ᶜ).exists_maximalFor
    (Finsupp.linearCombination ℝ (flatVec M) x) _ (exists_notMem hE h')
  refine ⟨a, ha, b, hb, le_of_not_gt fun hab => ?_⟩
  obtain ⟨G, hGF, -, hG⟩ := exists_flat_eq hx F
    (fun e he => (le_total _ _).elim id fun h => hmin he h)
    (fun e he => (le_total _ _).elim id fun h => hmax he h) hab
  exact hGF (Subtype.ext hG)

end Chain

/-! ### The fine subdivision -/

private theorem exists_chain_rep (hE : M.E = univ) (n : ℕ) : ∀ w : α → ℝ,
    (∀ t, M.IsFlat {a | t ≤ w a}) → (range w).ncard = n →
      ∃ (x : Flats M →₀ ℝ) (c : ℝ), (∀ F, 0 ≤ x F) ∧ (∀ F, x F ≠ 0 → (F : Set α).Nonempty ∧ F ≠ ⊤ ∧
        ∃ t, (F : Set α) = {a | t ≤ w a}) ∧
        ∀ a, w a = Finsupp.linearCombination ℝ (flatVec M) x a + c := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw hn
    rcases isEmpty_or_nonempty α with hα | hα
    · exact ⟨0, 0, fun _ => le_rfl, fun F h => absurd rfl h, fun a => hα.elim a⟩
    obtain ⟨a₀, ha₀⟩ := Finite.exists_min w
    rcases {a | w a₀ < w a}.eq_empty_or_nonempty with h0 | hne
    · refine ⟨0, w a₀, fun _ => le_rfl, fun F h => absurd rfl h, fun a => ?_⟩
      rw [map_zero, Pi.zero_apply, zero_add]
      exact le_antisymm (not_lt.1 fun h => (h0 ▸ h : a ∈ (∅ : Set α))) (ha₀ a)
    obtain ⟨a₁, ha₁, hmin⟩ := (toFinite {a | w a₀ < w a}).exists_minimalFor w _ hne
    replace hmin : ∀ a, w a₀ < w a → w a₁ ≤ w a := fun a ha =>
      (le_total _ _).elim id fun h => hmin ha h
    replace ha₁ : w a₀ < w a₁ := ha₁
    let w' : α → ℝ := fun a => max (w a) (w a₁)
    have hw'S : ∀ t, w a₁ < t → {a | t ≤ w' a} = {a | t ≤ w a} := fun t ht => by
      ext a
      exact ⟨fun h => (le_max_iff.1 h).resolve_right (not_le.2 ht), fun h =>
        show t ≤ max (w a) (w a₁) from le_max_of_le_left h⟩
    have hw'T : ∀ t, t ≤ w a₁ → {a | t ≤ w' a} = univ := fun t ht =>
      eq_univ_of_forall fun a => ht.trans (le_max_right _ _)
    have hrange : range w' ⊂ range w := by
      refine ⟨?_, fun h => ?_⟩
      · rintro _ ⟨a, rfl⟩
        rcases max_choice (w a) (w a₁) with h | h
        · exact ⟨a, h.symm⟩
        · exact ⟨a₁, h.symm⟩
      · obtain ⟨a, ha⟩ := h ⟨a₀, rfl⟩
        exact absurd (le_max_right (w a) (w a₁)) (not_le.2 (ha.trans_lt ha₁))
    obtain ⟨x, c, hx0, hxF, hxw⟩ := ih _ (hn ▸ ncard_lt_ncard hrange (toFinite _)) w' (fun t => by
      rcases le_or_gt t (w a₁) with ht | ht
      · rw [hw'T t ht, ← hE]
        exact M.ground_isFlat
      · rw [hw'S t ht]
        exact hw t) rfl
    let S : Flats M := ⟨{a | w a₁ ≤ w a}, hw _⟩
    refine ⟨x + Finsupp.single S (w a₁ - w a₀), c - (w a₁ - w a₀), fun F => ?_, fun F hF => ?_,
      fun a => ?_⟩
    · rw [Finsupp.add_apply, Finsupp.single_apply]
      have := hx0 F
      split <;> linarith
    · by_cases hFS : F = S
      · subst hFS
        refine ⟨⟨a₁, le_refl (w a₁)⟩, fun h => ?_, _, rfl⟩
        have : a₀ ∈ ((⊤ : Flats M) : Set α) := by
          rw [coe_top_flats, hE]
          trivial
        rw [← h] at this
        exact absurd this (not_le.2 ha₁)
      · rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hFS), add_zero] at hF
        obtain ⟨h1, h2, t, ht⟩ := hxF F hF
        refine ⟨h1, h2, t, ?_⟩
        rw [ht, hw'S t (lt_of_not_ge fun h => h2 (Subtype.ext ?_))]
        rw [ht, hw'T t h, coe_top_flats, hE]
    · rw [map_add, Finsupp.linearCombination_single, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := hxw a
      by_cases ha : w a₁ ≤ w a
      · have h2 : w' a = w a := max_eq_left ha
        rw [flatVec_of_mem (F := S) ha]
        linarith
      · have h2 : w' a = w a₁ := max_eq_right (not_le.1 ha).le
        have h3 : w a = w a₀ := le_antisymm (not_lt.1 fun h => ha (hmin a h)) (ha₀ a)
        rw [flatVec_of_notMem (F := S) ha]
        linarith

/-- **The fine subdivision of the Bergman fan** (Ardila and Klivans): for a matroid without loops on
a finite set, every vector of the Bergman fan is in exactly one way the sum of a constant vector and
of a nonnegative combination of the indicator vectors of a chain of flats different from the empty
set and the ground set, and all these sums are in the Bergman fan. -/
theorem isFanComplex_chainComplex [M.Loopless] (hE : M.E = univ) :
    IsFanComplex (chainComplex {F : Flats M | F ≠ ⊥ ∧ F ≠ ⊤}) (flatVec M) (bergmanFan M) := by
  have hsup : ∀ (w : α → ℝ) t, superlevel M w t = {a | t ≤ w a} := fun w t => by
    ext a
    simp [mem_superlevel, hE]
  refine ⟨fun x hx c => ?_, fun w hw => ?_, fun x y hx hy c hxy => ?_⟩
  · refine mem_bergmanFan_iff_isFlat.2 fun t => ?_
    rw [hsup]
    set S := {a | t ≤ Finsupp.linearCombination ℝ (flatVec M) x a + c} with hS
    rcases S.eq_empty_or_nonempty with h0 | hne
    · rw [h0, ← coe_bot_flats_of_loopless (M := M)]
      exact (⊥ : Flats M).2
    rcases Sᶜ.eq_empty_or_nonempty with h1 | hne'
    · rw [compl_empty_iff.1 h1, ← hE]
      exact M.ground_isFlat
    obtain ⟨a, ha, hmin⟩ := (toFinite S).exists_minimalFor
      (Finsupp.linearCombination ℝ (flatVec M) x) _ hne
    obtain ⟨b, hb, hmax⟩ := (toFinite Sᶜ).exists_maximalFor
      (Finsupp.linearCombination ℝ (flatVec M) x) _ hne'
    have hx0 : x ⊥ = 0 := by
      by_contra h
      rcases hx.2 with rfl | hx'
      · simp at h
      · exact (hx'.2.2 (Finsupp.mem_support_iff.2 h)).1 rfl
    obtain ⟨G, -, -, hG⟩ := exists_flat_eq hx ⊥
      (fun e he => (le_total _ _).elim id fun h => hmin he h)
      (fun e he => (le_total _ _).elim id fun h => hmax he h) (by
        have h1 : t ≤ Finsupp.linearCombination ℝ (flatVec M) x a + c := ha
        have h2 : ¬ t ≤ Finsupp.linearCombination ℝ (flatVec M) x b + c := hb
        rw [hx0]
        linarith)
    exact hG ▸ G.2
  · have h := mem_bergmanFan_iff_isFlat.1 hw
    simp only [hsup] at h
    obtain ⟨x, c, hx0, hxF, hxw⟩ := exists_chain_rep hE _ w h rfl
    refine ⟨x, ⟨hx0, ?_⟩, c, hxw⟩
    rcases eq_or_ne x 0 with h0 | h0
    · exact Or.inl h0
    · refine Or.inr ⟨Finsupp.support_nonempty_iff.2 h0, fun F hF G hG _ => ?_, fun F hF => ?_⟩
      · obtain ⟨-, -, s, hs⟩ := hxF F (Finsupp.mem_support_iff.1 hF)
        obtain ⟨-, -, t, ht⟩ := hxF G (Finsupp.mem_support_iff.1 hG)
        change (F : Set α) ⊆ G ∨ (G : Set α) ⊆ F
        rw [hs, ht]
        exact (le_total t s).imp (fun h a ha => h.trans ha) fun h a ha => h.trans ha
      · obtain ⟨h1, h2, -⟩ := hxF F (Finsupp.mem_support_iff.1 hF)
        exact ⟨fun h => h1.ne_empty (h ▸ coe_bot_flats_of_loopless), h2⟩
  · have key : ∀ (x y : Flats M →₀ ℝ) (c : ℝ),
        IsConePoint (chainComplex {F : Flats M | F ≠ ⊥ ∧ F ≠ ⊤}) x →
        IsConePoint (chainComplex {F : Flats M | F ≠ ⊥ ∧ F ≠ ⊤}) y →
        (∀ a, Finsupp.linearCombination ℝ (flatVec M) x a =
          Finsupp.linearCombination ℝ (flatVec M) y a + c) → ∀ F, x F ≤ y F := by
      intro x y c hx hy hxy F
      by_cases h : x F = 0
      · exact h ▸ hy.1 F
      have hF : F ≠ ⊥ ∧ F ≠ ⊤ := by
        rcases hx.2 with rfl | hx'
        · simp at h
        · exact hx'.2.2 (Finsupp.mem_support_iff.2 h)
      obtain ⟨a, ha, b, hb, hab⟩ := exists_le_add hE hy hF.1 hF.2
      linarith [linearCombination_flatVec_add_le hx h ha hb, hxy a, hxy b]
    exact Finsupp.ext fun F => le_antisymm (key x y c hx hy hxy F)
      (key y x (-c) hy hx (fun a => by linarith [hxy a]) F)

/-! ### The Bergman complex -/

section Complex

omit [Finite α]

variable [Fintype α]

/-- **The Bergman complex** of a matroid: the vectors in the Bergman fan with coordinate sum `0` and
Euclidean norm `1`. -/
def bergmanComplex (M : Matroid α) : Set (α → ℝ) := fanLink (bergmanFan M)

theorem mem_bergmanComplex {w : α → ℝ} :
    w ∈ bergmanComplex M ↔ w ∈ bergmanFan M ∧ ∑ a, w a = 0 ∧ ∑ a, w a ^ 2 = 1 := Iff.rfl

theorem isCompact_bergmanComplex (M : Matroid α) : IsCompact (bergmanComplex M) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · refine isClosed_bergmanFan.inter (IsClosed.inter (s₁ := {w : α → ℝ | ∑ a, w a = 0})
      (s₂ := {w : α → ℝ | ∑ a, w a ^ 2 = 1}) ?_ ?_)
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : α → ℝ)) (r := 1)).subset fun w hw => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro a
    have h1 := Finset.single_le_sum (f := fun a => w a ^ 2) (fun b _ => sq_nonneg (w b))
      (Finset.mem_univ a)
    rw [hw.2.2] at h1
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)

/-- **The theorem of Ardila and Klivans**: the Bergman complex of a matroid without loops on a
finite set is homeomorphic to the order complex of the proper part of the lattice of flats. The
homeomorphism maps the point with barycentric coordinates `x F` to the normal form of the vector
`∑ x F • 1_F`: there are `s > 0` and `c` such that the image has the coordinates
`s * ∑ x F * 1_F a + c`. -/
theorem exists_homeomorph_orderComplex_bergmanComplex [Nonempty α] [M.Loopless] (hE : M.E = univ) :
    ∃ e : Nerve.Poly (TauCeti.AbstractSimplicialComplex.orderComplex
        {F : Flats M // F ≠ ⊥ ∧ F ≠ ⊤}).toPreAbstractSimplicialComplex ≃ₜ bergmanComplex M,
      ∀ x, ∃ s > (0 : ℝ), ∃ c : ℝ, ∀ a, (e x : α → ℝ) a =
        s * (x.1.1.sum fun F r => r * flatVec M F a) + c := by
  classical
  obtain ⟨e, he⟩ := (isFanComplex_chainComplex hE).exists_homeomorph
  let f := (Nerve.relabelHomeomorph (TauCeti.AbstractSimplicialComplex.orderComplex
    {F : Flats M // F ≠ ⊥ ∧ F ≠ ⊤}).toPreAbstractSimplicialComplex
    (Function.Embedding.subtype fun F : Flats M => F ≠ ⊥ ∧ F ≠ ⊤)).trans
    (Nerve.congrHomeomorph (map_orderComplex_subtype {F : Flats M | F ≠ ⊥ ∧ F ≠ ⊤}))
  refine ⟨f.trans e, fun x => ?_⟩
  obtain ⟨s, hs, c, h⟩ := he (f x)
  refine ⟨s, hs, c, fun a => ?_⟩
  change (e (f x) : α → ℝ) a = _
  rw [h]
  have hf : (f x).1.1 = Finsupp.mapDomain Subtype.val x.1.1 :=
    PreAbstractSimplicialComplex.relabelingHomeomorph_val _ _ _ _ _
  rw [hf, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_apply]
  rfl

end Complex

end TopComb.MatroidGeometry

namespace TopComb.MatroidGeometry

universe u

variable {α : Type u} {M : Matroid α}

/-- A matroid of rank at least two has flats different from the set of the loops and the ground set.
-/
theorem nonempty_properPart_flats {d : ℕ} (hr : M.eRank = d + 2) :
    Nonempty {F : Flats M // F ≠ ⊥ ∧ F ≠ ⊤} := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  obtain ⟨e, he⟩ : B.Nonempty := by
    rw [← encard_ne_zero, hB.encard_eq_eRank, hr]
    simp
  have he' : M.IsNonloop e := hB.indep.isNonloop_of_mem he
  refine ⟨⟨_, (isAtom_closure_singleton he').1, fun h => ?_⟩⟩
  have h1 := congrArg (fun F : Flats M => M.eRk F) h
  simp only [coe_top_flats, M.eRk_ground, M.eRk_closure_eq, he'.eRk_eq, hr] at h1
  norm_cast at h1
  omega

/-- **The homotopy type of the Bergman complex** (Ardila and Klivans): for a matroid of rank `d + 2`
without loops on a finite set, the Bergman complex is homotopy equivalent to a wedge of `|μ(∅, E)|`
spheres of dimension `d`, where `μ` is the Möbius function of the lattice of flats. -/
theorem nonempty_homotopyEquiv_sphereWedge_bergmanComplex [Fintype α] [M.Loopless] (hE : M.E = univ)
    [LocallyFiniteOrder (Flats M)] [DecidableEq (Flats M)] {d : ℕ} (hr : M.eRank = d + 2) :
    Nonempty (bergmanComplex M ≃ₕ TopCat.sphereWedge.{u}
      fun _ : ULift.{u} (Fin (IncidenceAlgebra.mu ℤ (⊥ : Flats M) ⊤).natAbs) => d) := by
  have := nonempty_properPart_flats hr
  have : Nonempty α := by
    obtain ⟨F, h, -⟩ := this
    obtain ⟨a, -⟩ := coe_ne_empty h
    exact ⟨a⟩
  obtain ⟨e, -⟩ := exists_homeomorph_orderComplex_bergmanComplex hE
  obtain ⟨φ⟩ := nonempty_homotopyEquiv_sphereWedge_geometricLattice (L := Flats M) (n := d + 2)
    (by rw [height_top_flats, hr]; rfl)
  exact ⟨e.symm.toHomotopyEquiv.trans φ⟩

end TopComb.MatroidGeometry
