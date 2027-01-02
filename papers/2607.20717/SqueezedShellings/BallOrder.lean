module

public import SqueezedShellings.Translations

/-!
# The order of the facets of a relative squeezed ball

Definition 4.7 and Remark 4.8 of arXiv:2607.20717.

* `SqueezedShellings.next k I`: the antichain `φ_{k+1}(I({k, k + 1}))` that defines the ball `B'` in
  Condition 4 of Definition 4.7.
* `SqueezedShellings.IsTotalOrderFamily n t tot`: the total orders `<_{tot}` in all dimensions that
  occur in the recursion; `SqueezedShellings.isTotalOrderFamily_const`: one total order in each
  dimension; `SqueezedShellings.isTotalOrderFamily_induced`: the orders that are induced by a total
  order of `𝓕^{[1,n]}_{2t}`.
* `SqueezedShellings.ballLT`: **the order `<_B`.**
* `SqueezedShellings.isStrictTotalOrder_ballLT`: it is a strict total order of the facets.
* `SqueezedShellings.remark_4_8`: the case `t = 1`.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopComb TopComb.Squeezed

namespace SqueezedShellings

variable {t n : ℕ}

/-! ### The ball `B'` -/

/-- The antichain `φ_{k+1}(I({k, k + 1}))`. -/
noncomputable def next (k : ℕ) (I : Finset (Fin (t + 1) → ℕ)) : Finset (Fin t → ℕ) :=
  phi (k + 1) (restrict t {k, k + 1} I)

/-- The initial set of `φ_{k+1}(I({k, k + 1}))` consists of the tuples `F'` of the facets `F` of
`B(I)` with minimum `k`. -/
theorem ideal_next (k : ℕ) (I : Finset (Fin (t + 1) → ℕ)) :
    ideal (next k I) = slice (ideal I) k := by
  have hI := isInitialSet_ideal I
  ext c
  rw [next, mem_ideal_phi, mem_slice_iff fun a ha => (hI.isAdmissible a ha).isSpaced]
  have key : 1 ≤ k → IsAdmissible c →
      ((fun i => c i + (k + 1)) ∈ ideal (restrict t {k, k + 1} I) ↔ consShift k c ∈ ideal I) := by
    intro hk hc
    have h1 := isAdmissible_consShift_iff.2 ⟨hk, hc⟩
    have h2 : pre 1 (consShift k c) = {k, k + 1} := pre_one _
    have h3 : lastVtx 1 (consShift k c) = k + 1 := by
      rw [lastVtx, h2, sup_insert, sup_singleton]
      exact max_eq_right (Nat.le_succ k)
    rw [← h2, mem_ideal_restrict_iff h1 (isAdmissible_add hc _)
      fun q => by rw [h3]; have := hc.one_le q; omega]
    rw [show glue 1 (consShift k c) (fun i => c i + (k + 1)) = consShift k c from
      ((eq_glue_iff (a := consShift k c)).2 ⟨fun _ _ => rfl, rfl⟩).symm]
  constructor
  · rintro ⟨hc, h⟩
    refine (key ?_ hc).1 h
    obtain ⟨-, d, hd, -⟩ := mem_ideal.1 h
    obtain ⟨-, -, b, hb, h1⟩ := (mem_restrict.1 hd).prop
    obtain ⟨i, hi⟩ := mem_facet.1 (h1 ▸ mem_union_left _ (mem_insert_self k _) : k ∈ facet b)
    have := (hI.isAdmissible b hb).one_le i
    omega
  · intro h
    obtain ⟨hk, hc⟩ := isAdmissible_consShift_iff.1 (hI.isAdmissible _ h)
    exact ⟨hc, (key hk hc).2 h⟩

/-- The set `F' = φ_{k+1}(F ∖ {k, k + 1})`, where `k = min F`. The tuple of `F'` is
`TopComb.Squeezed.shiftTail a`. -/
theorem facet_shiftTail {a : Fin (t + 1) → ℕ} (ha : IsSpaced a) :
    facet (shiftTail a) = (facet a \ {a 0, a 0 + 1}).image (· - (a 0 + 1)) := by
  have h := facet_consShift (a 0) (shiftTail a)
  rw [consShift_shiftTail ha] at h
  have h1 : Disjoint ((facet (shiftTail a)).image (· + (a 0 + 1))) {a 0, a 0 + 1} := by
    refine disjoint_left.2 fun v hv hv' => ?_
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
    obtain ⟨i, hi⟩ := mem_facet.1 hw
    have h2 := shiftTail_apply ha i
    have h3 := ha 0 i.succ i.succ_pos
    rw [mem_insert, mem_singleton] at hv'
    omega
  rw [h, union_sdiff_left, sdiff_eq_self_of_disjoint h1, image_image]
  exact (image_id.symm.trans (image_congr fun v _ => (Nat.add_sub_cancel v (a 0 + 1)).symm))

/-- The sets `F'` are facets of `B'`, and `B'` is a relative squeezed ball: for a facet `F` of
`B(I) ∖ B(I - 1)` with minimum `k`, the tuple of `F'` belongs to
`𝓕(φ_{k+1}(I({k, k + 1}))) ∖ 𝓕(φ_{k+1}((I - 1)({k, k + 1})))`, and
`φ_{k+1}((I - 1)({k, k + 1})) ≺_p φ_{k+1}(I({k, k + 1}))`. -/
theorem prec_next (k : ℕ) (I : Finset (Fin (t + 1) → ℕ)) : Prec (next k (sub I)) (next k I) := by
  rw [Prec, ideal_next, ideal_sub, ideal_sub, ideal_next]
  exact (isInitialSet_ideal I).slice_lowered_subset k

theorem shiftTail_mem_next {I : Finset (Fin (t + 1) → ℕ)} {a : Fin (t + 1) → ℕ}
    (ha : a ∈ ideal I \ ideal (sub I)) :
    shiftTail a ∈ ideal (next (a 0) I) \ ideal (next (a 0) (sub I)) := by
  obtain ⟨ha, haL⟩ := mem_sdiff.1 ha
  have hs := ((isInitialSet_ideal I).isAdmissible a ha).isSpaced
  rw [ideal_next, ideal_next]
  refine mem_sdiff.2 ⟨shiftTail_mem_slice ha, fun h => haL ?_⟩
  rwa [mem_slice_iff fun a ha => ((isInitialSet_ideal _).isAdmissible a ha).isSpaced,
    consShift_shiftTail hs] at h

/-! ### The total orders -/

/-- The total orders `<_{tot}` that occur in the recursion of Definition 4.7. In the paper,
`<_{tot}` is a total order that extends `<_p`, and the recursion uses it for the relative squeezed
balls `B'` of lower dimension, too. Here `tot [k₁, …, k_j] s` is the order of the tuples of length
`s` that is used after the pairs `{k₁, k₁ + 1}, …` have been removed by Condition 4. It is a
total order of `𝓕^{[1,n']}_{2s}` that extends `<_p`, for `s ≥ 1`, `s + j = t` and
`n' = n - (k₁ + 1) - … - (k_j + 1)`; the sets `F'` belong to `𝓕^{[1,n']}_{2s}`. -/
def IsTotalOrderFamily (n t : ℕ) (tot : List ℕ → ∀ s : ℕ, (Fin s → ℕ) → (Fin s → ℕ) → Prop) :
    Prop :=
  ∀ (l : List ℕ) (s : ℕ), (∀ k ∈ l, 1 ≤ k) → 1 ≤ s → s + l.length = t →
    IsLinearExtension (family (n - (l.map (· + 1)).sum) s) (tot l s)

theorem family_mono {m : ℕ} (h : m ≤ n) : family m t ⊆ family n t := fun _ ha =>
  let ⟨h1, h2⟩ := mem_family.1 ha
  mem_family.2 ⟨h1, fun i => (h2 i).trans h⟩

/-- **One total order in each dimension.** -/
theorem isTotalOrderFamily_const {r : ∀ s : ℕ, (Fin s → ℕ) → (Fin s → ℕ) → Prop}
    (hr : ∀ s, 1 ≤ s → s ≤ t → IsLinearExtension (family n s) (r s)) :
    IsTotalOrderFamily n t fun _ => r := fun _ s _ h1 h2 =>
  (hr s h1 (by omega)).mono (family_mono (Nat.sub_le _ _))

/-- **The orders that are induced by an order `r` of the tuples of length `t`.** The tuples `F'` and
`G'` are compared like the tuples `F` and `G`: in the order for the list `k :: l`, a pair
`{k, k + 1}` is added, and the other pairs are translated by `k + 1`. -/
def induced : ∀ t : ℕ, ((Fin t → ℕ) → (Fin t → ℕ) → Prop) →
    List ℕ → ∀ s : ℕ, (Fin s → ℕ) → (Fin s → ℕ) → Prop
  | t, r, [], s, b, a => ∃ h : s = t, r (fun i => b (i.cast h.symm)) fun i => a (i.cast h.symm)
  | 0, _, _ :: _, _, _, _ => False
  | t + 1, r, k :: l, s, b, a => induced t (fun b a => r (consShift k b) (consShift k a)) l s b a

theorem consShift_mem_family {k : ℕ} {c : Fin t → ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) :
    consShift k c ∈ family n (t + 1) ↔ c ∈ family (n - (k + 1)) t := by
  rw [mem_family, mem_family, isAdmissible_consShift_iff]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    refine ⟨h1, fun i => ?_⟩
    have := h2 i.succ
    rw [consShift_succ] at this
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨hk, h1⟩, fun i => ?_⟩
    have h3 := h2 ⟨0, ht⟩
    cases i using Fin.cases with
    | zero => rw [consShift_zero]; omega
    | succ i =>
      have := h2 i
      rw [consShift_succ]
      omega

theorem consShift_injective (k : ℕ) : Function.Injective (consShift (t := t) k) := fun c d h => by
  rw [← shiftTail_consShift k c, h, shiftTail_consShift]

theorem isTotalOrderFamily_induced {r : (Fin t → ℕ) → (Fin t → ℕ) → Prop}
    (hr : IsLinearExtension (family n t) r) : IsTotalOrderFamily n t (induced t r) := by
  intro l
  induction l generalizing t n with
  | nil =>
    intro s _ _ h
    obtain rfl : s = t := h
    have h1 : ∀ a b : Fin s → ℕ, induced s r [] s b a ↔ r b a := fun a b => by
      rw [induced]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩
    rw [List.map_nil, List.sum_nil, Nat.sub_zero]
    exact
      { irrefl := fun a ha h => hr.irrefl a ha ((h1 _ _).1 h)
        trans := fun a ha b hb c hc h h' => (h1 _ _).2
          (hr.trans a ha b hb c hc ((h1 _ _).1 h) ((h1 _ _).1 h'))
        total := fun a ha b hb hab => (hr.total a ha b hb hab).imp (h1 _ _).2 (h1 _ _).2
        of_lt := fun a ha b hb hab => (h1 _ _).2 (hr.of_lt a ha b hb hab) }
  | cons k l ih =>
    intro s hl hs h
    rw [List.length_cons] at h
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨s + l.length, by omega⟩
    have hk := hl k List.mem_cons_self
    have hm := fun c => consShift_mem_family (n := n) (c := c) (show 1 ≤ t by omega) hk
    have h2 := ih (n := n - (k + 1)) (r := fun b a => r (consShift k b) (consShift k a))
      { irrefl := fun a ha => hr.irrefl _ ((hm a).2 ha)
        trans := fun a ha b hb c hc => hr.trans _ ((hm a).2 ha) _ ((hm b).2 hb) _ ((hm c).2 hc)
        total := fun a ha b hb hab => hr.total _ ((hm a).2 ha) _ ((hm b).2 hb) fun e =>
          hab (consShift_injective k e)
        of_lt := fun a ha b hb hab => hr.of_lt _ ((hm a).2 ha) _ ((hm b).2 hb)
          (lt_of_le_of_ne (consShift_le_iff.2 hab.le) fun e => hab.ne (consShift_injective k e)) }
      s (fun k' hk' => hl k' (List.mem_cons_of_mem _ hk')) hs (by omega)
    rw [List.map_cons, List.sum_cons, ← Nat.sub_sub]
    exact h2

/-! ### The order -/

/-- **Definition 4.7. The order `<_B`** of the facets of `B = B(I) ∖ B(J)`. The relation
`ballLT t tot I b a` means that `G <_B F` for the sets `G` and `F` with the tuples `b` and `a`. The
order depends only on `I` and the total orders. The four cases are the Conditions 1–4; in
Condition 4, `F'` and `G'` are compared in the order of the relative squeezed ball `B'`. -/
def ballLT : ∀ t : ℕ, (List ℕ → ∀ s : ℕ, (Fin s → ℕ) → (Fin s → ℕ) → Prop) →
    Finset (Fin t → ℕ) → (Fin t → ℕ) → (Fin t → ℕ) → Prop
  | 0, _, _, _, _ => False
  | t + 1, tot, I, b, a =>
    (b ∉ ideal (sub I) ∧ a ∈ ideal (sub I)) ∨
    (b ∈ ideal (sub I) ∧ a ∈ ideal (sub I) ∧ tot [] (t + 1) a b) ∨
    (b ∉ ideal (sub I) ∧ a ∉ ideal (sub I) ∧ b 0 < a 0) ∨
    (b ∉ ideal (sub I) ∧ a ∉ ideal (sub I) ∧ b 0 = a 0 ∧
      ballLT t (fun l => tot (a 0 :: l)) (next (a 0) I) (shiftTail b) (shiftTail a))

variable {tot : List ℕ → ∀ s : ℕ, (Fin s → ℕ) → (Fin s → ℕ) → Prop} {I J : Finset (Fin t → ℕ)}
  {a b : Fin t → ℕ}

/-- The order of Definition 4.7 is the order `TopComb.Squeezed.ballLT` for the initial set. -/
theorem ballLT_iff : ballLT t tot I b a ↔ Squeezed.ballLT t tot (ideal I) b a := by
  induction t generalizing tot with
  | zero => exact Iff.rfl
  | succ t ih => rw [ballLT, Squeezed.ballLT, ih, ideal_sub, ideal_next]

theorem isCompatible_of_isTotalOrderFamily (h : IsTotalOrderFamily n t tot)
    {D : Finset (Fin t → ℕ)} (hD : IsInitialSet D) (hDn : D ⊆ family n t) :
    IsCompatible t tot D := by
  induction t generalizing tot n with
  | zero => trivial
  | succ t ih =>
    have h1 := h [] (t + 1) (by simp) (by omega) rfl
    rw [List.map_nil, List.sum_nil, Nat.sub_zero] at h1
    refine ⟨h1.mono ((lowered_subset D).trans hDn), fun k => ?_⟩
    have hs : ∀ a ∈ D, IsSpaced a := fun a ha => (hD.isAdmissible a ha).isSpaced
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · trivial
    by_cases hk : 1 ≤ k
    · refine ih (n := n - (k + 1)) (fun l s hl hs' hlen => ?_) (hD.slice k) fun c hc =>
        (consShift_mem_family ht hk).1 (hDn ((mem_slice_iff hs).1 hc))
      have h2 := h (k :: l) s (fun k' hk' => (List.mem_cons.1 hk').elim (fun e => e ▸ hk) (hl k'))
        hs' (by rw [List.length_cons]; omega)
      rwa [List.map_cons, List.sum_cons, ← Nat.sub_sub] at h2
    · have h3 : slice D k = ∅ := eq_empty_of_forall_notMem fun c hc =>
        hk (isAdmissible_consShift_iff.1 (hD.isAdmissible _ ((mem_slice_iff hs).1 hc))).1
      rw [h3]
      clear * -
      induction t generalizing k tot with
      | zero => trivial
      | succ t ih =>
        refine ⟨⟨fun a ha => absurd ha (notMem_empty a), fun a ha => absurd ha (notMem_empty a),
          fun a ha => absurd ha (notMem_empty a), fun a ha => absurd ha (notMem_empty a)⟩,
          fun k' => ?_⟩
        exact ih (tot := fun l => tot (k :: l)) k'

/-- **The order `<_B` is a strict total order of the facets** of the relative squeezed ball
`B(I) ∖ B(J)`. -/
theorem isStrictTotalOrder_ballLT (hI : I ⊆ family n t) (h : IsTotalOrderFamily n t tot)
    (J : Finset (Fin t → ℕ)) :
    IsStrictTotalOrder (ideal I \ ideal J : Finset _) fun b a => ballLT t tot I b.1 a.1 := by
  simp only [ballLT_iff]
  exact Squeezed.isStrictTotalOrder_ballLT (isInitialSet_ideal I)
    (isCompatible_of_isTotalOrderFamily h (isInitialSet_ideal I) (ideal_subset_family hI))
    sdiff_subset

/-- The facets of a relative squeezed ball have a list in the order `<_B`. -/
theorem exists_ball_list (hI : I ⊆ family n t) (h : IsTotalOrderFamily n t tot)
    (J : Finset (Fin t → ℕ)) : ∃ m, ∃ e : Fin m → Fin t → ℕ,
      IsIncreasingList (ideal I \ ideal J : Finset _) (ballLT t tot I) e :=
  exists_isIncreasingList (finite_toSet _) (isStrictTotalOrder_ballLT hI h J)

/-- **Remark 4.8.** For `t = 1`, the order `<_B` is the reverse order: `G <_B F` if and only if
`min G > min F`. -/
theorem remark_4_8 {I : Finset (Fin 1 → ℕ)} (hI : I ⊆ family n 1) (h : IsTotalOrderFamily n 1 tot)
    {a b : Fin 1 → ℕ} (ha : a ∈ ideal I) (hb : b ∈ ideal I) :
    ballLT 1 tot I b a ↔ a 0 < b 0 := by
  have hle : ∀ c d : Fin 1 → ℕ, c ≤ d ↔ c 0 ≤ d 0 := fun c d =>
    ⟨fun h => h 0, fun h i => by rwa [Subsingleton.elim i 0]⟩
  have hlt : ∀ c d : Fin 1 → ℕ, c < d ↔ c 0 < d 0 := fun c d => by
    rw [lt_iff_le_not_ge, hle, hle]
    omega
  have hne : I.Nonempty := let ⟨_, x, hx, _⟩ := mem_ideal.1 ha; ⟨x, hx⟩
  obtain ⟨x, hx, hmax⟩ := I.exists_max_image (fun x => x 0) hne
  have hmem : ∀ c ∈ ideal I, c 0 ≤ x 0 ∧ (c ∈ ideal (sub I) ↔ c 0 < x 0) := by
    intro c hc
    obtain ⟨hadm, d, hd, h1⟩ := mem_ideal.1 hc
    refine ⟨(h1 0).trans (hmax d hd), ?_⟩
    rw [ideal_sub, (isInitialSet_ideal I).mem_lowered_iff hadm, raiseFrom_zero]
    constructor
    · intro h2
      obtain ⟨-, d', hd', h3⟩ := mem_ideal.1 h2
      exact (h3 0).trans (hmax d' hd')
    · intro h2
      exact mem_ideal.2 ⟨raiseFrom_zero c ▸ hadm.raiseFrom 0, x, hx, (hle _ _).2 h2⟩
  obtain ⟨ha1, ha2⟩ := hmem a ha
  obtain ⟨hb1, hb2⟩ := hmem b hb
  have htot := h [] 1 (by simp) le_rfl rfl
  rw [List.map_nil, List.sum_nil, Nat.sub_zero] at htot
  have haf := ideal_subset_family hI ha
  have hbf := ideal_subset_family hI hb
  have h3 : tot [] 1 a b ↔ a 0 < b 0 := by
    refine ⟨fun h4 => ?_, fun h4 => htot.of_lt a haf b hbf ((hlt _ _).2 h4)⟩
    by_contra h5
    rcases (not_lt.1 h5).lt_or_eq with h6 | h6
    · exact htot.asymm haf hbf h4 (htot.of_lt b hbf a haf ((hlt _ _).2 h6))
    · obtain rfl : b = a := funext fun i => by rwa [Subsingleton.elim i 0]
      exact htot.irrefl _ haf h4
  rw [ballLT, h3, ha2, hb2, ballLT]
  simp only [and_false, or_false]
  omega

end SqueezedShellings
