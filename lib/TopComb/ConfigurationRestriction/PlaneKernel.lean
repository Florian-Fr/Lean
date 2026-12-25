module

public import TopComb.ConfigurationRestriction.ConditionalInjectivity
public import TopComb.ConfigurationRestriction.SplitCocycles

/-!
# The kernel of the restriction to pairs of configurations in the plane

Let `K_{m+1}` be the kernel of the map from `H*(F(ℝ², 2^{m+1})/𝔖_{2^{m+1}}; 𝔽₂)` to
`H*(F(ℝ², 2^m)/𝔖_{2^m} × F(ℝ², 2^m)/𝔖_{2^m}; 𝔽₂)` given by placing two configurations in disjoint
discs. Then `dim K_{m+1} ≤ 1` (`finrank_ker_halfMap_le`), and the criterion of
`ConditionalInjectivity` gives Theorem 4.1 of the source for `d = 2`
(`pull_orbitSphereEpicycles_plane_injective`).

The cocycles of the complex of the cells are, modulo coboundaries, the linear combinations of the
sums `binarySum` over the arrangements of a multiset of powers of `2`. A cocycle for a class in the
kernel can be chosen to vanish on all words that are the concatenation of two words with the sum
`2^m`. A multiset of powers of `2` with the sum `2^{m+1}` has such an arrangement
(`exists_le_sum_eq`), except the multiset with the one element `2^{m+1}`. Hence the class is a
multiple of the class of the word with one letter, of degree `2^{m+1} - 1`.

See Section 4 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Module Topology
open TopComb.Examples TopComb.Height
open TopComb.Geometry (Vec Conf UnorderedEuclidean)
open TopComb.Postnikov (pull pull_comp)
open TopComb.ConfigurationCells

namespace TopComb.ConfigurationRestriction

/-! ### Multisets of powers of two -/

/-- A multiset of powers `2^x` with `x ≤ e` and with sum at least `2^e` contains a multiset with sum
`2^e`. -/
theorem exists_le_sum_eq (e : ℕ) (s : Multiset ℕ) (hs : ∀ x ∈ s, x ≤ e)
    (h : 2 ^ e ≤ (s.map (2 ^ ·)).sum) : ∃ t ≤ s, (t.map (2 ^ ·)).sum = 2 ^ e := by
  induction e generalizing s with
  | zero =>
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero (s := s) (by
      rintro rfl
      simp at h)
    exact ⟨{x}, Multiset.singleton_le.2 hx, by simp [Nat.le_zero.1 (hs x hx)]⟩
  | succ e ih =>
    by_cases he : e + 1 ∈ s
    · exact ⟨{e + 1}, Multiset.singleton_le.2 he, by simp⟩
    · have hs' (x) (hx : x ∈ s) : x ≤ e :=
        Nat.lt_succ_iff.1 ((hs x hx).lt_of_ne fun h ↦ he (h ▸ hx))
      rw [pow_succ] at h
      obtain ⟨t, ht, ht'⟩ := ih s hs' (by omega)
      obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.1 ht
      rw [Multiset.map_add, Multiset.sum_add, ht'] at h
      obtain ⟨v, hv, hv'⟩ := ih u (fun x hx ↦ hs' x (Multiset.mem_add.2 (.inr hx))) (by omega)
      exact ⟨t + v, add_le_add_right hv t, by
        rw [Multiset.map_add, Multiset.sum_add, ht', hv', pow_succ]
        omega⟩

/-- A multiset of powers of `2` with sum `2^{m+1}` that is not `{2^{m+1}}` contains a multiset with
sum `2^m`. -/
theorem exists_le_sum_eq_half {m : ℕ} {s : Multiset ℕ} (hs : (s.map (2 ^ ·)).sum = 2 ^ (m + 1))
    (h : s ≠ {m + 1}) : ∃ t ≤ s, (t.map (2 ^ ·)).sum = 2 ^ m := by
  refine exists_le_sum_eq m s (fun x hx ↦ ?_) (by rw [hs, pow_succ]; omega)
  obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [Multiset.map_cons, Multiset.sum_cons] at hs
  have h1 : x ≤ m + 1 := (Nat.pow_le_pow_iff_right Nat.one_lt_two).1 (by omega)
  refine Nat.lt_succ_iff.1 (h1.lt_of_ne ?_)
  rintro rfl
  -- the other summands have the sum zero
  refine h (congrArg (Multiset.cons (m + 1)) (Multiset.eq_zero_of_forall_notMem fun y hy ↦ ?_))
  have h2 := Multiset.single_le_sum (s := u.map (2 ^ ·)) (fun _ _ ↦ Nat.zero_le _) _
    (Multiset.mem_map_of_mem _ hy)
  have h3 := Nat.one_le_two_pow (n := y)
  omega

/-! ### Words that are concatenations -/

variable {N : ℕ}

/-- If the word of `l` is a concatenation of words whose first has the sum `c + 1`, then
`l c = 0`. -/
theorem eq_zero_of_columnWord_eq_append {l : Fin N → Fin 2} {c : Fin N} {w w' : List ℕ}
    (h : columnWord l = w ++ w') (hw : w.sum = c.1 + 1) : l c = 0 := by
  induction N generalizing w with
  | zero => exact c.elim0
  | succ N ih =>
    rcases eq_zero_or_eq_one (l 0) with h0 | h0
    · induction c using Fin.cases with
      | zero => exact h0
      | succ c =>
        cases w with
        | nil => simp at hw
        | cons x w =>
          rw [columnWord_of_zero h0, List.cons_append] at h
          obtain ⟨rfl, h1⟩ := List.cons_eq_cons.1 h
          rw [List.sum_cons, Fin.val_succ] at hw
          exact ih (l := Fin.tail l) h1 (by omega)
    · obtain ⟨x, u, hx, hu⟩ := exists_columnWord_eq_cons (Fin.tail l)
      rw [columnWord_of_one h0, hu, List.modifyHead_cons] at h
      cases w with
      | nil => simp at hw
      | cons y w =>
        rw [List.cons_append] at h
        obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h
        rw [List.sum_cons] at hw
        induction c using Fin.cases with
        | zero =>
          rw [Fin.val_zero] at hw
          omega
        | succ c =>
          rw [Fin.val_succ] at hw
          exact ih (l := Fin.tail l) (w := x :: w) hu (by rw [List.sum_cons]; omega)

/-- A multiset of powers of `2` that contains a multiset with the sum `c + 1` has an arrangement
with `l c = 0`. -/
theorem exists_exponents_eq_split {j : ℕ} (s : BinaryPartition (N + 1) j) {t : Multiset ℕ}
    (ht : t ≤ s.1) {c : Fin N} (hc : (t.map (2 ^ ·)).sum = c.1 + 1) :
    ∃ (l : CellIndex 2 N j) (h : IsBinary l.1), exponents l h = s ∧ l.1 c = 0 := by
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.1 ht
  induction t using Quotient.inductionOn with
  | h v =>
  induction u using Quotient.inductionOn with
  | h v' =>
    have hs : s.1 = ((v ++ v' : List ℕ) : Multiset ℕ) := hu
    obtain ⟨l, hl⟩ := exists_columnWord_eq (N := N) (w := (v ++ v').map (2 ^ ·))
      (fun k hk ↦ by obtain ⟨e, -, rfl⟩ := List.mem_map.1 hk; positivity)
      (by have := s.2.1; rwa [hs] at this)
    have h₁ : codim l = j := by
      have h₁ := codim_add_length l
      have h₂ := s.2.2
      rw [hs, Multiset.coe_card] at h₂
      rw [hl, List.length_map] at h₁
      omega
    refine ⟨⟨l, h₁⟩, fun k hk ↦ ?_, Subtype.ext ?_, ?_⟩
    · rw [hl] at hk
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hk
      rw [Nat.log_pow Nat.one_lt_two]
    · refine .trans (congrArg (fun w : List ℕ ↦ (w : Multiset ℕ)) ?_) hs.symm
      rw [hl, List.map_map]
      exact (List.map_congr_left fun e _ ↦ Nat.log_pow Nat.one_lt_two e).trans (List.map_id _)
    · exact eq_zero_of_columnWord_eq_append (hl.trans List.map_append) hc

/-! ### The classes in the kernel -/

/-- **The classes in the kernel in the plane.** Let `N + 1 = 2^{m+1}`. If `x` has positive degree
and `μ_s^* x = 0`, then the restriction of `x` to the charts of small codimension is the class of
`binarySum b`, where `b` vanishes on all multisets except `{2^{m+1}}`. -/
theorem exists_binarySum_of_pull_eq_zero {m i : ℕ} (h : 2 ^ m + 2 ^ m = N + 1)
    {x : H (UnorderedEuclidean 2 (N + 1)) (i + 1)}
    (hx : pull (splitMap 1 h) R (i + 1) x = 0) :
    ∃ b : BinaryPartition (N + 1) (i + 1) → F, (∀ s, s.1 ≠ {m + 1} → b s = 0) ∧
      cellClassMap 2 N i (binarySum N (i + 1) b) =
        pull (.subtypeVal (chartUnion (upTo 2 N (i + 1)))) R (i + 1) x := by
  have h0 := Nat.one_le_two_pow (n := m)
  let c : Fin N := ⟨2 ^ m - 1, by omega⟩
  have hc : c.1 + 1 = 2 ^ m := Nat.sub_add_cancel h0
  obtain ⟨z, hz, hz', hzx⟩ := exists_cocycle_of_pull_eq_zero h hc hx
  have h1 : z ∈ LinearMap.ker (coboundary 2 N (i + 1)) := hz'
  rw [ker_coboundary_eq_sup] at h1
  obtain ⟨_, ⟨b, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h1
  refine ⟨b, fun s hs ↦ ?_, ?_⟩
  · obtain ⟨t, ht, ht'⟩ := exists_le_sum_eq_half (m := m)
      (s.2.1.trans (by rw [pow_succ]; omega)) hs
    obtain ⟨l, hl, rfl, hlc⟩ := exists_exponents_eq_split s ht (ht'.trans hc.symm)
    have h2 := hz l (congrArg Fin.val hlc)
    rwa [Pi.add_apply, coboundary_eq_zero_of_isBinary w hl, add_zero,
      binarySum_of_isBinary b hl] at h2
  · rw [← hzx, map_add, cellClassMap_coboundary, add_zero]

/-- In positive degrees `≠ 2^{m+1} - 1` the kernel of `μ_s^*` is zero. -/
theorem eq_zero_of_pull_splitMap {m i : ℕ} (h : 2 ^ m + 2 ^ m = N + 1) (hi : i + 1 ≠ N)
    {x : H (UnorderedEuclidean 2 (N + 1)) (i + 1)}
    (hx : pull (splitMap 1 h) R (i + 1) x = 0) : x = 0 := by
  obtain ⟨b, hb, hbx⟩ := exists_binarySum_of_pull_eq_zero h hx
  have hb' : b = 0 := funext fun s ↦ hb s fun hs ↦ hi (by
    have := s.2.2
    rw [hs, Multiset.card_singleton] at this
    omega)
  refine pull_upTo_injective 2 N i ?_
  rw [← hbx, hb', map_zero, map_zero, map_zero]

/-- In positive degrees the kernel of `μ_s^*` has dimension at most one. -/
theorem finrank_ker_splitMap_le {m : ℕ} (h : 2 ^ m + 2 ^ m = N + 1) (i : ℕ) :
    finrank F (LinearMap.ker (pull (splitMap 1 h) R (i + 1)).hom) ≤ 1 := by
  classical
  let r := (pull (.subtypeVal (chartUnion (upTo 2 N (i + 1)))) R (i + 1)).hom
  let u := cellClassMap 2 N i (binarySum N (i + 1) fun s ↦ if s.1 = {m + 1} then 1 else 0)
  have h1 : (LinearMap.ker (pull (splitMap 1 h) R (i + 1)).hom).map r ≤ F ∙ u := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨b, hb, hbx⟩ := exists_binarySum_of_pull_eq_zero h hx
    change pull _ R (i + 1) x ∈ _
    rw [← hbx, Submodule.mem_span_singleton]
    by_cases hs : ∃ s : BinaryPartition (N + 1) (i + 1), s.1 = {m + 1}
    · obtain ⟨s₀, hs₀⟩ := hs
      refine ⟨b s₀, ?_⟩
      rw [← map_smul, ← map_smul]
      congr 2
      funext s
      by_cases hs : s.1 = {m + 1}
      · rw [Pi.smul_apply, ite_eq_left hs, smul_eq_mul, mul_one, Subtype.ext (hs.trans hs₀.symm)]
      · rw [Pi.smul_apply, ite_eq_right hs, smul_zero, hb s hs]
    · refine ⟨0, ?_⟩
      rw [zero_smul, show b = 0 from funext fun s ↦ hb s fun h ↦ hs ⟨s, h⟩, map_zero, map_zero]
  exact (Submodule.equivMapOfInjective r (pull_upTo_injective 2 N i) _).finrank_eq.trans_le
    ((Submodule.finrank_mono h1).trans ((finrank_span_le_card {u}).trans (by simp)))

/-! ### All degrees -/

/-- **The kernel of the restriction to pairs of configurations in the plane.** For `d = 2`
and `s = -e₀` the kernel of `μ_s^*` in the whole cohomology ring has dimension at most one. -/
theorem finrank_ker_halfMap_le (m : ℕ) :
    finrank F (LinearMap.ker (pullLinear (halfMap 1 m (leftPole 1)))) ≤ 1 := by
  have key {n : ℕ} (h : 2 ^ m + 2 ^ m = n) : finrank F (LinearMap.ker (pullLinear
      ((castMap 2 h).comp (spherePairAt 1 (2 ^ m) (2 ^ m) (leftPole 1))))) ≤ 1 := by
    have h0 := Nat.one_le_two_pow (n := m)
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 + 1 := ⟨n - 2, by omega⟩
    change finrank F (LinearMap.ker (pullLinear (splitMap 1 h))) ≤ 1
    have hle : LinearMap.ker (pullLinear (splitMap 1 h)) ≤
        (LinearMap.ker (pull (splitMap 1 h) R (i + 1)).hom).map (cls (i + 1)) := by
      intro x hx
      have hx' (j : ℕ) : pull (splitMap 1 h) R j (x j) = 0 := by
        rw [← pullRing_apply]
        exact congrArg (fun y : HRing _ ↦ y j) hx
      refine ⟨x (i + 1), hx' (i + 1), DFinsupp.ext fun j ↦ ?_⟩
      by_cases hj : j = i + 1
      · subst hj
        exact cls_apply_same _ _
      · refine (cls_apply_ne hj _).trans ?_
        cases j with
        | zero => exact (eq_zero_of_pull_splitMap_zero h (hx' 0)).symm
        | succ j => exact (eq_zero_of_pull_splitMap h hj (hx' (j + 1))).symm
    exact (Submodule.finrank_mono hle).trans
      ((Submodule.finrank_map_le _ _).trans (finrank_ker_splitMap_le h i))
  exact key _

/-- For `d = 2` the kernel has dimension one. It is generated by the class `w_{2^{m+1}-1}`, see
`pull_halfMap_sw`. -/
theorem finrank_ker_halfMap (m : ℕ) :
    finrank F (LinearMap.ker (pullLinear (halfMap 1 m (leftPole 1)))) = 1 :=
  (finrank_ker_halfMap_le m).antisymm
    ((Nat.choose_self (m + 1)).symm.trans_le (choose_le_finrank_ker le_rfl m (leftPole 1)))

/-! ### The theorem in the plane -/

/-- **Theorem 4.1 of arXiv:2004.12350 for `d = 2`.** For `0 < ε < 1/3` and all `m` the map
`ρ_m : Pe(ℝ², 2^m)/𝒮_m → F(ℝ², 2^m)/𝔖_{2^m}` given by the Ptolemaic epicycles induces an injective
map in mod-2 cohomology. -/
theorem pull_orbitSphereEpicycles_plane_injective {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 3)
    (m i : ℕ) : Function.Injective (pull (orbitSphereEpicycles 1 h0 h1 m) R i) :=
  pull_orbitSphereEpicycles_injective_of_finrank_le le_rfl h0 h1 (leftPole 1)
    (fun m ↦ by rw [Nat.choose_self]; exact finrank_ker_halfMap_le m) m i

end TopComb.ConfigurationRestriction
