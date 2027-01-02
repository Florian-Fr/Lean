import SphericalRips.RipsS2HomTable
import SphericalRips.RipsSmallHom

/-!
# The homotopy type of `VR(S²; r)` changes exactly at `r₃ < r₅ < r₇ < r₉` (`thm:main-s2`)

Manuscript, Theorem `thm:main-s2` and its proof: in the range `0 < r < r₉ + η₉` the homotopy type
of `VR(S²; r)` changes exactly at `r₃ < r₅ < r₇ < r₉`, and each of these scales belongs to the
interval on its left. Here:

* `plateau r ∈ {0, …, 4}` is the index of the interval `(0, r₃]`, `(r₃, r₅]`, `(r₅, r₇]`,
  `(r₇, r₉]`, `(r₉, ∞)` containing `r`;
* the five types `S²`, `S² ∗ Q₃`, `S² ∗ Y₃`, `S² ∗ Y^{(7)}`, `S² ∗ Y^{(9)}` are told apart by the
  vanishing of `H₂`, `H₄`, `H₁₀`, `H₁₂` (`isZero_iff_plateau`): `H₂ ≠ 0` only for `S²`
  (`0 < r ≤ r₃`, `Small.sphereTypeUpTo_r3`), `H₄ ≅ ℤ/3` only for `S² ∗ Q₃`, `H₁₀ ≅ ℤ` exactly on
  `(r₇, r₉ + η₉)`, `H₁₂ ≅ ℤ` exactly on `(r₉, r₉ + η₉)`;
* within each interval the inclusions are homotopy equivalences (`thm:s2types` and, on
  `(0, r₃]`, `Small.vrIncl_homotopyEquiv_of_le_zeta`).

`thm_main_s2_changes`: for `0 < r ≤ s < r₉ + η₉`, `VR(S²; r) ≃ VR(S²; s)` if and only if no
`r_p`, `p ∈ {3, 5, 7, 9}`, satisfies `r ≤ r_p < s`, and then the inclusion is a homotopy
equivalence. It uses the identification with the marked-apex models (`S2WIdent`) and the relative
groups of the stack bundle in degrees `≥ 5` (`StackRelHigh`).
`not_homotopyEquiv_of_le_r5` needs no input: the types on `(0, r₃]` and on `(r₃, r₅]` differ from
each other and from every later one.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Topology Set TauCeti Real
open TopComb TopComb.Rips TopComb.Rips.Plateau AbstractSimplicialComplex TopComb.CriticalSphere
open SphericalRips.Attach SphericalRips.Conn SphericalRips.Marked SphericalRips.Law

namespace SphericalRips.S2Hom

/-- The index of the interval `(0, r₃]`, `(r₃, r₅]`, `(r₅, r₇]`, `(r₇, r₉]`, `(r₉, ∞)` containing
`r`. -/
def plateau (r : ℝ) : ℕ :=
  if r ≤ rP 3 then 0 else if r ≤ rP 5 then 1 else if r ≤ rP 7 then 2 else if r ≤ rP 9 then 3
  else 4

/-- The degrees `j ∈ {2, 4, 10, 12}` in which `Hⱼ(VR(S²; r))` is nonzero on the interval `a`. -/
def NZ (a j : ℕ) : Prop := (a = 0 ∧ j = 2) ∨ (a = 1 ∧ j = 4) ∨ (3 ≤ a ∧ j = 10) ∨ (a = 4 ∧ j = 12)

instance (a j : ℕ) : Decidable (NZ a j) := by unfold NZ; infer_instance

/-- Any two distinct intervals are told apart by one of the degrees `2, 4, 10, 12`. -/
theorem exists_separating (a b : ℕ) (ha : a < 5) (hb : b < 5) (hab : a ≠ b) :
    ∃ j ∈ ({2, 4, 10, 12} : Finset ℕ), ¬ (NZ a j ↔ NZ b j) := by
  interval_cases a <;> interval_cases b <;> first | exact absurd rfl hab | decide

theorem rP_chain : rP 3 < rP 5 ∧ rP 5 < rP 7 ∧ rP 7 < rP 9 :=
  ⟨rP_lt_rP (by norm_num) (by norm_num), rP_lt_rP (by norm_num) (by norm_num),
    rP_lt_rP (by norm_num) (by norm_num)⟩

theorem plateau_lt (r : ℝ) : plateau r < 5 := by
  unfold plateau; split_ifs <;> norm_num

/-- `r ≤ s` lie in the same interval if and only if no `r_p`, `p ∈ {3, 5, 7, 9}`, satisfies
`r ≤ r_p < s`. -/
theorem plateau_eq_iff {r s : ℝ} (hrs : r ≤ s) :
    plateau r = plateau s ↔ ∀ p ∈ ({3, 5, 7, 9} : Finset ℕ), ¬ (r ≤ rP p ∧ rP p < s) := by
  obtain ⟨h35, h57, h79⟩ := rP_chain
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, not_and,
    not_lt]
  unfold plateau
  constructor
  · intro h
    refine ⟨fun h3 => ?_, fun h5 => ?_, fun h7 => ?_, fun h9 => ?_⟩ <;>
    · by_contra hc
      split_ifs at h <;> first | omega | linarith
  · rintro ⟨h3, h5, h7, h9⟩
    split_ifs <;> first
      | rfl
      | (exfalso; linarith [h3 (by linarith)])
      | (exfalso; linarith [h5 (by linarith)])
      | (exfalso; linarith [h7 (by linarith)])
      | (exfalso; linarith [h9 (by linarith)])

/-! ### The invariants on each interval -/

theorem not_isZero_of_nonempty {A : ModuleCat.{0} ℤ} {G : Type*} [AddCommGroup G]
    [Nontrivial G] (e : Nonempty (A ≃+ G)) : ¬ IsZero A :=
  not_isZero_of_addEquiv (Classical.choice e)

section Plateaus

variable {X : Type} [TopologicalSpace X]

theorem isZero_iff_zero {r : ℝ} (hr : 0 < r) (hr3 : r ≤ rP 3) (j : ℕ)
    (hj : j ∈ ({2, 4, 10, 12} : Finset ℕ)) : IsZero (Hz (VRs r hr) j) ↔ ¬ NZ 0 j := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · obtain ⟨e⟩ := Small.hzVrIso_two hr hr3
    exact ⟨fun h => absurd h (not_isZero_of_addEquiv (addEquivOfIso e)), fun h => absurd
      (Or.inl ⟨rfl, rfl⟩) h⟩
  all_goals exact ⟨fun _ => by unfold NZ; omega, fun _ =>
    Small.isZero_hz_vr_two hr hr3 _ (by norm_num)⟩

theorem isZero_iff_one (hX : RowOne X) (j : ℕ) (hj : j ∈ ({2, 4, 10, 12} : Finset ℕ)) :
    IsZero (Hz X j) ↔ ¬ NZ 1 j := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · exact ⟨fun _ => by unfold NZ; omega, fun _ => hX.zero 2 (by norm_num) (by norm_num)
      (by norm_num)⟩
  · exact ⟨fun h => absurd h (not_isZero_of_nonempty hX.four), fun h => absurd
      (Or.inr (Or.inl ⟨rfl, rfl⟩)) h⟩
  all_goals exact ⟨fun _ => by unfold NZ; omega, fun _ => hX.zero _ (by norm_num) (by norm_num)
      (by norm_num)⟩

/-- On `(r₅, r₇]`: `H₂ = H₄ = 0` (`S² ∗ Y` with `H₁(Y) = 0`) and `H₁₀ = H₁₂ = 0`
(`H₇(Y₃) = H₉(Y₃) = 0`). -/
theorem isZero_iff_two (hW : S2WIdent)
    (e : ContinuousMap.HomotopyEquiv X (QuotientJoin (Examples.Sphere 2) Y5)) (j : ℕ)
    (hj : j ∈ ({2, 4, 10, 12} : Finset ℕ)) : IsZero (Hz X j) ↔ ¬ NZ 2 j := by
  obtain ⟨hz1, -, -, -, hz6⟩ := Y5_homology hW
  refine ⟨fun _ => by unfold NZ; omega, fun _ => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · exact (join_shift e).1 2 (by norm_num) (by norm_num)
  · exact isZero_of_shift e 4 (by norm_num) fun _ => hz1
  · exact isZero_of_shift e 10 (by norm_num) fun _ => hz6 _ (by norm_num)
  · exact isZero_of_shift e 12 (by norm_num) fun _ => hz6 _ (by norm_num)

theorem isZero_iff_three (hX : RowThree X) (j : ℕ) (hj : j ∈ ({2, 4, 10, 12} : Finset ℕ)) :
    IsZero (Hz X j) ↔ ¬ NZ 3 j := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · exact ⟨fun _ => by unfold NZ; omega, fun _ => hX.zero 2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨fun _ => by unfold NZ; omega, fun _ => hX.zero 4 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨fun h => absurd h (not_isZero_of_nonempty hX.ten), fun h => absurd
      (Or.inr (Or.inr (Or.inl ⟨le_rfl, rfl⟩))) h⟩
  · exact ⟨fun _ => by unfold NZ; omega, fun _ => hX.zero 12 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)⟩

theorem isZero_iff_four (hX : RowFourHigh X)
    (e : ContinuousMap.HomotopyEquiv X (QuotientJoin (Examples.Sphere 2) Y9)) (j : ℕ)
    (hj : j ∈ ({2, 4, 10, 12} : Finset ℕ)) : IsZero (Hz X j) ↔ ¬ NZ 4 j := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · exact ⟨fun _ => by unfold NZ; omega, fun _ => (join_shift e).1 2 (by norm_num) (by norm_num)⟩
  · exact ⟨fun _ => by unfold NZ; omega, fun _ => isZero_of_shift e 4 (by norm_num)
      fun _ => isZero_Y9_one⟩
  · exact ⟨fun h => absurd h (not_isZero_of_nonempty hX.ten), fun h => absurd
      (Or.inr (Or.inr (Or.inl ⟨by norm_num, rfl⟩))) h⟩
  · exact ⟨fun h => absurd h (not_isZero_of_nonempty hX.twelve), fun h => absurd
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) h⟩

end Plateaus

/-! ### `thm:main-s2`: the changes of homotopy type -/

section Changes

variable {η : ℝ}
  (h1 : ∀ r (h0 : 0 < r), rP 3 < r → r ≤ rP 5 →
    Nonempty (ContinuousMap.HomotopyEquiv (VRs r h0) (QuotientJoin (Examples.Sphere 2) Q3)))
  (h2 : ∀ r (h0 : 0 < r), rP 5 < r → r ≤ rP 7 →
    Nonempty (ContinuousMap.HomotopyEquiv (VRs r h0) (QuotientJoin (Examples.Sphere 2) Y5)))
  (h3 : ∀ r (h0 : 0 < r), rP 7 < r → r ≤ rP 9 →
    Nonempty (ContinuousMap.HomotopyEquiv (VRs r h0) (QuotientJoin (Examples.Sphere 2) Y7)))
  (h4 : ∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η →
    Nonempty (ContinuousMap.HomotopyEquiv (VRs r h0) (QuotientJoin (Examples.Sphere 2) Y9)))

include h1 h2 h3 h4 in
/-- The invariants of `VR(S²; r)` on each interval: for `j ∈ {2, 4, 10, 12}`,
`Hⱼ(VR(S²; r)) = 0` unless `NZ (plateau r) j`. -/
theorem isZero_iff_plateau (hW : S2WIdent) (hR : StackRelHigh) (r : ℝ) (h0 : 0 < r)
    (hr : r < rP 9 + η) (j : ℕ) (hj : j ∈ ({2, 4, 10, 12} : Finset ℕ)) :
    IsZero (Hz (VRs r h0) j) ↔ ¬ NZ (plateau r) j := by
  unfold plateau
  split_ifs with c3 c5 c7 c9
  · exact isZero_iff_zero h0 c3 j hj
  · exact isZero_iff_one (row_one_of (h1 r h0 (not_le.1 c3) c5).some) j hj
  · exact isZero_iff_two hW (h2 r h0 (not_le.1 c5) c7).some j hj
  · exact isZero_iff_three (row_three_of hW (h3 r h0 (not_le.1 c7) c9).some) j hj
  · have e := (h4 r h0 (not_le.1 c9) hr).some
    exact isZero_iff_four (row_four_high_of hW hR e) e j hj

end Changes

/-- **Theorem `thm:main-s2`: the homotopy type of `VR(S²; r)` changes exactly at
`r₃ < r₅ < r₇ < r₉`**, each of which belongs to the interval on its left. There is `η₉ > 0` with
`r₉ + η₉ < 2π/3` and no stationary diameter in `(r₉, r₉ + η₉)` such that, for
`0 < r ≤ s < r₉ + η₉`, `VR(S²; r) ≃ VR(S²; s)` if and only if no `r_p`, `p ∈ {3, 5, 7, 9}`,
satisfies `r ≤ r_p < s`; in that case the inclusion `VR(S²; r) ⊆ VR(S²; s)` is a homotopy
equivalence. -/
theorem thm_main_s2_changes (hW : S2WIdent) (hR : StackRelHigh) :
    ∃ η₉ > 0, rP 9 + η₉ < 2 * π / 3 ∧
      (∀ D, rP 9 < D → D < rP 9 + η₉ → ¬ StationaryDiam 2 D) ∧
      (∀ r s (hr : 0 < r) (hs : 0 < s), r ≤ s → s < rP 9 + η₉ →
        (Nonempty (ContinuousMap.HomotopyEquiv (VRs r hr) (VRs s hs)) ↔
          ∀ p ∈ ({3, 5, 7, 9} : Finset ℕ), ¬ (r ≤ rP p ∧ rP p < s))) ∧
      (∀ r s, 0 < r → r ≤ s → s < rP 9 + η₉ →
        (∀ p ∈ ({3, 5, 7, 9} : Finset ℕ), ¬ (r ≤ rP p ∧ rP p < s)) → S2InclHE r s) := by
  obtain ⟨η, hη, hη2, hst, h1, h2, h3, h4, i1, i2, i3, i4⟩ := thm_s2types_models
  obtain ⟨h35, h57, h79⟩ := rP_chain
  have hincl : ∀ r s, 0 < r → r ≤ s → s < rP 9 + η → plateau r = plateau s →
      S2InclHE r s := by
    intro r s hr hrs hs hp
    unfold plateau at hp
    by_cases d3 : s ≤ rP 3
    · obtain ⟨e, he⟩ := Small.vrIncl_homotopyEquiv_of_le_zeta (n := 2) hr hrs
        (d3.trans_eq rP_three)
      exact ⟨hr, hrs, e, he⟩
    have c3 : rP 3 < r := by
      by_contra c; split_ifs at hp <;> first | omega | linarith
    by_cases d5 : s ≤ rP 5
    · exact i1 r s c3 hrs d5
    have c5 : rP 5 < r := by
      by_contra c; split_ifs at hp <;> first | omega | linarith
    by_cases d7 : s ≤ rP 7
    · exact i2 r s c5 hrs d7
    have c7 : rP 7 < r := by
      by_contra c; split_ifs at hp <;> first | omega | linarith
    by_cases d9 : s ≤ rP 9
    · exact i3 r s c7 hrs d9
    have c9 : rP 9 < r := by
      by_contra c; split_ifs at hp <;> first | omega | linarith
    exact i4 r s c9 hrs hs
  refine ⟨η, hη, hη2, hst, fun r s hr hs hrs hsη => ?_,
    fun r s hr hrs hs hp => hincl r s hr hrs hs ((plateau_eq_iff hrs).2 hp)⟩
  rw [← plateau_eq_iff hrs]
  constructor
  · rintro ⟨e⟩
    by_contra hne
    obtain ⟨j, hj, hjne⟩ := exists_separating _ _ (plateau_lt r) (plateau_lt s) hne
    apply hjne
    rw [← not_iff_not, ← isZero_iff_plateau h1 h2 h3 h4 hW hR r hr (by linarith) j hj,
      ← isZero_iff_plateau h1 h2 h3 h4 hW hR s hs hsη j hj]
    exact Iso.isZero_iff (hzIsoOfHomotopyEquiv e j)
  · intro hp
    obtain ⟨hr', hrs', e, -⟩ := hincl r s hr hrs hsη hp
    exact ⟨e⟩

/-- **No input needed: the type changes at `r₃` and at `r₅`.** The type on `(0, r₃]` (`S²`,
`H₂ ≅ ℤ`) and the type on `(r₃, r₅]` (`S² ∗ Q₃`, `H₄ ≅ ℤ/3`) differ from each other and from
every type on `(r₅, r₉ + η₉)` (where `H₂ = H₄ = 0`, since `H₁` of `Y₃`, `Y^{(7)}`, `Y^{(9)}`
vanishes). -/
theorem not_homotopyEquiv_of_le_r5 :
    ∃ η₉ > 0, ∀ r s (hr : 0 < r) (hs : 0 < s), r ≤ rP 5 → plateau r < plateau s →
      s < rP 9 + η₉ → IsEmpty (ContinuousMap.HomotopyEquiv (VRs r hr) (VRs s hs)) := by
  obtain ⟨η, hη, -, -, h1, h2, h3, h4, -⟩ := thm_s2types_models
  obtain ⟨h35, h57, h79⟩ := rP_chain
  -- `H₂ = H₄ = 0` on `(r₅, r₉ + η₉)`.
  have hlate : ∀ s (hs : 0 < s), rP 5 < s → s < rP 9 + η →
      IsZero (Hz (VRs s hs) 2) ∧ IsZero (Hz (VRs s hs) 4) := by
    intro s hs hs5 hsη
    rcases le_or_gt s (rP 7) with c7 | c7
    · have e := (h2 s hs hs5 c7).some
      exact ⟨(join_shift e).1 2 (by norm_num) (by norm_num),
        isZero_of_shift e 4 (by norm_num) fun _ => isZero_Y5_one⟩
    rcases le_or_gt s (rP 9) with c9 | c9
    · have e := (h3 s hs c7 c9).some
      exact ⟨(join_shift e).1 2 (by norm_num) (by norm_num),
        isZero_of_shift e 4 (by norm_num) fun _ => isZero_Y7_one⟩
    · have e := (h4 s hs c9 hsη).some
      exact ⟨(join_shift e).1 2 (by norm_num) (by norm_num),
        isZero_of_shift e 4 (by norm_num) fun _ => isZero_Y9_one⟩
  refine ⟨η, hη, fun r s hr hs hr5 hlt hsη => ⟨fun e => ?_⟩⟩
  have hiso (j : ℕ) := Iso.isZero_iff (hzIsoOfHomotopyEquiv e j)
  by_cases hr3 : r ≤ rP 3
  · -- `r` on `(0, r₃]`: `H₂(VR(S²; r)) ≅ ℤ`.
    obtain ⟨f⟩ := Small.hzVrIso_two hr hr3
    apply not_isZero_of_addEquiv (addEquivOfIso f)
    rw [hiso]
    by_cases hs5 : s ≤ rP 5
    · have hs3 : rP 3 < s := by
        by_contra h
        unfold plateau at hlt
        split_ifs at hlt <;> first | omega | linarith
      exact (row_one_of (h1 s hs hs3 hs5).some).zero 2 (by norm_num) (by norm_num) (by norm_num)
    · exact (hlate s hs (not_le.1 hs5) hsη).1
  · -- `r` on `(r₃, r₅]`: `H₄(VR(S²; r)) ≅ ℤ/3`.
    have hX := row_one_of (h1 r hr (not_le.1 hr3) hr5).some
    apply not_isZero_of_nonempty hX.four
    rw [hiso]
    have hs5 : rP 5 < s := by
      by_contra h
      unfold plateau at hlt
      split_ifs at hlt <;> first | omega | linarith
    exact (hlate s hs hs5 hsη).2

end SphericalRips.S2Hom
