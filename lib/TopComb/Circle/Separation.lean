module

public import TopComb.Circle.Transitions
public import TopComb.Rips.CircleSample
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

@[expose] public section

/-!
# Separating a small subset of the circle from its antipode by products of linear forms

Let `C` be a finite nonempty subset of the unit circle `S¹ ⊂ ℝ²` whose points are at pairwise
angle less than `2πl/(2l+1)`. Then an odd number, at most `2l − 1`, of linear forms on `ℝ²` have
a product that is positive on `C` (`TopComb.Circle.circle_clique_separation`); being of odd
degree, that product is negative on `−C`.

The proof sorts the lines through `C` on one half-turn, with signs recording whether the sample
or its antipode lies in `C` (`TopComb.Circle.exists_signed_samples`). Opposite signs at
successive samples force a gap of more than `π/(2l+1)`, so there are at most `2l − 1` sign
changes, an odd number since the first and last sample are antipodal
(`TopComb.Circle.CircleTransitions.card_changes_le`, in `Circle/Transitions.lean`). One line
through the midpoint of each gap gives the product
(`TopComb.Circle.CircleTransitions.exists_separator_of_samples`).

From the formalization of arXiv:2301.00246 (`papers/2301.00246`):
`GHSpheres/CircleSignedSupport.lean`, `GHSpheres/CircleTransitions.lean`,
`GHSpheres/CircleCutProduct.lean` and `GHSpheres/CircleLower.lean` (the separation step of its
Theorem 5.1, there in the namespace `GHSpheres`). It serves Lemma 2.1 of arXiv:2106.14677
(`TopComb.Circle.zero_notMem_convexHull_symTrigMoment`). The former copies in the namespace
`TopComb.Rips` (`Rips/Critical/CircleSignedSupport.lean`, `CircleCutProduct.lean`,
`CircleLower.lean`) are deprecated aliases of the theorems here.
-/

noncomputable section
open TopComb Real

namespace TopComb.Circle

open TopComb.Rips (circlePoint angle_circlePoint circlePoint_add_pi circlePoint_surjective)

section SignedSamples

open Set

/-- Every unoriented line in the circle is represented by a phase in the
half-open interval starting at any prescribed angle. -/
theorem exists_halfTurn_rep (u : ℝ) (x : Rips.S 1) :
    ∃ a ∈ Ico (0:ℝ) π, x = circlePoint (u+a) ∨ x = -circlePoint (u+a) := by
  obtain ⟨w, hw⟩ := circlePoint_surjective x
  have per : Function.Periodic circlePoint (2 * π) :=
    (show Function.Antiperiodic circlePoint π from circlePoint_add_pi).periodic_two_mul
  let h : 0 < 2 * π := by positivity
  let v := toIcoMod h u w
  obtain ⟨⟨hu,hv⟩,z,hz⟩ := (toIcoMod_eq_iff h).mp (rfl : toIcoMod h u w = v)
  have eqv : circlePoint v = x := by
    rw [hz, per.zsmul z v] at hw
    exact hw
  by_cases half : v < u+π
  · refine ⟨v-u, ⟨by linarith, by linarith⟩, Or.inl ?_⟩
    rw [show u + (v-u) = v by ring]
    exact eqv.symm
  · refine ⟨v-u-π, ⟨by linarith, by linarith⟩, Or.inr ?_⟩
    rw [← circlePoint_add_pi, show u + (v-u-π) + π = v by ring]
    exact eqv.symm

/-- Sorting the projected sample on one half-turn, with its initial point
repeated at the far end using the opposite sign. Distinct signs force a gap
of more than `π-r`. -/
theorem exists_signed_samples_of_radius {r : ℝ} (hr : r < π) (C : Finset (Rips.S 1))
    (hne : C.Nonempty) (hclose : ∀ x ∈ C, ∀ y ∈ C, Rips.θ x y < r) :
    ∃ u : ℝ, ∃ N : ℕ, ∃ t : Fin (N+1) → ℝ, ∃ b : Fin (N+1) → Bool,
      t 0 = 0 ∧ t (Fin.last N) = π ∧ b 0 = true ∧ b (Fin.last N) = false ∧ StrictMono t ∧
      (∀ i : Fin N, b i.castSucc ≠ b i.succ → π-r < t i.succ-t i.castSucc) ∧
      ∀ x ∈ C, ∃ i, x = if b i then circlePoint (u+t i) else -circlePoint (u+t i) := by
  classical
  obtain ⟨x₀,h₀⟩ := hne
  obtain ⟨u,hu⟩ := circlePoint_surjective x₀
  have base : circlePoint u ∈ C := hu ▸ h₀
  have disjoint (x : Rips.S 1) (hx : x ∈ C) : -x ∉ C := by
    intro hn
    have bad := hclose x hx (-x) hn
    rw [Rips.neg_right, Rips.self, sub_zero] at bad
    exact hr.not_ge bad.le
  choose a ha hx using exists_halfTurn_rep u
  let T := insert (0:ℝ) (insert π (C.image a))
  have zero_mem : (0:ℝ) ∈ T := Finset.mem_insert_self _ _
  have pi_mem : π ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have at_phase {s : ℝ} (hs : s ∈ T) :
      0 ≤ s ∧ s ≤ π ∧ (circlePoint (u+s) ∈ C ∨ -circlePoint (u+s) ∈ C) := by
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨le_rfl,pi_pos.le,Or.inl (by simpa using base)⟩
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨pi_pos.le,le_rfl,Or.inr (by simpa [circlePoint_add_pi] using base)⟩
    obtain ⟨x,mx,rfl⟩ := Finset.mem_image.mp hs
    refine ⟨(ha x).1, (ha x).2.le, ?_⟩
    rcases hx x with eq | eq
    · exact Or.inl (eq ▸ mx)
    · exact Or.inr (eq ▸ mx)
  let N := T.card - 1
  have size : T.card = N+1 := by
    have hpos := Finset.card_pos.mpr (show T.Nonempty from ⟨0,zero_mem⟩)
    dsimp [N]
    omega
  let t := T.orderEmbOfFin size
  have mem (i : Fin (N+1)) : t i ∈ T := T.orderEmbOfFin_mem size i
  have hit {s : ℝ} (ms : s ∈ T) : ∃ i, t i = s :=
    ⟨(T.orderIsoOfFin size).symm ⟨s,ms⟩,
      congrArg Subtype.val ((T.orderIsoOfFin size).apply_symm_apply ⟨s,ms⟩)⟩
  have t0 : t 0 = 0 := by
    obtain ⟨i,hi⟩ := hit zero_mem
    exact (t.monotone (Fin.zero_le i) |>.trans_eq hi).antisymm (at_phase (mem 0)).1
  have tπ : t (Fin.last N) = π := by
    obtain ⟨i,hi⟩ := hit pi_mem
    exact (at_phase (mem _)).2.1.antisymm (hi ▸ t.monotone (Fin.le_last i))
  let b (i : Fin (N+1)) := decide (circlePoint (u+t i) ∈ C)
  have sample (i : Fin (N+1)) :
      (if b i then circlePoint (u+t i) else -circlePoint (u+t i)) ∈ C := by
    by_cases hp : circlePoint (u+t i) ∈ C
    · simp [b,hp]
    · simpa [b,hp] using (at_phase (mem i)).2.2.resolve_left hp
  refine ⟨u,N,t,b,t0,tπ,by simpa [b,t0] using base,?_,t.strictMono,?_,?_⟩
  · simpa [b,tπ,circlePoint_add_pi] using disjoint _ base
  · intro i flip
    have hi : t i.castSucc ≤ t i.succ := t.monotone (Fin.castSucc_le_succ i)
    have hlen : t i.succ - t i.castSucc ≤ π := by
      linarith [(at_phase (mem i.succ)).2.1,(at_phase (mem i.castSucc)).1]
    have e : Rips.θ (circlePoint (u+t i.castSucc)) (circlePoint (u+t i.succ)) =
        t i.succ - t i.castSucc := by
      rw [angle_circlePoint (by linarith) (by linarith)]
      ring
    have close := hclose _ (sample i.castSucc) _ (sample i.succ)
    cases h1 : b i.castSucc <;> cases h2 : b i.succ
    · exact (flip (h1.trans h2.symm)).elim
    · simp [h1,h2,Rips.neg_left,e] at close
      linarith
    · simp [h1,h2,Rips.neg_right,e] at close
      linarith
    · exact (flip (h1.trans h2.symm)).elim
  · intro x mx
    obtain ⟨i,ei⟩ := hit (s := a x) (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem a mx)))
    refine ⟨i,?_⟩
    rcases hx x with eq | eq
    · have hp : circlePoint (u+a x) ∈ C := eq ▸ mx
      simpa [b,ei,hp] using eq
    · have hp : circlePoint (u+a x) ∉ C := by
        intro h
        exact disjoint _ h (eq ▸ mx)
      simpa [b,ei,hp] using eq

/-- The angular radius from the circle critical-scale formula gives the explicit
gap `π/(2l+1)` at each sign change. -/
theorem exists_signed_samples {l : ℕ} (hl : 0 < l) (C : Finset (Rips.S 1))
    (hne : C.Nonempty) (hclose : ∀ x ∈ C, ∀ y ∈ C, Rips.θ x y < 2*π*l/(2*(l:ℝ)+1)) :
    ∃ u : ℝ, ∃ N : ℕ, ∃ t : Fin (N+1) → ℝ, ∃ b : Fin (N+1) → Bool,
      t 0 = 0 ∧ t (Fin.last N) = π ∧ b 0 = true ∧ b (Fin.last N) = false ∧ StrictMono t ∧
      (∀ i : Fin N, b i.castSucc ≠ b i.succ → π/(2*(l:ℝ)+1) < t i.succ-t i.castSucc) ∧
      ∀ x ∈ C, ∃ i, x = if b i then circlePoint (u+t i) else -circlePoint (u+t i) := by
  have den : 0 < 2 * (l:ℝ) + 1 := by
    have h : 0 < (l:ℝ) := by exact_mod_cast hl
    linarith
  have hr : 2*π*l/(2*(l:ℝ)+1) < π := (div_lt_iff₀ den).mpr (by linarith only [pi_pos])
  have gap : π - 2*π*l/(2*(l:ℝ)+1) = π/(2*(l:ℝ)+1) := by
    field_simp
    ring
  simpa only [gap] using exists_signed_samples_of_radius hr C hne hclose

end SignedSamples

namespace CircleTransitions

open Finset

open TopComb.Examples

private def cutForm (a : ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
  sin a • EuclideanSpace.projₗ 0 - cos a • EuclideanSpace.projₗ 1

private lemma cutForm_apply (a t : ℝ) : cutForm a (circlePoint t).val = sin (a-t) := by
  simp [cutForm,circlePoint,sin_sub]

/-- Put one line through each gap separating opposite signs, with the cut at
the midpoint of the gap. At a given sample the sign of the resulting product
depends precisely on how many such lines the half-circle has already crossed. -/
theorem exists_separator_of_samples {N l : ℕ} (u : ℝ) (t : Fin (N+1) → ℝ)
    (b : Fin (N+1) → Bool) (first : t 0=0) (last : t (Fin.last N)=π)
    (h₀ : b 0=true) (h₁ : b (Fin.last N)=false) (ht : StrictMono t)
    (gap : ∀ i : Fin N, b i.castSucc ≠ b i.succ → π/(2*(l:ℝ)+1) < t i.succ-t i.castSucc) :
    ∃ L : List (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ),
      Odd L.length ∧ L.length ≤ 2*l-1 ∧ ∀ i,
        0 < (L.map fun f => f (if b i then (circlePoint (u+t i)).val
          else -(circlePoint (u+t i)).val)).prod := by
  classical
  let midpoint (j : Fin N) := (t j.castSucc+t j.succ)/2
  let form (j : Fin N) := cutForm (u+midpoint j)
  let magnitude (i : Fin (N+1)) := ∏ j ∈ changes b, |sin (midpoint j-t i)|
  have range (i : Fin (N+1)) : 0 ≤ t i ∧ t i ≤ π :=
    ⟨first ▸ ht.monotone (Fin.zero_le i),last ▸ ht.monotone (Fin.le_last i)⟩
  have cut (j : Fin N) : t j.castSucc < midpoint j ∧ midpoint j < t j.succ := by
    have lt := ht j.castSucc_lt_succ
    dsimp [midpoint]; constructor <;> linarith
  have right {i : Fin (N+1)} {j : Fin N} (hj : j.val < i.val) : sin (midpoint j-t i) < 0 := by
    have le := ht.monotone (show j.succ ≤ i from Fin.le_def.mpr (by change j.val+1 ≤ i.val; omega))
    apply sin_neg_of_neg_of_neg_pi_lt <;>
      linarith [(cut j).1,(cut j).2,(range j.castSucc).1,(range i).2]
  have left {i : Fin (N+1)} {j : Fin N} (hj : i.val ≤ j.val) : 0 < sin (midpoint j-t i) := by
    have le := ht.monotone (show i ≤ j.castSucc from Fin.le_def.mpr hj)
    apply sin_pos_of_pos_of_lt_pi <;> linarith [(cut j).1,(cut j).2,(range j.succ).2,(range i).1]
  have positive (i : Fin (N+1)) : 0 < magnitude i := by
    apply prod_pos
    intro j _
    apply abs_pos.mpr
    rcases lt_or_ge j.val i.val with h | h
    · exact (right h).ne
    · exact (left h).ne'
  have signs (i : Fin (N+1)) :
      (∏ j ∈ changes b, form j (circlePoint (u+t i)).val) =
        (if b i then (1:ℝ) else -1)*magnitude i := by
    calc
      _ = ∏ j ∈ changes b, (if j.val < i.val then (-1:ℝ) else 1) * |sin (midpoint j-t i)| := by
        apply prod_congr rfl
        intro j _
        rw [show form j (circlePoint (u+t i)).val = sin (midpoint j-t i) by
          rw [show form j = cutForm (u+midpoint j) from rfl,cutForm_apply]; congr 1; ring]
        split_ifs with h
        · simp [abs_of_neg (right h)]
        · simp [abs_of_pos (left (le_of_not_gt h))]
      _ = (-1:ℝ)^(preceding b i).card * magnitude i := by
        rw [prod_mul_distrib]
        simp [prod_ite,preceding,magnitude]
      _ = _ := by rw [signed_prefix b h₀]
  have odd := odd_card_changes b h₀ h₁
  refine ⟨(changes b).toList.map form,by simpa using odd,
    by simpa using card_changes_le pi_pos t b first last h₀ h₁ ht gap,?_⟩
  intro i
  simp only [List.map_map,Finset.prod_map_toList,Function.comp_apply]
  cases hb : b i
  · simp only [Bool.false_eq_true,ite_false,map_neg,Finset.prod_neg]
    rw [odd.neg_one_pow,signs,hb]
    simpa using positive i
  · simp only [ite_true,signs,hb,one_mul,positive i]

end CircleTransitions

/-- A finite subset of the circle with pairwise angles less than `2πl/(2l+1)` is strictly
separated from its antipode by an odd product of at most `2l − 1` linear forms (the separation
step of Theorem 5.1 of arXiv:2301.00246, used for Lemma 2.1 of arXiv:2106.14677). -/
theorem circle_clique_separation (l : ℕ) (hl : 0 < l) (C : Finset (Rips.S 1)) (hne : C.Nonempty)
    (hclose : ∀ x ∈ C, ∀ y ∈ C, Rips.θ x y < 2*π*l/(2*(l:ℝ)+1)) :
    ∃ L : List (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ), Odd L.length ∧ L.length ≤ 2*l-1 ∧
      ∀ x ∈ C, 0 < (L.map fun g => g x.val).prod := by
  obtain ⟨u,N,t,b,t₀,t₁,b₀,b₁,ht,gap,cover⟩ := exists_signed_samples hl C hne hclose
  obtain ⟨L,odd,size,pos⟩ := CircleTransitions.exists_separator_of_samples u t b t₀ t₁ b₀ b₁ ht gap
  refine ⟨L,odd,size,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := cover x hx
  cases hb : b i <;> simpa [hi,hb] using pos i

end TopComb.Circle
