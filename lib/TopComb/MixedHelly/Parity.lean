module

public import TopComb.MixedHelly.Inequalities
public import TopComb.MixedHelly.Cube
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Data.Int.Interval

/-! # The lattice Helly bound

Averkov and Weismantel, arXiv:1002.0948.
-/

@[expose] public section
noncomputable section
namespace TopComb.MixedHelly

open Finset AbstractConvexity

private theorem sharpen {I X : Type*} [Fintype I] [Fintype X] (v : I → X → ℝ)
    (hv : ∀ x, ∃ i, 0 < v i x) (hw : ∀ i, ∃ x, ∀ j, j ≠ i → v j x ≤ 0) :
    ∃ y : I → X, (∀ x, ∃ i, v i (y i) ≤ v i x) ∧ ∀ i j, i ≠ j → v i (y j) < v i (y i) := by
  classical
  let covers (S : Finset (I × X)) := (∀ x, ∃ i, (i,x) ∈ S) ∧
    (∀ i x, (i,x) ∈ S → 0 < v i x) ∧
    (∀ i x z, (i,x) ∈ S → v i x ≤ v i z → (i,z) ∈ S)
  let U := univ.filter fun p : I × X => 0 < v p.1 p.2
  have hu : covers U := by
    simp [covers,U]
    exact ⟨hv,fun _ _ _ hx hz => hx.trans_le hz⟩
  obtain ⟨S,hs,hm⟩ := (univ.filter covers).exists_min_image card
    ⟨U,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  obtain ⟨hc,hp,hu'⟩ := (mem_filter.mp hs).2
  have h (i : I) : ∃ y, (i,y) ∈ S ∧ (∀ z, (i,z) ∈ S → v i y ≤ v i z) ∧
      ∀ j, j ≠ i → (j,y) ∉ S := by
    obtain ⟨x,hx⟩ := hw i
    obtain ⟨j,hj⟩ := hc x
    have he : j = i := by
      by_contra hn
      exact (hx j hn).not_gt (hp j x hj)
    subst j
    obtain ⟨y,hy,hmin⟩ := (univ.filter fun z => (i,z) ∈ S).exists_min_image (v i)
      ⟨x,by simp [hj]⟩
    replace hy := (mem_filter.mp hy).2
    let T := S.filter fun p => p.1 ≠ i ∨ v i y < v i p.2
    have hlt : #T < #S := card_lt_card
      ((ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨(i,y),hy,by simp⟩)
    have hn : ¬∀ x, ∃ j, (j,x) ∈ T := by
      intro hc'
      apply hlt.not_ge
      apply hm T
      refine mem_filter.mpr ⟨mem_univ _,hc',fun j z hz => hp j z (mem_filter.mp hz).1,?_⟩
      intro j z w hz he
      obtain ⟨hz,hj⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨hu' j z w hz he,?_⟩
      by_cases e : j = i
      · subst j
        exact Or.inr (lt_of_lt_of_le (hj.resolve_left (not_not.mpr rfl)) he)
      exact Or.inl e
    push Not at hn
    obtain ⟨z,hz⟩ := hn
    obtain ⟨j,hj⟩ := hc z
    have h' (j : I) (hj : (j,z) ∈ S) : j = i ∧ v i z ≤ v i y := by
      have ht := hz j
      simpa [T,hj] using ht
    obtain ⟨he,hle⟩ := h' j hj
    have hz' : (i,z) ∈ S := he ▸ hj
    exact ⟨z,hz',fun w hw => hle.trans (hmin w (by simp [hw])),fun j he h => he (h' j h).1⟩
  choose y hy hmin hout using h
  refine ⟨y,fun x => ?_,fun i j he => ?_⟩
  · obtain ⟨i,hi⟩ := hc x
    exact ⟨i,hmin i x hi⟩
  · exact lt_of_not_ge (fun hg => hout j i he (hu' i (y i) (y j) (hy i) hg))

private theorem parity_bound {I : Type*} [Fintype I] {d : ℕ} (a : I → Cut (R d))
    (ha : ∀ z : Z d, ∃ i, (a i).2 < (a i).1 (lattice d z))
    (p : I → Z d) (hp : ∀ i j, j ≠ i → (a j).1 (lattice d (p i)) ≤ (a j).2) :
    Fintype.card I ≤ 2^d := by
  classical
  let b (k : Fin d) := ∑ i, |p i k|
  let G := Fintype.piFinset fun k => Icc (-b k) (b k)
  have hm (i) : p i ∈ G := by
    have hb (k) : |p i k| ≤ b k := single_le_sum (f := fun j => |p j k|)
      (fun j _ => abs_nonneg _) (mem_univ _)
    exact Fintype.mem_piFinset.mpr fun k => mem_Icc.mpr (abs_le.mp (hb k))
  let v (i) (x : G) := (a i).1 (lattice d x) - (a i).2
  obtain ⟨y,hy,hy'⟩ := sharpen v (fun z => (ha z).imp fun _ ht => sub_pos.mpr ht)
    (fun i => ⟨⟨p i,hm i⟩,fun j he => sub_nonpos.mpr (hp i j he)⟩)
  let color (i : I) : Labels d := fun k => decide ((y i).val k % 2 = 0)
  suffices Function.Injective color by simpa [Labels] using Fintype.card_le_of_injective _ this
  intro i j he
  by_contra h
  let z : Z d := fun k => ((y i).val k + (y j).val k) / 2
  have hz : z ∈ G := by
    refine Fintype.mem_piFinset.mpr fun k => mem_Icc.mpr ?_
    have h1 := mem_Icc.mp (Fintype.mem_piFinset.mp (y i).property k)
    have h2 := mem_Icc.mp (Fintype.mem_piFinset.mp (y j).property k)
    unfold z
    omega
  have hmid : lattice d z + lattice d z = lattice d (y i) + lattice d (y j) := by
    funext k
    have hh := congrFun he k
    simp [color] at hh
    have hh' : z k + z k = (y i).val k + (y j).val k := by unfold z; omega
    simp only [Pi.add_apply,lattice]
    exact_mod_cast hh'
  obtain ⟨k,hk⟩ := hy ⟨z,hz⟩
  have ht : v k ⟨z,hz⟩ + v k ⟨z,hz⟩ = v k (y i) + v k (y j) := by
    have e := congrArg (a k).1 hmid
    simp only [map_add] at e
    unfold v
    linarith
  by_cases hi : k = i
  · subst k
    linarith [hy' i j h]
  by_cases hj : k = j
  · subst k
    linarith [hy' j i hi]
  linarith [hy' k i hi,hy' k j hj]

/-- Doignon–Bell–Scarf, by sharpening a system in a finite box and coloring by parity. -/
theorem helly_lattice (d : ℕ) : helly (lattice d) ≤ (2^d : ℕ) := by
  rw [hellyNumber_le_iff,helly_iff_certificates]
  by_contra hn
  obtain ⟨F,hF,h,p,hp⟩ := minimal_bad hn
  have ha (z : Z d) : ∃ i : F, i.val.2 < i.val.1 (lattice d z) := by
    by_contra! hh
    exact h z fun a ha => hh ⟨a,ha⟩
  have h' := parity_bound (fun i : F => i.val) ha (fun i => p i.val)
    (fun i j he => hp _ i.property _ j.property (mt Subtype.ext he))
  simp only [Fintype.card_coe] at h'
  exact hF.not_ge h'

end TopComb.MixedHelly
