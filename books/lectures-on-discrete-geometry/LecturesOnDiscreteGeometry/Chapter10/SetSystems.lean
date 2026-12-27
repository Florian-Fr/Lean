module

public import TopComb.AbstractConvexity.Halfspace
public import TopComb.Piercing.ManyNets

/-!
# Chapter 10: Epsilon nets and the shatter function lemma

J. Matoušek, *Lectures on Discrete Geometry*, Sections 10.2 and 10.3, pp. 237–246.

A finite set `A` is shattered by a system `F` of sets if for every subset `B` of `A` there is a
member `S` of `F` with `S ∩ A = B`. The Vapnik–Chervonenkis dimension of `F` is at most `d` if every
finite shattered set has at most `d` elements. -/

@[expose] public section

open Finset TopComb

namespace LecturesOnDiscreteGeometry

/-- The Vapnik–Chervonenkis dimension of the system `F` is at most `d` (p. 238): every finite set
that is shattered by `F` has at most `d` elements. -/
def HasVCDimLE {X : Type*} (F : Set (Set X)) (d : ℕ) : Prop :=
  ∀ A : Finset X, (∀ B ⊆ A, ∃ S ∈ F, S ∩ A = B) → #A ≤ d

/-- **Definition 10.2.1** (p. 237). Let `F` be a system of subsets of a finite set `X`. A set `N ⊆
X` is an `ε`-net for `F` if it meets all members with at least `ε |X|` elements. -/
theorem definition_10_2_1 {X : Type*} [Fintype X] [DecidableEq X] (F : Finset (Finset X)) (ε : ℝ)
    (N : Finset X) :
    Piercing.IsEpsNet F ε N ↔ ∀ S ∈ F, ε * Fintype.card X ≤ #S → N ∩ S ≠ ∅ := by
  refine forall₃_congr fun S _ _ => ?_
  rw [← nonempty_iff_ne_empty]
  exact exists_congr fun x => mem_inter.symm

/-- **Lemma 10.2.5** (p. 239), the shatter function lemma. Let `F` be a system of sets with the
Vapnik–Chervonenkis dimension at most `d`. For every set `Y` of `m` points the number of the
different sets `S ∩ Y`, `S ∈ F`, is at most `C(m, 0) + C(m, 1) + ⋯ + C(m, d)`. -/
theorem lemma_10_2_5 {X : Type*} {F : Set (Set X)} {d : ℕ} (hF : HasVCDimLE F d) (Y : Finset X) :
    {B : Set X | ∃ S ∈ F, B = S ∩ Y}.ncard ≤ ∑ i ∈ range (d + 1), (#Y).choose i := by
  classical
  let 𝒜 : Finset (Finset Y) := {B | ∃ S ∈ F, ∀ y : Y, y ∈ B ↔ (y : X) ∈ S}
  have h1 : 𝒜.vcDim ≤ d := by
    refine Finset.sup_le fun s hs => ?_
    rw [mem_shatterer] at hs
    rw [← card_map (Function.Embedding.subtype _)]
    refine hF _ fun B hB => ?_
    obtain ⟨u, hu, hsu⟩ := hs (t := s.filter fun y => (y : X) ∈ B) (filter_subset _ _)
    obtain ⟨S, hS, hSu⟩ := (mem_filter.1 hu).2
    refine ⟨S, hS, Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · obtain ⟨y, hy, rfl⟩ := mem_map.1 (mem_coe.1 hx.2)
      have : y ∈ s ∩ u := mem_inter.2 ⟨hy, (hSu y).2 hx.1⟩
      rw [hsu] at this
      exact (mem_filter.1 this).2
    · obtain ⟨y, hy, rfl⟩ := mem_map.1 (hB hx)
      have : y ∈ s ∩ u := by
        rw [hsu]
        exact mem_filter.2 ⟨hy, hx⟩
      exact ⟨(hSu y).1 (mem_inter.1 this).2, hB hx⟩
  have h2 : {B : Set X | ∃ S ∈ F, B = S ∩ Y} ⊆
      (𝒜.image fun B : Finset Y => ((↑) '' (B : Set Y) : Set X) : Finset (Set X)) := by
    rintro _ ⟨S, hS, rfl⟩
    refine mem_coe.2 (mem_image.2 ⟨({y | (y : X) ∈ S} : Finset Y), ?_, ?_⟩)
    · exact mem_filter.2 ⟨mem_univ _, S, hS, fun y => by simp⟩
    · ext x
      simp [and_comm]
  calc {B : Set X | ∃ S ∈ F, B = S ∩ Y}.ncard ≤ #𝒜 := by
        refine (Set.ncard_le_ncard h2 (finite_toSet _)).trans ?_
        rw [Set.ncard_coe_finset]
        exact card_image_le
    _ ≤ #𝒜.shatterer := card_le_card_shatterer 𝒜
    _ ≤ ∑ k ∈ Iic 𝒜.vcDim, (Fintype.card Y).choose k := card_shatterer_le_sum_vcDim
    _ ≤ ∑ k ∈ range (d + 1), (#Y).choose k := by
        rw [Fintype.card_coe]
        exact sum_le_sum_of_subset fun k hk => by
          simp only [mem_Iic, mem_range] at hk ⊢
          omega

/-- **The explicit bound** (p. 239): `C(m, 0) + C(m, 1) + ⋯ + C(m, d) ≤ (e m / d)^d` for
`1 ≤ d ≤ m`. The condition `d ≤ m` is needed: for `d = 4` and `m = 1` the left side is `2` and
the right side is less than `1`. -/
theorem page_239_estimate {d m : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) :
    ((∑ i ∈ range (d + 1), m.choose i : ℕ) : ℝ) ≤ (Real.exp 1 * m / d) ^ d := by
  rw [Nat.range_succ_eq_Iic]
  exact Piercing.sum_choose_le_exp_mul_div_pow hd hdm

/-- **Lemma 10.3.4** (p. 246). The dual system of a system `F` of subsets of `X` has a point for
every member of `F` and for every `x ∈ X` the set of the members that contain `x`. If `F` has the
Vapnik–Chervonenkis dimension at most `d`, then the dimension of the dual system is less than `2^(d
+ 1)`. -/
theorem lemma_10_3_4 {X : Type*} {F : Set (Set X)} {d : ℕ} (hF : HasVCDimLE F d) :
    HasVCDimLE (Set.range fun x => {S : F | x ∈ (S : Set X)}) (2 ^ (d + 1) - 1) := by
  classical
  have h1 : AbstractConvexity.VCDimLE F d := by
    intro T hT
    by_contra! h
    refine absurd (hF T fun B hB => ?_) (by omega)
    obtain ⟨S, hS, hS'⟩ := h B hB
    refine ⟨S, hS, Set.ext fun x => ⟨fun hx => (hS' x hx.2).1 hx.1, fun hx => ?_⟩⟩
    exact ⟨(hS' x (hB hx)).2 hx, hB hx⟩
  intro A hA
  by_contra! hlt
  obtain ⟨A', hA', hcard⟩ := exists_subset_card_eq hlt
  refine h1.dualVCDimLE ⟨fun i => ((A'.equivFinOfCardEq hcard).symm i : F), fun i => ?_,
    fun T => ?_⟩
  · exact ((A'.equivFinOfCardEq hcard).symm i : F).2
  · let e := A'.equivFinOfCardEq hcard
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hA (A'.attach.filter (fun S => e S ∈ T) |>.map
      (Function.Embedding.subtype _)) (by
        intro S hS
        obtain ⟨S, -, rfl⟩ := mem_map.1 hS
        exact hA' S.2)
    refine ⟨x, fun i => ?_⟩
    have h2 := Set.ext_iff.1 hx (e.symm i : F)
    have h3 : ((e.symm i : F)) ∈ A := hA' (e.symm i).2
    simpa [h3] using h2

end LecturesOnDiscreteGeometry
