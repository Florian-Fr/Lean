module

public import TopComb.PlanarSierksma.Witness

/-! # Supporting lines in the proof of arXiv:2604.18485

At a boundary point the only generators needed in a convex combination
are those on the supporting line. General position leaves at most two.
-/

@[expose] public section
noncomputable section
namespace TopComb.PlanarSierksma

open Finset

variable {ι : Type*} {p : ι → ℂ} {x a b z : ℂ}

/-- Restricting a convex hull to generators on a supporting line. -/
theorem restrict {f : ℂ → ℝ}
    (hf : ∀ a b (r s : ℝ), r+s = 1 → f (r • a + s • b) = r * f a + s * f b)
    {S T : Set ℂ} (ht : Convex ℝ T) (hs : ∀ u ∈ S, f u ≤ 0 ∧ (f u = 0 → u ∈ T))
    (hz : z ∈ convexHull ℝ S) (he : f z = 0) : z ∈ T := by
  let U := {u | f u ≤ 0 ∧ (f u = 0 → u ∈ T)}
  have hu : Convex ℝ U := by
    rintro a ⟨ha,ha'⟩ b ⟨hb,hb'⟩ r s hr hs' h
    have l := mul_nonpos_of_nonneg_of_nonpos hr ha
    have m := mul_nonpos_of_nonneg_of_nonpos hs' hb
    change _ ∧ _
    rw [hf a b _ _ h]
    refine ⟨add_nonpos l m, fun e => ?_⟩
    rcases hr.eq_or_lt with e₁|h₁
    · have e₂ : s = 1 := by linarith
      simpa [← e₁,e₂] using hb' (by simpa [← e₁,e₂] using e)
    rcases hs'.eq_or_lt with e₂|h₂
    · have e₁ : r = 1 := by linarith
      simpa [e₁,← e₂] using ha' (by simpa [e₁,← e₂] using e)
    exact ht (ha' ((mul_eq_zero.mp (by linarith : r*f a = 0)).resolve_left h₁.ne'))
      (hb' ((mul_eq_zero.mp (by linarith : s*f b = 0)).resolve_left h₂.ne')) hr hs' h
  exact (convexHull_min (show S ⊆ U from fun _ h => hs _ h) hu hz).2 he

theorem restrict_form {S T : Set ℂ} (ht : Convex ℝ T) (f : StrongDual ℝ ℂ)
    (hs : ∀ u ∈ S, f u ≤ f z ∧ (f u = f z → u ∈ T))
    (hz : z ∈ convexHull ℝ S) : z ∈ T := by
  refine restrict (f := fun u => f u - f z) ?_ ht ?_ hz (sub_self _)
  · intro a b r s h
    simp only [map_add,map_smul,smul_eq_mul]
    linear_combination (f z) * h
  · intro u hu
    simpa [sub_eq_zero] using hs u hu

theorem restrict_area {S T : Set ℂ} (ht : Convex ℝ T)
    (hs : ∀ u ∈ S, area a b u ≤ 0 ∧ (area a b u = 0 → u ∈ T))
    (hz : z ∈ convexHull ℝ S) (he : area a b z = 0) : z ∈ T := by
  refine restrict (f := area a b) ?_ ht hs hz he
  intro x y r s h
  rw [show r • x + s • y = x + s • (y - x) by rw [show r = 1-s by linarith]; module,
    area_line,show 1-s = r by linarith]

theorem area_of_form {f : StrongDual ℝ ℂ} (hf : f ≠ 0)
    (hb : f b = f a) (hx : f x = f a) : area a b x = 0 := by
  by_contra h
  apply hf
  ext y
  have eq (z : ℂ) : area a b x • z =
      area b x z • a + area x a z • b + area a b z • x := by
    apply Complex.ext <;> simp [area] <;> ring
  have eq' (z : ℂ) : f z = f a := by
    apply mul_left_cancel₀ h
    have hm := congrArg f (eq z)
    simp only [map_smul,map_add,smul_eq_mul,hb,hx] at hm
    rw [hm,← add_mul,← add_mul,add_area,rot a b x]
  exact (eq' y).trans ((eq' 0).symm.trans (map_zero f))

/-- Two indices whose segment contains the point. -/
def Chord (p : ι → ℂ) (z : ℂ) (A : Finset ι) := #A = 2 ∧ z ∈ block p A

theorem chord_of_support [Fintype ι] (hg : General p) {s : Finset ι}
    (h : (interior (keep p s)).Nonempty) (hz : z ∈ keep p s) (hb : z ∉ interior (keep p s))
    (hx : z ∉ Set.range p) :
    ∃ A, Chord p z A ∧ ∀ i ∈ A, i ∉ s := by
  classical
  obtain ⟨f,u,hf,h₁,h₂⟩ := geometric_hahn_banach_of_nonempty_interior
    (show Convex ℝ (keep p s) from convex_convexHull _ _) (convex_singleton z)
    (by simpa) h (Set.singleton_nonempty _)
  let A : Finset ι := {i | i ∉ s ∧ f (p i) = f z}
  have hA : z ∈ block p A := by
    refine restrict_form (convex_convexHull _ _) f ?_ hz
    rintro _ ⟨i,hi,rfl⟩
    refine ⟨le_trans (h₁ _ (kept hi)) (h₂ _ rfl), fun he => mem_block ?_⟩
    exact mem_filter.mpr ⟨mem_univ _,hi,he⟩
  refine ⟨A,⟨?_,hA⟩,fun _ hi => (mem_filter.mp hi).2.1⟩
  have he (i) (hi : i ∈ A) : f (p i) = f z := (mem_filter.mp hi).2.2
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := two_lt_card_iff.mp hlt
    exact hg.2 hij hik hjk (area_of_form hf ((he _ hj).trans (he _ hi).symm)
      ((he _ hk).trans (he _ hi).symm))
  · have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr (block_nonempty hA))
    by_contra! hlt
    obtain ⟨i,hi⟩ := card_eq_one.mp (by omega : #A = 1)
    rw [hi,block_one,Set.mem_singleton_iff] at hA
    exact hx ⟨_,hA.symm⟩

end TopComb.PlanarSierksma
