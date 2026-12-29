module

public import TopComb.PlanarSierksma.Chords

/-! # The residual triangle at a vertex

Lemma 2 of arXiv:2604.18485. A separating line for the triangle
would leave at most one endpoint of each chord on the far side.
Discarding those two endpoints gives the contradiction to depth three.
-/

@[expose] public section
noncomputable section
namespace TopComb.PlanarSierksma

open Finset

variable {ι : Type*} [DecidableEq ι] {p : ι → ℂ} {z : ℂ} {A B : Finset ι}

private theorem near_end (f : StrongDual ℝ ℂ) (h : Chord p z A) :
    ∃ i j, i ≠ j ∧ A = {i,j} ∧ f (p i) ≤ f z := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h.1
  by_cases hi : f (p i) ≤ f z
  · exact ⟨i,j,hij,rfl,hi⟩
  refine ⟨j,i,hij.symm,pair_comm _ _,?_⟩
  have hm := h.2
  rw [block_pair] at hm
  obtain ⟨r,s,hr,hs,he,hz⟩ := hm
  have h' := congrArg f hz
  simp only [map_add,map_smul,smul_eq_mul] at h'
  by_contra! hj
  have ho : r*f z + s*f z = f z := by rw [← add_mul,he,one_mul]
  rcases hr.eq_or_lt with h₁|h₁
  · rw [← h₁,show s = 1 by linarith,zero_mul,zero_add,one_mul] at h'
    exact hj.ne h'.symm
  linarith [mul_lt_mul_of_pos_left (lt_of_not_ge hi) h₁,
    mul_le_mul_of_nonneg_left hj.le hs]

variable [Fintype ι]

private theorem remaining (hg : General p) (hz : z ∈ core p) (hx : z ∉ Set.range p)
    (hA : Chord p z A) (hB : Chord p z B) (hd : Disjoint A B) :
    z ∈ block p (A ∪ B)ᶜ := by
  by_contra hno
  obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((Set.toFinite _).image p |>.isClosed_convexHull ℝ) hno
  obtain ⟨i,j,hij,rfl,hi⟩ := near_end f hA
  obtain ⟨k,l,hkl,rfl,hk⟩ := near_end f hB
  have hjl : j ≠ l := by
    rintro rfl
    exact disjoint_left.mp hd (show j ∈ ({i,j} : Finset ι) by simp) (by simp)
  have hik : i ≠ k := by
    rintro rfl
    exact disjoint_left.mp hd (show i ∈ ({i,j} : Finset ι) by simp) (by simp)
  have hm : z ∈ block p {i,k} := by
    refine restrict_form (convex_convexHull _ _) f ?_
      (mem_core hz (s := {j,l}) (by simp [hjl]))
    rintro _ ⟨w,hw,rfl⟩
    by_cases hw' : w = i ∨ w = k
    · rcases hw' with rfl|rfl
      · exact ⟨hi,fun _ => mem_block (by simp)⟩
      · exact ⟨hk,fun _ => mem_block (by simp)⟩
    have hv := (hf (p w) (mem_block (by simp at hw hw' ⊢; tauto))).trans hu
    exact ⟨hv.le,fun h => (hv.ne h).elim⟩
  have he := same_chord hg hA (show Chord p z {i,k} from ⟨by simp [hik],hm⟩)
    (mem_block (i := i) (by simp)) (mem_block (by simp)) (fun h => hx ⟨_,h⟩)
  exact disjoint_left.mp hd (show k ∈ ({i,j} : Finset ι) by rw [he]; simp) (by simp)

/-- Lemma 2 of arXiv:2604.18485. A vertex outside the seven points
has a partition into two pairs and the remaining triple. The vertex
is the only point in all three hulls. -/
theorem vertex (hg : General p) (hi : (interior (core p)).Nonempty)
    (hz : z ∈ (core p).extremePoints ℝ) (hx : z ∉ Set.range p) :
    (fiber p z).Nonempty := by
  obtain ⟨A,B,hA,hB,hne⟩ := chords hg hi hz hx
  have hd := separate hg hA hB hx hne
  obtain ⟨P,hP,_⟩ := partition hd (show Disjoint A (A ∪ B)ᶜ by simp [disjoint_left]; grind)
    (by simp [disjoint_left]; grind) (by intro i; simp; tauto)
    hA.2 hB.2 (remaining hg hz.1 hx hA hB hd)
    (fun _ ha hb => Classical.byContradiction fun he => hne (same_chord hg hA hB ha hb he))
  exact ⟨P,hP⟩

end TopComb.PlanarSierksma
