module

public import TopComb.PlanarSierksma.Support
import Mathlib.Analysis.Convex.Strict.Extreme

/-! # Intersecting chords of the depth polygon

In Lemma 2 of arXiv:2604.18485 a vertex outside the configuration
lies on two different chords. If there were only one, moving a
little towards either end would stay inside every defining hull.
-/

@[expose] public section
noncomputable section
namespace TopComb.PlanarSierksma

open Finset Filter Topology

variable {ι : Type*} [DecidableEq ι] {p : ι → ℂ} {x z : ℂ} {A B : Finset ι}

theorem block_pair (p : ι → ℂ) (i j : ι) :
    block p {i,j} = segment ℝ (p i) (p j) := by
  simp [block,convexHull_pair]

private theorem area_segment {a b : ℂ} (hx : x ∈ segment ℝ a b) : area a b x = 0 := by
  obtain ⟨r,s,_,_,h,rfl⟩ := hx
  rw [show r • a + s • b = a + s • (b - a) by rw [show r = 1-s by linarith]; module,
    area_line,area_self,area_self']
  ring

theorem line_on_pair (hg : General p) (hA : Chord p z A) (hx : x ∈ block p A)
    (he : x ≠ z) (j : ι) : area x z (p j) = 0 ↔ j ∈ A := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hA.1
  have hz := hA.2
  rw [block_pair] at hx hz
  have ha := line_through (hg.1.ne hab) (area_segment hx) (area_segment hz) (area_self _ _)
  have hb := line_through (hg.1.ne hab) (area_segment hx) (area_segment hz) (area_self' _ _)
  simp only [mem_insert,mem_singleton]
  constructor
  · intro h
    by_contra! h'
    exact hg.2 hab h'.1.symm h'.2.symm (line_through he ha hb h)
  rintro (rfl|rfl) <;> assumption

theorem same_chord (hg : General p) (hA : Chord p z A) (hB : Chord p z B)
    (ha : x ∈ block p A) (hb : x ∈ block p B) (he : x ≠ z) : A = B := by
  ext i
  rw [← line_on_pair hg hA ha he,← line_on_pair hg hB hb he]

theorem separate (hg : General p) (hA : Chord p z A) (hB : Chord p z B)
    (hx : z ∉ Set.range p) (hne : A ≠ B) : Disjoint A B :=
  disjoint_left.mpr fun _ hi hj => hne
    (same_chord hg hA hB (mem_block hi) (mem_block hj) (fun he => hx ⟨_,he⟩))

variable [Fintype ι]

private theorem active (hz : z ∈ (core p).extremePoints ℝ) (hA : Chord p z A)
    (hx : z ∉ Set.range p) :
    ∃ s : Finset ι, #s = 2 ∧ z ∉ interior (keep p s) ∧ ¬ Disjoint A s := by
  by_contra! hno
  obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp hA.1
  have hya : p a ≠ z := fun h => hx ⟨_,h⟩
  have hyb : p b ≠ z := fun h => hx ⟨_,h⟩
  have slide (i : ι) (hi : i ∈ ({a,b} : Finset ι)) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • (p i - z) ∈ core p := by
    simp only [core,Set.mem_iInter]
    refine (eventually_all_finset _).mpr ?_
    intro s hs
    have hs' := (mem_powersetCard.mp hs).2
    by_cases hint : z ∈ interior (keep p s)
    · have ht : Tendsto (fun t : ℝ => z + t • (p i - z)) (𝓝[>] 0) (𝓝 z) := by
        have h : Continuous (fun t : ℝ => z + t • (p i - z)) := by fun_prop
        simpa using ((h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      exact ht.eventually (mem_interior_iff_mem_nhds.mp hint)
    have hm : p i ∈ keep p s := kept (disjoint_left.mp (hno s hs' hint) hi)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [show z + t • (p i - z) = (1-t) • z + t • p i by module]
    exact convex_convexHull ℝ _ (mem_core hz.1 hs') hm
      (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
  obtain ⟨t,⟨ha,hb⟩,ht⟩ := ((slide a (by simp)).and (slide b (by simp))).and
    eventually_mem_nhdsWithin |>.exists
  have hp : 0 < t := ht
  have hm := hA.2
  rw [block_pair] at hm
  obtain ⟨r,s,hr,hs,he,he'⟩ := mem_openSegment_of_ne_left_right hya hyb hm
  have h := hz.2 ha hb ⟨r,s,hr,hs,he,by
    calc
      _ = (r+s) • z + t • (r • p a + s • p b - (r+s) • z) := by module
      _ = z := by rw [he,he',one_smul,sub_self,smul_zero,add_zero]⟩
  exact hya (sub_eq_zero.mp ((smul_eq_zero.mp (add_eq_left.mp h)).resolve_left hp.ne'))

/-- Lemma 2 of arXiv:2604.18485, the two sides meeting at a vertex. -/
theorem chords (hg : General p) (hi : (interior (core p)).Nonempty)
    (hz : z ∈ (core p).extremePoints ℝ) (hx : z ∉ Set.range p) :
    ∃ A B, Chord p z A ∧ Chord p z B ∧ A ≠ B := by
  have hno : z ∉ interior (core p) :=
    fun h => Set.disjoint_left.mp (disjoint_interior_extremePoints _) h hz
  have hint (s : Finset ι) (hs : #s = 2) : (interior (keep p s)).Nonempty :=
    hi.mono (interior_mono (fun _ h => mem_core h hs))
  rw [core,Finset.interior_iInter,Set.mem_iInter₂] at hno
  push Not at hno
  obtain ⟨s,hs,hs'⟩ := hno
  have hs'' := (mem_powersetCard.mp hs).2
  obtain ⟨A,hA,_⟩ := chord_of_support hg (hint _ hs'') (mem_core hz.1 hs'') hs' hx
  obtain ⟨t,ht,ht',hAt⟩ := active hz hA hx
  obtain ⟨B,hB,hBt⟩ := chord_of_support hg (hint _ ht) (mem_core hz.1 ht) ht' hx
  exact ⟨A,B,hA,hB,fun h => hAt (h.symm ▸ disjoint_left.mpr hBt)⟩

end TopComb.PlanarSierksma
