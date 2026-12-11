module

public import TopologicalFLM.Sign
public import TopologicalFLM.Sphere

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

open Examples Signed
namespace Sign
variable {I J : Type*} [Fintype J] [Nonempty J] (A : I → J → ℝ) {d : ℕ}

/-- Continuous scores on signed labels. If every set of simultaneous maximizers
is realized by a row, the sphere maps equivariantly to the sign complex. -/
theorem coindex_of_max (b : Label J → Sphere d → ℝ) (hb : ∀ i, Continuous (b i))
    (ho : ∀ i x, b (flip J i) (-x) = b i x)
    (hr : ∀ x : Sphere d, ∃ a : Label I, ∀ i, (∀ j, b j x ≤ b i x) → hit A a i) :
    CoindexGE (neg A) d := by
  classical
  let bad := fun T : Finset (Label J) => ¬ ∃ a : Label I, ∀ i ∈ T, hit A a i
  let U (i : Label J) := ⋂ T : {T // bad T}, ⋃ j : ↥T.val, {x | b j x < b i x}
  have hu (i) : IsOpen (U i) := isOpen_iInter_of_finite fun T =>
    isOpen_iUnion fun j => isOpen_lt (hb j) (hb i)
  have hmax (x) (i : Label J) (h : ∀ j, b j x ≤ b i x) : x ∈ U i := by
    apply mem_iInter.mpr
    intro T
    by_contra hn
    obtain ⟨a,ha⟩ := hr x
    refine T.property ⟨a,fun j hj => ha j (fun l => (h l).trans ?_)⟩
    exact le_of_not_gt (fun hh => hn (mem_iUnion.mpr ⟨⟨j,hj⟩,hh⟩))
  let S (i : Label J) := U i ∩ (antipode d) ⁻¹' U (flip J i)
  have hopen (i) : IsOpen (S i) := (hu _).inter ((hu _).preimage (antipode d).continuous)
  have cov : univ ⊆ ⋃ i, S i := by
    intro x _
    obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ (fun i => b i x) Finset.univ_nonempty
    refine mem_iUnion.mpr ⟨i,hmax x i (fun j => h j (Finset.mem_univ _)),hmax (-x) (flip J i) ?_⟩
    intro j
    simpa only [← ho (flip J j) x,twice,ho i x] using h (flip J j) (Finset.mem_univ _)
  obtain ⟨f,hf⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    isClosed_univ S hopen (locallyFinite_of_finite _) cov
  have hf1 (x : Sphere d) : ∑ i, f i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one (Set.mem_univ x)
  let w : C(Sphere d,Label J → ℝ) := ⟨fun x i => (f i x + f (flip J i) (-x))/2,by fun_prop⟩
  have hw (i : Label J) (x : Sphere d) (h : w x i ≠ 0) : x ∈ U i := by
    by_cases ha : f i x = 0
    · have hh : f (flip J i) (-x) ≠ 0 := by intro hh; apply h; simp only [w,ContinuousMap.coe_mk,ha,hh,add_zero,zero_div]
      have he : -(-x) ∈ U (flip J (flip J i)) := (hf _ (subset_tsupport _ hh)).2
      simpa only [neg_neg,twice] using he
    · exact (hf _ (subset_tsupport _ ha)).1
  have mem (x : Sphere d) : w x ∈ points A := by
    have hs : ∑ j, w x j = 1 := by
      change (∑ j, (f j x + f (flip J j) (-x))/2) = 1
      rw [← Finset.sum_div,Finset.sum_add_distrib,Equiv.sum_comp (flip J) (fun j => f j (-x)),hf1,hf1]
      norm_num
    refine ⟨⟨fun j => div_nonneg (add_nonneg (f.nonneg _ _) (f.nonneg _ _)) zero_le_two,hs⟩,?_⟩
    let T := Finset.univ.filter (fun j => w x j ≠ 0)
    have hne : T.Nonempty := by
      by_contra! h
      have hz (i : Label J) : w x i = 0 := by
        by_contra hn
        have : i ∈ T := by simp [T,hn]
        simp [h] at this
      simp [hz] at hs
    have hg : ¬ bad T := by
      intro h
      obtain ⟨i,hi,hm⟩ := Finset.exists_min_image T (fun i => b i x) hne
      obtain ⟨j,hj⟩ := mem_iUnion.mp (mem_iInter.mp (hw i x (Finset.mem_filter.mp hi).2) ⟨T,h⟩)
      exact (hm j j.property).not_gt hj
    obtain ⟨a,ha⟩ := not_not.mp hg
    exact ⟨a,fun i hi => ha i (by simp [T,hi])⟩
  refine ⟨⟨fun x => ⟨w x,mem x⟩,w.continuous.subtype_mk _⟩,fun x => Subtype.ext ?_⟩
  funext i
  change (f i (-x) + f (flip J i) (-(-x)))/2 = (f (flip J i) x + f (flip J (flip J i)) (-x))/2
  rw [neg_neg,twice,add_comm]
end Sign

end TopologicalFLM
