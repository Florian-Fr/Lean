module

public import TopComb.Probability.RandomGraph.TorsionFacetSymmetry
public import TopComb.Probability.RandomGraph.TorsionExteriorCone
public import TopComb.Probability.RandomGraph.TorsionHarris

/-!
# Filling a cycle by exterior facets of a random complex

Let `S` be a finite family of sets with `d` elements in a vertex set with `n` elements, and
prescribe the presence or absence of some facets that contain a member of `S`. The remaining facets
of the random family are independent of this condition. A cycle `ξ` whose support avoids `S` is a
combination of boundaries of retained facets that contain no member of `S` with conditional
probability at least `1 - |supp ξ| (d + 1) / (p (n - d - |S|))`, over every field
(`exterior_fillProb`). The cycle is filled by a cone, and each facet of the cone is filled in the
subcomplex on the vertices that remain after one vertex of each member of `S` is deleted.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain Submodule Set
open scoped BigOperators Classical

namespace TopComb.LinialMeshulam

open TopComb.RandomGraph

universe u

variable {α : Type u} [LinearOrder α] [Fintype α]
variable {K : Type u} [Field K]

section Read
variable {ι κ : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]

/-- Restriction of a sample to coordinates indexed by an embedding. -/
def readSample (e : κ ↪ ι) (S : Finset ι) : Finset κ :=
  univ.filter fun k => e k ∈ S

omit [Fintype ι] [DecidableEq κ] in
@[simp] theorem mem_readSample (e : κ ↪ ι) (S : Finset ι) (k : κ) :
    k ∈ readSample e S ↔ e k ∈ S := by simp [readSample]

omit [Fintype ι] [DecidableEq κ] in
theorem map_readSample (e : κ ↪ ι) (S : Finset ι) :
    (readSample e S).map e = S ∩ univ.map e := by
  ext x
  simp only [mem_map, mem_readSample, Finset.mem_inter]
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨hk,⟨k,Finset.mem_univ _,rfl⟩⟩
  · rintro ⟨hx,k,_,rfl⟩
    exact ⟨k,hx,rfl⟩

omit [Fintype ι] [DecidableEq κ] in
@[simp] theorem readSample_map (e : κ ↪ ι) (T : Finset κ) :
    readSample e (T.map e) = T := by ext k; simp

omit [DecidableEq κ] in
theorem prescribedRead_embedded (p : ℝ) (P F : Finset ι) (e : κ ↪ ι)
    (E : Set (Finset κ)) (hPF : Disjoint P F)
    (hsep : Disjoint (P ∪ F) (univ.map e)) :
    (∑ S ∈ (prescribedPatternSamples P F).filter (fun S => readSample e S ∈ E),
      bernoulliSubsetWeight p S) = prescribedPatternProb p P F * bernoulliEventProb p E := by
  classical
  let R := univ.map e
  have hread : ∀ S : Finset ι, readSample e (S ∩ R) = readSample e S := by
    intro S
    ext k
    simp [R]
  have hEq : (∑ S ∈ (prescribedPatternSamples P F).filter (fun S => readSample e S ∈ E),
      bernoulliSubsetWeight p S) = prescribedReadProb p P F R {T | readSample e T ∈ E} := by
    simp only [prescribedReadProb,Set.mem_ofPred_eq,hread]
  rw [hEq]
  rw [prescribedReadProb_eq_mul p P F R _ hPF hsep]
  congr 1
  rw [prescribedReadProb_partition]
  simp only [Finset.empty_union]
  unfold bernoulliEventProb
  refine sum_nbij' (readSample e) (fun T => T.map e) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hS).2⟩
  · intro T hT
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (map_subset_map.mpr (subset_univ _)),?_⟩
    simpa using (mem_filter.mp hT).2
  · intro S hS
    rw [map_readSample, Finset.inter_eq_left.mpr (mem_powerset.mp (mem_filter.mp hS).1)]
  · intro T _
    simp
  · intro S hS
    have hSR := mem_powerset.mp (mem_filter.mp hS).1
    have he : (readSample e S).map e = S := by rw [map_readSample,Finset.inter_eq_left.mpr hSR]
    rw [prescribedPatternProb_eq p S (R\S) Finset.disjoint_sdiff,bernoulliSubsetWeight]
    rw [card_sdiff_of_subset hSR,show R.card = Fintype.card κ by simp [R]]
    rw [← card_map e, he]

end Read

/-- Take a simplex on the induced vertex set to the same simplex in the
ambient vertices. -/
def inducedFacetEmbedding (W : Finset α) (k : ℕ) :
    SizeFaces ↥W k ↪ SizeFaces α k where
  toFun s := ⟨s.val.map ⟨Subtype.val,Subtype.val_injective⟩,by simp [s.property]⟩
  inj' := by
    intro a b h
    apply Subtype.ext
    exact Finset.map_injective ⟨Subtype.val,Subtype.val_injective⟩ (congrArg Subtype.val h)

omit [LinearOrder α] [Fintype α] in
theorem mem_inducedFacetRange (W : Finset α) (k : ℕ) (s : SizeFaces α k) :
    s ∈ univ.map (inducedFacetEmbedding W k) ↔ s.val ⊆ W := by
  constructor
  · intro h
    obtain ⟨t,_,rfl⟩ := mem_map.mp h
    intro x hx
    obtain ⟨w,_,rfl⟩ := mem_map.mp hx
    exact w.property
  · intro hs
    let t : Finset ↥W := s.val.attach.map ⟨fun x : ↥s.val => ⟨x.val,hs x.property⟩,
      fun x y h=> Subtype.ext (congrArg (fun w : ↥W => w.val) h)⟩
    have h' : t.map ⟨Subtype.val,Subtype.val_injective⟩ = s.val := by
      ext x
      constructor
      · intro hx
        obtain ⟨w,hw,rfl⟩ := mem_map.mp hx
        obtain ⟨v,_,heq⟩ := mem_map.mp hw
        have hv : v.val = w.val := congrArg (fun z : ↥W => z.val) heq
        change w.val ∈ s.val
        exact hv ▸ v.property
      · intro hx
        refine mem_map.mpr ⟨⟨x,hs hx⟩,?_,rfl⟩
        exact mem_map.mpr ⟨⟨x,hx⟩,mem_attach _ _,rfl⟩
    have hcard : t.card = k := by
      rw [← card_map ⟨Subtype.val,Subtype.val_injective⟩,h',s.property]
    exact mem_map.mpr ⟨⟨t,hcard⟩,mem_univ _,Subtype.ext h'⟩

omit [Fintype α] in
theorem inducedBoundary_map (W : Finset α) (d : ℕ)
    (s : SizeFaces ↥W (d+1)) :
    chainMap K Subtype.val (bdFace K s.val) =
      bdFace K ((inducedFacetEmbedding W (d+1)) s).val := by
  rw [← bd_single_one, ← bd_chainMap K Subtype.val_injective, chainMap_single,one_smul]
  have hl : ((s.val.sort (· ≤ ·)).map Subtype.val).Pairwise (· < ·) := by
    apply List.Pairwise.map
    · intro a b hab
      exact hab
    · exact List.sortedLT_iff_pairwise.1 (sortedLT_sort _)
  rw [oriented_of_pairwise K hl,bd_single_one]
  congr 1
  ext x
  change x ∈ (List.map Subtype.val (s.val.sort (· ≤ ·))).toFinset ↔
    x ∈ s.val.map ⟨Subtype.val,Subtype.val_injective⟩
  simp

omit [Fintype α] in
theorem inducedBoundary_span_forward (W : Finset α) (d : ℕ)
    (s : SizeFaces ↥W (d+1)) (T : Finset (SizeFaces ↥W (d+1))) :
    facetBoundary (K:=K) d s ∈ columnSpan (K:=K) (facetBoundary (K:=K) d) T →
      bdFace K ((inducedFacetEmbedding W (d+1)) s).val ∈
        ambientBoundarySpan (K:=K) d (T.map (inducedFacetEmbedding W (d+1))) := by
  rw [facetBoundary_mem_span_iff]
  intro h
  let target := ambientBoundarySpan (K:=K) d (T.map (inducedFacetEmbedding W (d+1)))
  have hmap : ambientBoundarySpan (K:=K) d T ≤ target.comap (chainMap K Subtype.val) := by
    apply Submodule.span_le.mpr
    rintro x ⟨j,hj,rfl⟩
    change chainMap K Subtype.val (bdFace K j.val) ∈ target
    rw [inducedBoundary_map W d]
    apply Submodule.subset_span
    exact ⟨inducedFacetEmbedding W (d+1) j,mem_map_of_mem _ hj,rfl⟩
  have hs := hmap h
  change chainMap K Subtype.val (bdFace K s.val) ∈ target at hs
  rwa [inducedBoundary_map W d] at hs



/-- Retained simplices avoiding every protected ridge. -/
def exteriorSample (d : ℕ) (S : Finset (Finset α))
    (X : Finset (SizeFaces α (d+1))) : Finset (SizeFaces α (d+1)) :=
  X.filter fun θ => ∀ r ∈ S, ¬ r ⊆ θ.val

omit [Fintype α] in
theorem ambientBoundarySpan_mono (d : ℕ)
    {X Y : Finset (SizeFaces α (d+1))} (h : X ⊆ Y) :
    ambientBoundarySpan (K:=K) d X ≤ ambientBoundarySpan (K:=K) d Y :=
  Submodule.span_mono (Set.image_mono h)

/-- For one specified simplex avoiding the ridges, the joint probability of
the prescribed cylinder and failure of exterior filling is small. -/
theorem exterior_badProb (d : ℕ) (S : Finset (Finset α))
    (P F : Finset (SizeFaces α (d+1))) (hPF : Disjoint P F)
    (hread : ∀ θ ∈ P ∪ F, ∃ r ∈ S, r ⊆ θ.val)
    (hd : d + S.card < Fintype.card α)
    (θ : SizeFaces α (d+1)) (hθ : ∀ r ∈ S, ¬r ⊆ θ.val)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    (∑ X ∈ (prescribedPatternSamples P F).filter
      (fun X => bdFace K θ.val ∉ ambientBoundarySpan (K:=K) d (exteriorSample d S X)),
      bernoulliSubsetWeight p X) ≤
    prescribedPatternProb p P F * ((d+1 : ℝ) /
      (p * (Fintype.card α - d - S.card : ℕ))) := by
  obtain ⟨W,hθW,hSW,hcard⟩ := exists_clean_induced_vertices S θ.val hθ
  let e := inducedFacetEmbedding W (d+1)
  have heta : θ ∈ univ.map e := (mem_inducedFacetRange W _ _).mpr hθW
  obtain ⟨t,_,ht⟩ := mem_map.mp heta
  have hsep : Disjoint (P ∪ F) (univ.map e) := by
    apply Finset.disjoint_left.mpr
    intro x hx₁ hx₂
    obtain ⟨r,hr,hrx⟩ := hread x hx₁
    exact hSW r hr (hrx.trans ((mem_inducedFacetRange W _ _).mp hx₂))
  let E : Set (Finset (SizeFaces ↥W (d+1))) :=
    {T | facetBoundary (K:=K) d t ∉ columnSpan (K:=K) (facetBoundary (K:=K) d) T}
  have hsubset : ∀ X : Finset (SizeFaces α (d+1)),
      (readSample e X).map e ⊆ exteriorSample d S X := by
    intro X x hx
    rw [map_readSample] at hx
    obtain ⟨hx₁,hx₂⟩ := Finset.mem_inter.mp hx
    refine mem_filter.mpr ⟨hx₁,?_⟩
    intro r hr hrx
    exact hSW r hr (hrx.trans ((mem_inducedFacetRange W _ _).mp hx₂))
  have hfail : ∀ X : Finset (SizeFaces α (d+1)),
      bdFace K θ.val ∉ ambientBoundarySpan (K:=K) d (exteriorSample d S X) →
      readSample e X ∈ E := by
    intro X hx
    change facetBoundary (K:=K) d t ∉ columnSpan (K:=K) (facetBoundary (K:=K) d) (readSample e X)
    intro h
    apply hx
    apply ambientBoundarySpan_mono d (hsubset X)
    simpa only [← ht] using inducedBoundary_span_forward W d t (readSample e X) h
  calc
    _ ≤ ∑ X ∈ (prescribedPatternSamples P F).filter (fun X => readSample e X ∈ E),
        bernoulliSubsetWeight p X := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro X hX
        exact mem_filter.mpr ⟨(mem_filter.mp hX).1,hfail X (mem_filter.mp hX).2⟩
      · intro X _ _
        exact bernoulliSubsetWeight_nonneg hp.le hp' X
    _ = prescribedPatternProb p P F * bernoulliEventProb p E :=
      (by
        convert prescribedRead_embedded p P F e E hPF hsep using 1
        apply Finset.sum_congr
        · ext X
          simp only [mem_filter]
        · intro X _
          rfl)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _
        (Finset.sum_nonneg fun X _ => bernoulliSubsetWeight_nonneg hp.le hp' X)
      have hprob : bernoulliEventProb p E =
          outsideSpanProb (K:=K) p (facetBoundary (K:=K) d) t := by
        unfold bernoulliEventProb outsideSpanProb E
        apply Finset.sum_congr
        · ext X
          simp only [mem_filter,Set.mem_ofPred_eq]
        · intro X _
          rfl
      rw [hprob]
      apply (outsideSpanProb_facetBoundary (K:=K) d hp hp' t).trans
      have hw' : Fintype.card α - d - S.card ≤ Fintype.card ↥W - d := by
        rw [card_sdiff_of_subset (Finset.subset_univ _),card_univ] at hcard
        have hW := card_le_univ W
        rw [Fintype.card_coe]
        omega
      apply div_le_div_of_nonneg_left (by positivity)
      · exact mul_pos hp (by exact_mod_cast (show 0 < Fintype.card α - d - S.card by omega))
      · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hw') hp.le

omit [Fintype α] in
/-- The span of a selected set of boundary columns is the set of boundaries
of actual chains supported on that selected set. -/
theorem mem_ambientBoundarySpan_iff (d : ℕ) (X : Finset (SizeFaces α (d+1)))
    (ξ : Finset α →₀ K) :
    ξ ∈ ambientBoundarySpan (K:=K) d X ↔
      ∃ c : Finset α →₀ K, bd K c = ξ ∧ ∀ θ ∈ c.support, ∃ t ∈ X, t.val = θ := by
  classical
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t,ht,rfl⟩ := hx
      refine ⟨Finsupp.single t.val 1, bd_single_one _ _, ?_⟩
      intro θ hθ
      exact ⟨t,ht,by
        have h : θ = t.val := by simpa using hθ
        exact h.symm⟩
    | zero => exact ⟨0,map_zero _,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,ha,ha'⟩ := hx
      obtain ⟨b,hb,hb'⟩ := hy
      refine ⟨a+b,by rw [map_add,ha,hb],?_⟩
      intro θ hθ
      rcases Finset.mem_union.mp (Finsupp.support_add hθ) with h | h
      · exact ha' θ h
      · exact hb' θ h
    | smul r x _ hx =>
      obtain ⟨a,ha,ha'⟩ := hx
      exact ⟨r • a,by rw [map_smul,ha],fun θ hθ => ha' θ (Finsupp.support_smul hθ)⟩
  · rintro ⟨c,hc,hs⟩
    rw [← hc,← Finsupp.sum_single c,Finsupp.sum,map_sum]
    apply Submodule.sum_mem
    intro θ hθ
    obtain ⟨t,ht,rfl⟩ := hs θ hθ
    rw [bd_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t,ht,rfl⟩)



/-- An actual exterior filling by a chain using only retained simplices and
avoiding every designated ridge. -/
def ExteriorFills (d : ℕ) (S : Finset (Finset α)) (X : Finset (SizeFaces α (d+1)))
    (ξ : Finset α →₀ K) : Prop :=
  ∃ c : Finset α →₀ K, bd K c = ξ ∧ ∀ θ ∈ c.support,
    (∃ t ∈ X, t.val = θ) ∧ ∀ r ∈ S, ¬r ⊆ θ

theorem exteriorFills_iff (d : ℕ) (S : Finset (Finset α)) (X : Finset (SizeFaces α (d+1)))
    (ξ : Finset α →₀ K) :
    ExteriorFills d S X ξ ↔ ξ ∈ ambientBoundarySpan (K:=K) d (exteriorSample d S X) := by
  rw [mem_ambientBoundarySpan_iff]
  unfold ExteriorFills exteriorSample
  constructor
  · rintro ⟨c,hc,hs⟩
    refine ⟨c,hc,?_⟩
    intro θ hθ
    obtain ⟨⟨t,ht,rfl⟩,hr⟩ := hs θ hθ
    exact ⟨t,mem_filter.mpr ⟨ht,hr⟩,rfl⟩
  · rintro ⟨c,hc,hs⟩
    refine ⟨c,hc,?_⟩
    intro θ hθ
    obtain ⟨t,ht,rfl⟩ := hs θ hθ
    exact ⟨⟨t,(mem_filter.mp ht).1,rfl⟩,(mem_filter.mp ht).2⟩

/-- Exact finite conditional lower bound, with no external shadow theorem.
The complete lower skeleton ensures that the residual is a cycle in the
ambient set-chain complex. All filling columns are actual selected exterior
simplices. -/
theorem exterior_fillProb (d : ℕ) (S : Finset (Finset α))
    (P F : Finset (SizeFaces α (d+1))) (hPF : Disjoint P F)
    (hread : ∀ θ ∈ P ∪ F, ∃ r ∈ S, r ⊆ θ.val)
    (hd : d + S.card < Fintype.card α)
    (ξ : Finset α →₀ K) (u : α) (hS : ∀ r ∈ S, r.card=d)
    (hu : ∀ r ∈ S, u ∉ r)
    (hξ : ∀ r ∈ ξ.support, r.card=d ∧ r ∉ S)
    (hz : bd K ξ=0) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    prescribedPatternProb p P F *
      (1 - (ξ.support.card : ℝ) * ((d+1 : ℝ) /
        (p * (Fintype.card α - d - S.card : ℕ)))) ≤
    ∑ X ∈ (prescribedPatternSamples P F).filter (fun X => ExteriorFills d S X ξ),
      bernoulliSubsetWeight p X := by
  obtain ⟨b,hb,hbcard,hb'⟩ := exists_exterior_cone d S ξ u hS hu hξ hz
  let I := prescribedPatternSamples P F
  let Good : Finset (SizeFaces α (d+1)) → Prop := fun X => ExteriorFills d S X ξ
  let δ : ℝ := (d+1 : ℝ) / (p * (Fintype.card α - d - S.card : ℕ))
  have hδ : 0 ≤ δ := by
    unfold δ
    positivity
  have hw : ∀ X : Finset (SizeFaces α (d+1)), 0 ≤ bernoulliSubsetWeight p X :=
    bernoulliSubsetWeight_nonneg hp.le hp'
  let bad : Finset α → Finset (SizeFaces α (d+1)) → Prop := fun θ X =>
    bdFace K θ ∉ ambientBoundarySpan (K:=K) d (exteriorSample d S X)
  have hcover : ∀ X, ¬ Good X → ∃ θ ∈ b.support, bad θ X := by
    intro X hX
    by_contra! hall
    apply hX
    rw [show Good X = ExteriorFills d S X ξ from rfl,exteriorFills_iff,← hb]
    rw [← Finsupp.sum_single b,Finsupp.sum,map_sum]
    refine Submodule.sum_mem _ fun θ hθ => ?_
    rw [bd_single]
    exact Submodule.smul_mem _ _ (not_not.mp (hall θ hθ))
  have hbad θ (hθ : θ ∈ b.support) :
      (∑ X ∈ I.filter (fun X => bad θ X), bernoulliSubsetWeight p X) ≤
        prescribedPatternProb p P F * δ :=
    exterior_badProb d S P F hPF hread hd
      ⟨θ,(hb' θ hθ).1⟩ (hb' θ hθ).2 hp hp'
  have hsum : (∑ X ∈ I.filter (fun X => ¬Good X), bernoulliSubsetWeight p X) ≤
      ∑ θ ∈ b.support, ∑ X ∈ I.filter (fun X => bad θ X), bernoulliSubsetWeight p X := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro X hX
    by_cases h : Good X
    · simp only [h,not_true_eq_false,ite_false]
      apply Finset.sum_nonneg
      intro θ hθ
      by_cases ht : bad θ X <;> simp [ht,hw]
    · obtain ⟨θ,hθ,ht⟩ := hcover X h
      simp only [h,not_false_eq_true,ite_true]
      have heq : bernoulliSubsetWeight p X =
          (if bad θ X then bernoulliSubsetWeight p X else 0) := by simp [ht]
      apply heq.le.trans
      apply Finset.single_le_sum _ hθ
      intro r hr
      by_cases ht' : bad r X <;> simp [ht',hw]
  have hbound := hsum.trans (Finset.sum_le_sum hbad)
  rw [Finset.sum_const,nsmul_eq_mul] at hbound
  have hPr : 0 ≤ prescribedPatternProb p P F := Finset.sum_nonneg fun X _ => hw X
  have hbadbound : (∑ X ∈ I.filter (fun X => ¬Good X), bernoulliSubsetWeight p X) ≤
      (ξ.support.card : ℝ) * (prescribedPatternProb p P F * δ) :=
    hbound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hbcard) (mul_nonneg hPr hδ))
  have hsplit : (∑ X ∈ I.filter Good, bernoulliSubsetWeight p X) +
      (∑ X ∈ I.filter (fun X => ¬Good X), bernoulliSubsetWeight p X) =
        prescribedPatternProb p P F := by
    rw [Finset.sum_filter_add_sum_filter_not]
    rfl
  change prescribedPatternProb p P F * (1 - (ξ.support.card : ℝ) * δ) ≤
      ∑ X ∈ I.filter Good, bernoulliSubsetWeight p X
  nlinarith

end TopComb.LinialMeshulam
