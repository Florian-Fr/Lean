module

public import TopComb.MixedHelly.Inequalities

/-! # Optimization certificates

Averkov and Weismantel, arXiv:1002.0948.
-/

@[expose] public section
noncomputable section
namespace TopComb.MixedHelly

open Finset AbstractConvexity


variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : X → E} {h : ℕ}

/-- The values of an affine objective over the given system. -/
def values (f : X → E) (F : Finset (Cut E)) (c : Cut E) : Set ℝ :=
  {v | ∃ x, f x ∈ feasible F ∧ c.2 - c.1 (f x) = v}

/-- Property (B), with parameter the number of inequalities to retain. -/
def OptBound (f : X → E) (k : ℕ) :=
  ∀ F : Finset (Cut E), ∀ c μ, IsLUB (values f F c) μ →
    ∃ s ⊆ F, #s ≤ k ∧ IsLUB (values f s c) μ

theorem opt_of_certificates [Nonempty X] (hc : Certificates f (h+1)) : OptBound f h := by
  classical
  intro F c μ hμ
  by_contra! hn
  let t := F.powerset.filter fun s => #s ≤ h
  have hw (s) (hs : s ∈ t) : ∃ x, f x ∈ feasible s ∧ μ < c.2 - c.1 (f x) := by
    obtain ⟨hs,h'⟩ := mem_filter.mp hs
    replace hs := mem_powerset.mp hs
    by_contra! hw
    apply hn s hs h'
    constructor
    · rintro _ ⟨x,hx,rfl⟩
      exact hw x hx
    · intro b hb
      apply hμ.2
      rintro _ ⟨x,hx,rfl⟩
      exact hb ⟨x,fun a ha => hx _ (hs ha),rfl⟩
  choose! w hf hw using hw
  obtain ⟨s,hs,hmin⟩ := t.exists_min_image (fun s => c.2 - c.1 (f (w s)))
    ⟨∅,by simp [t]⟩
  let a : Cut E := (c.1,c.2 - (c.2 - c.1 (f (w s))))
  have ht (G : Finset (Cut E)) (hg : G ⊆ insert a F) (he : #G ≤ h+1) :
      ∃ x, f x ∈ feasible G := by
    by_cases ha : a ∈ G
    · have h' : G.erase a ∈ t := by
        refine mem_filter.mpr ⟨mem_powerset.mpr fun b hb => ?_,?_⟩
        · exact (mem_insert.mp (hg (mem_erase.mp hb).2)).resolve_left (mem_erase.mp hb).1
        · rw [card_erase_of_mem ha]
          omega
      refine ⟨w (G.erase a),fun b hb => ?_⟩
      by_cases e : b = a
      · subst b
        specialize hmin _ h'
        simp only [a]
        linarith
      exact hf _ h' b (mem_erase.mpr ⟨e,hb⟩)
    obtain ⟨v,x,hx,_⟩ : (values f F c).Nonempty := by
      by_contra! h
      have h' : μ ≤ μ - 1 := hμ.2 (by simp [h])
      linarith
    exact ⟨x,fun b hb => hx b ((mem_insert.mp (hg hb)).resolve_left
      (fun e => ha (e ▸ hb)))⟩
  obtain ⟨x,hx⟩ := hc _ ht
  have hu : c.2 - c.1 (f x) ≤ μ :=
    hμ.1 ⟨x,fun b hb => hx b (mem_insert_of_mem hb),rfl⟩
  have h' := hx a (mem_insert_self _ _)
  simp only [a] at h'
  linarith [hw s hs]

variable [FiniteDimensional ℝ E]

theorem feasible_closed (F : Finset (Cut E)) : IsClosed (feasible F) := by
  have e : feasible F = ⋂ a ∈ F, {x | a.1 x ≤ a.2} := by ext; simp [feasible]
  rw [e]
  exact isClosed_iInter fun a => isClosed_iInter fun _ =>
    isClosed_le a.1.continuous_of_finiteDimensional continuous_const

theorem certificates_of_opt [Nonempty X] (hf : IsClosed (Set.range f))
    (ho : OptBound f h) : Certificates f (h+1) := by
  classical
  by_contra hn
  obtain ⟨F,hc,hn,p,hp⟩ := minimal_bad hn
  let P := F.image (fun a => f (p a))
  obtain ⟨G,hG⟩ := polyrep P
  have hP (a) (ha : a ∈ F) : f (p a) ∈ feasible G := by
    rw [← hG]
    exact subset_convexHull ℝ _ (mem_image_of_mem _ ha)
  obtain ⟨c,hc'⟩ := card_pos.mp (show 0 < #F by omega)
  let H := F.erase c ∪ G
  have hsub : feasible H ⊆ feasible G := fun _ hx a ha => hx a (mem_union_right _ ha)
  have hk : IsCompact (Set.range f ∩ feasible H) := by
    apply IsCompact.of_isClosed_subset (P.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
      (hf.inter (feasible_closed H))
    rw [hG]
    exact Set.inter_subset_right.trans hsub
  have hne : f (p c) ∈ feasible H := by
    intro b hb
    rcases mem_union.mp hb with hb | hb
    · exact hp c hc' b (mem_erase.mp hb).2 (mem_erase.mp hb).1
    · exact hP c hc' b hb
  obtain ⟨_,⟨⟨x,rfl⟩,hx⟩,hmax⟩ := hk.exists_isMaxOn
    ⟨f (p c),⟨p c,rfl⟩,hne⟩ (f := fun y => c.2 - c.1 y)
    (continuous_const.sub c.1.continuous_of_finiteDimensional).continuousOn
  have hl : IsLUB (values f H c) (c.2 - c.1 (f x)) := by
    constructor
    · rintro _ ⟨y,hy,rfl⟩
      exact hmax ⟨⟨y,rfl⟩,hy⟩
    · exact fun _ hb => hb ⟨x,hx,rfl⟩
  obtain ⟨s,hs,hs',hm⟩ := ho H c _ hl
  obtain ⟨a,ha,ha'⟩ := exists_mem_notMem_of_card_lt_card
    (show #(insert c s) < #F from lt_of_le_of_lt
      ((card_insert_le _ _).trans (Nat.succ_le_succ hs')) hc)
  have hy : f (p a) ∈ feasible s := by
    intro b hb
    rcases mem_union.mp (hs hb) with hb' | hb'
    · exact hp _ ha b (mem_erase.mp hb').2 (by
        rintro rfl
        exact ha' (mem_insert_of_mem hb))
    exact hP a ha b hb'
  have hu : c.2 - c.1 (f (p a)) ≤ c.2 - c.1 (f x) := hm.1 ⟨p a,hy,rfl⟩
  apply hn x
  intro b hb
  by_cases he : b = c
  · subst b
    have h' := hp a ha c hc' (by rintro rfl; exact ha' (mem_insert_self _ _))
    linarith
  exact hx b (mem_union_left _ (mem_erase.mpr ⟨he,hb⟩))

/-- Proposition 1.2, (H) iff (B) for positive Helly bound and a closed ground set. -/
theorem helly_iff_opt [Nonempty X] (hf : IsClosed (Set.range f)) (h : ℕ) :
    HellyBound (geom f) (h+1) ↔ OptBound f h := by
  rw [helly_iff_certificates]
  exact ⟨opt_of_certificates,certificates_of_opt hf⟩

end TopComb.MixedHelly
