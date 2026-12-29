module

public import TopComb.PlanarSierksma.Witness

/-! # The singleton depth region

Case 4 of arXiv:2604.18485. Helly's theorem selects three five-point
hulls with the same singleton intersection. Their omitted pairs are
the three groups of two points. A triangle selected transversally to
these groups meets the three hulls simultaneously, again by Helly.
-/

@[expose] public section
noncomputable section
namespace TopComb.PlanarSierksma

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℂ}

omit [DecidableEq ι] in
private theorem three_pairs (hn : Fintype.card ι = 7)
    (hs : ¬ (interior (core p)).Nonempty) :
    ∃ F : Finset (Finset ι), #F = 3 ∧ (∀ s ∈ F, #s = 2) ∧
      ¬ (⋂ s ∈ F, interior (keep p s)).Nonempty := by
  apply Classical.byContradiction
  intro h
  apply hs
  rw [core,Finset.interior_iInter]
  refine Convex.helly_theorem (𝕜 := ℝ) ?_
    (fun s _ => (convex_convexHull ℝ _).interior) ?_
  · simp [hn]; decide
  intro F hf hc
  exact Classical.byContradiction fun he =>
    h ⟨F,by simpa using hc,fun _ h' => (mem_powersetCard.mp (hf h')).2,he⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem select_triangle {i : ι} {S : Fin 3 → Finset ι}
    (hu : ∀ z, (∀ j, z ∈ keep p (S j)) ↔ z = p i)
    (e : Fin 3 × Bool ↪ ι)
    (he : ∀ a j, e a ∈ S j → j = a.1)
    (A : Finset (Fin 3 × Bool)) (ha : ∀ j, ∃ b, (j,b) ∈ A) :
    p i ∈ block (p ∘ e) A := by
  let K : Option (Fin 3) → Set ℂ := Option.rec (block (p ∘ e) A) (fun j => keep p (S j))
  have hK (j : Option (Fin 3)) : Convex ℝ (K j) := by
    cases j <;> exact convex_convexHull ℝ _
  have h : (⋂ j ∈ univ, K j).Nonempty := by
    refine Convex.helly_theorem' (𝕜 := ℝ) (fun j _ => hK j) ?_
    intro T _ ht
    obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
      (s := T) (t := univ) (by simp at ht ⊢; omega)
    cases j with
    | none =>
      refine ⟨p i,Set.mem_iInter₂.mpr ?_⟩
      rintro (_|j) hm
      · exact (hj hm).elim
      · exact (hu _).mpr rfl j
    | some j =>
      obtain ⟨b,hb⟩ := ha j
      refine ⟨p (e (j,b)),Set.mem_iInter₂.mpr ?_⟩
      rintro (_|k) hm
      · exact mem_block (p := p ∘ e) hb
      · apply kept
        intro hmem
        exact hj ((show k = j from he (j,b) k hmem) ▸ hm)
  obtain ⟨z,hz⟩ := h
  have heq := (hu z).mp fun j => Set.mem_iInter₂.mp hz (.some j) (mem_univ _)
  rw [← heq]
  exact Set.mem_iInter₂.mp hz none (mem_univ _)

private def pick (x : Bool × Bool) : Finset (Fin 3 × Bool) :=
  {(0,false),(1,x.1),(2,x.2)}

/-- Lemma 1 and Case 4 of Theorem 2 of arXiv:2604.18485. If the
depth region has empty interior, it consists of a single input point,
with four partitions obtained by splitting the three pairs. -/
theorem isolated (hn : Fintype.card ι = 7) (hg : General p)
    (hs : ¬ (interior (core p)).Nonempty) :
    ∃ i, core p = {p i} ∧ 4 ≤ (fiber p (p i)).ncard := by
  obtain ⟨F,hF,hf,ht⟩ := three_pairs hn hs
  obtain ⟨i,hi⟩ := omitted hn hf hF.le
  let σ : Fin 3 ≃ F := (finCongr hF.symm).trans F.equivFin.symm
  let S := fun j => (σ j).val
  have hx : p i ∈ ⋂ s ∈ F, keep p s := Set.mem_iInter₂.mpr fun s h => kept (hi s h)
  have hu (z : ℂ) : (∀ j, z ∈ keep p (S j)) ↔ z = p i := by
    refine ⟨fun hz => ?_,fun he => he.symm ▸ fun j => kept (hi _ (σ j).property)⟩
    have hz' : z ∈ ⋂ s ∈ F, keep p s := by
      refine Set.mem_iInter₂.mpr fun s hs' => ?_
      simpa [S] using hz (σ.symm ⟨s,hs'⟩)
    exact Classical.byContradiction (fun h => ht (interiors hn hg hf hz' hx h))
  have hulls (z : ℂ) (hz : z ∈ core p) : z = p i :=
    (hu z).mp fun j => mem_core hz (hf _ (σ j).property)
  obtain ⟨z,hz⟩ := nonempty_core p hn
  refine ⟨i,Set.eq_singleton_iff_unique_mem.mpr
    ⟨hulls _ hz ▸ hz,hulls⟩,?_⟩
  choose x y _ H using fun j => card_eq_two.mp (hf _ (σ j).property)
  let f (a : Fin 3 × Bool) := if a.2 then x a.1 else y a.1
  have hm (j : Fin 3) (k : ι) : k ∈ S j ↔ ∃ b, f (j,b) = k := by
    unfold S
    rw [H]
    simp [f]
    grind
  have hne (a : Fin 3 × Bool) : i ≠ f a := fun he =>
    hi _ (σ a.1).property ((hm a.1 i).mpr ⟨a.2,he.symm⟩)
  have hall (k : ι) (hk : i ≠ k) : ∃ a, f a = k := by
    by_contra hk'
    apply hk
    refine hg.1 ((hu (p k)).mp fun j => kept ?_).symm
    intro hk''
    obtain ⟨b,hb⟩ := (hm j k).mp hk''
    exact hk' ⟨(j,b),hb⟩
  have hcard : univ.image f = univ.erase i := by
    ext k
    simp only [mem_image,mem_erase,mem_univ,and_true,true_and]
    exact ⟨by rintro ⟨a,rfl⟩; exact (hne a).symm,fun he => hall k he.symm⟩
  have hinj : Function.Injective f := by
    apply Set.injOn_univ.mp
    rw [← coe_univ,← card_image_iff,hcard,card_erase_of_mem (mem_univ _)]
    simp [hn]
  let e : Fin 3 × Bool ↪ ι := ⟨f,hinj⟩
  have he (a : Fin 3 × Bool) (j : Fin 3) (hh : e a ∈ S j) : j = a.1 := by
    obtain ⟨b,hb⟩ := (hm j _).mp hh
    exact congrArg Prod.fst (hinj hb)
  rw [show 4 = Fintype.card (Bool × Bool) by decide]
  refine from_six e hne hall pick (by decide) fun t => ?_
  exact ⟨select_triangle hu e he _ (show ∀ j, ∃ b, (j,b) ∈ pick t by
    revert t; decide), select_triangle hu e he _ (show ∀ j, ∃ b, (j,b) ∈ (pick t)ᶜ by
      revert t; decide)⟩

end TopComb.PlanarSierksma
