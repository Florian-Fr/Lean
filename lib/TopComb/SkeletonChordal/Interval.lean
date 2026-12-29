module

public import TopComb.SkeletonChordal.Subflag

/-!
# Interval complexes and elimination orders

Theorem 40 of arXiv:2607.21166. The defining conditions on facets suffice.
For an underclosed labeling the weak chord is obtained by replacing
the common maximum in one face by a smaller vertex of the other face.
-/

@[expose] public section

open Finset

namespace TopComb.SkeletonChordal

variable {V : Type*} [DecidableEq V] {K : Set (Finset V)} {S F G : Finset V}
  {l : V → ℕ} {a x v : V}

/-- A facet of the induced complex. -/
def Facet (K : Set (Finset V)) (S F : Finset V) :=
  Maximal (fun G => G ⊆ S ∧ G ∈ K) F

omit [DecidableEq V] in
theorem extend_facet (hf : F ⊆ S) (hF : F ∈ K) : ∃ G, F ⊆ G ∧ Facet K S G := by
  have hfin : {G | G ⊆ S ∧ G ∈ K}.Finite :=
    (finite_toSet S.powerset).subset fun _ h => mem_powerset.mpr h.1
  exact hfin.exists_le_maximal (show F ∈ {G | G ⊆ S ∧ G ∈ K} from ⟨hf, hF⟩)

/-- Unit-interval labeling on facets (Definition 35 of arXiv:2607.21166). -/
def UnitLabel (K : Set (Finset V)) (S : Finset V) (l : V → ℕ) : Prop :=
  ∀ F, Facet K S F → ∀ G ⊆ S, #G = #F →
    (∀ x ∈ G, ∃ a ∈ F, ∃ b ∈ F, l a ≤ l x ∧ l x ≤ l b) → G ∈ K

/-- Componentwise inequality of increasingly sorted labels, expressed by
counting elements in each initial segment. -/
def Componentwise (l : V → ℕ) (G F : Finset V) : Prop :=
  ∀ n, #(F.filter fun x => l x ≤ n) ≤ #(G.filter fun x => l x ≤ n)

/-- Underclosed labeling on facets (Definition 35 of arXiv:2607.21166). -/
def UnderLabel (K : Set (Finset V)) (S : Finset V) (l : V → ℕ) : Prop :=
  ∀ F, Facet K S F → ∀ G ⊆ S, #G = #F → Componentwise l G F →
    (∃ a ∈ F ∩ G, ∀ x ∈ F ∪ G, l a ≤ l x) → G ∈ K

/-- Unit-interval complexes. -/
def UnitInterval (K : Set (Finset V)) (S : Finset V) : Prop :=
  ∃ l : V → ℕ, Set.InjOn l S ∧ UnitLabel K S l

/-- Underclosed (interval) complexes. -/
def Underclosed (K : Set (Finset V)) (S : Finset V) : Prop :=
  ∃ l : V → ℕ, Set.InjOn l S ∧ UnderLabel K S l

/-- Lemma 39(2) of arXiv:2607.21166. -/
theorem UnitLabel.on_faces (h : UnitLabel K S l) (hK : IsLowerSet K)
    (hf : F ⊆ S) (hF : F ∈ K) (hg : G ⊆ S) (he : #G = #F)
    (hi : ∀ x ∈ G, ∃ a ∈ F, ∃ b ∈ F, l a ≤ l x ∧ l x ≤ l b) : G ∈ K := by
  obtain ⟨T, ht, hT⟩ := extend_facet hf hF
  obtain ⟨U, hu, hu', hc⟩ := exists_subsuperset_card_eq (subset_union_left (s₂ := T))
    (he.le.trans (card_le_card ht)) (card_le_card subset_union_right)
  refine hK hu (h T hT U (hu'.trans (union_subset hg hT.1.1)) hc ?_)
  intro x hx
  rcases mem_union.mp (hu' hx) with hxg | hxt
  · obtain ⟨a, ha, b, hb, hab⟩ := hi x hxg
    exact ⟨a, ht ha, b, ht hb, hab⟩
  · exact ⟨x, hxt, x, hxt, le_rfl, le_rfl⟩

/-- Theorem 40(i) of arXiv:2607.21166, preserving the labeling. -/
theorem UnitLabel.ordered (h : UnitLabel K S l) (hK : IsLowerSet K) :
    Ordered .emtander K S l := by
  intro v _ F hf hF hv G hg hG hv' _ he T ht hc
  obtain ⟨a, ha, hmin⟩ := (F ∪ G).exists_min_image l ⟨v, mem_union_left G hv⟩
  have hsub := union_subset hf hg
  have hl (x) (hx : x ∈ T) : l a ≤ l x ∧ l x ≤ l v :=
    ⟨hmin x (ht hx), (mem_filter.mp (hsub (ht hx))).2⟩
  have htS := (ht.trans hsub).trans (filter_subset _ _)
  rcases mem_union.mp ha with haf | hag
  · exact h.on_faces hK (hf.trans (filter_subset _ _)) hF htS hc
      fun x hx => ⟨a, haf, v, hv, hl x hx⟩
  · exact h.on_faces hK (hg.trans (filter_subset _ _)) hG htS (hc.trans he)
      fun x hx => ⟨a, hag, v, hv', hl x hx⟩

/-- Replacing a label by a smaller one gives componentwise smaller labels. -/
theorem componentwise_insert (hx : x ∉ F) (hv : v ∈ F) (hl : l x ≤ l v) :
    Componentwise l (insert x (F.erase v)) F := by
  intro n
  have hne := notMem_mono (erase_subset v F) hx
  have eq : (insert v (F.erase v)).filter (fun a => l a ≤ n) =
      F.filter (fun a => l a ≤ n) := by rw [insert_erase hv]
  rw [← eq, filter_insert, filter_insert]
  split_ifs with h₁ h₂ h₂
  · have hx' := notMem_mono (filter_subset (fun a => l a ≤ n) (F.erase v)) hne
    have hv' := notMem_mono (filter_subset (fun a => l a ≤ n) (F.erase v)) (notMem_erase v F)
    rw [card_insert_of_notMem hv', card_insert_of_notMem hx']
  · exact (h₂ (hl.trans h₁)).elim
  · exact card_le_card (subset_insert _ _)
  · exact le_rfl

/-- An elementary decrease at a nonminimum vertex extends from a face
to a facet (the one-step argument of Lemma 39(1) of arXiv:2607.21166). -/
theorem UnderLabel.lower (h : UnderLabel K S l) (hK : IsLowerSet K)
    (hf : F ⊆ S) (hF : F ∈ K) (ha : a ∈ F) (hv : v ∈ F)
    (hx : x ∈ S) (hax : l a ≤ l x) (hxv : l x < l v) :
    insert x (F.erase v) ∈ K := by
  obtain ⟨T, ht, hT⟩ := extend_facet hf hF
  by_cases hxt : x ∈ T
  · exact hK (insert_subset hxt ((erase_subset _ _).trans ht)) hT.1.2
  have hvt := ht hv
  refine hK (insert_subset_insert x (erase_subset_erase v ht)) (h T hT _
    (insert_subset hx ((erase_subset _ _).trans hT.1.1)) ?_
    (componentwise_insert hxt hvt hxv.le) ?_)
  · rw [card_insert_of_notMem (notMem_mono (erase_subset _ _) hxt), card_erase_of_mem hvt]
    have := card_pos.mpr ⟨_, hvt⟩
    omega
  · obtain ⟨b, hb, hmin⟩ := T.exists_min_image l ⟨v, hvt⟩
    have hbx := (hmin _ (ht ha)).trans hax
    have hbv : b ≠ v := fun he => (hbx.trans_lt hxv).ne (congrArg l he)
    refine ⟨b, mem_inter.mpr ⟨hb, mem_insert_of_mem (mem_erase.mpr ⟨hbv, hb⟩)⟩, ?_⟩
    intro y hy
    rcases mem_union.mp hy with hy | hy
    · exact hmin _ hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hbx
    · exact hmin _ (mem_of_mem_erase hy)

theorem UnderLabel.chord (h : UnderLabel K S l) (hK : IsLowerSet K)
    (hinj : Set.InjOn l S)
    (hf : F ⊆ S.filter (fun x => l x ≤ l v)) (hF : F ∈ K) (hv : v ∈ F)
    (hg : G ⊆ S.filter (fun x => l x ≤ l v)) (hne : F ≠ G) (he : #F = #G)
    (ha : a ∈ F) (hmin : ∀ x ∈ G, l a ≤ l x) :
    ∃ H ⊆ (F ∪ G).erase v, #H = #F ∧ H ∈ K := by
  obtain ⟨x, hx, hnx⟩ := Finset.not_subset.mp
    (show ¬ G ⊆ F from fun h' => hne (eq_of_subset_of_card_le h' he.le).symm)
  obtain ⟨hxS, hxv⟩ := mem_filter.mp (hg hx)
  have hxv' : x ≠ v := fun e => hnx (e.symm ▸ hv)
  have hlt := lt_of_le_of_ne hxv fun e =>
    hxv' (hinj hxS (mem_filter.mp (hf hv)).1 e)
  refine ⟨insert x (F.erase v), insert_subset (mem_erase.mpr ⟨hxv', mem_union_right _ hx⟩)
    (erase_subset_erase _ subset_union_left), ?_, h.lower hK
      (hf.trans (filter_subset _ _)) hF ha hv hxS (hmin _ hx) hlt⟩
  rw [card_insert_of_notMem (notMem_mono (erase_subset _ _) hnx), card_erase_of_mem hv]
  have := card_pos.mpr ⟨_, hv⟩
  omega

/-- Theorem 40(ii) of arXiv:2607.21166, preserving the labeling. -/
theorem UnderLabel.ordered (h : UnderLabel K S l) (hK : IsLowerSet K)
    (hinj : Set.InjOn l S) : Ordered .weak K S l := by
  intro v _ F hf hF hv G hg hG hv' hne he
  obtain ⟨a, ha, hmin⟩ := (F ∪ G).exists_min_image l ⟨v, mem_union_left G hv⟩
  rcases mem_union.mp ha with haf | hag
  · exact h.chord hK hinj hf hF hv hg hne he haf fun _ hx => hmin _ (mem_union_right _ hx)
  obtain ⟨H, hh, hc, hH⟩ := h.chord hK hinj hg hG hv' hf hne.symm he.symm hag
    fun _ hx => hmin _ (mem_union_left _ hx)
  rw [union_comm] at hh
  exact ⟨H, hh, hc.trans he.symm, hH⟩

/-- Main Theorem V(i) of arXiv:2607.21166. -/
theorem UnitInterval.chordal (h : UnitInterval K S) (hK : IsLowerSet K) :
    Chordal .emtander K S := by
  obtain ⟨l, hi, hl⟩ := h
  exact ⟨l, hi, hl.ordered hK⟩

/-- Main Theorem V(ii) of arXiv:2607.21166. -/
theorem Underclosed.chordal (h : Underclosed K S) (hK : IsLowerSet K) :
    Chordal .weak K S := by
  obtain ⟨l, hi, hl⟩ := h
  exact ⟨l, hi, hl.ordered hK hi⟩

end TopComb.SkeletonChordal
