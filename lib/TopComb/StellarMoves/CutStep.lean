module

public import TopComb.StellarMoves.HyperplaneCut
public import TopComb.Combinatorics.Pseudomanifold.Subdivision
public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.SideCollar
public import PaperLib.AlgebraicTopology.SimplicialComplex.PolytopeBarycentric
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Relabel

/-!
# Order complexes of cut polyhedral complexes

For a set `𝒞` of subsets of `E` the complex `PaperLib.faceOrderComplex 𝒞` has the finite nonempty
chains of `𝒞` with respect to inclusion as faces. For the cells of a polyhedral complex this is the
barycentric subdivision. This file shows that its stellar equivalence class does not change if the
polyhedral complex is cut by a hyperplane.

* `TopComb.StellarMoves.faceOrderComplex_union`: the order complex of the union of two families of
  pairwise comparable sets is the join.
* `TopComb.StellarMoves.stellarEquivalentUpToRelabeling_insert_split`: one member `c` of a family is
  replaced by two parts `p`, `n` and their common part `z`.
* `TopComb.StellarMoves.stellarEquivalentUpToRelabeling_cutComplex`: the order complex of the cells
  of a finite polyhedral complex and that of the complex cut by a hyperplane are stellar equivalent
  up to relabeling.
-/

@[expose] public section

open Set PreAbstractSimplicialComplex PaperLib

namespace TopComb.StellarMoves

/-! ### Order complexes of families of sets -/

section OrderComplex

variable {E : Type*} {A B 𝒞 : Set (Set E)} {σ : Finset (Set E)}

theorem mem_faceOrderComplex : σ ∈ faceOrderComplex 𝒞 ↔
    σ.Nonempty ∧ (∀ a ∈ σ, a ∈ 𝒞) ∧ ∀ a ∈ σ, ∀ b ∈ σ, a ⊆ b ∨ b ⊆ a := by
  rw [mem_faceOrderComplex_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h a ha b hb => ?_,
    fun h a ha b hb _ => h a ha b hb⟩)
  rcases eq_or_ne a b with rfl | hab
  · exact .inl Subset.rfl
  · exact h ha hb hab

@[simp]
theorem singleton_mem_faceOrderComplex {a : Set E} :
    ({a} : Finset (Set E)) ∈ faceOrderComplex 𝒞 ↔ a ∈ 𝒞 := by
  simp [mem_faceOrderComplex]

theorem faceOrderComplex_mono (h : A ⊆ B) : faceOrderComplex A ≤ faceOrderComplex B := by
  intro σ hσ
  have hσ := mem_faceOrderComplex.1 hσ
  exact mem_faceOrderComplex.2 ⟨hσ.1, fun a ha => h (hσ.2.1 a ha), hσ.2.2⟩

theorem faceOrderComplex_empty : faceOrderComplex (∅ : Set (Set E)) = ⊥ := by
  refine eq_bot_iff.2 fun σ hσ => ?_
  obtain ⟨⟨a, ha⟩, h, -⟩ := mem_faceOrderComplex.1 hσ
  exact absurd (h a ha) (notMem_empty a)

theorem faceOrderComplex_singleton (a : Set E) : faceOrderComplex {a} = point a := by
  classical
  rw [← simplex_singleton]
  refine SetLike.ext fun σ => ?_
  simp only [mem_faceOrderComplex, mem_simplex, mem_singleton_iff, Finset.subset_iff,
    Finset.mem_singleton]
  refine and_congr Iff.rfl ⟨fun h a ha => h.1 a ha, fun h => ⟨fun a ha => h a ha,
    fun x hx y hy => ?_⟩⟩
  rw [h x hx, h y hy]
  exact .inl Subset.rfl

theorem faceOrderComplex_pair [DecidableEq (Set E)] {a b : Set E} (hab : a ⊆ b) :
    faceOrderComplex {a, b} = simplex {a, b} := by
  refine SetLike.ext fun σ => ?_
  simp only [mem_faceOrderComplex, mem_simplex, mem_insert_iff, mem_singleton_iff,
    Finset.subset_iff, Finset.mem_singleton, Finset.mem_insert]
  refine and_congr Iff.rfl ⟨fun h a ha => h.1 a ha, fun h => ⟨fun a ha => h a ha,
    fun x hx y hy => ?_⟩⟩
  rcases h x hx with rfl | rfl <;> rcases h y hy with rfl | rfl <;> simp [hab]

/-- The order complex of the union of two families with comparable members is the join. -/
theorem faceOrderComplex_union [DecidableEq (Set E)] (h : ∀ a ∈ A, ∀ b ∈ B, a ⊆ b ∨ b ⊆ a) :
    faceOrderComplex (A ∪ B) = disjJoin (faceOrderComplex A) (faceOrderComplex B) := by
  classical
  refine SetLike.ext fun σ => ?_
  rw [mem_disjJoin_iff]
  constructor
  · intro hσ
    rw [mem_faceOrderComplex] at hσ
    obtain ⟨hne, hAB, hch⟩ := hσ
    by_cases h1 : (σ.filter (· ∈ A)).Nonempty
    · have hα : σ.filter (· ∈ A) ∈ faceOrderComplex A := mem_faceOrderComplex.2
        ⟨h1, fun a ha => (Finset.mem_filter.1 ha).2, fun a ha b hb =>
          hch a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1⟩
      by_cases h2 : (σ.filter (· ∉ A)).Nonempty
      · refine .inr (.inr ⟨_, hα, σ.filter (· ∉ A), mem_faceOrderComplex.2 ⟨h2, fun a ha => ?_,
          fun a ha b hb => hch a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1⟩,
          Finset.filter_union_filter_not_eq _ _⟩)
        exact (hAB a (Finset.mem_filter.1 ha).1).resolve_left (Finset.mem_filter.1 ha).2
      · refine .inl ?_
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h2
        exact mem_faceOrderComplex.2 ⟨hne, fun a ha => not_not.1 (h2 ha), hch⟩
    · refine .inr (.inl ?_)
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h1
      exact mem_faceOrderComplex.2 ⟨hne, fun a ha => (hAB a ha).resolve_left (h1 ha), hch⟩
  · rintro (hσ | hσ | ⟨α, hα, β, hβ, rfl⟩)
    · exact faceOrderComplex_mono subset_union_left hσ
    · exact faceOrderComplex_mono subset_union_right hσ
    · rw [mem_faceOrderComplex] at hα hβ ⊢
      refine ⟨hα.1.mono Finset.subset_union_left, fun a ha => ?_, fun a ha b hb => ?_⟩
      · exact (Finset.mem_union.1 ha).imp (hα.2.1 a) (hβ.2.1 a)
      · rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
        · exact hα.2.2 a ha b hb
        · exact h a (hα.2.1 a ha) b (hβ.2.1 b hb)
        · exact (h b (hα.2.1 b hb) a (hβ.2.1 a ha)).symm
        · exact hβ.2.2 a ha b hb

/-- A map that preserves and reflects inclusions of members of a family maps the order complex to
the order complex of the image. -/
theorem map_faceOrderComplex {F : Type*} [DecidableEq (Set F)] {f : Set E → Set F}
    (hf : ∀ a ∈ A, ∀ b ∈ A, f a ⊆ f b ↔ a ⊆ b) :
    (faceOrderComplex A).map f = faceOrderComplex (f '' A) := by
  classical
  refine SetLike.ext fun σ => ?_
  rw [mem_map_iff]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    rw [mem_faceOrderComplex] at hτ ⊢
    refine ⟨hτ.1.image f, ?_, ?_⟩
    · simp only [Finset.mem_image]
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨a, hτ.2.1 a ha, rfl⟩
    · simp only [Finset.mem_image]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [hf a (hτ.2.1 a ha) b (hτ.2.1 b hb), hf b (hτ.2.1 b hb) a (hτ.2.1 a ha)]
      exact hτ.2.2 a ha b hb
  · intro hσ
    rw [mem_faceOrderComplex] at hσ
    choose! g hgA hg using hσ.2.1
    have hfg : (σ.image g).image f = σ := by
      rw [Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := σ)]
      exact Finset.image_congr fun a ha => hg a ha
    refine ⟨σ.image g, mem_faceOrderComplex.2 ⟨hσ.1.image g, ?_, ?_⟩, hfg⟩
    · simp only [Finset.mem_image]
      rintro _ ⟨a, ha, rfl⟩
      exact hgA a ha
    · simp only [Finset.mem_image]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [← hf _ (hgA a ha) _ (hgA b hb), ← hf _ (hgA b hb) _ (hgA a ha), hg a ha, hg b hb]
      exact hσ.2.2 a ha b hb

theorem map_sup_eq {ι κ : Type*} [DecidableEq κ] (K L : PreAbstractSimplicialComplex ι)
    (f : ι → κ) :
    (K ⊔ L).map f = K.map f ⊔ L.map f := by
  refine SetLike.ext fun σ => ?_
  simp only [mem_map_iff, mem_sup, or_and_right, exists_or]

end OrderComplex

/-! ### Splitting one member of a family -/

section Split

variable {E : Type*} [Infinite (Set E)] {𝒜 : Set (Set E)} {c p n z : Set E}

/-- **Splitting a cell.** A member `c` of a family of sets is replaced by two parts `p`, `n` with
common part `z`. If the chains below `p` form a combinatorial ball with the chains below `z` as its
boundary, then the order complexes are stellar equivalent up to relabeling. -/
theorem stellarEquivalentUpToRelabeling_insert_split (hfin : 𝒜.Finite) (hpc : p ⊆ c) (hnc : n ⊆ c)
    (hzp : z ⊆ p) (hzn : z ⊆ n) (hpn : ¬ p ⊆ n) (hnp : ¬ n ⊆ p)
    (hc : c ∉ 𝒜) (hp : p ∉ 𝒜) (hn : n ∉ 𝒜) (hz : z ∉ 𝒜)
    (hdown : ∀ d ∈ 𝒜, d ⊆ c → d ⊆ p ∨ d ⊆ n) (hup : ∀ d ∈ 𝒜, z ⊆ d → c ⊆ d)
    (hmeet : ∀ d ∈ 𝒜, d ⊆ p → d ⊆ n → d ⊆ z) {m : ℕ}
    (hball : IsCombinatorialBall (faceOrderComplex {d ∈ 𝒜 | d ⊆ p}) m)
    (hbd : ballBoundary (faceOrderComplex {d ∈ 𝒜 | d ⊆ p}) m = faceOrderComplex {d ∈ 𝒜 | d ⊆ z}) :
    StellarEquivalentUpToRelabeling (faceOrderComplex (𝒜 ∪ {c}))
      (faceOrderComplex (𝒜 ∪ {p, n, z})) := by
  classical
  have hcp : c ≠ p := fun h => hnp (h ▸ hnc)
  have hcn : c ≠ n := fun h => hpn (h ▸ hpc)
  have hpn' : p ≠ n := fun h => hpn h.subset
  have hzp' : z ≠ p := fun h => hpn (h ▸ hzn)
  have hzn' : z ≠ n := fun h => hnp (h ▸ hzp)
  have hzc : z ≠ c := fun h => hnp (hnc.trans (h ▸ hzp))
  set U : Set (Set E) := {d ∈ 𝒜 | c ⊆ d} with hU
  set P : Set (Set E) := {d ∈ 𝒜 | d ⊆ p} with hP
  set N : Set (Set E) := {d ∈ 𝒜 | d ⊆ n} with hN
  set Z : Set (Set E) := {d ∈ 𝒜 | d ⊆ z} with hZ
  have hUA : U ⊆ 𝒜 := sep_subset _ _
  have hPA : P ⊆ 𝒜 := sep_subset _ _
  have hNA : N ⊆ 𝒜 := sep_subset _ _
  have hZA : Z ⊆ 𝒜 := sep_subset _ _
  -- the joins as order complexes
  have jP (w : Set E) (hw : p ⊆ w) (hwc : w ⊆ c) :
      disjJoin (faceOrderComplex U) (disjJoin (point w) (faceOrderComplex P)) =
        faceOrderComplex (U ∪ ({w} ∪ P)) := by
    rw [faceOrderComplex_union, faceOrderComplex_union, faceOrderComplex_singleton]
    · rintro a rfl b hb
      exact .inr (hb.2.trans hw)
    · rintro a ha b (rfl | hb)
      exacts [.inr (hwc.trans ha.2), .inr ((hb.2.trans hpc).trans ha.2)]
  have jZ : disjJoin (faceOrderComplex U) (disjJoin (simplex {p, c}) (faceOrderComplex Z)) =
      faceOrderComplex (U ∪ ({p, c} ∪ Z)) := by
    rw [faceOrderComplex_union, faceOrderComplex_union, faceOrderComplex_pair hpc]
    · rintro a (rfl | rfl) b hb
      exacts [.inr (hb.2.trans hzp), .inr (hb.2.trans (hzp.trans hpc))]
    · rintro a ha b ((rfl | rfl) | hb)
      exacts [.inr (hpc.trans ha.2), .inr ha.2, .inr ((hb.2.trans (hzp.trans hpc)).trans ha.2)]
  -- the first complex
  have e0 : faceOrderComplex (𝒜 ∪ {c}) =
      (faceOrderComplex 𝒜 ⊔ faceOrderComplex (U ∪ ({c} ∪ N))) ⊔
        faceOrderComplex (U ∪ ({c} ∪ P)) := by
    apply le_antisymm
    · intro σ hσ
      obtain ⟨hne, hmem, hch⟩ := mem_faceOrderComplex.1 hσ
      by_cases hcσ : c ∈ σ
      · -- the members of `σ` below `c` lie all in `p` or all in `n`
        by_cases hall : ∀ a ∈ σ, a ∈ 𝒜 → a ⊆ c → a ⊆ n
        · refine .inl (.inr (mem_faceOrderComplex.2 ⟨hne, fun a ha => ?_, hch⟩))
          rcases hmem a ha with h | h
          · rcases hch a ha c hcσ with h' | h'
            · exact .inr (.inr ⟨h, hall a ha h h'⟩)
            · exact .inl ⟨h, h'⟩
          · exact .inr (.inl h)
        · push Not at hall
          obtain ⟨b, hb, hbA, hbc, hbn⟩ := hall
          have hbp := (hdown b hbA hbc).resolve_right hbn
          refine .inr (mem_faceOrderComplex.2 ⟨hne, fun a ha => ?_, hch⟩)
          rcases hmem a ha with h | h
          · rcases hch a ha c hcσ with h' | h'
            · refine .inr (.inr ⟨h, ?_⟩)
              rcases hdown a h h' with h'' | h''
              · exact h''
              · rcases hch a ha b hb with h3 | h3
                · exact h3.trans hbp
                · exact absurd (h3.trans h'') hbn
            · exact .inl ⟨h, h'⟩
          · exact .inr (.inl h)
      · exact .inl (.inl (mem_faceOrderComplex.2 ⟨hne, fun a ha => (hmem a ha).resolve_right
          (fun h => hcσ (h ▸ ha)), hch⟩))
    · refine sup_le (sup_le (faceOrderComplex_mono subset_union_left) ?_) ?_
      · refine faceOrderComplex_mono (union_subset (hUA.trans subset_union_left)
          (union_subset subset_union_right (hNA.trans subset_union_left)))
      · refine faceOrderComplex_mono (union_subset (hUA.trans subset_union_left)
          (union_subset subset_union_right (hPA.trans subset_union_left)))
  -- the collar move
  have hfinF : (faceOrderComplex 𝒜 ⊔ faceOrderComplex (U ∪ ({c} ∪ N))).faces.Finite := by
    refine (finite_faces_faceOrderComplex (𝒞 := 𝒜 ∪ {c}) (hfin.union (finite_singleton c))).subset
      ?_
    rw [e0]
    exact fun σ hσ => .inl hσ
  have step1 := sideCollar_stellarEquivalent (K₁ := faceOrderComplex U)
    (Fixed := faceOrderComplex 𝒜 ⊔ faceOrderComplex (U ∪ ({c} ∪ N))) (w := c) (q := p) hball hfinF
    (finite_faces_faceOrderComplex (hfin.subset hUA))
    (by
      rw [← faceOrderComplex_union (fun a ha b hb => .inr ((hb.2.trans hpc).trans ha.2))]
      exact (faceOrderComplex_mono (union_subset hUA hPA)).trans le_sup_left)
    (by
      refine eq_bot_iff.2 fun σ hσ => ?_
      obtain ⟨⟨a, ha⟩, h1, -⟩ := mem_faceOrderComplex.1 hσ.1
      have h2 := (mem_faceOrderComplex.1 hσ.2).2.1 a ha
      exact absurd (hnc.trans ((h1 a ha).2.trans h2.2)) hnp)
    (by
      rw [mem_sup, singleton_mem_faceOrderComplex, singleton_mem_faceOrderComplex]
      exact fun h => h.elim (fun h => hc h.1) (fun h => hc h.1))
    (by
      simp only [mem_sup, singleton_mem_faceOrderComplex]
      rintro ((h | h | h | h) | h)
      exacts [hp h, hp h.1, hcp.symm h, hp h.1, hp h.1])
    hcp
    (by
      intro τ hτ hins
      rw [hbd]
      obtain ⟨hne, hτP, hch⟩ := mem_faceOrderComplex.1 hτ
      refine mem_faceOrderComplex.2 ⟨hne, fun a ha => ⟨(hτP a ha).1, ?_⟩, hch⟩
      refine hmeet a (hτP a ha).1 (hτP a ha).2 ?_
      rcases mem_sup.1 hins with h | h
      · exact absurd ((mem_faceOrderComplex.1 h).2.1 c (Finset.mem_insert_self _ _)) hc
      · rcases (mem_faceOrderComplex.1 h).2.1 a (Finset.mem_insert_of_mem ha) with h' | h' | h'
        · exact absurd (hnc.trans (h'.2.trans (hτP a ha).2)) hnp
        · exact absurd ((hnc.trans (h' : a = c).ge).trans (hτP a ha).2) hnp
        · exact h'.2)
  rw [hbd, disjJoin_sup_right, jP c hpc Subset.rfl, jP p Subset.rfl hpc, jZ, ← e0] at step1
  set X := faceOrderComplex 𝒜 ⊔ faceOrderComplex (U ∪ ({c} ∪ N)) ⊔
    (faceOrderComplex (U ∪ ({p} ∪ P)) ⊔ faceOrderComplex (U ∪ ({p, c} ∪ Z))) with hX
  -- the subdivision of the edge `{p, c}`
  have hedge : ({p, c} : Finset (Set E)) ∈ X := by
    refine .inr (.inr (mem_faceOrderComplex.2 ⟨by simp, ?_, ?_⟩))
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      exact .inr (.inl ha)
    · intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hpc]
  have hzX : ({z} : Finset (Set E)) ∉ X := by
    simp only [hX, mem_sup, singleton_mem_faceOrderComplex]
    rintro ((h | h | h | h) | (h | h | h) | (h | (h | h) | h))
    exacts [hz h, hz h.1, hzc h, hz h.1, hz h.1, hzp' h, hz h.1, hz h.1, hzp' h, hzc h, hz h.1]
  have step2 := step1.trans (stellarEquivalent_stellarSubdivision hedge hzX)
  have e2 : stellarSubdivision X {p, c} z =
      ((faceOrderComplex 𝒜 ⊔ faceOrderComplex (U ∪ ({c} ∪ N))) ⊔
        faceOrderComplex (U ∪ ({p} ∪ P))) ⊔
        (faceOrderComplex (U ∪ ({z, p} ∪ Z)) ⊔ faceOrderComplex (U ∪ ({z, c} ∪ Z))) := by
    refine SetLike.ext fun σ => ?_
    rw [mem_stellarSubdivision_iff]
    constructor
    · rintro (⟨hzσ, hσ, hpcσ⟩ | ⟨hzσ, hpcσ, hσ⟩)
      · rcases hσ with (h | h) | (h | h)
        · exact .inl (.inl (.inl h))
        · exact .inl (.inl (.inr h))
        · exact .inl (.inr h)
        · obtain ⟨hne, hmem, hch⟩ := mem_faceOrderComplex.1 h
          by_cases hpσ : p ∈ σ
          · have hcσ : c ∉ σ := fun h => hpcσ (by simp [Finset.insert_subset_iff, hpσ, h])
            refine .inl (.inr (mem_faceOrderComplex.2 ⟨hne, fun a ha => ?_, hch⟩))
            rcases hmem a ha with h | (h | h) | h
            · exact .inl h
            · exact .inr (.inl h)
            · exact absurd ((h : a = c) ▸ ha) hcσ
            · exact .inr (.inr ⟨h.1, h.2.trans hzp⟩)
          · refine .inl (.inl (.inr (mem_faceOrderComplex.2 ⟨hne, fun a ha => ?_, hch⟩)))
            rcases hmem a ha with h | (h | h) | h
            · exact .inl h
            · exact absurd ((h : a = p) ▸ ha) hpσ
            · exact .inr (.inl h)
            · exact .inr (.inr ⟨h.1, h.2.trans hzn⟩)
      · -- the big face lies in the last piece
        have hbig : σ.erase z ∪ {p, c} ∈ faceOrderComplex (U ∪ ({p, c} ∪ Z)) := by
          have h1 : p ∈ σ.erase z ∪ {p, c} := by simp
          have h2 : c ∈ σ.erase z ∪ {p, c} := by simp
          rcases hσ with (h | h) | (h | h)
          · exact absurd ((mem_faceOrderComplex.1 h).2.1 p h1) hp
          · rcases (mem_faceOrderComplex.1 h).2.1 p h1 with h' | h' | h'
            exacts [absurd h'.1 hp, absurd h'.symm hcp, absurd h'.1 hp]
          · rcases (mem_faceOrderComplex.1 h).2.1 c h2 with h' | h' | h'
            exacts [absurd h'.1 hc, absurd h' hcp, absurd h'.1 hc]
          · exact h
        obtain ⟨-, hmem, hch⟩ := mem_faceOrderComplex.1 hbig
        have hσ' : ∀ a ∈ σ, a = z ∨ a ∈ σ.erase z ∪ {p, c} := fun a ha => by
          by_cases h : a = z <;> simp [h, ha]
        have hzc' : ∀ a ∈ σ.erase z ∪ {p, c}, a ⊆ z ∨ z ⊆ a := by
          intro a ha
          rcases hmem a ha with h | (h | h) | h
          · exact .inr ((hzp.trans hpc).trans h.2)
          · exact .inr (hzp.trans (h : a = p).ge)
          · exact .inr ((hzp.trans hpc).trans (h : a = c).ge)
          · exact .inl h.2
        have hchσ : ∀ a ∈ σ, ∀ b ∈ σ, a ⊆ b ∨ b ⊆ a := by
          intro a ha b hb
          rcases hσ' a ha with rfl | ha <;> rcases hσ' b hb with rfl | hb
          · exact .inl Subset.rfl
          · exact (hzc' b hb).symm
          · exact hzc' a ha
          · exact hch a ha b hb
        by_cases hpσ : p ∈ σ
        · have hcσ : c ∉ σ := fun h => hpcσ (by
            simp [Finset.insert_subset_iff, hpσ, h, hzp'.symm, hzc.symm])
          refine .inr (.inl (mem_faceOrderComplex.2 ⟨⟨z, hzσ⟩, fun a ha => ?_, hchσ⟩))
          rcases hσ' a ha with rfl | ha'
          · exact .inr (.inl (.inl rfl))
          rcases hmem a ha' with h | (h | h) | h
          · exact .inl h
          · exact .inr (.inl (.inr h))
          · exact absurd ((h : a = c) ▸ ha) hcσ
          · exact .inr (.inr h)
        · refine .inr (.inr (mem_faceOrderComplex.2 ⟨⟨z, hzσ⟩, fun a ha => ?_, hchσ⟩))
          rcases hσ' a ha with rfl | ha'
          · exact .inr (.inl (.inl rfl))
          rcases hmem a ha' with h | (h | h) | h
          · exact .inl h
          · exact absurd ((h : a = p) ▸ ha) hpσ
          · exact .inr (.inl (.inr h))
          · exact .inr (.inr h)
    · -- faces without `z` and faces with `z`
      have key : ∀ w, w = p ∨ w = c → σ ∈ faceOrderComplex (U ∪ ({z, w} ∪ Z)) → z ∈ σ →
          ¬ {p, c} ⊆ σ.erase z ∧ σ.erase z ∪ {p, c} ∈ X := by
        intro w hw h hzσ
        obtain ⟨-, hmem, hch⟩ := mem_faceOrderComplex.1 h
        have hwc : w ⊆ c := by rcases hw with rfl | rfl <;> simp [hpc]
        have hzw : z ⊆ w := by rcases hw with rfl | rfl <;> [exact hzp; exact hzp.trans hpc]
        constructor
        · intro hsub
          simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_erase]
            at hsub
          have aux : ∀ a ∈ σ, a ∉ 𝒜 → a ≠ z → a = w := by
            intro a ha ha1 ha2
            rcases hmem a ha with h | (h | h) | h
            exacts [absurd h.1 ha1, absurd h ha2, h, absurd h.1 ha1]
          exact hcp ((aux c hsub.2.2 hc hsub.2.1).trans (aux p hsub.1.2 hp hsub.1.1).symm)
        · refine .inr (.inr (mem_faceOrderComplex.2 ⟨by simp, ?_, ?_⟩))
          · intro a ha
            simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
              Finset.mem_singleton] at ha
            rcases ha with ⟨haz, ha⟩ | ha
            · rcases hmem a ha with h | (h | h) | h
              · exact .inl h
              · exact absurd h haz
              · exact .inr (.inl ((h : a = w) ▸ hw))
              · exact .inr (.inr h)
            · exact .inr (.inl ha)
          · have hcomp : ∀ a ∈ σ, a ≠ z → ∀ b, b = p ∨ b = c → a ⊆ b ∨ b ⊆ a := by
              intro a ha haz b hb
              have hbc : b ⊆ c := by rcases hb with rfl | rfl <;> simp [hpc]
              have hzb : z ⊆ b := by rcases hb with rfl | rfl <;> [exact hzp; exact hzp.trans hpc]
              rcases hmem a ha with h | (h | h) | h
              · exact .inr (hbc.trans h.2)
              · exact absurd h haz
              · obtain rfl : a = w := h
                rcases hw with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hpc]
              · exact .inl (h.2.trans hzb)
            intro a ha b hb
            simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
              Finset.mem_singleton] at ha hb
            rcases ha with ⟨haz, ha⟩ | ha <;> rcases hb with ⟨hbz, hb⟩ | hb
            · exact hch a ha b hb
            · exact hcomp a ha haz b hb
            · exact (hcomp b hb hbz a ha).symm
            · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hpc]
      have nz : ∀ S : Set (Set E), z ∉ S → σ ∈ faceOrderComplex S → z ∉ σ :=
        fun S hS h h' => hS ((mem_faceOrderComplex.1 h).2.1 z h')
      have npc : ∀ S : Set (Set E), (p ∉ S ∨ c ∉ S) → σ ∈ faceOrderComplex S → ¬ {p, c} ⊆ σ := by
        intro S hS h hsub
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
        exact hS.elim (fun hS => hS ((mem_faceOrderComplex.1 h).2.1 p hsub.1))
          (fun hS => hS ((mem_faceOrderComplex.1 h).2.1 c hsub.2))
      rintro (((h | h) | h) | (h | h))
      · exact .inl ⟨nz _ hz h, .inl (.inl h), npc _ (.inl hp) h⟩
      · refine .inl ⟨nz _ ?_ h, .inl (.inr h), npc _ (.inl ?_) h⟩
        · rintro (h | h | h)
          exacts [hz h.1, hzc h, hz h.1]
        · rintro (h | h | h)
          exacts [hp h.1, hcp.symm h, hp h.1]
      · refine .inl ⟨nz _ ?_ h, .inr (.inl h), npc _ (.inr ?_) h⟩
        · rintro (h | h | h)
          exacts [hz h.1, hzp' h, hz h.1]
        · rintro (h | h | h)
          exacts [hc h.1, hcp h, hc h.1]
      · by_cases hzσ : z ∈ σ
        · exact .inr ⟨hzσ, key p (.inl rfl) h hzσ⟩
        · obtain ⟨hne, hmem, hch⟩ := mem_faceOrderComplex.1 h
          have h' : σ ∈ faceOrderComplex (U ∪ ({p, c} ∪ Z)) := by
            refine mem_faceOrderComplex.2 ⟨hne, fun a ha => ?_, hch⟩
            rcases hmem a ha with h | (h | h) | h
            exacts [.inl h, absurd ((h : a = z) ▸ ha) hzσ, .inr (.inl (.inl h)), .inr (.inr h)]
          refine .inl ⟨hzσ, .inr (.inr h'), npc _ (.inr ?_) h⟩
          rintro (h | (h | h) | h)
          exacts [hc h.1, hzc h.symm, hcp h, hc h.1]
      · by_cases hzσ : z ∈ σ
        · exact .inr ⟨hzσ, key c (.inr rfl) h hzσ⟩
        · obtain ⟨hne, hmem, hch⟩ := mem_faceOrderComplex.1 h
          have h' : σ ∈ faceOrderComplex (U ∪ ({p, c} ∪ Z)) := by
            refine mem_faceOrderComplex.2 ⟨hne, fun a ha => ?_, hch⟩
            rcases hmem a ha with h | (h | h) | h
            exacts [.inl h, absurd ((h : a = z) ▸ ha) hzσ, .inr (.inl (.inr h)), .inr (.inr h)]
          refine .inl ⟨hzσ, .inr (.inr h'), npc _ (.inl ?_) h⟩
          rintro (h | (h | h) | h)
          exacts [hp h.1, hzp' h.symm, hcp.symm h, hp h.1]
  -- the second complex
  have e3 : faceOrderComplex (𝒜 ∪ {p, n, z}) =
      ((faceOrderComplex 𝒜 ⊔ faceOrderComplex (U ∪ ({n} ∪ N))) ⊔
        faceOrderComplex (U ∪ ({p} ∪ P))) ⊔
        (faceOrderComplex (U ∪ ({z, p} ∪ Z)) ⊔ faceOrderComplex (U ∪ ({z, n} ∪ Z))) := by
    apply le_antisymm
    · intro σ hσ
      obtain ⟨hne, hmem, hch⟩ := mem_faceOrderComplex.1 hσ
      by_cases hzσ : z ∈ σ
      · have hA : ∀ a ∈ σ, a ∈ 𝒜 → a ∈ U ∨ a ∈ Z := fun a ha h =>
          (hch a ha z hzσ).symm.imp (fun h' => ⟨h, hup a h h'⟩) fun h' => ⟨h, h'⟩
        by_cases hpσ : p ∈ σ
        · refine .inr (.inl (mem_faceOrderComplex.2 ⟨hne, fun a ha => ?_, hch⟩))
          rcases hmem a ha with h | h | h | h
          · exact (hA a ha h).imp_right .inr
          · exact .inr (.inl (.inr h))
          · obtain rfl : a = n := h
            exact ((hch p hpσ a ha).elim hpn hnp).elim
          · exact .inr (.inl (.inl h))
        · refine .inr (.inr (mem_faceOrderComplex.2 ⟨hne, fun a ha => ?_, hch⟩))
          rcases hmem a ha with h | h | h | h
          · exact (hA a ha h).imp_right .inr
          · exact absurd ((h : a = p) ▸ ha) hpσ
          · exact .inr (.inl (.inr h))
          · exact .inr (.inl (.inl h))
      · by_cases hpσ : p ∈ σ
        · refine .inl (.inr (mem_faceOrderComplex.2 ⟨hne, fun a ha => ?_, hch⟩))
          rcases hmem a ha with h | h | h | h
          · exact (hch p hpσ a ha).imp (fun h' => ⟨h, hup a h (hzp.trans h')⟩)
              fun h' => .inr ⟨h, h'⟩
          · exact .inr (.inl h)
          · obtain rfl : a = n := h
            exact ((hch p hpσ a ha).elim hpn hnp).elim
          · exact absurd ((h : a = z) ▸ ha) hzσ
        · by_cases hnσ : n ∈ σ
          · refine .inl (.inl (.inr (mem_faceOrderComplex.2 ⟨hne, fun a ha => ?_, hch⟩)))
            rcases hmem a ha with h | h | h | h
            · exact (hch n hnσ a ha).imp (fun h' => ⟨h, hup a h (hzn.trans h')⟩)
                fun h' => .inr ⟨h, h'⟩
            · exact absurd ((h : a = p) ▸ ha) hpσ
            · exact .inr (.inl h)
            · exact absurd ((h : a = z) ▸ ha) hzσ
          · refine .inl (.inl (.inl (mem_faceOrderComplex.2 ⟨hne, fun a ha => ?_, hch⟩)))
            rcases hmem a ha with h | h | h | h
            exacts [h, absurd ((h : a = p) ▸ ha) hpσ, absurd ((h : a = n) ▸ ha) hnσ,
              absurd ((h : a = z) ▸ ha) hzσ]
    · refine sup_le (sup_le (sup_le (faceOrderComplex_mono subset_union_left) ?_) ?_) (sup_le ?_ ?_)
      all_goals
        refine faceOrderComplex_mono ?_
        rintro a (h | h | h)
      · exact .inl h.1
      · exact .inr (.inr (.inl h))
      · exact .inl h.1
      · exact .inl h.1
      · exact .inr (.inl h)
      · exact .inl h.1
      · exact .inl h.1
      · exact .inr (h.elim (fun h => .inr (.inr h)) .inl)
      · exact .inl h.1
      · exact .inl h.1
      · exact .inr (h.elim (fun h => .inr (.inr h)) fun h => .inr (.inl h))
      · exact .inl h.1
  -- the exchange of `c` and `n`
  let f : Set E → Set E := fun a => Equiv.swap c n a
  have hfc : f c = n := Equiv.swap_apply_left _ _
  have hfix : ∀ a, a ≠ c → a ≠ n → f a = a := fun a h1 h2 => Equiv.swap_apply_of_ne_of_ne h1 h2
  have hfA : ∀ a ∈ 𝒜, f a = a := fun a ha =>
    hfix a (fun h => hc (h ▸ ha)) (fun h => hn (h ▸ ha))
  have hfp : f p = p := hfix p hcp.symm hpn'
  have hfz : f z = z := hfix z hzc hzn'
  have mapeq : ∀ S : Set (Set E), (∀ a ∈ S, f a = a) →
      (faceOrderComplex S).map f = faceOrderComplex S := by
    intro S hS
    rw [map_faceOrderComplex (fun a ha b hb => by rw [hS a ha, hS b hb])]
    congr 1
    ext a
    exact ⟨fun ⟨b, hb, hba⟩ => by rw [← hba, hS b hb]; exact hb, fun ha => ⟨a, ha, hS a ha⟩⟩
  have mapc : ∀ S T : Set (Set E), (∀ a ∈ S, f a = a) → (∀ a ∈ S, a ⊆ n ∨ c ⊆ a) →
      S ∪ {n} = T → (faceOrderComplex (S ∪ {c})).map f = faceOrderComplex T := by
    rintro S T hS hSn rfl
    have hSc : ∀ a ∈ S, a ≠ c ∧ a ≠ n := by
      intro a ha
      constructor
      · rintro rfl
        exact hcn ((hS _ ha).symm.trans hfc)
      · rintro rfl
        exact hcn ((Equiv.swap_apply_right c a).symm.trans (hS _ ha))
    rw [map_faceOrderComplex]
    · congr 1
      rw [image_union, image_singleton, hfc]
      congr 1
      ext a
      exact ⟨fun ⟨b, hb, hba⟩ => by rw [← hba, hS b hb]; exact hb, fun ha => ⟨a, ha, hS a ha⟩⟩
    · rintro a (ha | rfl) b (hb | rfl)
      · rw [hS a ha, hS b hb]
      · rw [hS a ha, hfc]
        refine ⟨fun h => h.trans hnc, fun h => (hSn a ha).resolve_right fun h' => ?_⟩
        exact (hSc a ha).1 (h.antisymm h')
      · rw [hS b hb, hfc]
        refine ⟨fun h => (hSn b hb).resolve_left fun h' => ?_, fun h => hnc.trans h⟩
        exact (hSc b hb).2 (h'.antisymm h)
      · simp
  have hUf : ∀ a ∈ U, f a = a := fun a ha => hfA a ha.1
  have e4 : (stellarSubdivision X {p, c} z).map f = faceOrderComplex (𝒜 ∪ {p, n, z}) := by
    rw [e2, e3]
    simp only [map_sup_eq]
    rw [mapeq 𝒜 hfA, mapeq (U ∪ ({p} ∪ P)), mapeq (U ∪ ({z, p} ∪ Z))]
    · rw [show U ∪ ({c} ∪ N) = (U ∪ N) ∪ {c} by ext; simp,
        show U ∪ ({z, c} ∪ Z) = (U ∪ {z} ∪ Z) ∪ {c} by ext; simp; tauto,
        mapc (U ∪ N) (U ∪ ({n} ∪ N)), mapc (U ∪ {z} ∪ Z) (U ∪ ({z, n} ∪ Z))]
      · rintro a ((h | h) | h)
        exacts [hUf a h, (h : a = z) ▸ hfz, hfA a h.1]
      · rintro a ((h | h) | h)
        exacts [.inr h.2, .inl ((h : a = z).subset.trans hzn), .inl (h.2.trans hzn)]
      · ext; simp; tauto
      · rintro a (h | h)
        exacts [hUf a h, hfA a h.1]
      · rintro a (h | h)
        exacts [.inr h.2, .inl h.2]
      · ext; simp
    · rintro a (h | (h | h) | h)
      exacts [hUf a h, (h : a = z) ▸ hfz, (h : a = p) ▸ hfp, hfA a h.1]
    · rintro a (h | h | h)
      exacts [hUf a h, (h : a = p) ▸ hfp, hfA a h.1]
  rw [← e4]
  exact step2.stellarEquivalentUpToRelabeling.trans
    (stellarEquivalentUpToRelabeling_map_self (Equiv.swap c n).injective)

end Split

/-! ### The steps of a hyperplane cut -/

section Hyperplane

variable {E : Type*}

theorem deletion_faceOrderComplex {S : Set (Set E)} {z : Set E} :
    deletion (faceOrderComplex S) {z} = faceOrderComplex (S \ {z}) := by
  refine SetLike.ext fun σ => ?_
  rw [mem_deletion, mem_faceOrderComplex, mem_faceOrderComplex, Finset.singleton_subset_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨h1, fun a ha => ⟨h2 a ha, fun h => h4 ((h : a = z) ▸ ha)⟩, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, fun a ha => (h2 a ha).1, h3⟩, fun h => (h2 z h).2 rfl⟩

theorem link_faceOrderComplex [DecidableEq (Set E)] {S : Set (Set E)} {z : Set E} (hz : z ∈ S) :
    link (faceOrderComplex S) {z} = faceOrderComplex {d ∈ S | d ≠ z ∧ (d ⊆ z ∨ z ⊆ d)} := by
  refine SetLike.ext fun σ => ?_
  rw [mem_link, Finset.disjoint_singleton_right]
  constructor
  · rintro ⟨h, hzσ, h'⟩
    obtain ⟨h1, h2, h3⟩ := mem_faceOrderComplex.1 h
    obtain ⟨-, -, h6⟩ := mem_faceOrderComplex.1 h'
    exact mem_faceOrderComplex.2 ⟨h1, fun a ha => ⟨h2 a ha, fun h => hzσ (h ▸ ha),
      h6 a (by simp [ha]) z (by simp)⟩, h3⟩
  · intro h
    obtain ⟨h1, h2, h3⟩ := mem_faceOrderComplex.1 h
    refine ⟨mem_faceOrderComplex.2 ⟨h1, fun a ha => (h2 a ha).1, h3⟩, fun h => (h2 z h).2.1 rfl,
      mem_faceOrderComplex.2 ⟨by simp, fun a ha => ?_, fun a ha b hb => ?_⟩⟩
    · rcases Finset.mem_union.1 ha with ha | ha
      · exact (h2 a ha).1
      · exact Finset.mem_singleton.1 ha ▸ hz
    · rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
      · exact h3 a ha b hb
      · exact Finset.mem_singleton.1 hb ▸ (h2 a ha).2.2
      · exact Finset.mem_singleton.1 ha ▸ (h2 b hb).2.2.symm
      · rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]
        exact .inl Subset.rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {h : E →ᴬ[ℝ] ℝ} {Γ : GeometricPolyhedralComplex E} {c d : Set E} {U : Set (Set E)}

omit [FiniteDimensional ℝ E] in
theorem not_isCut_half : ¬ IsCut h (half h c) := by
  rintro ⟨-, y, hy, hy0⟩
  exact absurd hy.2 (not_le.2 hy0)

omit [FiniteDimensional ℝ E] in
theorem not_isCut_part (hd : d = half h c ∨ d = half (-h) c ∨ d = wall h c) : ¬ IsCut h d := by
  rcases hd with rfl | rfl | rfl
  · exact not_isCut_half
  · exact fun h' => not_isCut_half (isCut_neg.2 h')
  · exact fun h' => not_isCut_half (h'.mono wall_subset_half)

theorem isPolytope_part (hc : c ∈ cutCells h Γ)
    (hd : d = half h c ∨ d = half (-h) c ∨ d = wall h c) : Convex.IsPolytope d := by
  rcases hd with rfl | rfl | rfl
  exacts [isPolytope_half hc, isPolytope_half (mem_cutCells_neg.2 hc), isPolytope_wall hc]

theorem nonempty_part (hc : c ∈ cutCells h Γ)
    (hd : d = half h c ∨ d = half (-h) c ∨ d = wall h c) : d.Nonempty := by
  rcases hd with rfl | rfl | rfl
  exacts [(nonempty_wall hc).mono wall_subset_half,
    (nonempty_wall (mem_cutCells_neg.2 hc)).mono wall_subset_half, nonempty_wall hc]

/-- A cell of `Γ` that contains a part of a cut cell `c` contains `c`. -/
theorem subset_of_part_subset (hc : c ∈ cutCells h Γ)
    (hd : d = half h c ∨ d = half (-h) c ∨ d = wall h c) {p : Set E} (hp : p ∈ Γ.cells)
    (hdp : d ⊆ p) : c ⊆ p := by
  obtain ⟨x, hx⟩ := (nonempty_part hc hd).intrinsicInterior (isPolytope_part hc hd).convex
  have hconv := cell_convex hc.1
  refine subset_of_mem_intrinsicInterior_cell Γ hc.1 hp (x := x) ?_
    (hdp (intrinsicInterior_subset hx))
  rcases hd with rfl | rfl | rfl
  · exact ((hc.2.mem_intrinsicInterior_half hconv).1 hx).1
  · exact (((isCut_neg.2 hc.2).mem_intrinsicInterior_half hconv).1 hx).1
  · exact ((hc.2.mem_intrinsicInterior_wall hconv).1 hx).1

/-- The parts of a cut cell that is not in `U` do not belong to the family cut at `U`. -/
theorem part_notMem (hU : U ⊆ cutCells h Γ) (hc : c ∈ cutCells h Γ) (hcU : c ∉ U)
    (hd : d = half h c ∨ d = half (-h) c ∨ d = wall h c) : d ∉ cutFamily h Γ U := by
  intro hd'
  obtain ⟨p, hp, hdp, hint, hcase⟩ := exists_parent hU hd'
  obtain ⟨x, hx⟩ := (nonempty_part hc hd).intrinsicInterior (isPolytope_part hc hd).convex
  have hdc : d ⊆ c := by
    rcases hd with rfl | rfl | rfl
    exacts [half_subset, half_subset, wall_subset]
  have h1 : c = p := (subset_of_part_subset hc hd hp hdp).antisymm
    (subset_of_mem_intrinsicInterior_cell Γ hp hc.1 (hint hx) (hdc (intrinsicInterior_subset hx)))
  subst h1
  rcases hcase with ⟨-, h2⟩ | ⟨h2, -⟩
  · exact not_isCut_part hd (h2 ▸ hc.2)
  · exact hcU h2

/-- **One step of the cut.** If the cells of `U` are already cut and `c` is a minimal cell among the
remaining cut cells, then cutting `c` does not change the stellar equivalence class. -/
theorem stellarEquivalentUpToRelabeling_cutFamily_insert (hfin : Γ.cells.Finite)
    (hU : U ⊆ cutCells h Γ) (hlow : ∀ a ∈ U, ∀ b ∈ cutCells h Γ, b ⊆ a → b ∈ U)
    (hc : c ∈ cutCells h Γ) (hcU : c ∉ U) (hmin : ∀ b ∈ cutCells h Γ, b ⊂ c → b ∈ U) :
    StellarEquivalentUpToRelabeling (faceOrderComplex (cutFamily h Γ U))
      (faceOrderComplex (cutFamily h Γ (insert c U))) := by
  classical
  set 𝒜 : Set (Set E) := cutFamily h Γ U \ {c} with h𝒜
  have hcmem : c ∈ cutFamily h Γ U := .inl ⟨hc.1, hcU⟩
  have e1 : cutFamily h Γ U = 𝒜 ∪ {c} := by
    rw [h𝒜, sdiff_union_self, union_eq_self_of_subset_right (singleton_subset_iff.2 hcmem)]
  have e2 : cutFamily h Γ (insert c U) = 𝒜 ∪ {half h c, half (-h) c, wall h c} := by
    ext d
    constructor
    · rintro (⟨hd, hd'⟩ | ⟨a, rfl | ha, hd⟩)
      · exact .inl ⟨.inl ⟨hd, fun h => hd' (.inr h)⟩, fun h => hd' (.inl h)⟩
      · exact .inr hd
      · exact .inl ⟨.inr ⟨a, ha, hd⟩, fun h => not_isCut_part hd ((h : d = c) ▸ hc.2)⟩
    · rintro (⟨⟨hd, hd'⟩ | ⟨a, ha, hd⟩, hdc⟩ | hd)
      · exact .inl ⟨hd, fun h => h.elim hdc hd'⟩
      · exact .inr ⟨a, .inr ha, hd⟩
      · exact .inr ⟨c, .inl rfl, hd⟩
  obtain ⟨⟨a, hac, ha0⟩, b, hbc, hb0⟩ := hc.2
  have : Nontrivial E := ⟨a, b, fun h => by rw [h] at ha0; linarith⟩
  have : Infinite E := Module.Free.infinite ℝ E
  have hpn : ¬ half h c ⊆ half (-h) c := fun h' => by
    have := (h' ⟨hac, ha0.le⟩).2
    simp only [ContinuousAffineMap.neg_apply] at this
    linarith
  have hnp : ¬ half (-h) c ⊆ half h c := fun h' => by
    have := (h' ⟨hbc, by simpa using hb0.le⟩).2
    linarith
  have hup : ∀ d ∈ 𝒜, wall h c ⊆ d → c ⊆ d := by
    rintro d ⟨hd, -⟩ hzd
    obtain ⟨p, hp, hdp, -, hcase⟩ := exists_parent hU hd
    have hcp := subset_of_part_subset hc (.inr (.inr rfl)) hp (hzd.trans hdp)
    rcases hcase with ⟨-, rfl⟩ | ⟨hpU, -⟩
    · exact hcp
    · exact absurd (hlow p hpU c hc hcp) hcU
  have hnotcut : ∀ d ∈ 𝒜, d ⊆ c → ¬ IsCut h d := by
    rintro d ⟨⟨hd, hd'⟩ | ⟨a, -, hd⟩, hdc'⟩ hdc hcut
    · exact hd' (hmin d ⟨hd, hcut⟩ (hdc.ssubset_of_ne hdc'))
    · exact not_isCut_part hd hcut
  -- the proper faces of the half `p`
  have hpΓ : half h c ∈ (cutComplex h Γ).cells := .inr ⟨c, hc, .inl rfl⟩
  have hzp : wall h c ⊂ half h c :=
    wall_subset_half.ssubset_of_ne fun h' => by
      have : a ∈ wall h c := h' ▸ ⟨hac, ha0.le⟩
      exact ha0.ne' this.2
  have hprop : polytopeProperFaces (half h c) = insert (wall h c) {d ∈ 𝒜 | d ⊆ half h c} := by
    ext d
    rw [mem_polytopeProperFaces_iff_cell _ hpΓ]
    constructor
    · rintro ⟨hd, hdp⟩
      obtain ⟨p, hp, hdp', hint, hcase⟩ := exists_parent Subset.rfl hd
      have hne : d.Nonempty := (cutComplex h Γ).nonempty hd
      obtain ⟨x, hx⟩ := hne.intrinsicInterior ((cutComplex h Γ).isPolytope hd).convex
      have hpc : p ⊆ c := subset_of_mem_intrinsicInterior_cell Γ hp hc.1 (hint hx)
        (half_subset (hdp.1 (intrinsicInterior_subset hx)))
      rcases hcase with ⟨hpU, rfl⟩ | ⟨hpU, hpart⟩
      · refine .inr ⟨⟨.inl ⟨hp, fun h => hpU (hU h)⟩, fun h => hpU ?_⟩, hdp.1⟩
        rw [show d = c from h]
        exact hc
      · by_cases hpc' : p = c
        · subst hpc'
          rcases hpart with rfl | rfl | rfl
          · exact absurd rfl hdp.ne
          · exact absurd hdp.1 hnp
          · exact .inl rfl
        · refine .inr ⟨⟨.inr ⟨p, hmin p hpU (hpc.ssubset_of_ne hpc'), hpart⟩, fun h => ?_⟩, hdp.1⟩
          exact not_isCut_part hpart ((h : d = c) ▸ hc.2)
    · rintro (rfl | ⟨hd, hdp⟩)
      · exact ⟨.inr ⟨c, hc, .inr (.inr rfl)⟩, hzp⟩
      · refine ⟨?_, hdp.ssubset_of_ne fun h => ?_⟩
        · rcases hd.1 with ⟨h1, -⟩ | ⟨a, ha, h2⟩
          · exact .inl ⟨h1, fun h => hnotcut d hd (hdp.trans half_subset) h.2⟩
          · exact .inr ⟨a, hU ha, h2⟩
        · exact part_notMem hU hc hcU (.inl rfl) (h ▸ hd.1)
  have hz𝒜 : wall h c ∉ 𝒜 := fun h => part_notMem hU hc hcU (.inr (.inr rfl)) h.1
  have hPcp : Convex.IsCompactPolyhedron (half h c) :=
    Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.2
      ⟨nonempty_part hc (.inl rfl), isPolytope_half hc⟩
  have hdim : 1 ≤ Module.finrank ℝ (affineSpan ℝ (half h c)).direction :=
    Nat.one_le_iff_ne_zero.2 fun h0 => by
      have := finrank_direction_lt_of_isExposed_ssubset hPcp.isConvexPolyhedron
        (isFace_wall hc) (nonempty_wall hc) hzp.ne
      omega
  have hS := isCombinatorialSphere_faceOrderComplex_polytopeProperFaces hPcp.isConvexPolyhedron
    hPcp.2.1 hPcp.1 hdim
  rw [hprop] at hS
  set D : Set (Set E) := {d ∈ 𝒜 | d ⊆ half h c} with hD
  have hzD : wall h c ∉ D := fun h => hz𝒜 h.1
  have hdel : deletion (faceOrderComplex (insert (wall h c) D)) {wall h c} =
      faceOrderComplex D := by
    rw [deletion_faceOrderComplex, insert_sdiff_of_mem _ (mem_singleton _),
      sdiff_singleton_eq_self hzD]
  have hlink : link (faceOrderComplex (insert (wall h c) D)) {wall h c} =
      faceOrderComplex {d ∈ 𝒜 | d ⊆ wall h c} := by
    rw [link_faceOrderComplex (mem_insert _ _)]
    congr 1
    ext d
    constructor
    · rintro ⟨rfl | hd, hne, hcomp⟩
      · exact absurd rfl hne
      · refine ⟨hd.1, hcomp.resolve_right fun h' => hnp ?_⟩
        exact half_subset.trans ((hup d hd.1 h').trans hd.2)
    · rintro ⟨hd, hdz⟩
      exact ⟨.inr ⟨hd, hdz.trans wall_subset_half⟩, fun h => hz𝒜 (h ▸ hd), .inl hdz⟩
  have hzmem : ({wall h c} : Finset (Set E)) ∈ faceOrderComplex (insert (wall h c) D) :=
    singleton_mem_faceOrderComplex.2 (mem_insert _ _)
  have hballs : ∃ m, IsCombinatorialBall (faceOrderComplex D) m ∧
      ballBoundary (faceOrderComplex D) m = faceOrderComplex {d ∈ 𝒜 | d ⊆ wall h c} := by
    rcases hk : Module.finrank ℝ (affineSpan ℝ (half h c)).direction - 1 with - | n
    · rw [hk] at hS
      refine ⟨0, ?_, ?_⟩
      · obtain ⟨v, w, hvw, he⟩ := isCombinatorialSphere_zero_iff.1 hS
        rw [← hdel, isCombinatorialBall_zero_iff]
        rw [he] at hzmem ⊢
        have key : ∀ v w : Set E, v ≠ w → deletion (simplexBoundary {v, w}) {v} = simplex {w} := by
          intro v w hvw
          refine SetLike.ext fun σ => ?_
          rw [mem_deletion, mem_simplexBoundary, mem_simplex, Finset.singleton_subset_iff]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            refine ⟨h1, fun x hx => ?_⟩
            rcases Finset.mem_insert.1 (h2.1 hx) with rfl | h
            exacts [absurd hx h3, h]
          · rintro ⟨h1, h2⟩
            refine ⟨⟨h1, h2.trans (by simp), fun h => ?_⟩, fun h => ?_⟩
            · exact hvw (Finset.mem_singleton.1 (h2 (h (by simp))))
            · exact hvw (Finset.mem_singleton.1 (h2 h))
        have hzvw := Finset.singleton_subset_iff.1 (mem_simplexBoundary.1 hzmem).2.1
        rcases Finset.mem_insert.1 hzvw with h1 | h1
        · exact ⟨w, by rw [h1]; exact key v w hvw⟩
        · refine ⟨v, ?_⟩
          rw [Finset.mem_singleton.1 h1, Finset.pair_comm]
          exact key w v hvw.symm
      · rw [ballBoundary_zero, ← hlink]
        refine (eq_bot_iff.2 fun σ hσ => ?_).symm
        have hdim0 : dimension (faceOrderComplex (insert (wall h c) D)) ≤ 0 := hS.dimension_eq.le
        have hσ := mem_link.1 hσ
        obtain ⟨x, hx⟩ := dimension_le_zero_iff.mp hdim0 _ hσ.2.2
        obtain ⟨y, hy⟩ : σ.Nonempty := (mem_faceOrderComplex.1 hσ.1).1
        have h1 : y = x := Finset.mem_singleton.1 (hx ▸ Finset.mem_union_left _ hy)
        have h2 : wall h c = x := Finset.mem_singleton.1 (hx ▸ Finset.mem_union_right _ (by simp))
        exact absurd (h1.trans h2.symm ▸ hy) (Finset.disjoint_singleton_right.1 hσ.2.1)
    · rw [hk] at hS
      refine ⟨n + 1, ?_, ?_⟩
      · rw [← hdel]
        exact Pseudomanifold.IsCombinatorialSphere.isCombinatorialBall_deletion hS hzmem
      · rw [ballBoundary_of_ne_zero _ (by omega), ← hdel, ← hlink]
        exact Pseudomanifold.IsCombinatorialSphere.pseudomanifoldBoundary_deletion hS hzmem
  obtain ⟨m, hball, hbd⟩ := hballs
  rw [e1, e2]
  refine stellarEquivalentUpToRelabeling_insert_split
    ((finite_cutFamily hfin hU).subset sdiff_subset) half_subset half_subset wall_subset_half
    (by rw [← wall_neg]; exact wall_subset_half) hpn hnp (fun h => h.2 rfl)
    (fun h => part_notMem hU hc hcU (.inl rfl) h.1)
    (fun h => part_notMem hU hc hcU (.inr (.inl rfl)) h.1) hz𝒜 ?_ hup ?_ hball hbd
  · intro d hd hdc
    by_contra! hcon
    obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hcon.imp not_subset.1 not_subset.1
    refine hnotcut d hd hdc ⟨⟨y, hy, ?_⟩, x, hx, ?_⟩
    · by_contra h0
      exact hy' ⟨hdc hy, by simpa using h0⟩
    · by_contra h0
      exact hx' ⟨hdc hx, not_lt.1 h0⟩
  · intro d _ h1 h2
    rw [← half_inter_half]
    exact subset_inter h1 h2

/-- **Cutting by a hyperplane.** The order complexes of the cells of a finite polyhedral complex and
of the complex cut by a hyperplane are stellar equivalent up to relabeling. -/
theorem stellarEquivalentUpToRelabeling_cutComplex (hfin : Γ.cells.Finite) :
    StellarEquivalentUpToRelabeling (faceOrderComplex Γ.cells)
      (faceOrderComplex (cutComplex h Γ).cells) := by
  have hCf : (cutCells h Γ).Finite := hfin.subset (sep_subset _ _)
  have key : ∀ k : ℕ, ∀ U ⊆ cutCells h Γ, (∀ a ∈ U, ∀ b ∈ cutCells h Γ, b ⊆ a → b ∈ U) →
      (cutCells h Γ \ U).ncard = k →
      StellarEquivalentUpToRelabeling (faceOrderComplex (cutFamily h Γ U))
        (faceOrderComplex (cutComplex h Γ).cells) := by
    intro k
    induction k with
    | zero =>
      intro U hU _ hk
      rw [ncard_eq_zero (hCf.subset sdiff_subset), sdiff_eq_empty] at hk
      rw [hU.antisymm hk, cells_cutComplex]
    | succ k ih =>
      intro U hU hlow hk
      have hne : (cutCells h Γ \ U).Nonempty :=
        nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨c, hc⟩ := (hCf.subset sdiff_subset).exists_minimal hne
      have hmin : ∀ b ∈ cutCells h Γ, b ⊂ c → b ∈ U := by
        intro b hb hbc
        by_contra hbU
        exact hbc.2 (hc.2 ⟨hb, hbU⟩ hbc.1)
      refine (stellarEquivalentUpToRelabeling_cutFamily_insert hfin hU hlow hc.1.1 hc.1.2
        hmin).trans (ih _ (insert_subset hc.1.1 hU) ?_ ?_)
      · rintro a (rfl | ha) b hb hba
        · by_cases hab : b = a
          · exact .inl hab
          · exact .inr (hmin b hb (hba.ssubset_of_ne hab))
        · exact .inr (hlow a ha b hb hba)
      · have h1 : cutCells h Γ \ insert c U = (cutCells h Γ \ U) \ {c} := by
          ext; simp; tauto
        rw [h1, ncard_sdiff_singleton_of_mem hc.1, hk]
        rfl
  have h0 : cutFamily h Γ ∅ = Γ.cells := by
    ext d; simp [cutFamily]
  rw [← h0]
  exact key _ ∅ (empty_subset _) (by simp) rfl

end Hyperplane

end TopComb.StellarMoves
