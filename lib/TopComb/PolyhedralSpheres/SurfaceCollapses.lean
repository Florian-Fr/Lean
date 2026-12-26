module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Basic
public import TopComb.TriangulatedSurfaces.Basic
import TopComb.Rigidity.StackedEquality

/-!
# Collapses of triangulated surfaces without a triangle

A connected triangulated closed surface of Euler characteristic two collapses to a vertex after the
removal of a triangle. The proof is combinatorial. A subcomplex that is left when no collapse is
possible has no triangle, since every edge of the surface lies in two triangles and any two
triangles are joined by a sequence of adjacent triangles. So it is a connected graph without leaves
and of Euler characteristic one, that is, a vertex.

## Main results

* `TopComb.TriangulatedSurfaces.isConnectedComplex_of_collapsesTo`: collapses preserve connected
  complexes.
* `TopComb.TriangulatedSurfaces.IsTriangulatedSurface.collapsible_deletion`: **a connected
  triangulated surface with `χ = 2` is collapsible after the removal of a triangle.**
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopComb.Pseudomanifold

namespace TopComb.TriangulatedSurfaces

variable {ι : Type*} [DecidableEq ι] {K L : PreAbstractSimplicialComplex ι}

private theorem exists_ne_of_reflTransGen {r : ι → ι → Prop} {x y : ι}
    (h : Relation.ReflTransGen r x y) (hne : x ≠ y) : ∃ c, c ≠ x ∧ r x c := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hne
  | @head a c hac _ ih =>
    by_cases hc : c = a
    · subst hc
      exact ih hne
    · exact ⟨c, hc, hac⟩

/-- An elementary collapse of a connected complex is connected. -/
theorem isConnectedComplex_of_elementaryCollapsesTo (h : ElementaryCollapsesTo K L)
    (hK : IsConnectedComplex K) : IsConnectedComplex L := by
  obtain ⟨σ, τ, hfree, hcov, hmem⟩ := h.exists_pair
  obtain ⟨w, hwσ, hw⟩ := Finset.covBy_iff_exists_insert.1 hcov
  subst hw
  have hdown {ρ ρ' : Finset ι} (h : ρ ∈ K) (hs : ρ' ⊆ ρ) (hne : ρ'.Nonempty) : ρ' ∈ K :=
    (K.isRelLowerSet_faces h).2 hs hne
  have hσne := (K.isRelLowerSet_faces hfree.lower_mem).1
  -- edges at `w` survive if the pair is not a vertex and an edge
  have hw1 : ({w} : Finset ι) ∈ L := by
    refine (hmem _).2 ⟨hdown hfree.upper_mem (by simp) (by simp), fun h => hwσ (h ▸ by simp),
      fun h => ?_⟩
    obtain ⟨x, hx⟩ := hσne
    have : x ∈ ({w} : Finset ι) := h ▸ Finset.mem_insert_of_mem hx
    exact hwσ (Finset.mem_singleton.1 this ▸ hx)
  -- the retraction on the vertices
  let r : ι → ι := fun x => if ({x} : Finset ι) = σ then w else x
  have hr {x : ι} (hx : ({x} : Finset ι) ∈ L) : r x = x := by
    simp only [r, ite_eq_right_iff]
    exact fun h => absurd h ((hmem _).1 hx).2.1
  have hadj {a b : ι} (hab : ({a, b} : Finset ι) ∈ K) :
      Relation.ReflTransGen (fun a b => ({a, b} : Finset ι) ∈ L) (r a) (r b) := by
    have h2 : ∀ z, z ∈ σ → σ ≠ {z} → ({z, w} : Finset ι) ∈ L := by
      intro z hz hne
      refine (hmem _).2 ⟨hdown hfree.upper_mem ?_ (by simp), fun h => hwσ (h ▸ by simp),
        fun h => hne ?_⟩
      · simp [Finset.insert_subset_iff, hz]
      · refine Finset.eq_singleton_iff_unique_mem.2 ⟨hz, fun y hy => ?_⟩
        have : y ∈ ({z, w} : Finset ι) := h ▸ Finset.mem_insert_of_mem hy
        rcases Finset.mem_insert.1 this with h | h
        · exact h
        · exact absurd (Finset.mem_singleton.1 h ▸ hy) hwσ
    by_cases ha : ({a} : Finset ι) = σ
    · -- `a` is a leaf with the neighbour `w`
      have h3 : b = a ∨ b = w := by
        rcases hfree.eq_lower_or_eq_upper hab (by rw [← ha]; simp) with h | h
        · have : b ∈ ({a} : Finset ι) := ha ▸ h ▸ by simp
          exact .inl (Finset.mem_singleton.1 this)
        · have : b ∈ insert w ({a} : Finset ι) := ha ▸ h ▸ by simp
          rcases Finset.mem_insert.1 this with h | h
          · exact .inr h
          · exact .inl (Finset.mem_singleton.1 h)
      have h4 : r b = r a := by
        rcases h3 with rfl | rfl
        · rfl
        · rw [hr hw1]
          simp [r, ha]
      rw [h4]
    by_cases hb : ({b} : Finset ι) = σ
    · have h3 : a = w := by
        rcases hfree.eq_lower_or_eq_upper hab (by rw [← hb]; simp) with h | h
        · have : a ∈ ({b} : Finset ι) := hb ▸ h ▸ by simp
          exact absurd (Finset.mem_singleton.1 this ▸ hb) ha
        · have : a ∈ insert w ({b} : Finset ι) := hb ▸ h ▸ by simp
          rcases Finset.mem_insert.1 this with h | h
          · exact h
          · exact absurd (Finset.mem_singleton.1 h ▸ hb) ha
      have h4 : r b = r a := by
        rw [h3, hr hw1]
        simp [r, hb]
      rw [h4]
    have hra : r a = a := ite_eq_right ha
    have hrb : r b = b := ite_eq_right hb
    rw [hra, hrb]
    by_cases hσ : ({a, b} : Finset ι) = σ
    · -- the edge is removed, and the path passes through `w`
      have haσ : a ∈ σ := hσ ▸ by simp
      have hbσ : b ∈ σ := hσ ▸ by simp
      refine (Relation.ReflTransGen.single (h2 a haσ (Ne.symm ha))).tail ?_
      rw [Finset.pair_comm]
      exact h2 b hbσ (Ne.symm hb)
    · refine Relation.ReflTransGen.single ((hmem _).2 ⟨hab, hσ, fun h => ?_⟩)
      -- otherwise `σ` is a vertex of the edge
      obtain ⟨x, hx⟩ := hσne
      have hxab : x ∈ ({a, b} : Finset ι) := h ▸ Finset.mem_insert_of_mem hx
      have hwab : w ∈ ({a, b} : Finset ι) := h ▸ Finset.mem_insert_self _ _
      have h5 : σ = {x} := by
        refine Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => ?_⟩
        have hyab : y ∈ ({a, b} : Finset ι) := h ▸ Finset.mem_insert_of_mem hy
        have h6 : x ≠ w := fun h => hwσ (h ▸ hx)
        have h7 : y ≠ w := fun h => hwσ (h ▸ hy)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxab hwab hyab
        grind
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxab
      rcases hxab with rfl | rfl
      · exact ha h5.symm
      · exact hb h5.symm
  refine ⟨⟨w, hw1⟩, fun x y hx hy => ?_⟩
  have h1 := hK.2 x y (h.le hx) (h.le hy)
  rw [← hr hx, ← hr hy]
  exact h1.lift' r fun a b hab => hadj hab

/-- Collapses preserve connected complexes. -/
theorem isConnectedComplex_of_collapsesTo (h : CollapsesTo K L) (hK : IsConnectedComplex K) :
    IsConnectedComplex L :=
  h.property_of_elementaryCollapsesTo (p := IsConnectedComplex)
    (fun _ _ => isConnectedComplex_of_elementaryCollapsesTo) hK

/-- A finite connected graph of Euler characteristic one without a leaf is a vertex. -/
theorem exists_eq_point_of_forall_not_elementaryCollapsesTo (hfin : L.faces.Finite)
    (hcard : ∀ σ ∈ L, σ.card ≤ 2) (hc : IsConnectedComplex L) (hchi : L.eulerChar = 1)
    (hmin : ∀ P, ¬ ElementaryCollapsesTo L P) : ∃ v, L = point v := by
  have hpos {σ : Finset ι} (hσ : σ ∈ L) : 0 < σ.card :=
    Finset.card_pos.2 (L.isRelLowerSet_faces hσ).1
  have hmem {σ : Finset ι} : σ ∈ hfin.toFinset ↔ σ ∈ L := hfin.mem_toFinset
  let V := hfin.toFinset.filter fun σ => σ.card = 1
  let F := hfin.toFinset.filter fun σ => σ.card = 2
  have hV {σ : Finset ι} : σ ∈ V ↔ σ ∈ L ∧ σ.card = 1 := by simp only [V, Finset.mem_filter, hmem]
  have hF {σ : Finset ι} : σ ∈ F ↔ σ ∈ L ∧ σ.card = 2 := by simp only [F, Finset.mem_filter, hmem]
  have hsum : L.eulerChar = (V.card : ℤ) - F.card := by
    rw [eulerChar_eq_sum_toFinset hfin,
      ← Finset.sum_filter_add_sum_filter_not hfin.toFinset fun σ => σ.card = 1]
    have h1 : ∑ σ ∈ hfin.toFinset.filter (fun σ => σ.card = 1), (-1 : ℤ) ^ (σ.card + 1) =
        V.card := by
      rw [Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.1 hσ).2], Finset.sum_const]
      norm_num [V]
    have h2 : hfin.toFinset.filter (fun σ => ¬ σ.card = 1) = F := by
      refine Finset.filter_congr fun σ hσ => ?_
      have := hpos (hmem.1 hσ)
      have := hcard σ (hmem.1 hσ)
      omega
    have h3 : ∑ σ ∈ F, (-1 : ℤ) ^ (σ.card + 1) = -F.card := by
      rw [Finset.sum_congr rfl fun σ hσ => by rw [(hF.1 hσ).2], Finset.sum_const]
      norm_num
    rw [h1, h2, h3]
    ring
  rcases F.eq_empty_or_nonempty with hF0 | ⟨e, he⟩
  · -- there is no edge
    obtain ⟨v, hv⟩ := hc.1
    refine ⟨v, SetLike.ext fun σ => mem_point.trans ⟨fun h => h ▸ hv, fun hσ => ?_⟩ |>.symm⟩
    have h1 : σ.card = 1 := by
      have h2 := hpos hσ
      have h3 := hcard σ hσ
      have h4 : σ ∉ F := hF0 ▸ Finset.notMem_empty σ
      rw [hF, not_and] at h4
      have := h4 hσ
      omega
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
    by_contra hne
    obtain ⟨c, hcx, hxc⟩ := exists_ne_of_reflTransGen (hc.2 x v hσ hv) fun h => hne (by rw [h])
    have : ({x, c} : Finset ι) ∈ F := hF.2 ⟨hxc, Finset.card_pair hcx.symm⟩
    rw [hF0] at this
    exact Finset.notMem_empty _ this
  · -- every vertex has degree at least two
    exfalso
    obtain ⟨heL, he2⟩ := hF.1 he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he2
    have haL : ({a} : Finset ι) ∈ L := (L.isRelLowerSet_faces heL).2 (by simp) (by simp)
    have hbL : ({b} : Finset ι) ∈ L := (L.isRelLowerSet_faces heL).2 (by simp) (by simp)
    have hdeg : ∀ σ ∈ V, 2 ≤ (F.bipartiteAbove (fun σ τ => σ ⊆ τ) σ).card := by
      intro σ hσ
      obtain ⟨hσL, hσ1⟩ := hV.1 hσ
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hσ1
      obtain ⟨c, hcv, hvc⟩ : ∃ c, c ≠ v ∧ ({v, c} : Finset ι) ∈ L := by
        by_cases hva : v = a
        · exact exists_ne_of_reflTransGen (hc.2 v b hσL hbL) (hva ▸ hab)
        · exact exists_ne_of_reflTransGen (hc.2 v a hσL haL) hva
      have hin : ({v, c} : Finset ι) ∈ F.bipartiteAbove (fun σ τ => σ ⊆ τ) {v} :=
        Finset.mem_filter.2 ⟨hF.2 ⟨hvc, Finset.card_pair hcv.symm⟩, by simp⟩
      by_contra! hlt
      have hone : ∀ ω ∈ F.bipartiteAbove (fun σ τ => σ ⊆ τ) {v}, ω = {v, c} :=
        fun ω hω => Finset.card_le_one.1 (Nat.lt_succ_iff.1 hlt) ω hω _ hin
      refine hmin _ (.of_isFreePair (σ := {v}) (τ := {v, c})
        ⟨hσL, hvc, ?_, fun ω hω hvω => ?_⟩ rfl)
      · refine Finset.ssubset_iff_subset_ne.2 ⟨by simp, fun h => hcv ?_⟩
        have : c ∈ ({v} : Finset ι) := h ▸ by simp
        exact Finset.mem_singleton.1 this
      · rcases (by have := hpos hω; have := hcard ω hω; omega : ω.card = 1 ∨ ω.card = 2) with h | h
        · exact .inl (Finset.eq_of_subset_of_card_le hvω (by simp [h])).symm
        · exact .inr (hone ω (Finset.mem_filter.2 ⟨hF.2 ⟨hω, h⟩, hvω⟩))
    have hcount := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := V) (t := F)
      (fun σ τ : Finset ι => σ ⊆ τ)
    have hbelow : ∀ τ ∈ F, (V.bipartiteBelow (fun σ τ => σ ⊆ τ) τ).card = 2 := by
      intro τ hτ
      obtain ⟨hτL, hτ2⟩ := hF.1 hτ
      have : V.bipartiteBelow (fun σ τ => σ ⊆ τ) τ = Finset.powersetCard 1 τ := by
        ext σ
        rw [Finset.bipartiteBelow, Finset.mem_filter, hV, Finset.mem_powersetCard]
        refine ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨(L.isRelLowerSet_faces hτL).2 h.1 ?_, h.2⟩, h.1⟩⟩
        exact Finset.card_pos.1 (by omega)
      rw [this, Finset.card_powersetCard, hτ2]
      rfl
    rw [Finset.sum_congr rfl hbelow, Finset.sum_const, smul_eq_mul] at hcount
    have h1 := Finset.card_nsmul_le_sum V _ 2 hdeg
    rw [hcount, smul_eq_mul] at h1
    rw [hsum] at hchi
    omega

/-- **A connected triangulated surface with Euler characteristic two is collapsible after the
removal of a triangle.** -/
theorem IsTriangulatedSurface.collapsible_deletion (hK : IsTriangulatedSurface K)
    (hc : IsConnectedComplex K) (hchi : K.eulerChar = 2) {t : Finset ι} (ht : t ∈ K)
    (htc : t.card = 3) : Collapsible (deletion K t) := by
  have hpure := hK.isPure
  have hle : ∀ σ ∈ K, σ.card ≤ 3 := fun σ hσ => by
    obtain ⟨τ, -, hστ, hτ⟩ := isPure_iff.1 hpure σ hσ
    exact (Finset.card_le_card hστ).trans_eq hτ
  have hfin₀ : (deletion K t).faces.Finite := hK.finite.subset fun σ hσ => (mem_deletion.1 hσ).1
  have ht' : ∀ σ ∈ K, t ⊆ σ → σ = t := fun σ hσ h =>
    (Finset.eq_of_subset_of_card_le h (htc ▸ hle σ hσ)).symm
  have hchi₀ : (deletion K t).eulerChar = 1 := by
    classical
    have h1 : hK.finite.toFinset = insert t hfin₀.toFinset := by
      ext σ
      rw [Finset.mem_insert, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      change σ ∈ K ↔ σ = t ∨ σ ∈ deletion K t
      rw [mem_deletion]
      refine ⟨fun h => ?_, ?_⟩
      · by_cases h2 : t ⊆ σ
        · exact .inl (ht' σ h h2)
        · exact .inr ⟨h, h2⟩
      · rintro (rfl | h)
        exacts [ht, h.1]
    have h2 : t ∉ hfin₀.toFinset := fun h =>
      (mem_deletion.1 (hfin₀.mem_toFinset.1 h : t ∈ deletion K t)).2 subset_rfl
    have h3 := eulerChar_eq_sum_toFinset hK.finite
    rw [h1, Finset.sum_insert h2, ← eulerChar_eq_sum_toFinset hfin₀, hchi, htc] at h3
    norm_num at h3
    linarith
  have hc₀ : IsConnectedComplex (deletion K t) := by
    have h1 : ∀ a b, ({a, b} : Finset ι) ∈ K ↔ ({a, b} : Finset ι) ∈ deletion K t := by
      intro a b
      refine (mem_deletion.trans (and_iff_left fun h => ?_)).symm
      have := Finset.card_le_card h
      have := Finset.card_le_two (a := a) (b := b)
      omega
    have h2 : ∀ a, ({a} : Finset ι) ∈ K ↔ ({a} : Finset ι) ∈ deletion K t := fun a => by
      simpa using h1 a a
    obtain ⟨⟨v, hv⟩, h⟩ := hc
    exact ⟨⟨v, (h2 v).1 hv⟩, fun x y hx hy => by
      simpa only [h1] using h x y ((h2 x).2 hx) ((h2 y).2 hy)⟩
  -- a complex that is left after as many collapses as possible
  obtain ⟨L, hL, hmin⟩ := (measure fun L : PreAbstractSimplicialComplex ι =>
    L.faces.ncard).wf.has_min {L | CollapsesTo (deletion K t) L} ⟨_, CollapsesTo.refl _⟩
  have hL : CollapsesTo (deletion K t) L := hL
  have hLK : L ≤ K := hL.le.trans deletion_le
  have hLfin : L.faces.Finite := hK.finite.subset hLK
  have hmin' : ∀ P, ¬ ElementaryCollapsesTo L P := fun P hP =>
    hmin P (hL.tail hP) (Set.ncard_lt_ncard hP.lt hLfin)
  have hno : ∀ σ ∈ L, σ.card ≤ 2 := by
    by_contra! h
    obtain ⟨s, hs, hs2⟩ := h
    have hs3 : s.card = 3 := le_antisymm (hle s (hLK hs)) hs2
    have hpseudo := Rigidity.isClosedPseudomanifold_of_isNormalPseudomanifold hK.finite
      (isTriangulatedSurface_and_isConnectedComplex_iff.1 ⟨hK, hc⟩).2
    have hstrong := (isPseudomanifold_iff.1 hpseudo.isPseudomanifold).2
      ⟨s, hLK hs, hs3⟩ ⟨t, ht, htc⟩
    -- adjacent triangles
    have hstep : ∀ σ τ : {σ : Finset ι // σ ∈ K ∧ σ.card = 2 + 1},
        RidgeAdjacent 2 σ.1 τ.1 → σ.1 ∈ L → τ.1 ∈ L := by
      rintro ⟨σ, hσ, hσ3⟩ ⟨τ, hτ, hτ3⟩ hadj hσL
      obtain ⟨hne, hρ⟩ := ridgeAdjacent_iff_card_inter.1 hadj
      have hρ : (σ ∩ τ).card = 2 := hρ
      by_contra hτL
      have hρL : σ ∩ τ ∈ L := (L.isRelLowerSet_faces hσL).2 Finset.inter_subset_left
        (Finset.card_pos.1 (by omega))
      refine hmin' _ (.of_isFreePair (σ := σ ∩ τ) (τ := σ)
        ⟨hρL, hσL, ?_, fun ω hω hsub => ?_⟩ rfl)
      · refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, fun h => ?_⟩
        rw [h] at hρ
        omega
      · have hω3 := hle ω (hLK hω)
        have hω2 := Finset.card_le_card hsub
        rcases (by omega : ω.card = 2 ∨ ω.card = 3) with h | h
        · exact .inl (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        · right
          have h2 := hK.ncard_incidentFacets (hLK hρL) hρ
          obtain ⟨x, y, -, hxy⟩ := Set.ncard_eq_two.1 h2
          have hin (ζ : Finset ι) (h1 : ζ ∈ K) (h2 : σ ∩ τ ⊆ ζ) (h3 : ζ.card = 3) :
              ζ = x ∨ ζ = y := by
            have : ζ ∈ K.incidentFacets 2 (σ ∩ τ) := mem_incidentFacets_iff.2 ⟨h1, h2, h3⟩
            rw [hxy] at this
            exact this
          have h4 := hin σ hσ Finset.inter_subset_left hσ3
          have h5 := hin τ hτ Finset.inter_subset_right hτ3
          have h6 := hin ω (hLK hω) hsub h
          have h7 : ω ≠ τ := fun h => hτL (h ▸ hω)
          grind
    have htL : t ∈ L := by
      have key : ∀ τ : {σ : Finset ι // σ ∈ K ∧ σ.card = 2 + 1},
          Relation.ReflTransGen (fun τ₁ τ₂ => RidgeAdjacent 2 τ₁.1 τ₂.1)
            (⟨s, hLK hs, hs3⟩ : {σ : Finset ι // σ ∈ K ∧ σ.card = 2 + 1}) τ → τ.1 ∈ L := by
        intro τ h
        induction h with
        | refl => exact hs
        | tail _ h ih => exact hstep _ _ h ih
      exact key ⟨t, ht, htc⟩ hstrong
    exact (mem_deletion.1 (hL.le htL)).2 subset_rfl
  obtain ⟨v, rfl⟩ := exists_eq_point_of_forall_not_elementaryCollapsesTo hLfin hno
    (isConnectedComplex_of_collapsesTo hL hc₀) (hL.eulerChar_eq ▸ hchi₀) hmin'
  exact collapsible_iff.2 ⟨v, hL⟩

end TopComb.TriangulatedSurfaces
