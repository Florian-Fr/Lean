module

public import TopComb.CellShelling.Simplicial
public import TopComb.FaceNumbers.EulerianPoset
public import TopComb.FaceNumbers.SimplicialSphere
public import TopComb.Shelling.HamiltonCycles
public import TopComb.Shelling.ThinReversal

/-!
# Hamilton cycles in face posets of shellable simplicial spheres

Proposition 3 of arXiv:2609.19938 and two statements on shellings of simplicial complexes. The faces of a simplicial complex `K` and the empty face form the
poset `TopComb.LexShelling.FaceOrEmpty K`, and `WithTop` adds a maximum `⊤`.

* `HamiltonFaceLattices.proposition_3`: for a shelling of a simplicial sphere there is a Hamilton
  cycle in which the neighbors of the added maximum are the first and the last facet.
* `HamiltonFaceLattices.isShellingOrder_rev`: shellings of simplicial spheres are reversible.
* `HamiltonFaceLattices.isShelling_ofFn_iff_isShellingOrder`: the two definitions of a shelling of a
  pure simplicial complex agree.
-/

@[expose] public section

open Set SimpleGraph PreAbstractSimplicialComplex Metric TopComb TopComb.CellShelling
  TopComb.LexShelling TopComb.Polytopes

namespace HamiltonFaceLattices

/-- The faces of a given face of a simplicial complex form a boolean lattice. -/
theorem isBooleanPoset_Iic_face {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    (σ : FaceOrEmpty K) : IsBooleanPoset (Iic (σ : WithTop (FaceOrEmpty K))) := by
  classical
  have hσ : ∀ s ⊆ σ.1, s = ∅ ∨ s ∈ K := fun s hs => by
    rcases s.eq_empty_or_nonempty with h | h
    · exact .inl h
    · rcases σ.2 with h' | h'
      · exact .inl (Finset.subset_empty.1 (h' ▸ hs))
      · exact .inr ((K.isRelLowerSet_faces h').2 hs h)
  let f : Set σ.1 → Iic (σ : WithTop (FaceOrEmpty K)) := fun s =>
    ⟨((⟨σ.1.filter (· ∈ Subtype.val '' s), hσ _ (Finset.filter_subset _ _)⟩ : FaceOrEmpty K) :
      WithTop (FaceOrEmpty K)), WithTop.coe_le_coe.2 (Finset.filter_subset _ _)⟩
  have hf : ∀ s t, f s ≤ f t ↔ s ≤ t := fun s t => by
    refine (WithTop.coe_le_coe (α := FaceOrEmpty K)).trans ?_
    constructor
    · intro h x hx
      obtain ⟨-, y, hy, hyx⟩ := Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨x.2, x, hx, rfl⟩))
      exact Subtype.ext hyx ▸ hy
    · intro h x hx
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨h1, image_mono h h2⟩
  refine (isBooleanPoset_set σ.1).congr
    (RelIso.ofSurjective (OrderEmbedding.ofMapLEIff f hf) ?_)
  rintro ⟨x, hx⟩
  induction x using WithTop.recTopCoe with
  | top => exact absurd (top_le_iff.1 (mem_Iic.1 hx)) (WithTop.coe_ne_top (a := σ))
  | coe τ =>
    have hτ : τ.1 ⊆ σ.1 := (WithTop.coe_le_coe (a := σ) (b := τ)).1 hx
    refine ⟨{x | x.1 ∈ τ.1}, Subtype.ext (congrArg WithTop.some (Subtype.ext ?_))⟩
    ext x
    refine Finset.mem_filter.trans ⟨?_, fun h => ⟨hτ h, ⟨x, hτ h⟩, h, rfl⟩⟩
    rintro ⟨-, y, hy, rfl⟩
    exact hy

/-- The poset of the faces of a simplicial sphere, with the empty face and an added maximum, has an
Eulerian rank. -/
theorem exists_isEulerianRank {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.faces.Finite) (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ∃ ρ : FaceNumbers.AugFacePoset K → ℕ, IsEulerianRank ρ := by
  classical
  have hpure := FaceNumbers.isPure_of_homeomorph_sphere hK e
  have hne := FaceNumbers.ne_bot_of_homeomorph_sphere e
  have : Finite (augFaces K) := ((hK.insert ∅).subset fun σ hσ => hσ).to_subtype
  have : Finite (FaceNumbers.AugFacePoset K) := inferInstanceAs (Finite (Option _))
  have := Fintype.ofFinite (FaceNumbers.AugFacePoset K)
  let _ : LocallyFiniteOrder (FaceNumbers.AugFacePoset K) := Fintype.toLocallyFiniteOrder
  let _ : GradeOrder ℕ (FaceNumbers.AugFacePoset K) := FaceNumbers.augFaceGradeOrder hpure hne
  exact ⟨_, isEulerianRank_grade ((FaceNumbers.isEulerianPoset_iff_isEulerianSphere hK hpure
    hne).2 (FaceNumbers.isEulerianSphere_of_homeomorph_sphere hK e))⟩

/-- **The two definitions of shellings** in Section 3.2. Let `F 0, …, F N` be faces with `d + 1`
elements of a simplicial complex `K` such that every face lies in one of them. The list of the
`F i` is a shelling of the poset of the faces of `K`, with the empty face, in the sense of the
recursive definition (1) if and only if it is a shelling in the sense of (2). -/
theorem isShelling_ofFn_iff_isShellingOrder {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {d N : ℕ} {F : Fin (N + 1) → Finset ι} (hcard : ∀ i, (F i).card = d + 1) (hK : ofFacets F = K)
    (hmem : ∀ i, F i ∈ K) :
    IsShelling (Iio (⊤ : WithTop (FaceOrEmpty K)))
      (List.ofFn fun i => ((⟨F i, .inr (hmem i)⟩ : FaceOrEmpty K) : WithTop (FaceOrEmpty K))) ↔
      IsShellingOrder d F := by
  have hfin : K.faces.Finite := hK ▸ finite_faces_ofFacets F
  rw [isShellingOrder_iff_isNonpureShellingOrder, and_iff_left hcard,
    ← isShelling_ofFn_iff (F := fun i => ⟨F i, hmem i⟩) hfin N.succ_pos (fun σ hσ => by
      rw [← hK, mem_ofFacets_iff] at hσ
      exact hσ.2), isShelling_univ_iff_withTop, List.map_ofFn]
  rfl

/-- **Shellings of simplicial spheres are reversible**, as stated after Proposition 3. -/
theorem isShellingOrder_rev {ι : Type*} {d N : ℕ} {F : Fin N → Finset ι} (hF : IsShellingOrder d F)
    (e : Nerve.Poly (ofFacets F) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    IsShellingOrder d (F ∘ Fin.rev) := by
  cases N with
  | zero => exact isShellingOrder_iff.2 ⟨fun i => i.elim0, fun i => i.elim0⟩
  | succ N =>
    have hcard := (isShellingOrder_iff.1 hF).1
    have hmem : ∀ i, F i ∈ ofFacets F := fun i => mem_ofFacets_iff.2
      ⟨Finset.card_pos.1 (by rw [hcard]; omega), i, subset_rfl⟩
    have hrev : ofFacets (F ∘ Fin.rev) = ofFacets F := by
      refine SetLike.ext fun σ => ?_
      rw [mem_ofFacets_iff, mem_ofFacets_iff]
      exact and_congr_right fun _ => ⟨fun ⟨i, hi⟩ => ⟨i.rev, hi⟩, fun ⟨i, hi⟩ => ⟨i.rev, by simpa⟩⟩
    have hfin := finite_faces_ofFacets F
    have : Finite (FaceOrEmpty (ofFacets F)) := ((hfin.insert ∅).subset fun σ hσ => hσ).to_subtype
    have : Finite (WithTop (FaceOrEmpty (ofFacets F))) := inferInstanceAs (Finite (Option _))
    let _ : OrderBot (FaceOrEmpty (ofFacets F)) :=
      { bot := ⟨∅, .inl rfl⟩, bot_le := fun σ => Finset.empty_subset σ.1 }
    obtain ⟨ρ, hρ⟩ : ∃ ρ : WithTop (FaceOrEmpty (ofFacets F)) → ℕ, IsEulerianRank ρ :=
      exists_isEulerianRank hfin e
    refine (isShelling_ofFn_iff_isShellingOrder (fun i => hcard _) hrev fun i => hmem _).1 ?_
    have h := ((isShelling_ofFn_iff_isShellingOrder hcard rfl hmem).2 hF).reverse hρ
    have hl : ∀ G : Fin (N + 1) → WithTop (FaceOrEmpty (ofFacets F)),
        (List.ofFn G).reverse = List.ofFn fun i => G i.rev := fun G => by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
      refine congrArg G (Fin.ext ?_)
      simp only [List.length_ofFn, Fin.val_rev]
      omega
    rw [hl] at h
    exact h

open scoped Classical in
/-- **Proposition 3** (simplicial spheres). Let `K` be a simplicial complex that is homeomorphic to
the sphere of dimension `d`, and let `F 0, …, F N` be a shelling of `K`. The cover graph of the
poset of the faces of `K`, with the empty face and an added maximum `⊤`, has a Hamilton cycle in
which the two neighbors of `⊤` are the facets `F 0` and `F N`. -/
theorem proposition_3 {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) {N : ℕ}
    {F : Fin (N + 1) → Finset ι} (hF : IsShellingOrder d F) (hK : ofFacets F = K)
    (hmem : ∀ i, F i ∈ K) :
    ∃ p : (hasse (WithTop (FaceOrEmpty K))).Walk ⊤ ⊤, p.IsHamiltonianCycle ∧
      p.snd = ((⟨F 0, .inr (hmem 0)⟩ : FaceOrEmpty K) : WithTop (FaceOrEmpty K)) ∧
      p.penultimate =
        ((⟨F (Fin.last N), .inr (hmem (Fin.last N))⟩ : FaceOrEmpty K) :
          WithTop (FaceOrEmpty K)) := by
  have hfin : K.faces.Finite := hK ▸ finite_faces_ofFacets F
  have : Finite (FaceOrEmpty K) := ((hfin.insert ∅).subset fun σ hσ => hσ).to_subtype
  have : Finite (WithTop (FaceOrEmpty K)) := inferInstanceAs (Finite (Option _))
  let _ : OrderBot (FaceOrEmpty K) :=
    { bot := ⟨∅, .inl rfl⟩, bot_le := fun σ => Finset.empty_subset σ.1 }
  -- the Eulerian rank
  obtain ⟨ρ, hρ⟩ : ∃ ρ : WithTop (FaceOrEmpty K) → ℕ, IsEulerianRank ρ :=
    exists_isEulerianRank hfin e
  -- the shelling as a list of elements of the poset
  let G : Fin (N + 1) → FaceOrEmpty K := fun i => ⟨F i, .inr (hmem i)⟩
  have hl : IsShelling (Iio (⊤ : WithTop (FaceOrEmpty K)))
      (List.ofFn fun i => ((G i : FaceOrEmpty K) : WithTop (FaceOrEmpty K))) :=
    (isShelling_ofFn_iff_isShellingOrder (isShellingOrder_iff.1 hF).1 hK hmem).2 hF
  cases N with
  | zero =>
    -- one facet is not enough
    exfalso
    have h1 : IsShelling (Iio (⊤ : WithTop (FaceOrEmpty K)))
        ([] ++ [((G 0 : FaceOrEmpty K) : WithTop (FaceOrEmpty K))]) := by simpa using hl
    have h2 := (h1.newFaces_last hρ).le ⟨mem_Iic.2 bot_le, by simp⟩
    have h3 : (⊥ : FaceOrEmpty K) = G 0 := WithTop.coe_injective h2
    have h4 := (isShellingOrder_iff.1 hF).1 0
    rw [← show (∅ : Finset ι) = F 0 from congrArg Subtype.val h3] at h4
    simp at h4
  | succ N =>
    rw [List.ofFn_succ, List.ofFn_succ_last] at hl
    refine hl.exists_isHamiltonianCycle hρ fun a ha => ?_
    obtain ⟨i, rfl⟩ : ∃ i, ((G i : FaceOrEmpty K) : WithTop (FaceOrEmpty K)) = a := by
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨0, rfl⟩
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
        exact ⟨_, rfl⟩
    exact isBooleanPoset_Iic_face (G i)

end HamiltonFaceLattices
