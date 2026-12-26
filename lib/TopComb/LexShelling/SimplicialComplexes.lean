module

public import TopComb.LexShelling.Semimodular
public import TopComb.LexShelling.Products
public import TopComb.Shelling.SimplicialComplex

/-!
# Shellings of simplicial complexes as recursive orderings of the facets

Let `K` be a finite simplicial complex, not necessarily pure. The *dual face poset* of `K` consists
of the faces of `K` and the empty face, ordered by reverse inclusion, and of a least element `⊥`.
Its atoms are the facets of `K`, and its greatest element is the empty face.

* `isRecursiveAtomOrder_facets_iff`: **an order of the facets is a shelling if and only if it is a
  recursive atom ordering of the dual face poset** (Björner and Wachs). So shellings are recursive
  orderings of the coatoms of the face poset with a greatest element added.
* `isCLShellable_dualFaces_iff`: the complex is shellable if and only if the dual face poset is
  CL-shellable.

## References

* A. Björner, M. L. Wachs, *On lexicographically shellable posets*, Trans. Amer. Math. Soc. 277
  (1983), 323–341.
* A. Björner, M. L. Wachs, *Shellable nonpure complexes and posets. I*, Trans. Amer. Math. Soc. 348
  (1996), 1299–1327.
-/

@[expose] public section

open PreAbstractSimplicialComplex OrderDual TauCeti.SetLike

universe u

namespace TopComb.LexShelling

variable {ι : Type u} (K : PreAbstractSimplicialComplex ι)

/-- The faces of a complex together with the empty face, ordered by inclusion. -/
abbrev FaceOrEmpty : Type u := {σ : Finset ι // σ = ∅ ∨ σ ∈ K}

/-- **The dual face poset**: the faces and the empty face, ordered by reverse inclusion, with an
additional least element `⊥`. -/
abbrev DualFaces : Type u := WithBot (FaceOrEmpty K)ᵒᵈ

variable {K}

/-- A face as an element of the dual face poset. -/
def dualFace (σ : FaceOrEmpty K) : DualFaces K := ((toDual σ : (FaceOrEmpty K)ᵒᵈ) : DualFaces K)

theorem dualFace_injective : Function.Injective (dualFace : FaceOrEmpty K → DualFaces K) :=
  fun _ _ h => toDual.injective (WithBot.coe_injective h)

theorem dualFace_le_iff {σ τ : FaceOrEmpty K} : dualFace σ ≤ dualFace τ ↔ τ.1 ⊆ σ.1 :=
  WithBot.coe_le_coe.trans toDual_le_toDual

theorem dualFace_lt_iff {σ τ : FaceOrEmpty K} : dualFace σ < dualFace τ ↔ τ.1 ⊂ σ.1 :=
  WithBot.coe_lt_coe.trans toDual_lt_toDual

theorem exists_eq_dualFace {x : DualFaces K} (h : x ≠ ⊥) : ∃ σ, dualFace σ = x := by
  obtain ⟨y, rfl⟩ := WithBot.ne_bot_iff_exists.mp h
  exact ⟨ofDual y, rfl⟩

theorem bot_lt_dualFace (σ : FaceOrEmpty K) : (⊥ : DualFaces K) < dualFace σ := WithBot.bot_lt_coe _

/-- A subset of a face, as a face or the empty face. -/
theorem mem_faceOrEmpty_of_subset {σ : FaceOrEmpty K} {s : Finset ι} (h : s ⊆ σ.1) :
    s = ∅ ∨ s ∈ K := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · exact Or.inl hs
  · refine Or.inr ((K.isRelLowerSet_faces (σ.2.resolve_left ?_)).2 h hs)
    intro h'
    rw [h', Finset.subset_empty] at h
    exact hs.ne_empty h

/-- The steps upwards in the dual face poset remove one vertex. -/
theorem dualFace_covBy_iff [DecidableEq ι] {σ τ : FaceOrEmpty K} :
    dualFace σ ⋖ dualFace τ ↔ ∃ x ∈ σ.1, τ.1 = σ.1.erase x := by
  constructor
  · intro h
    obtain ⟨x, hx, hxτ⟩ := Finset.exists_of_ssubset (dualFace_lt_iff.mp h.lt)
    refine ⟨x, hx, ?_⟩
    have hsub : τ.1 ⊆ σ.1.erase x := fun y hy => Finset.mem_erase.mpr
      ⟨fun e => hxτ (e ▸ hy), (dualFace_lt_iff.mp h.lt).1 hy⟩
    by_contra hne
    let ρ : FaceOrEmpty K := ⟨σ.1.erase x, mem_faceOrEmpty_of_subset (Finset.erase_subset x σ.1)⟩
    exact h.2 (c := dualFace ρ) (dualFace_lt_iff.mpr (Finset.erase_ssubset hx))
      (dualFace_lt_iff.mpr (hsub.ssubset_of_ne hne))
  · rintro ⟨x, hx, hτ⟩
    refine ⟨dualFace_lt_iff.mpr (hτ ▸ Finset.erase_ssubset hx), fun ρ h₁ h₂ => ?_⟩
    obtain ⟨ρ, rfl⟩ := exists_eq_dualFace ((bot_lt_dualFace σ).trans h₁).ne'
    rw [dualFace_lt_iff] at h₁ h₂
    have h₃ := Finset.card_lt_card h₁
    have h₄ := Finset.card_lt_card h₂
    rw [hτ, Finset.card_erase_of_mem hx] at h₄
    omega

/-- The poset of the elements above a face is totally semimodular; it is dual to a Boolean lattice.
-/
theorem semimodular_dualFaces {σ : FaceOrEmpty K} ⦃x u v y : DualFaces K⦄ (hx : dualFace σ ≤ x)
    (hu : x ⋖ u) (hv : x ⋖ v) (hne : u ≠ v) (huy : u ≤ y) (hvy : v ≤ y) :
    ∃ z, u ⋖ z ∧ v ⋖ z ∧ z ≤ y := by
  classical
  have hx' := (bot_lt_dualFace σ).trans_le hx
  obtain ⟨x, rfl⟩ := exists_eq_dualFace hx'.ne'
  obtain ⟨u, rfl⟩ := exists_eq_dualFace (hx'.trans hu.lt).ne'
  obtain ⟨v, rfl⟩ := exists_eq_dualFace (hx'.trans hv.lt).ne'
  obtain ⟨y, rfl⟩ := exists_eq_dualFace ((hx'.trans hu.lt).trans_le huy).ne'
  obtain ⟨a, ha, hu'⟩ := dualFace_covBy_iff.mp hu
  obtain ⟨b, hb, hv'⟩ := dualFace_covBy_iff.mp hv
  rw [dualFace_le_iff] at huy hvy
  have hab : a ≠ b := by
    rintro rfl
    exact hne (congrArg dualFace (Subtype.ext (hu'.trans hv'.symm)))
  refine ⟨dualFace ⟨(x.1.erase a).erase b, mem_faceOrEmpty_of_subset (σ := x)
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))⟩, dualFace_covBy_iff.mpr
      ⟨b, hu' ▸ Finset.mem_erase.mpr ⟨hab.symm, hb⟩, by rw [hu']⟩, dualFace_covBy_iff.mpr
      ⟨a, hv' ▸ Finset.mem_erase.mpr ⟨hab, ha⟩, hv' ▸ Finset.erase_right_comm⟩,
    dualFace_le_iff.mpr fun z hz => ?_⟩
  have h₁ := huy hz
  have h₂ := hvy hz
  rw [hu', Finset.mem_erase] at h₁
  rw [hv', Finset.mem_erase] at h₂
  exact Finset.mem_erase.mpr ⟨h₂.1, Finset.mem_erase.mpr ⟨h₁.1, h₁.2⟩⟩

theorem finite_dualFaces (hK : K.faces.Finite) : Finite (DualFaces K) := by
  have h : {σ : Finset ι | σ = ∅ ∨ σ ∈ K}.Finite :=
    ((Set.finite_singleton ∅).union hK).subset fun σ hσ => hσ
  have : Finite (FaceOrEmpty K) := h.to_subtype
  have : Finite (FaceOrEmpty K)ᵒᵈ := this
  exact inferInstanceAs (Finite (Option (FaceOrEmpty K)ᵒᵈ))

/-! ### Shellings -/

section Shelling

/-- A nonempty face of a complex as an element of the dual face poset. -/
def dualFacet (σ : Face K) : DualFaces K := dualFace ⟨σ.1, Or.inr σ.2⟩

theorem dualFacet_le_iff {σ τ : Face K} : dualFacet σ ≤ dualFacet τ ↔ τ.1 ⊆ σ.1 := dualFace_le_iff

theorem bot_lt_dualFacet (σ : Face K) : ⊥ < dualFacet σ := bot_lt_dualFace _

variable {t : ℕ} {F : Fin t → Face K}

/-- If the faces `F 1, …, F t`, `t ≥ 1`, do not contain each other and every face lies in one of
them, they are the atoms of the dual face poset. -/
theorem isAtomList_dualFacet (h0 : 0 < t) (hF : ∀ σ ∈ K, ∃ j, σ ⊆ (F j).1)
    (h : ∀ ⦃i j⦄, (F i).1 ⊆ (F j).1 → i = j) :
    IsAtomList ⊥ (List.ofFn fun j => dualFacet (F j)) := by
  refine ⟨List.nodup_ofFn.mpr fun i j hij => h (dualFacet_le_iff.mp hij.ge), fun a => ?_⟩
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨bot_lt_dualFacet _, fun σ h₁ h₂ => ?_⟩
    obtain ⟨σ, rfl⟩ := exists_eq_dualFace h₁.ne'
    have h₃ := dualFace_lt_iff.mp h₂
    obtain ⟨i, hi⟩ := hF _ (σ.2.resolve_left fun h' => by
      rw [h'] at h₃
      exact Finset.not_ssubset_empty _ h₃)
    obtain rfl := h (h₃.1.trans hi)
    exact h₃.2 hi
  · intro ha
    obtain ⟨σ, rfl⟩ := exists_eq_dualFace ha.lt.ne'
    obtain ⟨j, hj⟩ : ∃ j, σ.1 ⊆ (F j).1 := by
      rcases σ.2 with h' | h'
      · exact ⟨⟨0, h0⟩, by simp [h']⟩
      · exact hF _ h'
    exact ⟨j, (ha.eq_or_eq (bot_lt_dualFacet _).le (dualFace_le_iff.mpr hj)).resolve_left
      (bot_lt_dualFacet _).ne'⟩

/-- The elements before position `j` in a list `F 0, F 1, …`. -/
theorem exists_eq_of_ofFn_eq_append {A : Type*} {f : Fin t → A} {u v : List A} {a : A}
    (h : List.ofFn f = u ++ a :: v) : ∃ j, f j = a ∧ ∀ c, c ∈ u ↔ ∃ i < j, f i = c := by
  have hlen : u.length < t := by
    have := congrArg List.length h
    simp only [List.length_ofFn, List.length_append, List.length_cons] at this
    omega
  have hget : ∀ i (hi : i < t), (u ++ a :: v)[i]? = some (f ⟨i, hi⟩) := fun i hi => by
    rw [← h, List.getElem?_ofFn, dite_eq_left hi]
  refine ⟨⟨u.length, hlen⟩, ?_, fun c => ?_⟩
  · have := hget _ hlen
    simpa using this.symm
  · rw [List.mem_iff_getElem?]
    constructor
    · rintro ⟨i, hi⟩
      have hiu : i < u.length := (List.getElem?_eq_some_iff.mp hi).1
      have := hget i (hiu.trans hlen)
      rw [List.getElem?_append_left hiu, hi] at this
      exact ⟨⟨i, hiu.trans hlen⟩, hiu, (Option.some.inj this).symm⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i, ?_⟩
      rw [← List.getElem?_append_left (l₂ := a :: v) (show i.1 < u.length from hi), hget _ i.2]

theorem ofFn_eq_append {A : Type*} (f : Fin t → A) (j : Fin t) :
    ∃ u v, List.ofFn f = u ++ f j :: v ∧ ∀ c, c ∈ u ↔ ∃ i < j, f i = c := by
  have hj : j.1 < (List.ofFn f).length := by simp
  refine ⟨(List.ofFn f).take j, (List.ofFn f).drop (j + 1), ?_, fun c => ?_⟩
  · conv_lhs => rw [← List.take_append_drop j.1 (List.ofFn f), List.drop_eq_getElem_cons hj]
    simp
  · rw [List.mem_take_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi' := lt_min_iff.mp hi
      rw [List.length_ofFn] at hi'
      exact ⟨⟨i, hi'.2⟩, hi'.1, by simp⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by simpa using hi, by simp⟩

/-- **Shellings are recursive atom orderings of the dual face poset** (Björner and Wachs). Let
`F 1, …, F t`, with `t ≥ 1`, be faces of a finite simplicial complex `K` such that every face lies
in one of them. The list is a shelling of `K`, not necessarily pure, if and only if it is a
recursive atom ordering of the poset of the faces of `K` and the empty face, ordered by reverse
inclusion, with a least element added. -/
theorem isRecursiveAtomOrder_facets_iff (hK : K.faces.Finite) (h0 : 0 < t)
    (hF : ∀ σ ∈ K, ∃ j, σ ⊆ (F j).1) :
    IsRecursiveAtomOrder ⊥ (List.ofFn fun j => dualFacet (F j)) ↔
      IsNonpureShellingOrder fun j => (F j).1 := by
  classical
  have := finite_dualFaces hK
  constructor
  · intro h
    have hinj : Function.Injective fun j => dualFacet (F j) := List.nodup_ofFn.mp h.isAtomList.1
    have hanti : ∀ ⦃i j⦄, (F i).1 ⊆ (F j).1 → i = j := fun i j hij => by
      have hi : ⊥ ⋖ dualFacet (F i) := (h.isAtomList.2 _).mp (List.mem_ofFn.mpr ⟨i, rfl⟩)
      exact hinj ((hi.eq_or_eq (bot_lt_dualFacet _).le
        (dualFacet_le_iff.mpr hij)).resolve_left (bot_lt_dualFacet _).ne').symm
    refine ⟨fun j => (K.isRelLowerSet_faces (F j).2).1, hanti, fun i j hij => ?_⟩
    cases h with
    | intro _ _ _ _ _ link =>
      obtain ⟨u, v, he, hu⟩ := ofFn_eq_append (fun j => dualFacet (F j)) j
      let ρ : FaceOrEmpty K := ⟨(F i).1 ∩ (F j).1, mem_faceOrEmpty_of_subset
        (σ := ⟨(F j).1, Or.inr (F j).2⟩) Finset.inter_subset_right⟩
      obtain ⟨z, hz, hzy, c, hc, hcz⟩ := link u _ v he (dualFacet (F i)) ((hu _).mpr ⟨i, hij, rfl⟩)
        (dualFace ρ)
        (dualFace_lt_iff.mpr (Finset.inter_subset_right.ssubset_of_ne fun h' =>
          hij.ne' (hanti (Finset.inter_eq_right.mp h'))))
        (dualFace_lt_iff.mpr (Finset.inter_subset_left.ssubset_of_ne fun h' =>
          hij.ne (hanti (Finset.inter_eq_left.mp h'))))
      obtain ⟨z, rfl⟩ := exists_eq_dualFace ((bot_lt_dualFacet _).trans hz.lt).ne'
      obtain ⟨k, hk, rfl⟩ := (hu c).mp hc
      obtain ⟨x, hx, hzx⟩ := dualFace_covBy_iff.mp hz
      have h₁ : (F i).1 ∩ (F j).1 ⊆ (F j).1.erase x := hzx ▸ dualFace_le_iff.mp hzy
      have h₂ : (F j).1.erase x ⊆ (F k).1 := hzx ▸ (dualFace_lt_iff.mp hcz).1
      refine ⟨k, hk, x, hx, fun hxi => ?_, fun y hy => h₂ (Finset.mem_erase.mpr ⟨hy.2, hy.1⟩)⟩
      exact Finset.notMem_erase x (F j).1 (h₁ (Finset.mem_inter.mpr ⟨hxi, hx⟩))
  · intro h
    refine isRecursiveAtomOrder_of_forall_step (isAtomList_dualFacet h0 hF h.2.1)
      (fun a ha m hm => ?_) fun u a v he b hb y hay hby => ?_
    · obtain ⟨σ, rfl⟩ := exists_eq_dualFace ha.lt.ne'
      exact isRecursiveAtomOrder_of_semimodular_above semimodular_dualFaces hm
    · obtain ⟨j, rfl, hu⟩ := exists_eq_of_ofFn_eq_append he
      obtain ⟨i, hij, rfl⟩ := (hu b).mp hb
      obtain ⟨y, rfl⟩ := exists_eq_dualFace ((bot_lt_dualFacet _).trans hay).ne'
      obtain ⟨k, hk, x, hx, hxi, hsub⟩ := h.2.2 hij
      have hsub' : (F j).1.erase x ⊆ (F k).1 := fun y hy =>
        hsub ⟨(Finset.mem_erase.mp hy).2, (Finset.mem_erase.mp hy).1⟩
      refine ⟨dualFace ⟨(F j).1.erase x, mem_faceOrEmpty_of_subset
          (σ := ⟨(F j).1, Or.inr (F j).2⟩) (Finset.erase_subset _ _)⟩,
        dualFace_covBy_iff.mpr ⟨x, hx, rfl⟩, dualFace_le_iff.mpr fun z hz => ?_,
        dualFacet (F k), (hu _).mpr ⟨k, hk, rfl⟩,
        dualFace_lt_iff.mpr (hsub'.ssubset_of_ne fun he => ?_)⟩
      · refine Finset.mem_erase.mpr ⟨?_, (dualFace_lt_iff.mp hay).1 hz⟩
        rintro rfl
        exact hxi ((dualFace_lt_iff.mp hby).1 hz)
      · exact hk.ne (h.2.1 (show (F k).1 ⊆ (F j).1 from he ▸ Finset.erase_subset x (F j).1))

end Shelling

/-- **A finite simplicial complex is shellable if and only if its dual face poset is CL-shellable**
(Björner and Wachs), for complexes that are not necessarily pure. -/
theorem isCLShellable_dualFaces_iff (hK : K.faces.Finite) (hne : K ≠ ⊥) :
    IsCLShellable (DualFaces K) ↔ IsNonpureShellable K := by
  classical
  have := finite_dualFaces hK
  rw [isCLShellable_iff]
  constructor
  · rintro ⟨l, h⟩
    have hl := h.isAtomList
    obtain ⟨σ₀, hσ₀⟩ : ∃ σ, σ ∈ K := by
      by_contra hno
      push Not at hno
      exact hne (SetLike.ext fun σ => iff_of_false (hno σ) id)
    -- the atoms are nonempty faces
    have hex : ∀ a, ⊥ ⋖ a → ∃ σ : Face K, dualFacet σ = a := fun a ha => by
      obtain ⟨σ, rfl⟩ := exists_eq_dualFace ha.lt.ne'
      refine ⟨⟨σ.1, σ.2.resolve_left fun h' => ?_⟩, rfl⟩
      have h₁ := (ha.eq_or_eq (bot_lt_dualFace ⟨σ₀, Or.inr hσ₀⟩).le
        (dualFace_le_iff.mpr (by simp [h']))).resolve_left (bot_lt_dualFace _).ne'
      have h₂ : σ₀ = σ.1 := congrArg Subtype.val (dualFace_injective h₁)
      exact (K.isRelLowerSet_faces hσ₀).1.ne_empty (h₂.trans h')
    choose f hf using fun i : Fin l.length =>
      hex (l.get i) ((hl.2 _).mp (List.get_mem l i))
    have hcov : ∀ σ ∈ K, ∃ i, σ ⊆ (f i).1 := fun σ hσ => by
      obtain ⟨a, ha, haσ⟩ := exists_covBy_le_of_lt (bot_lt_dualFacet ⟨σ, hσ⟩)
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ((hl.2 a).mpr ha)
      exact ⟨i, dualFacet_le_iff.mp ((hf i).le.trans haσ)⟩
    have hof : List.ofFn (fun i => dualFacet (f i)) = l := by
      rw [funext hf, List.ofFn_get]
    refine ⟨l.length, fun i => (f i).1, (isRecursiveAtomOrder_facets_iff hK
      (hcov σ₀ hσ₀).choose.pos hcov).mp (by rwa [hof]), SetLike.ext fun σ => ?_⟩
    rw [mem_ofFacets_iff]
    exact ⟨fun hσ => ⟨(K.isRelLowerSet_faces hσ).1, hcov σ hσ⟩, fun ⟨h₁, i, hi⟩ =>
      (K.isRelLowerSet_faces (f i).2).2 hi h₁⟩
  · rintro ⟨t, F, hF, hKF⟩
    have hmem : ∀ σ, σ ∈ K ↔ σ.Nonempty ∧ ∃ j, σ ⊆ F j := fun σ => by rw [hKF, mem_ofFacets_iff]
    have h0 : 0 < t := by
      by_contra h0
      obtain rfl : t = 0 := by omega
      exact hne (hKF.trans (ofFacets_zero F))
    exact ⟨_, (isRecursiveAtomOrder_facets_iff
      (F := fun j => ⟨F j, (hmem _).mpr ⟨hF.1 j, j, Finset.Subset.rfl⟩⟩) hK h0
      fun σ hσ => ((hmem σ).mp hσ).2).mpr hF⟩

end TopComb.LexShelling
