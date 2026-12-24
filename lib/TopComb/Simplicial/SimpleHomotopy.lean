module

public import TopComb.Nerve.Polyhedron
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.SubdivisionCollapse
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence

/-!
# Simple homotopy type of finite simplicial complexes

D. N. Kozlov, *Combinatorial Algebraic Topology*, Sections 6.4 and 6.5, pp. 94–95.

Complexes are `PreAbstractSimplicialComplex`es: sets of nonempty finite sets closed under nonempty
subsets. The complex whose only simplex is the empty set is `⊥`.

* `TopComb.collapsesTo_deletion_of_insert_mem`: if a vertex `x ∉ σ` can be added to every face that
  contains the nonempty set `σ`, the complex collapses to the subcomplex of the faces that do not
  contain `σ`.
* `TopComb.collapsesTo_deletion_of_forall_subset`: the removal of all faces between `τ` and `σ`,
  when `σ` contains every face above `τ`, is a sequence of elementary collapses.
* `TopComb.exists_retraction_realization_of_collapsesTo`: a collapse gives a strong deformation
  retraction of the whole realization.
* `TopComb.FormalDeformation`: a finite sequence of elementary collapses and expansions of
  complexes on one vertex type.
* `TopComb.SameSimpleHomotopyType`: two finite complexes, possibly on different vertex types, have
  the same simple homotopy type if copies of them on the vertex set `ℕ` are joined by a formal
  deformation. This is an equivalence relation (`refl`, `symm`, `trans`), invariant under injective
  relabellings (`map_of_injOn`) and under collapses (`of_collapsesTo`), and on an infinite vertex
  type it is the relation `FormalDeformation` (`sameSimpleHomotopyType_iff_formalDeformation`).
* `TopComb.SameSimpleHomotopyType.nonempty_homotopyEquiv`: the polyhedra of complexes of the same
  simple homotopy type are homotopy equivalent.
* `TopComb.formalDeformation_stellarSubdivision`: a stellar subdivision at a new vertex is a formal
  deformation.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.Nerve
open scoped ContinuousMap

namespace TopComb

variable {ι : Type*}

/-! ### Collapses that remove everything above a face -/

section Dominated

variable [DecidableEq ι]

private theorem collapsesTo_deletion_aux {σ : Finset ι} {x : ι} (hxσ : x ∉ σ)
    (hσ : σ.Nonempty) : ∀ (n : ℕ) (K : PreAbstractSimplicialComplex ι),
      {ρ : Finset ι | ρ ∈ K ∧ σ ⊆ ρ}.Finite → {ρ : Finset ι | ρ ∈ K ∧ σ ⊆ ρ}.ncard ≤ n →
      (∀ ρ ∈ K, σ ⊆ ρ → insert x ρ ∈ K) → CollapsesTo K (deletion K σ) := by
  intro n
  induction n with
  | zero =>
    intro K hfin hn _
    have hempty := (Set.ncard_eq_zero hfin).mp (Nat.le_zero.mp hn)
    have hK : deletion K σ = K := by
      refine SetLike.ext fun ρ => mem_deletion.trans ⟨And.left, fun hρ => ⟨hρ, fun h => ?_⟩⟩
      exact (hempty ▸ (⟨hρ, h⟩ : ρ ∈ {ρ : Finset ι | ρ ∈ K ∧ σ ⊆ ρ}) : ρ ∈ (∅ : Set (Finset ι)))
    rw [hK]
  | succ n ih =>
    intro K hfin hn hdom
    by_cases hempty : ∃ ρ ∈ K, σ ⊆ ρ
    · obtain ⟨ρ₀, hρ₀, hσρ₀⟩ := hempty
      have hfin' : {ρ : Finset ι | ρ ∈ K ∧ σ ⊆ ρ ∧ x ∉ ρ}.Finite :=
        hfin.subset fun ρ h => ⟨h.1, h.2.1⟩
      have hsub : σ ⊆ ρ₀.erase x := fun y hy =>
        Finset.mem_erase.2 ⟨fun h => hxσ (h ▸ hy), hσρ₀ hy⟩
      have hne : {ρ : Finset ι | ρ ∈ K ∧ σ ⊆ ρ ∧ x ∉ ρ}.Nonempty :=
        ⟨ρ₀.erase x, (K.isRelLowerSet_faces hρ₀).2 (Finset.erase_subset _ _) (hσ.mono hsub),
          hsub, Finset.notMem_erase _ _⟩
      obtain ⟨ρ, ⟨hρ, hσρ, hxρ⟩, hmax⟩ := hfin'.exists_maximal hne
      have hfree : IsFreePair K ρ (insert x ρ) :=
        { lower_mem := hρ
          upper_mem := hdom ρ hρ hσρ
          lower_ssubset_upper := Finset.ssubset_insert hxρ
          eq_lower_or_eq_upper := by
            intro ω hω hρω
            by_cases hx : x ∈ ω
            · right
              have hsub' : ρ ⊆ ω.erase x := fun y hy =>
                Finset.mem_erase.2 ⟨fun h => hxρ (h ▸ hy), hρω hy⟩
              have hle := hmax ⟨(K.isRelLowerSet_faces hω).2 (Finset.erase_subset _ _)
                ((hσ.mono hσρ).mono hsub'), hσρ.trans hsub', Finset.notMem_erase _ _⟩ hsub'
              rw [Finset.Subset.antisymm hsub' hle, Finset.insert_erase hx]
            · exact Or.inl (Finset.Subset.antisymm (hmax ⟨hω, hσρ.trans hρω, hx⟩ hρω) hρω) }
      have hlt : {τ : Finset ι | τ ∈ deletion K ρ ∧ σ ⊆ τ} ⊂ {τ : Finset ι | τ ∈ K ∧ σ ⊆ τ} := by
        refine ⟨fun τ h => ⟨deletion_le h.1, h.2⟩, fun h => ?_⟩
        exact (mem_deletion.1 (h (⟨hρ, hσρ⟩ : ρ ∈ {τ : Finset ι | τ ∈ K ∧ σ ⊆ τ})).1).2
          Finset.Subset.rfl
      have hstep := ih (deletion K ρ) (hfin.subset hlt.subset)
        (by have := Set.ncard_lt_ncard hlt hfin; omega) (by
          intro τ hτ hστ
          obtain ⟨hτK, hρτ⟩ := mem_deletion.1 hτ
          refine mem_deletion.2 ⟨hdom τ hτK hστ, fun h => hρτ fun y hy => ?_⟩
          exact (Finset.mem_insert.1 (h hy)).resolve_left fun e => hxρ (e ▸ hy))
      have hdel : deletion (deletion K ρ) σ = deletion K σ := by
        refine SetLike.ext fun τ => ?_
        simp only [mem_deletion]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h' => h.2 (hσρ.trans h')⟩, h.2⟩⟩
      rw [hdel] at hstep
      exact CollapsesTo.head (.of_isFreePair hfree rfl) hstep
    · have hK : deletion K σ = K :=
        SetLike.ext fun ρ => mem_deletion.trans
          ⟨And.left, fun hρ => ⟨hρ, fun h => hempty ⟨ρ, hρ, h⟩⟩⟩
      rw [hK]

/-- If a vertex `x` outside the nonempty set `σ` can be added to every face of `K` that contains
`σ`, and there are finitely many such faces, then `K` collapses to the subcomplex of the faces that
do not contain `σ`. For a single vertex `σ` this is the removal of a dominated vertex. -/
theorem collapsesTo_deletion_of_insert_mem {K : PreAbstractSimplicialComplex ι} {σ : Finset ι}
    {x : ι} (hσ : σ.Nonempty) (hxσ : x ∉ σ) (hfin : {ρ : Finset ι | ρ ∈ K ∧ σ ⊆ ρ}.Finite)
    (hdom : ∀ ρ ∈ K, σ ⊆ ρ → insert x ρ ∈ K) : CollapsesTo K (deletion K σ) :=
  collapsesTo_deletion_aux hxσ hσ _ K hfin le_rfl hdom

/-- **Collapses that are not elementary.** Let `τ` be a proper nonempty subset of a face `σ` of
`K` such that every face that contains `τ` lies in `σ`. Then the removal of all faces between `τ`
and `σ` is a finite sequence of elementary collapses. -/
theorem collapsesTo_deletion_of_forall_subset {K : PreAbstractSimplicialComplex ι}
    {τ σ : Finset ι} (hτ : τ.Nonempty) (hσ : σ ∈ K) (hτσ : τ ⊂ σ)
    (h : ∀ ρ ∈ K, τ ⊆ ρ → ρ ⊆ σ) : CollapsesTo K (deletion K τ) := by
  obtain ⟨x, hxσ, hxτ⟩ := Finset.exists_of_ssubset hτσ
  refine collapsesTo_deletion_of_insert_mem hτ hxτ
    (σ.powerset.finite_toSet.subset fun ρ hρ => ?_) fun ρ hρ hτρ => ?_
  · exact Finset.mem_coe.2 (Finset.mem_powerset.2 (h ρ hρ.1 hρ.2))
  · exact (K.isRelLowerSet_faces hσ).2 (Finset.insert_subset hxσ (h ρ hρ hτρ))
      (Finset.insert_nonempty _ _)

end Dominated

/-! ### Formal deformations -/

/-- A **formal deformation** from `K` to `L`: a finite sequence of elementary collapses and
elementary expansions (the inverse operation) that leads from `K` to `L`. -/
def FormalDeformation (K L : PreAbstractSimplicialComplex ι) : Prop :=
  Relation.ReflTransGen (fun A B => ElementaryCollapsesTo A B ∨ ElementaryCollapsesTo B A) K L

namespace FormalDeformation

variable {K L M : PreAbstractSimplicialComplex ι}

@[refl]
theorem refl (K : PreAbstractSimplicialComplex ι) : FormalDeformation K K :=
  Relation.ReflTransGen.refl

@[symm]
theorem symm (h : FormalDeformation K L) : FormalDeformation L K := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih

@[trans]
theorem trans (h : FormalDeformation K L) (h' : FormalDeformation L M) : FormalDeformation K M :=
  Relation.ReflTransGen.trans h h'

/-- A collapse is a formal deformation. -/
theorem of_collapsesTo (h : CollapsesTo K L) : FormalDeformation K L := by
  induction h using CollapsesTo.trans_induction_on with
  | refl K => exact refl K
  | single h => exact Relation.ReflTransGen.single (Or.inl h)
  | trans _ _ ih ih' => exact ih.trans ih'

/-- Formal deformations preserve finiteness. -/
theorem finite_faces (h : FormalDeformation K L) (hK : K.faces.Finite) : L.faces.Finite := by
  induction h with
  | refl => exact hK
  | tail _ hstep ih =>
    rcases hstep with h | h
    · exact ih.subset h.le
    · exact (CollapsesTo.single h).finite_faces ih

/-- Formal deformations are carried to formal deformations by injective maps of vertices. -/
theorem map {κ : Type*} [DecidableEq κ] (h : FormalDeformation K L) {f : ι → κ}
    (hf : Function.Injective f) : FormalDeformation (K.map f) (L.map f) := by
  induction h with
  | refl => exact refl _
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.tail ih (hstep.imp (fun h => h.map f hf) fun h => h.map f hf)

end FormalDeformation

section Stellar

variable [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} {v : ι}

/-- Gluing the cone with a new apex `v` over the closed star of `σ` to `K`, and then removing all
faces that contain `σ`, gives the stellar subdivision of `K` at `σ`. -/
theorem deletion_sup_coneOn_closedStar (hσ : σ ∈ K) (hv : ({v} : Finset ι) ∉ K) :
    deletion (K ⊔ coneOn (closedStar K σ) v) σ = stellarSubdivision K σ v := by
  have hvσ : v ∉ σ := notMem_of_singleton_notMem hv hσ
  have hv' : ({v} : Finset ι) ∉ closedStar K σ := fun h => hv (closedStar_le h)
  refine SetLike.ext fun τ => ?_
  rw [mem_deletion, mem_stellarSubdivision_iff]
  have hsup : τ ∈ K ⊔ coneOn (closedStar K σ) v ↔ τ ∈ K ∨ τ ∈ coneOn (closedStar K σ) v :=
    Iff.rfl
  rw [hsup, mem_coneOn_iff_of_notMem hv']
  by_cases hvτ : v ∈ τ
  · have hτK : τ ∉ K := fun h => notMem_of_singleton_notMem hv h hvτ
    have hsub : σ ⊆ τ.erase v ↔ σ ⊆ τ :=
      ⟨fun h => h.trans (Finset.erase_subset _ _), fun h y hy =>
        Finset.mem_erase.2 ⟨fun e => hvσ (e ▸ hy), h hy⟩⟩
    have hmem : (τ = {v} ∨ τ.erase v ∈ closedStar K σ) ↔ τ.erase v ∪ σ ∈ K := by
      rw [mem_closedStar_nonempty]
      constructor
      · rintro (rfl | h)
        · simpa using hσ
        · exact h.2
      · intro h
        rcases (τ.erase v).eq_empty_or_nonempty with he | hne
        · exact Or.inl (((Finset.erase_eq_empty_iff _ _).1 he).resolve_left
            fun h0 => by simp [h0] at hvτ)
        · exact Or.inr ⟨hne, h⟩
    simp only [hvτ, hτK, hmem, hsub, not_true_eq_false, false_and, true_and, false_or]
    exact and_comm
  · simp only [hvτ, not_false_eq_true, true_and, false_and, or_false]
    exact and_congr_left' (or_iff_left_of_imp fun h => closedStar_le h)

/-- **A stellar subdivision is a formal deformation**: if `σ` is a face of the finite complex `K`
and `v` is not a vertex of `K`, first the cone with apex `v` over the closed star of `σ` is added by
elementary expansions, and then the faces that contain `σ` are removed by elementary collapses. -/
theorem formalDeformation_stellarSubdivision (hK : K.faces.Finite) (hσ : σ ∈ K)
    (hv : ({v} : Finset ι) ∉ K) : FormalDeformation K (stellarSubdivision K σ v) := by
  have hvσ : v ∉ σ := notMem_of_singleton_notMem hv hσ
  have hfin : (closedStar K σ).faces.Finite := hK.subset closedStar_le
  have h₁ : CollapsesTo (K ⊔ coneOn (closedStar K σ) v) K :=
    (collapsesTo_sup_coneOn_iff closedStar_le hv).2 (collapsible_closedStar hfin hσ)
  have h₂ : CollapsesTo (K ⊔ coneOn (closedStar K σ) v)
      (deletion (K ⊔ coneOn (closedStar K σ) v) σ) := by
    refine collapsesTo_deletion_of_insert_mem (K.isRelLowerSet_faces hσ).1 hvσ
      ((hK.union (finite_faces_coneOn hfin v)).subset fun ρ h => h.1) ?_
    rintro ρ (hρ | hρ) hσρ
    · refine Or.inr (insert_mem_coneOn (mem_closedStar_nonempty.2
        ⟨(K.isRelLowerSet_faces hρ).1, ?_⟩))
      rwa [Finset.union_eq_left.2 hσρ]
    · exact Or.inr ((isCone_coneOn (closedStar K σ) v).insert_mem hρ)
  rw [deletion_sup_coneOn_closedStar hσ hv] at h₂
  exact (FormalDeformation.of_collapsesTo h₁).symm.trans (.of_collapsesTo h₂)

end Stellar

/-! ### Relabelling -/

section Relabel

/-- The image of a finite complex under a map of vertices is finite. -/
theorem finite_faces_map {κ : Type*} [DecidableEq κ] {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (f : ι → κ) : (K.map f).faces.Finite := by
  rw [faces_map]
  exact hK.image _

/-- A finite complex has finitely many vertices. -/
theorem finite_vertices_of_finite_faces {κ : Type*} {K : PreAbstractSimplicialComplex κ}
    (hK : K.faces.Finite) : {x : κ | ({x} : Finset κ) ∈ K}.Finite :=
  hK.preimage (Finset.singleton_injective.injOn (s := (fun x : κ => ({x} : Finset κ)) ⁻¹' K.faces))

variable [DecidableEq ι]

private theorem image_update_of_notMem {τ : Finset ι} {v w : ι} (hv : v ∉ τ) :
    τ.image (Function.update id v w) = τ := by
  rw [Finset.image_congr (g := id) fun x hx => Function.update_of_ne
    (fun h : x = v => hv (h ▸ Finset.mem_coe.1 hx)) w id, Finset.image_id]

/-- The stellar subdivision at a vertex `v` with the new vertex `w` renames `v` to `w`. -/
theorem stellarSubdivision_singleton_eq_map {K : PreAbstractSimplicialComplex ι} {v w : ι}
    (hv : ({v} : Finset ι) ∈ K) (hw : ({w} : Finset ι) ∉ K) :
    stellarSubdivision K {v} w = K.map (Function.update id v w) := by
  have hvw : v ≠ w := fun h => hw (h ▸ hv)
  refine SetLike.ext fun τ => ?_
  rw [mem_stellarSubdivision_iff, mem_map_iff]
  constructor
  · rintro (⟨-, hτ, hvτ⟩ | ⟨hwτ, hvτ, hτ⟩)
    · exact ⟨τ, hτ, image_update_of_notMem fun h => hvτ (Finset.singleton_subset_iff.2 h)⟩
    · refine ⟨_, hτ, ?_⟩
      rw [Finset.image_union, Finset.image_singleton, Function.update_self,
        image_update_of_notMem fun h => hvτ (Finset.singleton_subset_iff.2 h),
        Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hwτ]
  · rintro ⟨σ, hσ, rfl⟩
    have hwσ : w ∉ σ := notMem_of_singleton_notMem hw hσ
    by_cases hvσ : v ∈ σ
    · have himg : σ.image (Function.update id v w) = insert w (σ.erase v) := by
        conv_lhs => rw [← Finset.insert_erase hvσ]
        rw [Finset.image_insert, Function.update_self,
          image_update_of_notMem (Finset.notMem_erase v σ)]
      have hw' : w ∉ σ.erase v := fun h => hwσ (Finset.mem_of_mem_erase h)
      rw [himg, Finset.erase_insert hw']
      refine Or.inr ⟨Finset.mem_insert_self _ _, fun h => ?_, ?_⟩
      · exact Finset.notMem_erase v σ (Finset.singleton_subset_iff.1 h)
      · rwa [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hvσ]
    · rw [image_update_of_notMem hvσ]
      exact Or.inl ⟨hwσ, hσ, fun h => hvσ (Finset.singleton_subset_iff.1 h)⟩

/-- Renaming the vertices of a finite complex by new vertices is a formal deformation. -/
theorem formalDeformation_map_of_fresh {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    {e : ι → ι} (he : Set.InjOn e {x | ({x} : Finset ι) ∈ K})
    (hfresh : ∀ x, ({x} : Finset ι) ∈ K → ({e x} : Finset ι) ∉ K) :
    FormalDeformation K (K.map e) := by
  classical
  have key : ∀ S : Finset ι, (∀ x ∈ S, ({x} : Finset ι) ∈ K) →
      FormalDeformation K (K.map fun x => if x ∈ S then e x else x) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have h : (K.map fun x => if x ∈ (∅ : Finset ι) then e x else x) = K := by
        simp only [Finset.notMem_empty, ite_false]
        exact map_id
      rw [h]
    | insert v S hvS ih =>
      intro hS
      have hv := hS v (Finset.mem_insert_self _ _)
      have hS' : ∀ x ∈ S, ({x} : Finset ι) ∈ K := fun x hx => hS x (Finset.mem_insert_of_mem hx)
      refine (ih hS').trans ?_
      have hv' : ({v} : Finset ι) ∈ K.map fun x => if x ∈ S then e x else x :=
        singleton_mem_map_iff.2 ⟨v, hv, ite_eq_right hvS⟩
      have hev : ({e v} : Finset ι) ∉ K.map fun x => if x ∈ S then e x else x := by
        intro h
        obtain ⟨x, hx, hxe⟩ := singleton_mem_map_iff.1 h
        split_ifs at hxe with hxS
        · exact hvS (he hx hv hxe ▸ hxS)
        · exact hfresh v hv (hxe ▸ hx)
      have hstep := formalDeformation_stellarSubdivision (finite_faces_map hK _) hv' hev
      rw [stellarSubdivision_singleton_eq_map hv' hev, map_map] at hstep
      refine (congrArg (FormalDeformation _) (map_congr fun x hx => ?_)).mp hstep
      simp only [Function.comp_apply, Finset.mem_insert]
      by_cases hxv : x = v
      · subst hxv
        simp [hvS]
      · by_cases hxS : x ∈ S
        · have hne : e x ≠ v := fun h => hfresh x hx (h ▸ hv)
          simp [hxS, hne]
        · simp [hxS, hxv]
  have h := key (faceUnion hK) fun x hx => (mem_faceUnion hK).1 hx
  refine (congrArg (FormalDeformation _) (map_congr fun x hx => ?_)).mp h
  exact ite_eq_left ((mem_faceUnion hK).2 hx)

omit [DecidableEq ι] in
/-- A finite set can be mapped injectively to an infinite type outside a given finite set. -/
theorem exists_injOn_notMem [Infinite ι] {α : Type*} {S : Set α} (hS : S.Finite) {T : Set ι}
    (hT : T.Finite) : ∃ t : α → ι, S.InjOn t ∧ ∀ x, t x ∉ T := by
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_injOn.1 hS.countable
  have : Infinite ↥Tᶜ := hT.infinite_compl.to_subtype
  let g : ℕ ↪ ↥Tᶜ := Infinite.natEmbedding _
  exact ⟨fun x => (g (f x)).1, fun x hx y hy h => hf hx hy (g.injective (Subtype.ext h)),
    fun x => (g (f x)).2⟩

/-- Two images of `K` under maps that are injective on its vertices are related by a map that is
injective on the vertices. -/
private theorem exists_map_map_eq {α κ μ : Type*} [DecidableEq κ] [DecidableEq μ] [Nonempty α]
    {K : PreAbstractSimplicialComplex α} {f : α → κ} {g : α → μ}
    (hf : Set.InjOn f {x | ({x} : Finset α) ∈ K}) (hg : Set.InjOn g {x | ({x} : Finset α) ∈ K}) :
    ∃ e : κ → μ, Set.InjOn e {y | ({y} : Finset κ) ∈ K.map f} ∧ (K.map f).map e = K.map g ∧
      ∀ y, ∃ x, g x = e y := by
  have hinv := hf.leftInvOn_invFunOn
  refine ⟨g ∘ Function.invFunOn f {x | ({x} : Finset α) ∈ K}, fun x hx y hy hxy => ?_, ?_,
    fun y => ⟨_, rfl⟩⟩
  · obtain ⟨a, ha, rfl⟩ := singleton_mem_map_iff.1 hx
    obtain ⟨b, hb, rfl⟩ := singleton_mem_map_iff.1 hy
    simp only [Function.comp_apply, hinv ha, hinv hb] at hxy
    rw [hg ha hb hxy]
  · rw [map_map]
    exact map_congr fun x hx => congrArg g (hinv hx)

/-- On an infinite vertex type, every relabelling of a finite complex that is injective on the
vertices is a formal deformation. -/
theorem formalDeformation_map [Infinite ι] {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) {e : ι → ι} (he : Set.InjOn e {x | ({x} : Finset ι) ∈ K}) :
    FormalDeformation K (K.map e) := by
  classical
  obtain ⟨t, ht, htT⟩ := exists_injOn_notMem (finite_vertices_of_finite_faces hK)
    ((finite_vertices_of_finite_faces hK).union
      (finite_vertices_of_finite_faces (finite_faces_map hK e)))
  have h₁ : FormalDeformation K (K.map t) :=
    formalDeformation_map_of_fresh hK ht fun x _ h => htT x (Or.inl h)
  refine h₁.trans ?_
  obtain ⟨u, hu, hue, hut⟩ := exists_map_map_eq (K := K) he ht
  rw [← hue]
  refine (formalDeformation_map_of_fresh (finite_faces_map hK e) hu fun x _ h => ?_).symm
  obtain ⟨y, hy⟩ := hut x
  exact htT y (Or.inr (hy ▸ h))

/-- A map that is injective on the vertices of `K` factors, on `K`, as an injective map into a
larger vertex type. -/
private theorem exists_injective_map_eq {κ : Type*} [DecidableEq κ] {S : Set ι} {f : ι → κ}
    (hf : S.InjOn f) : ∃ g : ι → κ ⊕ ι, Function.Injective g ∧
      ∀ K : PreAbstractSimplicialComplex ι, (∀ x, ({x} : Finset ι) ∈ K → x ∈ S) →
        K.map g = (K.map f).map Sum.inl := by
  classical
  refine ⟨fun x => if x ∈ S then Sum.inl (f x) else Sum.inr x, fun x y hxy => ?_, fun K hK => ?_⟩
  · by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp only [hx, hy, ↓reduceIte,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hxy
    · exact hf hx hy hxy
    · exact hxy
  · rw [map_map]
    exact map_congr fun x hx => ite_eq_left (hK x hx)

/-- A collapse is carried to a collapse by a map that is injective on the vertices. -/
theorem collapsesTo_map_of_injOn {κ : Type*} [DecidableEq κ]
    {K L : PreAbstractSimplicialComplex ι} (h : CollapsesTo K L) {f : ι → κ}
    (hf : Set.InjOn f {x | ({x} : Finset ι) ∈ K}) : CollapsesTo (K.map f) (L.map f) := by
  obtain ⟨g, hg, hgf⟩ := exists_injective_map_eq hf
  rw [← CollapsesTo.map_iff_of_injective Sum.inl (Sum.inl_injective (β := ι)),
    ← hgf K fun _ => id, ← hgf L fun _ hx => h.le hx]
  exact h.map g hg

/-- The polyhedron of a complex is homeomorphic to that of its image under a map that is injective
on the vertices. -/
theorem nonempty_homeomorph_map {κ : Type*} [DecidableEq κ] {K : PreAbstractSimplicialComplex ι}
    {f : ι → κ} (hf : Set.InjOn f {x | ({x} : Finset ι) ∈ K}) :
    Nonempty (Poly K ≃ₜ Poly (K.map f)) := by
  obtain ⟨g, hg, hgf⟩ := exists_injective_map_eq hf
  exact ⟨(relabelHomeomorph K ⟨g, hg⟩).trans ((congrHomeomorph (hgf K fun _ => id)).trans
    (relabelHomeomorph (K.map f) ⟨Sum.inl, Sum.inl_injective⟩).symm)⟩

open AbstractSimplicialComplex in
omit [DecidableEq ι] in
/-- A collapse of a simplicial complex `A` to `L` gives a strong deformation retraction of the
whole realization of `A` onto the points with support in `L`. -/
theorem exists_retraction_realization_of_collapsesTo {A : AbstractSimplicialComplex ι}
    {L : PreAbstractSimplicialComplex ι} (h : CollapsesTo A.toPreAbstractSimplicialComplex L) :
    let Y : Set (Realization A) := {x | x.1.support ∈ L}
    ∃ r : C(Realization A, Y), (∀ y : Y, r y = y) ∧
      (ContinuousMap.id (Realization A)).HomotopicRel
        (ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩ r) Y := by
  obtain ⟨r, hr, ⟨H⟩⟩ := h.exists_strong_deformation_retraction le_rfl
  let e : C(Realization A, {x : Realization A | x.1.support ∈ A.toPreAbstractSimplicialComplex}) :=
    ⟨fun x => ⟨x, support_mem A x⟩, continuous_id.subtype_mk _⟩
  refine ⟨r.comp e, fun y => hr y, ⟨⟨⟨⟨fun p => (H (p.1, e p.2)).1, ?_⟩, fun x => ?_, fun x => ?_⟩,
    fun t x hx => ?_⟩⟩⟩
  · exact continuous_subtype_val.comp (H.continuous.comp
      (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
  · exact congrArg Subtype.val (H.apply_zero (e x))
  · exact congrArg Subtype.val (H.apply_one (e x))
  · exact congrArg Subtype.val (H.eq_fst t (x := e x) ⟨⟨x, hx⟩, rfl⟩)

omit [DecidableEq ι] in
/-- A collapse gives a homotopy equivalence of polyhedra. -/
theorem nonempty_homotopyEquiv_of_collapsesTo {K L : PreAbstractSimplicialComplex ι}
    (h : CollapsesTo K L) : Nonempty (Poly K ≃ₕ Poly L) := by
  obtain ⟨r, hr, ⟨H⟩⟩ := h.exists_strong_deformation_retraction
    (PreAbstractSimplicialComplex.le_top K)
  exact ⟨⟨r, _, ⟨H.toHomotopy.symm⟩,
    ⟨(ContinuousMap.Homotopy.refl _).cast (ContinuousMap.ext fun x => (hr x).symm) rfl⟩⟩⟩

omit [DecidableEq ι] in
/-- A formal deformation gives a homotopy equivalence of polyhedra. -/
theorem FormalDeformation.nonempty_homotopyEquiv {K L : PreAbstractSimplicialComplex ι}
    (h : FormalDeformation K L) : Nonempty (Poly K ≃ₕ Poly L) := by
  induction h with
  | refl => exact ⟨.refl _⟩
  | tail _ hstep ih =>
    obtain ⟨e⟩ := ih
    rcases hstep with h | h
    · obtain ⟨e'⟩ := nonempty_homotopyEquiv_of_collapsesTo (.single h)
      exact ⟨e.trans e'⟩
    · obtain ⟨e'⟩ := nonempty_homotopyEquiv_of_collapsesTo (.single h)
      exact ⟨e.trans e'.symm⟩

end Relabel

/-! ### The simple homotopy type -/

/-- **Simple homotopy type.** Two finite complexes, whose vertices may belong to different types,
have the same simple homotopy type if some copies of them with vertices in `ℕ` are joined by a
finite sequence of elementary collapses and expansions. This relation on finite complexes is the
equivalence relation generated by isomorphisms and elementary collapses. -/
def SameSimpleHomotopyType {α β : Type*} (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) : Prop :=
  K.faces.Finite ∧ L.faces.Finite ∧ ∃ (f : α → ℕ) (g : β → ℕ),
    Set.InjOn f {x | ({x} : Finset α) ∈ K} ∧ Set.InjOn g {y | ({y} : Finset β) ∈ L} ∧
      FormalDeformation (K.map f) (L.map g)

namespace SameSimpleHomotopyType

variable {α β γ : Type*} {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
  {M : PreAbstractSimplicialComplex γ}

theorem finite_left (h : SameSimpleHomotopyType K L) : K.faces.Finite := h.1

theorem finite_right (h : SameSimpleHomotopyType K L) : L.faces.Finite := h.2.1

theorem refl (hK : K.faces.Finite) : SameSimpleHomotopyType K K := by
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_injOn.1 (finite_vertices_of_finite_faces hK).countable
  exact ⟨hK, hK, f, f, hf, hf, .refl _⟩

theorem symm (h : SameSimpleHomotopyType K L) : SameSimpleHomotopyType L K := by
  obtain ⟨hK, hL, f, g, hf, hg, h⟩ := h
  exact ⟨hL, hK, g, f, hg, hf, h.symm⟩

/-- Any two copies in `ℕ` of a finite complex are joined by a formal deformation. -/
private theorem formalDeformation_map_map (hK : K.faces.Finite) {f g : α → ℕ}
    (hf : Set.InjOn f {x | ({x} : Finset α) ∈ K}) (hg : Set.InjOn g {x | ({x} : Finset α) ∈ K}) :
    FormalDeformation (K.map f) (K.map g) := by
  classical
  by_cases hne : ∃ x : α, ({x} : Finset α) ∈ K
  · have : Nonempty α := hne.nonempty
    obtain ⟨e, he, heg, -⟩ := exists_map_map_eq (K := K) hf hg
    rw [← heg]
    exact formalDeformation_map (finite_faces_map hK f) he
  · rw [map_congr fun x hx => (hne ⟨x, hx⟩).elim]

theorem trans (h : SameSimpleHomotopyType K L) (h' : SameSimpleHomotopyType L M) :
    SameSimpleHomotopyType K M := by
  obtain ⟨hK, hL, f, g, hf, hg, h⟩ := h
  obtain ⟨-, hM, g', k, hg', hk, h'⟩ := h'
  exact ⟨hK, hM, f, k, hf, hk, (h.trans (formalDeformation_map_map hL hg hg')).trans h'⟩

/-- A collapse preserves the simple homotopy type. -/
theorem of_collapsesTo {K L : PreAbstractSimplicialComplex α} (hK : K.faces.Finite)
    (h : CollapsesTo K L) : SameSimpleHomotopyType K L := by
  classical
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_injOn.1 (finite_vertices_of_finite_faces hK).countable
  exact ⟨hK, hK.subset h.le, f, f, hf, hf.mono fun _ hx => h.le hx,
    .of_collapsesTo (collapsesTo_map_of_injOn h hf)⟩

/-- A formal deformation preserves the simple homotopy type. -/
theorem of_formalDeformation {K L : PreAbstractSimplicialComplex α} (hK : K.faces.Finite)
    (h : FormalDeformation K L) : SameSimpleHomotopyType K L := by
  induction h with
  | refl => exact refl hK
  | tail _ hstep ih =>
    rcases hstep with h | h
    · exact ih.trans (of_collapsesTo ih.finite_right (.single h))
    · exact ih.trans
        (of_collapsesTo ((CollapsesTo.single h).finite_faces ih.finite_right) (.single h)).symm

/-- **Isomorphic complexes have the same simple homotopy type**: `K` and its image under a map that
is injective on the vertices of `K`. -/
theorem map_of_injOn [DecidableEq β] (hK : K.faces.Finite) {e : α → β}
    (he : Set.InjOn e {x | ({x} : Finset α) ∈ K}) : SameSimpleHomotopyType K (K.map e) := by
  obtain ⟨g, hg⟩ := Set.countable_iff_exists_injOn.1
    (finite_vertices_of_finite_faces (finite_faces_map hK e)).countable
  refine ⟨hK, finite_faces_map hK e, g ∘ e, g, ?_, hg, ?_⟩
  · intro x hx y hy hxy
    exact he hx hy (hg (singleton_mem_map_iff.2 ⟨x, hx, rfl⟩)
      (singleton_mem_map_iff.2 ⟨y, hy, rfl⟩) hxy)
  · rw [map_map]

/-- A finite complex and its image under an injective map have the same simple homotopy type. -/
theorem map [DecidableEq β] (hK : K.faces.Finite) {e : α → β} (he : Function.Injective e) :
    SameSimpleHomotopyType K (K.map e) :=
  map_of_injOn hK he.injOn

/-- Any two finite collapsible complexes have the same simple homotopy type. -/
theorem of_collapsible (hK : Collapsible K) (hL : Collapsible L) :
    SameSimpleHomotopyType K L := by
  classical
  have hKf := hK.finite_faces
  have hLf := hL.finite_faces
  obtain ⟨v, hv⟩ := collapsible_iff.1 hK
  obtain ⟨w, hw⟩ := collapsible_iff.1 hL
  refine (of_collapsesTo hKf hv).trans
    (SameSimpleHomotopyType.trans ?_ (of_collapsesTo hLf hw).symm)
  have h := map_of_injOn (K := point v) (e := fun _ : α => w) (hKf.subset hv.le) fun x hx y hy _ =>
    (singleton_mem_point.1 hx).trans (singleton_mem_point.1 hy).symm
  rwa [map_point] at h

/-- **Complexes of the same simple homotopy type are homotopy equivalent**: their polyhedra are. -/
theorem nonempty_homotopyEquiv (h : SameSimpleHomotopyType K L) : Nonempty (Poly K ≃ₕ Poly L) := by
  classical
  obtain ⟨-, -, f, g, hf, hg, h⟩ := h
  obtain ⟨e₁⟩ := nonempty_homeomorph_map hf
  obtain ⟨e₂⟩ := nonempty_homeomorph_map hg
  obtain ⟨e⟩ := h.nonempty_homotopyEquiv
  exact ⟨(e₁.toHomotopyEquiv.trans e).trans e₂.symm.toHomotopyEquiv⟩

end SameSimpleHomotopyType

/-- On an infinite vertex type, two finite complexes have the same simple homotopy type if and only
if there is a formal deformation from one to the other. -/
theorem sameSimpleHomotopyType_iff_formalDeformation [Infinite ι]
    {K L : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) :
    SameSimpleHomotopyType K L ↔ FormalDeformation K L := by
  classical
  refine ⟨?_, .of_formalDeformation hK⟩
  rintro ⟨-, hL, f, g, hf, hg, h⟩
  let j : ℕ ↪ ι := Infinite.natEmbedding ι
  have h' := h.map j.injective
  rw [map_map, map_map] at h'
  exact ((formalDeformation_map hK
    (j.injective.injOn.comp hf (Set.mapsTo_univ _ _))).trans h').trans
    (formalDeformation_map hL (j.injective.injOn.comp hg (Set.mapsTo_univ _ _))).symm

end TopComb
