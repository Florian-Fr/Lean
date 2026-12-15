module

public import TopComb.Nerve.Polyhedron
public import TauCeti.Topology.Homotopy.Attach
public import TauCeti.Topology.Homotopy.Extension.DeformationRetract
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Link

/-!
# The gluing lemma

If a precomplex is `M ⊔ N` with `|N|` and `|M ⊓ N|` contractible, the inclusion `|M| ↪ |M ⊔ N|`
is a homotopy equivalence (`TopComb.Nerve.exists_homotopyEquiv_inclusion_sup`). The proof: the
inclusion `|M ⊓ N| ↪ |N|` is a map of contractible spaces and a cofibration, so `|N|` strong
deformation retracts onto `|M ⊓ N|`; this deformation extends by the identity over `|M|`, and its
end is a retraction of `|M ⊔ N|` onto `|M|` homotopic to the identity. No finiteness is needed.

Consequences:
* `TopComb.Nerve.exists_homotopyEquiv_deletion_of_contractible_link`: removing a vertex whose link
  is contractible does not change the homotopy type;
* `TopComb.Nerve.contractibleSpace_poly_join`: the join of a contractible precomplex with a finite
  precomplex is contractible.

Homotopy equivalences that are inclusions are stated with `IsInclusion`: the map does not move
points of the realization of the full simplex; `TopComb.Nerve.polyInclusion h` is the inclusion
`|P| ↪ |Q|` for `h : P ≤ Q`.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex ContinuousMap
open scoped unitInterval

namespace TopComb.Nerve

section Contractible

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Any two maps into a contractible space are homotopic. -/
theorem homotopic_of_contractibleSpace [ContractibleSpace Y] (f g : C(X, Y)) :
    f.Homotopic g := by
  obtain ⟨y, h⟩ := id_nullhomotopic Y
  have hf := h.comp (Homotopic.refl f)
  have hg := h.comp (Homotopic.refl g)
  rw [ContinuousMap.id_comp, ContinuousMap.const_comp] at hf hg
  exact hf.trans hg.symm

end Contractible

variable {ι : Type*}

/-- A map between polyhedra of precomplexes on `ι` is the inclusion: it does not move points of
the realization of the full simplex. -/
def IsInclusion {P Q : PreAbstractSimplicialComplex ι} (f : Poly P → Poly Q) : Prop :=
  ∀ x, ((f x : Poly Q) : Realization (⊤ : AbstractSimplicialComplex ι)) = x

/-- The inclusion `|P| ↪ |Q|` of polyhedra for `P ≤ Q`. -/
def polyInclusion {P Q : PreAbstractSimplicialComplex ι} (h : P ≤ Q) : C(Poly P, Poly Q) :=
  ⟨fun x => ⟨x.1, h x.2⟩, continuous_subtype_val.subtype_mk _⟩

theorem isInclusion_polyInclusion {P Q : PreAbstractSimplicialComplex ι} (h : P ≤ Q) :
    IsInclusion (polyInclusion h) :=
  fun _ => rfl

/-- **Gluing lemma.** If `|N|` and `|M ⊓ N|` are contractible, the inclusion `|M| ↪ |M ⊔ N|` is a
homotopy equivalence. No finiteness is assumed. -/
theorem exists_homotopyEquiv_inclusion_sup (M N : PreAbstractSimplicialComplex ι)
    [ContractibleSpace (Poly N)] [ContractibleSpace (Poly (M ⊓ N))] :
    ∃ e : Poly M ≃ₕ Poly (M ⊔ N), IsInclusion e.toFun := by
  classical
  let T : AbstractSimplicialComplex ι := ⊤
  let A : Set (Poly N) := {p | (p : Realization T).1.support ∈ M}
  have hA : TauCeti.HasHomotopyExtensionProperty A := hasHomotopyExtensionProperty_support_mem M N
  let eA : A ≃ₜ Poly (M ⊓ N) :=
    { toFun := fun a => ⟨a.1.1, a.2, a.1.2⟩
      invFun := fun p => ⟨⟨p.1, p.2.2⟩, p.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have : ContractibleSpace A := eA.contractibleSpace
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  obtain ⟨r, -, hrel⟩ := hA.exists_strong_deformation_retraction (const _ a₀)
    (homotopic_of_contractibleSpace _ _) (homotopic_of_contractibleSpace _ _)
  obtain ⟨H⟩ := hrel
  let Hc : C(I × Poly N, Poly N) := H.toContinuousMap
  have hHS : ∀ t, ∀ a ∈ A, Hc (t, a) = a := fun t a ha => H.eq_fst t ha
  let φ : C(Poly N, Poly (M ⊔ N)) :=
    ⟨Set.inclusion (poly_mono T le_sup_right), continuous_inclusion _⟩
  have hφ : Topology.IsClosedEmbedding φ :=
    Topology.IsClosedEmbedding.inclusion (poly_mono T le_sup_right)
      ((isClosed_poly_top N).preimage continuous_subtype_val)
  let X : Set (Poly (M ⊔ N)) := {z | (z : Realization T).1.support ∈ M}
  have hX : IsClosed X := (isClosed_poly_top M).preimage continuous_subtype_val
  have hφX : ∀ a, φ a ∈ X → a ∈ A := fun _ h => h
  have hcover : X ∪ Set.range φ = Set.univ := Set.eq_univ_of_forall fun z =>
    Or.elim z.2 (fun h => Or.inl h) (fun h => Or.inr ⟨⟨z.1, h⟩, rfl⟩)
  let G := hφ.attachDeformation hX hφX hcover Hc hHS
  have hG0 : ∀ z, G (0, z) = z :=
    Topology.IsClosedEmbedding.attachDeformation_zero hφ hX hφX hcover Hc hHS
      (fun a => H.apply_zero a)
  have hG1 : ∀ z, G (1, z) ∈ X := by
    intro z
    obtain hz | ⟨a, rfl⟩ := (hcover.symm ▸ Set.mem_univ z : z ∈ X ∪ Set.range φ)
    · rw [Topology.IsClosedEmbedding.attachDeformation_apply_of_mem hφ hX hφX hcover Hc hHS 1 hz]
      exact hz
    · rw [Topology.IsClosedEmbedding.attachDeformation_apply]
      have h1 : Hc (1, a) = ((r a : A) : Poly N) := H.apply_one a
      rw [h1]
      exact (r a).2
  have hGX : ∀ z ∈ X, G (1, z) = z := fun z hz =>
    Topology.IsClosedEmbedding.attachDeformation_apply_of_mem hφ hX hφX hcover Hc hHS 1 hz
  let incl : C(Poly M, Poly (M ⊔ N)) :=
    ⟨Set.inclusion (poly_mono T le_sup_left), continuous_inclusion _⟩
  let ρ : C(Poly (M ⊔ N), Poly M) :=
    ⟨fun z => ⟨(G (1, z)).1, hG1 z⟩,
      (continuous_subtype_val.comp (G.continuous.comp
        (Continuous.prodMk continuous_const continuous_id))).subtype_mk _⟩
  have hleft : ρ.comp incl = ContinuousMap.id _ := by
    refine ContinuousMap.ext fun x => Subtype.ext ?_
    change ((G (1, incl x)) : Realization T) = (x : Realization T)
    rw [hGX _ x.2]
    rfl
  let F : Homotopy (ContinuousMap.id (Poly (M ⊔ N))) (incl.comp ρ) :=
    { toContinuousMap := G
      map_zero_left := hG0
      map_one_left := fun _ => rfl }
  refine ⟨{ toFun := incl, invFun := ρ, left_inv := ?_, right_inv := ⟨F.symm⟩ }, fun _ => rfl⟩
  rw [hleft]

/-- Equal precomplexes: the identification of polyhedra is an inclusion. -/
theorem isInclusion_congrHomeomorph {P Q : PreAbstractSimplicialComplex ι} (h : P = Q) :
    IsInclusion (congrHomeomorph h) :=
  fun _ => rfl

/-- **Removing a vertex with contractible link.** If the link of the vertex `v` in `P` is
contractible, the inclusion of the deletion of `v` into `P` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_deletion_of_contractible_link [DecidableEq ι]
    (P : PreAbstractSimplicialComplex ι) {v : ι} (hv : ({v} : Finset ι) ∈ P)
    [ContractibleSpace (Poly (link P {v}))] :
    ∃ e : Poly (deletion P {v}) ≃ₕ Poly P, IsInclusion e.toFun := by
  have hcone : IsCone (closedStar P {v}) v := isCone_closedStar hv (Finset.mem_singleton_self v)
  have : ContractibleSpace (Poly (closedStar P {v})) :=
    contractibleSpace_poly_of_isCone _ (PreAbstractSimplicialComplex.le_top _) hcone
  have hinf : deletion P {v} ⊓ closedStar P {v} = link P {v} := by
    rw [inf_comm, closedStar_inf_deletion_singleton]
  have : ContractibleSpace (Poly (deletion P {v} ⊓ closedStar P {v})) :=
    (congrHomeomorph hinf).contractibleSpace
  obtain ⟨e, he⟩ := exists_homotopyEquiv_inclusion_sup (deletion P {v}) (closedStar P {v})
  have hsup : deletion P {v} ⊔ closedStar P {v} = P := by
    rw [sup_comm, closedStar_sup_deletion]
  exact ⟨e.trans (congrHomeomorph hsup).toHomotopyEquiv, fun x => he x⟩

/-- A cone is contractible. -/
theorem contractibleSpace_poly_top_of_isCone [DecidableEq ι] {P : PreAbstractSimplicialComplex ι}
    {v : ι} (h : IsCone P v) : ContractibleSpace (Poly P) :=
  contractibleSpace_poly_of_isCone _ (PreAbstractSimplicialComplex.le_top _) h

/-- If `w` dominates `v` in `P` (every face containing `v` stays a face after adding `w`), the link
of `v` is a cone with apex `w`. -/
theorem isCone_link_of_dominated [DecidableEq ι] {P : PreAbstractSimplicialComplex ι} {v w : ι}
    (hwv : w ≠ v) (hv : ({v} : Finset ι) ∈ P) (hdom : ∀ s ∈ P, v ∈ s → insert w s ∈ P) :
    IsCone (link P {v}) w where
  apex_mem := by
    rw [mem_link_nonempty]
    refine ⟨Finset.singleton_nonempty w, Finset.disjoint_singleton.2 hwv, ?_⟩
    rw [Finset.singleton_union]
    exact hdom _ hv (Finset.mem_singleton_self v)
  insert_mem s hs := by
    rw [mem_link_nonempty] at hs ⊢
    obtain ⟨-, hdis, hsv⟩ := hs
    refine ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
    · rw [Finset.disjoint_insert_left]
      exact ⟨fun h => hwv (Finset.mem_singleton.1 h), hdis⟩
    · rw [Finset.insert_union]
      exact hdom _ hsv (Finset.mem_union_right _ (Finset.mem_singleton_self v))

/-- **Removing a dominated vertex** does not change the homotopy type; in particular `P` is
contractible when the deletion is. -/
theorem contractibleSpace_of_deletion_dominated [DecidableEq ι]
    {P : PreAbstractSimplicialComplex ι} {v w : ι} (hwv : w ≠ v)
    (hdom : ∀ s ∈ P, v ∈ s → insert w s ∈ P) [ContractibleSpace (Poly (deletion P {v}))] :
    ContractibleSpace (Poly P) := by
  by_cases hv : ({v} : Finset ι) ∈ P
  · have : ContractibleSpace (Poly (link P {v})) :=
      contractibleSpace_poly_top_of_isCone (isCone_link_of_dominated hwv hv hdom)
    obtain ⟨e, -⟩ := exists_homotopyEquiv_deletion_of_contractible_link P hv
    exact e.symm.contractibleSpace
  · have h : deletion P {v} = P := deletion_singleton_eq_of_forall_notMem fun s hs hvs =>
      hv (singleton_mem_of_mem hs hvs)
    exact (congrHomeomorph h).symm.contractibleSpace

section Join

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem join_bot_eq_map (A : PreAbstractSimplicialComplex α) :
    A.join (⊥ : PreAbstractSimplicialComplex β) = A.map (Function.Embedding.inl) := by
  rw [join_bot]
  rfl

/-- The polyhedron of `A * ∅` is that of `A`. -/
def joinBotHomeomorph (A : PreAbstractSimplicialComplex α) :
    Poly A ≃ₜ Poly (A.join (⊥ : PreAbstractSimplicialComplex β)) :=
  (relabelHomeomorph A Function.Embedding.inl).trans (congrHomeomorph (join_bot_eq_map A).symm)

omit [DecidableEq α] [DecidableEq β] in
/-- Deleting a right vertex of a join deletes it in the right factor. -/
theorem deletion_join_inr (A : PreAbstractSimplicialComplex α)
    (B : PreAbstractSimplicialComplex β) (b : β) :
    deletion (A.join B) {Sum.inr b} = A.join (deletion B {b}) := by
  refine SetLike.ext fun s => ?_
  simp only [mem_deletion, PreAbstractSimplicialComplex.mem_join_iff, Finset.singleton_subset_iff]
  constructor
  · rintro ⟨⟨hne, hl, hr⟩, hb⟩
    exact ⟨hne, hl, hr.imp_right fun h => ⟨h, fun h' => hb (Finset.mem_toRight.1 h')⟩⟩
  · rintro ⟨hne, hl, hr⟩
    refine ⟨⟨hne, hl, hr.imp_right fun h => h.1⟩, fun hb => ?_⟩
    rcases hr with h | h
    · have : b ∈ s.toRight := Finset.mem_toRight.2 hb
      rw [h] at this
      exact absurd this (Finset.notMem_empty b)
    · exact h.2 (Finset.mem_toRight.2 hb)

/-- The link of a right vertex of a join is the join with its link in the right factor. -/
theorem link_join_inr (A : PreAbstractSimplicialComplex α) (B : PreAbstractSimplicialComplex β)
    {b : β} (hb : ({b} : Finset β) ∈ B) :
    link (A.join B) {Sum.inr b} = A.join (link B {b}) := by
  have h := link_join (K := A) (L := B) (s := ∅) (t := {b}) (Or.inl rfl) (Or.inr hb)
  rw [link_empty] at h
  rw [← h]
  congr 1

/-- **A join with a contractible precomplex is contractible**, if the other factor is finite. -/
theorem contractibleSpace_poly_join (A : PreAbstractSimplicialComplex α)
    [ContractibleSpace (Poly A)] (B : PreAbstractSimplicialComplex β) (hB : B.faces.Finite) :
    ContractibleSpace (Poly (A.join B)) := by
  induction h : B.faces.ncard using Nat.strong_induction_on generalizing B with
  | _ n ih =>
  by_cases hbot : B = ⊥
  · subst hbot
    exact (joinBotHomeomorph (β := β) A).symm.contractibleSpace
  obtain ⟨s, hs⟩ : ∃ s : Finset β, s ∈ B := by
    by_contra hne
    simp only [not_exists] at hne
    exact hbot (eq_bot_iff.2 fun τ hτ => hne τ hτ)
  obtain ⟨b, hbσ⟩ := (B.isRelLowerSet_faces hs).1
  have hb : ({b} : Finset β) ∈ B :=
    (B.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hbσ) (Finset.singleton_nonempty b)
  have hlt : ∀ Q : PreAbstractSimplicialComplex β, Q ≤ B → ({b} : Finset β) ∉ Q →
      Q.faces.ncard < n := by
    intro Q hQ hbQ
    rw [← h]
    refine Set.ncard_lt_ncard ⟨fun τ hτ => hQ hτ, fun hsub => hbQ (hsub hb)⟩ hB
  have hlinkB : ({b} : Finset β) ∉ link B {b} := fun hm =>
    (Finset.disjoint_self_iff_empty _).1 (mem_link.1 hm).2.1 |> Finset.singleton_ne_empty b
  have hdelB : ({b} : Finset β) ∉ deletion B {b} := fun hm => (mem_deletion.1 hm).2 le_rfl
  have : ContractibleSpace (Poly (A.join (link B {b}))) :=
    ih _ (hlt _ link_le hlinkB) _ (hB.subset fun τ hτ => link_le hτ) rfl
  have : ContractibleSpace (Poly (A.join (deletion B {b}))) :=
    ih _ (hlt _ deletion_le hdelB) _ (hB.subset fun τ hτ => deletion_le hτ) rfl
  have : ContractibleSpace (Poly (link (A.join B) {Sum.inr b})) :=
    (congrHomeomorph (link_join_inr A B hb)).contractibleSpace
  have hv : ({Sum.inr b} : Finset (α ⊕ β)) ∈ A.join B := by
    have := map_inr_mem_join (K := A) hb
    simpa using this
  obtain ⟨e, -⟩ := exists_homotopyEquiv_deletion_of_contractible_link (A.join B) hv
  have : ContractibleSpace (Poly (deletion (A.join B) {Sum.inr b})) :=
    (congrHomeomorph (deletion_join_inr A B b)).contractibleSpace
  exact e.symm.contractibleSpace

end Join

end TopComb.Nerve
