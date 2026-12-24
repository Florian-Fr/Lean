module

public import TopComb.Nerve.Connectivity
public import TopComb.Connectivity.GlueReverse

/-!
# The generalized nerve lemma

Let a simplicial complex be the union of finitely many subcomplexes `U i` such that every nonempty
intersection of `t` of them is `(k - t + 1)`-connected.

* `TopComb.Nerve.isConnBelow_poly_iff_nerve`, `TopComb.Nerve.connGE_realization_iff_nerve`: **the
  complex is `k`-connected if and only if the nerve of the cover is `k`-connected.** The complex
  may be infinite. For finite complexes the implication from the nerve to the complex is
  `TopComb.Nerve.connGE_realization_of_nerve`.
* `TopComb.Nerve.connGE_nerve_of_realization`: the implication from the complex to the nerve.
* `TopComb.Nerve.simplexOn S`: the simplex on a set `S` of vertices, which may be infinite.

The proof fills in simplices: after a barycentric subdivision each `U i` is an induced subcomplex,
on a set `S i` of vertices. Adding the simplex on `S i` keeps the hypotheses and does not change
whether the complex is `k`-connected (`TopComb.Nerve.isConnBelow_poly_sup_simplexOn_iff`), because
it is glued on along `U i`. In the end the complex is covered by simplices, all of whose
intersections are simplices, and the nerve lemma applies.

## References

* A. Björner, *Nerves, fibers and homotopy groups*, J. Combin. Theory Ser. A 102 (2003), Theorem 6.
* A. Björner, B. Korte, L. Lovász, *Homotopy properties of greedoids*, Adv. Appl. Math. 6 (1985),
  447–494.
* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Theorem 15.24, p. 270.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TopologicalSpace
open TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open scoped ContinuousMap

namespace TopComb.Nerve

/-! ### Simplices on sets of vertices -/

section SimplexOn

variable {V : Type*}

/-- The simplex on the set `S` of vertices: its faces are the nonempty finite subsets of `S`. -/
def simplexOn (S : Set V) : PreAbstractSimplicialComplex V where
  faces := {σ | σ.Nonempty ∧ (σ : Set V) ⊆ S}
  isRelLowerSet_faces := fun {_} hσ =>
    ⟨hσ.1, fun _ hτσ hτ => ⟨hτ, (Finset.coe_subset.2 hτσ).trans hσ.2⟩⟩

theorem mem_simplexOn {S : Set V} {σ : Finset V} :
    σ ∈ simplexOn S ↔ σ.Nonempty ∧ (σ : Set V) ⊆ S := Iff.rfl

/-- The simplex on a nonempty set is contractible. -/
theorem contractibleSpace_poly_simplexOn {S : Set V} (hS : S.Nonempty) :
    ContractibleSpace (Poly (simplexOn S)) := by
  classical
  obtain ⟨v, hv⟩ := hS
  refine contractibleSpace_poly_of_isCone (v := v) ⊤ (PreAbstractSimplicialComplex.le_top _)
    ⟨⟨Finset.singleton_nonempty v, by simpa using hv⟩, fun σ hσ => ⟨Finset.insert_nonempty v σ, ?_⟩⟩
  rw [Finset.coe_insert]
  exact Set.insert_subset hv hσ.2

/-- The intersection of finitely many simplices is the simplex on the intersection of their sets of
vertices. -/
theorem iInf_simplexOn {ι : Type*} (S : ι → Set V) (J : Finset ι) :
    ⨅ i ∈ J, simplexOn (S i) = simplexOn (⋂ i ∈ J, S i) := by
  ext σ
  refine Iff.trans mem_iInf_finset ?_
  change _ ↔ σ.Nonempty ∧ _
  rw [Set.subset_iInter₂_iff]
  exact and_congr_right fun h => forall₂_congr fun i _ => and_iff_right h

/-- Adding the simplex on `M` changes the full subcomplex on `W` by the simplex on `M ∩ W`. -/
theorem fullSub_sup_simplexOn (K : PreAbstractSimplicialComplex V) (M W : Set V) :
    fullSub (K ⊔ simplexOn M) W = fullSub K W ⊔ simplexOn (M ∩ W) := by
  ext σ
  change (σ ∈ K ∨ σ.Nonempty ∧ _) ∧ _ ↔ (σ ∈ K ∧ _) ∨ σ.Nonempty ∧ _
  rw [Set.subset_inter_iff]
  tauto

/-- The full subcomplex on `W` meets the simplex on `M ∩ W` in the full subcomplex on `M ∩ W`. -/
theorem fullSub_inf_simplexOn (K : PreAbstractSimplicialComplex V) (M W : Set V) :
    fullSub K W ⊓ simplexOn (M ∩ W) = fullSub K (M ∩ W) := by
  ext σ
  change (σ ∈ K ∧ _) ∧ σ.Nonempty ∧ _ ↔ σ ∈ K ∧ _
  rw [Set.subset_inter_iff]
  exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, (K.isRelLowerSet_faces h.1).1, h.2⟩⟩

end SimplexOn

/-! ### Filling in simplices -/

section Fill

variable {V ι : Type}

/-- Adding a contractible piece along an `(m - 2)`-connected intersection keeps
`(m - 1)`-connectivity, also for `m = 0`. -/
private theorem isConnBelow_poly_sup_of_contractible {A B : PreAbstractSimplicialComplex V} {m : ℕ}
    (hA : IsConnBelow m (Poly A)) (hB : ContractibleSpace (Poly B))
    (hAB : IsConnBelow (m - 1) (Poly (A ⊓ B))) : IsConnBelow m (Poly (A ⊔ B)) := by
  cases m with
  | zero =>
    obtain ⟨x⟩ := (isConnBelow_zero _).1 hA
    exact (isConnBelow_zero _).2 ⟨⟨x.1, poly_mono ⊤ le_sup_left x.2⟩⟩
  | succ m => exact isConnBelow_poly_sup ⊤ hA (IsConnBelow.of_contractibleSpace _) hAB

/-- **Filling in a simplex.** Adding the simplex on `M` to a complex `K` whose full subcomplex on
`M` is `(c - 1)`-connected does not change whether `K` is `(c - 1)`-connected. -/
theorem isConnBelow_poly_sup_simplexOn_iff (K : PreAbstractSimplicialComplex V) {M : Set V} {c : ℕ}
    (hM : M.Nonempty) (hK : IsConnBelow c (Poly (fullSub K M))) :
    IsConnBelow c (Poly (K ⊔ simplexOn M)) ↔ IsConnBelow c (Poly K) := by
  have h : K ⊓ simplexOn M = fullSub K M := by
    simpa [fullSub_univ] using fullSub_inf_simplexOn K M Set.univ
  exact ⟨fun hs => isConnBelow_poly_of_sup_left ⊤ hs (h ▸ hK), fun hs =>
    isConnBelow_poly_sup_of_contractible hs (contractibleSpace_poly_simplexOn hM)
      (h ▸ hK.mono (Nat.sub_le c 1))⟩

/-- The hypothesis on the intersections of a cover by full subcomplexes. -/
private def ConnInter (S : ι → Set V) (c : ℕ) (K : PreAbstractSimplicialComplex V) : Prop :=
  ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, S i).Nonempty →
    IsConnBelow (c + 1 - J.card) (Poly (fullSub K (⋂ i ∈ J, S i)))

private theorem ConnInter.sup_simplexOn {S : ι → Set V} {c : ℕ}
    {K : PreAbstractSimplicialComplex V} (hK : ConnInter S c K) (a : ι) :
    ConnInter S c (K ⊔ simplexOn (S a)) := by
  classical
  intro J hJ hne
  rw [fullSub_sup_simplexOn]
  rcases (S a ∩ ⋂ i ∈ J, S i).eq_empty_or_nonempty with h0 | h1
  · have hbot : simplexOn (∅ : Set V) = ⊥ := le_bot_iff.1 fun σ hσ =>
      (hσ.1.ne_empty (Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 hσ.2))).elim
    rw [h0, hbot, sup_bot_eq]
    exact hK J hJ hne
  · by_cases ha : a ∈ J
    · -- the simplex contains the whole intersection
      have hsub : S a ∩ ⋂ i ∈ J, S i = ⋂ i ∈ J, S i :=
        Set.inter_eq_right.2 (Set.biInter_subset_of_mem ha)
      have hle : fullSub K (⋂ i ∈ J, S i) ≤ simplexOn (⋂ i ∈ J, S i) := fun σ hσ =>
        ⟨(K.isRelLowerSet_faces hσ.1).1, hσ.2⟩
      rw [hsub, sup_eq_right.2 hle]
      have := contractibleSpace_poly_simplexOn hne
      exact IsConnBelow.of_contractibleSpace _
    · refine isConnBelow_poly_sup_of_contractible (hK J hJ hne)
        (contractibleSpace_poly_simplexOn h1) ?_
      rw [fullSub_inf_simplexOn]
      have := hK (insert a J) (Finset.insert_nonempty a J)
        (by rwa [Finset.set_biInter_insert])
      rwa [Finset.set_biInter_insert, Finset.card_insert_of_notMem ha,
        ← Nat.sub_sub] at this

private theorem ConnInter.sup_sup {S : ι → Set V} {c : ℕ} {K : PreAbstractSimplicialComplex V}
    (hK : ConnInter S c K) (hS : ∀ i, (S i).Nonempty) (T : Finset ι) :
    ConnInter S c (K ⊔ T.sup fun i => simplexOn (S i)) ∧
      (IsConnBelow c (Poly (K ⊔ T.sup fun i => simplexOn (S i))) ↔ IsConnBelow c (Poly K)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, sup_bot_eq]
    exact ⟨hK, Iff.rfl⟩
  | insert a T _ ih =>
    have heq : K ⊔ (insert a T).sup (fun i => simplexOn (S i)) =
        (K ⊔ T.sup fun i => simplexOn (S i)) ⊔ simplexOn (S a) := by
      rw [Finset.sup_insert, sup_comm (simplexOn (S a)), sup_assoc]
    rw [heq]
    refine ⟨ih.1.sup_simplexOn a, (isConnBelow_poly_sup_simplexOn_iff _ (hS a) ?_).trans ih.2⟩
    have h := ih.1 {a} (Finset.singleton_nonempty a) (by simpa using hS a)
    rwa [Finset.set_biInter_singleton, Finset.card_singleton, Nat.add_sub_cancel] at h

/-- **The generalized nerve lemma for covers by full subcomplexes.** Let every face of `K` lie in
one of the finitely many sets `S i` of vertices, and let the full subcomplex on every nonempty
intersection `⋂ i ∈ J, S i` be `IsConnBelow (c + 1 - |J|)`. Then `K` is `IsConnBelow c` if and only
if the nerve of the simplices on the sets `S i` is. -/
theorem isConnBelow_poly_iff_of_fullSub [Finite ι] (K : PreAbstractSimplicialComplex V)
    (S : ι → Set V) (hS : ∀ i, (S i).Nonempty) (hcover : ∀ σ ∈ K, ∃ i, (σ : Set V) ⊆ S i) {c : ℕ}
    (hint : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, S i).Nonempty →
      IsConnBelow (c + 1 - J.card) (Poly (fullSub K (⋂ i ∈ J, S i))))
    (hU : ∀ i, (simplexOn (S i)).faces.Nonempty) :
    IsConnBelow c (Poly K) ↔
      IsConnBelow c (Realization (nerve (fun i => (simplexOn (S i)).faces) hU)) := by
  classical
  have := Fintype.ofFinite ι
  rw [← (ConnInter.sup_sup hint hS Finset.univ).2]
  have hle : ∀ i, simplexOn (S i) ≤ K ⊔ Finset.univ.sup fun i => simplexOn (S i) := fun i =>
    (Finset.le_sup (f := fun i => simplexOn (S i)) (Finset.mem_univ i)).trans le_sup_right
  have hmem : ∀ (T : Finset ι) (σ : Finset V), σ ∈ T.sup (fun i => simplexOn (S i)) →
      ∃ i, σ ∈ simplexOn (S i) := by
    intro T σ
    induction T using Finset.induction_on with
    | empty => exact fun h => h.elim
    | insert a T _ ih =>
      rw [Finset.sup_insert]
      rintro (h | h)
      · exact ⟨a, h⟩
      · exact ih h
  obtain ⟨e⟩ := nonempty_homotopyEquiv_nerve_of_finite_cover
    (P := K ⊔ Finset.univ.sup fun i => simplexOn (S i)) (U := fun i => simplexOn (S i)) hle
    (by
      rintro σ (hσ | hσ)
      · obtain ⟨i, hi⟩ := hcover σ hσ
        exact ⟨i, (K.isRelLowerSet_faces hσ).1, hi⟩
      · exact hmem _ σ hσ) hU
    (fun τ hτ => by
      obtain ⟨hne, σ, hσ⟩ := mem_nerve_iff.1 hτ
      rw [iInf_simplexOn S τ]
      obtain ⟨v, hv⟩ : σ.Nonempty := (Set.mem_iInter₂.1 hσ _ hne.choose_spec).1
      exact contractibleSpace_poly_simplexOn
        ⟨v, Set.mem_iInter₂.2 fun i hi => (Set.mem_iInter₂.1 hσ i hi).2 hv⟩)
  exact (IsConnBelow.homotopyEquiv_iff
    (e.trans (realizationHomeomorph _).symm.toHomotopyEquiv) c)

end Fill

/-! ### The generalized nerve lemma -/

section NerveLemma

variable {α ι : Type} [DecidableEq α] {P : PreAbstractSimplicialComplex α}
  {U : ι → PreAbstractSimplicialComplex α}

/-- The faces of `P` that lie in a subcomplex `A`, as a set of vertices of the subdivision of `P`,
span a subcomplex homeomorphic to `A`. -/
theorem nonempty_homeomorph_poly_fullSub_face {A : PreAbstractSimplicialComplex α} (hA : A ≤ P) :
    Nonempty (Poly (fullSub (orderComplex (Face P)).toPreAbstractSimplicialComplex
      {σ : Face P | σ.1 ∈ A}) ≃ₜ Poly A) := by
  classical
  let e : Face A ↪o Face P :=
    { toFun := fun σ => ⟨σ.1, hA σ.2⟩
      inj' := fun σ τ h => Subtype.ext (congrArg (fun ρ : Face P => ρ.1) h)
      map_rel_iff' := Iff.rfl }
  have hr : Set.range e = {σ : Face P | σ.1 ∈ A} := by
    ext σ
    exact ⟨fun ⟨τ, h⟩ => h ▸ τ.2, fun h => ⟨⟨σ.1, h⟩, rfl⟩⟩
  rw [← hr]
  exact ⟨(orderComplexHomeomorph e).symm.trans (orderComplexFaceHomeomorph A)⟩

/-- **The generalized nerve lemma.** Let the precomplex `P`, possibly infinite, be the union of
finitely many subcomplexes `U i`, and for every face `τ` of the nerve of the cover let the
intersection `⋂ i ∈ τ, U i` be `IsConnBelow (c + 1 - |τ|)`. Then the polyhedron of `P` is
`IsConnBelow c` if and only if the nerve is. In terms of `k = c - 1`: if the nonempty `s`-fold
intersections are `(k - s + 1)`-connected, then `P` is `k`-connected if and only if the nerve is. -/
theorem isConnBelow_poly_iff_nerve [Finite ι] (hUP : ∀ i, U i ≤ P)
    (hcover : ∀ σ ∈ P, ∃ i, σ ∈ U i) (hU : ∀ i, (U i).faces.Nonempty) {c : ℕ}
    (hint : ∀ τ ∈ nerve (fun i => (U i).faces) hU,
      IsConnBelow (c + 1 - τ.card) (Poly (⨅ i ∈ τ, U i))) :
    IsConnBelow c (Poly P) ↔ IsConnBelow c (Realization (nerve (fun i => (U i).faces) hU)) := by
  classical
  let S : ι → Set (Face P) := fun i => {σ | σ.1 ∈ U i}
  have hS : ∀ i, (S i).Nonempty := fun i => let ⟨σ, hσ⟩ := hU i; ⟨⟨σ, hUP i hσ⟩, hσ⟩
  have hS' : ∀ i, (simplexOn (S i)).faces.Nonempty := fun i => let ⟨σ, hσ⟩ := hS i
    ⟨{σ}, Finset.singleton_nonempty σ, by simpa using hσ⟩
  have hSJ : ∀ J : Finset ι,
      ⋂ i ∈ J, S i = {σ : Face P | σ.1 ∈ ⨅ i ∈ J, U i} := fun J => by
    ext σ
    rw [Set.mem_iInter₂]
    exact ⟨fun h => mem_iInf_finset.2 ⟨(P.isRelLowerSet_faces σ.2).1, h⟩,
      fun h => (mem_iInf_finset.1 h).2⟩
  -- the nerves of the two covers agree
  have hnerve : nerve (fun i => (simplexOn (S i)).faces) hS' = nerve (fun i => (U i).faces) hU := by
    ext J
    refine and_congr_right fun hJ => ⟨fun ⟨s, hs⟩ => ?_, fun ⟨σ, hσ⟩ => ?_⟩
    · obtain ⟨σ, hσ⟩ : s.Nonempty := (Set.mem_iInter₂.1 hs _ hJ.choose_spec).1
      exact ⟨σ.1, Set.mem_iInter₂.2 fun i hi => (Set.mem_iInter₂.1 hs i hi).2 hσ⟩
    · have h := Set.mem_iInter₂.1 hσ
      exact ⟨{⟨σ, hUP _ (h _ hJ.choose_spec)⟩}, Set.mem_iInter₂.2 fun i hi =>
        ⟨Finset.singleton_nonempty _, by
          rw [Finset.coe_singleton, Set.singleton_subset_iff]
          exact h i hi⟩⟩
  have key := isConnBelow_poly_iff_of_fullSub (c := c)
    (orderComplex (Face P)).toPreAbstractSimplicialComplex S hS (fun s hs => ?_)
    (fun J hJ hne => ?_) hS'
  · rw [hnerve] at key
    exact (IsConnBelow.homeomorph_iff ((orderComplexFaceHomeomorph P).symm.trans
      (realizationHomeomorph _)) c).trans key
  · -- a chain lies in every subcomplex that contains its largest member
    replace hs := mem_orderComplex_iff.1 hs
    obtain ⟨τ, hτ, hmax⟩ := s.exists_maximal hs.1
    obtain ⟨i, hi⟩ := hcover τ.1 τ.2
    refine ⟨i, fun ρ hρ => ?_⟩
    have hle : ρ ≤ τ := (hs.2.total hρ hτ).elim id fun h => hmax hρ h
    exact ((U i).isRelLowerSet_faces hi).2 (face_le_iff.1 hle) (P.isRelLowerSet_faces ρ.2).1
  · obtain ⟨σ, hσ⟩ := hne
    rw [hSJ J]
    obtain ⟨e⟩ := nonempty_homeomorph_poly_fullSub_face (P := P) (A := ⨅ i ∈ J, U i)
      ((iInf₂_le _ hJ.choose_spec).trans (hUP _))
    exact (IsConnBelow.homeomorph_iff e _).2 (hint J ⟨hJ, σ.1, Set.mem_iInter₂.2
      fun i hi => Set.mem_iInter₂.1 hσ i hi⟩)

/-- **The generalized nerve lemma** for a simplicial complex `K`, possibly infinite, that is covered
by finitely many nonempty subcomplexes `U i`: if every nonempty intersection `⋂ i ∈ τ, U i` of
`|τ| = s` members is `(k - s + 1)`-connected, then `|K|` is `k`-connected if and only if the nerve
of the cover is `k`-connected. -/
theorem connGE_realization_iff_nerve [Finite ι] {K : AbstractSimplicialComplex α}
    (hUK : ∀ i, U i ≤ K.toPreAbstractSimplicialComplex)
    (hcover : ∀ σ ∈ K, ∃ i, σ ∈ U i) (hU : ∀ i, (U i).faces.Nonempty) {k : ℤ}
    (hint : ∀ τ ∈ nerve (fun i => (U i).faces) hU,
      ConnGE (Poly (⨅ i ∈ τ, U i)) (k - τ.card + 1)) :
    ConnGE (Realization K) k ↔ ConnGE (Realization (nerve (fun i => (U i).faces) hU)) k := by
  refine forall₂_congr fun m hm => ?_
  refine (IsConnBelow.homeomorph_iff (realizationHomeomorph K) m).trans
    (isConnBelow_poly_iff_nerve (P := K.toPreAbstractSimplicialComplex) hUK hcover hU
      fun τ hτ => ?_)
  rcases le_or_gt τ.card (m + 1) with hle | hlt
  · exact hint τ hτ _ (by push_cast [Nat.cast_sub hle]; omega)
  · rw [show m + 1 - τ.card = 0 by omega, isConnBelow_zero]
    obtain ⟨hne, σ, hσ⟩ := mem_nerve_iff.1 hτ
    have hσ' : σ ∈ ⨅ i ∈ τ, U i :=
      mem_iInf_finset.2 ⟨((U _).isRelLowerSet_faces (Set.mem_iInter₂.1 hσ _ hne.choose_spec)).1,
        fun i hi => Set.mem_iInter₂.1 hσ i hi⟩
    exact NerveConn.nonempty_poly_of_mem hσ'

/-- **From the complex to the nerve.** If `|K|` is `k`-connected and every nonempty intersection of
`s` members of the finite cover by subcomplexes is `(k - s + 1)`-connected, then the nerve of the
cover is `k`-connected. -/
theorem connGE_nerve_of_realization [Finite ι] {K : AbstractSimplicialComplex α}
    (hUK : ∀ i, U i ≤ K.toPreAbstractSimplicialComplex)
    (hcover : ∀ σ ∈ K, ∃ i, σ ∈ U i) (hU : ∀ i, (U i).faces.Nonempty) {k : ℤ}
    (hK : ConnGE (Realization K) k)
    (hint : ∀ τ ∈ nerve (fun i => (U i).faces) hU,
      ConnGE (Poly (⨅ i ∈ τ, U i)) (k - τ.card + 1)) :
    ConnGE (Realization (nerve (fun i => (U i).faces) hU)) k :=
  (connGE_realization_iff_nerve hUK hcover hU hint).1 hK

end NerveLemma

end TopComb.Nerve
