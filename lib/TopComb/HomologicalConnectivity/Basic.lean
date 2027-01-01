module

public import TopComb.CohenMacaulay.RankSelection
public import TopComb.Simplicial.Homology.FlagVanishing

/-!
# Homological connectivity of simplicial complexes

`TopComb.IsAcyclicBelow R K m` says that the reduced homology groups `H̃_i(K; R)` vanish for all
`i < m - 1`, so a complex is homologically `τ`-connected if this holds for `m = τ + 2`. For
`m ≥ 1` this includes that `K` has a vertex.

* `TopComb.IsAcyclicBelow.sup`: unions of two subcomplexes, by the Mayer–Vietoris argument;
* `TopComb.IsAcyclicBelow.of_deletion_link`: if the homology of the deletion `K - x` vanishes below
  a degree and that of the link of `x` below one degree less, then the homology of `K` vanishes
  below the first degree. The converse direction, from `K` and the link to the deletion, is
  `TopComb.IsAcyclicBelow.deletion`;
* `TopComb.IsAcyclicBelow.restrict_of_links`: **removal of a finite set of vertices.** If the
  homology of the links of all faces with vertices in a finite set `W`, including the empty face,
  vanishes below a degree, the same holds for the subcomplex of the faces without vertices in `W`;
* `TopComb.IsAcyclicBelow.biSup`: **the case of R. Meshulam's nerve theorem in which the nerve is a
  simplex.** If for every nonempty set `Γ` of indices the intersection of the subcomplexes `X_c`,
  `c ∈ Γ`, has vanishing homology below the degree `m - |Γ|`, then the homology of the union
  vanishes below the degree `m - 1`.

These statements are used in arXiv:2609.12483 (Lemma 6.2) and in arXiv:2611.41670 (the statements
(D1) and (D2) in Section 3 and Step 1 of the proof of Lemma 3.1).

## References

* R. Meshulam, *The clique complex and hypergraph matching*, Combinatorica 21 (2001), 89–94.
* J. R. Munkres, *Elements of Algebraic Topology*, Addison–Wesley, 1984.
-/

@[expose] public section

open Finset TauCeti TauCeti.PreAbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb

open SetChain

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R]
  {K L : PreAbstractSimplicialComplex ι} {m : ℕ}

/-! ### Unions of two subcomplexes -/

omit [DecidableEq ι] in
theorem augFaces_sup_homologicalConnectivity (K L : PreAbstractSimplicialComplex ι) :
    augFaces (K ⊔ L) = augFaces K ∪ augFaces L := by
  ext s
  change (s = ∅ ∨ s ∈ K ∨ s ∈ L) ↔ (s = ∅ ∨ s ∈ K) ∨ (s = ∅ ∨ s ∈ L)
  tauto

omit [DecidableEq ι] in
theorem augFaces_inf_homologicalConnectivity (K L : PreAbstractSimplicialComplex ι) :
    augFaces (K ⊓ L) = augFaces K ∩ augFaces L := by
  ext s
  change (s = ∅ ∨ s ∈ K ∧ s ∈ L) ↔ (s = ∅ ∨ s ∈ K) ∧ (s = ∅ ∨ s ∈ L)
  tauto

omit [DecidableEq ι] in
/-- **Unions.** If the reduced homology of `K` and of `L` vanishes in the degrees below `m - 1` and
that of `K ⊓ L` in the degrees below `m - 2`, then the reduced homology of `K ⊔ L` vanishes in the
degrees below `m - 1`. -/
theorem IsAcyclicBelow.sup (hK : IsAcyclicBelow R K m) (hL : IsAcyclicBelow R L m)
    (hKL : IsAcyclicBelow R (K ⊓ L) (m - 1)) : IsAcyclicBelow R (K ⊔ L) m := by
  intro o j hj
  match j with
  | 0 =>
    intro z hz hbz
    have hz' : supp R (augFaces K) (0 + 0) z := (supp_iff R).2 fun s hs => by
      have h := ((supp_iff R).1 hz s hs).2
      exact ⟨.inl (card_eq_zero.1 h), h⟩
    obtain ⟨y, hy, hby⟩ := hK o 0 hj z hz' hbz
    exact ⟨y, (supp_iff R).2 fun s hs => ⟨augFaces_mono le_sup_left ((supp_iff R).1 hy s hs).1,
      ((supp_iff R).1 hy s hs).2⟩, hby⟩
  | j + 1 =>
    rw [augFaces_sup_homologicalConnectivity]
    refine acyc_union R augFaces_down augFaces_down (hK o _ hj) (hL o _ hj) ?_
    rw [← augFaces_inf_homologicalConnectivity]
    exact hKL o j (by omega)

/-! ### Links and deletions of vertices -/

/-- A complex that contains with every face its union with a fixed vertex, and that vertex, has no
reduced homology. -/
theorem isAcyclicBelow_of_cone_homologicalConnectivity {x : ι} (hx : {x} ∈ K) (h : ∀ s ∈ K, insert x s ∈ K) (m : ℕ) :
    IsAcyclicBelow R K m := by
  intro o j _ z hz hbz
  have hS : ∀ s ∈ augFaces K, insert x s ∈ augFaces K := by
    rintro s (rfl | hs)
    · exact .inr hx
    · exact .inr (h s hs)
  -- the subcomplex of the faces with vertices in a finite set that contains `x` and the chain
  obtain ⟨V, hxV, hzV⟩ : ∃ V : Finset ι, x ∈ V ∧ ∀ s, z s ≠ 0 → s ⊆ V :=
    ⟨insert x (z.support.biUnion id), mem_insert_self _ _, fun s hs v hv =>
      mem_insert_of_mem (mem_biUnion.2 ⟨s, Finsupp.mem_support_iff.2 hs, hv⟩)⟩
  obtain rfl := Subsingleton.elim ‹DecidableEq ι› o.toDecidableEq
  have hV : Acyc R {t | t ∈ augFaces K ∧ t ⊆ V} j := by
    refine (acyc_iff_of_image R (f := fun v : V => (v : ι)) Subtype.val_injective
      (S := {s : Finset V | s.image (fun v : V => (v : ι)) ∈ augFaces K}) (fun t => ?_)).2
      (acyc_of_cone R (v := ⟨x, hxV⟩) (fun s hs => ?_) j)
    · constructor
      · rintro ⟨ht, htV⟩
        have h1 : (t.subtype (· ∈ V)).image (fun v : V => (v : ι)) = t := by
          ext v
          simp only [mem_image, mem_subtype, Subtype.exists, exists_and_left, exists_prop,
            exists_eq_right_right]
          exact and_iff_left_of_imp fun hv => htV hv
        exact ⟨t.subtype (· ∈ V), by rwa [Set.mem_ofPred_eq, h1], h1⟩
      · rintro ⟨s, hs, rfl⟩
        refine ⟨hs, fun v hv => ?_⟩
        obtain ⟨w, -, rfl⟩ := mem_image.1 hv
        exact w.2
    · rw [Set.mem_ofPred_eq]
      convert hS _ hs using 1
      ext v
      simp only [mem_image, mem_insert]
      constructor
      · rintro ⟨w, rfl | hw, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨w, hw, rfl⟩
      · rintro (rfl | ⟨w, hw, rfl⟩)
        · exact ⟨_, .inl rfl, rfl⟩
        · exact ⟨w, .inr hw, rfl⟩
  obtain ⟨y, hy, hby⟩ := hV z ((supp_iff R).2 fun s hs => ⟨⟨((supp_iff R).1 hz s hs).1,
    hzV s hs⟩, ((supp_iff R).1 hz s hs).2⟩) hbz
  exact ⟨y, (supp_iff R).2 fun s hs => ⟨((supp_iff R).1 hy s hs).1.1, ((supp_iff R).1 hy s hs).2⟩,
    hby⟩

/-- **Adding a vertex.** Let `L` be the subcomplex of the faces of `K` without the vertex `x`. If the
reduced homology of `L` vanishes in the degrees below `m - 1` and that of the link of `x` in the
degrees below `m - 2`, then the reduced homology of `K` vanishes in the degrees below `m - 1`
(statement (D1) in Section 3 of arXiv:2611.41670). -/
theorem IsAcyclicBelow.of_deletion_link {x : ι} (hL : ∀ τ, τ ∈ L ↔ τ ∈ K ∧ x ∉ τ)
    (h : IsAcyclicBelow R L m) (hlk : IsAcyclicBelow R (link K {x}) (m - 1)) :
    IsAcyclicBelow R K m := by
  by_cases hx : {x} ∈ K
  · let St : PreAbstractSimplicialComplex ι :=
      { faces := {s | s.Nonempty ∧ insert x s ∈ K}
        isRelLowerSet_faces := fun s hs => ⟨hs.1, fun t ht htn =>
          ⟨htn, (K.isRelLowerSet_faces hs.2).2 (insert_subset_insert x ht) (insert_nonempty _ _)⟩⟩ }
    have hSt : ∀ s, s ∈ St ↔ s.Nonempty ∧ insert x s ∈ K := fun _ => Iff.rfl
    have hK : K = L ⊔ St := by
      ext s
      change s ∈ K ↔ s ∈ L ∨ s ∈ St
      rw [hL, hSt]
      constructor
      · intro hs
        by_cases hxs : x ∈ s
        · exact .inr ⟨⟨x, hxs⟩, by rwa [insert_eq_of_mem hxs]⟩
        · exact .inl ⟨hs, hxs⟩
      · rintro (hs | hs)
        · exact hs.1
        · exact (K.isRelLowerSet_faces hs.2).2 (subset_insert x s) hs.1
    have hlk' : L ⊓ St = link K {x} := by
      ext s
      change s ∈ L ∧ s ∈ St ↔ s ∈ link K {x}
      rw [hL, hSt]
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨fun h => absurd h.2.1 not_nonempty_empty,
          fun h => absurd ((link K {x}).isRelLowerSet_faces h).1 not_nonempty_empty⟩
      · rw [mem_link_iff_of_nonempty hs, disjoint_singleton_right, union_comm, singleton_union]
        exact ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h =>
          ⟨⟨(K.isRelLowerSet_faces h.2).2 (subset_insert x s) hs, h.1⟩, hs, h.2⟩⟩
    rw [hK]
    refine h.sup (isAcyclicBelow_of_cone_homologicalConnectivity (x := x)
      ((hSt _).2 ⟨singleton_nonempty x, by simpa using hx⟩)
      (fun s hs => (hSt _).2 ⟨insert_nonempty _ _, by simpa using ((hSt _).1 hs).2⟩) m)
      (hlk' ▸ hlk)
  · have : K = L := by
      ext s
      change s ∈ K ↔ s ∈ L
      rw [hL]
      exact ⟨fun hs => ⟨hs, fun hxs => hx (singleton_mem_of_mem hs hxs)⟩, fun hs => hs.1⟩
    exact this ▸ h

/-- **Removal of a finite set of vertices.** Let `W` be a finite set and let `L` be the subcomplex of
the faces of `K` without vertices in `W`. If for every `τ ⊆ W` that is a face of `K` or empty the
reduced homology of the link of `τ` in `K` vanishes in the degrees below `m - 1`, the same holds
for `L`. -/
theorem IsAcyclicBelow.of_links {W : Finset ι} (hL : ∀ τ, τ ∈ L ↔ τ ∈ K ∧ Disjoint τ W)
    (h : ∀ τ ∈ augFaces K, τ ⊆ W → IsAcyclicBelow R (link K τ) m) : IsAcyclicBelow R L m := by
  classical
  have key : ∀ A ⊆ W, ∀ τ ∈ augFaces K, τ ⊆ W → Disjoint τ A →
      ∀ M : PreAbstractSimplicialComplex ι, (∀ σ, σ ∈ M ↔ σ ∈ link K τ ∧ Disjoint σ A) →
        IsAcyclicBelow R M m := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _ τ hτ hτW _ M hM
      have : M = link K τ := by
        ext σ
        change σ ∈ M ↔ σ ∈ link K τ
        rw [hM]
        exact and_iff_left (disjoint_empty_right σ)
      exact this ▸ h τ hτ hτW
    | insert x A hxA ih =>
      intro hA τ hτ hτW hdis M hM
      rw [disjoint_insert_right] at hdis
      have hA' := (subset_insert x A).trans hA
      let N : PreAbstractSimplicialComplex ι :=
        { faces := {s | s ∈ link K τ ∧ Disjoint s A}
          isRelLowerSet_faces := fun s hs => ⟨((link K τ).isRelLowerSet_faces hs.1).1,
            fun t ht htn => ⟨((link K τ).isRelLowerSet_faces hs.1).2 ht htn,
              hs.2.mono_left ht⟩⟩ }
      have hN : ∀ s, s ∈ N ↔ s ∈ link K τ ∧ Disjoint s A := fun _ => Iff.rfl
      refine IsAcyclicBelow.deletion (K := N) (W := {x}) (fun σ => ?_)
        (fun σ _ v _ w _ hv hw => hv.trans hw.symm) (ih hA' τ hτ hτW hdis.2 N hN)
        fun y hy hyN => ?_
      · rw [hM, hN, disjoint_insert_right, and_assoc, and_comm (a := Disjoint σ A)]
        refine and_congr_right fun _ => and_congr_left fun _ => ?_
        exact ⟨fun h v hv hvx => h (hvx ▸ hv), fun h hx => h x hx rfl⟩
      · obtain rfl : y = x := hy
        rw [hN, mem_link_iff_of_nonempty (singleton_nonempty y), disjoint_singleton_left,
          singleton_union] at hyN
        refine ih hA' (insert y τ) (.inr hyN.1.2)
          (insert_subset (hA (mem_insert_self y A)) hτW)
          (disjoint_insert_left.2 ⟨hxA, hdis.2⟩) _ fun σ => ?_
        rcases σ.eq_empty_or_nonempty with rfl | hσ
        · exact ⟨fun h => absurd ((link N {y}).isRelLowerSet_faces h).1 not_nonempty_empty,
            fun h => absurd ((link K _).isRelLowerSet_faces h.1).1 not_nonempty_empty⟩
        · rw [mem_link_iff_of_nonempty hσ, mem_link_iff_of_nonempty hσ, hN,
            mem_link_iff_of_nonempty (hσ.mono subset_union_left), disjoint_insert_right,
            disjoint_singleton_right, disjoint_union_left, disjoint_union_left,
            disjoint_singleton_left, disjoint_singleton_left, union_assoc, singleton_union]
          have := hdis.1
          tauto
  refine key W subset_rfl ∅ empty_mem_augFaces (empty_subset W) (disjoint_empty_left W) L
    fun σ => ?_
  rw [hL]
  refine and_congr_left fun _ => ?_
  rcases σ.eq_empty_or_nonempty with rfl | hσ
  · exact ⟨fun h => absurd (K.isRelLowerSet_faces h).1 not_nonempty_empty,
      fun h => absurd ((link K _).isRelLowerSet_faces h).1 not_nonempty_empty⟩
  · rw [mem_link_iff_of_nonempty hσ, union_empty]
    exact (and_iff_right (disjoint_empty_right σ)).symm

/-- **Removal of a finite set of vertices, with a bound on the number of removed vertices.** Let `W`
be a finite set such that every face of `K` with vertices in `W` has at most `c` vertices. If for
every `τ ⊆ W` that is a face of `K` or empty the reduced homology of the link of `τ` in `K` vanishes
in the degrees below `m - |τ| - 1`, then the reduced homology of the subcomplex of the faces without
vertices in `W` vanishes in the degrees below `m - c - 1`. For triangulated balls of dimension `k`
the hypothesis holds with `m = k + 1`. -/
theorem IsAcyclicBelow.of_links_of_card_le {W : Finset ι} {c : ℕ}
    (hL : ∀ τ, τ ∈ L ↔ τ ∈ K ∧ Disjoint τ W) (hc : ∀ τ ∈ K, τ ⊆ W → τ.card ≤ c)
    (h : ∀ τ ∈ augFaces K, τ ⊆ W → IsAcyclicBelow R (link K τ) (m - τ.card)) :
    IsAcyclicBelow R L (m - c) := by
  refine .of_links hL fun τ hτ hτW => (h τ hτ hτW).mono (Nat.sub_le_sub_left ?_ m)
  rcases hτ with rfl | hτ
  · exact Nat.zero_le c
  · exact hc τ hτ hτW

/-! ### Unions of several subcomplexes -/

omit [DecidableEq ι] in
/-- The faces of a union of complexes. -/
theorem mem_iSup_complex {κ : Sort*} {X : κ → PreAbstractSimplicialComplex ι} {s : Finset ι} :
    s ∈ (⨆ c, X c) ↔ ∃ c, s ∈ X c := by
  change s ∈ ⋃ K ∈ Set.range X, K.faces ↔ _
  simp only [Set.mem_iUnion, Set.mem_range, exists_prop, exists_exists_eq_and]
  rfl

omit [DecidableEq ι] in
/-- **Unions of several subcomplexes** (R. Meshulam's nerve theorem when the nerve is a simplex). Let
`X_c`, `c ∈ S`, be subcomplexes, `S` finite and nonempty. If for every nonempty `Γ ⊆ S` the reduced
homology of `⋂_{c ∈ Γ} X_c` vanishes in the degrees below `m - |Γ|`, then the reduced homology of
the union of the `X_c` vanishes in the degrees below `m - 1`. -/
theorem IsAcyclicBelow.biSup {κ : Type*} [DecidableEq κ] {S : Finset κ} (hS : S.Nonempty) :
    ∀ (X : κ → PreAbstractSimplicialComplex ι) (m : ℕ),
      (∀ Γ ⊆ S, Γ.Nonempty → IsAcyclicBelow R (⨅ c ∈ Γ, X c) (m + 1 - Γ.card)) →
        IsAcyclicBelow R (⨆ c ∈ S, X c) m := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    intro X m h
    simpa using h {a} subset_rfl (singleton_nonempty a)
  | cons a S ha hS ih =>
    intro X m h
    rw [cons_eq_insert, Finset.iSup_insert]
    refine .sup ?_ (ih X m fun Γ hΓ hne => h Γ (hΓ.trans (subset_cons ha)) hne) ?_
    · simpa using h {a} (by simp) (singleton_nonempty a)
    · have hinf : X a ⊓ ⨆ c ∈ S, X c = ⨆ c ∈ S, X a ⊓ X c := by
        ext s
        change s ∈ X a ∧ s ∈ (⨆ c ∈ S, X c) ↔ s ∈ ⨆ c ∈ S, X a ⊓ X c
        simp only [mem_iSup_complex, exists_prop]
        change _ ↔ ∃ c, c ∈ S ∧ s ∈ X a ∧ s ∈ X c
        exact ⟨fun ⟨h, c, hc, h'⟩ => ⟨c, hc, h, h'⟩, fun ⟨c, hc, h, h'⟩ => ⟨h, c, hc, h'⟩⟩
      rw [hinf]
      refine ih (fun c => X a ⊓ X c) (m - 1) fun Γ hΓ hne => ?_
      have h1 := h (insert a Γ) (by
        rw [cons_eq_insert]; exact insert_subset_insert a hΓ) (insert_nonempty _ _)
      rw [card_insert_of_notMem fun h => ha (hΓ h), Finset.iInf_insert] at h1
      have h2 : ⨅ c ∈ Γ, X a ⊓ X c = X a ⊓ ⨅ c ∈ Γ, X c := by
        refine le_antisymm (le_inf ?_ (le_iInf₂ fun c hc => ?_))
          (le_iInf₂ fun c hc => inf_le_inf_left _ (iInf₂_le c hc))
        · obtain ⟨b, hb⟩ := hne
          exact (iInf₂_le b hb).trans inf_le_left
        · exact (iInf₂_le c hc).trans inf_le_right
      rw [h2]
      exact h1.mono (by have := hne.card_pos; omega)

end TopComb
