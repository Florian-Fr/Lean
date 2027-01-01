module

public import TopComb.Cech.ClosedUnionPair
public import TopComb.Cech.VietorisBegle

/-!
# Relative Čech cohomology and the fibres of a closed map

Let `r : Z → B` be a closed continuous map of paracompact Hausdorff spaces, `K ⊆ Z` closed and `M` a
coefficient module. For `D ⊆ B` consider the groups `Ȟⁿ(r⁻¹(D), K ∩ r⁻¹(D); M)`.

* `Cech.exists_isOpen_subsetRestrict_rel_eq_zero`: tautness for the restriction of relative classes
  to closed subsets.
* `Cech.eq_zero_of_restrict_fibres`: if the groups in the degree `n - 1` vanish for all closed
  `D ⊆ C`, a class in the degree `n` over `C` vanishes if its restrictions to the fibres over the
  points of `C` vanish.
* `Cech.subsingleton_cohomology_preimage_of_fibres`: if the relative groups of the fibres vanish in
  the degrees `≤ n`, then the groups over `C` vanish in the degrees `≤ n`.

If the pairs `(r⁻¹(b), K ∩ r⁻¹(b))` have no cohomology in the degrees `< n`, these statements say
that a class in the degree `n` is determined by its values on the fibres. This is used in place of
the Leray spectral sequence of `K → B` in the proof of Theorem 2.3 of arXiv:2611.41670.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology

universe u v

namespace TopComb.Cech

section Taut

variable {X : Type u} [TopologicalSpace X] {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R}
  {n : ℕ}

/-- **Tautness for the restriction of relative classes to closed subsets**: let `A` and `F ⊆ C` be
closed subsets of a paracompact Hausdorff space. If the restriction of `z ∈ Ȟⁿ(C, A ∩ C; M)` to
`(F, A ∩ F)` vanishes, there is an open neighbourhood `U` of `F` such that the restriction of `z` to
every subset of `U ∩ C` vanishes. -/
theorem exists_isOpen_subsetRestrict_rel_eq_zero [T2Space X] [ParacompactSpace X] {A C F : Set X}
    (hA : IsClosed A) (hC : IsClosed C) (hF : IsClosed F) (hFC : F ⊆ C)
    (z : cohomology PUnit.{1} ↥C (Subtype.val ⁻¹' A) M n)
    (hz : (subsetRestrict A M n hFC).hom z = 0) :
    ∃ U, IsOpen U ∧ F ⊆ U ∧ ∀ D, D ⊆ U → ∀ hD : D ⊆ C, (subsetRestrict A M n hD).hom z = 0 := by
  have : ParacompactSpace C := hC.isClosedEmbedding_subtypeVal.paracompactSpace
  let i : C(F, C) := ⟨inclusion hFC, continuous_inclusion hFC⟩
  let F' : Set C := Subtype.val ⁻¹' F
  let A' : Set C := Subtype.val ⁻¹' A
  have hr : range i = F' := range_inclusion hFC
  have hi : IsClosedEmbedding i :=
    ⟨.inclusion hFC, by rw [hr]; exact hF.preimage continuous_subtype_val⟩
  obtain ⟨y, hy⟩ := (exact_closedUnion₁ (M := M) (n := n) hi
    (hA.preimage continuous_subtype_val : IsClosed A') (B := A' ∪ F') (by rw [hr])
    (D := Subtype.val ⁻¹' A) rfl z).1 hz
  obtain ⟨N, ⟨_, hN⟩, y', hy'⟩ := (tautSystem_union A' F').exists_restrictMap_eq M n y
  obtain ⟨V, hVo, hFV, hVN⟩ := mem_nhdsSet_iff_exists.1 hN
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hVo
  refine ⟨U, hU, fun x hx => hFV (show (⟨x, hFC hx⟩ : C) ∈ F' from hx), fun D hDU hD => ?_⟩
  have hDN : (univ : Set D) ⊆ inclusion hD ⁻¹' (A' ∪ N) := fun x _ => Or.inr (hVN (hDU x.2))
  have h0 : Subsingleton (cohomology PUnit.{1} D univ M n) :=
    ModuleCat.subsingleton_of_isZero (isZero_cohomology_univ .rel M n)
  have hc := continuous_inclusion hD
  have hz' : z = (cohomologyMap .rel M n continuous_id (punit_equivariant _)
      (show (Subtype.val ⁻¹' A : Set C) ⊆ id ⁻¹' (A' ∪ N) from subset_union_left)).hom y' := by
    rw [← hy, ← hy', restrictMap, ← cohomologyMap_id_eq_restrict M n,
      ← cohomologyMap_id_eq_restrict M n]
    exact cohomologyMap_apply_comp continuous_id continuous_id continuous_id (fun _ => rfl)
      _ _ _ y'
  have hD0 : (Subtype.val ⁻¹' A : Set D) ⊆ inclusion hD ⁻¹' (A' ∪ N) := fun x _ => hDN (mem_univ x)
  rw [hz']
  refine (cohomologyMap_apply_comp hc continuous_id hc (fun _ => rfl) _ _ hD0 y').trans ?_
  refine (cohomologyMap_apply_comp (B₁ := univ) continuous_id hc hc (fun _ => rfl) hDN
    (subset_univ _) hD0 y').symm.trans ?_
  rw [Subsingleton.elim ((cohomologyMap .rel M n hc (fun _ _ => rfl) hDN).hom y') 0, map_zero]

end Taut

variable {Z B : Type u} [TopologicalSpace Z] [TopologicalSpace B] {R : Type v} [CommRing R]
  {M : ModuleCat.{max u v} R} {r : Z → B} (hr : Continuous r) {K : Set Z} (hK : IsClosed K)
  [T2Space Z] [ParacompactSpace Z] [T2Space B] [ParacompactSpace B]
  (hcl : IsClosedMap r) {C : Set B} (hC : IsClosed C)

include hr hK hcl hC

/-- **Relative classes that vanish on the fibres.** Let `r : Z → B` be a closed continuous map of
paracompact Hausdorff spaces and let `K ⊆ Z` and `C ⊆ B` be closed. If the groups
`Ȟⁿ⁻¹(r⁻¹(D), K ∩ r⁻¹(D); M)` vanish for all closed `D ⊆ C`, a class of
`Ȟⁿ(r⁻¹(C), K ∩ r⁻¹(C); M)` vanishes if its restrictions to the fibres over the points of `C`
vanish. -/
theorem eq_zero_of_restrict_fibres {n : ℕ}
    (hprev : ∀ k, k + 1 = n → ∀ D, IsClosed D → D ⊆ C →
      Subsingleton (cohomology PUnit.{1} ↥(r ⁻¹' D) (Subtype.val ⁻¹' K) M k))
    (z : cohomology PUnit.{1} ↥(r ⁻¹' C) (Subtype.val ⁻¹' K) M n)
    (hz : ∀ b, ∀ hb : b ∈ C, (subsetRestrict K M n
      (preimage_mono (f := r) (singleton_subset_iff.2 hb))).hom z = 0) : z = 0 := by
  suffices H : ∀ h : C ⊆ C, (subsetRestrict K M n (preimage_mono (f := r) h)).hom z = 0 from
    (subsetRestrict_self_apply z).symm.trans (H subset_rfl)
  refine closed_induction (P := fun D => ∀ h : D ⊆ C,
    (subsetRestrict K M n (preimage_mono (f := r) h)).hom z = 0) hC
    (fun P Q hP hQ hPC hQC h₁ h₂ _ h => ?_) (fun {S} D hD hlf hd hDC hz h => ?_) fun b hb => ?_
  · have hw : unionToProd K M n (r ⁻¹' P) (r ⁻¹' Q)
        ((subsetRestrict K M n (preimage_mono (f := r) h)).hom z) = 0 := Prod.ext
      ((subsetRestrict_apply_apply _ _ z).trans (h₁ hPC))
      ((subsetRestrict_apply_apply _ _ z).trans (h₂ hQC))
    cases n with
    | zero =>
      exact injective_unionToProd_zero hK (hP.preimage hr) (hQ.preimage hr) M
        (hw.trans (map_zero _).symm)
    | succ n =>
      obtain ⟨v, hv⟩ := (exact_unionConnecting_unionToProd hK (hP.preimage hr) (hQ.preimage hr)
        M n _).1 hw
      have := hprev n rfl (P ∩ Q) (hP.inter hQ) (inter_subset_left.trans hPC)
      have hv0 : v = 0 := Subsingleton.elim (α := cohomology PUnit.{1} ↥(r ⁻¹' (P ∩ Q))
        (Subtype.val ⁻¹' K) M n) v 0
      rw [hv0] at hv
      exact hv.symm.trans (map_zero _)
  · exact eq_zero_of_locallyFinite (D := fun s => r ⁻¹' D s)
      (fun s => (hD s).preimage hr) (hlf.preimage_continuous hr) (fun s t h => (hd h).preimage r)
      preimage_iUnion K (fun s => preimage_mono (subset_iUnion D s)) _ fun s =>
        (subsetRestrict_apply_apply _ _ z).trans (hz s (hDC s))
  · obtain ⟨U, hU, hbU, h⟩ := exists_isOpen_subsetRestrict_rel_eq_zero hK (hC.preimage hr)
      (isClosed_singleton.preimage hr) (preimage_mono (f := r) (singleton_subset_iff.2 hb)) z
      (hz b hb)
    refine ⟨(r '' Uᶜ)ᶜ, (hcl _ hU.isClosed_compl).isOpen_compl, ?_, fun D _ _ hDU hDC => ?_⟩
    · rintro ⟨m, hm, hmb⟩
      exact hm (hbU hmb)
    · exact h (r ⁻¹' D) (fun m hm => by_contra fun hmU => hDU hm ⟨m, hmU, rfl⟩)
        (preimage_mono (f := r) hDC)

/-- **Pairs with acyclic fibres.** In the situation of `Cech.eq_zero_of_restrict_fibres`, suppose
that `Ȟᵏ(r⁻¹(b), K ∩ r⁻¹(b); M) = 0` for `k ≤ n` and all `b ∈ C`. Then
`Ȟᵏ(r⁻¹(C), K ∩ r⁻¹(C); M) = 0` for `k ≤ n`. -/
theorem subsingleton_cohomology_preimage_of_fibres {n : ℕ}
    (H : ∀ k ≤ n, ∀ b ∈ C,
      Subsingleton (cohomology PUnit.{1} ↥(r ⁻¹' {b}) (Subtype.val ⁻¹' K) M k)) :
    Subsingleton (cohomology PUnit.{1} ↥(r ⁻¹' C) (Subtype.val ⁻¹' K) M n) := by
  induction n generalizing C with
  | zero =>
    refine subsingleton_of_forall_eq 0 fun z => eq_zero_of_restrict_fibres hr hK hcl hC
      (fun k hk => by omega) z fun b hb => ?_
    have := H 0 le_rfl b hb
    exact Subsingleton.elim _ _
  | succ n ih =>
    refine subsingleton_of_forall_eq 0 fun z => eq_zero_of_restrict_fibres hr hK hcl hC
      (fun k hk D hD hDC => ?_) z fun b hb => ?_
    · obtain rfl : k = n := by omega
      exact ih hD fun j hj b hb => H j (by omega) b (hDC hb)
    · have := H (n + 1) le_rfl b hb
      exact Subsingleton.elim _ _

end TopComb.Cech
