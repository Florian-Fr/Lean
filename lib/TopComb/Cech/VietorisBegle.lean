module

public import TopComb.Cech.ClosedMapTaut
public import TopComb.Cech.ClosedRestriction

/-!
# The theorem of Vietoris and Begle in Čech cohomology

Let `q : Y → B` be a closed continuous map of paracompact Hausdorff spaces, `M` a coefficient module
and `N ≥ 1`. If for every `b ∈ B` the map `q⁻¹(b) → {b}` induces bijections
`Ȟⁿ({b}; M) → Ȟⁿ(q⁻¹(b); M)` in the degrees `n < N`, then for every closed `K ⊆ B` the map
`Ȟⁿ(B, K; M) → Ȟⁿ(Y, q⁻¹(K); M)` is bijective for `n < N` and injective for `n = N`. Neither the
dimension of `B` nor the dimension of the fibres is restricted.

* `Cech.overMap`: the map `Ȟⁿ(C, K ∩ C; M) → Ȟⁿ(q⁻¹(C), q⁻¹(K ∩ C); M)` for `C ⊆ B`.
* `Cech.isBijectiveOver_of_fibres`, `Cech.injective_overMap_of_fibres`: the theorem over the closed
  subsets of a closed set `C ⊆ B`, with the condition on the fibres over the points of `C`.
* `Cech.vietorisBegle_bijective`, `Cech.vietorisBegle_injective`: the theorem for `C = B`.
* `Cech.vietorisBegle_of_acyclic`: the theorem with the condition that the maps of the fibres to a
  point induce isomorphisms in the degrees `n < N`.

**Proof.** Induction on `n`, first for `K = ∅`, for all closed subsets `D` of `C` at the same time;
both steps use the principle `Cech.closed_induction` for properties of closed sets that hold
locally. Let `z ∈ Ȟⁿ(D)` have image zero, and consider the closed `D' ⊆ D` with `z|D' = 0`. Every
point has a neighbourhood whose closed subsets have this property, by tautness. If `z` vanishes on
`P` and `Q`, then `z|P ∪ Q = δ w`, and the image of `w` is the difference of restrictions of classes
on `q⁻¹(P)` and `q⁻¹(Q)`; by the statements in degree `n - 1` the same holds for `w`, so that
`δ w = 0`. For `y ∈ Ȟⁿ(q⁻¹(D))` consider the closed `D' ⊆ D` for which `y|q⁻¹(D')` is in the image.
Locally `y` differs from the image of a constant class by a class that vanishes on the fibre, hence
on the inverse image of a neighbourhood, since `q` is closed. For two sets the classes agree on the
intersection by the first step and can be glued, and the remaining difference is `δ` of a class of
degree `n - 1`. Pairs are treated by the five lemma.

The theorem is used in Bredon, *Introduction to Compact Transformation Groups*, p. 371, for the
projection from the Borel construction to the orbit space.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology

universe u v

namespace TopComb.Cech

variable {Y B : Type u} [TopologicalSpace Y] [TopologicalSpace B] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) {q : Y → B} (hq : Continuous q) (K : Set B)

/-- **The map of a part of the base**: `Ȟⁿ(C, K ∩ C; M) → Ȟⁿ(q⁻¹(C), q⁻¹(K ∩ C); M)` for a
continuous map `q : Y → B` and `C, K ⊆ B`. -/
def overMap (C : Set B) (n : ℕ) : cohomology PUnit.{1} C (Subtype.val ⁻¹' K) M n →ₗ[R]
    cohomology PUnit.{1} ↥(q ⁻¹' C) (Subtype.val ⁻¹' (q ⁻¹' K)) M n :=
  (cohomologyMap .rel M n (hq.restrictPreimage (s := C)) (punit_equivariant _)
    (subset_rfl : C.restrictPreimage q ⁻¹' (Subtype.val ⁻¹' K) ⊆ _)).hom

variable {M K} {n N : ℕ}

theorem isBijectiveOver_iff {C : Set B} :
    IsBijectiveOver M hq K N C ↔ ∀ n < N, Function.Bijective (overMap M hq K C n) :=
  Iff.rfl

/-- The maps `Cech.overMap` are compatible with restrictions. -/
theorem overMap_subsetRestrict {C C' : Set B} (h : C' ⊆ C)
    (x : cohomology PUnit.{1} C (Subtype.val ⁻¹' K) M n) :
    overMap M hq K C' n ((subsetRestrict K M n h).hom x) =
      (subsetRestrict (q ⁻¹' K) M n (preimage_mono (f := q) h)).hom (overMap M hq K C n x) :=
  cohomologyMap_apply_eq_apply (hq.restrictPreimage (s := _)) (continuous_inclusion h)
    (continuous_inclusion (preimage_mono (f := q) h)) (hq.restrictPreimage (s := _))
    (fun _ => rfl) (subset_refl _) (subset_refl _) (subset_refl _) (subset_refl _) x

section Taut

/-- A class on `{b}` is the restriction of a class on `C` for `b ∈ C`, that of the constant map. -/
theorem exists_subsetRestrict_singleton_eq (hK : K = ∅) {C : Set B} {b : B} (hb : {b} ⊆ C)
    (w : cohomology PUnit.{1} ↥({b} : Set B) (Subtype.val ⁻¹' K) M n) :
    ∃ x : cohomology PUnit.{1} C (Subtype.val ⁻¹' K) M n, (subsetRestrict K M n hb).hom x = w := by
  have hc : Continuous fun _ : C => (⟨b, rfl⟩ : ({b} : Set B)) := continuous_const
  have h0 : (Subtype.val ⁻¹' K : Set C) ⊆
      (fun _ : C => (⟨b, rfl⟩ : ({b} : Set B))) ⁻¹' (Subtype.val ⁻¹' K) := by
    rw [hK]
    exact fun x hx => hx.elim
  refine ⟨(cohomologyMap .rel M n hc (fun _ _ => rfl) h0).hom w, ?_⟩
  refine (cohomologyMap_apply_comp (continuous_inclusion hb) hc continuous_id
    (fun z => Subtype.ext z.2.symm) _ _ (subset_refl _) w).trans ?_
  have e := cohomologyMap_eq_id .rel M n (A := (Subtype.val ⁻¹' K : Set ({b} : Set B)))
    continuous_id (punit_equivariant _) rfl (subset_refl _)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) w

end Taut

section Induction

variable [T2Space Y] [ParacompactSpace Y] [T2Space B] [ParacompactSpace B]
  {C : Set B} (hC : IsClosed C)

include hC

/-- **Injectivity** in the theorem of Vietoris and Begle: if `q` induces bijections in the degree
`n - 1` over all closed subsets of `C`, and in the case `n = 0` injections over the points of `C`,
then it induces injections in the degree `n`. -/
theorem injective_overMap_of_prev (hK : K = ∅) (n : ℕ)
    (hprev : ∀ k, k + 1 = n → ∀ D, IsClosed D → D ⊆ C → Function.Bijective (overMap M hq K D k))
    (h0 : n = 0 → ∀ b ∈ C, Function.Injective (overMap M hq K {b} 0)) :
    Function.Injective (overMap M hq K C n) := by
  have hKc : IsClosed K := hK ▸ isClosed_empty
  have hKc' := hKc.preimage hq
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  suffices H : ∀ h : C ⊆ C, (subsetRestrict K M n h).hom z = 0 from
    (subsetRestrict_self_apply z).symm.trans (H subset_rfl)
  refine closed_induction (P := fun D => ∀ h : D ⊆ C, (subsetRestrict K M n h).hom z = 0) hC
    (fun P Q hP hQ hPC hQC h₁ h₂ _ h => ?_) (fun {S} D hD hlf hd hDC hz h => ?_) fun b hb => ?_
  · -- the union of two sets
    have hw : unionToProd K M n P Q ((subsetRestrict K M n h).hom z) = 0 := Prod.ext
      ((subsetRestrict_apply_apply _ _ z).trans (h₁ hPC))
      ((subsetRestrict_apply_apply _ _ z).trans (h₂ hQC))
    cases n with
    | zero => exact injective_unionToProd_zero hKc hP hQ M (hw.trans (map_zero _).symm)
    | succ n =>
      have hb := hprev n rfl
      obtain ⟨v, hv⟩ := (exact_unionConnecting_unionToProd hKc hP hQ M n _).1 hw
      have e : (unionConnecting hKc' (hP.preimage hq) (hQ.preimage hq) M n).hom
          (overMap M hq K (P ∩ Q) n v) = 0 := by
        refine (cohomologyMap_unionConnecting hq hKc hP hQ hKc' (hP.preimage hq) (hQ.preimage hq) n
          v).symm.trans ?_
        rw [hv]
        exact (overMap_subsetRestrict hq h z).trans ((congrArg _ hz).trans (map_zero _))
      obtain ⟨⟨y₁, y₂⟩, hy⟩ :=
        (exact_prodToInter_unionConnecting hKc' (hP.preimage hq) (hQ.preimage hq) M n _).1 e
      obtain ⟨x₁, rfl⟩ := (hb P hP hPC).2 y₁
      obtain ⟨x₂, rfl⟩ := (hb Q hQ hQC).2 y₂
      have hx : prodToInter K M n P Q (x₁, x₂) = v := by
        refine (hb _ (hP.inter hQ) (inter_subset_left.trans hPC)).1 (Eq.trans ?_ hy)
        refine (map_add (overMap M hq K (P ∩ Q) n) _ _).trans (congrArg₂ (· + ·)
          (overMap_subsetRestrict hq inter_subset_left x₁) ?_)
        exact (map_neg (overMap M hq K (P ∩ Q) n) _).trans
          (congrArg _ (overMap_subsetRestrict hq inter_subset_right x₂))
      rw [← hv, ← hx]
      exact (exact_prodToInter_unionConnecting hKc hP hQ M n).apply_apply_eq_zero _
  · exact eq_zero_of_locallyFinite hD hlf hd rfl K (subset_iUnion D) _ fun s =>
      (subsetRestrict_apply_apply _ _ z).trans (hz s (hDC s))
  · -- a neighbourhood of a point
    have hbC : {b} ⊆ C := singleton_subset_iff.2 hb
    have hzb : (subsetRestrict K M n hbC).hom z = 0 := by
      cases n with
      | zero =>
        refine h0 rfl b hb ((overMap_subsetRestrict hq hbC z).trans ?_)
        rw [map_zero, hz, map_zero]
      | succ n =>
        have := subsingleton_cohomology_singleton_succ hK b M n
        exact Subsingleton.elim _ _
    obtain ⟨U, hU, hbU, h⟩ :=
      exists_isOpen_subsetRestrict_eq_zero hK hC isClosed_singleton hbC z hzb
    exact ⟨U, hU, hbU rfl, fun D _ _ hDU hDC => h D hDU hDC⟩

/-- **Surjectivity** in the theorem of Vietoris and Begle: if the closed map `q` induces bijections
in the degree `n - 1` and injections in the degree `n` over all closed subsets of `C`, and
surjections in the degree `n` over the points of `C`, then it induces surjections in the degree `n`.
-/
theorem surjective_overMap_of_prev (hcl : IsClosedMap q) (hK : K = ∅) (n : ℕ)
    (hprev : ∀ k, k + 1 = n → ∀ D, IsClosed D → D ⊆ C → Function.Bijective (overMap M hq K D k))
    (hinj : ∀ D, IsClosed D → D ⊆ C → Function.Injective (overMap M hq K D n))
    (hpt : ∀ b ∈ C, Function.Surjective (overMap M hq K {b} n)) :
    Function.Surjective (overMap M hq K C n) := by
  have hKc : IsClosed K := hK ▸ isClosed_empty
  have hKc' := hKc.preimage hq
  have hK' : q ⁻¹' K = ∅ := by rw [hK, preimage_empty]
  intro y
  suffices H : ∀ h : C ⊆ C, ∃ x, overMap M hq K C n x =
      (subsetRestrict (q ⁻¹' K) M n (preimage_mono (f := q) h)).hom y by
    obtain ⟨x, hx⟩ := H subset_rfl
    exact ⟨x, hx.trans (subsetRestrict_self_apply y)⟩
  refine closed_induction (P := fun D => ∀ h : D ⊆ C, ∃ x, overMap M hq K D n x =
    (subsetRestrict (q ⁻¹' K) M n (preimage_mono (f := q) h)).hom y) hC
    (fun P Q hP hQ hPC hQC h₁ h₂ _ h => ?_) (fun {S} D hD hlf hd hDC hy h => ?_) fun b hb => ?_
  · -- the union of two sets
    obtain ⟨u, hu⟩ := h₁ hPC
    obtain ⟨v, hv⟩ := h₂ hQC
    have huv : prodToInter K M n P Q (u, v) = 0 := by
      refine hinj _ (hP.inter hQ) (inter_subset_left.trans hPC) (Eq.trans ?_ (map_zero _).symm)
      refine (map_add (overMap M hq K (P ∩ Q) n) _ _).trans ((congrArg₂ (· + ·)
        (overMap_subsetRestrict hq inter_subset_left u)
          ((map_neg (overMap M hq K (P ∩ Q) n) _).trans (congrArg _
            (overMap_subsetRestrict hq inter_subset_right v)))).trans ?_)
      rw [hu, hv, ← sub_eq_add_neg, sub_eq_zero]
      exact (subsetRestrict_apply_apply _ _ y).trans (subsetRestrict_apply_apply _ _ y).symm
    obtain ⟨w, hw⟩ := (exact_unionToProd_prodToInter hKc hP hQ M n _).1 huv
    have hw₁ : (subsetRestrict K M n subset_union_left).hom w = u := congrArg Prod.fst hw
    have hw₂ : (subsetRestrict K M n subset_union_right).hom w = v := congrArg Prod.snd hw
    let y' := (subsetRestrict (q ⁻¹' K) M n (preimage_mono (f := q) h)).hom y
    have hy' : unionToProd (q ⁻¹' K) M n (q ⁻¹' P) (q ⁻¹' Q)
        (y' - overMap M hq K (P ∪ Q) n w) = 0 := by
      refine (map_sub (unionToProd (q ⁻¹' K) M n (q ⁻¹' P) (q ⁻¹' Q)) _ _).trans
        (sub_eq_zero.2 (Prod.ext ?_ ?_))
      · refine (subsetRestrict_apply_apply _ _ y).trans (hu.symm.trans ?_)
        rw [← hw₁]
        exact overMap_subsetRestrict hq subset_union_left w
      · refine (subsetRestrict_apply_apply _ _ y).trans (hv.symm.trans ?_)
        rw [← hw₂]
        exact overMap_subsetRestrict hq subset_union_right w
    cases n with
    | zero =>
      have := injective_unionToProd_zero hKc' (hP.preimage hq) (hQ.preimage hq) M
        (hy'.trans (map_zero _).symm)
      exact ⟨w, (sub_eq_zero.1 this).symm⟩
    | succ n =>
      obtain ⟨t, ht⟩ :=
        (exact_unionConnecting_unionToProd hKc' (hP.preimage hq) (hQ.preimage hq) M n _).1 hy'
      obtain ⟨s, rfl⟩ := (hprev n rfl _ (hP.inter hQ) (inter_subset_left.trans hPC)).2 t
      refine ⟨w + (unionConnecting hKc hP hQ M n).hom s, ?_⟩
      rw [map_add, ← eq_sub_iff_add_eq']
      exact (cohomologyMap_unionConnecting hq hKc hP hQ hKc' (hP.preimage hq) (hQ.preimage hq) n
        s).trans ht
  · -- disjoint unions
    choose x hx using fun s => hy s (hDC s)
    obtain ⟨z, hz⟩ :=
      exists_subsetRestrict_eq_of_locallyFinite hD hlf hd rfl K (subset_iUnion D) x
    refine ⟨z, sub_eq_zero.1 (eq_zero_of_locallyFinite (D := fun s => q ⁻¹' D s)
      (fun s => (hD s).preimage hq) (hlf.preimage_continuous hq) (fun s t h => (hd h).preimage q)
      preimage_iUnion (q ⁻¹' K) (fun s => preimage_mono (subset_iUnion D s)) _ fun s => ?_)⟩
    rw [map_sub, sub_eq_zero]
    refine (overMap_subsetRestrict hq (subset_iUnion D s) z).symm.trans ?_
    rw [hz s, hx s]
    exact (subsetRestrict_apply_apply _ _ y).symm
  · -- a neighbourhood of a point
    have hbC : {b} ⊆ C := singleton_subset_iff.2 hb
    obtain ⟨w, hw⟩ :=
      hpt b hb ((subsetRestrict (q ⁻¹' K) M n (preimage_mono (f := q) hbC)).hom y)
    obtain ⟨x, rfl⟩ := exists_subsetRestrict_singleton_eq hK hbC w
    have h0 : (subsetRestrict (q ⁻¹' K) M n (preimage_mono (f := q) hbC)).hom
        (y - overMap M hq K C n x) = 0 := by
      rw [map_sub, ← hw, sub_eq_zero]
      exact overMap_subsetRestrict hq hbC x
    obtain ⟨U, hU, hbU, h⟩ := exists_isOpen_subsetRestrict_eq_zero hK' (hC.preimage hq)
      (isClosed_singleton.preimage hq) (preimage_mono (f := q) hbC) _ h0
    refine ⟨(q '' Uᶜ)ᶜ, (hcl _ hU.isClosed_compl).isOpen_compl, ?_, fun D _ _ hDU hDC => ?_⟩
    · rintro ⟨m, hm, hmb⟩
      exact hm (hbU hmb)
    · refine ⟨(subsetRestrict K M n hDC).hom x, ?_⟩
      have := h (q ⁻¹' D) (fun m hm => by_contra fun hmU => hDU hm ⟨m, hmU, rfl⟩)
        (preimage_mono (f := q) hDC)
      rw [map_sub, sub_eq_zero] at this
      rw [this]
      exact overMap_subsetRestrict hq hDC x

/-- **The theorem of Vietoris and Begle over closed subsets, without subspaces**: let `q : Y → B`
be a closed map of paracompact Hausdorff spaces and `C ⊆ B` closed. If `q` induces bijections
`Ȟⁿ({b}; M) → Ȟⁿ(q⁻¹(b); M)` for `n < N` and `b ∈ C`, it induces bijections
`Ȟⁿ(C; M) → Ȟⁿ(q⁻¹(C); M)` for `n < N`. -/
theorem bijective_overMap_empty_of_fibres (hcl : IsClosedMap q) (hK : K = ∅)
    (H : ∀ b ∈ C, IsBijectiveOver M hq K N {b}) (hn : n < N) :
    Function.Bijective (overMap M hq K C n) := by
  suffices h : ∀ n < N, ∀ D, IsClosed D → D ⊆ C → Function.Bijective (overMap M hq K D n) from
    h n hn C hC subset_rfl
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hprev : ∀ D ⊆ C, ∀ k, k + 1 = n → ∀ E, IsClosed E → E ⊆ D →
        Function.Bijective (overMap M hq K E k) := fun D hDC k hk E hE hED =>
      ih k (by omega) (by omega) E hE (hED.trans hDC)
    have hinj : ∀ D, IsClosed D → D ⊆ C → Function.Injective (overMap M hq K D n) :=
      fun D hD hDC => injective_overMap_of_prev hq hD hK n (hprev D hDC)
        fun h0 b hb => (H b (hDC hb) 0 (h0 ▸ hn)).1
    exact fun D hD hDC => ⟨hinj D hD hDC, surjective_overMap_of_prev hq hD hcl hK n (hprev D hDC)
      (fun E hE hED => hinj E hE (hED.trans hDC)) fun b hb => (H b (hDC hb) n hn).2⟩

/-- **The theorem of Vietoris and Begle over closed subsets, without subspaces, in the degree** `N`:
under the hypotheses of `Cech.bijective_overMap_empty_of_fibres` the map `Ȟᴺ(C; M) → Ȟᴺ(q⁻¹(C); M)`
is injective, if `N ≥ 1`. -/
theorem injective_overMap_empty_of_fibres (hcl : IsClosedMap q) (hK : K = ∅)
    (H : ∀ b ∈ C, IsBijectiveOver M hq K N {b}) (hN : 0 < N) (hn : n ≤ N) :
    Function.Injective (overMap M hq K C n) :=
  injective_overMap_of_prev hq hC hK n (fun k hk D hD hDC =>
    bijective_overMap_empty_of_fibres hq hD hcl hK (fun b hb => H b (hDC hb)) (by omega))
    fun _ b hb => (H b hb 0 hN).1

end Induction

section Pairs

/-- The inclusion `C ∩ K → C` for subsets of a space. -/
def interIncl {X : Type*} [TopologicalSpace X] (C K : Set X) : C(↥(C ∩ K), C) :=
  ⟨inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩

theorem range_interIncl {X : Type*} [TopologicalSpace X] (C K : Set X) :
    range (interIncl C K) = Subtype.val ⁻¹' K := by
  exact (range_inclusion inter_subset_left).trans
    (Set.ext fun x => ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩)

theorem isClosedEmbedding_interIncl {X : Type*} [TopologicalSpace X] {C K : Set X}
    (hK : IsClosed K) : IsClosedEmbedding (interIncl C K) :=
  ⟨.inclusion inter_subset_left, by rw [range_interIncl]; exact hK.preimage continuous_subtype_val⟩

/-- The map `Ȟⁿ(C, K ∩ C; M) → Ȟⁿ(C; M)`; the empty subset is written as the inverse image of the
empty subset of the space. -/
def forgetPair {X : Type u} [TopologicalSpace X] (M : ModuleCat.{max u v} R) (C K : Set X)
    {A : Set X} (hA : A ⊆ K) (n : ℕ) :
    cohomology PUnit.{1} C (Subtype.val ⁻¹' K) M n →ₗ[R]
      cohomology PUnit.{1} C (Subtype.val ⁻¹' A) M n :=
  (cohomologyMap .rel M n continuous_id (punit_equivariant _)
    (show (Subtype.val ⁻¹' A : Set C) ⊆ id ⁻¹' (Subtype.val ⁻¹' K) from fun _ hx => hA hx)).hom

theorem overMap_forgetPair (C : Set B) {A : Set B} (hA : A ⊆ K) (n : ℕ)
    (x : cohomology PUnit.{1} C (Subtype.val ⁻¹' K) M n) :
    overMap M hq A C n (forgetPair M C K hA n x) =
      forgetPair M (q ⁻¹' C) (q ⁻¹' K) (preimage_mono (f := q) hA) n (overMap M hq K C n x) :=
  cohomologyMap_apply_eq_apply hq.restrictPreimage continuous_id continuous_id hq.restrictPreimage
    (fun _ => rfl) _ _ _ _ x

section Sequence

variable {X : Type u} [TopologicalSpace X] {A C L : Set X} (hA : A = ∅) (hL : IsClosed L)
  (hAL : A ⊆ L)

/-- The connecting map `Ȟⁿ(C ∩ L; M) → Ȟⁿ⁺¹(C, L ∩ C; M)` of a closed subset `L` of a space. -/
def interConnecting (M : ModuleCat.{max u v} R) (A : Set X) (C : Set X) (hL : IsClosed L) (n : ℕ) :
    cohomology PUnit.{1} ↥(C ∩ L) (Subtype.val ⁻¹' A) M n →ₗ[R]
      cohomology PUnit.{1} C (Subtype.val ⁻¹' L) M (n + 1) :=
  pairConnectingMap (Subtype.val ⁻¹' A) M n (isClosedEmbedding_interIncl hL) (range_interIncl C L)

include hA hL in
theorem exact_forgetPair (n : ℕ) : Function.Exact (forgetPair M C L hAL n)
    (subsetRestrict A M n (inter_subset_left : C ∩ L ⊆ C)).hom :=
  exact_pairMap₁ (isClosedEmbedding_interIncl hL) (range_interIncl C L)
    (by rw [hA, preimage_empty]) (by rw [hA, preimage_empty]) _ _

include hA in
theorem exact_subsetRestrict_interConnecting (n : ℕ) : Function.Exact
    (subsetRestrict A M n (inter_subset_left : C ∩ L ⊆ C)).hom (interConnecting M A C hL n) :=
  exact_pairMap₂ (isClosedEmbedding_interIncl hL) (range_interIncl C L)
    (by rw [hA, preimage_empty]) (by rw [hA, preimage_empty]) _

include hA in
theorem exact_interConnecting_forgetPair (n : ℕ) :
    Function.Exact (interConnecting M A C hL n) (forgetPair M C L hAL (n + 1)) :=
  exact_pairMap₃ (isClosedEmbedding_interIncl hL) (range_interIncl C L)
    (by rw [hA, preimage_empty]) (by rw [hA, preimage_empty]) _

theorem injective_forgetPair_zero : Function.Injective (forgetPair M C L hAL 0) := by
  rw [forgetPair, cohomologyMap_id_eq_restrict M 0 (preimage_mono hAL)]
  exact injective_cohomologyMapOfSubset_zero .rel _ M

end Sequence

theorem overMap_interConnecting {A : Set B} (hA : A = ∅) (C : Set B) (hK : IsClosed K) (n : ℕ)
    (x : cohomology PUnit.{1} ↥(C ∩ K) (Subtype.val ⁻¹' A) M n) :
    interConnecting M (q ⁻¹' A) (q ⁻¹' C) (hK.preimage hq) n (overMap M hq A (C ∩ K) n x) =
      overMap M hq K C (n + 1) (interConnecting M A C hK n x) :=
  pairConnectingMap_naturality (f := ⟨C.restrictPreimage q, hq.restrictPreimage⟩)
    (g := ⟨(C ∩ K).restrictPreimage q, hq.restrictPreimage⟩)
    (isClosedEmbedding_interIncl (hK.preimage hq)) (range_interIncl _ _)
    (isClosedEmbedding_interIncl hK) (range_interIncl C K) rfl subset_rfl
    (by rw [hA, preimage_empty, preimage_empty]) (by rw [hA, preimage_empty]) subset_rfl x

variable {C : Set B} (hK : IsClosed K)

include hK

/-- **The four lemma for a pair**, injectivity in the degree `n + 1`. -/
theorem injective_overMap_succ {A : Set B} (hA : A = ∅) (n : ℕ)
    (h₁ : Function.Surjective (overMap M hq A C n))
    (h₂ : Function.Injective (overMap M hq A (C ∩ K) n))
    (h₃ : Function.Injective (overMap M hq A C (n + 1))) :
    Function.Injective (overMap M hq K C (n + 1)) := by
  have hAK : A ⊆ K := hA ▸ empty_subset K
  have hA' : q ⁻¹' A = ∅ := by rw [hA, preimage_empty]
  have s₁ := fun x => overMap_subsetRestrict hq (M := M) (K := A) (n := n)
    (inter_subset_left : C ∩ K ⊆ C) x
  have s₂ := fun x => overMap_interConnecting (M := M) hq hA C hK n x
  have s₃ := fun x => overMap_forgetPair (M := M) hq C hAK (n + 1) x
  refine LinearMap.injective_of_surjective_of_injective_of_injective
    (subsetRestrict A M n (inter_subset_left : C ∩ K ⊆ C)).hom (interConnecting M A C hK n)
    (forgetPair M C K hAK (n + 1))
    (subsetRestrict (q ⁻¹' A) M n (inter_subset_left : q ⁻¹' C ∩ q ⁻¹' K ⊆ q ⁻¹' C)).hom
    (interConnecting M (q ⁻¹' A) (q ⁻¹' C) (hK.preimage hq) n)
    (forgetPair M (q ⁻¹' C) (q ⁻¹' K) (preimage_mono hAK) (n + 1))
    (overMap M hq A C n) (overMap M hq A (C ∩ K) n) (overMap M hq K C (n + 1))
    (overMap M hq A C (n + 1)) (LinearMap.ext fun x => (s₁ x).symm) (LinearMap.ext s₂)
    (LinearMap.ext fun x => (s₃ x).symm) (exact_subsetRestrict_interConnecting hA hK n)
    (exact_interConnecting_forgetPair hA hK hAK n)
    (exact_subsetRestrict_interConnecting hA' (hK.preimage hq) n) h₁ h₂ h₃

/-- **The five lemma for a pair**: if `q` induces bijections `Ȟᵏ(C; M) → Ȟᵏ(q⁻¹(C); M)` and
`Ȟᵏ(C ∩ K; M) → Ȟᵏ(q⁻¹(C ∩ K); M)` for `k ≤ n`, it induces a bijection
`Ȟⁿ(C, K ∩ C; M) → Ȟⁿ(q⁻¹(C), q⁻¹(K ∩ C); M)`. -/
theorem bijective_overMap_of_empty {A : Set B} (hA : A = ∅) (n : ℕ)
    (h₁ : ∀ k ≤ n, Function.Bijective (overMap M hq A C k))
    (h₂ : ∀ k ≤ n, Function.Bijective (overMap M hq A (C ∩ K) k)) :
    Function.Bijective (overMap M hq K C n) := by
  have hAK : A ⊆ K := hA ▸ empty_subset K
  have hA' : q ⁻¹' A = ∅ := by rw [hA, preimage_empty]
  have hK' := hK.preimage hq
  cases n with
  | zero =>
    exact LinearMap.bijective_of_bijective_of_injective_of_left_exact _ _ _ _ _ _ _
      (LinearMap.ext fun x => (overMap_forgetPair hq C hAK 0 x).symm)
      (LinearMap.ext fun x => (overMap_subsetRestrict hq inter_subset_left x).symm)
      (exact_forgetPair hA hK hAK 0) (exact_forgetPair hA' hK' (preimage_mono hAK) 0)
      (h₁ 0 le_rfl) (h₂ 0 le_rfl).1 (injective_forgetPair_zero hAK)
      (injective_forgetPair_zero (preimage_mono hAK))
  | succ n =>
    refine ⟨injective_overMap_succ hq hK hA n (h₁ n (by omega)).2 (h₂ n (by omega)).1
      (h₁ (n + 1) le_rfl).1, ?_⟩
    have s₂ := fun x => overMap_interConnecting (M := M) hq hA C hK n x
    have s₃ := fun x => overMap_forgetPair (M := M) hq C hAK (n + 1) x
    have s₄ := fun x => overMap_subsetRestrict hq (M := M) (K := A) (n := n + 1)
      (inter_subset_left : C ∩ K ⊆ C) x
    exact LinearMap.surjective_of_surjective_of_surjective_of_injective
      (interConnecting M A C hK n) (forgetPair M C K hAK (n + 1))
      (subsetRestrict A M (n + 1) (inter_subset_left : C ∩ K ⊆ C)).hom
      (interConnecting M (q ⁻¹' A) (q ⁻¹' C) hK' n)
      (forgetPair M (q ⁻¹' C) (q ⁻¹' K) (preimage_mono hAK) (n + 1))
      (subsetRestrict (q ⁻¹' A) M (n + 1)
        (inter_subset_left : q ⁻¹' C ∩ q ⁻¹' K ⊆ q ⁻¹' C)).hom
      (overMap M hq A (C ∩ K) n) (overMap M hq K C (n + 1)) (overMap M hq A C (n + 1))
      (overMap M hq A (C ∩ K) (n + 1)) (LinearMap.ext s₂)
      (LinearMap.ext fun x => (s₃ x).symm) (LinearMap.ext fun x => (s₄ x).symm)
      (exact_forgetPair hA hK hAK (n + 1))
      (exact_interConnecting_forgetPair hA' hK' (preimage_mono hAK) n)
      (exact_forgetPair hA' hK' (preimage_mono hAK) (n + 1))
      (h₂ n (by omega)).2 (h₁ (n + 1) le_rfl).2 (h₂ (n + 1) le_rfl).1

end Pairs

section Theorem

variable [T2Space Y] [ParacompactSpace Y] [T2Space B] [ParacompactSpace B] (hcl : IsClosedMap q)
  (hK : IsClosed K)

include hcl hK

section Subset

variable {C : Set B} (hC : IsClosed C) (H : ∀ b ∈ C, IsBijectiveOver M hq ∅ N {b})

include hC H

/-- **The theorem of Vietoris and Begle over a closed set.** Let `q : Y → B` be a closed map of
paracompact Hausdorff spaces, `C, K ⊆ B` closed, and suppose that `q` induces bijections
`Ȟⁿ({b}; M) → Ȟⁿ(q⁻¹(b); M)` for `n < N` and `b ∈ C`. Then it induces bijections
`Ȟⁿ(C, K ∩ C; M) → Ȟⁿ(q⁻¹(C), q⁻¹(K ∩ C); M)` for `n < N`. -/
theorem isBijectiveOver_of_fibres : IsBijectiveOver M hq K N C := fun n hn =>
  bijective_overMap_of_empty hq hK rfl n
    (fun _ hk => bijective_overMap_empty_of_fibres hq hC hcl rfl H (hk.trans_lt hn))
    fun _ hk => bijective_overMap_empty_of_fibres hq (hC.inter hK) hcl rfl
      (fun b hb => H b hb.1) (hk.trans_lt hn)

/-- **The theorem of Vietoris and Begle over a closed set, in the degree** `N`: in the situation of
`Cech.isBijectiveOver_of_fibres` with `N ≥ 1` the map
`Ȟⁿ(C, K ∩ C; M) → Ȟⁿ(q⁻¹(C), q⁻¹(K ∩ C); M)` is injective for `n ≤ N`. -/
theorem injective_overMap_of_fibres (hN : 0 < N) (hn : n ≤ N) :
    Function.Injective (overMap M hq K C n) := by
  cases n with
  | zero => exact (isBijectiveOver_of_fibres hq hcl hK hC H 0 hN).1
  | succ n =>
    exact injective_overMap_succ hq hK rfl n
      (bijective_overMap_empty_of_fibres hq hC hcl rfl H (by omega)).2
      (bijective_overMap_empty_of_fibres hq (hC.inter hK) hcl rfl (fun b hb => H b hb.1)
        (by omega)).1
      (injective_overMap_empty_of_fibres hq hC hcl rfl H hN hn)

end Subset

omit [T2Space Y] [ParacompactSpace Y] [T2Space B] [ParacompactSpace B] hcl hK in
/-- The map of `q : Y → B` in terms of the map over the subset `B` of `B`. -/
theorem cohomologyMap_eq_overMap_univ (x : cohomology PUnit.{1} B K M n) :
    (cohomologyMap .rel M n hq (punit_equivariant q) (subset_rfl : q ⁻¹' K ⊆ _)).hom x =
      (cohomologyMap .rel M n (Homeomorph.Set.univ Y).symm.continuous (punit_equivariant _)
        (subset_rfl : (Homeomorph.Set.univ Y).symm ⁻¹' (Subtype.val ⁻¹' (q ⁻¹' K)) ⊆ _)).hom
        (overMap M hq K univ n ((cohomologyMap .rel M n (Homeomorph.Set.univ B).continuous
          (punit_equivariant _) (subset_rfl : Homeomorph.Set.univ B ⁻¹' K ⊆ _)).hom x)) := by
  refine Eq.trans ?_ (congrArg _ (cohomologyMap_apply_comp hq.restrictPreimage
    (Homeomorph.Set.univ B).continuous (hq.comp continuous_subtype_val) (fun _ => rfl) _ _
    (fun _ h => h) x).symm)
  exact (cohomologyMap_apply_comp (Homeomorph.Set.univ Y).symm.continuous
    (hq.comp continuous_subtype_val) hq (fun _ => rfl) _ _ _ x).symm

variable (H : ∀ b, IsBijectiveOver M hq ∅ N {b})

include H

/-- **The theorem of Vietoris and Begle.** Let `q : Y → B` be a closed continuous map of paracompact
Hausdorff spaces and `K ⊆ B` closed. If the maps `q⁻¹(b) → {b}` induce bijections
`Ȟⁿ({b}; M) → Ȟⁿ(q⁻¹(b); M)` for `n < N` and all `b ∈ B`, then `q` induces bijections
`Ȟⁿ(B, K; M) → Ȟⁿ(Y, q⁻¹(K); M)` for `n < N`. -/
theorem vietorisBegle_bijective (hn : n < N) :
    Function.Bijective (cohomologyMap .rel M n hq (punit_equivariant q)
      (subset_rfl : q ⁻¹' K ⊆ _)).hom := by
  refine (congrArg Function.Bijective (funext (cohomologyMap_eq_overMap_univ hq))).mpr ?_
  exact (bijective_cohomologyMap_homeomorph M n _ rfl).comp
    ((isBijectiveOver_of_fibres hq hcl hK isClosed_univ (fun b _ => H b) n hn).comp
      (bijective_cohomologyMap_homeomorph M n _ rfl))

/-- **The theorem of Vietoris and Begle, injectivity.** In the situation of
`Cech.vietorisBegle_bijective` with `N ≥ 1` the map `Ȟⁿ(B, K; M) → Ȟⁿ(Y, q⁻¹(K); M)` is injective
for `n ≤ N`. -/
theorem vietorisBegle_injective (hN : 0 < N) (hn : n ≤ N) :
    Function.Injective (cohomologyMap .rel M n hq (punit_equivariant q)
      (subset_rfl : q ⁻¹' K ⊆ _)).hom := by
  refine (congrArg Function.Injective (funext (cohomologyMap_eq_overMap_univ hq))).mpr ?_
  exact (bijective_cohomologyMap_homeomorph M n _ rfl).1.comp
    ((injective_overMap_of_fibres hq hcl hK isClosed_univ (fun b _ => H b) hN hn).comp
      (bijective_cohomologyMap_homeomorph M n _ rfl).1)

end Theorem

section Acyclic

/-- **The condition on the fibre** over `b` in the theorem of Vietoris and Begle: the map
`Ȟⁿ({b}; M) → Ȟⁿ(q⁻¹(b); M)` is bijective for `n < N` if and only if the map of `q⁻¹(b)` to a point
induces isomorphisms `Ȟⁿ(pt; M) → Ȟⁿ(q⁻¹(b); M)` for `n < N`. -/
theorem isBijectiveOver_singleton_iff {b : B} : IsBijectiveOver M hq ∅ N {b} ↔
    ∀ n < N, IsIso (pointCohomologyMap ↥(q ⁻¹' {b}) M n) := by
  refine forall₂_congr fun n _ => ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  have h := bijective_cohomologyMap_homeomorph M n
    (Homeomorph.homeomorphOfUnique ↥({b} : Set B) PUnit.{u + 1})
    (A := Subtype.val ⁻¹' ∅) (B := ∅) rfl
  refine (Function.Bijective.of_comp_iff _ h).symm.trans
    (iff_of_eq (congrArg Function.Bijective (funext fun x => ?_)))
  exact cohomologyMap_apply_comp hq.restrictPreimage
    (Homeomorph.homeomorphOfUnique ↥({b} : Set B) PUnit.{u + 1}).continuous continuous_const
    (fun _ => rfl) _ _ _ x

variable [T2Space Y] [ParacompactSpace Y] [T2Space B] [ParacompactSpace B]

/-- **The theorem of Vietoris and Begle for acyclic fibres.** Let `q : Y → B` be a closed continuous
map of paracompact Hausdorff spaces and `K ⊆ B` closed. If for every `b ∈ B` the map of the fibre
`q⁻¹(b)` to a point induces isomorphisms `Ȟⁿ(pt; M) → Ȟⁿ(q⁻¹(b); M)` for `n < N`, then
`Ȟⁿ(B, K; M) → Ȟⁿ(Y, q⁻¹(K); M)` is bijective for `n < N`, and injective for `n = N` if `N ≥ 1`. -/
theorem vietorisBegle_of_acyclic (hcl : IsClosedMap q) (hK : IsClosed K)
    (H : ∀ b, ∀ n < N, IsIso (pointCohomologyMap ↥(q ⁻¹' {b}) M n)) :
    (∀ n < N, Function.Bijective (cohomologyMap .rel M n hq (punit_equivariant q)
      (subset_rfl : q ⁻¹' K ⊆ _)).hom) ∧
    (0 < N → Function.Injective (cohomologyMap .rel M N hq (punit_equivariant q)
      (subset_rfl : q ⁻¹' K ⊆ _)).hom) :=
  have H' := fun b => (isBijectiveOver_singleton_iff hq).2 (H b)
  ⟨fun _ hn => vietorisBegle_bijective hq hcl hK H' hn,
    fun hN => vietorisBegle_injective hq hcl hK H' hN le_rfl⟩

end Acyclic

end TopComb.Cech
