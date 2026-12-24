module

public import TopComb.Mackey.OrdinaryTheory.CohomologyMaps
public import Mathlib.Topology.CompactOpen

/-!
# Relative homeomorphisms of pairs of `G`-spaces

The maps of pairs of `G`-spaces which induce isomorphisms in an equivariant homology or cohomology
theory contain the homotopy equivalences and the excisions, and they have the two-out-of-three
property (`TopComb.ExcisiveMaps`). These properties suffice for the invariance under relative
homeomorphisms: if `Q` is obtained from its closed subspace `B` by attaching `P` along a closed
subspace `A` which is a neighbourhood deformation retract, then the map `(P, A) → (Q, B)` belongs to
the class (`TopComb.ExcisiveMaps.of_relativeHomeo`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology

namespace TopComb

universe u w

variable {G : Type u} [Group G]

open GSpacePair

/-- **A class of maps of pairs of `G`-spaces** which contains the `G`-homotopy equivalences and the
excisions and has the two-out-of-three property. -/
structure ExcisiveMaps (𝓦 : ∀ ⦃P Q : GSpacePair G⦄, (P ⟶ Q) → Prop) : Prop where
  /-- Homotopy equivalences of pairs belong to the class. -/
  homotopy : ∀ {P Q : GSpacePair G} (f : P ⟶ Q) (h : Q ⟶ P), GHomotopic (f ≫ h) (𝟙 P) →
    GHomotopic (h ≫ f) (𝟙 Q) → 𝓦 f
  /-- Excisions belong to the class. -/
  excision : ∀ (P : GSpacePair G) (A : Set P.carrier) (hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A),
    closure A ⊆ interior P.sub → 𝓦 (P.exciseIncl A hA)
  /-- Cancellation on the left. -/
  comp_left : ∀ {P Q R : GSpacePair G} (f : P ⟶ Q) (h : Q ⟶ R), 𝓦 f → (𝓦 (f ≫ h) ↔ 𝓦 h)
  /-- Cancellation on the right. -/
  comp_right : ∀ {P Q R : GSpacePair G} (f : P ⟶ Q) (h : Q ⟶ R), 𝓦 h → (𝓦 (f ≫ h) ↔ 𝓦 f)

/-- The maps inducing isomorphisms in all degrees of a homology theory. -/
theorem EquivariantHomologyTheory.excisiveMaps (E : EquivariantHomologyTheory.{u, w} G) :
    ExcisiveMaps fun P Q (f : P ⟶ Q) => ∀ q, Function.Bijective (E.push q f) where
  homotopy f h H H' q := E.bijective_push_of_homotopy q f h H H'
  excision P A hA h q := E.excision q P A hA h
  comp_left {P Q R} f h hf := forall_congr' fun q => by
    have e : ⇑(E.push q (f ≫ h)) = E.push q h ∘ E.push q f := funext fun x => (E.push_push ..).symm
    rw [e, Function.Bijective.of_comp_iff _ (hf q)]
  comp_right {P Q R} f h hh := forall_congr' fun q => by
    have e : ⇑(E.push q (f ≫ h)) = E.push q h ∘ E.push q f := funext fun x => (E.push_push ..).symm
    rw [e, Function.Bijective.of_comp_iff' (hh q)]

/-- The maps inducing isomorphisms in all degrees of a cohomology theory. -/
theorem EquivariantCohomologyTheory.excisiveMaps (E : EquivariantCohomologyTheory.{u, w} G) :
    ExcisiveMaps fun P Q (f : P ⟶ Q) => ∀ q, Function.Bijective (E.pull q f) where
  homotopy f h H H' q := E.bijective_pull_of_homotopy q f h H H'
  excision P A hA h q := E.excision q P A hA h
  comp_left {P Q R} f h hf := forall_congr' fun q => by
    have e : ⇑(E.pull q (f ≫ h)) = E.pull q f ∘ E.pull q h := funext fun x => (E.pull_pull ..).symm
    rw [e, Function.Bijective.of_comp_iff' (hf q)]
  comp_right {P Q R} f h hh := forall_congr' fun q => by
    have e : ⇑(E.pull q (f ≫ h)) = E.pull q f ∘ E.pull q h := funext fun x => (E.pull_pull ..).symm
    rw [e, Function.Bijective.of_comp_iff _ (hh q)]

namespace ExcisiveMaps

variable {𝓦 : ∀ ⦃P Q : GSpacePair G⦄, (P ⟶ Q) → Prop} (h𝓦 : ExcisiveMaps 𝓦)

include h𝓦

theorem of_iso {P Q : GSpacePair G} (e : P ≅ Q) : 𝓦 e.hom :=
  h𝓦.homotopy e.hom e.inv (.of_eq e.hom_inv_id) (.of_eq e.inv_hom_id)

/-- A subspace can be replaced by a neighbourhood which deforms into it. -/
theorem toReplaceSub (P : GSpacePair G) (N : Set P.carrier) (hN : ∀ (g : G), ∀ x ∈ N, g • x ∈ N)
    (hPN : P.sub ⊆ N) (H : P.carrier × unitInterval → P.carrier) (hH : Continuous H)
    (h0 : ∀ x, H (x, 0) = x) (hG : ∀ (g : G) x t, H (g • x, t) = g • H (x, t))
    (hA : ∀ x ∈ P.sub, ∀ t, H (x, t) ∈ P.sub) (hHN : ∀ x ∈ N, ∀ t, H (x, t) ∈ N)
    (h1 : ∀ x ∈ N, H (x, 1) ∈ P.sub) : 𝓦 (P.toReplaceSub N hN hPN) := by
  let r : P.replaceSub N hN ⟶ P := ⟨⟨fun x : P.carrier => H (x, 1), by fun_prop⟩,
    fun g x => hG g x 1, fun {x} hx => h1 x hx⟩
  refine h𝓦.homotopy _ r (.symm ?_) (.symm ?_)
  · exact ⟨⟨⟨H, hH⟩, fun g x => hG g x.1 x.2, fun {x} hx => hA x.1 hx x.2⟩,
      hom_ext fun x => h0 x, hom_ext fun x => rfl⟩
  · exact ⟨⟨⟨H, hH⟩, fun g x => hG g x.1 x.2, fun {x} hx => hHN x.1 hx x.2⟩,
      hom_ext fun x => h0 x, hom_ext fun x => rfl⟩

/-- **Relative homeomorphisms.** Let `f : (P, A) → (Q, B)` be a map of pairs of `G`-spaces with
closed subspaces such that `Q` carries the quotient topology of `B ⊔ P` and `f` maps `P ∖ A`
bijectively onto `Q ∖ B`. If a neighbourhood `N` of `A` deforms into `A` relative to `A`, then `f`
belongs to every class of maps containing homotopy equivalences and excisions and having the
two-out-of-three property. -/
theorem of_relativeHomeo {P Q : GSpacePair G} (f : P ⟶ Q) (hP : IsClosed P.sub)
    (hQs : IsClosed Q.sub)
    (hQ : ∀ V : Set Q.carrier, IsClosed (V ∩ Q.sub) → IsClosed (f.toMap ⁻¹' V) → IsClosed V)
    (hsub : ∀ x, f.toMap x ∈ Q.sub → x ∈ P.sub)
    (hinj : ∀ x y, x ∉ P.sub → f.toMap x = f.toMap y → x = y)
    (hsurj : ∀ y, y ∉ Q.sub → ∃ x, f.toMap x = y)
    (H : P.carrier × unitInterval → P.carrier) (hH : Continuous H) (h0 : ∀ x, H (x, 0) = x)
    (hG : ∀ (g : G) x t, H (g • x, t) = g • H (x, t)) (hA : ∀ x ∈ P.sub, ∀ t, H (x, t) = x)
    (N : Set P.carrier) (hNo : IsOpen N) (hN : ∀ (g : G), ∀ x ∈ N, g • x ∈ N) (hPN : P.sub ⊆ N)
    (hHN : ∀ x ∈ N, ∀ t, H (x, t) ∈ N) (h1 : ∀ x ∈ N, H (x, 1) ∈ P.sub) : 𝓦 f := by
  classical
  have hsub' : ∀ x, f.toMap x ∈ Q.sub ↔ x ∈ P.sub := fun x => ⟨hsub x, f.mapsTo⟩
  -- the neighbourhood of `B`
  let N' : Set Q.carrier := Q.sub ∪ f.toMap '' N
  have hN' : ∀ (g : G), ∀ x ∈ N', g • x ∈ N' := by
    rintro g _ (hx | ⟨x, hx, rfl⟩)
    · exact .inl (Q.smul_mem g hx)
    · exact .inr ⟨g • x, hN g x hx, f.map_smul g x⟩
  have hfN : ∀ x, f.toMap x ∈ N' ↔ x ∈ N := by
    refine fun x => ⟨?_, fun hx => .inr ⟨x, hx, rfl⟩⟩
    rintro (hx | ⟨y, hy, hxy⟩)
    · exact hPN (hsub x hx)
    · by_cases hx : x ∈ P.sub
      · exact hPN hx
      · exact hinj x y hx hxy.symm ▸ hy
  have hN'o : IsOpen N' := by
    rw [← isClosed_compl_iff]
    refine hQ _ ?_ ?_
    · convert isClosed_empty
      exact eq_empty_of_forall_notMem fun x hx => hx.1 (.inl hx.2)
    · convert hNo.isClosed_compl
      ext x
      exact not_congr (hfN x)
  -- the deformation of `Q`
  let q : Q.sub ⊕ P.carrier → Q.carrier := Sum.elim Subtype.val f.toMap
  have hq : IsQuotientMap q := by
    refine isQuotientMap_iff_isClosed.2 ⟨fun y => ?_, fun V => ?_⟩
    · by_cases hy : y ∈ Q.sub
      · exact ⟨.inl ⟨y, hy⟩, rfl⟩
      · obtain ⟨x, hx⟩ := hsurj y hy
        exact ⟨.inr x, hx⟩
    · refine ⟨fun hV => hV.preimage (continuous_subtype_val.sumElim f.toMap.continuous),
        fun hV => hQ V ?_ (isClosed_sum_iff.1 hV).2⟩
      have h := (isClosed_sum_iff.1 hV).1
      obtain ⟨W, hW, hWV⟩ := isClosed_induced_iff.1 h
      convert hW.inter hQs using 1
      ext x
      constructor
      · rintro ⟨hx, hs⟩
        exact ⟨(Set.ext_iff.1 hWV ⟨x, hs⟩).2 hx, hs⟩
      · rintro ⟨hx, hs⟩
        exact ⟨(Set.ext_iff.1 hWV ⟨x, hs⟩).1 hx, hs⟩
  let H' : Q.carrier × unitInterval → Q.carrier := fun p =>
    if h : p.1 ∈ Q.sub then p.1 else f.toMap (H ((hsurj p.1 h).choose, p.2))
  have hH's : ∀ y ∈ Q.sub, ∀ t, H' (y, t) = y := fun y hy t => dite_eq_left hy
  have hH'f : ∀ x t, H' (f.toMap x, t) = f.toMap (H (x, t)) := by
    intro x t
    by_cases hx : x ∈ P.sub
    · rw [hH's _ (f.mapsTo hx), hA x hx]
    · have hx' : f.toMap x ∉ Q.sub := fun h => hx (hsub x h)
      exact (dite_eq_right hx').trans (congrArg (fun z => f.toMap (H (z, t)))
        (hinj x _ hx (hsurj _ hx').choose_spec.symm).symm)
  have hH' : Continuous H' := by
    refine hq.continuous_lift_prod_left ?_
    have e : (fun p : (Q.sub ⊕ P.carrier) × unitInterval => H' (q p.1, p.2)) =
        (Sum.elim (fun p : Q.sub × unitInterval => (p.1 : Q.carrier))
          fun p : P.carrier × unitInterval => f.toMap (H p)) ∘ Homeomorph.sumProdDistrib := by
      funext ⟨x, t⟩
      rcases x with x | x
      · exact hH's _ x.2 t
      · exact hH'f x t
    rw [e]
    exact ((continuous_subtype_val.comp continuous_fst).sumElim
      (f.toMap.continuous.comp hH)).comp (Homeomorph.continuous _)
  have hq' : ∀ y, y ∈ Q.sub ∨ ∃ x, f.toMap x = y := fun y =>
    (em (y ∈ Q.sub)).imp_right (hsurj y)
  have hW := h𝓦.toReplaceSub P N hN hPN H hH h0 hG (fun x hx t => by rwa [hA x hx]) hHN h1
  have hW' : 𝓦 (Q.toReplaceSub N' hN' subset_union_left) := by
    refine h𝓦.toReplaceSub Q N' hN' _ H' hH' (fun y => ?_) (fun g y t => ?_)
      (fun y hy t => by rwa [hH's y hy]) (fun y hy t => ?_) fun y hy => ?_
    · rcases hq' y with hy | ⟨x, rfl⟩
      · exact hH's y hy 0
      · rw [hH'f, h0]
    · rcases hq' y with hy | ⟨x, rfl⟩
      · rw [hH's y hy, hH's _ (Q.smul_mem g hy)]
      · rw [← f.map_smul, hH'f, hH'f, hG, f.map_smul]
    · rcases hy with hy | ⟨x, hx, rfl⟩
      · rw [hH's y hy]
        exact .inl hy
      · rw [hH'f]
        exact .inr ⟨_, hHN x hx t, rfl⟩
    · rcases hy with hy | ⟨x, hx, rfl⟩
      · rwa [hH's y hy]
      · rw [hH'f]
        exact f.mapsTo (h1 x hx)
  -- the map of the enlarged pairs, by excision
  let f' : P.replaceSub N hN ⟶ Q.replaceSub N' hN' :=
    ⟨f.toMap, f.map_smul, fun {x} hx => (hfN x).2 hx⟩
  refine (h𝓦.comp_right f _ hW').1 ((h𝓦.comp_left (P.toReplaceSub N hN hPN) f' hW).2 ?_)
  let P' := (P.replaceSub N hN).excise P.sub fun g _ hx => P.smul_mem g hx
  let Q' := (Q.replaceSub N' hN').excise Q.sub fun g _ hx => Q.smul_mem g hx
  let e : P' ⟶ Q' := ⟨⟨fun x => ⟨f.toMap x.1, fun h => x.2 (hsub _ h)⟩,
    (f.toMap.continuous.comp continuous_subtype_val).subtype_mk _⟩,
      fun g x => Subtype.ext (f.map_smul g x.1), fun {x} hx => (hfN x.1).2 hx⟩
  have he : Function.Bijective e.toMap := by
    refine ⟨fun x y h => Subtype.ext (hinj x.1 y.1 x.2 (congrArg Subtype.val h)), fun y => ?_⟩
    obtain ⟨x, hx⟩ := hsurj y.1 y.2
    exact ⟨⟨x, fun h => y.2 (hx ▸ f.mapsTo h)⟩, Subtype.ext hx⟩
  have hec : IsClosedMap e.toMap := by
    intro C hC
    obtain ⟨C', hC', rfl⟩ := isClosed_induced_iff.1 hC
    change Set P.carrier at C'
    have hV : IsClosed (f.toMap '' C' ∪ Q.sub) := by
      refine hQ _ ?_ ?_
      · rwa [union_inter_cancel_right]
      · refine (Set.ext fun x => ?_ : f.toMap ⁻¹' (f.toMap '' C' ∪ Q.sub) = C' ∪ P.sub) ▸
          IsClosed.union (X := P.carrier) hC' hP
        constructor
        · rintro (⟨y, hy, hyx⟩ | hx)
          · by_cases hx : x ∈ P.sub
            · exact .inr hx
            · exact .inl (hinj x y hx hyx.symm ▸ hy)
          · exact .inr (hsub x hx)
        · rintro (hx | hx)
          · exact .inl ⟨x, hx, rfl⟩
          · exact .inr (f.mapsTo hx)
    refine isClosed_induced_iff.2 ⟨_, hV, ?_⟩
    ext y
    constructor
    · rintro (⟨x, hx, hxy⟩ | hy)
      · exact ⟨⟨x, fun h => y.2 (hxy ▸ f.mapsTo h)⟩, hx, Subtype.ext hxy⟩
      · exact absurd hy y.2
    · rintro ⟨x, hx, rfl⟩
      exact .inl ⟨x.1, hx, rfl⟩
  let E : P'.carrier ≃ₜ Q'.carrier :=
    (Equiv.ofBijective _ he).toHomeomorphOfContinuousClosed e.toMap.continuous hec
  let e' : P' ≅ Q' :=
    { hom := e
      inv := ⟨⟨E.symm, E.symm.continuous⟩, fun g y => E.symm_apply_eq.2 (by
          refine Eq.trans ?_ (e.map_smul g (E.symm y)).symm
          exact congrArg (g • ·) (E.apply_symm_apply y).symm), fun {y} hy => by
        obtain ⟨x, rfl⟩ := E.surjective y
        change E.symm (E x) ∈ P'.sub
        rw [E.symm_apply_apply]
        exact (hfN x.1).1 hy⟩
      hom_inv_id := hom_ext E.symm_apply_apply
      inv_hom_id := hom_ext E.apply_symm_apply }
  have hP' := h𝓦.excision (P.replaceSub N hN) P.sub (fun g _ hx => P.smul_mem g hx)
    (hP.closure_eq.subset.trans (hPN.trans hNo.interior_eq.symm.subset))
  have hQ' := h𝓦.excision (Q.replaceSub N' hN') Q.sub (fun g _ hx => Q.smul_mem g hx)
    (hQs.closure_eq.subset.trans (subset_union_left.trans hN'o.interior_eq.symm.subset))
  exact (h𝓦.comp_left _ f' hP').1 ((h𝓦.comp_left e'.hom _ (h𝓦.of_iso e')).2 hQ')

end ExcisiveMaps

end TopComb
