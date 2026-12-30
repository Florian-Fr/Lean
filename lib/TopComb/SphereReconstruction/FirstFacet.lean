module

public import TopComb.SphereReconstruction.Systems
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Stars through the first facet

Lemma 5.2 of arXiv:2401.04220, applied within a common star. In codimension two a shared
frame away from the first facet propagates up to its neighbors. The handshaking lemma rules
out just one common neighbor there. In all higher codimensions a pair of incident edges
already belongs to a proper substar.
-/

@[expose] public section

open Set TopComb.Polytopes

namespace TopComb.SphereReconstruction

variable {V : Type*} {G : SimpleGraph V} {𝒮 𝒯 : Set (Set V)} {r : V → ℕ}
  {S T R : Set V} {t v w : V}

theorem IsStarSystem.eq_of_frame (h : IsStarSystem G 𝒮) (hS : S ∈ 𝒮) (hT : T ∈ 𝒮)
    (hv : v ∈ S ∩ T) (he : G.neighborSet v ∩ S = G.neighborSet v ∩ T) : S = T :=
  (h.mono _ hS _ hT _ hv (he.trans_subset inter_subset_right)).antisymm
    (h.mono _ hT _ hS _ ⟨hv.2, hv.1⟩ (he.symm.trans_subset inter_subset_right))

theorem Shells.closed (h : Shells G 𝒮 r) (hS : S ∈ 𝒮) (hw : w ∈ S)
    (hmin : ∀ x ∈ S, r w ≤ r x) {C : Set V} (hwC : w ∈ C)
    (hc : ∀ x ∈ S ∩ C, G.neighborSet x ∩ S ⊆ C) : S ⊆ C := by
  intro x hx
  induction x using WellFounded.induction (measure r).wf with
  | _ x ih =>
    by_cases hxw : x = w
    · exact hxw.symm ▸ hwC
    obtain ⟨u, hu, hxu, hlt⟩ :=
      h.2 S hS x hx w hw ((hmin x hx).lt_of_ne (h.1.ne (Ne.symm hxw)))
    exact hc u ⟨hu, ih u hlt hu⟩ ⟨hxu.symm, hx⟩

variable [Finite V]

theorem Shells.mem_first (h : Shells G 𝒮 r) (hS : S ∈ 𝒮) (hw : w ∈ S)
    (hmin : ∀ x ∈ S, r w ≤ r x) {C : Set V} (hne : (S ∩ C).Nonempty)
    (hc : ∀ x ∈ S ∩ C, G.neighborSet x ∩ S ⊆ C) : w ∈ C := by
  obtain ⟨x, ⟨hx, hx'⟩, hmx⟩ := (S ∩ C).toFinite.exists_minimalFor r _ hne
  by_cases hxw : x = w
  · exact hxw ▸ hx'
  obtain ⟨u, hu, hxu, hlt⟩ :=
    h.2 S hS x hx w hw ((hmin x hx).lt_of_ne (h.1.ne (Ne.symm hxw)))
  exact (hlt.not_ge (hmx ⟨hu, hc x ⟨hx, hx'⟩ ⟨hxu, hu⟩⟩ hlt.le)).elim

theorem pair_subset_of_le_one (hs : Shells G 𝒮 r) (hS : S ∈ 𝒮)
    (hc : ∀ x ∈ S, (G.neighborSet x ∩ S).ncard ≤ 1) (ht : t ∈ S)
    (hmin : ∀ x ∈ S, r t ≤ r x) : S ⊆ insert t (G.neighborSet t) := by
  apply hs.closed hS ht hmin (mem_insert t _)
  rintro x ⟨hx, hx'⟩ y ⟨hxy, hy⟩
  rcases (mem_insert_iff.mp hx') with rfl | htx
  · exact .inr hxy
  have he : y = t := (ncard_le_one_iff (toFinite _)).mp (hc x hx) ⟨hxy, hy⟩
    ⟨(show G.Adj t x from htx).symm, ht⟩
  exact .inl he

private theorem same_two_of_nonadj (h : IsStarSystem G 𝒮) (hs : Shells G 𝒮 r)
    (hS : S ∈ regularPart G 𝒮 2) (hT : T ∈ regularPart G 𝒮 2) (ht : t ∈ S ∩ T)
    (hmin : ∀ x ∈ S, r t ≤ r x) (hv : v ∈ S ∩ T) (hne : v ≠ t)
    (hna : ¬G.Adj t v) : S = T := by
  have hi := h.inter S hS.1 T hT.1 ⟨t, ht⟩
  have hle : 2 ≤ (G.neighborSet t ∩ (S ∩ T)).ncard := by
    by_contra! hl
    have hc : ∀ x ∈ S ∩ T, (G.neighborSet x ∩ (S ∩ T)).ncard ≤ 1 :=
      fun x hx => by rw [h.regular _ hi x hx t ht]; omega
    exact ((pair_subset_of_le_one hs hi hc ht (fun x hx => hmin x hx.1)) hv).elim hne hna
  apply h.eq_of_frame hS.1 hT.1 ht
  have h₁ : G.neighborSet t ∩ (S ∩ T) = G.neighborSet t ∩ S :=
    eq_of_subset_of_ncard_le (inter_subset_inter_right _ inter_subset_left)
      (by rw [hS.2.2 _ ht.1]; exact hle)
  have h₂ : G.neighborSet t ∩ (S ∩ T) = G.neighborSet t ∩ T :=
    eq_of_subset_of_ncard_le (inter_subset_inter_right _ inter_subset_right)
      (by rw [hT.2.2 _ ht.2]; exact hle)
  exact h₁.symm.trans h₂

theorem odd_neighbor {C : Set V} (ht : t ∈ C)
    (hone : (G.neighborSet t ∩ C).ncard = 1) :
    ∃ x ∈ C, x ≠ t ∧ Odd (G.neighborSet x ∩ C).ncard := by
  classical
  let := Fintype.ofFinite C
  have he : ∀ x : C, (G.neighborSet x.val ∩ C).ncard = (G.induce C).degree x := by
    intro x
    rw [← SimpleGraph.ncard_neighborSet, ← ncard_image_of_injective _
      (Subtype.val_injective (p := (· ∈ C)))]
    congr 1
    ext w
    exact ⟨fun hw => ⟨⟨w, hw.2⟩, hw.1, rfl⟩, by rintro ⟨u, hu, rfl⟩; exact ⟨hu, u.2⟩⟩
  obtain ⟨x, hx, ho⟩ := (G.induce C).exists_ne_odd_degree_of_exists_odd_degree ⟨t, ht⟩
    (by rw [← he]; exact hone.symm ▸ odd_one)
  exact ⟨x, x.2, fun h => hx (Subtype.ext h), (he x).symm ▸ ho⟩

private theorem common_two (a : IsStarSystem G 𝒮) (b : IsStarSystem G 𝒯)
    (hs : Shells G 𝒮 r) (ht' : Shells G 𝒯 r) (hR : R ∈ 𝒯)
    (hmin : ∀ x ∈ R, r t ≤ r x)
    (hknown : ∀ U ∈ 𝒯, U ⊆ R → t ∉ U → U ∈ 𝒮)
    (hS : S ∈ regularPart G 𝒮 2) (hSR : S ⊆ R) (ht : t ∈ S) : S ∈ 𝒯 := by
  classical
  by_contra hnot
  have lift : ∀ x ∈ S, ∃ U ∈ regularPart G 𝒯 2, U ⊆ R ∧ t ∈ U ∧ x ∈ U ∧
      G.neighborSet x ∩ S = G.neighborSet x ∩ U := by
    intro x hx
    obtain ⟨U, hU, hxu, he⟩ := b.frame x (G.neighborSet x ∩ S) inter_subset_left
    have huR := b.mono U hU R hR x ⟨hxu, hSR hx⟩
      (he.trans_subset (inter_subset_right.trans hSR))
    refine ⟨U, ⟨hU, ⟨x, hxu⟩, fun y hy => ?_⟩, huR, ?_, hxu, he.symm⟩
    · rw [b.regular _ hU y hy x hxu, he, hS.2.2 x hx]
    · by_contra hn
      exact hnot ((a.eq_of_frame hS.1 (hknown U hU huR hn) ⟨hx, hxu⟩ he.symm).symm ▸ hU)
  obtain ⟨T, hT, hTR, htT, -, heT⟩ := lift t ht
  have hex : ∃ v ∈ S, v ∉ T := by
    by_contra! hsub
    change S ⊆ T at hsub
    have hST : S = T := by
      refine hsub.antisymm (ht'.closed hT.1 htT (fun x hx => hmin x (hTR hx)) ht ?_)
      rintro x ⟨hx, hx'⟩
      have he' := eq_of_subset_of_ncard_le (inter_subset_inter_right (G.neighborSet x) hsub)
        (by rw [hS.2.2 x hx', hT.2.2 x hx])
      exact he'.symm.trans_subset inter_subset_right
    exact hnot (hST.symm ▸ hT.1)
  obtain ⟨v, hv, hnv⟩ := hex
  have hna : ¬G.Adj t v := fun hadj => hnv ((Set.ext_iff.mp heT v).mp ⟨hadj, hv⟩).2
  obtain ⟨U, hU, huR, htU, hvU, -⟩ := lift v hv
  have hfull : ∀ x ∈ S ∩ U, x ≠ t → ¬G.Adj t x → G.neighborSet x ∩ S ⊆ U := by
    intro x hx hxt hax
    obtain ⟨P, hP, hpR, htP, hxP, heP⟩ := lift x hx.1
    have hPU := same_two_of_nonadj b ht' hP hU ⟨htP, htU⟩
      (fun y hy => hmin y (hpR hy)) ⟨hxP, hx.2⟩ hxt hax
    exact hPU ▸ heP.trans_subset inter_subset_right
  let C := {x ∈ S ∩ U | x ≠ t ∧ ¬G.Adj t x}
  obtain ⟨x, ⟨⟨hx, hxu⟩, hxt, hax⟩, hm⟩ := C.toFinite.exists_minimalFor r _
    ⟨v, ⟨hv, hvU⟩, fun he => hnv (he.symm ▸ htT), hna⟩
  obtain ⟨y, hy, hxy, hlt⟩ :=
    hs.2 _ hS.1 x hx t ht ((hmin x (hSR hx)).lt_of_ne (hs.1.ne hxt.symm))
  have hyu := hfull x ⟨hx, hxu⟩ hxt hax ⟨hxy, hy⟩
  have hyt : G.Adj t y := by
    by_contra hn
    exact hlt.not_ge (hm ⟨⟨hy, hyu⟩, fun he => hax (he ▸ hxy.symm), hn⟩ hlt.le)
  have hsingle : G.neighborSet t ∩ (S ∩ U) = {y} := by
    refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hyt, hy, hyu⟩)
    intro z hz
    by_contra hn
    have hn' : z ≠ y := hn
    have hz' : G.neighborSet t ∩ S = {z, y} :=
      by
        symm
        refine eq_of_subset_of_ncard_le ?_ (by rw [hS.2.2 _ ht, ncard_pair hn'])
        exact insert_subset ⟨hz.1, hz.2.1⟩ (singleton_subset_iff.mpr ⟨hyt, hy⟩)
    have hu' : G.neighborSet t ∩ U = {z, y} :=
      by
        symm
        refine eq_of_subset_of_ncard_le ?_ (by rw [hU.2.2 _ htU, ncard_pair hn'])
        exact insert_subset ⟨hz.1, hz.2.2⟩ (singleton_subset_iff.mpr ⟨hyt, hyu⟩)
    exact hnv (b.eq_of_frame hU.1 hT.1 ⟨htU, htT⟩ (hu'.trans (hz'.symm.trans heT)) ▸ hvU)
  obtain ⟨z, hz, hzt, hodd⟩ := odd_neighbor (G := G) (C := S ∩ U)
    (t := t) ⟨ht, htU⟩ (hsingle ▸ ncard_singleton y)
  have htwo : (G.neighborSet z ∩ (S ∩ U)).ncard = 2 := by
    by_cases haz : G.Adj t z
    · obtain rfl : z = y := mem_singleton_iff.mp ((Set.ext_iff.mp hsingle z).mp ⟨haz, hz⟩)
      apply le_antisymm
      · exact (ncard_le_ncard (inter_subset_inter_right _ inter_subset_left)).trans
          (hS.2.2 _ hy).le
      rw [← ncard_pair hxt]
      exact ncard_le_ncard (insert_subset ⟨hxy.symm, hx, hxu⟩
        (singleton_subset_iff.mpr ⟨haz.symm, ht, htU⟩))
    · have hsub := hfull z hz hzt haz
      rw [← inter_assoc, inter_eq_self_of_subset_left hsub, hS.2.2 _ hz.1]
  rw [htwo] at hodd
  exact (by decide : ¬ Odd 2) hodd


/-- A star is determined by one frame if its two-dimensional faces in the dual system
are common to the two systems. -/
theorem IsStarSystem.of_common_two (a : IsStarSystem G 𝒮) (b : IsStarSystem G 𝒯)
    (hs : Shells G 𝒮 r) (ht' : Shells G 𝒯 r) (hS : S ∈ 𝒮)
    (ht : t ∈ S) (hmin : ∀ x ∈ S, r t ≤ r x)
    (hknown : ∀ U ∈ regularPart G 𝒮 2, U ⊆ S → U ∈ 𝒯) : S ∈ 𝒯 := by
  obtain ⟨T, hT, htT, he⟩ := b.frame t (G.neighborSet t ∩ S) inter_subset_left
  have hminT : ∀ x ∈ T, r t ≤ r x := by
    intro x hx
    by_contra! hn
    obtain ⟨u, hu, htu, hlt⟩ := ht'.2 T hT t htT x hx hn
    exact hlt.not_ge (hmin u ((Set.ext_iff.mp he u).mp ⟨htu, hu⟩).2)
  let C := {x ∈ T | G.neighborSet x ∩ S ⊆ T}
  have hC : S ⊆ C := by
    apply hs.closed hS ht hmin (show t ∈ C from ⟨htT, he.symm.trans_subset inter_subset_right⟩)
    rintro x ⟨hx, hxT, hx'⟩ y ⟨hxy, hy⟩
    have hyT := hx' ⟨hxy, hy⟩
    refine ⟨hyT, ?_⟩
    rintro z ⟨hyz, hz⟩
    by_cases hzx : z = x
    · exact hzx.symm ▸ hxT
    have hxz : ({z, x} : Set V) ⊆ G.neighborSet y :=
      insert_subset hyz (singleton_subset_iff.mpr (show G.Adj x y from hxy).symm)
    obtain ⟨U, hU, hyU, hframe⟩ := a.frame y _ hxz
    have hUS := a.mono U hU S hS y ⟨hyU, hy⟩
      (hframe.trans_subset (insert_subset hz (singleton_subset_iff.mpr hx)))
    have hreg : U ∈ regularPart G 𝒮 2 := by
      refine ⟨hU, ⟨y, hyU⟩, fun u hu => ?_⟩
      rw [a.regular U hU u hu y hyU, hframe, ncard_pair hzx]
    have hmem := hframe.symm.trans_subset inter_subset_right
    have hxU := hmem (show x ∈ ({z, x} : Set V) from .inr rfl)
    exact b.mono _ (hknown U hreg hUS) T hT x ⟨hxU, hxT⟩
      ((inter_subset_inter_right _ hUS).trans hx') (hmem (mem_insert z _))
  have hST : S ⊆ T := hC.trans (fun _ hx => hx.1)
  have hTS : T ⊆ S := by
    apply ht'.closed hT htT hminT ht
    rintro x ⟨hxT, hx⟩
    have hN : G.neighborSet x ∩ S = G.neighborSet x ∩ T := by
      refine eq_of_subset_of_ncard_le (inter_subset_inter_right _ hST) ?_
      rw [a.regular _ hS _ hx _ ht, b.regular _ hT _ hxT _ htT, he]
    exact hN.symm.trans_subset inter_subset_right
  exact hTS.antisymm hST ▸ hT

/-- Lemma 5.2 of arXiv:2401.04220 inside any common star. If the two systems agree on
substars missing its first facet, then they agree on the entire interval. -/
theorem IsStarSystem.through_first (a : IsStarSystem G 𝒮) (b : IsStarSystem G 𝒯)
    (hs : Shells G 𝒮 r) (ht' : Shells G 𝒯 r) (hR : R ∈ 𝒯)
    (hmin : ∀ x ∈ R, r t ≤ r x)
    (hknown : ∀ U, U ⊆ R → t ∉ U → (U ∈ 𝒮 ↔ U ∈ 𝒯))
    (hS : S ∈ 𝒮) (hSR : S ⊆ R) : S ∈ 𝒯 := by
  by_cases ht : t ∈ S
  · apply a.of_common_two b hs ht' hS ht (fun x hx => hmin x (hSR hx))
    intro U hU hUS
    by_cases htU : t ∈ U
    · exact common_two a b hs ht' hR hmin (fun _ _ hsub hn =>
        (hknown _ hsub hn).mpr ‹_›) hU (hUS.trans hSR) htU
    exact (hknown U (hUS.trans hSR) htU).mp hU.1
  exact (hknown S hSR ht).mp hS

end TopComb.SphereReconstruction
