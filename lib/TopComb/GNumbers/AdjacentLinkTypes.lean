module

public import TopComb.GNumbers.LinkTypes
public import TopComb.StellarMoves.FlagSpheres

/-!
# Adjacent vertices whose links have one affine stress of degree two

Let `Δ` be a homology sphere of dimension four whose missing faces have at most three vertices. If
the link of a vertex `v` has `g_2 = 1`, then it is the join of a cycle `C` and the boundary of a
triangle `T`. This module contains results on two adjacent vertices with this property.

* `TopComb.GNumbers.IsCycleJoinTriangle.faceCount_zero_le_eight`: a square in the cycle `C` whose
  diagonal spans certain faces is possible only if `Δ` has at most eight vertices.
* `TopComb.GNumbers.IsCycleJoinTriangle.exists_notMem_of_contractTo`: **if the contraction of the
  edge `{v, u}` leads to a missing face with four vertices, then this edge is contained in a missing
  face with three vertices.**

## References

* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
  TopComb.GTheorem TopComb.Pseudomanifold TopComb.TriangulatedSurfaces TopComb.StellarMoves

namespace TopComb.GNumbers

section Links

variable {ι : Type*} [DecidableEq ι] {Δ C D : PreAbstractSimplicialComplex ι} {T : Finset ι}
  {u v : ι}

/-- A missing face with three vertices that contains the edge `{v, u}` is given by a common
neighbour of `v` and `u`. -/
theorem exists_of_isMissingFace_of_pair_subset
    (hm : ∀ t, Leray.IsMissingFace (augFaces Δ) t → t.card ≤ 3) (huv : u ≠ v) (he : {v, u} ∈ Δ)
    {t : Finset ι} (ht : Leray.IsMissingFace (augFaces Δ) t) (hsub : {v, u} ⊆ t) :
    ∃ w, w ≠ v ∧ w ≠ u ∧ {v, w} ∈ Δ ∧ {u, w} ∈ Δ ∧ {v, u, w} ∉ Δ := by
  have htc := hm t ht
  obtain ⟨w, hwt, hw⟩ : ∃ w ∈ t, w ∉ ({v, u} : Finset ι) := by
    by_contra! h1
    exact ht.1 (.inr (by rwa [subset_antisymm h1 hsub]))
  simp only [mem_insert, mem_singleton, not_or] at hw
  have hc3 : ({v, u, w} : Finset ι).card = 3 :=
    card_eq_three.mpr ⟨v, u, w, huv.symm, Ne.symm hw.1, Ne.symm hw.2, rfl⟩
  have ht3 : {v, u, w} = t := eq_of_subset_of_card_le (insert_subset (hsub (by simp))
    (insert_subset (hsub (by simp)) (singleton_subset_iff.mpr hwt))) (by omega)
  subst ht3
  exact ⟨w, hw.1, hw.2, pair_mem_of_isMissingFace ht hc3 (by simp) (by simp),
    pair_mem_of_isMissingFace ht hc3 (by simp) (by simp), fun h => ht.1 (.inr h)⟩

/-- **Missing faces of contractions.** Let all missing faces of `Δ` have at most three vertices, and
let the complex that arises by the contraction of `v` to `u` have a missing face with more than
three vertices. This missing face contains `u`, and the set `G` of its other vertices is a face of
`Δ` that is in the link of neither `u` nor `v`, while each set `G \ {g}` with `g ∈ G` is in one of
these links. -/
theorem exists_of_isMissingFace_map_contractTo
    (hm : ∀ t, Leray.IsMissingFace (augFaces Δ) t → t.card ≤ 3) (hvu : v ≠ u) {F : Finset ι}
    (hF : Leray.IsMissingFace (augFaces (Δ.map (contractTo v u))) F) (hFc : 3 < F.card) :
    ∃ G ∈ Δ, 3 ≤ G.card ∧ u ∉ G ∧ v ∉ G ∧ insert u G ∉ Δ ∧ insert v G ∉ Δ ∧
      ∀ g ∈ G, insert u (G.erase g) ∈ Δ ∨ insert v (G.erase g) ∈ Δ := by
  have hvF : v ∉ F := fun h1 => by
    have h2 := (mem_augFaces_of_nonempty (singleton_nonempty v)).mp (hF.2 {v} (by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr h1, fun h2 => ?_⟩
      rw [← h2, card_singleton] at hFc
      omega))
    exact ((mem_map_contractTo hvu).mp h2).1 (mem_singleton_self v)
  have hF0 : F.Nonempty := card_pos.mp (by omega)
  have hF1 : F ∉ Δ ∧ (u ∈ F → insert v (F.erase u) ∉ Δ) := by
    have h1 := fun h1 => hF.1 (.inr ((mem_map_contractTo hvu).mpr h1))
    exact ⟨fun h2 => h1 ⟨hvF, .inl h2⟩, fun h2 h3 => h1 ⟨hvF, .inr ⟨h2, h3⟩⟩⟩
  have hF2 {s : Finset ι} (hs : s ⊂ F) (hne : s.Nonempty) :
      s ∈ Δ ∨ u ∈ s ∧ insert v (s.erase u) ∈ Δ :=
    ((mem_map_contractTo hvu).mp ((mem_augFaces_of_nonempty hne).mp (hF.2 s hs))).2
  have huF : u ∈ F := by
    by_contra huF
    refine hF1.1 (mem_of_forall_card_le hm hF0 fun t ht hne hc => ?_)
    have h1 : t ⊂ F := Finset.ssubset_iff_subset_ne.mpr ⟨ht, fun h1 => by
      rw [h1] at hc
      omega⟩
    exact (hF2 h1 hne).resolve_right fun h2 => huF (ht h2.1)
  obtain ⟨G, huG, rfl⟩ : ∃ G, u ∉ G ∧ insert u G = F :=
    ⟨F.erase u, notMem_erase _ _, insert_erase huF⟩
  rw [erase_insert huG] at hF1
  rw [card_insert_of_notMem huG] at hFc
  have hvG : v ∉ G := fun h1 => hvF (mem_insert_of_mem h1)
  have hG0 : G.Nonempty := card_pos.mp (by omega)
  have hGΔ : G ∈ Δ := (hF2 (ssubset_insert huG) hG0).resolve_right fun h1 => huG h1.1
  refine ⟨G, hGΔ, by omega, huG, hvG, hF1.1, hF1.2 (mem_insert_self _ _), fun g hg => ?_⟩
  have hgu : g ≠ u := fun h1 => huG (h1 ▸ hg)
  have h1 := hF2 (s := insert u (G.erase g)) (by
    rw [← erase_insert_of_ne hgu.symm]
    exact erase_ssubset (mem_insert_of_mem hg)) (insert_nonempty _ _)
  rw [erase_insert fun h2 => huG (mem_of_mem_erase h2)] at h1
  exact h1.imp_right And.right

variable {k : Type*} [Field k] [Finite ι]

/-- **A square in the link of a vertex.** Let `Δ` be a homology sphere of dimension four without
missing faces of dimension greater than two, and let the link of `v` be the join of the cycle `C`
and the boundary of the triangle `T`. If `C` has more than three vertices and contains the square
`a, x, b, y`, and if the sets `{a, b, x}`, `{a, b, y}` and `{a, b, w}` for `w ∈ T` are faces of `Δ`,
then `Δ` has at most eight vertices. -/
theorem IsCycleJoinTriangle.faceCount_zero_le_eight (hΔ : IsSphereInClass k 2 4 Δ)
    (h : IsCycleJoinTriangle (link Δ {v}) C T) (hC : 3 < C.faceCount 0) {a b x y : ι}
    (hab : a ≠ b) (hxy : x ≠ y) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (hx1 : {a, x} ∈ C) (hx2 : {b, x} ∈ C) (hy1 : {a, y} ∈ C) (hy2 : {b, y} ∈ C)
    (hx : {a, b, x} ∈ Δ) (hy : {a, b, y} ∈ Δ) (hw : ∀ w ∈ T, {a, b, w} ∈ Δ) :
    Δ.faceCount 0 ≤ 8 := by
  have hm := hΔ.card_le_of_isMissingFace
  have hvΔ := h.center_mem
  have hvT := h.center_notMem
  have hv1 {p q : ι} (hpq : {p, q} ∈ C) : {p} ∈ C ∧ {q} ∈ C :=
    ⟨(C.isRelLowerSet_faces hpq).2 (by simp) (by simp),
      (C.isRelLowerSet_faces hpq).2 (by simp) (by simp)⟩
  have hv2 {p : ι} (hp : {p} ∈ C) : p ≠ v ∧ p ∉ T :=
    ⟨(pair_mem_link_iff.mp (h.le hp)).1, (h.singleton_mem_iff.mp hp).2⟩
  obtain ⟨hav, haT⟩ := hv2 (hv1 hx1).1
  obtain ⟨hbv, hbT⟩ := hv2 (hv1 hx2).1
  obtain ⟨hxv, hxT⟩ := hv2 (hv1 hx1).2
  obtain ⟨hyv, hyT⟩ := hv2 (hv1 hy1).2
  have habC : {a, b} ∉ C := notMem_of_three_lt_faceCount h.isCycleComplex hC hax hbx.symm hab hx1
    (pair_comm b x ▸ hx2)
  have hT' : ({v, a, b} : Finset ι).card = 3 :=
    card_eq_three.mpr ⟨v, a, b, hav.symm, hbv.symm, hab, rfl⟩
  have hd : Disjoint T {v, a, b} := by simp [hvT, haT, hbT]
  have hTΔ' : ({v, a, b} : Finset ι) ∉ Δ := fun h1 => habC ((h.mem_of_disjoint
    (by simp [haT, hbT])).mpr ((mem_link_singleton (by simp)).mpr
      ⟨by simp [hav.symm, hbv.symm], h1⟩))
  -- The links of `x` and `y`.
  have key {x : ι} (hax : a ≠ x) (hbx : b ≠ x) (hxv : x ≠ v) (hxT : x ∉ T) (hx1 : {a, x} ∈ C)
      (hx2 : {b, x} ∈ C) (hx : {a, b, x} ∈ Δ) (s : Finset ι) (hs : s ⊆ T ∪ {v, a, b})
      (h1 : ¬ T ⊆ s) (h2 : ¬ {v, a, b} ⊆ s) : insert x s ∈ Δ := by
    refine mem_of_forall_card_le hm (insert_nonempty _ _) fun t ht hne hc => ?_
    by_cases habt : a ∈ t ∧ b ∈ t
    · have hvt : v ∉ t := fun h3 => h2 fun p hp => by
        have h4 : p ∈ t := by
          simp only [mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · exact h3
          · exact habt.1
          · exact habt.2
        refine (mem_insert.mp (ht h4)).resolve_left fun h5 => ?_
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact hxv h5.symm
        · exact hax h5
        · exact hbx h5
      have h3 : {a, b} ⊆ t := insert_subset habt.1 (singleton_subset_iff.mpr habt.2)
      by_cases h4 : t ⊆ {a, b}
      · exact (Δ.isRelLowerSet_faces hx).2 (h4.trans fun p hp => by
          simp only [mem_insert, mem_singleton] at hp ⊢; tauto) hne
      · obtain ⟨c, hct, hc'⟩ := not_subset.mp h4
        have h5 : t = {a, b, c} := by
          refine (eq_of_subset_of_card_le (insert_subset habt.1 (insert_subset habt.2
            (singleton_subset_iff.mpr hct))) ?_).symm
          simp only [mem_insert, mem_singleton, not_or] at hc'
          rw [card_eq_three.mpr ⟨a, b, c, hab, Ne.symm hc'.1, Ne.symm hc'.2, rfl⟩]
          exact hc
        rw [h5]
        have h6 := ht hct
        simp only [mem_insert, mem_singleton, not_or] at hc'
        rcases mem_insert.mp h6 with rfl | h6
        · exact hx
        · rcases mem_union.mp (hs h6) with h7 | h7
          · exact hw c h7
          · simp only [mem_insert, mem_singleton] at h7
            rcases h7 with rfl | h7 | h7
            · exact absurd hct hvt
            · exact absurd h7 hc'.1
            · exact absurd h7 hc'.2
    · have h3 : t.erase v ∈ augFaces (link Δ {v}) := by
        rw [h.mem_augFaces_iff]
        refine ⟨fun h3 => h1 fun p hp =>
          (mem_insert.mp (ht (mem_of_mem_erase (h3 hp)))).resolve_left fun h4 => hxT (h4 ▸ hp), ?_⟩
        have h4 {p : ι} (hp : p ∈ t.erase v \ T) : p ∈ t ∧ (p = x ∨ p = a ∨ p = b) := by
          rw [mem_sdiff, mem_erase] at hp
          refine ⟨hp.1.2, (mem_insert.mp (ht hp.1.2)).imp_right fun h5 => ?_⟩
          have h6 := (mem_union.mp (hs h5)).resolve_left hp.2
          simp only [mem_insert, mem_singleton] at h6
          exact h6.resolve_left hp.1.1
        by_cases hat : a ∈ t
        · refine augFaces_down _ (.inr hx1) _ fun p hp => ?_
          have h5 : p ≠ b := fun h6 => habt ⟨hat, h6 ▸ (h4 hp).1⟩
          have := (h4 hp).2
          simp only [mem_insert, mem_singleton]
          tauto
        · refine augFaces_down _ (.inr hx2) _ fun p hp => ?_
          have h5 : p ≠ a := fun h6 => hat (h6 ▸ (h4 hp).1)
          have := (h4 hp).2
          simp only [mem_insert, mem_singleton]
          tauto
      exact (Δ.isRelLowerSet_faces (insert_mem_of_mem_augFaces_link hvΔ h3)).2
        (insert_erase_subset v t) hne
  have hxΔ : {x} ∈ Δ := (Δ.isRelLowerSet_faces hx).2 (by simp) (by simp)
  have hW {s : Finset ι} (hs : s ∈ Δ) := subset_of_suspension
    (isNormalPseudomanifold_of_isGorensteinStar (by omega) hΔ.isGorensteinStar)
    h.card_eq hT' hd (h.notMem_of_card_le hm) hTΔ' (x := x) (y := y)
    (by simp [hxT, hxv, hax.symm, hbx.symm]) (by simp [hyT, hyv, hay.symm, hby.symm]) hxy
    (isNormalPseudomanifold_of_isGorensteinStar (by omega)
      (hΔ.link_vertex (d := 3) hxΔ).isGorensteinStar)
    (key hax hbx hxv hxT hx1 hx2 hx) (key hay hby hyv hyT hy1 hy2 hy) hs
  have h4 : Rigidity.vertices Δ ⊆ (insert x (insert y (T ∪ {v, a, b})) : Finset ι) := fun p hp =>
    hW (Rigidity.mem_vertices.1 hp) (mem_singleton_self p)
  have h5 := Set.ncard_le_ncard h4 (finite_toSet _)
  rw [Rigidity.ncard_vertices, Set.ncard_coe_finset] at h5
  have h6 := card_insert_le x (insert y (T ∪ {v, a, b}))
  have h7 := card_insert_le y (T ∪ {v, a, b})
  have h8 := card_union_le T {v, a, b}
  have := h.card_eq
  omega

section Pair

variable (hΔ : IsSphereInClass k 2 4 Δ) (h8 : 8 < Δ.faceCount 0)
  (hv : IsCycleJoinTriangle (link Δ {v}) C T) (hu : IsCycleJoinTriangle (link Δ {u}) D T)
  (huC : {u} ∈ C) (hC : 3 < C.faceCount 0)
include hΔ h8 hv hu huC hC

/-- If `C` and `D` have only common vertices `w` for which `{v, u, w}` is a face, then no face of
`Δ` with three vertices is a union of edges of the cycles `C` and `D` and does not contain `u` and
`v`. -/
theorem IsCycleJoinTriangle.false_of_card_eq_three
    (hno : ∀ w, w ≠ v → w ≠ u → {w} ∈ C → {w} ∈ D → {v, u, w} ∈ Δ) {G : Finset ι} (hGΔ : G ∈ Δ)
    (huG : u ∉ G) (hvG : v ∉ G) (hG3 : G.card = 3)
    (hGe' : ∀ g ∈ G, G.erase g ∈ C ∨ G.erase g ∈ D) : False := by
  have huv : u ≠ v := hv.ne_of_mem huC
  have huT := (hv.singleton_mem_iff.mp huC).2
  -- Common vertices of the two cycles are neighbours of `u` in `C`.
  have hcom {p : ι} (hpG : p ∈ G) (h1 : {p} ∈ C) (h2 : {p} ∈ D) : {u, p} ∈ C := by
    have hpv : p ≠ v := fun h3 => hvG (h3 ▸ hpG)
    have hpu : p ≠ u := fun h3 => huG (h3 ▸ hpG)
    have hpT := (hv.singleton_mem_iff.mp h1).2
    refine (hv.mem_of_disjoint (by simp [huT, hpT])).mpr ((mem_link_singleton (by simp)).mpr
      ⟨by simp [huv.symm, hpv.symm], hno p hpv hpu h1 h2⟩)
  have hne {p : ι} (hp : p ∈ G) : p ≠ u := fun h3 => huG (h3 ▸ hp)
  have hsub {A : PreAbstractSimplicialComplex ι} {p q : ι} (h1 : {p, q} ∈ A) : {p} ∈ A ∧ {q} ∈ A :=
    ⟨(A.isRelLowerSet_faces h1).2 (by simp) (by simp),
      (A.isRelLowerSet_faces h1).2 (by simp) (by simp)⟩
  have htri {x y z : ι} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :=
    notMem_of_three_lt_faceCount hv.isCycleComplex hC hxy hyz hxz
  -- Two edges in one of the cycles, and the third edge in the other.
  have key {x y z : ι} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (hG : G = {x, y, z})
      (h1 : {x, y} ∈ C) (h2 : {y, z} ∈ C) (h3 : {x, z} ∈ D) : False := by
    have hxG : x ∈ G := by simp [hG]
    have hyG : y ∈ G := by simp [hG]
    have hzG : z ∈ G := by simp [hG]
    have hx := hcom hxG (hsub h1).1 (hsub h3).1
    have hz := hcom hzG (hsub h2).2 (hsub h3).2
    refine absurd (hv.faceCount_zero_le_eight hΔ hC (a := x) (b := z) (x := u) (y := y) hxz
      (hne hyG).symm (hne hxG) hxy (hne hzG) hyz.symm (pair_comm u x ▸ hx) (pair_comm u z ▸ hz) h1
      (pair_comm y z ▸ h2) ?_ ?_ fun w hw => ?_) (by omega)
    · rw [show ({x, z, u} : Finset ι) = insert u {x, z} by ext; simp; tauto]
      exact ((mem_link_singleton (by simp)).mp (hu.le h3)).2
    · rw [show ({x, z, y} : Finset ι) = {x, y, z} by ext; simp; tauto, ← hG]
      exact hGΔ
    · have h4 := hu.union_mem h3 (singleton_subset_iff.mpr hw) fun h5 => by
        have := hu.card_eq
        rw [← h5, card_singleton] at this
        omega
      rw [show ({x, z, w} : Finset ι) = {x, z} ∪ {w} by ext; simp]
      exact (mem_link.mp h4).1
  have key2 {x y z : ι} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (hG : G = {x, y, z})
      (h1 : {x, y} ∈ D) (h2 : {y, z} ∈ D) (h3 : {x, z} ∈ C) : False := by
    have hxG : x ∈ G := by simp [hG]
    have hzG : z ∈ G := by simp [hG]
    have hx := hcom hxG (hsub h3).1 (hsub h1).1
    have hz := hcom hzG (hsub h3).2 (hsub h2).2
    exact htri (Ne.symm (hne hxG)) hxz (Ne.symm (hne hzG)) hx h3 hz
  obtain ⟨x, y, z, hxy, hxz, hyz, hG⟩ := card_eq_three.mp hG3
  have e1 : {x, y} ∈ C ∨ {x, y} ∈ D := by
    have := hGe' z (by simp [hG])
    rwa [show G.erase z = {x, y} by rw [hG]; ext; simp; grind] at this
  have e2 : {y, z} ∈ C ∨ {y, z} ∈ D := by
    have := hGe' x (by simp [hG])
    rwa [show G.erase x = {y, z} by rw [hG]; ext; simp; grind] at this
  have e3 : {x, z} ∈ C ∨ {x, z} ∈ D := by
    have := hGe' y (by simp [hG])
    rwa [show G.erase y = {x, z} by rw [hG]; ext; simp; grind] at this
  have hG' : G = {y, x, z} := hG.trans (insert_comm x y {z})
  have hG'' : G = {x, z, y} := hG.trans (congrArg (insert x) (pair_comm y z))
  have c1 := pair_comm x y
  have c2 := pair_comm y z
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3
  · exact htri hxy hyz hxz e1 e2 e3
  · exact key hxy hyz hxz hG e1 e2 e3
  · exact key hxy.symm hxz hyz hG' (c1 ▸ e1) e3 e2
  · exact key2 hyz hxz.symm hxy.symm (hG'.trans (congrArg (insert y) (pair_comm x z))) e2
      (pair_comm x z ▸ e3) (c1 ▸ e1)
  · exact key hxz hyz.symm hxy hG'' e3 (c2 ▸ e2) e1
  · exact key2 hxy.symm hxz hyz hG' (c1 ▸ e1) e3 e2
  · exact key2 hxy hyz hxz hG e1 e2 e3
  · -- All three edges are in `D`, so that `G` contains `v`.
    have h1 := eq_of_isCycleComplex_of_triangle hu.isCycleComplex hxy hyz hxz e1 e2 e3
      (hv.singleton_mem_symm hu huC)
    refine hvG ?_
    rw [hG]
    simpa using h1

/-- **Contractions of edges between vertices with links of the simplest type.** Let `Δ` be a
homology sphere of dimension four without missing faces of dimension greater than two that has more
than eight vertices. Let the links of `v` and `u` be the joins of the boundary of the triangle `T`
and cycles `C` and `D`, where `u` is a vertex of `C`, and let `C` have more than three vertices.
If the contraction of the edge `{v, u}`, in case it is contained in no missing face, has a missing
face with more than three vertices, then `{v, u}` is contained in a missing face `{v, u, w}` with a
common vertex `w` of `C` and `D`. -/
theorem IsCycleJoinTriangle.exists_notMem_of_contractTo
    (hcon : (∀ t, Leray.IsMissingFace (augFaces Δ) t → ¬ {v, u} ⊆ t) →
      ∃ F, Leray.IsMissingFace (augFaces (Δ.map (contractTo v u))) F ∧ 3 < F.card) :
    ∃ w, w ≠ v ∧ w ≠ u ∧ {w} ∈ C ∧ {w} ∈ D ∧ {v, u, w} ∉ Δ := by
  have hm := hΔ.card_le_of_isMissingFace
  have huv : u ≠ v := hv.ne_of_mem huC
  have hvuΔ : {v, u} ∈ Δ := (pair_mem_link_iff.mp (hv.le huC)).2
  by_contra! hno
  obtain ⟨F, hF, hFc⟩ := hcon fun t ht hsub => by
    obtain ⟨w, hwv, hwu, hvw, huw, hw⟩ := exists_of_isMissingFace_of_pair_subset hm huv hvuΔ ht hsub
    have hwT : w ∉ T := fun h1 => hw (by
      have h2 := hv.pair_mem h1 (hv.le huC)
      rw [pair_comm u w]
      exact ((mem_link_singleton (by simp)).mp h2).2)
    refine hw (hno w hwv hwu ?_ ?_)
    · exact hv.singleton_mem_iff.mpr ⟨pair_mem_link_iff.mpr ⟨hwv, hvw⟩, hwT⟩
    · exact hu.singleton_mem_iff.mpr ⟨pair_mem_link_iff.mpr ⟨hwu, huw⟩, hwT⟩
  obtain ⟨G, hGΔ, hGc, huG, hvG, hGu, hGv, hGe⟩ :=
    exists_of_isMissingFace_map_contractTo hm huv.symm hF hFc
  have hG0 : G.Nonempty := card_pos.mp (by omega)
  have hGT : ¬ T ⊆ G := fun h1 => hv.notMem_of_card_le hm
    ((Δ.isRelLowerSet_faces hGΔ).2 h1 (card_pos.mp (by rw [hv.card_eq]; omega)))
  have hGv := fun h1 => hGv (insert_mem_of_mem_augFaces_link hv.center_mem h1)
  have hGu := fun h1 => hGu (insert_mem_of_mem_augFaces_link hu.center_mem h1)
  rw [hv.mem_augFaces_iff, imp_false, not_and] at hGv
  rw [hu.mem_augFaces_iff, imp_false, not_and] at hGu
  have hne {g : ι} (hg : g ∈ G) : (G.erase g).Nonempty :=
    card_pos.mp (by rw [card_erase_of_mem hg]; omega)
  have hGe1 {g : ι} (hg : g ∈ G) :
      (G.erase g) \ T ∈ augFaces C ∨ (G.erase g) \ T ∈ augFaces D := by
    rcases hGe g hg with h1 | h1
    · exact .inr ((hu.mem_augFaces_iff _).mp (.inr ((mem_link_singleton (hne hg)).mpr
        ⟨fun h2 => huG (mem_of_mem_erase h2), h1⟩))).2
    · exact .inl ((hv.mem_augFaces_iff _).mp (.inr ((mem_link_singleton (hne hg)).mpr
        ⟨fun h2 => hvG (mem_of_mem_erase h2), h1⟩))).2
  have hdis : Disjoint G T := by
    refine disjoint_left.mpr fun g hg hgT => ?_
    have h1 : (G.erase g) \ T = G \ T := by
      ext p
      simp only [mem_sdiff, mem_erase]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun h3 => h.2 (h3 ▸ hgT), h.1⟩, h.2⟩⟩
    have h2 := hGe1 hg
    rw [h1] at h2
    exact h2.elim (hGv hGT) (hGu hGT)
  have hGe2 (g : ι) (hg : g ∈ G) : G.erase g ∈ C ∨ G.erase g ∈ D := by
    have h1 := hGe1 hg
    rwa [sdiff_eq_self_of_disjoint (hdis.mono_left (erase_subset _ _)),
      mem_augFaces_of_nonempty (hne hg), mem_augFaces_of_nonempty (hne hg)] at h1
  have hG3 : G.card = 3 := by
    obtain ⟨g, hg⟩ := hG0
    have h1 : (G.erase g).card ≤ 2 := (hGe2 g hg).elim
      (card_le_two_of_isCycleComplex hv.isCycleComplex)
      (card_le_two_of_isCycleComplex hu.isCycleComplex)
    rw [card_erase_of_mem hg] at h1
    omega
  exact hv.false_of_card_eq_three hΔ h8 hu huC hC hno hGΔ huG hvG hG3 hGe2

end Pair

end Links

end TopComb.GNumbers
