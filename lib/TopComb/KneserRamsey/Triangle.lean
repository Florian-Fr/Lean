module

public import TopComb.KneserRamsey.Basic

/-!
# Monochromatic triangles with empty triple intersection

Theorem 5 of arXiv:2510.25734 concerns the complete graph on the `k`-sets. The auxiliary
families in Section 2 consist of sets with a common core and disjoint petals. In the absence
of the desired triangle, a monochromatic triangle in one family forces the color of an edge
in another whenever all mixed triples have empty intersection.
-/

@[expose] public section

open Finset

namespace TopComb.KneserRamsey

variable {n k m : ℕ}

/-- From a fixed vertex at least three of the other five vertices have the same edge color.
Either two of these three complete a triangle or they form a triangle in the other color. -/
private theorem triangle_on_six (c : Fin 6 → Fin 6 → Bool) :
    ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ c i j = c i l ∧ c i j = c j l := by
  let s := (univ : Finset (Fin 6)).erase 0
  obtain ⟨z, _, hz⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := c 0) (s := s) (t := univ) (n := 2) (fun _ _ => mem_univ _) (by simp [s])
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin 3) (β := ↥(s.filter fun i => c 0 i = z))
    (by rw [Fintype.card_fin, Fintype.card_coe]; exact hz)
  let v := e.trans (Function.Embedding.subtype _)
  have hv (i : Fin 3) : v i ≠ 0 ∧ c 0 (v i) = z := by
    obtain ⟨hi, hc⟩ := mem_filter.mp (e i).property
    exact ⟨(mem_erase.mp hi).1, hc⟩
  by_cases h : ∃ i j, i ≠ j ∧ c (v i) (v j) = z
  · obtain ⟨i, j, hij, he⟩ := h
    exact ⟨0, v i, v j, (hv i).1.symm, (hv j).1.symm, v.injective.ne hij,
      (hv i).2.trans (hv j).2.symm, (hv i).2.trans he.symm⟩
  · have he (i j : Fin 3) (hij : i ≠ j) : c (v i) (v j) = !z :=
      Bool.eq_not_of_ne fun hc => h ⟨i, j, hij, hc⟩
    exact ⟨v 0, v 1, v 2, v.injective.ne (by decide), v.injective.ne (by decide),
      v.injective.ne (by decide), (he _ _ (by decide)).trans (he _ _ (by decide)).symm,
      (he _ _ (by decide)).trans (he _ _ (by decide)).symm⟩

/-- A family of distinct `k`-sets within `B` whose pairwise intersections equal `U`. -/
private structure Flower (V : Fin m → Finset (Fin n)) (k : ℕ)
    (U B : Finset (Fin n)) : Prop where
  inj : Function.Injective V
  size : ∀ i, #(V i) = k
  inside : ∀ i, V i ⊆ B
  core : ∀ i, U ⊆ V i
  shared : ∀ i j, i ≠ j → V i ∩ V j ⊆ U

private theorem exists_flower {U Z : Finset (Fin n)} {r : ℕ}
    (hd : Disjoint U Z) (hr : 0 < r) (hz : m * r ≤ #Z) (hk : #U + r = k) :
    ∃ V : Fin m → Finset (Fin n), Flower V k U (U ∪ Z) := by
  obtain ⟨A, hA, ha⟩ := exists_blocks hz
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin #Z) (β := ↥Z)
    (by simp)
  let e := f.trans (Function.Embedding.subtype _)
  let P (i) := (A i).map e
  have hp (i) : #(P i) = r := (card_map _).trans (hA i)
  have hsub (i) : P i ⊆ Z := by
    intro a h
    obtain ⟨b, _, rfl⟩ := mem_map.mp h
    exact (f b).property
  have hdis (i j) (h : i ≠ j) : Disjoint (P i) (P j) := (disjoint_map e).mpr (ha i j h)
  have hcap (i j) (h : i ≠ j) : (U ∪ P i) ∩ (U ∪ P j) ⊆ U := by
    intro x hx
    obtain ⟨hx, hy⟩ := mem_inter.mp hx
    rcases mem_union.mp hx with hx | hx
    · exact hx
    exact (mem_union.mp hy).resolve_right (disjoint_left.mp (hdis i j h) hx)
  refine ⟨fun i => U ∪ P i, ?_, ?_, ?_, ?_, hcap⟩
  · intro i j he
    change U ∪ P i = U ∪ P j at he
    by_contra h
    obtain ⟨x, hx⟩ := card_pos.mp (hr.trans_eq (hp i).symm)
    have hu : x ∈ U ∪ P i := mem_union_right _ hx
    exact disjoint_left.mp hd (hcap i j h (mem_inter.mpr ⟨hu, he ▸ hu⟩)) (hsub i hx)
  · intro i
    rw [card_union_of_disjoint (hd.mono_right (hsub i)), hp, hk]
  · exact fun i => union_subset_union (Subset.refl _) (hsub i)
  · exact fun _ => subset_union_left

private def Avoids (c : Finset (Fin n) → Finset (Fin n) → Bool) (k : ℕ) : Prop :=
  ∀ X Y Z, #X = k → #Y = k → #Z = k → X ≠ Y → X ≠ Z → Y ≠ Z →
    Disjoint (X ∩ Y) Z → c X Y = c X Z → c X Y = c Y Z → False

variable {c : Finset (Fin n) → Finset (Fin n) → Bool} {U B X Y : Finset (Fin n)}
  {V : Fin m → Finset (Fin n)}

private theorem Flower.ne (hv : Flower V k U B) (hu : U.Nonempty) (hx : Disjoint X U)
    (i : Fin m) : X ≠ V i := by
  obtain ⟨a, ha⟩ := hu
  rintro rfl
  exact disjoint_left.mp hx (hv.core i ha) ha

/-- An edge of the opposite color to the triangle would force two of its three vertices
to form a monochromatic triangle with one of the endpoints. -/
private theorem Flower.force (hv : Flower V k U B) (hu : U.Nonempty) (h : Avoids c k)
    (hx : #X = k) (hy : #Y = k) (hne : X ≠ Y) (hxu : Disjoint X U) (hyu : Disjoint Y U)
    (hb : Disjoint (X ∩ Y) B)
    {i j l : Fin m} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (h₁ : c (V i) (V j) = c (V i) (V l)) (h₂ : c (V i) (V j) = c (V j) (V l)) :
    c X Y = c (V i) (V j) := by
  let d := c (V i) (V j)
  by_contra he
  have cross (a : Fin m) (ha : c X (V a) ≠ d) : c Y (V a) = d := by
    by_contra hna
    exact h X Y (V a) hx hy (hv.size a) hne (hv.ne hu hxu a) (hv.ne hu hyu a)
      (hb.mono_right (hv.inside a)) ((Bool.eq_not_of_ne he).trans (Bool.eq_not_of_ne ha).symm)
      ((Bool.eq_not_of_ne he).trans (Bool.eq_not_of_ne hna).symm)
  have mixed {Z : Finset (Fin n)} (hz : Disjoint Z U)
      {a b : Fin m} (hab : a ≠ b) : Disjoint (Z ∩ V a) (V b) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact disjoint_left.mp hz (mem_inter.mp hx).1
      (hv.shared a b hab (mem_inter.mpr ⟨(mem_inter.mp hx).2, hy⟩))
  have diff (a b : Fin m) (hab : a ≠ b) (hc : d = c (V a) (V b)) :
      c X (V a) ≠ c X (V b) := by
    intro heq
    by_cases ha : c X (V a) = d
    · exact h X (V a) (V b) hx (hv.size a) (hv.size b) (hv.ne hu hxu a)
        (hv.ne hu hxu b) (hv.inj.ne hab) (mixed hxu hab) heq (ha.trans hc)
    · have hb' := cross b (heq ▸ ha)
      exact h Y (V a) (V b) hy (hv.size a) (hv.size b) (hv.ne hu hyu a)
        (hv.ne hu hyu b) (hv.inj.ne hab) (mixed hyu hab)
        ((cross a ha).trans hb'.symm) ((cross a ha).trans hc)
  exact diff i j hij rfl ((Bool.eq_not_of_ne (diff i l hil h₁)).trans
    (Bool.eq_not_of_ne (diff j l hjl h₂)).symm)

/-- In a ground set `G` of size `3k/2`, all edges from a fixed `k`-set to the other
`k`-subsets of `G` have the same color if the required triangle is absent. -/
private theorem incident_edges {p : ℕ} (hp : 2 ≤ p) (hn : n = 14 * p)
    (h : Avoids c (6 * p)) {G : Finset (Fin n)} (hg : #G = 9 * p)
    (hx : X ⊆ G) (hs : #X = 6 * p) :
    ∃ d, ∀ Y ⊆ G, #Y = 6 * p → X ≠ Y → c X Y = d := by
  have hz : #(G \ X) = 3 * p := by rw [card_sdiff_of_subset hx, hg, hs]; omega
  have ht : #Gᶜ = 5 * p := by rw [card_compl, Fintype.card_fin, hg]; omega
  obtain ⟨W, hw, hc⟩ := exists_subset_card_eq (s := X) (n := 6 * p - 1) (by omega)
  have hW : W.Nonempty := card_pos.mp (by omega)
  have hT : Gᶜ.Nonempty := card_pos.mp (by omega)
  have hd : Disjoint X (Gᶜ ∪ (G \ X)) :=
    disjoint_union_right.mpr ⟨disjoint_compl_right.mono_left hx, disjoint_sdiff⟩
  have hd' : Disjoint Gᶜ (W ∪ (G \ X)) :=
    disjoint_compl_left.mono_right (union_subset (hw.trans hx) sdiff_subset)
  obtain ⟨F, hf⟩ := exists_flower (m := 3) (k := 6 * p)
    (show Disjoint Gᶜ (G \ X) from disjoint_compl_left.mono_right sdiff_subset)
    (show 0 < p by omega) (by omega) (by omega)
  obtain ⟨H, hh⟩ := exists_flower (m := 6) (k := 6 * p)
    (show Disjoint W (G \ X) from disjoint_sdiff.mono_left hw)
    (show 0 < 1 by decide) (by omega) (by omega)
  obtain ⟨i, j, l, hij, hil, hjl, h₁, h₂⟩ := triangle_on_six fun a b => c (H a) (H b)
  have hdF (a : Fin 3) : Disjoint (F a) W := hd.symm.mono (hf.inside a) hw
  have hmono (a b : Fin 3) (hab : a ≠ b) : c (F a) (F b) = c (H i) (H j) :=
    hh.force hW h (hf.size a) (hf.size b) (hf.inj.ne hab) (hdF a) (hdF b)
      (hd'.mono_left (hf.shared a b hab)) hij hil hjl h₁ h₂
  refine ⟨c (F 0) (F 1), ?_⟩
  intro Y hy hsy hne
  exact hf.force hT h hs hsy hne (disjoint_compl_right.mono_left hx)
    (disjoint_compl_right.mono_left hy) (hd.mono_left inter_subset_left)
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide)
    ((hmono _ _ (by decide)).trans (hmono _ _ (by decide)).symm)
    ((hmono _ _ (by decide)).trans (hmono _ _ (by decide)).symm)

/-- Theorem 5 of arXiv:2510.25734. Every two-coloring of the complete graph on the `k`-sets
of a `7k/3`-element ground set has a monochromatic triangle with empty triple intersection. -/
theorem exists_monochromatic_triangle_empty_inter {k : ℕ} (hk : 12 ≤ k) (hd : 6 ∣ k)
    (c : Finset (Fin (7 * k / 3)) → Finset (Fin (7 * k / 3)) → Bool)
    (hc : ∀ A B, c A B = c B A) :
    ∃ A B C, #A = k ∧ #B = k ∧ #C = k ∧ A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
      A ∩ B ∩ C = ∅ ∧ c A B = c A C ∧ c A B = c B C := by
  obtain ⟨p, rfl⟩ := hd
  let n := 7 * (6 * p) / 3
  have hp : 2 ≤ p := by omega
  have hn : n = 14 * p := by omega
  by_contra h
  have ha : Avoids c (6 * p) := fun X Y Z hx hy hz hxy hxz hyz he h₁ h₂ =>
    h ⟨X, Y, Z, hx, hy, hz, hxy, hxz, hyz, disjoint_iff_inter_eq_empty.mp he, h₁, h₂⟩
  obtain ⟨A, hA, hdis⟩ := exists_blocks (show 3 * (3 * p) ≤ n by omega)
  let G := univ.biUnion A
  have hg : #G = 9 * p := by
    rw [show G = univ.biUnion A from rfl, card_biUnion (fun i _ j _ h => hdis i j h)]
    simp only [hA, sum_const, card_fin, smul_eq_mul]
    omega
  have hsub (i) : A i ⊆ G := fun _ hx => mem_biUnion.mpr ⟨i, mem_univ _, hx⟩
  let S (i) := G \ A i
  have hs (i) : #(S i) = 6 * p := by
    rw [show S i = G \ A i from rfl, card_sdiff_of_subset (hsub i), hg, hA]
    omega
  have hne (i j) (hij : i ≠ j) : S i ≠ S j := by
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < #(A i) by rw [hA]; omega)
    have hmem : x ∈ S j :=
      mem_sdiff.mpr ⟨hsub i hx, disjoint_left.mp (hdis i j hij) hx⟩
    exact fun he => (mem_sdiff.mp (he.symm ▸ hmem : x ∈ S i)).2 hx
  have hempty : Disjoint (S 0 ∩ S 1) (S 2) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨h₀, h₁⟩ := mem_inter.mp hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp (mem_sdiff.mp hy).1
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
    · exact (mem_sdiff.mp h₀).2 hi
    · exact (mem_sdiff.mp h₁).2 hi
    · exact (mem_sdiff.mp hy).2 hi
  obtain ⟨d, hd⟩ := incident_edges hp hn ha hg sdiff_subset (hs 0)
  obtain ⟨e, he⟩ := incident_edges hp hn ha hg sdiff_subset (hs 1)
  exact ha (S 0) (S 1) (S 2) (hs 0) (hs 1) (hs 2) (hne _ _ (by decide))
    (hne _ _ (by decide)) (hne _ _ (by decide)) hempty
    ((hd _ sdiff_subset (hs 1) (hne _ _ (by decide))).trans
      (hd _ sdiff_subset (hs 2) (hne _ _ (by decide))).symm)
    ((hc _ _).trans ((he _ sdiff_subset (hs 0) (hne _ _ (by decide))).trans
      (he _ sdiff_subset (hs 2) (hne _ _ (by decide))).symm))

end TopComb.KneserRamsey
