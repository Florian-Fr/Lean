module

public import TopComb.Combinatorics.ParityChains
public import TopComb.Shelling.PolygonBoundaries

/-!
# Extendable shellability in dimension two

Let `K` be a finite complex of dimension two whose maximal cells are polygons. It is a *polygonal
disk* if each edge lies in at most two polygons, an edge of the rim lies in only one polygon, the
polygons are linked by common edges, and the numbers `v`, `e`, `f` of vertices, edges and polygons
satisfy `v + f = e + 1`.

* `TopComb.CellShelling.IsPolygonalDisk`: the definition.
* `TopComb.CellShelling.IsPolygonalDisk.isExtendablyShellable`: **every polygonal disk is extendably
  shellable** (G. M. Ziegler, *Lectures on Polytopes*, Example 8.4(1) and Definition 8.5).
* `TopComb.CellShelling.isExtendablyShellable_of_isPolygonalDisk_sdiff`: a complex that becomes a
  polygonal disk if any one of its polygons is removed is extendably shellable, and every partial
  shelling can be continued such that a given one of the remaining polygons is the last cell.

**Proof.** A set `u` of polygons that are linked by common edges satisfies `v + f ≤ e + 1`, with
equality if and only if the other polygons together with the outer region are linked
(`TopComb.ParityChains.ncard_add_ncard_le_iff`). For the polygons `u` of a partial shelling equality
holds. So there is a polygon `F` outside of `u` with an edge in `u` such that the remaining polygons
together with the outer region are linked
(`TopComb.CellShelling.IsLinked.exists_remove`). By the equality for `u` and for `u ∪ {F}`, the
intersection of `F` with the union of `u` has one vertex more than edges, and hence it is an arc.
-/

@[expose] public section

open Set

namespace TopComb.CellShelling

variable {Q : Type*} [PartialOrder Q] [OrderBot Q] [GradeOrder ℕ Q] {K 𝓤 : Set Q} {F G e v w : Q}
  {u : List Q}

/-- Two polygons with a common edge. -/
def ShareEdge (F G : Q) : Prop := ∃ e, grade ℕ e = 2 ∧ e ≤ F ∧ e ≤ G

omit [OrderBot Q] in
theorem ShareEdge.symm ⦃F G : Q⦄ : ShareEdge F G → ShareEdge G F := fun ⟨e, h1, h2, h3⟩ =>
  ⟨e, h1, h3, h2⟩

/-- **Polygonal disks.** -/
structure IsPolygonalDisk (K : Set Q) : Prop where
  /-- `K` is a complex. -/
  isLowerSet : IsLowerSet K
  /-- The maximal cells are polygons. -/
  isPolygon : ∀ F, Maximal (· ∈ K) F → IsPolygon F
  /-- An edge lies in at most two polygons. -/
  eq_or_eq : ∀ e F G H, grade ℕ e = 2 → Maximal (· ∈ K) F → Maximal (· ∈ K) G →
    Maximal (· ∈ K) H → F ≠ G → e ≤ F → e ≤ G → e ≤ H → H = F ∨ H = G
  /-- The polygons are linked by common edges. -/
  linked : IsLinked ShareEdge {F | Maximal (· ∈ K) F}
  /-- Some edge lies in only one polygon. -/
  exists_rim : ∃ e F, grade ℕ e = 2 ∧ Maximal (· ∈ K) F ∧ e ≤ F ∧
    ∀ G, Maximal (· ∈ K) G → e ≤ G → G = F
  /-- Euler's formula for a disk. -/
  euler : (rankPart K 1).ncard + {F | Maximal (· ∈ K) F}.ncard = (rankPart K 2).ncard + 1

/-! ### Connectedness of the graph of linked polygons -/

theorem IsPolygon.mem_of_mem (h : IsPolygon F) {S : Set Q}
    (hS : ∀ e ≤ F, grade ℕ e = 2 → ∀ v w, grade ℕ v = 1 → grade ℕ w = 1 → v ≤ e → w ≤ e →
      v ∈ S → w ∈ S) (hv : v ≤ F) (hv1 : grade ℕ v = 1) (hw : w ≤ F) (hw1 : grade ℕ w = 1)
    (hvS : v ∈ S) : w ∈ S := by
  obtain ⟨e, _, -, he⟩ := h.exists_edges v hv hv1
  obtain ⟨h1, h2, h3⟩ := (he e).2 (.inl rfl)
  obtain ⟨e', _, -, he'⟩ := h.exists_edges w hw hw1
  obtain ⟨h1', h2', h3'⟩ := (he' e').2 (.inl rfl)
  let T : Set Q := {e | e ∈ rankPart (Iic F) 2 ∧ ∃ x ∈ S, grade ℕ x = 1 ∧ x ≤ e}
  by_cases hT : e' ∈ T
  · obtain ⟨-, x, hx, hx1, hxe⟩ := hT
    exact hS e' h3' h1' x w hx1 hw1 hxe h2' hx
  · obtain ⟨a, ⟨ha, x, hx, hx1, hxa⟩, b, ⟨hb, hbT⟩, y, hy, hya, hyb⟩ := h.linked T
      (fun x hx => hx.1) ⟨e, ⟨h3, h1⟩, v, hvS, hv1, h2⟩ ⟨e', ⟨h3', h1'⟩, hT⟩
    exact (hbT ⟨hb, y, hS a ha.1 ha.2 x y hx1 hy hxa hya hx, hy, hyb⟩).elim

/-- The graph of linked polygons is connected. -/
theorem mem_of_isLinked (hp : ∀ F ∈ 𝓤, IsPolygon F) (hl : IsLinked ShareEdge 𝓤) {S : Set Q}
    (hS : ∀ F ∈ 𝓤, ∀ e ≤ F, grade ℕ e = 2 → ∀ v w, grade ℕ v = 1 → grade ℕ w = 1 → v ≤ e → w ≤ e →
      v ∈ S → w ∈ S) (hF : F ∈ 𝓤) (hG : G ∈ 𝓤) (hv : v ≤ F) (hv1 : grade ℕ v = 1) (hw : w ≤ G)
    (hw1 : grade ℕ w = 1) (hvS : v ∈ S) : w ∈ S := by
  let T : Set Q := {F | F ∈ 𝓤 ∧ ∃ x ∈ S, grade ℕ x = 1 ∧ x ≤ F}
  by_cases hT : G ∈ T
  · obtain ⟨-, x, hx, hx1, hxG⟩ := hT
    exact (hp G hG).mem_of_mem (hS G hG) hxG hx1 hw hw1 hx
  · obtain ⟨A, ⟨hA, x, hx, hx1, hxA⟩, B, ⟨hB, hBT⟩, e, he, heA, heB⟩ := hl T (fun x hx => hx.1)
      ⟨F, hF, v, hvS, hv1, hv⟩ ⟨G, hG, hT⟩
    obtain ⟨y, _, -, hy⟩ := (hp A hA).exists_vertices e heA he
    obtain ⟨hy1, hye⟩ := (hy y).2 (.inl rfl)
    exact (hBT ⟨hB, y, (hp A hA).mem_of_mem (hS A hA) hxA hx1 (hye.trans heA) hy1 hx, hy1,
      hye.trans heB⟩).elim

/-! ### The outer region -/

/-- **The polygons together with the outer region**, which is denoted by `none`. Two polygons are
related if they have a common edge. A polygon and the outer region are related if some edge lies in
this polygon only. -/
def RimAdj (K : Set Q) : Option {F // Maximal (· ∈ K) F} → Option {F // Maximal (· ∈ K) F} → Prop
  | some F, some G => ShareEdge F.1 G.1
  | some F, none => ∃ e, grade ℕ e = 2 ∧ e ≤ F.1 ∧ ∀ G, Maximal (· ∈ K) G → e ≤ G → G = F.1
  | none, some F => ∃ e, grade ℕ e = 2 ∧ e ≤ F.1 ∧ ∀ G, Maximal (· ∈ K) G → e ≤ G → G = F.1
  | none, none => False

omit [OrderBot Q] in
theorem RimAdj.symm ⦃a b : Option {F // Maximal (· ∈ K) F}⦄ (h : RimAdj K a b) :
    RimAdj K b a := by
  cases a <;> cases b
  exacts [h, h, h, ShareEdge.symm h]

/-- The outer region and the polygons that do not belong to `𝓤`. -/
def outside (K 𝓤 : Set Q) : Set (Option {F // Maximal (· ∈ K) F}) :=
  {x | ∀ F, x = some F → F.1 ∉ 𝓤}

omit [OrderBot Q] [GradeOrder ℕ Q] in
theorem none_mem_outside : none ∈ outside K 𝓤 := fun _ h => by simp at h

omit [OrderBot Q] [GradeOrder ℕ Q] in
theorem some_mem_outside {F : {F // Maximal (· ∈ K) F}} : some F ∈ outside K 𝓤 ↔ F.1 ∉ 𝓤 :=
  ⟨fun h => h F rfl, fun h G hG => by rw [← Option.some.inj hG]; exact h⟩

namespace IsPolygonalDisk

variable [Finite Q] (h : IsPolygonalDisk K)
include h

theorem mem_iff : v ∈ K ↔ ∃ F, Maximal (· ∈ K) F ∧ v ≤ F := by
  constructor
  · intro hv
    obtain ⟨F, h1, h2⟩ := (toFinite K).exists_le_maximal hv
    exact ⟨F, h2, h1⟩
  · rintro ⟨F, h1, h2⟩
    exact h.isLowerSet h2 h1.prop

/-- An odd number of the polygons of a set contain an edge if and only if exactly one does. -/
theorem odd_ncard_iff (S : Set {F // Maximal (· ∈ K) F}) (he : grade ℕ e = 2) :
    Odd {F | F ∈ S ∧ e ≤ F.1}.ncard ↔ ∃ F ∈ S, e ≤ F.1 ∧ ∀ G ∈ S, e ≤ G.1 → G = F := by
  constructor
  · intro hodd
    have hle : {F | F ∈ S ∧ e ≤ F.1}.ncard ≤ 2 := by
      by_contra! h2
      obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := (two_lt_ncard_iff (toFinite _)).1 h2
      rcases h.eq_or_eq e a b c he a.2 b.2 c.2 (fun h => hab (Subtype.ext h)) ha.2 hb.2 hc.2
        with h' | h'
      · exact hac (Subtype.ext h'.symm)
      · exact hbc (Subtype.ext h'.symm)
    have h1 : {F | F ∈ S ∧ e ≤ F.1}.ncard = 1 := by
      obtain ⟨k, hk⟩ := hodd
      omega
    obtain ⟨F, hF⟩ := ncard_eq_one.1 h1
    have hF' := hF.ge (mem_singleton F)
    exact ⟨F, hF'.1, hF'.2, fun G hG heG => hF.le ⟨hG, heG⟩⟩
  · rintro ⟨F, hF, heF, huniq⟩
    have h1 : {F | F ∈ S ∧ e ≤ F.1} = {F} :=
      eq_singleton_iff_unique_mem.2 ⟨⟨hF, heF⟩, fun G hG => huniq G hG.1 hG.2⟩
    rw [h1, ncard_singleton]
    exact odd_one

/-- The outer region and the polygons outside of `𝓤` are linked if and only if each nonempty set of
these polygons has an edge outside of `𝓤` that lies in an odd number of them. -/
theorem isLinked_outside_iff (h𝓤 : ∀ F ∈ 𝓤, Maximal (· ∈ K) F) :
    IsLinked (RimAdj K) (outside K 𝓤) ↔ ∀ S : Set {F // Maximal (· ∈ K) F}, S.Nonempty →
      (∀ F ∈ S, F.1 ∉ 𝓤) → ∃ e, grade ℕ e = 2 ∧ (¬ ∃ F ∈ 𝓤, e ≤ F) ∧
        Odd {F | F ∈ S ∧ e ≤ F.1}.ncard := by
  constructor
  · rintro hl S ⟨F, hF⟩ hS
    obtain ⟨_, ⟨A, hA, rfl⟩, b, ⟨hb, hbS⟩, hAb⟩ := hl (some '' S)
      (by rintro _ ⟨G, hG, rfl⟩; exact some_mem_outside.2 (hS G hG)) ⟨_, F, hF, rfl⟩
      ⟨none, none_mem_outside, by simp⟩
    cases b with
    | none =>
      obtain ⟨e, he, heA, huniq⟩ := hAb
      refine ⟨e, he, ?_, (h.odd_ncard_iff S he).2 ⟨A, hA, heA, fun G _ heG =>
        Subtype.ext (huniq G G.2 heG)⟩⟩
      rintro ⟨G, hG, heG⟩
      exact hS A hA (huniq G (h𝓤 G hG) heG ▸ hG)
    | some B =>
      obtain ⟨e, he, heA, heB⟩ := hAb
      have hBS : B ∉ S := fun hB => hbS ⟨B, hB, rfl⟩
      have hB𝓤 := some_mem_outside.1 hb
      have hAB : A.1 ≠ B.1 := fun h' => hBS (Subtype.ext h' ▸ hA)
      refine ⟨e, he, ?_, (h.odd_ncard_iff S he).2 ⟨A, hA, heA, fun G hG heG => ?_⟩⟩
      · rintro ⟨G, hG, heG⟩
        rcases h.eq_or_eq e A B G he A.2 B.2 (h𝓤 G hG) hAB heA heB heG with h' | h'
        exacts [hS A hA (h' ▸ hG), hB𝓤 (h' ▸ hG)]
      · rcases h.eq_or_eq e A B G he A.2 B.2 G.2 hAB heA heB heG with h' | h'
        exacts [Subtype.ext h', (hBS (Subtype.ext h' ▸ hG)).elim]
  · intro hodd
    -- parts without the outer region
    have key : ∀ T ⊆ outside K 𝓤, T.Nonempty → none ∉ T →
        ∃ a ∈ T, ∃ b ∈ outside K 𝓤 \ T, RimAdj K a b := by
      intro T hT hne hnone
      have hsome : ∀ x ∈ T, ∃ F, x = some F := fun x hx => by
        cases x with
        | none => exact (hnone hx).elim
        | some F => exact ⟨F, rfl⟩
      obtain ⟨x, hx⟩ := hne
      obtain ⟨F, rfl⟩ := hsome x hx
      obtain ⟨e, he, he𝓤, hodd'⟩ := hodd {F | some F ∈ T} ⟨F, hx⟩ fun G hG =>
        some_mem_outside.1 (hT hG)
      obtain ⟨A, hA, heA, huniq⟩ := (h.odd_ncard_iff _ he).1 hodd'
      by_cases hB : ∃ B : {F // Maximal (· ∈ K) F}, e ≤ B.1 ∧ B ≠ A
      · obtain ⟨B, heB, hBA⟩ := hB
        exact ⟨some A, hA, some B, ⟨some_mem_outside.2 fun hB𝓤 => he𝓤 ⟨B, hB𝓤, heB⟩,
          fun hBT => hBA (huniq B hBT heB)⟩, e, he, heA, heB⟩
      · push Not at hB
        exact ⟨some A, hA, none, ⟨none_mem_outside, hnone⟩, e, he, heA, fun G hG heG =>
          congrArg Subtype.val (hB ⟨G, hG⟩ heG)⟩
    intro S hS h1 h2
    by_cases hnone : none ∈ S
    · obtain ⟨a, ha, b, hb, hab⟩ := key _ sdiff_subset h2 fun h' => h'.2 hnone
      exact ⟨b, by_contra fun h' => hb.2 ⟨hb.1, h'⟩, a, ha, hab.symm⟩
    · exact key S hS h1 hnone

/-- **Sets of linked polygons in a disk**: `v + f ≤ e + 1`, and equality holds if and only if the
other polygons and the outer region are linked. -/
theorem ncard_add_ncard_le_iff (h𝓤 : ∀ F ∈ 𝓤, Maximal (· ∈ K) F) (hne : 𝓤.Nonempty)
    (hl : IsLinked ShareEdge 𝓤) :
    (rankPart {c | ∃ F ∈ 𝓤, c ≤ F} 1).ncard + 𝓤.ncard ≤
      (rankPart {c | ∃ F ∈ 𝓤, c ≤ F} 2).ncard + 1 ∧
    ((rankPart {c | ∃ F ∈ 𝓤, c ≤ F} 1).ncard + 𝓤.ncard =
      (rankPart {c | ∃ F ∈ 𝓤, c ≤ F} 2).ncard + 1 ↔ IsLinked (RimAdj K) (outside K 𝓤)) := by
  classical
  let 𝓥 := {v // v ∈ rankPart K 1}
  let 𝓔 := {e // e ∈ rankPart K 2}
  let 𝓕 := {F // Maximal (· ∈ K) F}
  let _ : Fintype 𝓥 := Fintype.ofFinite _
  let _ : Fintype 𝓔 := Fintype.ofFinite _
  let _ : Fintype 𝓕 := Fintype.ofFinite _
  have hmem {F e : Q} (hF : F ∈ 𝓤) (he : e ≤ F) : e ∈ K := h.isLowerSet he (h𝓤 F hF).prop
  have hcard {n : ℕ} : (Subtype.val ⁻¹' {c | ∃ F ∈ 𝓤, c ≤ F} : Set {e // e ∈ rankPart K n}).ncard =
      (rankPart {c | ∃ F ∈ 𝓤, c ≤ F} n).ncard := by
    rw [← ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext c
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, x.2.2⟩
    · rintro ⟨⟨F, hF, hcF⟩, hc⟩
      exact ⟨⟨c, hmem hF hcF, hc⟩, ⟨F, hF, hcF⟩, rfl⟩
  have hcard' : (Subtype.val ⁻¹' 𝓤 : Set 𝓕).ncard = 𝓤.ncard := by
    rw [← ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext c
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hc => ⟨⟨c, h𝓤 c hc⟩, hc, rfl⟩⟩
  have hedge (e : 𝓔) : ∃ F, Maximal (· ∈ K) F ∧ e.1 ≤ F := h.mem_iff.1 e.2.1
  have hvert (e : 𝓔) : ∃ v w : 𝓥, v ≠ w ∧ ∀ x : 𝓥, x.1 ≤ e.1 ↔ x = v ∨ x = w := by
    obtain ⟨F, hF, heF⟩ := hedge e
    obtain ⟨v, w, hvw, hx⟩ := (h.isPolygon F hF).exists_vertices e heF e.2.2
    have hv := (hx v).2 (.inl rfl)
    have hw := (hx w).2 (.inr rfl)
    refine ⟨⟨v, h.isLowerSet hv.2 e.2.1, hv.1⟩, ⟨w, h.isLowerSet hw.2 e.2.1, hw.1⟩,
      fun h' => hvw (congrArg Subtype.val h'), fun x => ?_⟩
    rw [Subtype.ext_iff, Subtype.ext_iff, ← hx]
    exact ⟨fun h' => ⟨x.2.2, h'⟩, fun h' => h'.2⟩
  -- the condition on odd numbers in the whole disk
  have hall : ∀ S : Set 𝓕, S.Nonempty → ∃ e : 𝓔, Odd {F | F ∈ S ∧ e.1 ≤ F.1}.ncard := by
    intro S hS
    by_cases hS' : S = univ
    · obtain ⟨e, F, he, hF, heF, huniq⟩ := h.exists_rim
      exact ⟨⟨e, h.isLowerSet heF hF.prop, he⟩, (h.odd_ncard_iff S he).2
        ⟨⟨F, hF⟩, hS' ▸ mem_univ _, heF, fun G _ heG => Subtype.ext (huniq G G.2 heG)⟩⟩
    · obtain ⟨B, hB⟩ := (ne_univ_iff_exists_notMem S).1 hS'
      obtain ⟨F, hF⟩ := hS
      obtain ⟨_, ⟨A, hA, rfl⟩, C, ⟨hC, hCS⟩, e, he, heA, heC⟩ := h.linked (Subtype.val '' S)
        (by rintro _ ⟨x, -, rfl⟩; exact x.2) ⟨F, F, hF, rfl⟩
        ⟨B, B.2, fun ⟨x, hx, h'⟩ => hB (Subtype.ext h' ▸ hx)⟩
      refine ⟨⟨e, h.isLowerSet heC hC.prop, he⟩, (h.odd_ncard_iff S he).2
        ⟨A, hA, heA, fun G hG heG => ?_⟩⟩
      rcases h.eq_or_eq e A C G he A.2 hC G.2 (fun h' => hCS ⟨A, hA, h'⟩) heA heC heG with h' | h'
      exacts [Subtype.ext h', (hCS ⟨G, hG, h'⟩).elim]
  have main := ParityChains.ncard_add_ncard_le_iff (V := 𝓥) (E := 𝓔) (F := 𝓕)
    (i₁ := fun v e => v.1 ≤ e.1) (i₂ := fun e F => e.1 ≤ F.1)
    (A := Subtype.val ⁻¹' {c | ∃ F ∈ 𝓤, c ≤ F}) (B := Subtype.val ⁻¹' {c | ∃ F ∈ 𝓤, c ≤ F})
    (C := Subtype.val ⁻¹' 𝓤) hvert ?_ hall ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hcard, hcard, hcard'] at main
    refine ⟨main.1, main.2.trans ?_⟩
    rw [h.isLinked_outside_iff h𝓤]
    refine forall_congr' fun S => forall_congr' fun _ => ?_
    rw [disjoint_left]
    refine imp_congr_right fun hS => ⟨?_, ?_⟩
    · rintro ⟨e, he, hodd⟩
      exact ⟨e, e.2.2, he, hodd⟩
    · rintro ⟨e, he, he𝓤, hodd⟩
      obtain ⟨F, -, heF, -⟩ := (h.odd_ncard_iff S he).1 hodd
      exact ⟨⟨e, h.isLowerSet heF F.2.prop, he⟩, he𝓤, hodd⟩
  · rintro v F ⟨e, hve, heF⟩
    obtain ⟨a, b, hab, hx⟩ := (h.isPolygon F F.2).exists_edges v (hve.trans heF) v.2.2
    have ha := (hx a).2 (.inl rfl)
    have hb := (hx b).2 (.inr rfl)
    refine ⟨⟨a, h.isLowerSet ha.2.2 F.2.prop, ha.1⟩, ⟨b, h.isLowerSet hb.2.2 F.2.prop, hb.1⟩,
      fun h' => hab (congrArg Subtype.val h'), fun x => ?_⟩
    rw [Subtype.ext_iff, Subtype.ext_iff, ← hx]
    exact ⟨fun h' => ⟨x.2.2, h'⟩, fun h' => h'.2⟩
  · intro S hS v w hv
    obtain ⟨F, hF, hvF⟩ := h.mem_iff.1 v.2.1
    obtain ⟨G, hG, hwG⟩ := h.mem_iff.1 w.2.1
    obtain ⟨hw, h'⟩ := mem_of_isLinked (S := {x | ∃ hx : x ∈ rankPart K 1, (⟨x, hx⟩ : 𝓥) ∈ S})
      h.isPolygon h.linked (fun A hA e heA he x y _ hy hxe hye ⟨hx, hxS⟩ =>
        ⟨⟨h.isLowerSet (hye.trans heA) hA.prop, hy⟩,
          hS ⟨e, h.isLowerSet heA hA.prop, he⟩ _ _ hxe hye hxS⟩) hF hG hvF v.2.2 hwG w.2.2
      ⟨v.2, hv⟩
    exact h'
  · rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact h.euler
  · rintro v e ⟨F, hF, heF⟩ hve
    exact ⟨F, hF, hve.trans heF⟩
  · exact fun e F hF heF => ⟨F, hF, heF⟩
  · obtain ⟨F, hF⟩ := hne
    obtain ⟨e, heF, he⟩ := (h.isPolygon F (h𝓤 F hF)).nonempty
    obtain ⟨v, w, -, hx⟩ := hvert ⟨e, hmem hF heF, he⟩
    exact ⟨v, F, hF, ((hx v).2 (.inl rfl)).trans heF⟩
  · rintro S hS v ⟨F, hF, hvF⟩ w ⟨G, hG, hwG⟩ hv
    obtain ⟨hw, h'⟩ := mem_of_isLinked (S := {x | ∃ hx : x ∈ rankPart K 1, (⟨x, hx⟩ : 𝓥) ∈ S})
      (fun F hF => h.isPolygon F (h𝓤 F hF)) hl (fun A hA e heA he x y _ hy hxe hye ⟨hx, hxS⟩ =>
        ⟨⟨hmem hA (hye.trans heA), hy⟩,
          hS ⟨e, hmem hA heA, he⟩ ⟨A, hA, heA⟩ _ _ hxe hye hxS⟩) hF hG hvF v.2.2 hwG w.2.2
      ⟨v.2, hv⟩
    exact h'

end IsPolygonalDisk

/-! ### Partial shellings -/

omit [OrderBot Q] in
theorem rankPart_append (u : List Q) (F : Q) (n : ℕ) :
    rankPart {c | ∃ b ∈ u ++ [F], c ≤ b} n =
      rankPart {c | ∃ b ∈ u, c ≤ b} n ∪ rankPart (Iic F) n := by
  ext c
  simp only [rankPart, List.mem_append, List.mem_singleton, or_and_right, exists_or,
    exists_eq_left, mem_ofPred_eq, mem_union, mem_Iic]

omit [OrderBot Q] in
/-- The numbers of cells after a further polygon. -/
theorem ncard_rankPart_append [Finite Q] (u : List Q) (F : Q) (n : ℕ) :
    (rankPart {c | ∃ b ∈ u ++ [F], c ≤ b} n).ncard +
      (rankPart (Iic F ∩ {c | ∃ b ∈ u, c ≤ b}) n).ncard =
      (rankPart {c | ∃ b ∈ u, c ≤ b} n).ncard + (rankPart (Iic F) n).ncard := by
  rw [rankPart_append,
    ← ncard_union_add_ncard_inter (rankPart {c | ∃ b ∈ u, c ≤ b} n) (rankPart (Iic F) n)]
  congr 2
  ext c
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h2, h3⟩, h1, h3⟩, fun ⟨⟨h1, h2⟩, h3, _⟩ => ⟨⟨h3, h1⟩, h2⟩⟩

omit [PartialOrder Q] [OrderBot Q] [GradeOrder ℕ Q] in
theorem ncard_append {u : List Q} (hF : F ∉ u) :
    {a | a ∈ u ++ [F]}.ncard = {a | a ∈ u}.ncard + 1 := by
  rw [← ncard_insert_of_notMem (show F ∉ {a | a ∈ u} from hF) u.finite_toSet]
  congr 1
  ext a
  simp [or_comm]

omit [OrderBot Q] [GradeOrder ℕ Q] in
theorem notMem_generated (hu : ∀ a ∈ u, Maximal (· ∈ K) a) (hF : Maximal (· ∈ K) F)
    (hFu : F ∉ u) : F ∉ {c | ∃ b ∈ u, c ≤ b} := by
  rintro ⟨b, hb, hFb⟩
  exact hFu (hFb.antisymm (hF.2 (hu b hb).prop hFb) ▸ hb)

/-- **The polygons of a partial shelling** are linked by common edges, and `e + 1 ≤ v + f`. -/
theorem isLinked_of_isShelling [Finite Q] (hK : ∀ F, Maximal (· ∈ K) F → IsPolygon F)
    (hu : ∀ a ∈ u, Maximal (· ∈ K) a) (hs : IsShelling {c | ∃ b ∈ u, c ≤ b} u) (hne : u ≠ []) :
    IsLinked ShareEdge {a | a ∈ u} ∧ (rankPart {c | ∃ b ∈ u, c ≤ b} 2).ncard + 1 ≤
      (rankPart {c | ∃ b ∈ u, c ≤ b} 1).ncard + {a | a ∈ u}.ncard := by
  have hstep := ((isShelling_generated_iff hu).1 hs).2
  have hnd := hs.nodup
  clear hs
  induction u using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton u F ih =>
    obtain ⟨h1, h2⟩ := forall_append_singleton_iff.1 hstep
    have hFmax := hu F (by simp)
    have hF := hK F hFmax
    have hu' : ∀ a ∈ u, Maximal (· ∈ K) a := fun a ha => hu a (List.mem_append_left _ ha)
    have hFu : F ∉ u := fun h => (List.nodup_append.1 hnd).2.2 F h F (by simp) rfl
    have h3 := ncard_rankPart_append u F 1
    have h4 := ncard_rankPart_append u F 2
    have h5 := hF.ncard_edges
    rw [ncard_append hFu]
    rcases eq_or_ne u [] with rfl | hune
    · refine ⟨by simpa using isLinked_singleton F, ?_⟩
      have h6 (n : ℕ) : rankPart {c : Q | ∃ b ∈ ([] : List Q), c ≤ b} n = ∅ := by simp [rankPart]
      have h7 (n : ℕ) : rankPart (Iic F ∩ {c : Q | ∃ b ∈ ([] : List Q), c ≤ b}) n = ∅ := by
        simp [rankPart]
      rw [h6, h7, ncard_empty] at h3 h4
      omega
    · obtain ⟨h6, h7⟩ := ih hu' hune h1 (List.nodup_append.1 hnd).1
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil u hune
      obtain ⟨⟨e, ⟨heF, b', hb', heb⟩, he⟩, h8⟩ :=
        hF.exists_of_isShellingStep h2 ⟨b, hb, bot_le⟩
      have h9 := h8 (notMem_generated hu' hFmax hFu)
      refine ⟨?_, by omega⟩
      have h10 := h6.insert ShareEdge.symm (v := F) ⟨b', hb', e, he, heb, heF⟩
      convert h10 using 1
      ext a
      simp [or_comm]

/-- The boundary of a polygon is shellable. -/
theorem IsPolygon.isShellable_Iio [Finite Q] (h : IsPolygon F) : IsShellable (Iio F) := by
  obtain ⟨l, h1, h2, h3⟩ := h.linked.exists_append
    (fun _ _ ⟨v, h1, h2, h3⟩ => ⟨v, h1, h3, h2⟩) (toFinite _) (l := []) List.nodup_nil
    (by simp) (by simp)
  exact ⟨l, h.isShelling_of_forall_shareVertex h1 h2 h3⟩

/-- **Polygonal disks are extendably shellable.** -/
theorem IsPolygonalDisk.isExtendablyShellable [Finite Q] (h : IsPolygonalDisk K) :
    IsExtendablyShellable K := by
  refine isExtendablyShellable_of_forall_exists_step (toFinite _) fun u hu hs hall => ?_
  rcases eq_or_ne u [] with rfl | hne
  · obtain ⟨F, hF, hFu⟩ := hall
    refine ⟨F, hF, hFu, ?_⟩
    have := isShellingStep_empty.2 (h.isPolygon F hF).isShellable_Iio
    simpa using this
  obtain ⟨h1, h2⟩ := isLinked_of_isShelling h.isPolygon hu hs hne
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil u hne
  obtain ⟨h3, h4⟩ := h.ncard_add_ncard_le_iff (𝓤 := {a | a ∈ u}) hu ⟨b, hb⟩ h1
  -- the graph of the polygons and the outer region without a vertex
  have hdel : ∀ x : Option {F // Maximal (· ∈ K) F}, IsLinked (RimAdj K) {x}ᶜ := by
    intro x
    cases x with
    | none =>
      rintro S hS ⟨A, hA⟩ ⟨B, hB, hBS⟩
      have hsome : ∀ y ∈ ({none}ᶜ : Set (Option {F // Maximal (· ∈ K) F})), ∃ F, y = some F :=
        fun y hy => Option.ne_none_iff_exists'.1 hy
      obtain ⟨A, rfl⟩ := hsome A (hS hA)
      obtain ⟨B, rfl⟩ := hsome B hB
      obtain ⟨_, ⟨C, hC, rfl⟩, D, ⟨hD, hDS⟩, hCD⟩ := h.linked (Subtype.val '' (some ⁻¹' S))
        (by rintro _ ⟨x, -, rfl⟩; exact x.2) ⟨A, A, hA, rfl⟩
        ⟨B, B.2, fun ⟨x, hx, h'⟩ => hBS (Subtype.ext h' ▸ hx)⟩
      exact ⟨some C, hC, some ⟨D, hD⟩, ⟨by simp, fun h' => hDS ⟨⟨D, hD⟩, h', rfl⟩⟩, hCD⟩
    | some F =>
      have h5 := h.ncard_add_ncard_le_iff (𝓤 := {a | a ∈ [F.1]})
        (by simpa using F.2) ⟨F.1, by simp⟩ (by simpa using isLinked_singleton F.1)
      have hs' : IsShelling {c | ∃ b ∈ [F.1], c ≤ b} [F.1] :=
        (isShelling_generated_iff (K := K) (by simpa using F.2)).2 ⟨List.nodup_singleton _,
          forall_append_singleton_iff (l := []).2 ⟨by simp, by
            simpa using isShellingStep_empty.2 (h.isPolygon F F.2).isShellable_Iio⟩⟩
      have h6 := isLinked_of_isShelling h.isPolygon (by simpa using F.2) hs' (by simp)
      have h7 := h5.2.1 (h5.1.antisymm h6.2)
      convert h7 using 1
      ext y
      cases y with
      | none => simpa using none_mem_outside
      | some G => simp [some_mem_outside, Subtype.ext_iff]
  -- the next polygon
  have h5 := h4.1 (h3.antisymm h2)
  obtain ⟨F, hF, hFu⟩ := hall
  obtain ⟨x, hx, hxne, ⟨y, hy, hxy⟩, hlink⟩ := h5.exists_remove RimAdj.symm hdel
    none_mem_outside ⟨some ⟨F, hF⟩, some_mem_outside.2 hFu, by simp⟩
    ⟨some ⟨b, hu b hb⟩, fun h' => some_mem_outside.1 h' hb⟩
  obtain ⟨A, rfl⟩ := Option.ne_none_iff_exists'.1 hxne
  have hAu : A.1 ∉ u := some_mem_outside.1 hx
  obtain ⟨B, rfl⟩ : ∃ B, y = some B := by
    cases y with
    | none => exact (hy none_mem_outside).elim
    | some B => exact ⟨B, rfl⟩
  have hBu : B.1 ∈ u := by_contra fun h' => hy (some_mem_outside.2 h')
  obtain ⟨e, he, heA, heB⟩ := hxy
  have hAn := notMem_generated hu A.2 hAu
  refine ⟨A, A.2, hAu, (h.isPolygon A A.2).isShellingStep (isLowerSet_generated u)
    ⟨e, ⟨heA, B, hBu, heB⟩, he⟩ ?_ hAn⟩
  have hu' : ∀ a ∈ u ++ [A.1], Maximal (· ∈ K) a := fun a ha => by
    rcases List.mem_append.1 ha with ha | ha
    · exact hu a ha
    · exact List.mem_singleton.1 ha ▸ A.2
  have h6 : IsLinked ShareEdge {a | a ∈ u ++ [A.1]} := by
    have h7 := h1.insert ShareEdge.symm (v := A.1) ⟨B, hBu, e, he, heB, heA⟩
    convert h7 using 1
    ext a
    simp [or_comm]
  have h7 := (h.ncard_add_ncard_le_iff hu' ⟨b, List.mem_append_left _ hb⟩ h6).2.2 (by
    convert hlink using 1
    ext y
    cases y with
    | none => simp [none_mem_outside]
    | some G => simp [some_mem_outside, Subtype.ext_iff])
  rw [ncard_append hAu] at h7
  have h8 := ncard_rankPart_append u A.1 1
  have h9 := ncard_rankPart_append u A.1 2
  have h10 := (h.isPolygon A A.2).ncard_edges
  simp only [mem_ofPred_eq] at h7 h3
  omega

/-! ### Spheres -/

/-- **Complexes that become a disk if a polygon is removed**: every partial shelling is an initial
part of a shelling in which a given one of the remaining polygons is the last cell. -/
theorem exists_isShelling_append_last [Finite Q]
    (h : ∀ F, Maximal (· ∈ K) F →
      IsPolygonalDisk {c | ∃ G, (Maximal (· ∈ K) G ∧ G ≠ F) ∧ c ≤ G})
    (hpoly : ∀ F, Maximal (· ∈ K) F → IsPolygon F)
    (hclosed : ∀ F, Maximal (· ∈ K) F → ∀ c < F, ∃ G, (Maximal (· ∈ K) G ∧ G ≠ F) ∧ c ≤ G)
    (hu : ∀ a ∈ u, Maximal (· ∈ K) a) (hs : IsShelling {c | ∃ b ∈ u, c ≤ b} u)
    (hF : Maximal (· ∈ K) F) (hFu : F ∉ u) : ∃ v, IsShelling K (u ++ v ++ [F]) := by
  have hmax (G : Q) : Maximal (· ∈ {c | ∃ G, (Maximal (· ∈ K) G ∧ G ≠ F) ∧ c ≤ G}) G ↔
      Maximal (· ∈ K) G ∧ G ≠ F := by
    constructor
    · rintro ⟨⟨H, hH, hGH⟩, h1⟩
      rwa [hGH.antisymm (h1 ⟨H, hH, le_rfl⟩ hGH)]
    · rintro hG
      refine ⟨⟨G, hG, le_rfl⟩, ?_⟩
      rintro c ⟨H, hH, hcH⟩ hGc
      exact hcH.trans (hG.1.2 hH.1.prop (hGc.trans hcH))
  obtain ⟨v, hv⟩ := (h F hF).isExtendablyShellable u
    (fun a ha => (hmax a).2 ⟨hu a ha, fun h' => hFu (h' ▸ ha)⟩) hs
  refine ⟨v, ?_⟩
  obtain ⟨h1, h2, h3⟩ := isShelling_iff_step.1 hv
  have hmem (a : Q) : a ∈ u ++ v ↔ Maximal (· ∈ K) a ∧ a ≠ F := (h2 a).trans (hmax a)
  refine isShelling_iff_step.2 ⟨List.nodup_append.2 ⟨h1, List.nodup_singleton F, ?_⟩, fun a => ?_,
    forall_append_singleton_iff.2 ⟨h3, ?_⟩⟩
  · rintro a ha b hb rfl
    exact ((hmem a).1 ha).2 (List.mem_singleton.1 hb)
  · rw [List.mem_append, List.mem_singleton, hmem]
    constructor
    · rintro (h' | rfl)
      exacts [h'.1, hF]
    · exact fun h' => (em (a = F)).symm.imp (fun h'' => ⟨h', h''⟩) id
  · obtain ⟨m, hm⟩ := (hpoly F hF).isShellable_Iio
    refine ⟨m, [], by simpa using hm, ?_⟩
    ext c
    constructor
    · rintro ⟨hc, -⟩
      obtain ⟨z, hcz, hz⟩ := (toFinite (Iio F)).exists_le_maximal hc
      exact ⟨z, (hm.mem_iff z).2 hz, hcz⟩
    · rintro ⟨z, hz, hcz⟩
      have hcF : c < F := hcz.trans_lt ((hm.mem_iff z).1 hz).prop
      obtain ⟨G, hG, hcG⟩ := hclosed F hF c hcF
      exact ⟨hcF, G, (hmem G).2 hG, hcG⟩

/-- **Complexes that become a polygonal disk if a polygon is removed are extendably shellable.** -/
theorem isExtendablyShellable_of_isPolygonalDisk_sdiff [Finite Q]
    (h : ∀ F, Maximal (· ∈ K) F →
      IsPolygonalDisk {c | ∃ G, (Maximal (· ∈ K) G ∧ G ≠ F) ∧ c ≤ G})
    (hpoly : ∀ F, Maximal (· ∈ K) F → IsPolygon F)
    (hclosed : ∀ F, Maximal (· ∈ K) F → ∀ c < F, ∃ G, (Maximal (· ∈ K) G ∧ G ≠ F) ∧ c ≤ G) :
    IsExtendablyShellable K := by
  intro u hu hs
  by_cases hall : ∃ F, Maximal (· ∈ K) F ∧ F ∉ u
  · obtain ⟨F, hF, hFu⟩ := hall
    obtain ⟨v, hv⟩ := exists_isShelling_append_last h hpoly hclosed hu hs hF hFu
    exact ⟨v ++ [F], by rwa [← List.append_assoc]⟩
  · push Not at hall
    obtain ⟨h1, h2⟩ := (isShelling_generated_iff hu).1 hs
    exact ⟨[], by
      rw [List.append_nil]
      exact isShelling_iff_step.2 ⟨h1, fun a => ⟨hu a, hall a⟩, h2⟩⟩

end TopComb.CellShelling
