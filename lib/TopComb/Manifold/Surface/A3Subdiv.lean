module

public import TopComb.Manifold.Surface.A3Boundary
public import TopComb.Manifold.Surface.A2Subdivide

/-!
# Boundary cycles under subdivision, and making a boundary point a vertex

Half A3 of the normal form of closed surfaces (track SF of Theorem 1.7(b) of arXiv:2107.09816).
Subdividing a free edge (`PolyComplex.SubdivData`) replaces it, in its boundary cycle, by its two
halves; the boundary cycles of the subdivided complex are `Bdry.subdiv`. Every point of the free
boundary becomes the starting point of an oriented edge of a boundary cycle after at most one
subdivision (`exists_isStart`), and starting points stay starting points.
-/

@[expose] public section

open Set Topology Function Real

noncomputable section

namespace TopComb.Surface

/-- A cyclic chain of nonempty blocks: replacing each element of a cyclic chain by a nonempty
chain, the joints related, gives a cyclic chain. -/
theorem CycChain.flatMap {α β : Type*} {R : α → α → Prop} {S : β → β → Prop} (φ : α → List β)
    (hne : ∀ a, φ a ≠ []) (hint : ∀ a, (φ a).IsChain S)
    (hjoin : ∀ a b, R a b → ∀ x ∈ (φ a).getLast?, ∀ y ∈ (φ b).head?, S x y) {L : List α}
    (h : CycChain R L) : CycChain S (L.flatMap φ) := by
  refine ⟨?_, ?_⟩
  · rw [List.flatMap_def, List.isChain_flatten]
    · refine ⟨fun l hl => ?_, ?_⟩
      · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hl
        exact hint a
      · rw [List.isChain_map]
        exact h.1.imp fun a b hab => hjoin a b hab
    · intro hm
      obtain ⟨a, -, ha⟩ := List.mem_map.1 hm
      exact hne a ha
  · intro x hx y hy
    rcases L.eq_nil_or_concat with rfl | ⟨L', z, rfl⟩
    · simp at hx
    simp only [List.concat_eq_append] at hx hy h ⊢
    obtain ⟨a, La, hLa⟩ : ∃ a La, L' ++ [z] = a :: La := by
      cases L' with
      | nil => exact ⟨z, [], rfl⟩
      | cons a La => exact ⟨a, La ++ [z], rfl⟩
    have hx' : x ∈ (φ z).getLast? := by
      rw [List.flatMap_append, List.getLast?_append] at hx
      have : (φ z).getLast? ≠ none := by simpa using hne z
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 this
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hw, Option.mem_def] at hx ⊢
      simpa [hw] using hx
    have hy' : y ∈ (φ a).head? := by
      rw [hLa, List.flatMap_cons, List.head?_append] at hy
      have : (φ a).head? ≠ none := by simpa using hne a
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 this
      rw [hw] at hy ⊢
      simpa using hy
    apply hjoin z a _ x hx' y hy'
    apply h.2
    · simp
    · rw [hLa]; simp

theorem map_flatten_map_flatMap {α β γ : Type*} (f : β → γ) (φ : α → List β)
    (cyc : List (List α)) :
    (cyc.map (List.flatMap φ)).flatten.map f = cyc.flatten.flatMap (fun x => (φ x).map f) := by
  induction cyc with
  | nil => rfl
  | cons L rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, ih, List.flatMap_append,
      List.map_flatMap]

namespace PolyComplex

variable {C : PolyComplex}

/-- `v` is the starting point of an oriented edge of a boundary cycle. -/
def Bdry.IsStart (B : C.Bdry) (v : C.Space) : Prop := ∃ L ∈ B.cyc, ∃ x ∈ L, C.startPt x = v

namespace SubdivData

variable (D : C.SubdivData)

/-- The second half of the subdivided edge. -/
abbrev f₁ : C.ι × ℕ := (D.j₀, D.i + 1)

/-- The oriented edges replacing an oriented edge. -/
def subO (x : C.OEdge) : List D.toComplex.OEdge :=
  if x.1 = (D.j₀, D.i) then
    (if x.2 then [((D.j₀, D.i + 1), true), ((D.j₀, D.i), true)]
      else [((D.j₀, D.i), false), ((D.j₀, D.i + 1), false)])
  else [(D.ρ x.1, x.2)]

theorem subO_ne_nil (x : C.OEdge) : D.subO x ≠ [] := by
  unfold subO; split_ifs <;> simp

/-- The new vertex. -/
def mid : D.toComplex.Space := D.homeomorph (C.proj (C.point (D.j₀, D.i) D.s))

theorem hs01 : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.hs.1.le, D.hs.2.le⟩

theorem proj_first_zero :
    D.toComplex.proj (D.toComplex.point (D.j₀, D.i) 0) =
      D.homeomorph (C.proj (C.point (D.j₀, D.i) 0)) := by
  rw [D.homeomorph_proj_first ⟨le_rfl, D.hs.1.le⟩, zero_div]

theorem proj_first_one :
    D.toComplex.proj (D.toComplex.point (D.j₀, D.i) 1) = D.mid := by
  rw [mid, D.homeomorph_proj_first ⟨D.hs.1.le, le_rfl⟩, div_self D.hs.1.ne']

theorem proj_second_zero :
    D.toComplex.proj (D.toComplex.point (D.j₀, D.i + 1) 0) = D.mid := by
  rw [mid, D.homeomorph_proj_second ⟨le_rfl, D.hs.2.le⟩, sub_self, zero_div]

theorem proj_second_one :
    D.toComplex.proj (D.toComplex.point (D.j₀, D.i + 1) 1) =
      D.homeomorph (C.proj (C.point (D.j₀, D.i) 1)) := by
  rw [D.homeomorph_proj_second ⟨D.hs.2.le, le_rfl⟩, div_self (by linarith [D.hs.2])]

theorem opt_ρ {x : C.OEdge} (hx : C.IsEdge x.1) (hxi : x.1 ≠ (D.j₀, D.i)) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    D.toComplex.opt (D.ρ x.1, x.2) τ = D.homeomorph (C.opt x τ) := by
  unfold opt
  rw [D.homeomorph_proj_point hx hxi (flipParam_mem hτ)]

theorem startPt_head_subO (x : C.OEdge) (hx : C.IsEdge x.1) :
    ∀ y ∈ (D.subO x).head?, D.toComplex.startPt y = D.homeomorph (C.startPt x) := by
  intro y hy
  unfold subO at hy
  by_cases h : x.1 = (D.j₀, D.i)
  · obtain ⟨⟨j, k⟩, b⟩ := x
    simp only at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    cases b
    · simp only [↓reduceIte, Bool.false_eq_true, List.head?_cons, Option.mem_def,
        Option.some.injEq] at hy
      subst hy
      simp only [startPt, opt, flipParam_false]
      exact D.proj_first_zero
    · simp only [↓reduceIte, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      simp only [startPt, opt, flipParam_true, sub_zero]
      exact D.proj_second_one
  · simp only [h, ↓reduceIte, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact D.opt_ρ hx h ⟨le_rfl, zero_le_one⟩

theorem endPt_last_subO (x : C.OEdge) (hx : C.IsEdge x.1) :
    ∀ y ∈ (D.subO x).getLast?, D.toComplex.endPt y = D.homeomorph (C.endPt x) := by
  intro y hy
  unfold subO at hy
  by_cases h : x.1 = (D.j₀, D.i)
  · obtain ⟨⟨j, k⟩, b⟩ := x
    simp only at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    cases b
    · simp only [↓reduceIte, Bool.false_eq_true, Option.mem_def] at hy
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hy
      subst hy
      simp only [endPt, opt, flipParam_false]
      exact D.proj_second_one
    · simp only [↓reduceIte, Option.mem_def] at hy
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hy
      subst hy
      simp only [endPt, opt, flipParam_true, sub_self]
      exact D.proj_first_zero
  · simp only [h, ↓reduceIte, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact D.opt_ρ hx h ⟨zero_le_one, le_rfl⟩

theorem isChain_subO (x : C.OEdge) : (D.subO x).IsChain D.toComplex.Link := by
  unfold subO
  split_ifs with h hb
  · rw [List.isChain_pair]
    simp only [Link, endPt, startPt, opt, flipParam_true, sub_self, sub_zero]
    rw [D.proj_second_zero, D.proj_first_one]
  · rw [List.isChain_pair]
    simp only [Link, endPt, startPt, opt, flipParam_false]
    rw [D.proj_second_zero, D.proj_first_one]
  · exact List.isChain_singleton _

/-- The starting points of the new oriented edges. -/
theorem map_startPt_subO (x : C.OEdge) (hx : C.IsEdge x.1) :
    (D.subO x).map D.toComplex.startPt =
      if x.1 = (D.j₀, D.i) then [D.homeomorph (C.startPt x), D.mid]
      else [D.homeomorph (C.startPt x)] := by
  have hh := D.startPt_head_subO x hx
  unfold subO at hh ⊢
  by_cases h : x.1 = (D.j₀, D.i)
  · obtain ⟨⟨j, k⟩, b⟩ := x
    simp only at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    cases b
    · simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, List.map_nil,
        List.cons.injEq, and_true]
      refine ⟨hh _ (by simp), ?_⟩
      simp only [startPt, opt, flipParam_false]
      exact D.proj_second_zero
    · simp only [↓reduceIte, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      refine ⟨hh _ (by simp), ?_⟩
      simp only [startPt, opt, flipParam_true, sub_zero]
      exact D.proj_first_one
  · simp only [h, ↓reduceIte, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact hh _ (by simp [h])

theorem mid_ne (x : C.OEdge) (hx : C.IsEdge x.1) :
    D.homeomorph (C.startPt x) ≠ D.mid := by
  intro h
  have h' := D.homeomorph.injective h
  have hf : C.IsEdge (D.j₀, D.i) := D.hi
  have hp := C.eq_point_of_proj_eq hf D.free D.hs h'
  obtain ⟨-, h0⟩ := C.point_eq_point hx hf (flipParam_mem ⟨le_rfl, zero_le_one⟩) D.hs hp
  have := D.hs
  rcases Bool.eq_false_or_eq_true x.2 with hb | hb <;> simp [flipParam, hb] at h0 <;>
    linarith [this.1, this.2]

theorem isEdge_subO {x : C.OEdge} (hx : C.IsEdge x.1) (hfree : C.pair x.1 = x.1) :
    ∀ y ∈ D.subO x, D.toComplex.IsEdge y.1 ∧ D.toComplex.pair y.1 = y.1 := by
  intro y hy
  unfold subO at hy
  have hi := D.hi
  by_cases h : x.1 = (D.j₀, D.i)
  · have h2 : ∀ y : C.ι × ℕ, D.IsHalf y → D.toComplex.IsEdge y ∧ D.toComplex.pair y = y :=
      fun y hy' => ⟨by
        rcases hy' with rfl | rfl <;>
          · change _ < D.e' D.j₀; simp [SubdivData.e']; omega,
        D.toComplex_pair_half hy'⟩
    simp only [h, ↓reduceIte] at hy
    split_ifs at hy <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hy <;>
      rcases hy with rfl | rfl <;> first | exact h2 _ (Or.inl rfl) | exact h2 _ (Or.inr rfl)
  · simp only [h, ↓reduceIte, List.mem_singleton] at hy
    subst hy
    refine ⟨D.isEdge_ρ hx, ?_⟩
    change D.toComplex.pair (D.ρ x.1) = D.ρ x.1
    rw [D.toComplex_pair_ρ h, hfree]

theorem fst_subO (x : C.OEdge) :
    (D.subO x).map Prod.fst = if x.1 = (D.j₀, D.i) then
      (if x.2 then [(D.j₀, D.i + 1), (D.j₀, D.i)] else [(D.j₀, D.i), (D.j₀, D.i + 1)])
      else [D.ρ x.1] := by
  unfold subO; split_ifs <;> simp

/-- **The boundary cycles of the subdivided complex.** -/
def bdry (B : C.Bdry) : D.toComplex.Bdry where
  cyc := B.cyc.map (List.flatMap D.subO)
  ne_nil L hL := by
    obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.1 hL
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (B.ne_nil L₀ hL₀)
    intro h
    have := List.mem_flatMap.2 ⟨x, hx, List.head_mem (D.subO_ne_nil x)⟩
    rw [h] at this
    simp at this
  free L hL := by
    obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.1 hL
    intro y hy
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
    exact D.isEdge_subO (B.free L₀ hL₀ x hx).1 (B.free L₀ hL₀ x hx).2 y hy
  link L hL := by
    obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.1 hL
    have hfr := B.free L₀ hL₀
    refine CycChain.flatMap (R := fun a b => C.Link a b ∧ a ∈ L₀ ∧ b ∈ L₀) D.subO
      D.subO_ne_nil D.isChain_subO ?_ ?_
    · rintro a b ⟨hab, ha, hb⟩ x hx y hy
      simp only [Link]
      rw [D.endPt_last_subO a (hfr a ha).1 x hx, D.startPt_head_subO b (hfr b hb).1 y hy, hab]
    · obtain ⟨h1, h2⟩ := B.link L₀ hL₀
      refine ⟨?_, fun a ha b hb => ⟨h2 a ha b hb, List.mem_of_getLast? ha,
        List.mem_of_head? hb⟩⟩
      rw [List.isChain_iff_getElem] at h1 ⊢
      intro k hk
      exact ⟨h1 k hk, List.getElem_mem _, List.getElem_mem _⟩
  nodup_edge := by
    have hfl : ((B.cyc.map (List.flatMap D.subO)).flatten.map Prod.fst) =
        B.cyc.flatten.flatMap (fun x => (D.subO x).map Prod.fst) := by
      exact map_flatten_map_flatMap _ _ _
    rw [hfl, List.nodup_flatMap]
    have hp : B.cyc.flatten.Pairwise (fun a b => a.1 ≠ b.1) := List.pairwise_map.1 B.nodup_edge
    refine ⟨fun x _ => ?_, hp.imp fun {a b} hab => ?_⟩
    · rw [D.fst_subO]
      split_ifs <;> simp
    · intro c hca hcb
      dsimp only at hca hcb
      rw [D.fst_subO] at hca hcb
      by_cases ha : a.1 = (D.j₀, D.i) <;> by_cases hb : b.1 = (D.j₀, D.i)
      · exact hab (ha.trans hb.symm)
      · simp only [ha, hb, ↓reduceIte, List.mem_singleton] at hca hcb
        subst hcb
        apply D.not_isHalf_ρ hb
        split_ifs at hca <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hca <;>
          rcases hca with h | h <;> simp [IsHalf, h]
      · simp only [ha, hb, ↓reduceIte, List.mem_singleton] at hca hcb
        subst hca
        apply D.not_isHalf_ρ ha
        split_ifs at hcb <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hcb <;>
          rcases hcb with h | h <;> simp [IsHalf, h]
      · simp only [ha, hb, ↓reduceIte, List.mem_singleton] at hca hcb
        apply hab
        rw [← D.σ_ρ ha, ← D.σ_ρ hb, ← hca, hcb]
  nodup_start := by
    have hfl : ((B.cyc.map (List.flatMap D.subO)).flatten.map D.toComplex.startPt) =
        B.cyc.flatten.flatMap (fun x => (D.subO x).map D.toComplex.startPt) := by
      exact map_flatten_map_flatMap _ _ _
    rw [hfl, List.nodup_flatMap]
    have hp1 : B.cyc.flatten.Pairwise (fun a b => a.1 ≠ b.1) := List.pairwise_map.1 B.nodup_edge
    have hp2 : B.cyc.flatten.Pairwise (fun a b => C.startPt a ≠ C.startPt b) :=
      List.pairwise_map.1 B.nodup_start
    have hedge : ∀ x ∈ B.cyc.flatten, C.IsEdge x.1 := fun x hx => by
      obtain ⟨L, hL, hx⟩ := List.mem_flatten.1 hx
      exact (B.free L hL x hx).1
    refine ⟨fun x hx => ?_, (hp1.and hp2).imp_of_mem fun {a b} ha hb hab => ?_⟩
    · rw [D.map_startPt_subO x (hedge x hx)]
      split_ifs
      · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
          List.nodup_nil, and_self, and_true]
        exact D.mid_ne x (hedge x hx)
      · simp
    · intro c hca hcb
      dsimp only at hca hcb
      rw [D.map_startPt_subO a (hedge a ha)] at hca
      rw [D.map_startPt_subO b (hedge b hb)] at hcb
      have key : ∀ x ∈ B.cyc.flatten, c ∈ (if x.1 = (D.j₀, D.i) then
          [D.homeomorph (C.startPt x), D.mid] else [D.homeomorph (C.startPt x)]) →
          c = D.homeomorph (C.startPt x) ∨ (x.1 = (D.j₀, D.i) ∧ c = D.mid) := by
        intro x _ hc
        split_ifs at hc with h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with hc | hc
          · exact Or.inl hc
          · exact Or.inr ⟨h, hc⟩
        · exact Or.inl (List.mem_singleton.1 hc)
      rcases key a ha hca with h1 | ⟨h1, h1'⟩ <;> rcases key b hb hcb with h2 | ⟨h2, h2'⟩
      · exact hab.2 (D.homeomorph.injective (h1.symm.trans h2))
      · exact D.mid_ne a (hedge a ha) (h1.symm.trans h2')
      · exact D.mid_ne b (hedge b hb) (h2.symm.trans h1')
      · exact hab.1 (h1.trans h2.symm)
  cover := by
    intro f hf hfree
    by_cases hh : D.IsHalf f
    · obtain ⟨L, hL, x, hx, hxf⟩ := B.cover (D.j₀, D.i) D.hi D.free
      refine ⟨L.flatMap D.subO, List.mem_map_of_mem hL, ?_⟩
      have hs : D.subO x = if x.2 then [((D.j₀, D.i + 1), true), ((D.j₀, D.i), true)]
          else [((D.j₀, D.i), false), ((D.j₀, D.i + 1), false)] := by
        unfold subO; simp only [hxf, ↓reduceIte]
      rcases hh with rfl | rfl <;> cases hb : x.2 <;> rw [hb] at hs <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs
      · exact ⟨((D.j₀, D.i), false), List.mem_flatMap.2 ⟨x, hx, by rw [hs]; simp⟩, rfl⟩
      · exact ⟨((D.j₀, D.i), true), List.mem_flatMap.2 ⟨x, hx, by rw [hs]; simp⟩, rfl⟩
      · exact ⟨((D.j₀, D.i + 1), false), List.mem_flatMap.2 ⟨x, hx, by rw [hs]; simp⟩, rfl⟩
      · exact ⟨((D.j₀, D.i + 1), true), List.mem_flatMap.2 ⟨x, hx, by rw [hs]; simp⟩, rfl⟩
    · have hσ := D.isEdge_σ hf
      have hne := D.pair_σ_ne hf hh
      have hpf : D.toComplex.pair f = D.ρ (C.pair (D.σ f)) := by
        change (if D.IsHalf f then f else _) = _
        simp [hh]
      have hfree' : C.pair (D.σ f) = D.σ f := by
        have := congrArg D.σ (hpf.symm.trans hfree)
        rwa [D.σ_ρ hne] at this
      obtain ⟨L, hL, x, hx, hxf⟩ := B.cover _ hσ hfree'
      have hxi : x.1 ≠ (D.j₀, D.i) := by rw [hxf]; exact D.σ_ne hh
      refine ⟨L.flatMap D.subO, List.mem_map_of_mem hL, (D.ρ x.1, x.2),
        List.mem_flatMap.2 ⟨x, hx, by unfold subO; simp [hxi]⟩, ?_⟩
      change D.ρ x.1 = f
      rw [hxf, D.ρ_σ (fun h => hh (Or.inr h))]

theorem isStart_bdry_homeomorph (B : C.Bdry) {v : C.Space} (hv : B.IsStart v) :
    (D.bdry B).IsStart (D.homeomorph v) := by
  obtain ⟨L, hL, x, hx, rfl⟩ := hv
  refine ⟨L.flatMap D.subO, List.mem_map_of_mem hL, (D.subO x).head (D.subO_ne_nil x),
    List.mem_flatMap.2 ⟨x, hx, List.head_mem _⟩, ?_⟩
  exact D.startPt_head_subO x (B.free L hL x hx).1 _ (List.head?_eq_some_head _ ▸ rfl)

theorem isStart_bdry_mid (B : C.Bdry) : (D.bdry B).IsStart D.mid := by
  obtain ⟨L, hL, x, hx, hxf⟩ := B.cover (D.j₀, D.i) D.hi D.free
  refine ⟨L.flatMap D.subO, List.mem_map_of_mem hL, ?_⟩
  have hm := D.map_startPt_subO x (B.free L hL x hx).1
  simp only [hxf, ↓reduceIte] at hm
  have : D.mid ∈ (D.subO x).map D.toComplex.startPt := by rw [hm]; simp
  obtain ⟨y, hy, hy'⟩ := List.mem_map.1 this
  exact ⟨y, List.mem_flatMap.2 ⟨x, hx, hy⟩, hy'⟩

theorem image_freeBoundary : D.homeomorph '' C.freeBoundary = D.toComplex.freeBoundary := by
  have hi := D.hi
  ext q
  constructor
  · rintro ⟨_, ⟨f, hf, hfree, τ, hτ, rfl⟩, rfl⟩
    by_cases hfi : f = (D.j₀, D.i)
    · subst hfi
      rcases le_total τ D.s with h | h
      · rw [D.homeomorph_proj_first ⟨hτ.1, h⟩]
        exact ⟨(D.j₀, D.i), by change _ < D.e' D.j₀; simp [SubdivData.e']; omega,
          D.toComplex_pair_half (Or.inl rfl), _, ⟨div_nonneg hτ.1 D.hs.1.le,
            (div_le_one D.hs.1).2 h⟩, rfl⟩
      · have h1 : (0 : ℝ) < 1 - D.s := by linarith [D.hs.2]
        rw [D.homeomorph_proj_second ⟨h, hτ.2⟩]
        exact ⟨(D.j₀, D.i + 1), by change _ < D.e' D.j₀; simp [SubdivData.e']; omega,
          D.toComplex_pair_half (Or.inr rfl), _, ⟨div_nonneg (by linarith) h1.le,
            (div_le_one h1).2 (by linarith [hτ.2])⟩, rfl⟩
    · rw [D.homeomorph_proj_point hf hfi hτ]
      refine ⟨D.ρ f, D.isEdge_ρ hf, ?_, τ, hτ, rfl⟩
      rw [D.toComplex_pair_ρ hfi, hfree]
  · rintro ⟨f, hf, hfree, τ, hτ, rfl⟩
    by_cases hh : D.IsHalf f
    · rcases hh with rfl | rfl
      · refine ⟨C.proj (C.point (D.j₀, D.i) (τ * D.s)), ⟨(D.j₀, D.i), D.hi, D.free, _,
          ⟨mul_nonneg hτ.1 D.hs.1.le, by nlinarith [hτ.2, D.hs.1, D.hs.2]⟩, rfl⟩, ?_⟩
        rw [D.homeomorph_proj_first ⟨mul_nonneg hτ.1 D.hs.1.le,
          by nlinarith [hτ.2, D.hs.1, D.hs.2]⟩, mul_div_cancel_right₀ _ D.hs.1.ne']
      · have h1 : (0 : ℝ) < 1 - D.s := by linarith [D.hs.2]
        refine ⟨C.proj (C.point (D.j₀, D.i) (D.s + τ * (1 - D.s))), ⟨(D.j₀, D.i), D.hi,
          D.free, _, ⟨by nlinarith [hτ.1, D.hs.1], by nlinarith [hτ.2, D.hs.2]⟩, rfl⟩, ?_⟩
        rw [D.homeomorph_proj_second ⟨by nlinarith [hτ.1, D.hs.1], by nlinarith [hτ.2, D.hs.2]⟩]
        congr 3
        field_simp
        ring
    · have hσ := D.isEdge_σ hf
      have hne := D.pair_σ_ne hf hh
      have hpf : D.toComplex.pair f = D.ρ (C.pair (D.σ f)) := by
        change (if D.IsHalf f then f else _) = _
        simp [hh]
      have hfree' : C.pair (D.σ f) = D.σ f := by
        have := congrArg D.σ (hpf.symm.trans hfree)
        rwa [D.σ_ρ hne] at this
      refine ⟨C.proj (C.point (D.σ f) τ), ⟨D.σ f, hσ, hfree', τ, hτ, rfl⟩, ?_⟩
      rw [D.homeomorph_proj_point hσ (D.σ_ne hh) hτ, D.ρ_σ (fun h => hh (Or.inr h))]

end SubdivData

theorem Bdry.isStart_endPt (B : C.Bdry) {L : List C.OEdge} (hL : L ∈ B.cyc) {x : C.OEdge}
    (hx : x ∈ L) : B.IsStart (C.endPt x) := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  exact ⟨L, hL, _, List.getElem_mem _, (C.link_getElem (B.link L hL) hk).symm⟩

/-- **Making a point of the free boundary a vertex**, by at most one subdivision. -/
theorem exists_isStart (B : C.Bdry) (h2 : ∀ j, 2 ≤ C.e j) {q : C.Space}
    (hq : q ∈ C.freeBoundary) :
    ∃ (C' : PolyComplex) (B' : C'.Bdry) (h : C.Space ≃ₜ C'.Space),
      h '' C.freeBoundary = C'.freeBoundary ∧ (∀ j, 2 ≤ C'.e j) ∧ B'.IsStart (h q) ∧
        ∀ v, B.IsStart v → B'.IsStart (h v) := by
  obtain ⟨f, hf, hfree, τ, hτ, rfl⟩ := hq
  by_cases hτ' : τ ∈ Ioo (0 : ℝ) 1
  · let D : C.SubdivData := ⟨f.1, f.2, hf, hfree, τ, hτ'⟩
    refine ⟨D.toComplex, D.bdry B, D.homeomorph, D.image_freeBoundary, fun j => ?_,
      D.isStart_bdry_mid B, fun v hv => D.isStart_bdry_homeomorph B hv⟩
    change 2 ≤ D.e' j
    unfold SubdivData.e'
    split_ifs
    · have := h2 D.j₀; omega
    · exact h2 j
  · refine ⟨C, B, Homeomorph.refl _, by simp, h2, ?_, fun v hv => hv⟩
    obtain ⟨L, hL, x, hx, rfl⟩ := B.cover f hf hfree
    have hτ01 : τ = 0 ∨ τ = 1 := by
      by_contra h
      push Not at h
      exact hτ' ⟨lt_of_le_of_ne hτ.1 (Ne.symm h.1), lt_of_le_of_ne hτ.2 h.2⟩
    have hs : B.IsStart (C.startPt x) := ⟨L, hL, x, hx, rfl⟩
    have he : B.IsStart (C.endPt x) := B.isStart_endPt hL hx
    simp only [Homeomorph.refl_apply, id]
    rcases hτ01 with rfl | rfl <;> rcases Bool.eq_false_or_eq_true x.2 with hb | hb
    · simpa [endPt, opt, hb] using he
    · simpa [startPt, opt, hb] using hs
    · simpa [startPt, opt, hb] using hs
    · simpa [endPt, opt, hb] using he

end PolyComplex

end TopComb.Surface
