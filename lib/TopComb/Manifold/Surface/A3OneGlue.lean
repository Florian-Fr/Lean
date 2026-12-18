module

public import TopComb.Manifold.Surface.A3Arc
public import TopComb.Manifold.Surface.A3Parts

/-!
# Attaching a `1`-handle along two arcs of whole free edges

Half A3 of the normal form of closed surfaces (track SF of Theorem 1.7(b) of arXiv:2107.09816).
When the two attaching arcs of a `1`-handle run through the oriented free edges `A₁` and `A₂`
(parametrized by `a` and `b` as in `SqData`), the handle is a new disc with
`|A₁| + |A₂| + 2` edges (`GlueData.ofArcs`): edges `0, …, |A₁| - 1` glued along `A₁`, edge `|A₁|`
free, the next `|A₂|` edges glued along `A₂`, the last edge free. `exists_model_glueOne` gives a
model of the attached space, given the boundary cycles of the new complex.
-/

@[expose] public section

open Set Topology Function Real CategoryTheory Limits

noncomputable section

universe u

namespace TopComb.Surface

namespace PolyComplex.GlueData

variable {P : PolyComplex}

/-- The attachments of the disc of a `1`-handle. -/
def arcsAtt (A₁ A₂ : List P.OEdge) (l : ℕ) : Option P.OEdge :=
  if h : l < A₁.length then some A₁[l]
  else if h' : A₁.length < l ∧ l < A₁.length + A₂.length + 1 then
    some (A₂[l - A₁.length - 1]'(by omega)) else none

theorem arcsAtt_some {A₁ A₂ : List P.OEdge} {l : ℕ} {x : P.OEdge}
    (h : arcsAtt A₁ A₂ l = some x) :
    (∃ hl : l < A₁.length, A₁[l] = x) ∨
      ∃ l' < A₂.length, l = A₁.length + 1 + l' ∧ ∃ hl' : l' < A₂.length, A₂[l'] = x := by
  unfold arcsAtt at h
  split_ifs at h with h1 h2
  · exact Or.inl ⟨h1, Option.some.inj h⟩
  · exact Or.inr ⟨l - A₁.length - 1, by omega, by omega, by omega, Option.some.inj h⟩

/-- The disc of a `1`-handle glued along the oriented free edges `A₁` and `A₂`. -/
def ofArcs (A₁ A₂ : List P.OEdge) (hfree : ∀ x ∈ A₁ ++ A₂, P.IsEdge x.1 ∧ P.pair x.1 = x.1)
    (hnd : ((A₁ ++ A₂).map Prod.fst).Nodup) : P.GlueData where
  m := A₁.length + A₂.length + 2
  m_pos := by omega
  att l := (arcsAtt A₁ A₂ l).map Prod.fst
  flag l := ((arcsAtt A₁ A₂ l).map Prod.snd).getD false
  att_free l _ f hf := by
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hf
    rcases arcsAtt_some hx with ⟨hl, rfl⟩ | ⟨l', -, -, hl', rfl⟩
    · exact hfree _ (List.mem_append_left _ (List.getElem_mem _))
    · exact hfree _ (List.mem_append_right _ (List.getElem_mem _))
  att_inj l _ l' _ f hf hf' := by
    rw [List.map_append, List.nodup_append] at hnd
    obtain ⟨hn1, hn2, hd⟩ := hnd
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hf
    obtain ⟨x', hx', hxx⟩ := Option.map_eq_some_iff.1 hf'
    rcases arcsAtt_some hx with ⟨hl, rfl⟩ | ⟨k, -, rfl, hk, rfl⟩ <;>
      rcases arcsAtt_some hx' with ⟨hl', rfl⟩ | ⟨k', -, rfl, hk', rfl⟩
    · exact (List.Nodup.getElem_inj_iff hn1 (hi := by simpa using hl)
        (hj := by simpa using hl')).1 (by simpa using hxx.symm)
    · exact absurd hxx.symm (hd _ (List.mem_map_of_mem (List.getElem_mem _)) _
        (List.mem_map_of_mem (List.getElem_mem _)))
    · exact absurd hxx (hd _ (List.mem_map_of_mem (List.getElem_mem _)) _
        (List.mem_map_of_mem (List.getElem_mem _)))
    · have := (List.Nodup.getElem_inj_iff hn2 (hi := by simpa using hk)
        (hj := by simpa using hk')).1 (by simpa using hxx.symm)
      omega

variable (A₁ A₂ : List P.OEdge) (hfree : ∀ x ∈ A₁ ++ A₂, P.IsEdge x.1 ∧ P.pair x.1 = x.1)
  (hnd : ((A₁ ++ A₂).map Prod.fst).Nodup)

theorem ofArcs_m : (ofArcs A₁ A₂ hfree hnd).m = A₁.length + A₂.length + 2 := rfl

theorem ofArcs_att_left {l : ℕ} (hl : l < A₁.length) :
    (ofArcs A₁ A₂ hfree hnd).att l = some A₁[l].1 ∧
      (ofArcs A₁ A₂ hfree hnd).flag l = A₁[l].2 := by
  simp [ofArcs, arcsAtt, hl]

theorem ofArcs_att_right {l : ℕ} (hl : l < A₂.length) :
    (ofArcs A₁ A₂ hfree hnd).att (A₁.length + 1 + l) = some A₂[l].1 ∧
      (ofArcs A₁ A₂ hfree hnd).flag (A₁.length + 1 + l) = A₂[l].2 := by
  have h1 : ¬ A₁.length + 1 + l < A₁.length := by omega
  have h2 : A₁.length < A₁.length + 1 + l ∧ A₁.length + 1 + l < A₁.length + A₂.length + 1 := by
    omega
  have h3 : A₁.length + 1 + l - A₁.length - 1 = l := by omega
  simp only [ofArcs, arcsAtt, h1, h2, ↓reduceDIte, and_self, h3, Option.map_some,
    Option.getD_some]

theorem ofArcs_att_top : (ofArcs A₁ A₂ hfree hnd).att A₁.length = none := by
  simp only [ofArcs, arcsAtt, lt_irrefl, ↓reduceDIte, false_and, Option.map_none]

theorem ofArcs_att_bot :
    (ofArcs A₁ A₂ hfree hnd).att (A₁.length + A₂.length + 1) = none := by
  have h1 : ¬ A₁.length + A₂.length + 1 < A₁.length := by omega
  have h2 : ¬ (A₁.length < A₁.length + A₂.length + 1 ∧
      A₁.length + A₂.length + 1 < A₁.length + A₂.length + 1) := by omega
  simp only [ofArcs, arcsAtt, h1, h2, ↓reduceDIte, Option.map_none]

theorem ofArcs_att_cases {l : ℕ} (hl : l < (ofArcs A₁ A₂ hfree hnd).m) :
    l < A₁.length ∨ l = A₁.length ∨ (∃ l' < A₂.length, l = A₁.length + 1 + l') ∨
      l = A₁.length + A₂.length + 1 := by
  rw [ofArcs_m] at hl
  by_cases h1 : l < A₁.length
  · exact Or.inl h1
  by_cases h2 : l = A₁.length
  · exact Or.inr (Or.inl h2)
  by_cases h3 : l = A₁.length + A₂.length + 1
  · exact Or.inr (Or.inr (Or.inr h3))
  exact Or.inr (Or.inr (Or.inl ⟨l - A₁.length - 1, by omega, by omega⟩))

theorem ofArcs_src_ne_none {x : P.OEdge} (hx : x ∈ A₁ ++ A₂) :
    (ofArcs A₁ A₂ hfree hnd).src x.1 ≠ none := by
  intro h
  rw [src_eq_none_iff] at h
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hx
    exact h l (by rw [ofArcs_m]; omega) (ofArcs_att_left A₁ A₂ hfree hnd hl).1
  · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hx
    exact h _ (by rw [ofArcs_m]; omega) (ofArcs_att_right A₁ A₂ hfree hnd hl).1

theorem ofArcs_exists_of_src {f : P.ι × ℕ} (hf : (ofArcs A₁ A₂ hfree hnd).src f ≠ none) :
    ∃ x ∈ A₁ ++ A₂, x.1 = f := by
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 hf
  obtain ⟨hlm, hatt⟩ := (src_eq_some_iff _).1 hl
  rcases ofArcs_att_cases A₁ A₂ hfree hnd hlm with h | rfl | ⟨l', hl', rfl⟩ | rfl
  · rw [(ofArcs_att_left A₁ A₂ hfree hnd h).1, Option.some.injEq] at hatt
    exact ⟨_, List.mem_append_left _ (List.getElem_mem h), hatt⟩
  · rw [ofArcs_att_top] at hatt; cases hatt
  · rw [(ofArcs_att_right A₁ A₂ hfree hnd hl').1, Option.some.injEq] at hatt
    exact ⟨_, List.mem_append_right _ (List.getElem_mem hl'), hatt⟩
  · rw [ofArcs_att_bot] at hatt; cases hatt

/-- The points of the edges of the new disc glued along `A₁`. -/
theorem ofArcs_proj_left {l : ℕ} (hl : l < A₁.length) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (ofArcs A₁ A₂ hfree hnd).toComplex.proj
        ⟨none, edgeDisk (A₁.length + A₂.length + 2) l τ⟩ =
      (ofArcs A₁ A₂ hfree hnd).incl (P.opt A₁[l] τ) := by
  obtain ⟨h1, h2⟩ := ofArcs_att_left A₁ A₂ hfree hnd hl
  have := proj_none_glued (ofArcs A₁ A₂ hfree hnd) (by rw [ofArcs_m]; omega) h1 hτ
  rw [h2] at this
  exact this

/-- The points of the edges of the new disc glued along `A₂`. -/
theorem ofArcs_proj_right {l : ℕ} (hl : l < A₂.length) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (ofArcs A₁ A₂ hfree hnd).toComplex.proj
        ⟨none, edgeDisk (A₁.length + A₂.length + 2) (A₁.length + 1 + l) τ⟩ =
      (ofArcs A₁ A₂ hfree hnd).incl (P.opt A₂[l] τ) := by
  obtain ⟨h1, h2⟩ := ofArcs_att_right A₁ A₂ hfree hnd hl
  have := proj_none_glued (ofArcs A₁ A₂ hfree hnd) (by rw [ofArcs_m]; omega) h1 hτ
  rw [h2] at this
  exact this

end PolyComplex.GlueData

section Glue

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

theorem eq_bpt_of_c1 {b : TopCat.diskBoundary.{u} 1} {s : ℝ} (hs : |s| = 1)
    (h : c1 (TopCat.diskBoundaryInclusion 1 b) = s) : b = bpt s hs := by
  apply incl_injective 1; apply c1_injective; rw [h, c1_incl_bpt]

theorem nat_eq_of_add_eq {l n : ℕ} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hl : l < n)
    (h : (l : ℝ) + τ = n) : l + 1 = n ∧ τ = 1 := by
  have h1 : (l : ℝ) + 1 ≤ n := by exact_mod_cast hl
  have hτ1 : τ = 1 := by linarith [hτ.2]
  refine ⟨?_, hτ1⟩
  rw [hτ1] at h
  exact_mod_cast h

theorem nat_eq_zero_of_add_eq {l : ℕ} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (h : (l : ℝ) + τ = 0) :
    l = 0 ∧ τ = 0 := by
  have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hτ0 : τ = 0 := by linarith [hτ.1]
  refine ⟨?_, hτ0⟩
  have : (l : ℝ) = 0 := by linarith
  exact_mod_cast this

/-- **A `1`-handle attached along two arcs of whole free edges.** -/
theorem exists_model_glueOne [T2Space Y] (B : Set X) (B' : Set Y)
    (α : TopCat.of (TopCat.diskBoundary.{u} 1 × TopCat.disk.{u} (2 - 1)) ⟶ TopCat.of X)
    (χ : TopCat.of (TopCat.disk.{u} 1 × TopCat.disk.{u} (2 - 1)) ⟶ TopCat.of Y)
    (j : TopCat.of X ⟶ TopCat.of Y)
    (sq : IsPushout α (TopCat.ofHom
      ((TopCat.diskBoundaryInclusion 1).hom.prodMap (ContinuousMap.id _))) j χ)
    (hαinj : Injective α)
    (hχB : ∀ w, χ w ∈ B' ↔ w.2 ∈ range (TopCat.diskBoundaryInclusion (2 - 1)))
    (hjB : ∀ x, x ∉ range α → (j x ∈ B' ↔ x ∈ B)) (M : Model X B)
    (A₁ A₂ : List M.C.OEdge) (hfree : ∀ x ∈ A₁ ++ A₂, M.C.IsEdge x.1 ∧ M.C.pair x.1 = x.1)
    (hnd : ((A₁ ++ A₂).map Prod.fst).Nodup) (a b : ℝ → ℝ)
    (S : SqData A₁.length A₂.length a b)
    (harc₁ : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ l (hl : l < A₁.length), ∀ τ ∈ Icc (0 : ℝ) 1,
      a y = l + τ → arc M.e α 1 (by norm_num) y = M.C.opt A₁[l] τ)
    (harc₂ : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ l (hl : l < A₂.length), ∀ τ ∈ Icc (0 : ℝ) 1,
      b y = l + τ → arc M.e α (-1) (by norm_num) y = M.C.opt A₂[l] τ)
    (hend₁ : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ f, M.C.IsEdge f → M.C.pair f = f →
      (∀ x ∈ A₁ ++ A₂, x.1 ≠ f) → ∀ τ ∈ Icc (0 : ℝ) 1,
        arc M.e α 1 (by norm_num) y = M.C.proj (M.C.point f τ) → |y| = 1)
    (hend₂ : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ f, M.C.IsEdge f → M.C.pair f = f →
      (∀ x ∈ A₁ ++ A₂, x.1 ≠ f) → ∀ τ ∈ Icc (0 : ℝ) 1,
        arc M.e α (-1) (by norm_num) y = M.C.proj (M.C.point f τ) → |y| = 1)
    (bd : Injective (PolyComplex.GlueData.ofArcs A₁ A₂ hfree hnd).incl →
      (PolyComplex.GlueData.ofArcs A₁ A₂ hfree hnd).toComplex.Bdry) :
    Nonempty (Model Y B') := by
  open PolyComplex.GlueData in
  set G := ofArcs A₁ A₂ hfree hnd with hG
  have hp := S.hp
  have hq := S.hq
  obtain ⟨H, o1, o2, o3, o4, o5⟩ := S.exists_squareHomeomorph.{u}
  have hm : G.m = A₁.length + A₂.length + 2 := rfl
  rw [← hm] at o2 o3 o4 o5
  have hIcc0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hIcc1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have habs : ∀ {x : ℝ}, |x| = 1 → x = 1 ∨ x = -1 := fun h => (abs_eq zero_le_one).1 h
  obtain ⟨Ψ, hΨB, -, -, hinj, -, -⟩ := exists_homeomorph_glue 1 B B' α χ j sq hαinj hχB hjB
    M.C M.e M.he G H
    (fun z => by
      rw [mem_range_incl_one]
      constructor
      · intro hx
        have hz : ‖(z : ℂ)‖ = 1 := (o1 z).2 (Or.inl hx)
        obtain ⟨l, hl, τ, hτ, rfl⟩ := exists_edgeDisk (m := G.m) (by omega) hz
        rcases ofArcs_att_cases A₁ A₂ hfree hnd hl with h | rfl | ⟨l', hl', rfl⟩ | rfl
        · exact ⟨l, hl, _, (ofArcs_att_left A₁ A₂ hfree hnd h).1, τ, hτ, rfl⟩
        · rw [(o4 τ hτ).1] at hx
          rcases habs hx with h | h
          · have hτ0 : τ = 0 := by linarith
            subst hτ0
            refine ⟨A₁.length - 1, by omega, _,
              (ofArcs_att_left A₁ A₂ hfree hnd (by omega)).1, 1, hIcc1, ?_⟩
            rw [edgeDisk_one, Nat.sub_add_cancel hp]
          · have hτ1 : τ = 1 := by linarith
            subst hτ1
            refine ⟨A₁.length + 1 + 0, by omega, _,
              (ofArcs_att_right A₁ A₂ hfree hnd (by omega)).1, 0, hIcc0, ?_⟩
            rw [edgeDisk_one]
        · exact ⟨_, hl, _, (ofArcs_att_right A₁ A₂ hfree hnd hl').1, τ, hτ, rfl⟩
        · rw [(o5 τ hτ).1] at hx
          rcases habs hx with h | h
          · have hτ1 : τ = 1 := by linarith
            subst hτ1
            refine ⟨0, by omega, _, (ofArcs_att_left A₁ A₂ hfree hnd (by omega)).1, 0,
              hIcc0, ?_⟩
            rw [show A₁.length + A₂.length + 1 = G.m - 1 by omega]
            exact edgeDisk_last (by omega)
          · have hτ0 : τ = 0 := by linarith
            subst hτ0
            refine ⟨A₁.length + 1 + (A₂.length - 1), by omega, _,
              (ofArcs_att_right A₁ A₂ hfree hnd (by omega)).1, 1, hIcc1, ?_⟩
            rw [edgeDisk_one]
            congr 1
            omega
      · rintro ⟨l, hl, f, hf, τ, hτ, rfl⟩
        rcases ofArcs_att_cases A₁ A₂ hfree hnd hl with h | rfl | ⟨l', hl', rfl⟩ | rfl
        · rw [(o2 l h τ hτ).1]; norm_num
        · rw [ofArcs_att_top] at hf; cases hf
        · rw [(o3 l' hl' τ hτ).1]; norm_num
        · rw [ofArcs_att_bot] at hf; cases hf)
    (fun l hl f hf τ hτ s hs => by
      have hs1 : TopCat.diskBoundaryInclusion 1 s.1 = (H (edgeDisk G.m l τ)).1 :=
        congrArg Prod.fst hs
      have hs2 : s.2 = (H (edgeDisk G.m l τ)).2 := congrArg Prod.snd hs
      rcases ofArcs_att_cases A₁ A₂ hfree hnd hl with h | rfl | ⟨l', hl', rfl⟩ | rfl
      · obtain ⟨hatt, hflag⟩ := ofArcs_att_left A₁ A₂ hfree hnd h
        rw [hatt, Option.some.injEq] at hf
        subst hf
        rw [hflag]
        obtain ⟨hx, hy⟩ := o2 l h τ hτ
        have hs' : s = (bpt 1 (by norm_num), dmkc (c1 (H (edgeDisk G.m l τ)).2)) :=
          Prod.ext (eq_bpt_of_c1 (by norm_num) (by rw [hs1]; exact hx)) (by rw [dmkc_c1, hs2])
        have := harc₁ _ (c1_mem _) l h τ hτ hy
        rw [hs']
        exact this
      · rw [ofArcs_att_top] at hf; cases hf
      · obtain ⟨hatt, hflag⟩ := ofArcs_att_right A₁ A₂ hfree hnd hl'
        rw [hatt, Option.some.injEq] at hf
        subst hf
        rw [hflag]
        obtain ⟨hx, hy⟩ := o3 l' hl' τ hτ
        have hs' : s = (bpt (-1) (by norm_num),
            dmkc (c1 (H (edgeDisk G.m (A₁.length + 1 + l') τ)).2)) :=
          Prod.ext (eq_bpt_of_c1 (by norm_num) (by rw [hs1]; exact hx)) (by rw [dmkc_c1, hs2])
        have := harc₂ _ (c1_mem _) l' hl' τ hτ hy
        rw [hs']
        exact this
      · rw [ofArcs_att_bot] at hf; cases hf)
    (fun z => by
      rw [show (H z).2 ∈ range (TopCat.diskBoundaryInclusion (2 - 1)) ↔
        |c1 (H z).2| = 1 from mem_range_incl_one _]
      constructor
      · intro hy
        have hz : ‖(z : ℂ)‖ = 1 := (o1 z).2 (Or.inr hy)
        obtain ⟨l, hl, τ, hτ, rfl⟩ := exists_edgeDisk (m := G.m) (by omega) hz
        rcases ofArcs_att_cases A₁ A₂ hfree hnd hl with h | rfl | ⟨l', hl', rfl⟩ | rfl
        · obtain ⟨-, ha⟩ := o2 l h τ hτ
          rcases habs hy with hy' | hy'
          · rw [hy', S.ha1] at ha
            obtain ⟨hl1, rfl⟩ := nat_eq_of_add_eq hτ h ha.symm
            refine ⟨A₁.length, by omega, ofArcs_att_top A₁ A₂ hfree hnd, 0, hIcc0, ?_⟩
            rw [edgeDisk_one, hl1]
          · rw [hy', S.ha0] at ha
            obtain ⟨rfl, rfl⟩ := nat_eq_zero_of_add_eq hτ ha.symm
            refine ⟨A₁.length + A₂.length + 1, by omega, ofArcs_att_bot A₁ A₂ hfree hnd, 1,
              hIcc1, ?_⟩
            rw [show A₁.length + A₂.length + 1 = G.m - 1 by omega]
            exact (edgeDisk_last (by omega)).symm
        · exact ⟨_, hl, ofArcs_att_top A₁ A₂ hfree hnd, τ, hτ, rfl⟩
        · obtain ⟨-, hb⟩ := o3 l' hl' τ hτ
          rcases habs hy with hy' | hy'
          · rw [hy', S.hb0] at hb
            obtain ⟨rfl, rfl⟩ := nat_eq_zero_of_add_eq hτ hb.symm
            refine ⟨A₁.length, by omega, ofArcs_att_top A₁ A₂ hfree hnd, 1, hIcc1, ?_⟩
            rw [edgeDisk_one]
          · rw [hy', S.hb1] at hb
            obtain ⟨hl1, rfl⟩ := nat_eq_of_add_eq hτ hl' hb.symm
            refine ⟨A₁.length + A₂.length + 1, by omega, ofArcs_att_bot A₁ A₂ hfree hnd, 0,
              hIcc0, ?_⟩
            rw [edgeDisk_one]
            congr 1
            omega
        · exact ⟨_, hl, ofArcs_att_bot A₁ A₂ hfree hnd, τ, hτ, rfl⟩
      · rintro ⟨l, hl, hatt, τ, hτ, rfl⟩
        rcases ofArcs_att_cases A₁ A₂ hfree hnd hl with h | rfl | ⟨l', hl', rfl⟩ | rfl
        · rw [(ofArcs_att_left A₁ A₂ hfree hnd h).1] at hatt; cases hatt
        · rw [(o4 τ hτ).2]; norm_num
        · rw [(ofArcs_att_right A₁ A₂ hfree hnd hl').1] at hatt; cases hatt
        · rw [(o5 τ hτ).2]; norm_num)
    (fun f hf hfree' hsrc τ hτ s hs => by
      have hnot : ∀ x ∈ A₁ ++ A₂, x.1 ≠ f := fun x hx h =>
        ofArcs_src_ne_none A₁ A₂ hfree hnd hx (h ▸ hsrc)
      rw [show s.2 ∈ range (TopCat.diskBoundaryInclusion (2 - 1)) ↔ |c1 s.2| = 1 from
        mem_range_incl_one _]
      rcases eq_bpt s.1 with h | h
      · have hs' : s = (bpt 1 (by norm_num), dmkc (c1 s.2)) := Prod.ext h (by rw [dmkc_c1])
        rw [hs'] at hs
        exact hend₁ _ (c1_mem _) f hf hfree' hnot τ hτ hs
      · have hs' : s = (bpt (-1) (by norm_num), dmkc (c1 s.2)) := Prod.ext h (by rw [dmkc_c1])
        rw [hs'] at hs
        exact hend₂ _ (c1_mem _) f hf hfree' hnot τ hτ hs)
  refine ⟨⟨G.toComplex, Ψ, hΨB, fun o => ?_, bd hinj⟩⟩
  cases o with
  | none => change 2 ≤ G.m; omega
  | some j => exact M.two j

end Glue

end TopComb.Surface
