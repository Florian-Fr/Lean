module

public import TopComb.HW.FKTGeneric

@[expose] public section

/-!
# Step B of Weber's theorem: the induction over simplices (W0)

Weber's §6 (C. Weber, Comment. Math. Helv. 42 (1967) 1–27) proves
Step B (`FKTStmt`) by adding the simplices of `K` in order of increasing
dimension, keeping the union `|L|` of the earlier ones embedded. For a new simplex `σ`, the
simplices `τ` of `L` are treated in a fixed order: if `τ` is the first one with
`f(σ) ∩ f(τ) ≠ f(σ ∩ τ)`, Weber's Prop. 7 changes `f` so that the first such simplex comes later.

This file formalizes that bookkeeping. The geometric step is the statement `WeberProp7Stmt`,
taken as an explicit hypothesis:

* `Clean f σ τ`: `f(σ) ∩ f(τ) ⊆ f(σ ∩ τ)`. `WInv K f`: `f` is PL on `|K|`, injective on every
  face (nondegenerate) and maps disjoint faces to disjoint sets (almost embedding).
* `injOn_union_of_clean`: if `f` is injective on `|L|` and on `σ`,
  and `σ` is clean with every face of `L`, then `f` is injective on `|L| ∪ σ`.
* `WeberProp7Stmt n d`: Weber's Prop. 7. `WeberAddStmt n d`: one simplex is added.
* `weberAdd_of_prop7`: Prop. 7 for every bad simplex gives the addition of one simplex
  (induction over a rank of the faces of `L` that increases with the cardinality).
* `exists_plEmb_of_weberAdd`, `exists_plEmb_of_prop7`: the conclusion of `FKTStmt` from the
  addition step (induction over the faces of `K` in order of increasing cardinality).
* `mem_openFace_of_double`: in the situation of Prop. 7 the double pairs of `(σ, τ)` lie in the
  open faces and `σ ∩ τ ≠ ∅` (Weber's clean faces).
-/

noncomputable section

open Set Finset

namespace TopComb.HW

variable {N d : ℕ}

/-! ### Clean pairs and the invariant -/

/-- `σ` and `τ` meet cleanly under `f`: `f(σ) ∩ f(τ) ⊆ f(σ ∩ τ)`. -/
def Clean (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (σ τ : Finset (Fin (N + 1))) : Prop :=
  f '' face σ ∩ f '' face τ ⊆ f '' face (σ ∩ τ)

/-- Weber's invariant for Step B: `f` is PL on `|K|`, nondegenerate (injective on every face) and
an almost embedding (disjoint faces have disjoint images). -/
def WInv (K : Cx N) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : Prop :=
  IsPLOn K f ∧ (∀ σ ∈ K.faces, InjOn f (face σ)) ∧
    ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, Disjoint σ τ → Disjoint (f '' face σ) (f '' face τ)

/-- The union of the closed faces in `S`. -/
def spaceOf (S : Set (Finset (Fin (N + 1)))) : Set (Fin (N + 1) → ℝ) :=
  ⋃ τ ∈ S, face τ

/-- **R1.** If `f` is injective on `|L|` and on `σ`, and `σ` meets every face of `L` cleanly,
then `f` is injective on `|L| ∪ σ`. -/
theorem injOn_union_of_clean {S : Set (Finset (Fin (N + 1)))} {σ : Finset (Fin (N + 1))}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hσ : InjOn f (face σ)) (hS : InjOn f (spaceOf S))
    (hc : ∀ τ ∈ S, Clean f σ τ) : InjOn f (spaceOf S ∪ face σ) := by
  have key : ∀ x ∈ face σ, ∀ y ∈ spaceOf S, f x = f y → x = y := by
    intro x hx y hy hxy
    obtain ⟨τ, hτ, hyτ⟩ := mem_iUnion₂.1 hy
    obtain ⟨z, hz, hzx⟩ := hc τ hτ ⟨⟨x, hx, rfl⟩, ⟨y, hyτ, hxy.symm⟩⟩
    have hzσ : z ∈ face σ := ⟨hz.1, hz.2.trans Finset.inter_subset_left⟩
    have hzτ : z ∈ face τ := ⟨hz.1, hz.2.trans Finset.inter_subset_right⟩
    have h1 : z = x := hσ hzσ hx hzx
    have h2 : z = y := hS (mem_iUnion₂.2 ⟨τ, hτ, hzτ⟩) hy (hzx.trans hxy)
    exact h1.symm.trans h2
  rintro x (hx | hx) y (hy | hy) hxy
  · exact hS hx hy hxy
  · exact (key y hy x hx hxy.symm).symm
  · exact key x hx y hy hxy
  · exact hσ hx hy hxy

/-! ### The statements -/

/-- **Weber's Prop. 7** (one step of Step B, [We67, §6]). Let `K` be a complex of dimension
`≤ n`, `S` the faces of a subcomplex `L` that contains all faces of `K` of smaller cardinality than
a face `σ ∉ S` (so `L ∪ {σ}` is a subcomplex), and `rank` an order of the faces of `L` (injective,
increasing along proper inclusion). Let `f` satisfy Weber's invariant and be injective on `|L|`,
and let `τ ∈ S` be the first face, in the order `rank`, that does not meet `σ` cleanly. Then `f`
can be changed, keeping the invariant and the injectivity on `|L|`, so that every face of rank at
most `rank τ` meets `σ` cleanly. -/
def WeberProp7Stmt (n d : ℕ) : Prop :=
  ∀ (N : ℕ) (K : Cx N), (∀ τ ∈ K.faces, #τ ≤ n + 1) →
  ∀ (S : Set (Finset (Fin (N + 1)))) (σ : Finset (Fin (N + 1))), S ⊆ K.faces → σ ∈ K.faces →
    σ ∉ S → (∀ τ ∈ K.faces, #τ < #σ → τ ∈ S) → (∀ τ ∈ S, ∀ τ' ⊆ τ, τ'.Nonempty → τ' ∈ S) →
  ∀ rank : Finset (Fin (N + 1)) → ℕ, InjOn rank S →
    (∀ τ ∈ S, ∀ τ' ∈ S, τ' ⊂ τ → rank τ' < rank τ) →
  ∀ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, WInv K f → InjOn f (spaceOf S) →
  ∀ τ ∈ S, ¬ Clean f σ τ → (∀ τ' ∈ S, rank τ' < rank τ → Clean f σ τ') →
    ∃ f' : (Fin (N + 1) → ℝ) → Fin d → ℝ, WInv K f' ∧ InjOn f' (spaceOf S) ∧
      ∀ τ' ∈ S, rank τ' ≤ rank τ → Clean f' σ τ'

/-- **Adding one simplex** (Weber's induction step). With `S` and `σ` as in `WeberProp7Stmt`,
a map with Weber's invariant, injective on `|L|`, can be changed to one injective on `|L| ∪ σ`. -/
def WeberAddStmt (n d : ℕ) : Prop :=
  ∀ (N : ℕ) (K : Cx N), (∀ τ ∈ K.faces, #τ ≤ n + 1) →
  ∀ (S : Set (Finset (Fin (N + 1)))) (σ : Finset (Fin (N + 1))), S ⊆ K.faces → σ ∈ K.faces →
    σ ∉ S → (∀ τ ∈ K.faces, #τ < #σ → τ ∈ S) → (∀ τ ∈ S, ∀ τ' ⊆ τ, τ'.Nonempty → τ' ∈ S) →
  ∀ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, WInv K f → InjOn f (spaceOf S) →
    ∃ f' : (Fin (N + 1) → ℝ) → Fin d → ℝ, WInv K f' ∧ InjOn f' (spaceOf S ∪ face σ)

/-! ### Prop. 7 gives the addition step -/

/-- A rank of the finsets of `Fin (N + 1)`, increasing with the cardinality and injective. -/
def cardRank (τ : Finset (Fin (N + 1))) : ℕ :=
  #τ * Fintype.card (Finset (Fin (N + 1))) + (Fintype.equivFin (Finset (Fin (N + 1))) τ : ℕ)

theorem cardRank_lt_of_card_lt {τ τ' : Finset (Fin (N + 1))} (h : #τ' < #τ) :
    cardRank τ' < cardRank τ := by
  unfold cardRank
  have h1 := (Fintype.equivFin (Finset (Fin (N + 1))) τ').isLt
  have h2 : (#τ' + 1) * Fintype.card (Finset (Fin (N + 1))) ≤
      #τ * Fintype.card (Finset (Fin (N + 1))) := Nat.mul_le_mul_right _ h
  rw [add_mul, one_mul] at h2
  omega

theorem cardRank_injective : Function.Injective (cardRank (N := N)) := by
  intro τ τ' h
  rcases lt_trichotomy #τ #τ' with hc | hc | hc
  · exact absurd h (cardRank_lt_of_card_lt hc).ne
  · unfold cardRank at h
    rw [hc] at h
    exact (Fintype.equivFin _).injective (Fin.ext (by omega))
  · exact absurd h (cardRank_lt_of_card_lt hc).ne'

theorem cardRank_lt_bound (τ : Finset (Fin (N + 1))) :
    cardRank τ < (N + 2) * Fintype.card (Finset (Fin (N + 1))) := by
  unfold cardRank
  have h1 := (Fintype.equivFin (Finset (Fin (N + 1))) τ).isLt
  have h2 : #τ ≤ N + 1 := by simpa using Finset.card_le_univ τ
  have h3 : (#τ + 1) * Fintype.card (Finset (Fin (N + 1))) ≤
      (N + 2) * Fintype.card (Finset (Fin (N + 1))) := Nat.mul_le_mul_right _ (by omega)
  rw [add_mul, one_mul] at h3
  omega

/-- **Prop. 7 gives the addition of one simplex.** -/
theorem weberAdd_of_prop7 {n d : ℕ} (h7 : WeberProp7Stmt n d) : WeberAddStmt n d := by
  intro N K hK S σ hSK hσK hσS hlow hdown f hf hfS
  have hrank_inj : InjOn (cardRank (N := N)) S := cardRank_injective.injOn
  have hrank_mono : ∀ τ ∈ S, ∀ τ' ∈ S, τ' ⊂ τ → cardRank τ' < cardRank τ :=
    fun τ _ τ' _ h => cardRank_lt_of_card_lt (Finset.card_lt_card h)
  -- after `k` steps every face of rank `< k` is clean
  have claim : ∀ k : ℕ, ∃ g : (Fin (N + 1) → ℝ) → Fin d → ℝ, WInv K g ∧ InjOn g (spaceOf S) ∧
      ∀ τ ∈ S, cardRank τ < k → Clean g σ τ := by
    intro k
    induction k with
    | zero => exact ⟨f, hf, hfS, fun τ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨g, hg, hgS, hgc⟩ := ih
      by_cases hbad : ∃ τ ∈ S, cardRank τ = k ∧ ¬ Clean g σ τ
      · obtain ⟨τ, hτS, hτk, hτc⟩ := hbad
        obtain ⟨g', hg', hg'S, hg'c⟩ := h7 N K hK S σ hSK hσK hσS hlow hdown cardRank
          hrank_inj hrank_mono g hg hgS τ hτS hτc fun τ' hτ' hlt => hgc τ' hτ' (hτk ▸ hlt)
        exact ⟨g', hg', hg'S, fun τ' hτ' hlt => hg'c τ' hτ' (by omega)⟩
      · refine ⟨g, hg, hgS, fun τ hτ hlt => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt | heq
        · exact hgc τ hτ hlt
        · by_contra hc
          exact hbad ⟨τ, hτ, heq, hc⟩
  obtain ⟨g, hg, hgS, hgc⟩ := claim ((N + 2) * Fintype.card (Finset (Fin (N + 1))))
  exact ⟨g, hg, injOn_union_of_clean (hg.2.1 σ hσK) hgS fun τ hτ =>
    hgc τ hτ (cardRank_lt_bound τ)⟩

/-! ### The addition step gives `FKTStmt` -/

/-- **Step B from the addition step.** The conclusion of `FKTStmt n d`
follows from `WeberAddStmt n d`: add the faces of `K` in order of increasing cardinality. -/
theorem exists_plEmb_of_weberAdd {n d : ℕ} (hadd : WeberAddStmt n d) {N : ℕ} (K : Cx N)
    (hK : ∀ τ ∈ K.faces, #τ ≤ n + 1) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hfPL : IsPLOn K f)
    (hnd : ∀ σ ∈ K.faces, InjOn f (face σ))
    (hae : ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, Disjoint σ τ → Disjoint (f '' face σ) (f '' face τ)) :
    ∃ f' : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsPLOn K f' ∧ InjOn f' K.space := by
  classical
  have hf : WInv K f := ⟨hfPL, hnd, hae⟩
  -- `Init T`: `T` consists of faces of `K` and contains every face of `K` of smaller cardinality
  -- than one of its members
  let Init : Finset (Finset (Fin (N + 1))) → Prop := fun T =>
    (↑T : Set (Finset (Fin (N + 1)))) ⊆ K.faces ∧
      ∀ τ ∈ T, ∀ τ' ∈ K.faces, #τ' < #τ → τ' ∈ T
  have claim : ∀ k : ℕ, ∀ T : Finset (Finset (Fin (N + 1))), #T = k → Init T →
      ∃ g : (Fin (N + 1) → ℝ) → Fin d → ℝ, WInv K g ∧ InjOn g (spaceOf ↑T) := by
    intro k
    induction k with
    | zero =>
      intro T hT _
      rw [Finset.card_eq_zero.1 hT]
      refine ⟨f, hf, ?_⟩
      simp [spaceOf]
    | succ k ih =>
      intro T hT hInit
      have hne : T.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨σ, hσT, hσmax⟩ := Finset.exists_max_image T Finset.card hne
      set T' := T.erase σ
      have hT' : #T' = k := by rw [Finset.card_erase_of_mem hσT]; omega
      have hσK : σ ∈ K.faces := hInit.1 hσT
      have hInit' : Init T' := by
        refine ⟨fun τ hτ => hInit.1 (Finset.mem_of_mem_erase hτ), fun τ hτ τ' hτ' hlt => ?_⟩
        have hτT := Finset.mem_of_mem_erase hτ
        refine Finset.mem_erase.2 ⟨fun h => ?_, hInit.2 τ hτT τ' hτ' hlt⟩
        have := hσmax τ hτT
        rw [h] at hlt
        omega
      obtain ⟨g, hg, hgT'⟩ := ih T' hT' hInit'
      have hlow : ∀ τ ∈ K.faces, #τ < #σ → τ ∈ (↑T' : Set (Finset (Fin (N + 1)))) := by
        intro τ hτ hlt
        exact Finset.mem_erase.2 ⟨fun h => by rw [h] at hlt; omega, hInit.2 σ hσT τ hτ hlt⟩
      have hdown : ∀ τ ∈ (↑T' : Set (Finset (Fin (N + 1)))), ∀ τ' ⊆ τ, τ'.Nonempty →
          τ' ∈ (↑T' : Set (Finset (Fin (N + 1)))) := by
        intro τ hτ τ' hsub hne'
        rcases hsub.eq_or_ssubset with rfl | hss
        · exact hτ
        · exact hInit'.2 τ hτ τ' (K.down_closed τ (hInit'.1 hτ) τ' hsub hne')
            (Finset.card_lt_card hss)
      obtain ⟨g', hg', hg'inj⟩ := hadd N K hK ↑T' σ hInit'.1 hσK
        (fun h => by simp [T'] at h) hlow hdown g hg hgT'
      refine ⟨g', hg', hg'inj.mono ?_⟩
      intro x hx
      obtain ⟨τ, hτ, hxτ⟩ := mem_iUnion₂.1 hx
      by_cases h : τ = σ
      · exact Or.inr (h ▸ hxτ)
      · exact Or.inl (mem_iUnion₂.2 ⟨τ, Finset.mem_erase.2 ⟨h, hτ⟩, hxτ⟩)
  have hfin : K.faces.Finite := Set.toFinite _
  obtain ⟨g, hg, hginj⟩ := claim _ hfin.toFinset rfl
    ⟨fun τ hτ => hfin.mem_toFinset.1 hτ, fun τ _ τ' hτ' _ => hfin.mem_toFinset.2 hτ'⟩
  refine ⟨g, hg.1, hginj.mono ?_⟩
  rw [Cx.space_eq_biUnion]
  intro x hx
  obtain ⟨τ, hτ, hxτ⟩ := mem_iUnion₂.1 hx
  exact mem_iUnion₂.2 ⟨τ, hfin.mem_toFinset.2 hτ, hxτ⟩

/-- **Step B from Weber's Prop. 7.** The conclusion of `FKTStmt n d`
follows from `WeberProp7Stmt n d`. -/
theorem exists_plEmb_of_prop7 {n d : ℕ} (h7 : WeberProp7Stmt n d) {N : ℕ} (K : Cx N)
    (hK : ∀ τ ∈ K.faces, #τ ≤ n + 1) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hfPL : IsPLOn K f)
    (hnd : ∀ σ ∈ K.faces, InjOn f (face σ))
    (hae : ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, Disjoint σ τ → Disjoint (f '' face σ) (f '' face τ)) :
    ∃ f' : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsPLOn K f' ∧ InjOn f' K.space :=
  exists_plEmb_of_weberAdd (weberAdd_of_prop7 h7) K hK f hfPL hnd hae


/-! ### Clean faces -/

/-- **Clean faces** (Weber, §6): under the hypotheses of `WeberProp7Stmt` (`τ` the first face of
`L` in the order `rank` that meets `σ` badly), every double pair `x ∈ σ`, `y ∈ τ`, `x ≠ y`,
`f x = f y`, lies in the open faces, and `σ ∩ τ ≠ ∅`. So the double set of `(σ, τ)` accumulates
only on the common face. -/
theorem mem_openFace_of_double {K : Cx N} {S : Set (Finset (Fin (N + 1)))}
    {σ τ : Finset (Fin (N + 1))} (hSK : S ⊆ K.faces) (hσK : σ ∈ K.faces) (hσS : σ ∉ S)
    (hlow : ∀ τ ∈ K.faces, #τ < #σ → τ ∈ S) (hdown : ∀ τ ∈ S, ∀ τ' ⊆ τ, τ'.Nonempty → τ' ∈ S)
    {rank : Finset (Fin (N + 1)) → ℕ} (hmono : ∀ τ ∈ S, ∀ τ' ∈ S, τ' ⊂ τ → rank τ' < rank τ)
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : WInv K f) (hfS : InjOn f (spaceOf S))
    (hτS : τ ∈ S) (hfirst : ∀ τ' ∈ S, rank τ' < rank τ → Clean f σ τ')
    {x y : Fin (N + 1) → ℝ} (hx : x ∈ face σ) (hy : y ∈ face τ) (hxy : f x = f y) (hne : x ≠ y) :
    x ∈ openFace σ ∧ y ∈ openFace τ ∧ (σ ∩ τ).Nonempty := by
  have hyS : y ∈ spaceOf S := mem_iUnion₂.2 ⟨τ, hτS, hy⟩
  have hsuppne : ∀ z ∈ Simplex N, (supp z).Nonempty := by
    intro z hz
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : ∑ v, z v = 0 := Finset.sum_eq_zero fun v _ => by
      by_contra hv
      have : v ∈ supp z := Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
      simp [h] at this
    rw [hz.2] at this
    exact one_ne_zero this
  have hxσ : supp x = σ := by
    by_contra hneq
    have hss : supp x ⊂ σ := Finset.ssubset_iff_subset_ne.2 ⟨hx.2, hneq⟩
    have hmem : supp x ∈ S := hlow _ (K.down_closed σ hσK _ hss.subset (hsuppne x hx.1))
      (Finset.card_lt_card hss)
    exact hne (hfS (mem_iUnion₂.2 ⟨supp x, hmem, ⟨hx.1, le_rfl⟩⟩) hyS hxy)
  refine ⟨⟨hx.1, hxσ⟩, ⟨hy.1, ?_⟩, ?_⟩
  · by_contra hneq
    have hss : supp y ⊂ τ := Finset.ssubset_iff_subset_ne.2 ⟨hy.2, hneq⟩
    have hmem : supp y ∈ S := hdown τ hτS _ hss.subset (hsuppne y hy.1)
    obtain ⟨z, hz, hzx⟩ := hfirst _ hmem (hmono τ hτS _ hmem hss)
      ⟨⟨x, hx, rfl⟩, ⟨y, ⟨hy.1, le_rfl⟩, hxy.symm⟩⟩
    have hzσ : z ∈ face σ := ⟨hz.1, hz.2.trans Finset.inter_subset_left⟩
    have hzx' : z = x := hf.2.1 σ hσK hzσ hx hzx
    subst hzx'
    have hsub : σ ⊆ supp y := by
      rw [← hxσ]; exact hz.2.trans Finset.inter_subset_right
    exact hσS (hdown _ hmem σ hsub (hxσ ▸ hsuppne _ hx.1))
  · by_contra hdis
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hdis
    exact Set.disjoint_left.1 (hf.2.2 σ hσK τ (hSK hτS) hdis) ⟨x, hx, rfl⟩ ⟨y, hy, hxy.symm⟩

end TopComb.HW
