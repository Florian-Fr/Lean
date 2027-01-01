module

public import TopComb.TverbergCounts.BoxCriterion
public import TopComb.TverbergCounts.DifferenceComplexes

/-!
# Tverberg partitions with difference constraints

Let `r = k q + s` with a prime power `q = p^α`, `α ≥ 1`, and `k ≥ 1`, and let the parts of Tverberg
partitions be indexed by `Λ = (𝔽_p^α × [k]) ⊔ {∞_1, …, ∞_s}`. Let `M` be an oriented matching on the
vertices of `Δ_n`, `n ≥ N = (d + 1)(r - 1)`, and for `e ∈ M` let `Γ_e ⊆ 𝔽_p^α` be a set whose
differences generate `𝔽_p^α`. The difference complex of these data satisfies the assumptions of the
`G`-box criterion, and so every affine map `Δ_n → ℝ^d` has a Tverberg partition whose faces contain
all vertices and such that for `e = (v, v') ∈ M` the label of `v'` minus the label of `v` lies in
`Γ_e`, unless `v` or `v'` lies in one of the faces `F_{∞_l}`.

* `TopComb.TverbergCounts.differenceComplex`: difference complexes;
* `TopComb.TverbergCounts.smul_mem_differenceComplex`,
  `TopComb.TverbergCounts.exists_allowed`,
  `TopComb.TverbergCounts.isAcyclicBelow_differenceComplex`: Proposition 4.2 of arXiv:2610.32086;
* `TopComb.TverbergCounts.exists_isGood_fits`: the partitions as labelings of the vertices, with a
  set of allowed differences for every pair;
* `TopComb.TverbergCounts.exists_tverbergPartition_sub_mem`: **Theorem 1.7 of arXiv:2610.32086**;
* `TopComb.TverbergCounts.exists_tverbergPartition_sub_mem_of_continuousOn`: the theorem for
  continuous maps if `r = q`.
-/

@[expose] public section

noncomputable section

open Finset TauCeti
open scoped Pointwise

namespace TopComb.TverbergCounts

open Nerve HellCounting

variable {n d p α k s : ℕ}

/-! ### The graphs of allowed differences -/

section Allowed

variable {Γ : Set (Fin α → ZMod p)}

@[simp] theorem allowed_inl_inl {u u' : Fin α → ZMod p} {i i' : Fin k} :
    Allowed (s := s) Γ (.inl (u, i)) (.inl (u', i')) ↔ u' - u ∈ Γ := by
  refine ⟨fun h => h _ _ _ _ rfl rfl, ?_⟩
  rintro h v j v' j' hv hv'
  cases hv
  cases hv'
  exact h

@[simp] theorem allowed_inr_left (l : Fin s) (c : Label p α k s) : Allowed Γ (.inr l) c :=
  fun _ _ _ _ h => nomatch h

@[simp] theorem allowed_inr_right (l : Fin s) (c : Label p α k s) : Allowed Γ c (.inr l) :=
  fun _ _ _ _ _ h => nomatch h

/-- The relation `R_Γ` is invariant under translations. -/
theorem Allowed.translate {c c' : Label p α k s} (h : Allowed Γ c c') (g : Fin α → ZMod p) :
    Allowed Γ (translate g c) (translate g c') := by
  rcases c with ⟨u, i⟩ | l
  · rcases c' with ⟨u', i'⟩ | l'
    · rw [allowed_inl_inl] at h
      rw [translate_inl, translate_inl, allowed_inl_inl]
      rwa [add_sub_add_right_eq_sub]
    · exact allowed_inr_right l' _
  · exact allowed_inr_left l _

theorem nonempty_of_closure_sub [Fact p.Prime] (hα : 1 ≤ α)
    (hΓ : AddSubgroup.closure (Γ - Γ) = ⊤) : Γ.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  subst h
  rw [Set.empty_sub, AddSubgroup.closure_empty] at hΓ
  have : Nonempty (Fin α) := ⟨⟨0, hα⟩⟩
  exact bot_ne_top hΓ

/-- Let `S` be a nonempty union of blocks and fixed labels and `Γ` a nonempty set. For every label
`c` there are `c', c'' ∈ S` with `(c, c') ∈ R_Γ` and `(c'', c) ∈ R_Γ` (Proposition 4.2 (2) of
arXiv:2610.32086). -/
theorem exists_allowed (hΓ : Γ.Nonempty) {S : Set (Label p α k s)} (hS : S.Nonempty)
    (hS' : ∀ g, ∀ c ∈ S, translate g c ∈ S) (c : Label p α k s) :
    (∃ c' ∈ S, Allowed Γ c c') ∧ ∃ c'' ∈ S, Allowed Γ c'' c := by
  obtain ⟨c₀, hc₀⟩ := hS
  obtain ⟨h, hh⟩ := hΓ
  rcases c with ⟨u, i⟩ | l
  · rcases c₀ with ⟨u₀, i₀⟩ | l₀
    · refine ⟨⟨_, hS' (u + h - u₀) _ hc₀, ?_⟩, _, hS' (u - h - u₀) _ hc₀, ?_⟩
      · rw [translate_inl, allowed_inl_inl]
        convert hh using 1
        abel
      · rw [translate_inl, allowed_inl_inl]
        convert hh using 1
        abel
    · exact ⟨⟨_, hc₀, allowed_inr_right _ _⟩, _, hc₀, allowed_inr_left _ _⟩
  · exact ⟨⟨_, hc₀, allowed_inr_left _ _⟩, _, hc₀, allowed_inr_right _ _⟩

/-- Two labels in `S` are joined by a path in the bipartite graph `R_Γ[S, S']` if the differences of
`Γ` generate `𝔽_p^α` and `S`, `S'` are nonempty unions of blocks and fixed labels. The steps of the
path are pairs of labels in `S` with a common neighbour in `S'`. -/
theorem reflTransGen_allowed (hne : Γ.Nonempty) (hΓ : AddSubgroup.closure (Γ - Γ) = ⊤)
    {S S' : Set (Label p α k s)} (hS : ∀ g, ∀ c ∈ S, translate g c ∈ S) (hS0 : S'.Nonempty)
    (hS' : ∀ g, ∀ c ∈ S', translate g c ∈ S') {a b : Label p α k s} (ha : a ∈ S) (hb : b ∈ S) :
    Relation.ReflTransGen
      (fun a b => a ∈ S ∧ b ∈ S ∧ ∃ c' ∈ S', Allowed Γ a c' ∧ Allowed Γ b c') a b := by
  set E : Label p α k s → Label p α k s → Prop :=
    fun a b => a ∈ S ∧ b ∈ S ∧ ∃ c' ∈ S', Allowed Γ a c' ∧ Allowed Γ b c'
  have hE : Std.Symm E := ⟨fun a b ⟨h1, h2, c', h3, h4, h5⟩ => ⟨h2, h1, c', h3, h5, h4⟩⟩
  rcases a with ⟨u, i⟩ | l
  swap
  · obtain ⟨c', hc', h⟩ := (exists_allowed hne hS0 hS' b).1
    exact .single ⟨ha, hb, c', hc', allowed_inr_left _ _, h⟩
  rcases b with ⟨v, j⟩ | l
  swap
  · obtain ⟨c', hc', h⟩ := (exists_allowed hne hS0 hS' (.inl (u, i))).1
    exact .single ⟨ha, hb, c', hc', h, allowed_inr_left _ _⟩
  have hmem {w : Fin α → ZMod p} {i₁ : Fin k} (h : Sum.inl (w, i₁) ∈ S) (w' : Fin α → ZMod p) :
      Sum.inl (w', i₁) ∈ S := by
    have := hS (w' - w) _ h
    rwa [translate_inl, add_sub_cancel] at this
  -- one step, for a difference of two elements of `Γ`
  have hstep {g g' : Fin α → ZMod p} (hg : g ∈ Γ) (hg' : g' ∈ Γ) (w : Fin α → ZMod p)
      {i₁ i₂ : Fin k} (h₁ : Sum.inl (w, i₁) ∈ S) (h₂ : Sum.inl (w, i₂) ∈ S) :
      E (.inl (w, i₁)) (.inl (w + (g - g'), i₂)) := by
    obtain ⟨c₀, hc₀⟩ := hS0
    refine ⟨h₁, hmem h₂ _, ?_⟩
    rcases c₀ with ⟨u₀, i₀⟩ | l₀
    · refine ⟨_, hS' (w + g - u₀) _ hc₀, ?_, ?_⟩
      · rw [translate_inl, allowed_inl_inl]
        convert hg using 1
        abel
      · rw [translate_inl, allowed_inl_inl]
        convert hg' using 1
        abel
    · exact ⟨_, hc₀, allowed_inr_right _ _, allowed_inr_right _ _⟩
  have hpath (w : Fin α → ZMod p) : ∀ x : Fin α → ZMod p,
      Relation.ReflTransGen E (.inl (x, i)) (.inl (x + w, i)) := by
    have hw : w ∈ AddSubgroup.closure (Γ - Γ) := hΓ ▸ AddSubgroup.mem_top w
    induction hw using AddSubgroup.closure_induction with
    | mem w hw =>
      obtain ⟨g, hg, g', hg', rfl⟩ := Set.mem_sub.1 hw
      exact fun x => .single (hstep hg hg' x (hmem ha x) (hmem ha x))
    | zero =>
      intro x
      rw [add_zero]
    | add w w' _ _ h h' =>
      intro x
      rw [← add_assoc]
      exact (h x).trans (h' (x + w))
    | neg w _ h =>
      intro x
      have := h (x + -w)
      rw [neg_add_cancel_right] at this
      exact Relation.ReflTransGen.stdSymm.symm _ _ this
  obtain ⟨g, hg⟩ := hne
  have h1 := hpath (v - u) u
  rw [add_sub_cancel] at h1
  have h2 := hstep hg hg v (hmem ha v) (hmem hb v)
  rw [sub_self, add_zero] at h2
  exact h1.tail h2

end Allowed

/-! ### Difference complexes -/

variable {M : Finset (Fin (n + 1) × Fin (n + 1))}

/-- The **difference complex** of an oriented matching `M` and of sets `Γ_e ⊆ 𝔽_p^α`, `e ∈ M`, of
allowed differences: the faces `J` of the deleted join such that for every pair `e = (v, v')` the
labels `c` of `v` and `c'` of `v'` in `J` satisfy `(c, c') ∈ R_{Γ_e}` (Definition 4.1 of
arXiv:2610.32086). -/
def differenceComplex (k s : ℕ) (Γ : M → Set (Fin α → ZMod p)) :
    PreAbstractSimplicialComplex (Vertex n (Label p α k s)) :=
  relationComplex fun e => Allowed (Γ e)

/-- Difference complexes are invariant under the translations, Proposition 4.2 (1) of
arXiv:2610.32086. -/
theorem smul_mem_differenceComplex (Γ : M → Set (Fin α → ZMod p))
    (g : Multiplicative (Fin α → ZMod p)) {σ : Finset (Vertex n (Label p α k s))}
    (hσ : σ ∈ differenceComplex k s Γ) :
    σ.map ⟨(g • ·), MulAction.injective g⟩ ∈ differenceComplex k s Γ := by
  have hmem {j : Fin (n + 1)} {c : Label p α k s}
      (h : ⟨j, c⟩ ∈ σ.map ⟨(g • ·), MulAction.injective g⟩) : ∃ c₀, ⟨j, c₀⟩ ∈ σ ∧ g • c₀ = c := by
    obtain ⟨⟨i, c₀⟩, hc₀, h⟩ := Finset.mem_map.1 h
    cases h
    exact ⟨c₀, hc₀, rfl⟩
  have h1 := mem_indexedJoin_iff_labels.1 hσ.1
  refine ⟨mem_indexedJoin_iff_labels.2 ⟨h1.1.map, fun j c c' hc hc' => ?_⟩, fun e c c' hc hc' => ?_⟩
  · obtain ⟨c₀, h₀, rfl⟩ := hmem hc
    obtain ⟨c₀', h₀', rfl⟩ := hmem hc'
    rw [h1.2 j _ _ h₀ h₀']
  · obtain ⟨c₀, h₀, rfl⟩ := hmem hc
    obtain ⟨c₀', h₀', rfl⟩ := hmem hc'
    exact (hσ.2 e _ _ h₀ h₀').translate g.toAdd

variable [Fact p.Prime]

section Box

variable {Γ : M → Set (Fin α → ZMod p)} {U : Set (Vertex n (Label p α k s))}

theorem translate_mem_of_isBox (hU : IsBox (Multiplicative (Fin α → ZMod p)) U) (j : Fin (n + 1))
    (g : Fin α → ZMod p) (c : Label p α k s) (hc : c ∈ {c | (⟨j, c⟩ : Vertex n _) ∈ U}) :
    translate g c ∈ {c | (⟨j, c⟩ : Vertex n _) ∈ U} :=
  (hU j).2 (Multiplicative.ofAdd g) c hc

theorem hasNeighbours_of_isBox (hα : 1 ≤ α) (hΓ : ∀ e, AddSubgroup.closure (Γ e - Γ e) = ⊤)
    (hU : IsBox (Multiplicative (Fin α → ZMod p)) U) :
    HasNeighbours (fun e => Allowed (Γ e)) U where
  nonempty j := (hU j).1
  right e c _ := by
    obtain ⟨c', h1, h2⟩ := (exists_allowed (nonempty_of_closure_sub hα (hΓ e))
      (S := {c | (⟨e.1.2, c⟩ : Vertex n _) ∈ U}) (hU _).1 (translate_mem_of_isBox hU _) c).1
    exact ⟨c', h1, h2⟩
  left e c _ := by
    obtain ⟨c', h1, h2⟩ := (exists_allowed (nonempty_of_closure_sub hα (hΓ e))
      (S := {c | (⟨e.1.1, c⟩ : Vertex n _) ∈ U}) (hU _).1 (translate_mem_of_isBox hU _) c).2
    exact ⟨c', h1, h2⟩

theorem hasPaths_of_isBox (hα : 1 ≤ α) (hΓ : ∀ e, AddSubgroup.closure (Γ e - Γ e) = ⊤)
    (hU : IsBox (Multiplicative (Fin α → ZMod p)) U) : HasPaths (fun e => Allowed (Γ e)) U :=
  fun e _ _ ha hb => reflTransGen_allowed (nonempty_of_closure_sub hα (hΓ e)) (hΓ e)
    (S := {c | (⟨e.1.1, c⟩ : Vertex n _) ∈ U}) (S' := {c | (⟨e.1.2, c⟩ : Vertex n _) ∈ U})
    (translate_mem_of_isBox hU _) (hU _).1 (translate_mem_of_isBox hU _) ha hb

/-- **Difference complexes are top-concentrated**, Proposition 4.2 (3) of arXiv:2610.32086. If the
differences of every set `Γ_e` generate `𝔽_p^α`, `α ≥ 1`, and `U` is a `G`-box, then the induced
subcomplex `L[U]` of the difference complex `L` has dimension `n`, and its reduced homology groups
vanish in the degrees below `n`. -/
theorem isAcyclicBelow_differenceComplex (hM : IsOrientedMatching M) (hα : 1 ≤ α)
    (hΓ : ∀ e, AddSubgroup.closure (Γ e - Γ e) = ⊤)
    (hU : IsBox (Multiplicative (Fin α → ZMod p)) U) (F : Type*) [Field F] :
    IsAcyclicBelow F (fullSub (differenceComplex k s Γ) U) (n + 1) ∧
      (∃ σ ∈ fullSub (differenceComplex k s Γ) U, #σ = n + 1) ∧
        ∀ σ ∈ fullSub (differenceComplex k s Γ) U, #σ ≤ n + 1 :=
  ⟨isAcyclicBelow_relationComplex F hM (hasNeighbours_of_isBox hα hΓ hU)
    (hasPaths_of_isBox hα hΓ hU), exists_card_eq_and_card_le hM (hasNeighbours_of_isBox hα hΓ hU)⟩

end Box

/-- The set of all vertices is a `G`-box if there is a label. -/
theorem isBox_univ {G Λ : Type} [Group G] [MulAction G Λ] [Nonempty Λ] :
    IsBox G (Set.univ : Set (Vertex n Λ)) :=
  fun _ => ⟨⟨Classical.arbitrary Λ, trivial⟩, fun _ _ _ => trivial⟩

/-! ### Tverberg partitions with difference constraints -/

section Partitions

variable {Γ : M → Set (Fin α → ZMod p)}

/-- A Tverberg face in the difference complex extends to a labeling of all vertices. -/
theorem exists_isGood_fits_of_isTverbergFace (hM : IsOrientedMatching M) (hα : 1 ≤ α) (hk : 1 ≤ k)
    (hΓ : ∀ e, AddSubgroup.closure (Γ e - Γ e) = ⊤) {f : (Fin (n + 1) → ℝ) → Fin d → ℝ}
    (h : ∃ σ ∈ differenceComplex k s Γ, IsTverbergFace f σ) :
    ∃ J : Fin (n + 1) → Label p α k s, IsGood f J ∧ Fits Γ J := by
  obtain ⟨σ, hσ, hT⟩ := h
  have : Nonempty (Label p α k s) := ⟨.inl (0, ⟨0, hk⟩)⟩
  obtain ⟨J, hJ, hJσ, -⟩ := exists_labeling_extending hM
    (hasNeighbours_of_isBox (k := k) (s := s) hα hΓ isBox_univ)
    (σ := σ) (by rw [fullSub_univ]; exact hσ)
  refine ⟨J, Set.Nonempty.mono (Set.iInter_mono fun c => Set.image_mono
    (face_mono fun j hj => ?_)) hT, hJ⟩
  exact mem_filter.2 ⟨mem_univ _, hJσ _ (mem_labelFace.1 hj)⟩

theorem two_le_card_label {r : ℕ} (hr : 2 ≤ r) (h : r = k * p ^ α + s) :
    2 ≤ Fintype.card (Label p α k s) := by
  rwa [card_label, ← h]

theorem multiplicative_pow_eq_one (g : Multiplicative (Fin α → ZMod p)) : g ^ p = 1 := by
  refine Multiplicative.toAdd.injective (funext fun i => ?_)
  rw [toAdd_pow, toAdd_one, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]

/-- **Tverberg partitions with a set of allowed differences for every pair.** Let `d ≥ 1`, `r ≥ 2`,
`r = k p^α + s` with `p` prime, `α ≥ 1`, `k ≥ 1`, and `n ≥ (d + 1)(r - 1)`. Let `M` be an oriented
matching on the vertices of `Δ_n` and let `Γ_e ⊆ 𝔽_p^α`, `e ∈ M`, be sets whose differences generate
`𝔽_p^α`. Every affine map `a : Δ_n → ℝ^d` has a labeling `J` of the vertices by the `r` labels such
that the images of the faces with the vertex sets `J⁻¹(c)` have a common point and such that `J`
satisfies the constraints given by the sets `Γ_e`. -/
theorem exists_isGood_fits {r : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hα : 1 ≤ α) (hk : 1 ≤ k)
    (hrk : r = k * p ^ α + s) (hn : (d + 1) * (r - 1) ≤ n)
    (a : (Fin (n + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) (hM : IsOrientedMatching M)
    (hΓ : ∀ e, AddSubgroup.closure (Γ e - Γ e) = ⊤) :
    ∃ J : Fin (n + 1) → Label p α k s, IsGood a J ∧ Fits Γ J := by
  have : Nonempty (Label p α k s) := ⟨.inl (0, ⟨0, hk⟩)⟩
  have hcard : Fintype.card (Label p α k s) = r := by rw [card_label, ← hrk]
  have hbox (U : Set (Vertex n (Label p α k s)))
      (hU : IsBox (Multiplicative (Fin α → ZMod p)) U) :=
    (isAcyclicBelow_differenceComplex (k := k) (s := s) hM hα hΓ hU (ZMod p)).1
  refine exists_isGood_fits_of_isTverbergFace hM hα hk hΓ (exists_isTverbergFace_of_boxes (p := p)
    (G := Multiplicative (Fin α → ZMod p)) hd (two_le_card_label hr hrk) mul_comm
    multiplicative_pow_eq_one a (fun g σ hσ => smul_mem_differenceComplex Γ g hσ) ?_ fun U hU => ?_)
  · have := hbox _ isBox_univ
    rw [fullSub_univ] at this
    exact this.mono (by rw [hcard]; omega)
  · exact (hbox U hU).mono (by rw [hcard]; omega)

/-- The partitions of `TopComb.TverbergCounts.exists_isGood_fits` for continuous maps if `r = p^α`
is a prime power. -/
theorem exists_isGood_fits_of_continuousOn (hd : 1 ≤ d) (hα : 1 ≤ α)
    (hn : (d + 1) * (p ^ α - 1) ≤ n) {f : (Fin (n + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (Simplex n)) (hM : IsOrientedMatching M)
    (hΓ : ∀ e, AddSubgroup.closure (Γ e - Γ e) = ⊤) :
    ∃ J : Fin (n + 1) → Label p α 1 0, IsGood f J ∧ Fits Γ J := by
  have hq : 2 ≤ p ^ α := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)
  have hrk : p ^ α = 1 * p ^ α + 0 := by omega
  have hcard : Fintype.card (Label p α 1 0) = p ^ α := by rw [card_label, ← hrk]
  have : Nonempty (Label p α 1 0) := ⟨.inl (0, 0)⟩
  have : MulAction.IsPretransitive (Multiplicative (Fin α → ZMod p)) (Label p α 1 0) := by
    refine ⟨fun c c' => ?_⟩
    rcases c with ⟨u, i⟩ | l
    swap
    · exact l.elim0
    rcases c' with ⟨u', i'⟩ | l
    swap
    · exact l.elim0
    refine ⟨Multiplicative.ofAdd (u' - u), ?_⟩
    rw [label_smul_def, toAdd_ofAdd, translate_inl, add_sub_cancel, Subsingleton.elim i i']
  refine exists_isGood_fits_of_isTverbergFace hM hα le_rfl hΓ
    (exists_isTverbergFace_of_isPretransitive (p := p) (G := Multiplicative (Fin α → ZMod p)) hd
      (two_le_card_label hq hrk) mul_comm multiplicative_pow_eq_one hf
      (fun g σ hσ => smul_mem_differenceComplex Γ g hσ) ?_)
  have := (isAcyclicBelow_differenceComplex (k := 1) (s := 0) hM hα hΓ isBox_univ (ZMod p)).1
  rw [fullSub_univ] at this
  exact this.mono (by rw [hcard]; omega)

end Partitions

/-- The faces with the vertex sets `J⁻¹(c)` for a labeling `J` that satisfies the constraints. -/
theorem exists_partition_of_isGood {Γ : Set (Fin α → ZMod p)} {f : (Fin (n + 1) → ℝ) → Fin d → ℝ}
    (h : ∃ J : Fin (n + 1) → Label p α k s, IsGood f J ∧ Fits (fun _ : M => Γ) J) :
    ∃ F : Label p α k s → Finset (Fin (n + 1)), IsTverbergPartition f F ∧ (∀ v, ∃ c, v ∈ F c) ∧
      ∀ e ∈ M, ∀ u i u' i', e.1 ∈ F (.inl (u, i)) → e.2 ∈ F (.inl (u', i')) → u' - u ∈ Γ := by
  obtain ⟨J, hJ, hF⟩ := h
  refine ⟨fun c => {v | J v = c}, ⟨fun c c' hc => disjoint_left.2 fun v hv hv' => hc ?_, hJ⟩,
    fun v => ⟨J v, by simp⟩, fun e he u i u' i' h1 h2 => ?_⟩
  · exact (mem_filter.1 hv).2.symm.trans (mem_filter.1 hv').2
  · exact hF ⟨e, he⟩ u i u' i' (mem_filter.1 h1).2 (mem_filter.1 h2).2

/-- **Tverberg partitions with difference constraints, Theorem 1.7 of arXiv:2610.32086.** Let
`r ≥ 2`, `d ≥ 1`, `N = (d + 1)(r - 1)`, and `r = k q + s` with a prime power `q = p^α` and `k ≥ 1`.
Let `Γ ⊆ 𝔽_p^α` be a set whose differences generate the group `𝔽_p^α`, and let `M` be an oriented
matching on the vertices of `Δ_n`, `n ≥ N`. Every affine map `a : Δ_n → ℝ^d` has a Tverberg
partition `(F_c : c ∈ (𝔽_p^α × [k]) ⊔ {∞_1, …, ∞_s})` whose faces contain all vertices of `Δ_n` and
such that for every pair `(v, v') ∈ M`: if `v ∈ F_(u, ι)` and `v' ∈ F_(u', ι')`, then `u' - u ∈ Γ`.
(The printed statement is for `n = N`, and its proof is for `n ≥ N`.) -/
theorem exists_tverbergPartition_sub_mem {r : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hα : 1 ≤ α)
    (hk : 1 ≤ k) (hrk : r = k * p ^ α + s) (hn : (d + 1) * (r - 1) ≤ n)
    (a : (Fin (n + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) {Γ : Set (Fin α → ZMod p)}
    (hΓ : AddSubgroup.closure (Γ - Γ) = ⊤) (hM : IsOrientedMatching M) :
    ∃ F : Label p α k s → Finset (Fin (n + 1)), IsTverbergPartition a F ∧ (∀ v, ∃ c, v ∈ F c) ∧
      ∀ e ∈ M, ∀ u i u' i', e.1 ∈ F (.inl (u, i)) → e.2 ∈ F (.inl (u', i')) → u' - u ∈ Γ :=
  exists_partition_of_isGood (exists_isGood_fits hr hd hα hk hrk hn a hM fun _ => hΓ)

/-- **Theorem 1.7 of arXiv:2610.32086 for continuous maps** if `r = p^α` is a prime power, `k = 1`
and `s = 0`. -/
theorem exists_tverbergPartition_sub_mem_of_continuousOn (hd : 1 ≤ d) (hα : 1 ≤ α)
    (hn : (d + 1) * (p ^ α - 1) ≤ n) {f : (Fin (n + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (Simplex n)) {Γ : Set (Fin α → ZMod p)}
    (hΓ : AddSubgroup.closure (Γ - Γ) = ⊤) (hM : IsOrientedMatching M) :
    ∃ F : Label p α 1 0 → Finset (Fin (n + 1)), IsTverbergPartition f F ∧ (∀ v, ∃ c, v ∈ F c) ∧
      ∀ e ∈ M, ∀ u i u' i', e.1 ∈ F (.inl (u, i)) → e.2 ∈ F (.inl (u', i')) → u' - u ∈ Γ :=
  exists_partition_of_isGood (exists_isGood_fits_of_continuousOn hd hα hn hf hM fun _ => hΓ)

end TopComb.TverbergCounts
