module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Link
public import TopComb.CohenMacaulay.Basic
public import TopComb.Connectivity.Join

/-!
# Joins of Cohen–Macaulay complexes

* `TopComb.IsAcyclicBelow.join`: if `H̃_i(K; R) = 0` for `i < m - 1` and `H̃_i(L; R) = 0` for
  `i < n - 1`, then `H̃_i(K * L; R) = 0` for `i < m + n - 1`. This holds for every commutative ring
  `R`, because the vanishing of the homology below a degree gives a contraction of the chain complex
  there (`TopComb.exists_contraction`), and contractions of two complexes give one of the
  join.
* `TopComb.IsCohenMacaulay.join`: **joins of Cohen–Macaulay complexes are Cohen–Macaulay.**
* `TopComb.IsHomotopyCohenMacaulay.join`: the same for homotopy Cohen–Macaulay complexes with finite
  sets of vertices.

## References

* A. Björner, *Shellable and Cohen–Macaulay partially ordered sets*, Trans. Amer. Math. Soc. 260
  (1980), 159–183.
* M. L. Wachs, *Poset topology: tools and applications*, arXiv:math/0602226.
-/

@[expose] public section

open Finset Finsupp TauCeti TauCeti.PreAbstractSimplicialComplex PreAbstractSimplicialComplex
  TopologicalSpace

namespace TopComb

open SetChain

variable {α β : Type*} {R : Type*} [CommRing R] {K : PreAbstractSimplicialComplex α}
  {L : PreAbstractSimplicialComplex β}

theorem disjSum_mem_augFaces_join {s : Finset α} {t : Finset β} :
    s.disjSum t ∈ augFaces (K.join L) ↔ s ∈ augFaces K ∧ t ∈ augFaces L := by
  rw [mem_augFaces, disjSum_mem_join_iff, disjSum_eq_empty, mem_augFaces, mem_augFaces,
    nonempty_iff_ne_empty, nonempty_iff_ne_empty]
  tauto

/-! ### Joins of chains -/

section Chains

variable {γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ] {i : α ↪o γ} {j : β ↪o γ}

variable (R i j) in
/-- The join of chains on two sets of vertices that are embedded in an ordered set `γ`, as a
bilinear map `s ⊗ t ↦ i(s) ∪ j(t)`. -/
noncomputable def chainJoin :
    (Finset α →₀ R) →ₗ[R] (Finset β →₀ R) →ₗ[R] (Finset γ →₀ R) :=
  (bjoin R).compl₁₂ (cmap R i) (cmap R j)

theorem chainJoin_apply (x : Finset α →₀ R) (y : Finset β →₀ R) :
    chainJoin R i j x y = bjoin R (cmap R i x) (cmap R j y) := rfl

theorem chainJoin_single_single (s : Finset α) (t : Finset β) (a b : R) :
    chainJoin R i j (single s a) (single t b) =
      single (s.map i.toEmbedding ∪ t.map j.toEmbedding) (a * b) := by
  rw [chainJoin_apply, cmap_single, cmap_single, bjoin_single_single]

/-- The boundary of a join, where all vertices of the first complex come before those of the second
complex. -/
theorem bd_chainJoin (hij : ∀ a b, i a < j b) {p : ℕ} {x : Finset α →₀ R}
    (hx : ∀ s, x s ≠ 0 → s.card = p) (y : Finset β →₀ R) :
    bd R (chainJoin R i j x y) =
      chainJoin R i j (bd R x) y + (-1 : R) ^ p • chainJoin R i j x (bd R y) := by
  simp only [chainJoin_apply]
  rw [bd_bjoin (m := p) R, bd_cmap, bd_cmap]
  · intro u hu
    obtain ⟨s, hs, rfl⟩ := exists_of_cmap_ne_zero hu
    rw [card_map, hx s hs]
  · intro u v hu hv a ha b hb
    obtain ⟨s, -, rfl⟩ := exists_of_cmap_ne_zero hu
    obtain ⟨t, -, rfl⟩ := exists_of_cmap_ne_zero hv
    obtain ⟨a, -, rfl⟩ := mem_map.1 ha
    obtain ⟨b, -, rfl⟩ := mem_map.1 hb
    exact hij a b

theorem supp_chainJoin (hij : ∀ a b, i a < j b) {S : Set (Finset α)} {T : Set (Finset β)}
    {U : Set (Finset γ)}
    (hU : ∀ s ∈ S, ∀ t ∈ T, s.map i.toEmbedding ∪ t.map j.toEmbedding ∈ U) {p q n : ℕ}
    (hn : p + q = n) {x : Finset α →₀ R} {y : Finset β →₀ R} (hx : supp R S p x)
    (hy : supp R T q y) : supp R U n (chainJoin R i j x y) := by
  rw [supp_iff] at hx hy ⊢
  intro u hu
  obtain ⟨_, _, hs', ht', rfl⟩ := exists_of_bjoin_ne_zero R hu
  obtain ⟨s, hs, rfl⟩ := exists_of_cmap_ne_zero hs'
  obtain ⟨t, ht, rfl⟩ := exists_of_cmap_ne_zero ht'
  refine ⟨hU s (hx s hs).1 t (hy t ht).1, ?_⟩
  rw [card_union_of_disjoint, card_map, card_map, (hx s hs).2, (hy t ht).2, hn]
  rw [disjoint_left]
  intro v hv hv'
  obtain ⟨a, -, rfl⟩ := mem_map.1 hv
  obtain ⟨b, -, hb⟩ := mem_map.1 hv'
  exact (hij a b).ne hb.symm

theorem union_map_injective (hij : ∀ a b, i a < j b) : Function.Injective
    fun p : Finset α × Finset β => p.1.map i.toEmbedding ∪ p.2.map j.toEmbedding := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  have h₁ : ∀ a b, i a ≠ j b := fun a b => (hij a b).ne
  have h₂ : ∀ a b, j b ≠ i a := fun a b => (hij a b).ne'
  refine Prod.ext (Finset.ext fun a => ?_) (Finset.ext fun b => ?_)
  · simpa [h₂] using Finset.ext_iff.1 h (i a)
  · simpa [h₁] using Finset.ext_iff.1 h (j b)

/-- **The homology of a join**, for sets of faces `S` and `T` that are closed under taking subsets
and are placed one after the other in an ordered set `γ`. If the reduced homology of `S` vanishes in
the degrees below `m - 1` and that of `T` in the degrees below `n - 1`, then the reduced homology of
the join vanishes in the degrees below `m + n - 1`. -/
theorem acyc_join (hij : ∀ a b, i a < j b) {S : Set (Finset α)} {T : Set (Finset β)}
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (hT : ∀ s ∈ T, ∀ t ⊆ s, t ∈ T) {U : Set (Finset γ)}
    (hU : ∀ u, u ∈ U ↔ ∃ s ∈ S, ∃ t ∈ T, s.map i.toEmbedding ∪ t.map j.toEmbedding = u) {m n : ℕ}
    (hSm : ∀ k < m, Acyc R S k) (hTn : ∀ k < n, Acyc R T k) {k : ℕ} (hk : k < m + n) :
    Acyc R U k := by
  have hU' : ∀ s ∈ S, ∀ t ∈ T, s.map i.toEmbedding ∪ t.map j.toEmbedding ∈ U := fun s hs t ht =>
    (hU _).2 ⟨s, hs, t, ht, rfl⟩
  obtain ⟨h, h₁, h₂, h₃⟩ := exists_contraction hS hSm
  obtain ⟨g, g₁, g₂, g₃⟩ := exists_contraction hT hTn
  let J := chainJoin R i j
  have hJ : ∀ s t, J (single s 1) (single t 1) =
      single (s.map i.toEmbedding ∪ t.map j.toEmbedding) 1 := fun s t => by
    simp only [J, chainJoin_single_single, mul_one]
  -- the projection `x - ∂ h x - h ∂ x` of the chains of `S`
  let π : (Finset α →₀ R) →ₗ[R] (Finset α →₀ R) :=
    LinearMap.id - bd R ∘ₗ linearCombination R h - linearCombination R h ∘ₗ bd R
  have hπ : ∀ x, π x = x - bd R (linearCombination R h x) - linearCombination R h (bd R x) :=
    fun _ => rfl
  have hπbd : ∀ x, bd R (π x) = π (bd R x) := fun x => by
    simp only [hπ, map_sub, bd_bd, map_zero, sub_zero]
  -- the operator on the faces of the join
  let H : Finset γ → Finset γ →₀ R := Function.extend
    (fun p : Finset α × Finset β => p.1.map i.toEmbedding ∪ p.2.map j.toEmbedding)
    (fun p => J (h p.1) (single p.2 1) + (-1 : R) ^ p.1.card • J (π (single p.1 1)) (g p.2)) 0
  have hH : ∀ s t, H (s.map i.toEmbedding ∪ t.map j.toEmbedding) =
      J (h s) (single t 1) + (-1 : R) ^ s.card • J (π (single s 1)) (g t) := fun s t =>
    (union_map_injective hij).extend_apply _ _ (s, t)
  have hlin : ∀ (p : ℕ) (x : Finset α →₀ R) (y : Finset β →₀ R), (∀ s, x s ≠ 0 → s.card = p) →
      linearCombination R H (J x y) = J (linearCombination R h x) y +
        (-1 : R) ^ p • J (π x) (linearCombination R g y) := by
    intro p x y hx
    have hle : Finsupp.supported R R {s : Finset α | s.card = p} ≤ LinearMap.eqLocus
        ((linearCombination R H).comp (J.flip y)) ((J.flip y).comp (linearCombination R h) +
          (-1 : R) ^ p • (J.flip (linearCombination R g y)).comp π) := by
      rw [Finsupp.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨s, rfl, rfl⟩
      change linearCombination R H (J (single s 1) y) = J (linearCombination R h (single s 1)) y +
        (-1 : R) ^ s.card • J (π (single s 1)) (linearCombination R g y)
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, hy, hy', smul_add]; abel
      | single t b =>
        rw [← mul_one b, ← smul_eq_mul, ← smul_single]
        simp only [map_smul]
        rw [hJ, linearCombination_single, one_smul, hH, linearCombination_single, one_smul,
          linearCombination_single, one_smul, smul_add, smul_comm b]
    exact hle ((Finsupp.mem_supported' R x).2 fun s hs => by_contra fun h => hs (hx s h))
  -- the numbers of vertices of the faces in the chains `h s`, `π s` and `g t`
  have hs₁ : ∀ s ∈ S, supp R S (s.card + 1) (h s) := fun s hs => by
    by_cases hsm : s.card < m
    · exact h₁ s hs hsm
    · rw [h₃ s (not_lt.1 hsm)]
      exact supp_zero R _ _
  have ht₁ : ∀ t ∈ T, supp R T (t.card + 1) (g t) := fun t ht => by
    by_cases htn : t.card < n
    · exact g₁ t ht htn
    · rw [g₃ t (not_lt.1 htn)]
      exact supp_zero R _ _
  have hπs : ∀ s ∈ S, supp R S s.card (π (single s 1)) := fun s hs => by
    have h0 : supp R S s.card (single s 1) := Finsupp.single_mem_supported R _ ⟨hs, rfl⟩
    rw [hπ, linearCombination_single, one_smul]
    refine supp_sub R (supp_sub R h0 (supp_bd R hS (hs₁ s hs))) ?_
    obtain h' | ⟨p, hp⟩ : s.card = 0 ∨ ∃ p, s.card = p + 1 := by
      rcases s.card with _ | p
      · exact .inl rfl
      · exact .inr ⟨p, rfl⟩
    · rw [card_eq_zero.1 h']
      simpa [bd_single, bdFace] using supp_zero R S 0
    · rw [hp] at h0 ⊢
      rw [linearCombination_apply]
      refine Submodule.sum_mem _ fun s' hs' => Submodule.smul_mem _ _ ?_
      obtain ⟨hs'S, hs'p⟩ := (supp_iff R).1 (supp_bd R hS h0) s' (Finsupp.mem_support_iff.1 hs')
      exact hs'p ▸ hs₁ s' hs'S
  have hcard : ∀ {S : Set (Finset α)} {p : ℕ} {x : Finset α →₀ R}, supp R S p x →
      ∀ s, x s ≠ 0 → s.card = p := fun hx s hs => ((supp_iff R).1 hx s hs).2
  have hcU : ∀ s ∈ S, ∀ t ∈ T,
      (s.map i.toEmbedding ∪ t.map j.toEmbedding).card = s.card + t.card := fun s hs t ht => by
    have := supp_chainJoin (R := ℤ) hij hU' rfl
      (Finsupp.single_mem_supported ℤ (1 : ℤ) (⟨hs, rfl⟩ : s ∈ SetChain.faces S s.card))
      (Finsupp.single_mem_supported ℤ (1 : ℤ) (⟨ht, rfl⟩ : t ∈ SetChain.faces T t.card))
    rw [chainJoin_single_single] at this
    exact ((supp_iff ℤ).1 this _ (by simp)).2
  refine acyc_of_contraction (h := H) (m := m + n) (fun u hu _ => ?_) (fun u hu hun => ?_) hk
  · obtain ⟨s, hs, t, ht, rfl⟩ := (hU u).1 hu
    have hc := hcU s hs t ht
    rw [hH, hc]
    refine supp_add R (supp_chainJoin hij hU' (by omega) (hs₁ s hs)
      (Finsupp.single_mem_supported R _ ⟨ht, rfl⟩)) (Submodule.smul_mem _ _ ?_)
    exact supp_chainJoin hij hU' (by omega) (hπs s hs) (ht₁ t ht)
  · obtain ⟨s, hs, t, ht, rfl⟩ := (hU u).1 hu
    rw [hcU s hs t ht] at hun
    have hs0 : supp R S s.card (single s 1) := Finsupp.single_mem_supported R _ ⟨hs, rfl⟩
    -- the product formula for the boundary of the face
    have e₁ : bdFace R (s.map i.toEmbedding ∪ t.map j.toEmbedding) =
        J (bdFace R s) (single t 1) + (-1 : R) ^ s.card • J (single s 1) (bdFace R t) := by
      rw [← bd_single_one, ← hJ, bd_chainJoin hij (hcard hs0), bd_single_one, bd_single_one]
    have e₂ : linearCombination R H (J (bdFace R s) (single t 1)) =
        J (linearCombination R h (bdFace R s)) (single t 1) -
          (-1 : R) ^ s.card • J (π (bdFace R s)) (g t) := by
      obtain h' | ⟨p, hp⟩ : s.card = 0 ∨ ∃ p, s.card = p + 1 := by
        rcases s.card with _ | p
        · exact .inl rfl
        · exact .inr ⟨p, rfl⟩
      · simp [card_eq_zero.1 h', bdFace]
      · rw [hp] at hs0
        have := supp_bd R hS hs0
        rw [bd_single_one] at this
        rw [hlin p _ _ (hcard this), linearCombination_single, one_smul, hp, pow_succ, mul_neg_one,
          neg_smul, sub_neg_eq_add]
    have e₃ : linearCombination R H (J (single s 1) (bdFace R t)) =
        J (h s) (bdFace R t) +
          (-1 : R) ^ s.card • J (π (single s 1)) (linearCombination R g (bdFace R t)) := by
      rw [hlin s.card _ _ (hcard hs0), linearCombination_single, one_smul]
    have e₄ : bd R (J (h s) (single t 1)) = J (bd R (h s)) (single t 1) -
        (-1 : R) ^ s.card • J (h s) (bdFace R t) := by
      rw [bd_chainJoin hij (hcard (hs₁ s hs)), bd_single_one, pow_succ, mul_neg_one, neg_smul,
        sub_eq_add_neg]
    have e₅ : bd R (J (π (single s 1)) (g t)) = J (π (bdFace R s)) (g t) +
        (-1 : R) ^ s.card • J (π (single s 1)) (bd R (g t)) := by
      rw [bd_chainJoin hij (hcard (hπs s hs)), hπbd, bd_single_one]
    have e₆ : π (single s 1) = single s 1 - bd R (h s) - linearCombination R h (bdFace R s) := by
      rw [hπ, linearCombination_single, one_smul, bd_single_one]
    -- one of the two contractions applies
    have key : J (π (single s 1)) (bd R (g t)) =
        J (π (single s 1)) (single t 1) -
          J (π (single s 1)) (linearCombination R g (bdFace R t)) := by
      by_cases hsm : s.card < m
      · rw [e₆, h₂ s hs hsm]
        simp
      · rw [g₂ t ht (by omega), map_sub]
    have e₇ : J (π (single s 1)) (single t 1) = J (single s 1) (single t 1) -
        J (bd R (h s)) (single t 1) - J (linearCombination R h (bdFace R s)) (single t 1) := by
      rw [e₆]
      simp only [map_sub, LinearMap.sub_apply]
    rw [hH, e₁, ← hJ, map_add, map_add, map_smul, map_smul, e₂, e₃, e₄, e₅, key, e₇]
    rcases neg_one_pow_eq_or R s.card with e | e <;> rw [e] <;> module

end Chains

/-- **The homology of a join.** If the reduced homology of `K` vanishes in the degrees below `m - 1`
and that of `L` in the degrees below `n - 1`, then the reduced homology of `K * L` vanishes in the
degrees below `m + n - 1`. -/
theorem IsAcyclicBelow.join {m n : ℕ} (hK : IsAcyclicBelow R K m) (hL : IsAcyclicBelow R L n) :
    IsAcyclicBelow R (K.join L) (m + n) := by
  obtain ⟨oα⟩ := exists_linearOrder α
  obtain ⟨oβ⟩ := exists_linearOrder β
  let i : α ↪o α ⊕ₗ β := OrderEmbedding.ofStrictMono (fun a => toLex (Sum.inl a))
    fun a b h => Sum.Lex.inl_lt_inl_iff.2 h
  let j : β ↪o α ⊕ₗ β := OrderEmbedding.ofStrictMono (fun a => toLex (Sum.inr a))
    fun a b h => Sum.Lex.inr_lt_inr_iff.2 h
  have hij : ∀ a b, i a < j b := fun a b => Sum.Lex.inl_lt_inr a b
  intro o k hk
  refine (acyc_iff_of_image (oα := o) R (f := (toLex : α ⊕ β → α ⊕ₗ β)) toLex.injective
    (T := {u | ∃ s ∈ augFaces (K.join L), s.image toLex = u}) fun u => Iff.rfl).1 (acyc_join hij augFaces_down augFaces_down (fun u => ?_)
      (isAcyclicBelow_iff.1 hK) (isAcyclicBelow_iff.1 hL) hk)
  have hi : ∀ a, i a = toLex (Sum.inl a) := fun _ => rfl
  have hj : ∀ b, j b = toLex (Sum.inr b) := fun _ => rfl
  have hdis : ∀ (s : Finset α) (t : Finset β),
      s.map i.toEmbedding ∪ t.map j.toEmbedding = (s.disjSum t).image toLex := fun s t => by
    ext u
    obtain ⟨u, rfl⟩ := toLex.surjective u
    rcases u with a | b <;> simp [hi, hj]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [← toLeft_disjSum_toRight (u := u)] at hu ⊢
    obtain ⟨hs, ht⟩ := disjSum_mem_augFaces_join.1 hu
    exact ⟨_, hs, _, ht, hdis _ _⟩
  · rintro ⟨s, hs, t, ht, rfl⟩
    exact ⟨_, disjSum_mem_augFaces_join.2 ⟨hs, ht⟩, (hdis s t).symm⟩

/-! ### Joins of Cohen–Macaulay complexes -/

/-- If the homology of `K` and of `L` vanishes below the dimension, the same holds for the join. -/
theorem IsAcyclicBelowDim.join (hK : IsAcyclicBelowDim R K) (hL : IsAcyclicBelowDim R L) :
    IsAcyclicBelowDim R (K.join L) := by
  intro ρ hρ
  obtain ⟨-, h₁, h₂⟩ := mem_join_iff.1 hρ
  rw [← card_toLeft_add_card_toRight]
  refine IsAcyclicBelow.join ?_ ?_
  · rcases h₁ with h | h
    · simp [h]
    · exact hK _ h
  · rcases h₂ with h | h
    · simp [h]
    · exact hL _ h

variable [DecidableEq α] [DecidableEq β]

/-- **Joins of Cohen–Macaulay complexes are Cohen–Macaulay.** -/
theorem IsCohenMacaulay.join (hK : IsCohenMacaulay R K) (hL : IsCohenMacaulay R L) :
    IsCohenMacaulay R (K.join L) := by
  intro σ hσ
  rw [← toLeft_disjSum_toRight (u := σ)] at hσ ⊢
  obtain ⟨hs, ht⟩ := disjSum_mem_augFaces_join.1 hσ
  rw [link_join hs ht]
  exact (hK _ hs).join (hL _ ht)

/-- The join with the empty complex is a copy of the first complex. -/
theorem join_bot : K.join (⊥ : PreAbstractSimplicialComplex β) = K.map Sum.inl := by
  refine SetLike.ext fun ρ => ?_
  rw [mem_join_iff, mem_map_iff]
  constructor
  · rintro ⟨hne, h₁, h₂⟩
    have h₂ : ρ.toRight = ∅ := h₂.resolve_right notMem_bot
    have hρ : ρ.toLeft.image Sum.inl = ρ := by
      conv_rhs => rw [← toLeft_disjSum_toRight (u := ρ), h₂]
      ext (a | b) <;> simp
    refine ⟨ρ.toLeft, h₁.resolve_left fun h => hne.ne_empty ?_, hρ⟩
    rw [← hρ, h, image_empty]
  · rintro ⟨s, hs, rfl⟩
    refine ⟨((K.isRelLowerSet_faces hs).1).image _, .inr ?_, .inl ?_⟩
    · convert hs
      ext a
      simp
    · ext b
      simp

/-- The join of the empty complex with a complex is a copy of the second complex. -/
theorem bot_join : (⊥ : PreAbstractSimplicialComplex α).join L = L.map Sum.inr := by
  rw [← map_join_swap, join_bot, PreAbstractSimplicialComplex.map_map]
  rfl

theorem isConnBelowDim_join_aux {α β : Type} [Finite α] [Finite β] [DecidableEq α]
    [DecidableEq β] {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (hK : IsConnBelowDim K) (hL : IsConnBelowDim L) : IsConnBelowDim (K.join L) := by
  rcases eq_or_ne K ⊥ with rfl | hK'
  · rw [bot_join]
    exact (isConnBelowDim_map_iff Sum.inr_injective).2 hL
  rcases eq_or_ne L ⊥ with rfl | hL'
  · rw [join_bot]
    exact (isConnBelowDim_map_iff Sum.inl_injective).2 hK
  intro ρ hρ
  have hcard := card_toLeft_add_card_toRight (u := ρ)
  have key : ∀ {γ : Type} [DecidableEq γ] {M : PreAbstractSimplicialComplex γ} {s : Finset γ},
      M ≠ ⊥ → IsConnBelowDim M → (s = ∅ ∨ s ∈ M) → IsConnBelow (s.card - 1) (Nerve.Poly M) := by
    rintro γ _ M s hM h (rfl | hs)
    · obtain ⟨t, ht⟩ := exists_mem_of_ne_bot hM
      exact (h t ht).mono (by simp)
    · exact h s hs
  obtain ⟨-, h₁, h₂⟩ := mem_join_iff.1 hρ
  have h := isConnBelow_poly_join ⊤ ⊤ (PreAbstractSimplicialComplex.le_top K)
    (PreAbstractSimplicialComplex.le_top L) (key hK' hK h₁) (key hL' hL h₂)
  refine ((IsConnBelow.homeomorph_iff (Nerve.polyHomeomorph (K.join L) ?_) _).2 h).mono (by omega)
  rw [AbstractSimplicialComplex.join_toPreAbstractSimplicialComplex]
  exact join_mono (PreAbstractSimplicialComplex.le_top K) (PreAbstractSimplicialComplex.le_top L)

omit [DecidableEq α] [DecidableEq β] in
/-- If `K` and `L` are highly connected up to their dimensions, the same holds for the join. -/
theorem IsConnBelowDim.join [Finite α] [Finite β] (hK : IsConnBelowDim K)
    (hL : IsConnBelowDim L) : IsConnBelowDim (K.join L) := by
  classical
  -- the sets of vertices may be replaced by `Fin m` and `Fin n`
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin β
  rw [← isConnBelowDim_map_iff (e.injective.sumMap f.injective), map_join]
  exact isConnBelowDim_join_aux ((isConnBelowDim_map_iff e.injective).2 hK)
    ((isConnBelowDim_map_iff f.injective).2 hL)

/-- **Joins of homotopy Cohen–Macaulay complexes** with finite sets of vertices are homotopy
Cohen–Macaulay. -/
theorem IsHomotopyCohenMacaulay.join [Finite α] [Finite β] (hK : IsHomotopyCohenMacaulay K)
    (hL : IsHomotopyCohenMacaulay L) : IsHomotopyCohenMacaulay (K.join L) := by
  intro σ hσ
  rw [← toLeft_disjSum_toRight (u := σ)] at hσ ⊢
  obtain ⟨hs, ht⟩ := disjSum_mem_augFaces_join.1 hσ
  rw [link_join hs ht]
  exact (hK _ hs).join (hL _ ht)

end TopComb
