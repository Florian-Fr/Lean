module

public import TopComb.Expansion.BuildingLike

/-!
# Expansion of complete multipartite complexes

Let `κ` be a set of `r` types and `β` a set of `m` elements. The complete multipartite complex, the
join of `r` copies of the discrete set `β`, has the vertices `κ × β`, and its faces are the sets
with at most one vertex of each type. It is the complex of the independent sets of a partition
matroid. For `n < r` it is a coboundary expander on the faces with `n` vertices, in the normalized
Hamming norm, with constant at least `C(r, n) / ∑_{j ≤ n} (2 (m - 1) / m)^j C(r - 1 - j, n - j)`.
This is Theorem 3.3 of A. Lubotzky, R. Meshulam, S. Mozes, *Expansion of building-like complexes*
(arXiv:1407.6303).

* `isExpanding_of_transitive`: a single contraction `c` of a complex whose automorphism group is
  transitive on the faces with `n + 1` vertices gives the expansion constant `1 / D`, where `D` is
  the mean number of faces of `c τ`;
* `multipartiteContraction`: the contraction, by recursion over the types;
* `isExpanding_multipartite`: the theorem; `isExpanding_octahedral`: the constant is at least `1`
  for the boundary of the cross-polytope, `m = 2`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Pointwise

namespace TopComb.Expansion

/-! ### Averaging a single contraction over a transitive group -/

section Transitive

variable {α : Type*} [DecidableEq α] {G : Type*} [Group G] [MulAction G α] {S : Set (Finset α)}
  {n : ℕ}

theorem cobdTwo_smul (g : G) (φ : Finset α → ZMod 2) (s : Finset α) :
    cobdTwo (fun t => φ (g⁻¹ • t)) (g • s) = cobdTwo φ s := by
  rw [cobdTwo_apply, cobdTwo_apply]
  refine (Finset.sum_bij (fun v _ => g • v) (fun v hv => Finset.smul_mem_smul_finset hv)
    (fun v _ w _ h => smul_left_cancel g h) (fun v hv => ?_) fun v _ => ?_).symm
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_smul_finset.1 hv
    exact ⟨w, hw, rfl⟩
  · have h : g⁻¹ • (g • s).erase (g • v) = s.erase v := by
      ext x
      rw [Finset.mem_inv_smul_finset_iff, Finset.mem_erase, Finset.mem_erase,
        Finset.smul_mem_smul_finset_iff]
      exact and_congr_left fun _ => (smul_left_cancel_iff g).not
    rw [h]

/-- The translates of a contraction by automorphisms are contractions. -/
theorem IsContraction.smul (hG : ∀ g : G, ∀ s ∈ S, g • s ∈ S) {c : Finset α → Finset (Finset α)}
    (hc : IsContraction S n c) (g : G) :
    IsContraction S n fun τ => (c (g • τ)).image (g⁻¹ • ·) := by
  intro τ hτ hn φ
  have h := hc (g • τ) (hG g τ hτ) (by rw [Finset.card_smul_finset, hn]) fun t => φ (g⁻¹ • t)
  have hsum : ∀ (ψ : Finset α → ZMod 2) (A : Finset (Finset α)),
      ∑ η ∈ A.image (g⁻¹ • ·), ψ η = ∑ η ∈ A, ψ (g⁻¹ • η) := fun ψ A =>
    Finset.sum_image fun _ _ _ _ h => smul_left_cancel g⁻¹ h
  simp only [hsum]
  rw [inv_smul_smul] at h
  have h1 : ∑ v ∈ g • τ, ∑ η ∈ c ((g • τ).erase v), φ (g⁻¹ • η) =
      ∑ v ∈ τ, ∑ η ∈ c (g • τ.erase v), φ (g⁻¹ • η) := by
    refine (Finset.sum_bij (fun v _ => g • v) (fun v hv => Finset.smul_mem_smul_finset hv)
      (fun v _ w _ h => smul_left_cancel g h) (fun v hv => ?_) fun v _ => ?_).symm
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_smul_finset.1 hv
      exact ⟨w, hw, rfl⟩
    · have h2 : (g • τ).erase (g • v) = g • τ.erase v := by
        rw [← smul_inv_smul g ((g • τ).erase (g • v))]
        congr 1
        ext x
        rw [Finset.mem_inv_smul_finset_iff, Finset.mem_erase, Finset.mem_erase,
          Finset.smul_mem_smul_finset_iff]
        exact and_congr_left fun _ => (smul_left_cancel_iff g).not
      rw [h2]
  rw [h1] at h
  rw [h]
  refine Finset.sum_congr rfl fun η _ => ?_
  have h2 := cobdTwo_smul g φ (g⁻¹ • η)
  rw [smul_inv_smul] at h2
  exact h2

variable [Fintype α] [Fintype G]

/-- **Expansion from a single contraction** (compare (13) of arXiv:1407.6303). Let `S`
be a complex with a finite group of automorphisms that is transitive on the faces with `n + 1`
vertices, and let `c` be a contraction on the faces with `n` vertices. If the mean number of faces
of `c τ` is at most `D`, then `S` is a coboundary expander on the faces with `n` vertices with
constant `1 / D`, in the normalized Hamming norm. -/
theorem isExpanding_of_transitive (hG : ∀ g : G, ∀ s ∈ S, g • s ∈ S)
    (htrans : ∀ σ ∈ S, ∀ σ' ∈ S, #σ = n + 1 → #σ' = n + 1 → ∃ g : G, g • σ = σ')
    {c : Finset α → Finset (Finset α)} (hc : IsContraction S n c)
    (hcS : ∀ τ ∈ S, #τ = n → ∀ η ∈ c τ, η ∈ S ∧ #η = n + 1) {D : ℝ} (hD : 0 < D)
    (hcD : ∑ τ ∈ SetChain.facesFin S n, (#(c τ) : ℝ) ≤ D * #(SetChain.facesFin S n)) :
    IsExpanding (normalizedNorm S) S n (1 / D) := by
  classical
  have hGpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h1 : 1 / D = Fintype.card G / (Fintype.card G * D) := by field_simp
  rw [h1]
  refine isExpanding_of_contractions _ _ (fun g τ => (c (g • τ)).image (g⁻¹ • ·))
    (fun g => hc.smul hG g) (fun g τ hτ hn η hη => ?_) (by positivity) fun η hη hηn => ?_
  · obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.1 hη
    obtain ⟨h2, h3⟩ := hcS _ (hG g τ hτ) (by rw [Finset.card_smul_finset, hn]) θ hθ
    exact ⟨hG g⁻¹ θ h2, by rw [Finset.card_smul_finset, h3]⟩
  set F := SetChain.facesFin S n with hF
  set St := (univ : Finset G).filter fun g => g • η = η with hSt
  -- the stabilizer of the face
  have hstab : #(SetChain.facesFin S (n + 1)) * #St ≤ Fintype.card G := by
    refine (card_facets_mul_card_stabilizer_le hG htrans hη hηn subset_rfl).trans ?_
    refine (Nat.mul_le_mul_left _ (Finset.card_le_one.2 fun σ hσ σ' hσ' => ?_)).trans
      (mul_one _).le
    have h2 : ∀ σ ∈ (SetChain.facesFin S (n + 1)).filter (η ⊆ ·), σ = η := fun σ hσ => by
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hσ
      exact (Finset.eq_of_subset_of_card_le h4
        (by rw [(SetChain.mem_facesFin.1 h3).2, hηn])).symm
    rw [h2 σ hσ, h2 σ' hσ']
  -- the number of pairs
  have hcount : ∑ g : G, #(F.filter fun τ => η ∈ (c (g • τ)).image (g⁻¹ • ·)) ≤
      ∑ τ ∈ F, #St * #(c τ) := by
    calc _ ≤ ∑ g : G, #(F.filter fun τ => g • η ∈ c τ) := by
          refine Finset.sum_le_sum fun g _ => ?_
          refine Finset.card_le_card_of_injOn (fun τ => g • τ) (fun τ hτ => ?_)
            fun _ _ _ _ h => smul_left_cancel g h
          obtain ⟨h2, h3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hτ)
          obtain ⟨h4, h5⟩ := SetChain.mem_facesFin.1 h2
          obtain ⟨θ, hθ, hθη⟩ := Finset.mem_image.1 h3
          refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨SetChain.mem_facesFin.2
            ⟨hG g τ h4, by rw [Finset.card_smul_finset, h5]⟩, ?_⟩)
          have h6 : g • η = θ := by rw [← hθη]; exact smul_inv_smul g θ
          rw [h6]
          exact hθ
      _ = ∑ τ ∈ F, #((univ : Finset G).filter fun g => g • η ∈ c τ) := by
          simp_rw [Finset.card_filter]
          exact Finset.sum_comm
      _ ≤ _ := by
          refine Finset.sum_le_sum fun τ _ => ?_
          refine (Finset.card_le_mul_card_image (f := fun g : G => g • η) _ #St
            fun θ hθ => ?_).trans (Nat.mul_le_mul_left _ (Finset.card_le_card fun θ hθ => ?_))
          · obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hθ
            refine Finset.card_le_card_of_injOn (fun g => h⁻¹ * g) (fun g hg => ?_)
              fun _ _ _ _ h4 => mul_left_cancel h4
            have h4 : g • η = h • η := (Finset.mem_filter.1 (Finset.mem_coe.1 hg)).2
            refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
            rw [mul_smul, h4, inv_smul_smul]
          · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hθ
            exact (Finset.mem_filter.1 hg).2
  have hfpos : (0 : ℝ) < #(SetChain.facesFin S (n + 1)) := by
    exact_mod_cast Finset.card_pos.2 ⟨η, SetChain.mem_facesFin.2 ⟨hη, hηn⟩⟩
  set X := ∑ g : G, ∑ τ ∈ F.filter (fun τ => η ∈ (c (g • τ)).image (g⁻¹ • ·)),
    (#(SetChain.facesFin S #τ) : ℝ)⁻¹ with hX
  have hXle : X ≤ Fintype.card G * D * (#(SetChain.facesFin S #η) : ℝ)⁻¹ := by
    have h2 : X = (∑ g : G, #(F.filter fun τ => η ∈ (c (g • τ)).image (g⁻¹ • ·)) : ℕ) *
        (#F : ℝ)⁻¹ := by
      push_cast
      rw [hX, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← nsmul_eq_mul]
      refine Finset.sum_eq_card_nsmul fun τ hτ => ?_
      rw [(SetChain.mem_facesFin.1 (Finset.mem_filter.1 hτ).1).2]
    rcases F.eq_empty_or_nonempty with h0 | h0
    · rw [h2, h0]
      simp only [Finset.card_empty, Nat.cast_zero, inv_zero, mul_zero]
      positivity
    have hF0 : (0 : ℝ) < #F := by exact_mod_cast h0.card_pos
    have h3 : ((∑ g : G, #(F.filter fun τ => η ∈ (c (g • τ)).image (g⁻¹ • ·)) : ℕ) : ℝ) ≤
        #St * (D * #F) := by
      calc _ ≤ ((∑ τ ∈ F, #St * #(c τ) : ℕ) : ℝ) := by exact_mod_cast hcount
        _ = #St * ∑ τ ∈ F, (#(c τ) : ℝ) := by push_cast; rw [Finset.mul_sum]
        _ ≤ _ := by gcongr
    have h4 : (#St : ℝ) ≤ Fintype.card G * (#(SetChain.facesFin S (n + 1)) : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hfpos, mul_comm]
      exact_mod_cast hstab
    rw [h2, hηn]
    calc _ ≤ #St * (D * #F) * (#F : ℝ)⁻¹ := by gcongr
      _ = #St * D := by field_simp
      _ ≤ Fintype.card G * (#(SetChain.facesFin S (n + 1)) : ℝ)⁻¹ * D := by gcongr
      _ = _ := by ring
  convert hXle

end Transitive

/-! ### The contraction of the multipartite complex -/

section Multipartite

variable {κ β : Type*} [DecidableEq κ] [DecidableEq β]

variable (κ β) in
/-- **The complete multipartite complex** with the vertices `κ × β`: the faces are the sets with at
most one vertex of each type `i ∈ κ`. -/
def multipartite : Set (Finset (κ × β)) := {s | Set.InjOn Prod.fst (s : Set (κ × β))}

omit [DecidableEq κ] [DecidableEq β] in
theorem multipartite_down : ∀ s ∈ multipartite κ β, ∀ t ⊆ s, t ∈ multipartite κ β :=
  fun _ hs _ ht => Set.InjOn.mono (Finset.coe_subset.2 ht) hs

/-- The faces with types in the list `l`. -/
def FaceOn (l : List κ) (s : Finset (κ × β)) : Prop :=
  s ∈ multipartite κ β ∧ ∀ x ∈ s, x.1 ∈ l

omit [DecidableEq κ] [DecidableEq β] in
theorem FaceOn.subset {l : List κ} {s t : Finset (κ × β)} (hs : FaceOn l s) (h : t ⊆ s) :
    FaceOn l t := ⟨multipartite_down s hs.1 t h, fun x hx => hs.2 x (h hx)⟩

theorem FaceOn.insertVertex {l : List κ} {s : Finset (κ × β)} (hs : FaceOn l s) {i : κ} (hi : i ∉ l)
    (b : β) : FaceOn (i :: l) (insert (i, b) s) := by
  have h1 : ∀ x ∈ s, x.1 ≠ i := fun x hx h => hi (h ▸ hs.2 x hx)
  refine ⟨?_, fun x hx => ?_⟩
  · intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact absurd hxy.symm (h1 y hy)
    · exact absurd hxy (h1 x hx)
    · exact hs.1 (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) hxy
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hs.2 x hx)

omit [DecidableEq κ] [DecidableEq β] in
theorem FaceOn.notMem {l : List κ} {s : Finset (κ × β)} (hs : FaceOn l s) {i : κ} (hi : i ∉ l)
    (b : β) : (i, b) ∉ s := fun h => hi (hs.2 _ h)

/-- A face with types in `i :: l` has types in `l`, or arises from such a face by adding a vertex of
type `i`. -/
theorem FaceOn.cases {l : List κ} {i : κ} {s : Finset (κ × β)} (hs : FaceOn (i :: l) s) :
    FaceOn l s ∨ ∃ (b : β) (t : Finset (κ × β)), FaceOn l t ∧ s = insert (i, b) t := by
  by_cases h : ∃ b, (i, b) ∈ s
  · obtain ⟨b, hb⟩ := h
    refine Or.inr ⟨b, s.erase (i, b), ⟨multipartite_down s hs.1 _ (Finset.erase_subset _ _),
      fun x hx => ?_⟩, (Finset.insert_erase hb).symm⟩
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hx
    rcases List.mem_cons.1 (hs.2 x h2) with h3 | h3
    · exact absurd (hs.1 (Finset.mem_coe.2 h2) (Finset.mem_coe.2 hb) h3) h1
    · exact h3
  · push Not at h
    refine Or.inl ⟨hs.1, fun x hx => ?_⟩
    rcases List.mem_cons.1 (hs.2 x hx) with h3 | h3
    · exact absurd (by rw [← h3]; exact hx) (h x.2)
    · exact h3

/-- The contraction of the multipartite complex for a base vertex `(i, b)` of each type, by
recursion over the types. If `τ` has no vertex of the first type `i`, it goes to `(i, b) τ`. If
`τ = (i, b') τ'`, it goes to `((i, b) + (i, b')) c(τ')`, where `c` is the contraction for the other
types. -/
def multipartiteContraction (b : β) : List κ → Finset (κ × β) → Finset (Finset (κ × β))
  | [], _ => ∅
  | i :: l, τ =>
    if τ.filter (fun x => x.1 = i) = ∅ then {insert (i, b) τ}
    else if (i, b) ∈ τ then ∅
    else (multipartiteContraction b l (τ.filter fun x => x.1 ≠ i)).image (insert (i, b)) ∪
      (multipartiteContraction b l (τ.filter fun x => x.1 ≠ i)).image
        (τ.filter (fun x => x.1 = i) ∪ ·)

theorem multipartiteContraction_of_faceOn (b : β) {i : κ} {l : List κ} (hi : i ∉ l)
    {τ : Finset (κ × β)} (hτ : FaceOn l τ) :
    multipartiteContraction b (i :: l) τ = {insert (i, b) τ} := by
  rw [multipartiteContraction, ite_eq_left]
  exact Finset.filter_eq_empty_iff.2 fun x hx h => hi (h ▸ hτ.2 x hx)

theorem multipartiteContraction_insert (b : β) {i : κ} {l : List κ} (hi : i ∉ l) (b' : β)
    {τ : Finset (κ × β)} (hτ : FaceOn l τ) :
    multipartiteContraction b (i :: l) (insert (i, b') τ) = if b' = b then ∅ else
      (multipartiteContraction b l τ).image (insert (i, b)) ∪
        (multipartiteContraction b l τ).image (insert (i, b')) := by
  have h1 : ∀ x ∈ τ, x.1 ≠ i := fun x hx h => hi (h ▸ hτ.2 x hx)
  have h2 : (insert (i, b') τ).filter (fun x => x.1 = i) = {(i, b')} := by
    rw [Finset.filter_insert, ite_eq_left rfl, Finset.filter_false_of_mem h1]
    rfl
  have h3 : (insert (i, b') τ).filter (fun x => x.1 ≠ i) = τ := by
    rw [Finset.filter_insert, ite_eq_right (not_not.2 rfl), Finset.filter_true_of_mem h1]
  have h4 : (i, b) ∈ insert (i, b') τ ↔ b' = b := by
    rw [Finset.mem_insert, or_iff_left (hτ.notMem hi b), Prod.mk.injEq]
    exact ⟨fun h => h.2.symm, fun h => ⟨rfl, h.symm⟩⟩
  rw [multipartiteContraction, h2, h3, ite_eq_right (Finset.singleton_ne_empty _)]
  simp only [h4, Finset.singleton_union]

theorem mem_multipartiteContraction (b : β) {l : List κ} (hl : l.Nodup) {τ : Finset (κ × β)}
    (hτ : FaceOn l τ) {η : Finset (κ × β)} (hη : η ∈ multipartiteContraction b l τ) :
    FaceOn l η ∧ #η = #τ + 1 := by
  induction l generalizing τ η with
  | nil => simp [multipartiteContraction] at hη
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    rcases hτ.cases with h | ⟨b', τ', h, rfl⟩
    · rw [multipartiteContraction_of_faceOn b hi h, Finset.mem_singleton] at hη
      subst hη
      exact ⟨h.insertVertex hi b, Finset.card_insert_of_notMem (h.notMem hi b)⟩
    · rw [multipartiteContraction_insert b hi b' h] at hη
      split_ifs at hη with hb
      · simp at hη
      · rw [Finset.card_insert_of_notMem (h.notMem hi b')]
        rcases Finset.mem_union.1 hη with h1 | h1 <;>
          obtain ⟨ζ, hζ, rfl⟩ := Finset.mem_image.1 h1 <;>
          obtain ⟨h2, h3⟩ := ih hl h hζ
        · exact ⟨h2.insertVertex hi b, by rw [Finset.card_insert_of_notMem (h2.notMem hi b), h3]⟩
        · exact ⟨h2.insertVertex hi b', by rw [Finset.card_insert_of_notMem (h2.notMem hi b'), h3]⟩

/-- Sums over the contraction of a face with a vertex of the first type. -/
theorem sum_multipartiteContraction_insert (b : β) {i : κ} {l : List κ} (hi : i ∉ l) (hl : l.Nodup)
    (b' : β) {τ : Finset (κ × β)} (hτ : FaceOn l τ) (φ : Finset (κ × β) → ZMod 2) :
    ∑ η ∈ multipartiteContraction b (i :: l) (insert (i, b') τ), φ η =
      ∑ ζ ∈ multipartiteContraction b l τ, (φ (insert (i, b) ζ) + φ (insert (i, b') ζ)) := by
  rw [multipartiteContraction_insert b hi b' hτ]
  split_ifs with hb
  · subst hb
    rw [Finset.sum_empty, Finset.sum_eq_zero fun ζ _ => CharTwo.add_self_eq_zero _]
  · have hinj : ∀ a : β, Set.InjOn (insert (i, a) : Finset (κ × β) → Finset (κ × β))
        (multipartiteContraction b l τ) := fun a ζ hζ ζ' hζ' h => by
      have h1 := (mem_multipartiteContraction b hl hτ hζ).1.notMem hi a
      have h2 := (mem_multipartiteContraction b hl hτ hζ').1.notMem hi a
      rw [← Finset.erase_insert h1, h, Finset.erase_insert h2]
    rw [Finset.sum_union, Finset.sum_image (hinj b), Finset.sum_image (hinj b'),
      Finset.sum_add_distrib]
    refine Finset.disjoint_left.2 fun η h1 h2 => ?_
    obtain ⟨ζ, hζ, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨ζ', hζ', h3⟩ := Finset.mem_image.1 h2
    have h4 : (i, b) ∈ insert (i, b') ζ' := h3 ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 h4 with h5 | h5
    · exact hb (Prod.mk.inj h5).2.symm
    · exact (mem_multipartiteContraction b hl hτ hζ').1.notMem hi b h5

theorem cobdTwo_insert {α : Type*} [DecidableEq α] (φ : Finset α → ZMod 2) {v : α} {s : Finset α}
    (hv : v ∉ s) : cobdTwo φ (insert v s) = φ s + ∑ w ∈ s, φ (insert v (s.erase w)) := by
  rw [cobdTwo_apply, Finset.sum_insert hv, Finset.erase_insert hv]
  congr 1
  refine Finset.sum_congr rfl fun w hw => ?_
  have h : v ≠ w := fun h => hv (by rw [h]; exact hw)
  rw [Finset.erase_insert_of_ne h]

/-- The boundary formula of the contraction (Claim 3.2 of arXiv:1407.6303). -/
theorem multipartiteContraction_formula (b : β) {l : List κ} (hl : l.Nodup) {τ : Finset (κ × β)}
    (hτ : FaceOn l τ) (hcard : #τ < l.length) (φ : Finset (κ × β) → ZMod 2) :
    φ τ + ∑ v ∈ τ, ∑ η ∈ multipartiteContraction b l (τ.erase v), φ η =
      ∑ η ∈ multipartiteContraction b l τ, cobdTwo φ η := by
  induction l generalizing τ φ with
  | nil => exact absurd hcard (Nat.not_lt_zero _)
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    rcases hτ.cases with h | ⟨b', τ', h, rfl⟩
    · rw [multipartiteContraction_of_faceOn b hi h, Finset.sum_singleton,
        cobdTwo_insert φ (h.notMem hi b)]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [multipartiteContraction_of_faceOn b hi (h.subset (Finset.erase_subset v τ)),
        Finset.sum_singleton]
    · have hu := h.notMem hi b'
      rw [Finset.card_insert_of_notMem hu, List.length_cons] at hcard
      have h1 := ih hl h (by omega) fun ζ => φ (insert (i, b) ζ) + φ (insert (i, b') ζ)
      rw [sum_multipartiteContraction_insert b hi hl b' h, Finset.sum_insert hu,
        Finset.erase_insert hu, multipartiteContraction_of_faceOn b hi h, Finset.sum_singleton]
      have h2 : ∑ v ∈ τ', ∑ η ∈ multipartiteContraction b (i :: l) ((insert (i, b') τ').erase v),
          φ η = ∑ v ∈ τ', ∑ ζ ∈ multipartiteContraction b l (τ'.erase v),
            (φ (insert (i, b) ζ) + φ (insert (i, b') ζ)) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have h2 : (i, b') ≠ v := fun h2 => hu (by rw [h2]; exact hv)
        rw [Finset.erase_insert_of_ne h2,
          sum_multipartiteContraction_insert b hi hl b' (h.subset (Finset.erase_subset v τ'))]
      rw [h2, ← add_assoc, add_comm (φ (insert (i, b') τ')), h1]
      refine Finset.sum_congr rfl fun ζ hζ => ?_
      have h3 := (mem_multipartiteContraction b hl h hζ).1
      rw [cobdTwo_insert φ (h3.notMem hi b), cobdTwo_insert φ (h3.notMem hi b'), cobdTwo_apply,
        Finset.sum_add_distrib]
      have h4 : ∀ x y z : ZMod 2, y + z = x + y + (x + z) := by decide
      exact h4 _ _ _

/-! ### Counting -/

variable [Fintype κ] [Fintype β]

open scoped Classical in
/-- The faces with `n` vertices and types in `l`. -/
def facesOn (β : Type*) [Fintype β] (l : List κ) (n : ℕ) : Finset (Finset (κ × β)) :=
  univ.filter fun s => FaceOn l s ∧ #s = n

omit [DecidableEq κ] [DecidableEq β] in
theorem mem_facesOn {l : List κ} {n : ℕ} {s : Finset (κ × β)} :
    s ∈ facesOn β l n ↔ FaceOn l s ∧ #s = n := by
  simp [facesOn]

omit [DecidableEq κ] [DecidableEq β] in
theorem facesOn_zero (l : List κ) : facesOn β l 0 = {∅} := by
  ext s
  rw [mem_facesOn, Finset.mem_singleton, Finset.card_eq_zero]
  refine and_iff_right_of_imp ?_
  rintro rfl
  exact ⟨by simp [multipartite], by simp⟩

/-- The faces with types in `i :: l` are those with types in `l` and the sets `(i, a) t`. -/
theorem sum_facesOn_cons {i : κ} {l : List κ} (hi : i ∉ l) (n : ℕ) (w : Finset (κ × β) → ℕ) :
    ∑ s ∈ facesOn β (i :: l) (n + 1), w s = ∑ s ∈ facesOn β l (n + 1), w s +
      ∑ a : β, ∑ t ∈ facesOn β l n, w (insert (i, a) t) := by
  have h1 : facesOn β (i :: l) (n + 1) = facesOn β l (n + 1) ∪
      ((univ : Finset β) ×ˢ facesOn β l n).image fun q => insert (i, q.1) q.2 := by
    ext s
    rw [Finset.mem_union, mem_facesOn, mem_facesOn, Finset.mem_image]
    constructor
    · rintro ⟨h2, h3⟩
      rcases h2.cases with h4 | ⟨a, t, h4, rfl⟩
      · exact Or.inl ⟨h4, h3⟩
      · rw [Finset.card_insert_of_notMem (h4.notMem hi a), Nat.add_right_cancel_iff] at h3
        exact Or.inr ⟨(a, t), Finset.mem_product.2 ⟨Finset.mem_univ _, mem_facesOn.2 ⟨h4, h3⟩⟩, rfl⟩
    · rintro (⟨h2, h3⟩ | ⟨⟨a, t⟩, h2, rfl⟩)
      · exact ⟨⟨h2.1, fun x hx => List.mem_cons_of_mem _ (h2.2 x hx)⟩, h3⟩
      · obtain ⟨h4, h5⟩ := mem_facesOn.1 (Finset.mem_product.1 h2).2
        exact ⟨h4.insertVertex hi a, by rw [Finset.card_insert_of_notMem (h4.notMem hi a), h5]⟩
  rw [h1, Finset.sum_union, Finset.sum_image, Finset.sum_product]
  · rintro ⟨a, t⟩ hq ⟨a', t'⟩ hq' h
    have h2 := (mem_facesOn.1 (Finset.mem_product.1 (Finset.mem_coe.1 hq)).2).1
    have h3 := (mem_facesOn.1 (Finset.mem_product.1 (Finset.mem_coe.1 hq')).2).1
    dsimp only at h h2 h3
    have h4 : (i, a) ∈ insert (i, a') t' := h ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 h4 with h5 | h5
    · obtain rfl := (Prod.mk.inj h5).2
      rw [← Finset.erase_insert (h2.notMem hi a), h, Finset.erase_insert (h3.notMem hi a)]
    · exact absurd h5 (h3.notMem hi a)
  · refine Finset.disjoint_left.2 fun s h2 h3 => ?_
    obtain ⟨⟨a, t⟩, -, rfl⟩ := Finset.mem_image.1 h3
    exact (mem_facesOn.1 h2).1.notMem hi a (Finset.mem_insert_self _ _)

/-- The number of faces with `n` vertices is `C(r, n) m^n`. -/
theorem card_facesOn {l : List κ} (hl : l.Nodup) (n : ℕ) :
    #(facesOn β l n) = l.length.choose n * Fintype.card β ^ n := by
  induction l generalizing n with
  | nil =>
    rcases n with _ | n
    · simp [facesOn_zero]
    · rw [List.length_nil, Nat.choose_zero_succ, zero_mul, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro s hs
      obtain ⟨h1, h2⟩ := mem_facesOn.1 hs
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < #s)
      exact absurd (h1.2 x hx) List.not_mem_nil
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    rcases n with _ | n
    · simp [facesOn_zero]
    · have h := sum_facesOn_cons (β := β) hi n fun _ => 1
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
      rw [h, ih hl, ih hl, List.length_cons, Nat.choose_succ_succ, pow_succ]
      ring

/-- The total number of faces of the contraction, compare (11) of arXiv:1407.6303. -/
theorem sum_card_multipartiteContraction_le (b : β) {l : List κ} (hl : l.Nodup) {n : ℕ}
    (hn : n < l.length) :
    ∑ τ ∈ facesOn β l n, #(multipartiteContraction b l τ) ≤ ∑ j ∈ Finset.range (n + 1),
      (2 * (Fintype.card β - 1)) ^ j * (l.length - 1 - j).choose (n - j) *
        Fintype.card β ^ (n - j) := by
  induction l generalizing n with
  | nil => exact absurd hn (Nat.not_lt_zero _)
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    rcases n with _ | n
    · rw [facesOn_zero, Finset.sum_singleton, multipartiteContraction_of_faceOn b hi
        ⟨by simp [multipartite], by simp⟩]
      simp
    · rw [List.length_cons, Nat.add_lt_add_iff_right] at hn
      rw [sum_facesOn_cons hi, Finset.sum_range_succ', add_comm]
      refine Nat.add_le_add ?_ ?_
      · calc _ ≤ ∑ a : β, if a = b then 0 else
              2 * ∑ t ∈ facesOn β l n, #(multipartiteContraction b l t) := by
              refine Finset.sum_le_sum fun a _ => ?_
              split_ifs with hab
              · refine (Finset.sum_eq_zero fun t ht => ?_).le
                rw [multipartiteContraction_insert b hi a (mem_facesOn.1 ht).1, ite_eq_left hab,
                  Finset.card_empty]
              · rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun t ht => ?_
                rw [multipartiteContraction_insert b hi a (mem_facesOn.1 ht).1, ite_eq_right hab,
                  two_mul]
                exact (Finset.card_union_le _ _).trans
                  (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
          _ = (Fintype.card β - 1) *
              (2 * ∑ t ∈ facesOn β l n, #(multipartiteContraction b l t)) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
              congr 1
              rw [Finset.filter_ne' univ b, Finset.card_erase_of_mem (Finset.mem_univ b),
                Finset.card_univ]
          _ ≤ (Fintype.card β - 1) * (2 * ∑ j ∈ Finset.range (n + 1),
              (2 * (Fintype.card β - 1)) ^ j * (l.length - 1 - j).choose (n - j) *
                Fintype.card β ^ (n - j)) := by
              gcongr
              exact ih hl hn
          _ = _ := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              have h1 : (i :: l).length - 1 - (j + 1) = l.length - 1 - j := by
                simp only [List.length_cons]; omega
              rw [h1, Nat.add_sub_add_right, pow_succ]
              ring
      · calc _ = ∑ s ∈ facesOn β l (n + 1), 1 := by
              refine Finset.sum_congr rfl fun s hs => ?_
              rw [multipartiteContraction_of_faceOn b hi (mem_facesOn.1 hs).1,
                Finset.card_singleton]
          _ = l.length.choose (n + 1) * Fintype.card β ^ (n + 1) := by
              rw [Finset.sum_const, smul_eq_mul, mul_one, card_facesOn hl]
          _ ≤ _ := by simp

/-! ### Transitivity and the theorem -/

/-- The automorphisms of the multipartite complex: the permutations of the vertices that map faces
to faces. -/
def multipartiteAut (κ β : Type*) [DecidableEq κ] [DecidableEq β] :
    Subgroup (Equiv.Perm (κ × β)) :=
  MulAction.stabilizer (Equiv.Perm (κ × β)) (multipartite κ β)

theorem exists_multipartiteAut {s t : Finset (κ × β)} (hs : s ∈ multipartite κ β)
    (ht : t ∈ multipartite κ β) (hst : #s = #t) : ∃ g : multipartiteAut κ β, g • s = t := by
  -- a permutation of the types
  have h1 : ∀ s ∈ multipartite κ β, #(s.image Prod.fst) = #s := fun s hs =>
    Finset.card_image_of_injOn hs
  let e : s.image Prod.fst ≃ t.image Prod.fst :=
    Finset.equivOfCardEq (by rw [h1 s hs, h1 t ht, hst])
  let π : Equiv.Perm κ := Equiv.extendSubtype e
  have hπ : ∀ i ∈ s.image Prod.fst, π i ∈ t.image Prod.fst := fun i hi => by
    rw [show π i = e ⟨i, hi⟩ from Equiv.extendSubtype_apply_of_mem e i hi]
    exact (e ⟨i, hi⟩).2
  -- permutations of the vertices of each type
  have hσ : ∀ i : κ, ∃ σ : Equiv.Perm β, ∀ a a', (i, a) ∈ s → (π i, a') ∈ t → σ a = a' := by
    intro i
    by_cases h : ∃ a a', (i, a) ∈ s ∧ (π i, a') ∈ t
    · obtain ⟨a, a', h2, h3⟩ := h
      refine ⟨Equiv.swap a a', fun x y hx hy => ?_⟩
      obtain rfl : x = a := (Prod.mk.inj (hs (Finset.mem_coe.2 hx) (Finset.mem_coe.2 h2) rfl)).2
      obtain rfl : y = a' := (Prod.mk.inj (ht (Finset.mem_coe.2 hy) (Finset.mem_coe.2 h3) rfl)).2
      exact Equiv.swap_apply_left x y
    · exact ⟨1, fun a a' h2 h3 => absurd ⟨a, a', h2, h3⟩ h⟩
  choose σ hσ using hσ
  let g : Equiv.Perm (κ × β) := (Equiv.sigmaEquivProd κ β).symm.trans
    ((Equiv.sigmaCongr π fun i => σ i).trans (Equiv.sigmaEquivProd κ β))
  have hg : ∀ x : κ × β, g x = (π x.1, σ x.1 x.2) := fun x => rfl
  have hgface : ∀ u : Finset (κ × β), g • u ∈ multipartite κ β ↔ u ∈ multipartite κ β := by
    intro u
    constructor
    · intro h x hx y hy hxy
      refine g.injective (h (Finset.mem_coe.2 (Finset.smul_mem_smul_finset hx))
        (Finset.mem_coe.2 (Finset.smul_mem_smul_finset hy)) ?_)
      change (g x).1 = (g y).1
      rw [hg, hg, hxy]
    · intro h x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_smul_finset] at hx hy
      obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨y, hy, rfl⟩ := hy
      rw [Equiv.Perm.smul_def, Equiv.Perm.smul_def, hg, hg] at hxy
      rw [h (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) (π.injective hxy)]
  refine ⟨⟨g, ?_⟩, ?_⟩
  · rw [multipartiteAut, MulAction.mem_stabilizer_iff]
    ext u
    rw [Set.mem_smul_set_iff_inv_smul_mem, ← hgface, smul_inv_smul]
  · refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [Finset.card_smul_finset, hst])
    obtain ⟨⟨i, a⟩, hy, rfl⟩ := Finset.mem_smul_finset.1 hx
    change g (i, a) ∈ t
    rw [hg]
    obtain ⟨⟨j, a'⟩, h2, h3⟩ := Finset.mem_image.1 (hπ i (Finset.mem_image_of_mem Prod.fst hy))
    dsimp only at h3
    subst h3
    rw [hσ i a a' hy h2]
    exact h2

/-- **Expansion of complete multipartite complexes** (Theorem 3.3 of A. Lubotzky, R. Meshulam and
S. Mozes, arXiv:1407.6303). Let `κ` have `r` elements and `β` have `m ≥ 1` elements. For `n < r` the
complete multipartite complex on `κ × β` is a coboundary expander on the faces with `n` vertices, in
the normalized Hamming norm, with constant
`C(r, n) / ∑_{j ≤ n} (2 (m - 1) / m)^j C(r - 1 - j, n - j)`. -/
theorem isExpanding_multipartite [Nonempty β] {n : ℕ} (hn : n < Fintype.card κ) :
    IsExpanding (normalizedNorm (multipartite κ β)) (multipartite κ β) n
      ((Fintype.card κ).choose n / ∑ j ∈ Finset.range (n + 1),
        (2 * (Fintype.card β - 1) / Fintype.card β : ℝ) ^ j *
          (Fintype.card κ - 1 - j).choose (n - j)) := by
  classical
  obtain ⟨b⟩ := ‹Nonempty β›
  set r := Fintype.card κ with hr
  set m := Fintype.card β with hm
  have hm1 : 1 ≤ m := Fintype.card_pos_iff.2 ⟨b⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  set l := (univ : Finset κ).toList with hl
  have hnodup : l.Nodup := Finset.nodup_toList _
  have hlen : l.length = r := by rw [hl, Finset.length_toList, Finset.card_univ]
  have hface : ∀ s : Finset (κ × β), FaceOn l s ↔ s ∈ multipartite κ β := fun s =>
    ⟨fun h => h.1, fun h => ⟨h, fun x _ => Finset.mem_toList.2 (Finset.mem_univ x.1)⟩⟩
  have hF : SetChain.facesFin (multipartite κ β) n = facesOn β l n := by
    ext s
    rw [SetChain.mem_facesFin, mem_facesOn, hface]
  set Q : ℝ := ∑ j ∈ Finset.range (n + 1), (2 * (m - 1) / m : ℝ) ^ j *
    (r - 1 - j).choose (n - j) with hQ
  have hm2 : (0 : ℝ) ≤ 2 * (m - 1) / m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    exact div_nonneg (by linarith) hm0.le
  have hQ0 : 0 < Q := by
    refine Finset.sum_pos' (fun j _ => by positivity) ⟨0, Finset.mem_range.2 (Nat.succ_pos n), ?_⟩
    have : 0 < (r - 1 - 0).choose (n - 0) := Nat.choose_pos (by omega)
    rw [pow_zero, one_mul]
    exact_mod_cast this
  have hchoose : (0 : ℝ) < r.choose n := by exact_mod_cast Nat.choose_pos hn.le
  have key := isExpanding_of_transitive (G := multipartiteAut κ β) (S := multipartite κ β) (n := n)
    (c := multipartiteContraction b l) (D := Q / r.choose n) (fun g s hs => ?_)
    (fun σ hσ σ' hσ' h h' => exists_multipartiteAut hσ hσ' (h.trans h'.symm))
    (fun τ hτ hτn φ => multipartiteContraction_formula b hnodup ((hface τ).2 hτ)
      (by rw [hτn, hlen]; exact hn) φ)
    (fun τ hτ hτn η hη => by
      obtain ⟨h1, h2⟩ := mem_multipartiteContraction b hnodup ((hface τ).2 hτ) hη
      exact ⟨h1.1, by rw [h2, hτn]⟩) (by positivity) ?_
  · rwa [one_div_div] at key
  · have h1 : (g : Equiv.Perm (κ × β)) • multipartite κ β = multipartite κ β := g.2
    change (g : Equiv.Perm (κ × β)) • s ∈ multipartite κ β
    rw [← h1]
    exact Set.smul_mem_smul_set hs
  · rw [hF, card_facesOn hnodup, hlen]
    have h1 := sum_card_multipartiteContraction_le b hnodup (n := n) (by rw [hlen]; exact hn)
    rw [hlen] at h1
    calc (∑ τ ∈ facesOn β l n, (#(multipartiteContraction b l τ) : ℝ)) ≤
          ((∑ j ∈ Finset.range (n + 1), (2 * (m - 1)) ^ j * (r - 1 - j).choose (n - j) *
            m ^ (n - j) : ℕ) : ℝ) := by exact_mod_cast h1
      _ = Q * m ^ n := by
          push_cast [Nat.cast_sub hm1]
          rw [hQ, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj => ?_
          have h2 : (m : ℝ) ^ n = m ^ j * m ^ (n - j) := by
            rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
          rw [h2, div_pow]
          field_simp
      _ = _ := by
          rw [← hm]
          push_cast
          field_simp

/-- **Expansion of the octahedral sphere** (Section 3.1 of arXiv:1407.6303): for `m = 2`, the
boundary of the cross-polytope with `2 r` vertices, the constant is at least `1` for all `n < r`. -/
theorem isExpanding_octahedral (hβ : Fintype.card β = 2) {n : ℕ} (hn : n < Fintype.card κ) :
    IsExpanding (normalizedNorm (multipartite κ β)) (multipartite κ β) n 1 := by
  have : Nonempty β := Fintype.card_pos_iff.1 (by omega)
  have h := isExpanding_multipartite (β := β) hn
  rw [hβ] at h
  have h1 : ∀ n r : ℕ, n < r →
      ∑ j ∈ Finset.range (n + 1), (r - 1 - j).choose (n - j) = r.choose n := by
    intro n
    induction n with
    | zero => intro r _; simp
    | succ n ih =>
      intro r hr
      obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [Finset.sum_range_succ', Nat.choose_succ_succ, ← ih r (by omega)]
      simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.add_sub_add_right]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      omega
  have h2 : ∑ j ∈ Finset.range (n + 1), (2 * ((2 : ℕ) - 1) / (2 : ℕ) : ℝ) ^ j *
      ((Fintype.card κ - 1 - j).choose (n - j) : ℝ) = (Fintype.card κ).choose n := by
    rw [← h1 n _ hn]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    norm_num
  rw [h2, div_self (by exact_mod_cast (Nat.choose_pos hn.le).ne')] at h
  exact h

end Multipartite

end TopComb.Expansion
