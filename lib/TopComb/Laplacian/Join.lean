module

public import TopComb.Laplacian.Cochains
public import TopComb.Leray.Join
public import Mathlib.LinearAlgebra.Basis.Bilinear

/-!
# The spectrum of the Laplacian of a join

Let `X` and `Y` be finite complexes with weights `W₁` and `W₂`, and give the face `s ∪ t` of the
join `X * Y` the weight `W₁ s · W₂ t` (`FaceWeight.join`). For cochains `φ` of `X` and `ψ` of `Y`
let `φ ⋆ ψ` be the cochain `s ∪ t ↦ φ s · ψ t` (`joinProd`). Then

`Δ (φ ⋆ ψ) = Δ φ ⋆ ψ + φ ⋆ Δ ψ`   (`laplacian_joinProd`),

and the eigenvalues of the Laplacian of the join on the faces with `n` vertices are the sums
`λ + μ` of eigenvalues of the Laplacians of `X` and `Y` on the faces with `i` and `j` vertices, for
`i + j = n` (`hasEigenvalue_laplacian_join_iff`). Here the empty face is a face with `0` vertices,
so that the Laplacians of the reduced cochain complexes are used.

A. Duval, V. Reiner, *Shifted simplicial complexes are Laplacian integral*, Trans. Amer. Math.
Soc. 354 (2002), and D. Horak, J. Jost, *Spectra of combinatorial Laplace operators on simplicial
complexes*, Adv. Math. 244 (2013) (arXiv:1105.2712).
-/

@[expose] public section

noncomputable section

open Module Finset

namespace TopComb.Laplacian

open SetChain Cochain Leray

/-! ### The Laplacian on functions -/

section Raw

variable {α : Type*} [LinearOrder α] [Fintype α] {S : Set (Finset α)}

theorem FaceWeight.adj_add (W : FaceWeight S) (φ ψ : Finset α → ℝ) (s : Finset α) :
    W.adj (fun t => φ t + ψ t) s = W.adj φ s + W.adj ψ s := by
  simp only [FaceWeight.adj, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun v _ => by ring

/-- The Laplacian on the faces, as an operator on functions. -/
theorem laplacian_apply_of_mem {W : FaceWeight S} {n : ℕ} (φ : Cochain W n) {s : Finset α}
    (hs : s ∈ S) : laplacian W n φ s = cobd (W.adj φ) s + W.adj (cobd φ) s := by
  have h1 : up W n φ s = W.adj (cobd φ) s := by
    rw [up, LinearMap.comp_apply, coe_adjoint_d]
    simp only [FaceWeight.adj]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : insert v s ∈ S
    · rw [d_apply_of_mem φ h]
    · rw [W.eq_zero h, zero_mul, zero_mul]
  rw [laplacian, LinearMap.add_apply, coe_add, Pi.add_apply, h1]
  congr 1
  cases n with
  | zero =>
    rw [down, LinearMap.zero_apply, coe_zero, Pi.zero_apply]
    refine (Finset.sum_eq_zero fun v _ => ?_).symm
    rw [FaceWeight.adj, Finset.sum_eq_zero, zero_div, mul_zero]
    intro u _
    rw [φ.apply_of_card_ne (s := insert u (s.erase v)) (by simp), mul_zero, mul_zero]
  | succ n => rw [down, LinearMap.comp_apply, d_apply_of_mem _ hs, coe_adjoint_d]

end Raw

/-! ### Joins -/

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {X : Set (Finset α)} {Y : Set (Finset β)}

omit [LinearOrder α] [LinearOrder β] in
theorem sum_lexSum {M : Type*} [AddCommMonoid M] (u : Finset (α ⊕ₗ β)) (F : α ⊕ₗ β → M) :
    ∑ x ∈ u, F x = ∑ a ∈ leftPart u, F (inlLex a) + ∑ b ∈ rightPart u, F (inrLex b) := by
  classical
  have h1 : u = (leftPart u).map ⟨inlLex, inlLex_injective⟩ ∪
      (rightPart u).map ⟨inrLex, inrLex_injective⟩ := by
    ext x
    rcases lexSum_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · simp [(inlLex_ne_inrLex a _).symm]
    · simp [inlLex_ne_inrLex _ b]
  conv_lhs => rw [h1]
  rw [Finset.sum_union, Finset.sum_map, Finset.sum_map]
  · rfl
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨b, -, h⟩ := Finset.mem_map.1 hx'
    exact inlLex_ne_inrLex a b h.symm

omit [LinearOrder α] [LinearOrder β] in
theorem card_eq_add_parts (u : Finset (α ⊕ₗ β)) : #u = #(leftPart u) + #(rightPart u) := by
  have := sum_lexSum u fun _ => 1
  simpa using this

omit [LinearOrder β] in
theorem leftPart_insert_inlLex {_ : DecidableEq (α ⊕ₗ β)} (a : α) (u : Finset (α ⊕ₗ β)) :
    leftPart (insert (inlLex a) u) = insert a (leftPart u) := by
  ext c; simp [inlLex_injective.eq_iff]

omit [LinearOrder α] [LinearOrder β] in
theorem rightPart_insert_inlLex {_ : DecidableEq (α ⊕ₗ β)} (a : α) (u : Finset (α ⊕ₗ β)) :
    rightPart (insert (inlLex a) u) = rightPart u := by
  ext c; simp [(inlLex_ne_inrLex a c).symm]

omit [LinearOrder β] in
theorem leftPart_erase_inlLex {_ : DecidableEq (α ⊕ₗ β)} (a : α) (u : Finset (α ⊕ₗ β)) :
    leftPart (u.erase (inlLex a)) = (leftPart u).erase a := by
  ext c; simp [inlLex_injective.eq_iff]

omit [LinearOrder α] [LinearOrder β] in
theorem rightPart_erase_inlLex {_ : DecidableEq (α ⊕ₗ β)} (a : α) (u : Finset (α ⊕ₗ β)) :
    rightPart (u.erase (inlLex a)) = rightPart u := by
  ext c; simp [(inlLex_ne_inrLex a c).symm]

omit [LinearOrder α] [LinearOrder β] in
theorem leftPart_erase_inrLex {_ : DecidableEq (α ⊕ₗ β)} (b : β) (u : Finset (α ⊕ₗ β)) :
    leftPart (u.erase (inrLex b)) = leftPart u := by
  ext c; simp [inlLex_ne_inrLex c b]

omit [LinearOrder α] in
theorem rightPart_erase_inrLex {_ : DecidableEq (α ⊕ₗ β)} (b : β) (u : Finset (α ⊕ₗ β)) :
    rightPart (u.erase (inrLex b)) = (rightPart u).erase b := by
  ext c; simp [inrLex_injective.eq_iff]

/-- The sign of a vertex of the first part. -/
theorem sgn_inlLex (u : Finset (α ⊕ₗ β)) (a : α) :
    sgn ℝ u (inlLex a) = sgn ℝ (leftPart u) a := by
  rw [sgn, sgn]
  congr 1
  rw [SetChain.pos, SetChain.pos, card_eq_add_parts]
  have h1 : leftPart (u.filter (· < inlLex a)) = (leftPart u).filter (· < a) := by
    ext c
    rw [mem_leftPart, Finset.mem_filter, Finset.mem_filter, mem_leftPart]
    exact and_congr_right fun _ => Sum.Lex.inl_lt_inl_iff
  have h2 : rightPart (u.filter (· < inlLex a)) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
    rw [mem_rightPart, Finset.mem_filter] at hc
    exact Sum.Lex.not_inr_lt_inl hc.2
  rw [h1, h2, Finset.card_empty, add_zero]

/-- The sign of a vertex of the second part. -/
theorem sgn_inrLex (u : Finset (α ⊕ₗ β)) (b : β) :
    sgn ℝ u (inrLex b) = (-1) ^ #(leftPart u) * sgn ℝ (rightPart u) b := by
  rw [sgn, sgn, ← pow_add]
  congr 1
  rw [SetChain.pos, SetChain.pos, card_eq_add_parts]
  have h1 : leftPart (u.filter (· < inrLex b)) = leftPart u := by
    ext c
    rw [mem_leftPart, Finset.mem_filter, mem_leftPart]
    exact and_iff_left (Sum.Lex.inl_lt_inr _ _)
  have h2 : rightPart (u.filter (· < inrLex b)) = (rightPart u).filter (· < b) := by
    ext c
    rw [mem_rightPart, Finset.mem_filter, Finset.mem_filter, mem_rightPart]
    exact and_congr_right fun _ => Sum.Lex.inr_lt_inr_iff
  rw [h1, h2]

/-- The product `u ↦ φ (left part of u) · ψ (right part of u)`. -/
def rawJoinProd (φ : Finset α → ℝ) (ψ : Finset β → ℝ) (u : Finset (α ⊕ₗ β)) : ℝ :=
  φ (leftPart u) * ψ (rightPart u)

/-- The change of the sign of a cochain in every second degree. -/
def altSign {γ : Type*} (φ : Finset γ → ℝ) (s : Finset γ) : ℝ := (-1) ^ #s * φ s

theorem cobd_altSign (φ : Finset α → ℝ) (s : Finset α) :
    cobd (altSign φ) s = -altSign (cobd φ) s := by
  rw [cobd, altSign, cobd, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v hv => ?_
  have h1 := Finset.card_erase_add_one hv
  rw [altSign, ← h1, pow_succ]
  ring

/-- `δ (φ ⋆ ψ) = δ φ ⋆ ψ ± φ ⋆ δ ψ`. -/
theorem cobd_rawJoinProd (φ : Finset α → ℝ) (ψ : Finset β → ℝ) (u : Finset (α ⊕ₗ β)) :
    cobd (rawJoinProd φ ψ) u = rawJoinProd (cobd φ) ψ u + rawJoinProd (altSign φ) (cobd ψ) u := by
  rw [cobd, sum_lexSum, rawJoinProd, rawJoinProd, cobd, cobd, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [sgn_inlLex, rawJoinProd, leftPart_erase_inlLex, rightPart_erase_inlLex, mul_assoc]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [sgn_inrLex, rawJoinProd, leftPart_erase_inrLex, rightPart_erase_inrLex, altSign]
    ring

/-- The weight `W₁ s · W₂ t` of the face `s ∪ t` of a join. -/
def FaceWeight.join (W₁ : FaceWeight X) (W₂ : FaceWeight Y) : FaceWeight (Leray.join X Y) where
  toFun u := W₁ (leftPart u) * W₂ (rightPart u)
  isLowerSet' := isLowerSet_join W₁.isLowerSet W₂.isLowerSet
  pos' _ hu := mul_pos (W₁.pos (mem_join.1 hu).1) (W₂.pos (mem_join.1 hu).2)
  zero' u hu := by
    rw [mem_join, not_and_or] at hu
    rcases hu with h | h
    · rw [W₁.eq_zero h, zero_mul]
    · rw [W₂.eq_zero h, mul_zero]

variable {W₁ : FaceWeight X} {W₂ : FaceWeight Y}

theorem join_apply (u : Finset (α ⊕ₗ β)) :
    W₁.join W₂ u = W₁ (leftPart u) * W₂ (rightPart u) := rfl

variable [Fintype α] [Fintype β] {i j n : ℕ}

omit [LinearOrder α] [LinearOrder β] [Fintype β] in
theorem leftPart_compl [DecidableEq α] {_ : DecidableEq (α ⊕ₗ β)} {_ : Fintype (α ⊕ₗ β)}
    (u : Finset (α ⊕ₗ β)) : leftPart uᶜ = (leftPart u)ᶜ := by
  ext a; simp

omit [LinearOrder α] [LinearOrder β] [Fintype α] in
theorem rightPart_compl [DecidableEq β] {_ : DecidableEq (α ⊕ₗ β)} {_ : Fintype (α ⊕ₗ β)}
    (u : Finset (α ⊕ₗ β)) : rightPart uᶜ = (rightPart u)ᶜ := by
  ext b; simp

theorem adj_altSign (φ : Finset α → ℝ) (s : Finset α) :
    W₁.adj (altSign φ) s = -altSign (W₁.adj φ) s := by
  rw [FaceWeight.adj, altSign, FaceWeight.adj, mul_div_assoc', ← neg_div, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [altSign, Finset.card_insert_of_notMem (Finset.mem_compl.1 hv), pow_succ]
  ring

/-- `δ* (φ ⋆ ψ) = δ* φ ⋆ ψ ± φ ⋆ δ* ψ` on the faces of a join. -/
theorem adj_rawJoinProd (φ : Finset α → ℝ) (ψ : Finset β → ℝ) {u : Finset (α ⊕ₗ β)}
    (hu : u ∈ Leray.join X Y) : (W₁.join W₂).adj (rawJoinProd φ ψ) u =
      rawJoinProd (W₁.adj φ) ψ u + rawJoinProd (altSign φ) (W₂.adj ψ) u := by
  have h1 := W₁.pos (mem_join.1 hu).1
  have h2 := W₂.pos (mem_join.1 hu).2
  refine mul_left_cancel₀ ((W₁.join W₂).pos hu).ne' ?_
  rw [FaceWeight.weight_mul_adj, sum_lexSum, leftPart_compl, rightPart_compl, mul_add]
  congr 1
  · rw [rawJoinProd, join_apply, show W₁ (leftPart u) * W₂ (rightPart u) * (W₁.adj φ (leftPart u) *
      ψ (rightPart u)) = (W₁ (leftPart u) * W₁.adj φ (leftPart u)) * (W₂ (rightPart u) *
      ψ (rightPart u)) by ring, W₁.weight_mul_adj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sgn_inlLex, rawJoinProd, join_apply, leftPart_insert_inlLex, rightPart_insert_inlLex]
    ring
  · rw [rawJoinProd, join_apply, show W₁ (leftPart u) * W₂ (rightPart u) * (altSign φ (leftPart u) *
      W₂.adj ψ (rightPart u)) = (W₁ (leftPart u) * altSign φ (leftPart u)) * (W₂ (rightPart u) *
      W₂.adj ψ (rightPart u)) by ring, W₂.weight_mul_adj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [sgn_inrLex, rawJoinProd, join_apply, leftPart_insert_inrLex, rightPart_insert_inrLex,
      altSign]
    ring

/-- The cochain `φ ⋆ ψ : s ∪ t ↦ φ s · ψ t` of a join, for cochains of degrees `i - 1` and `j - 1`
with `i + j = n`. -/
def joinProd (W₁ : FaceWeight X) (W₂ : FaceWeight Y) (h : i + j = n) :
    Cochain W₁ i →ₗ[ℝ] Cochain W₂ j →ₗ[ℝ] Cochain (W₁.join W₂) n :=
  LinearMap.mk₂ ℝ (fun φ ψ => Cochain.mk (rawJoinProd φ ψ) fun u hu => by
      by_cases h1 : leftPart u ∈ X ∧ #(leftPart u) = i
      · by_cases h2 : rightPart u ∈ Y ∧ #(rightPart u) = j
        · exact absurd ⟨mem_join.2 ⟨h1.1, h2.1⟩, by rw [card_eq_add_parts, h1.2, h2.2, h]⟩ hu
        · rw [rawJoinProd, ψ.mem _ h2, mul_zero]
      · rw [rawJoinProd, φ.mem _ h1, zero_mul])
    (fun φ φ' ψ => Cochain.ext fun u _ _ => add_mul _ _ _)
    (fun c φ ψ => Cochain.ext fun u _ _ => mul_assoc _ _ _)
    (fun φ ψ ψ' => Cochain.ext fun u _ _ => mul_add _ _ _)
    (fun c φ ψ => Cochain.ext fun u _ _ => mul_left_comm _ _ _)

omit [Fintype α] [Fintype β] in
theorem joinProd_apply (h : i + j = n) (φ : Cochain W₁ i) (ψ : Cochain W₂ j) (u : Finset (α ⊕ₗ β)) :
    joinProd W₁ W₂ h φ ψ u = φ (leftPart u) * ψ (rightPart u) := rfl

/-- **The Laplacian of a join**: `Δ (φ ⋆ ψ) = Δ φ ⋆ ψ + φ ⋆ Δ ψ`. -/
theorem laplacian_joinProd (h : i + j = n) (φ : Cochain W₁ i) (ψ : Cochain W₂ j) :
    laplacian (W₁.join W₂) n (joinProd W₁ W₂ h φ ψ) =
      joinProd W₁ W₂ h (laplacian W₁ i φ) ψ + joinProd W₁ W₂ h φ (laplacian W₂ j ψ) := by
  refine Cochain.ext fun u hu _ => ?_
  have hu' := mem_join.1 hu
  rw [laplacian_apply_of_mem _ hu, coe_add, Pi.add_apply, joinProd_apply, joinProd_apply,
    laplacian_apply_of_mem _ hu'.1, laplacian_apply_of_mem _ hu'.2]
  have h1 : cobd ((W₁.join W₂).adj (rawJoinProd φ ψ)) u =
      cobd (fun u => rawJoinProd (W₁.adj φ) ψ u + rawJoinProd (altSign φ) (W₂.adj ψ) u) u :=
    cobd_congr fun v _ => adj_rawJoinProd _ _
      ((W₁.join W₂).mem_of_subset hu (Finset.erase_subset _ _))
  have h2 : cobd (rawJoinProd (φ : Finset α → ℝ) (ψ : Finset β → ℝ)) =
      fun u => rawJoinProd (cobd φ) ψ u + rawJoinProd (altSign φ) (cobd ψ) u :=
    funext fun u => cobd_rawJoinProd _ _ u
  change cobd ((W₁.join W₂).adj (rawJoinProd φ ψ)) u +
    (W₁.join W₂).adj (cobd (rawJoinProd φ ψ)) u = _
  have h3 := cobd_add (rawJoinProd (W₁.adj φ) ψ) (rawJoinProd (altSign φ) (W₂.adj ψ)) u
  rw [h1, h2, FaceWeight.adj_add, adj_rawJoinProd _ _ hu, adj_rawJoinProd _ _ hu]
  refine (congrArg (· + _) (h3.trans (by rw [cobd_rawJoinProd, cobd_rawJoinProd]))).trans ?_
  simp only [rawJoinProd, cobd_altSign, adj_altSign]
  have h4 : ((-1 : ℝ) ^ #(leftPart u)) * (-1) ^ #(leftPart u) = 1 := by
    rw [← mul_pow]; norm_num
  simp only [altSign]
  linear_combination (φ (leftPart u) * cobd (W₂.adj ψ) (rightPart u) +
    φ (leftPart u) * W₂.adj (cobd ψ) (rightPart u)) * h4

/-- **The spectrum of a join** (Duval, Reiner; Horak, Jost): the eigenvalues of the Laplacian of the
join on the faces with `n` vertices are the sums of an eigenvalue for the faces of `X` with `i`
vertices and an eigenvalue for the faces of `Y` with `j` vertices, where `i + j = n`. -/
theorem hasEigenvalue_laplacian_join_iff (W₁ : FaceWeight X) (W₂ : FaceWeight Y) {ν : ℝ} :
    End.HasEigenvalue (laplacian (W₁.join W₂) n) ν ↔
      ∃ i j, i + j = n ∧ ∃ κ μ, End.HasEigenvalue (laplacian W₁ i) κ ∧
        End.HasEigenvalue (laplacian W₂ j) μ ∧ ν = κ + μ := by
  constructor
  · intro hν
    obtain ⟨Φ, hΦ⟩ := hν.exists_hasEigenvector
    obtain ⟨u, hu, hun, hu0⟩ : ∃ u ∈ Leray.join X Y, #u = n ∧ Φ u ≠ 0 := by
      by_contra h
      push Not at h
      exact hΦ.2 (Cochain.ext fun s hs hc => (h s hs hc).trans rfl)
    have hu' := mem_join.1 hu
    have hsum : #(leftPart u) + #(rightPart u) = n := by rw [← card_eq_add_parts, hun]
    refine ⟨_, _, hsum, ?_⟩
    -- the pairing with `Φ` does not vanish on the products of cochains
    let B : Cochain W₁ #(leftPart u) →ₗ[ℝ] Cochain W₂ #(rightPart u) →ₗ[ℝ] ℝ :=
      (joinProd W₁ W₂ hsum).compr₂ (innerₛₗ ℝ Φ)
    have hB : B ≠ 0 := by
      intro h0
      have h1 := LinearMap.congr_fun₂ h0
        (restrict W₁ _ fun s => if s = leftPart u then 1 else 0)
        (restrict W₂ _ fun t => if t = rightPart u then 1 else 0)
      have h2 : B (restrict W₁ _ fun s => if s = leftPart u then 1 else 0)
          (restrict W₂ _ fun t => if t = rightPart u then 1 else 0) =
          W₁.join W₂ u * Φ u := by
        change inner ℝ Φ (joinProd W₁ W₂ hsum _ _) = _
        rw [inner_def, Finset.sum_eq_single u]
        · rw [joinProd_apply, restrict_apply_of_mem _ hu'.1 rfl, restrict_apply_of_mem _ hu'.2 rfl]
          simp
        · intro t _ htu
          by_cases ht : t ∈ Leray.join X Y ∧ #(leftPart t) = #(leftPart u) ∧
              #(rightPart t) = #(rightPart u)
          · rw [joinProd_apply, restrict_apply_of_mem _ (mem_join.1 ht.1).1 ht.2.1,
              restrict_apply_of_mem _ (mem_join.1 ht.1).2 ht.2.2]
            by_cases h3 : leftPart t = leftPart u
            · by_cases h4 : rightPart t = rightPart u
              · refine absurd ?_ htu
                ext x
                rcases lexSum_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
                · rw [← mem_leftPart, h3, mem_leftPart]
                · rw [← mem_rightPart, h4, mem_rightPart]
              · simp [h4]
            · simp [h3]
          · rw [not_and_or, not_and_or] at ht
            rcases ht with h3 | h3 | h3
            · rw [(W₁.join W₂).eq_zero h3, zero_mul]
            · rw [joinProd_apply, Cochain.apply_of_card_ne _ h3]; simp
            · rw [joinProd_apply, Cochain.apply_of_card_ne (n := #(rightPart u)) _ h3]; simp
        · simp
      rw [h1] at h2
      exact mul_ne_zero ((W₁.join W₂).pos hu).ne' hu0 h2.symm
    have hT₁ := isSymmetric_laplacian W₁ #(leftPart u)
    have hT₂ := isSymmetric_laplacian W₂ #(rightPart u)
    obtain ⟨a, b, hab⟩ : ∃ a b,
        B (hT₁.eigenvectorBasis rfl a) (hT₂.eigenvectorBasis rfl b) ≠ 0 := by
      by_contra h
      push Not at h
      refine hB (LinearMap.ext_basis (hT₁.eigenvectorBasis rfl).toBasis
        (hT₂.eigenvectorBasis rfl).toBasis fun a b => ?_)
      simpa using h a b
    refine ⟨hT₁.eigenvalues rfl a, hT₂.eigenvalues rfl b, hT₁.hasEigenvalue_eigenvalues rfl a,
      hT₂.hasEigenvalue_eigenvalues rfl b, ?_⟩
    have h1 := isSymmetric_laplacian (W₁.join W₂) n Φ
      (joinProd W₁ W₂ hsum (hT₁.eigenvectorBasis rfl a) (hT₂.eigenvectorBasis rfl b))
    rw [laplacian_joinProd, hT₁.apply_eigenvectorBasis, hT₂.apply_eigenvectorBasis,
      hΦ.apply_eq_smul, map_smul, LinearMap.smul_apply, map_smul, ← add_smul, inner_smul_left,
      inner_smul_right] at h1
    exact mul_right_cancel₀ hab h1
  · rintro ⟨i, j, hij, κ, μ, hκ, hμ, rfl⟩
    obtain ⟨φ, hφ⟩ := hκ.exists_hasEigenvector
    obtain ⟨ψ, hψ⟩ := hμ.exists_hasEigenvector
    refine End.hasEigenvalue_of_hasEigenvector (x := joinProd W₁ W₂ hij φ ψ)
      ⟨End.mem_eigenspace_iff.2 ?_, ?_⟩
    · rw [laplacian_joinProd, hφ.apply_eq_smul, hψ.apply_eq_smul, map_smul, LinearMap.smul_apply,
        map_smul, add_smul]
    · intro h0
      obtain ⟨s, hs⟩ : ∃ s, φ s ≠ 0 := by
        by_contra h; push Not at h
        exact hφ.2 (Cochain.ext fun s _ _ => (h s).trans rfl)
      obtain ⟨t, ht⟩ : ∃ t, ψ t ≠ 0 := by
        by_contra h; push Not at h
        exact hψ.2 (Cochain.ext fun s _ _ => (h s).trans rfl)
      have h1 := congrArg (fun Ψ : Cochain (W₁.join W₂) n =>
        Ψ (s.image inlLex ∪ t.image inrLex)) h0
      simp only [joinProd_apply, coe_zero, Pi.zero_apply] at h1
      have h2 : leftPart (s.image inlLex ∪ t.image inrLex : Finset (α ⊕ₗ β)) = s := by
        ext a; simp [inlLex_injective.eq_iff, (inlLex_ne_inrLex a _).symm]
      have h3 : rightPart (s.image inlLex ∪ t.image inrLex : Finset (α ⊕ₗ β)) = t := by
        ext b; simp [inrLex_injective.eq_iff, inlLex_ne_inrLex _ b]
      rw [h2, h3] at h1
      exact mul_ne_zero hs ht h1

end TopComb.Laplacian
