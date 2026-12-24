module

public import TopComb.Smith.RankEngine
public import TopComb.Smith.HomologyRank

/-!
# The rank inequality with invariants, linear algebra

Let `(Hₐᵐ)` and `(H_bᵐ)` be graded vector spaces and let `Vᵐ`, `Fᵐ` be graded vector spaces with
exact sequences

`H_bᵐ → Vᵐ → Hₐᵐ × Fᵐ → H_bᵐ⁺¹ → Vᵐ⁺¹` and `Hₐᵐ → Vᵐ → H_bᵐ × Fᵐ → Hₐᵐ⁺¹`,

as in the two Smith sequences of an action of a group of prime order `p` with generator `g`
(`Hₐ = H_σ`, `H_b = H_τ`). If the images of `1 - g` on `Vᵐ` lie in the images of `H_bᵐ → Vᵐ`, then

`dim Hₐⁿ + ∑_{i ≥ n} dim Fⁱ ≤ ∑_{i ≥ n} dim ker(1 - g | Vⁱ)`

(`rank_add_tsum_le_tsum_ker`). The ranks of the maps `H_bᵐ → Vᵐ`, which the usual derivation of
Floyd's inequality neglects, account for the difference between `Vⁱ` and the invariants. This is the
algebraic part of T. tom Dieck, *Transformation Groups*, III (6.6).
-/

@[expose] public section

open Module

namespace TopComb

universe w

variable {k : Type*} [Field k]

/-- `rank V = rank (ker f) + rank (range f)` in `ℕ∞`. -/
theorem rankENat_ker_add_range {V W : Type w} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (f : V →ₗ[k] W) :
    rankENat k (LinearMap.ker f) + rankENat k (LinearMap.range f) = rankENat k V := by
  rw [rankENat, rankENat, rankENat, ← map_add, add_comm, LinearMap.rank_range_add_rank_ker]

/-- The rank of a submodule is at most the rank of a larger submodule. -/
theorem rankENat_mono {V : Type w} [AddCommGroup V] [Module k V] {P Q : Submodule k V}
    (h : P ≤ Q) : rankENat k P ≤ rankENat k Q :=
  OrderHomClass.mono Cardinal.toENat (Submodule.rank_mono h)

section Steps

variable {A B V W F B' : Type w} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup F] [Module k F]
  [AddCommGroup B'] [Module k B']

/-- **First step.** For exact sequences `B → V → A × F → B' → W`, `V` finite-dimensional, and an
endomorphism `φ` of `V` whose image lies in the image of `B`,
`dim A + dim F ≤ dim (ker φ) + dim ker(B' → W)`. -/
theorem rankENat_add_le_ker_add_ker {π : B →ₗ[k] V} {ι : V →ₗ[k] A × F} {δ : A × F →ₗ[k] B'}
    {π' : B' →ₗ[k] W} (h₁ : Function.Exact π ι) (h₂ : Function.Exact ι δ)
    (h₃ : Function.Exact δ π') {φ : V →ₗ[k] V} (hφ : LinearMap.range φ ≤ LinearMap.range π)
    (hV : rankENat k V < ⊤) :
    rankENat k A + rankENat k F ≤
      rankENat k (LinearMap.ker φ) + rankENat k (LinearMap.ker π') := by
  have e1 := rankENat_ker_add_range δ
  rw [h₂.linearMap_ker_eq, ← h₃.linearMap_ker_eq, rankENat_prod] at e1
  rw [← e1]
  gcongr
  have e2 := rankENat_ker_add_range ι
  rw [h₁.linearMap_ker_eq] at e2
  have e3 := rankENat_ker_add_range φ
  have hr := rankENat_mono (k := k) hφ
  have hfin : rankENat k (LinearMap.range φ) ≠ ⊤ :=
    ((le_add_self.trans e3.le).trans_lt hV).ne
  refine (ENat.add_le_add_iff_left hfin).1 ?_
  calc rankENat k (LinearMap.range φ) + rankENat k (LinearMap.range ι)
      ≤ rankENat k (LinearMap.range π) + rankENat k (LinearMap.range ι) := by gcongr
    _ = rankENat k (LinearMap.range φ) + rankENat k (LinearMap.ker φ) := by
      rw [e2, ← e3, add_comm]

/-- **Second step.** For an exact sequence `V → B × F → A`, `V` finite-dimensional, a map `π : B → V`
and an endomorphism `φ` of `V` whose image lies in the image of `π`,
`dim (ker π) + dim F ≤ dim (ker φ) + dim A`. -/
theorem rankENat_ker_add_le_ker_add {ι : V →ₗ[k] B × F} {δ : B × F →ₗ[k] A} {π : B →ₗ[k] V}
    (h : Function.Exact ι δ) {φ : V →ₗ[k] V} (hφ : LinearMap.range φ ≤ LinearMap.range π)
    (hV : rankENat k V < ⊤) :
    rankENat k (LinearMap.ker π) + rankENat k F ≤
      rankENat k (LinearMap.ker φ) + rankENat k A := by
  have e1 := rankENat_le_of_exact h
  rw [rankENat_prod, ← rankENat_ker_add_range π, ← rankENat_ker_add_range φ] at e1
  have hfin : rankENat k (LinearMap.range π) ≠ ⊤ :=
    ((rankENat_mono (k := k) (le_top : LinearMap.range π ≤ ⊤)).trans_lt
      ((rankENat_congr (Submodule.topEquiv (R := k) (M := V))).trans_lt hV)).ne
  refine (ENat.add_le_add_iff_left hfin).1 ?_
  calc rankENat k (LinearMap.range π) + (rankENat k (LinearMap.ker π) + rankENat k F)
      = rankENat k (LinearMap.ker π) + rankENat k (LinearMap.range π) + rankENat k F := by
        rw [← add_assoc, add_comm (rankENat k (LinearMap.range π))]
    _ ≤ rankENat k (LinearMap.ker φ) + rankENat k (LinearMap.range φ) + rankENat k A := e1
    _ ≤ rankENat k (LinearMap.ker φ) + rankENat k (LinearMap.range π) + rankENat k A := by
        gcongr
        exact rankENat_mono hφ
    _ = rankENat k (LinearMap.range π) + (rankENat k (LinearMap.ker φ) + rankENat k A) := by
        rw [← add_assoc, add_comm (rankENat k (LinearMap.range π))]

end Steps

/-- **The rank inequality with invariants.** Let `H_bᵐ → Vᵐ → Hₐᵐ × Fᵐ → H_bᵐ⁺¹ → Vᵐ⁺¹` and
`Vᵐ → H_bᵐ × Fᵐ → Hₐᵐ⁺¹` be exact with finite-dimensional `Vᵐ`, let `φᵐ` be endomorphisms of `Vᵐ`
whose images lie in the images of `H_bᵐ`, and let `Hₐᵐ = H_bᵐ = 0` for large `m`. Then
`dim Hₐⁿ + ∑_{i ≥ n} dim Fⁱ ≤ ∑_{i ≥ n} dim (ker φⁱ)`. -/
theorem rank_add_tsum_le_tsum_ker {A B V F : ℕ → Type w} [∀ m, AddCommGroup (A m)]
    [∀ m, Module k (A m)] [∀ m, AddCommGroup (B m)] [∀ m, Module k (B m)]
    [∀ m, AddCommGroup (V m)] [∀ m, Module k (V m)] [∀ m, AddCommGroup (F m)]
    [∀ m, Module k (F m)] (π : ∀ m, B m →ₗ[k] V m) (ι : ∀ m, V m →ₗ[k] A m × F m)
    (δ : ∀ m, A m × F m →ₗ[k] B (m + 1)) (ι' : ∀ m, V m →ₗ[k] B m × F m)
    (δ' : ∀ m, B m × F m →ₗ[k] A (m + 1)) (h₁ : ∀ m, Function.Exact (π m) (ι m))
    (h₂ : ∀ m, Function.Exact (ι m) (δ m)) (h₃ : ∀ m, Function.Exact (δ m) (π (m + 1)))
    (h' : ∀ m, Function.Exact (ι' m) (δ' m)) (φ : ∀ m, V m →ₗ[k] V m)
    (hφ : ∀ m, LinearMap.range (φ m) ≤ LinearMap.range (π m)) (hV : ∀ m, rankENat k (V m) < ⊤)
    (hA : ∃ N, ∀ m, N ≤ m → Subsingleton (A m)) (hB : ∃ N, ∀ m, N ≤ m → Subsingleton (B m))
    (n : ℕ) :
    rankENat k (A n) + ∑' j : Set.Ici n, rankENat k (F j) ≤
      ∑' j : Set.Ici n, rankENat k (LinearMap.ker (φ j)) := by
  obtain ⟨N₁, hN₁⟩ := hA
  obtain ⟨N₂, hN₂⟩ := hB
  -- Floyd's descending induction for the two sequences `dim Hₐᵐ` and `dim ker (H_bᵐ → Vᵐ)`
  have h := floyd_engine (p := 3)
    (a := fun i m => if i = 1 then rankENat k (A m) else rankENat k (LinearMap.ker (π m)))
    (b := fun m => rankENat k (F m)) (c := fun m => rankENat k (LinearMap.ker (φ m)))
    (fun i hi hi2 m => ?_) ⟨max N₁ N₂, fun i _ _ m hm => ?_⟩ (i := 1) le_rfl (by omega) n
  · simpa using h
  · obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    · simpa [add_comm] using rankENat_add_le_ker_add_ker (h₁ m) (h₂ m) (h₃ m) (hφ m) (hV m)
    · simpa [add_comm] using rankENat_ker_add_le_ker_add (h' m) (hφ m) (hV m)
  · have := hN₁ m (le_of_max_le_left hm)
    have := hN₂ m (le_of_max_le_right hm)
    split_ifs
    · exact rankENat_eq_zero
    · exact rankENat_eq_zero

end TopComb
