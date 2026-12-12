module

public import TopComb.Embedding.Bilinear
public import TauCeti.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Restrictions and direct sums of nonsingular bilinear maps

A nonsingular bilinear map `ℝ^a × ℝ^b → ℝ^c` restricts to smaller sources and extends to larger
targets, its factors can be exchanged, and two nonsingular bilinear maps with a common first
factor `ℝ^a` add up to a nonsingular bilinear map `ℝ^a × ℝ^{b₁+b₂} → ℝ^{c₁+c₂}`. Iterating the
sum gives `ℝ^a × ℝ^{bk} → ℝ^{ck}`. These produce the lower bounds in every row of Figure 1 of
arXiv:2010.11996; for instance `ℝ⁹ × ℝ^{16k} → ℝ^{16k}` from Lemma 3.1(g).
-/

noncomputable section

namespace TopComb.Embedding

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- Exchanging the factors of a nonsingular bilinear map. -/
theorem Nonsingular.flip {a b c : ℕ} {B : E a →ₗ[ℝ] E b →ₗ[ℝ] E c} (hB : Nonsingular B) :
    Nonsingular B.flip := fun y x h => (hB x y h).symm

/-- Exchanging the factors of a nonsingular bilinear map. -/
theorem exists_nonsingular_flip {a b c : ℕ} (h : ∃ B : E a →ₗ[ℝ] E b →ₗ[ℝ] E c, Nonsingular B) :
    ∃ B : E b →ₗ[ℝ] E a →ₗ[ℝ] E c, Nonsingular B :=
  let ⟨B, hB⟩ := h
  ⟨B.flip, hB.flip⟩

/-- A nonsingular bilinear map `ℝ^{a'} × ℝ^{b'} → ℝ^{c'}` gives one `ℝ^a × ℝ^b → ℝ^c` for
`a ≤ a'`, `b ≤ b'`, `c' ≤ c`. -/
theorem exists_nonsingular_mono {a a' b b' c c' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hc : c' ≤ c)
    (h : ∃ B : E a' →ₗ[ℝ] E b' →ₗ[ℝ] E c', Nonsingular B) :
    ∃ B : E a →ₗ[ℝ] E b →ₗ[ℝ] E c, Nonsingular B := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨La⟩ : Nonempty (E a →ₗᵢ[ℝ] E a') :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr (by simpa using ha)
  obtain ⟨Lb⟩ : Nonempty (E b →ₗᵢ[ℝ] E b') :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr (by simpa using hb)
  obtain ⟨Lc⟩ : Nonempty (E c' →ₗᵢ[ℝ] E c) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr (by simpa using hc)
  refine ⟨(B.compl₂ Lb.toLinearMap).comp La.toLinearMap |>.compr₂ Lc.toLinearMap, ?_⟩
  intro x y hxy
  simp only [LinearMap.compr₂_apply, LinearMap.comp_apply, LinearMap.compl₂_apply,
    LinearIsometry.coe_toLinearMap] at hxy
  rcases hB _ _ (Lc.toLinearMap.map_eq_zero_iff Lc.injective |>.mp hxy) with h | h
  · exact Or.inl (La.toLinearMap.map_eq_zero_iff La.injective |>.mp h)
  · exact Or.inr (Lb.toLinearMap.map_eq_zero_iff Lb.injective |>.mp h)

/-- The direct sum of two nonsingular bilinear maps with a common first factor. -/
theorem exists_nonsingular_sum {a b₁ b₂ c₁ c₂ : ℕ}
    (h₁ : ∃ B : E a →ₗ[ℝ] E b₁ →ₗ[ℝ] E c₁, Nonsingular B)
    (h₂ : ∃ B : E a →ₗ[ℝ] E b₂ →ₗ[ℝ] E c₂, Nonsingular B) :
    ∃ B : E a →ₗ[ℝ] E (b₁+b₂) →ₗ[ℝ] E (c₁+c₂), Nonsingular B := by
  obtain ⟨B₁, hB₁⟩ := h₁
  obtain ⟨B₂, hB₂⟩ := h₂
  let eb : E (b₁+b₂) ≃ₗ[ℝ] E b₁ × E b₂ := LinearEquiv.ofFinrankEq _ _ (by simp)
  let ec : E (c₁+c₂) ≃ₗ[ℝ] E c₁ × E c₂ := LinearEquiv.ofFinrankEq _ _ (by simp)
  let B : E a →ₗ[ℝ] E (b₁+b₂) →ₗ[ℝ] E (c₁+c₂) :=
    LinearMap.mk₂ ℝ (fun x y => ec.symm (B₁ x (eb y).1, B₂ x (eb y).2))
      (fun x x' y => by
        rw [← map_add, Prod.mk_add_mk]
        simp only [map_add, LinearMap.add_apply])
      (fun r x y => by
        rw [← map_smul, Prod.smul_mk]
        simp only [map_smul, LinearMap.smul_apply])
      (fun x y y' => by
        rw [← map_add, Prod.mk_add_mk]
        simp only [map_add, Prod.fst_add, Prod.snd_add])
      (fun r x y => by
        rw [← map_smul, Prod.smul_mk]
        simp only [map_smul, Prod.smul_fst, Prod.smul_snd])
  refine ⟨B, fun x y hxy => ?_⟩
  have h0 : (B₁ x (eb y).1, B₂ x (eb y).2) = 0 := by
    simpa [B] using hxy
  rw [Prod.mk_eq_zero] at h0
  by_cases hx : x = 0
  · exact Or.inl hx
  · right
    have e1 := (hB₁ _ _ h0.1).resolve_left hx
    have e2 := (hB₂ _ _ h0.2).resolve_left hx
    have : eb y = 0 := Prod.ext e1 e2
    simpa using this

/-- The direct sum of `k` copies of a nonsingular bilinear map. -/
theorem exists_nonsingular_mul {a b c : ℕ} (h : ∃ B : E a →ₗ[ℝ] E b →ₗ[ℝ] E c, Nonsingular B)
    (k : ℕ) : ∃ B : E a →ₗ[ℝ] E (b*k) →ₗ[ℝ] E (c*k), Nonsingular B := by
  induction k with
  | zero =>
    refine ⟨0, fun x y _ => Or.inr ?_⟩
    ext i
    exact absurd i.isLt (by simp)
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    exact exists_nonsingular_sum ih h

end TopComb.Embedding
