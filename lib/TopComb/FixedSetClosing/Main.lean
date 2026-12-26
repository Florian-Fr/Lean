module

public import TopComb.FixedSetClosing.BrieskornPiece
public import TopComb.FixedSetClosing.ClosedSum
public import TopComb.FixedSetClosing.FixedBrieskorn

@[expose] public section

/-!
# The closed manifold of an involution of finite order on a Brieskorn sphere

Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.8.3 (p. 340). Let `T` be the
change of the signs of the last `2(n - k) + 1` coordinates of the Brieskorn sphere `W_3^{4n+1}`,
with a fixed set of dimension `4k - 1`. If `m` times the class of `T` is zero, `m ≥ 1`, then there
are a closed manifold `C` of dimension `4k` with the index `2m` or `-2m`, and a framed open subset
`P` of `C` with `Hⁱ(C, P) = 0` for `i < 4k`.

* `TopComb.FixedSetClosing.IsClosing`: the properties of `C` and `P`;
* `TopComb.FixedSetClosing.exists_closing`: the theorem.
-/

noncomputable section

open Set Function Topology Manifold TauCeti Module TopologicalSpace

open TopComb.FramedManifolds TopComb.InvolutionSignature TopComb.HomotopySphereInvolution
  TopComb.Brieskorn

open scoped ContDiff Manifold

namespace TopComb.FixedSetClosing

/-- **Closed manifolds with a framed open subset**: the manifold `C` of dimension `4k` is connected
and has the index `2m` or `-2m`, the open subset `P` has a stable framing, and `Hⁱ(C, P) = 0` for
`i < 4k`, for the coefficients `ℤ/2`, `ℚ` and `ℝ`. -/
structure IsClosing (k m : ℕ) (C : Type) [TopologicalSpace C] [ChartedSpace (Euc (4 * k)) C]
    [IsManifold (𝓡 (4 * k)) ∞ C] [T2Space C] [CompactSpace C] (P : Opens C)
    (o : HomologicalOrientation C (Euc (4 * k)) (4 * k)) : Prop where
  connected : ConnectedSpace C
  index : cupIndex (show 2 * k + 2 * k = 4 * k by omega) (topEval (k := ℝ) o (by simp)) = 2 * m ∨
    cupIndex (show 2 * k + 2 * k = 4 * k by omega) (topEval (k := ℝ) o (by simp)) = -(2 * m)
  framing : haveI : IsManifold (𝓡 (4 * k)) 1 P := .of_le (n := ∞) (by simp)
    HasFraming (𝓡 (4 * k)) P ℝ (Euc (4 * k) × ℝ)
  subsingleton_mod : ∀ i < 4 * k, Subsingleton (PairH (ZMod 2) C P i)
  subsingleton_rat : ∀ i < 4 * k, Subsingleton (PairH ℚ C P i)
  subsingleton_real : ∀ i < 4 * k, Subsingleton (PairH ℝ C P i)

namespace IsClosing

variable {k m : ℕ} {C : Type} [TopologicalSpace C] [ChartedSpace (Euc (4 * k)) C]
  [IsManifold (𝓡 (4 * k)) ∞ C] [T2Space C] [CompactSpace C] {P : Opens C}
  {o : HomologicalOrientation C (Euc (4 * k)) (4 * k)} (h : IsClosing k m C P o)

include h

/-- **The restriction** `Hⁱ(C; ℤ/2) → Hⁱ(P; ℤ/2)` is injective for `i < 4k`. -/
theorem injective_mod {i : ℕ} (hi : i < 4 * k) :
    Injective (absPull (k := ZMod 2) (⟨Subtype.val, continuous_subtype_val⟩ : C(P, C)) i) :=
  (injective_iff_map_eq_zero _).2 fun _ ↦
    eq_zero_of_absPull_isOpenEmbedding (s := ⟨Subtype.val, continuous_subtype_val⟩)
      P.isOpenEmbedding' (by
        rw [show range (⟨Subtype.val, continuous_subtype_val⟩ : C(P, C)) = P from Subtype.range_coe]
        exact h.subsingleton_mod i hi)

/-- **The restriction** `Hⁱ(C; ℝ) → Hⁱ(P; ℝ)` is injective for `i < 4k`. -/
theorem injective_real {i : ℕ} (hi : i < 4 * k) :
    Injective (absPull (k := ℝ) (⟨Subtype.val, continuous_subtype_val⟩ : C(P, C)) i) :=
  (injective_iff_map_eq_zero _).2 fun _ ↦
    eq_zero_of_absPull_isOpenEmbedding (s := ⟨Subtype.val, continuous_subtype_val⟩)
      P.isOpenEmbedding' (by
        rw [show range (⟨Subtype.val, continuous_subtype_val⟩ : C(P, C)) = P from Subtype.range_coe]
        exact h.subsingleton_real i hi)

end IsClosing

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ} [ha : ∀ i, NeZero (a i)]

/-- **The closed manifold of an involution of finite order** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem VI.8.3 (p. 340)). Let `T` change the signs of `2(n - k) + 1`
coordinates with the exponent `2` of the Brieskorn sphere of dimension `4n + 1` with the exponents
`3, 2, …, 2`, `1 ≤ k ≤ n`. If `m` times the class of `T` in `Θ_{4k-1}^{4n+1}` is zero, `m ≥ 1`, for
a group structure in which the class of a connected sum is the sum of the classes, then there are a
closed connected oriented smooth manifold `C` of dimension `4k` with the index `2m` or `-2m` and a
stably framed open subset `P` of `C` with `Hⁱ(C, P) = 0` for `i < 4k`. -/
theorem exists_closing {n k m : ℕ} [hn : Fact (2 * Fintype.card ι = 4 * n + 1 + 3)] (hk : 1 ≤ k)
    (hkn : k ≤ n) (hm : 1 ≤ m) {u : ι} (hu : a u = 3) (h₂ : ∀ j, j ≠ u → a j = 2) {s : Finset ι}
    (hs : ∀ i ∈ s, a i = 2) (hcard : s.card = 2 * (n - k) + 1)
    (hS : Nonempty (Brieskorn a ≃ₜ USph (4 * n + 1))) (hF : ∃ z : Brieskorn a, signsChange hs z = z)
    (o : FixedOrientation (𝓡 (4 * n + 1)) (id : Brieskorn a → Brieskorn a) (4 * n + 1))
    (oF : FixedOrientation (𝓡 (4 * n + 1)) (signsChange hs) (4 * k - 1))
    [AddCommGroup (Theta (4 * n + 1) (4 * k - 1))]
    (hadd : ∀ A B C : HomotopySphereInvolution (4 * n + 1) (4 * k - 1), A.IsConnectedSum B C →
      Theta.mk C = Theta.mk A + Theta.mk B)
    (h : m • Theta.mk (signsInvolution hs hS hF o oF) = 0) :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace (Euc (4 * k)) C)
      (_ : IsManifold (𝓡 (4 * k)) ∞ C) (_ : T2Space C) (_ : CompactSpace C) (P : Opens C)
      (o : HomologicalOrientation C (Euc (4 * k)) (4 * k)), IsClosing k m C P o := by
  have hn' := hn.out
  have hus : u ∉ s := fun hus ↦ by
    have := hs u hus
    omega
  have hc' : Fintype.card {i // i ∉ s} = 2 * k - 1 + 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    omega
  have hd : Fact (2 * Fintype.card {i // i ∉ s} = 4 * k - 1 + 3) := ⟨by omega⟩
  have hl : (2 * k - 1 + 1) + (2 * k - 1 + 1) = 4 * k - 1 + 1 := by omega
  let A := signsInvolution hs hS hF o oF
  obtain ⟨i₁, i₂, hA⟩ := exists_fixedStructure_involution A.involution
  let i₁' : ChartedSpace (Euc (4 * k - 1)) {x : Brieskorn a | signsChange hs x = x} := i₁
  have i₂' : IsManifold (𝓡 (4 * k - 1)) ∞ {x : Brieskorn a | signsChange hs x = x} := i₂
  obtain ⟨D, -⟩ := exists_fixedBrieskorn (n := 4 * n + 1) (d := 4 * k - 1) hs hA
  obtain ⟨V, _, _, _, _, _, c, H, o', B, hB, hc, hf, hV, hb, _, hindex⟩ :=
    exists_brieskornPiece (a := fun i : {i // i ∉ s} ↦ a i) (n := 4 * k - 1) (m := 2 * k - 1)
      (u := ⟨u, hus⟩) hc' ⟨k - 1, by omega⟩ hu (fun j hj ↦ h₂ j fun h ↦ hj (Subtype.ext h)) hl ℝ
  obtain ⟨C, _, _, _, _, _, hC, P, oC, ε, hε, h1, h2, h3⟩ :=
    exists_closedSum (by omega) (by omega) (by omega) A hA (hc.comp_diffeomorph D.symm) hf hV o' hB
      hl hb (by rcases hindex with h | h <;> rw [h] <;> norm_num) hadd hm h
  have h4 : cupIndex hl (topEval (k := ℝ) oC (by simp)) = 2 * m ∨
      cupIndex hl (topEval (k := ℝ) oC (by simp)) = -(2 * m) := by
    rw [h1]
    rcases hε with rfl | rfl <;> rcases hindex with h | h <;> rw [h]
    · exact .inl (by ring)
    · exact .inr (by ring)
    · exact .inr (by ring)
    · exact .inl (by ring)
  have key : ∀ D l : ℕ, D = 4 * k - 1 + 1 → l = 2 * k - 1 + 1 → ∀ (h : l + l = D)
      (hD : finrank ℝ (Euc D) = D), ∃ (C : Type) (_ : TopologicalSpace C)
      (_ : ChartedSpace (Euc D) C) (_ : IsManifold (𝓡 D) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (P : Opens C) (o : HomologicalOrientation C (Euc D) D), ConnectedSpace C ∧
      (cupIndex h (topEval (k := ℝ) o hD) = 2 * m ∨
        cupIndex h (topEval (k := ℝ) o hD) = -(2 * m)) ∧
      (haveI : IsManifold (𝓡 D) 1 P := .of_le (n := ∞) (by simp)
       HasFraming (𝓡 D) P ℝ (Euc D × ℝ)) ∧
      ∀ i < D, Subsingleton (PairH (ZMod 2) C P i) ∧ Subsingleton (PairH ℚ C P i) ∧
        Subsingleton (PairH ℝ C P i) := by
    rintro _ _ rfl rfl _ _
    exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, P, oC, hC,
      h4, h2, h3⟩
  obtain ⟨C, _, _, _, _, _, P, o, h5, h6, h7, h8⟩ :=
    key (4 * k) (2 * k) (by omega) (by omega) (by omega) (by simp)
  exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, P, o,
    ⟨h5, h6, h7, fun i hi ↦ (h8 i hi).1, fun i hi ↦ (h8 i hi).2.1, fun i hi ↦ (h8 i hi).2.2⟩⟩

end TopComb.FixedSetClosing
