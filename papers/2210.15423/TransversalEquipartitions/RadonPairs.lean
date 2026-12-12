module

public import TransversalEquipartitions.Reductions
public import TopComb.Tverberg.MultiRadon
public import TopComb.Prescribable.Exact

/-!
# Several Radon pairs for continuous maps: Section 4 and its consequences

* `theorem_4_1`: Theorem 4.1 of arXiv:2210.15423, from the library theorem
  `TopComb.exists_radonPairs_of_admissibleOdd` with the parity lemma
  `TopComb.Dickson.admissibleOdd_mlvz`;
* `proposition_4_2`: Proposition 4.2, the `(ℤ/2)^k` Borsuk–Ulam theorem on `(S^n)^k`, from the
  library criterion `TopComb.Products.exists_zero_of_not_mem_span`;
* `radonForm_U`: for linear maps, the Radon pairs of Theorem 4.1 shrink to minimal ones, which
  is statement (1) of Theorem 3.3 with `c = U(m, k)`;
* `theorem_1_5`, `theorem_1_3`, `theorem_1_3_le` (Theorem 3.3);
* `theorem_1_9_t_neg_one`, `theorem_1_9_three`, `theorem_1_6_t_neg_one`, `theorem_1_6_three`:
  the cases of Theorems 1.9 and 1.6 with `U(m, 2) = ⌈3m/2⌉`, that is `m = 2^s − 1` and `m = 3`;
* `two_radon_pairs`: two Radon pairs among `d + 4` points of `ℝ^d` whose four intersections
  have at most `(d + 4)/4` points (the text after Theorem 1.9).
-/

@[expose] public section

noncomputable section

open Finset Set TopComb
open scoped RealInnerProductSpace

namespace TransversalEquipartitions

/-! ### Definitions -/

/-- `U(m, k) = 2^{k+p-1} + q` for `m = 2^p + q`, `0 ≤ q < 2^p` (Section 4 of
arXiv:2210.15423), with `p = ⌊log₂ m⌋`. -/
def U (m k : ℕ) : ℕ := 2 ^ (k + Nat.log 2 m - 1) + (m - 2 ^ Nat.log 2 m)

theorem U_eq {p q : ℕ} (k : ℕ) (hq : q < 2 ^ p) : U (2 ^ p + q) k = 2 ^ (k + p - 1) + q := by
  have hlog : Nat.log 2 (2 ^ p + q) = p :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  simp only [U, hlog]
  omega

/-- Every `m ≥ 1` is `2^p + q` with `0 ≤ q < 2^p`. -/
theorem exists_pow_add {m : ℕ} (hm : 1 ≤ m) : ∃ p q, q < 2 ^ p ∧ m = 2 ^ p + q := by
  have hp : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hlt := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) m
  rw [Nat.succ_eq_add_one, pow_succ] at hlt
  exact ⟨Nat.log 2 m, m - 2 ^ Nat.log 2 m, by omega, by omega⟩

/-- The parity lemma `Dickson.admissibleOdd_mlvz` in the form `AdmissibleOdd k m (U(m, k))`. -/
theorem admissibleOdd_U {p q : ℕ} (k : ℕ) (hq : q < 2 ^ p) :
    Dickson.AdmissibleOdd k (2 ^ p + q) (2 ^ (k + p - 1) + q) := by
  rw [show k + p - 1 = p + k - 1 by omega]
  exact Dickson.admissibleOdd_mlvz hq

/-- A Radon pair for a map `f : Δ_n → ℝ^d` (Section 1.3 of arXiv:2210.15423): disjoint faces
whose images meet. -/
def IsRadonPairFor {n d : ℕ} (f : (Fin (n + 1) → ℝ) → Fin d → ℝ)
    (σ τ : Finset (Fin (n + 1))) : Prop :=
  Disjoint σ τ ∧ (f '' face σ ∩ f '' face τ).Nonempty

/-- A minimal Radon pair for `f` (Section 3 of arXiv:2210.15423): no proper subface of either
side has an image meeting the image of the other side. -/
def IsMinRadonPairFor {n d : ℕ} (f : (Fin (n + 1) → ℝ) → Fin d → ℝ)
    (σ τ : Finset (Fin (n + 1))) : Prop :=
  IsRadonPairFor f σ τ ∧ (∀ τ' ⊂ τ, f '' face σ ∩ f '' face τ' = ∅) ∧
    ∀ σ' ⊂ σ, f '' face σ' ∩ f '' face τ = ∅

/-! ### Theorem 4.1 and Proposition 4.2 -/

/-- Theorem 4.1 of arXiv:2210.15423: let `F` be a family of subsets of the vertex set `[n + 1]`
of `Δ_n` with `χ(KG^{2^k}(F)) ≤ m` and `f : Δ_n → ℝ^d` continuous, `n ≥ d + U(m, k) + 1`. Then
there are `k` Radon pairs for `f` such that no member of `F` lies in an intersection
`σ_1^± ∩ ⋯ ∩ σ_k^±`. -/
theorem theorem_4_1 {m k d n : ℕ} (hm : 1 ≤ m) (_hk : 1 ≤ k) (_hd : 1 ≤ d)
    (hn : d + U m k + 1 ≤ n) (F : Set (Finset (Fin (n + 1))))
    (hF : FamilyColorable (2 ^ k) m F) (f : (Fin (n + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex n)) :
    ∃ σ τ : Fin k → Finset (Fin (n + 1)), (∀ t, IsRadonPairFor f (σ t) (τ t)) ∧
      AvoidsFamily σ τ F := by
  obtain ⟨p, q, hq, rfl⟩ := exists_pow_add hm
  rw [U_eq k hq] at hn
  exact exists_radonPairs_of_admissibleOdd (admissibleOdd_U k hq) hn F hF f hf

/-- Proposition 4.2 of arXiv:2210.15423 (S. Simon, cited): let `(ℤ/2)^k` act on `(S^n)^k`,
generator `i` antipodally on factor `i`, and on `ℝ^{nk}` by the characters `h_j`, encoded by their
supports (generator `i` changes the sign of coordinate `j` if and only if `i ∈ h j`). If
`P_U = ∏_j ∑_{i ∈ h_j} u_i` equals `u_1^n ⋯ u_k^n` in `𝔽₂[u_1, …, u_k]/(u_1^{n+1}, …, u_k^{n+1})`,
then every continuous equivariant map `(S^n)^k → ℝ^{nk}` has a zero. -/
theorem proposition_4_2 {n k : ℕ} (h : Fin (n * k) → Finset (Fin k))
    (hP : (∏ j, ∑ i ∈ h j, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2))) -
        ∏ i, MvPolynomial.X i ^ n ∈
      Ideal.span (Set.range fun i : Fin k => (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2)) ^
        (n + 1)))
    (F : (Fin k → Examples.Sphere n) → Fin (n * k) → ℝ) (hF : Continuous F)
    (heq : ∀ x i j, F (Function.update x i (-x i)) j = (if i ∈ h j then -1 else 1) * F x j) :
    ∃ x, F x = 0 := by
  classical
  refine Products.exists_zero_of_not_mem_span (fun _ => n) h ?_ F hF heq
  intro hmem
  have htop : (∏ i, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2)) ^ n) ∈
      Ideal.span (Set.range fun i : Fin k =>
        (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2)) ^ (n + 1)) := by
    have := Ideal.sub_mem _ hmem hP
    simpa using this
  refine (Products.not_mem_span_X_pow_iff (fun _ => n) _).mpr ?_ htop
  refine ⟨Finsupp.equivFunOnFinite.symm fun _ => n, fun i => by simp, ?_⟩
  rw [TopComb.prod_X_pow_eq_monomial (fun _ => n), MvPolynomial.coeff_monomial]
  simp

/-! ### Linear maps -/

/-- The vertex images `a`, as a map `Δ_N → ℝ^d` in the coordinates of `Fin d → ℝ`. -/
def linearMap {N d : ℕ} (a : Fin (N + 1) → Pt d) (x : Fin (N + 1) → ℝ) : Fin d → ℝ :=
  WithLp.ofLp (∑ v, x v • a v)

theorem continuous_linearMap {N d : ℕ} (a : Fin (N + 1) → Pt d) : Continuous (linearMap a) :=
  (PiLp.continuous_ofLp 2 _).comp (continuous_finsetSum _ fun v _ =>
    (continuous_apply v).smul continuous_const)

theorem image_face_linearMap {N d : ℕ} (a : Fin (N + 1) → Pt d) (σ : Finset (Fin (N + 1))) :
    linearMap a '' face σ = WithLp.ofLp '' convexHull ℝ (a '' (σ : Set (Fin (N + 1)))) := by
  have hlin : linearMap a = affMap fun v => WithLp.ofLp (a v) := by
    funext x
    simp [linearMap, affMap]
  rw [hlin, affMap_image_face]
  have := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.image_convexHull (a '' σ)
  rw [Set.image_image] at this
  exact this.symm

/-- For linear maps, Radon pairs for the map are Radon pairs of the vertex images. -/
theorem isRadonPairFor_linearMap_iff {N d : ℕ} (a : Fin (N + 1) → Pt d)
    (σ τ : Finset (Fin (N + 1))) : IsRadonPairFor (linearMap a) σ τ ↔ IsRadonPair a σ τ := by
  unfold IsRadonPairFor IsRadonPair
  rw [image_face_linearMap, image_face_linearMap,
    ← Set.image_inter (WithLp.ofLp_injective (p := 2)), Set.image_nonempty]

/-- For linear maps, minimal Radon pairs for the map are minimal Radon pairs of the vertex
images. -/
theorem isMinRadonPairFor_linearMap_iff {N d : ℕ} (a : Fin (N + 1) → Pt d)
    (σ τ : Finset (Fin (N + 1))) :
    IsMinRadonPairFor (linearMap a) σ τ ↔ IsMinRadonPair a σ τ := by
  unfold IsMinRadonPairFor IsMinRadonPair
  simp only [isRadonPairFor_linearMap_iff, image_face_linearMap,
    ← Set.image_inter (WithLp.ofLp_injective (p := 2)), Set.image_eq_empty]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h3, h2⟩

/-- Shrinking the pairs keeps them away from the family. -/
theorem AvoidsFamily.mono {α : Type*} {k : ℕ} {σ τ σ' τ' : Fin k → Finset α}
    {F : Set (Finset α)} (h : AvoidsFamily σ τ F) (hσ : ∀ t, σ' t ⊆ σ t) (hτ : ∀ t, τ' t ⊆ τ t) :
    AvoidsFamily σ' τ' F := by
  intro s A hA hall
  refine h s A hA fun t => (hall t).trans ?_
  cases s t
  · exact hτ t
  · exact hσ t

/-- Theorem 4.1 for linear maps, with the Radon pairs shrunk to minimal ones: statement (1) of
Theorem 3.3 of arXiv:2210.15423 holds with `c = U(m, k)`, for every `d`. -/
theorem radonForm_U {m k : ℕ} (hm : 1 ≤ m) (d : ℕ) : RadonForm (U m k) d k m := by
  intro n hn a F hF
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hadm : Dickson.AdmissibleOdd k m (U m k) := by
    obtain ⟨p, q, hq, rfl⟩ := exists_pow_add hm
    rw [U_eq k hq]
    exact admissibleOdd_U k hq
  obtain ⟨σ, τ, hστ, hav⟩ := exists_radonPairs_of_admissibleOdd hadm (by omega) F hF
    (linearMap a) (continuous_linearMap a).continuousOn
  have hmin (t : Fin k) :=
    ((isRadonPairFor_linearMap_iff a _ _).mp (hστ t)).exists_minimal
  choose σ' hσ' τ' hτ' hmin using hmin
  exact ⟨σ', τ', hmin, AvoidsFamily.mono hav hσ' hτ'⟩

/-- The equipartition bound and the piercing statement with `c = U(m, k)`. -/
theorem affinePiercing_U {m k : ℕ} (hm : 1 ≤ m) : AffinePiercing (U m k) k m := by
  have hc : 1 ≤ U m k := by unfold U; have := Nat.one_le_two_pow (n := k + Nat.log 2 m - 1); omega
  exact affinePiercing_of_linearPiercing hc
    (linearPiercing_of_radonForm fun d _ => radonForm_U hm d)

/-! ### Theorems 1.3 and 1.5 -/

/-- Theorem 1.5 of arXiv:2210.15423: for `m = 2^p + q`, `0 ≤ q < 2^p`, and
`d = 2^{k+p-1} + q`, every finite family of polytopes in `ℝ^d` with `χ(KG^{2^k}) ≤ m` is pierced
by `k` affine hyperplanes. -/
theorem theorem_1_5 {p q k : ℕ} (hq : q < 2 ^ p) {ι : Type} [Finite ι]
    (P : ι → Finset (Pt (2 ^ (k + p - 1) + q)))
    (hP : KGColorable (2 ^ k) (2 ^ p + q)
      fun i => convexHull ℝ (P i : Set (Pt (2 ^ (k + p - 1) + q)))) :
    ∃ H : Fin k → Pt (2 ^ (k + p - 1) + q) × ℝ, (∀ t, (H t).1 ≠ 0) ∧
      Pierces H fun i => convexHull ℝ (P i : Set (Pt (2 ^ (k + p - 1) + q))) := by
  have h := affinePiercing_U (m := 2 ^ p + q) (k := k)
    (by have := Nat.one_le_two_pow (n := p); omega)
  rw [U_eq k hq] at h
  exact h ι P hP

/-- Theorem 1.3 of arXiv:2210.15423 (P. Mani-Levitska, S. Vrećica, R. Živaljević, cited), in
the form `Δ(m, k) ≤ c`: for `m = 2^p + q`, `0 ≤ q < 2^p`, any `m` finite point sets in
`ℝ^{2^{k+p-1}+q}` have a common equipartition by `k` affine hyperplanes. -/
theorem theorem_1_3 {p q k : ℕ} (hq : q < 2 ^ p) :
    PointEquipartProp (2 ^ p + q) k (2 ^ (k + p - 1) + q) := by
  have h := affinePiercing_U (m := 2 ^ p + q) (k := k)
    (by have := Nat.one_le_two_pow (n := p); omega)
  rw [U_eq k hq] at h
  exact theorem_3_3_piercing_equipart h

/-- Theorem 1.3 of arXiv:2210.15423: `Δ(2^p + q, k) ≤ 2^{k+p-1} + q` for `0 ≤ q < 2^p`. -/
theorem theorem_1_3_le {p q k : ℕ} (hq : q < 2 ^ p) :
    pointDelta (2 ^ p + q) k ≤ 2 ^ (k + p - 1) + q :=
  Nat.sInf_le (theorem_1_3 hq)

/-! ### The cases of Theorems 1.6 and 1.9 with `⌈3m/2⌉ = U(m, 2)` -/

theorem U_two_pow_sub_one {s : ℕ} (hs : 1 ≤ s) : U (2 ^ s - 1) 2 = 3 * 2 ^ (s - 1) - 1 := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hP : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have hm : 2 ^ (s + 1) - 1 = 2 ^ s + (2 ^ s - 1) := by rw [pow_succ]; omega
  rw [hm, U_eq 2 (by omega), show 2 + s - 1 = s + 1 by omega, pow_succ,
    show s + 1 - 1 = s by omega]
  omega

theorem U_three : U 3 2 = 5 := by
  have := U_eq (p := 1) (q := 1) 2 (by norm_num)
  simpa using this

/-- Two Radon pairs avoiding a family, with the four intersections written out. -/
theorem avoidsFamily_two {α : Type*} [DecidableEq α] {σ τ : Fin 2 → Finset α} {F : Set (Finset α)}
    (h : AvoidsFamily σ τ F) : ∀ A ∈ F, ¬ A ⊆ σ 0 ∩ σ 1 ∧ ¬ A ⊆ σ 0 ∩ τ 1 ∧
      ¬ A ⊆ τ 0 ∩ σ 1 ∧ ¬ A ⊆ τ 0 ∩ τ 1 := by
  intro A hA
  have key (b₀ b₁ : Bool) : ¬ A ⊆ (if b₀ then σ 0 else τ 0) ∩ (if b₁ then σ 1 else τ 1) := by
    intro hsub
    refine h ![b₀, b₁] A hA fun t => ?_
    fin_cases t
    · exact hsub.trans Finset.inter_subset_left
    · exact hsub.trans Finset.inter_subset_right
  exact ⟨key true true, key true false, key false true, key false false⟩

/-- Theorem 1.9 of arXiv:2210.15423 for `t = −1`: let `m = 2^s − 1`, `s ≥ 1`, `d ≥ 1`, and let
`n + 1 ≥ d + 3m/2 + 2` (the simplex `Δ_n` has the `n + 1` vertices `[n + 1]`). For every family
`F` of subsets of `[n + 1]` with `χ(KG^4(F)) ≤ m` and every continuous `f : Δ_n → ℝ^d` there are
two Radon pairs `(σ^+, σ^-)`, `(τ^+, τ^-)` for `f` none of whose four intersections contains a
member of `F`. -/
theorem theorem_1_9_t_neg_one {s m d n : ℕ} (hs : 1 ≤ s) (hm : m = 2 ^ s - 1) (hd : 1 ≤ d)
    (hn : 2 * d + 3 * m + 4 ≤ 2 * (n + 1)) (F : Set (Finset (Fin (n + 1))))
    (hF : FamilyColorable 4 m F) (f : (Fin (n + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex n)) :
    ∃ σp σm τp τm : Finset (Fin (n + 1)), IsRadonPairFor f σp σm ∧ IsRadonPairFor f τp τm ∧
      ∀ A ∈ F, ¬ A ⊆ σp ∩ τp ∧ ¬ A ⊆ σp ∩ τm ∧ ¬ A ⊆ σm ∩ τp ∧ ¬ A ⊆ σm ∩ τm := by
  have hP : 2 ≤ 2 ^ s := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have hU := U_two_pow_sub_one hs
  have h2 : 2 ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  obtain ⟨σ, τ, hστ, hav⟩ := theorem_4_1 (m := m) (k := 2) (by omega) (by norm_num) hd
    (by rw [hm, hU]; omega) F (by simpa using hF) f hf
  exact ⟨σ 0, τ 0, σ 1, τ 1, hστ 0, hστ 1, avoidsFamily_two hav⟩

/-- Theorem 1.9 of arXiv:2210.15423 for `t = 1`, `s = 1` (also `t = −1`, `s = 2`), that is
`m = 3`: the bound `n + 1 ≥ d + 3m/2 + 2` is `n ≥ d + U(3, 2) + 1 = d + 6`. -/
theorem theorem_1_9_three {d n : ℕ} (hd : 1 ≤ d) (hn : 2 * d + 3 * 3 + 4 ≤ 2 * (n + 1))
    (F : Set (Finset (Fin (n + 1)))) (hF : FamilyColorable 4 3 F)
    (f : (Fin (n + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex n)) :
    ∃ σp σm τp τm : Finset (Fin (n + 1)), IsRadonPairFor f σp σm ∧ IsRadonPairFor f τp τm ∧
      ∀ A ∈ F, ¬ A ⊆ σp ∩ τp ∧ ¬ A ⊆ σp ∩ τm ∧ ¬ A ⊆ σm ∩ τp ∧ ¬ A ⊆ σm ∩ τm := by
  obtain ⟨σ, τ, hστ, hav⟩ := theorem_4_1 (m := 3) (k := 2) (by norm_num) (by norm_num) hd
    (by rw [U_three]; omega) F (by simpa using hF) f hf
  exact ⟨σ 0, τ 0, σ 1, τ 1, hστ 0, hστ 1, avoidsFamily_two hav⟩

/-- Theorem 1.6 of arXiv:2210.15423 for `t = −1`: for `m = 2^s − 1`, `s ≥ 1`, and
`d = ⌈3m/2⌉`, every finite family of polytopes in `ℝ^d` with `χ(KG^4) ≤ m` is pierced by two
affine hyperplanes. -/
theorem theorem_1_6_t_neg_one {s m : ℕ} (hs : 1 ≤ s) (hm : m = 2 ^ s - 1) {ι : Type} [Finite ι]
    (P : ι → Finset (Pt ((3 * m + 1) / 2)))
    (hP : KGColorable 4 m fun i => convexHull ℝ (P i : Set (Pt ((3 * m + 1) / 2)))) :
    ∃ H : Fin 2 → Pt ((3 * m + 1) / 2) × ℝ, (∀ t, (H t).1 ≠ 0) ∧
      Pierces H fun i => convexHull ℝ (P i : Set (Pt ((3 * m + 1) / 2))) := by
  have hP2 : 2 ≤ 2 ^ s := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have h2 : 2 ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hc : (3 * m + 1) / 2 = U m 2 := by
    rw [hm, U_two_pow_sub_one hs]
    omega
  have h := affinePiercing_U (m := m) (k := 2) (by omega)
  rw [← hc] at h
  exact h ι P (by simpa using hP)

/-- Theorem 1.6 of arXiv:2210.15423 for `t = 1`, `s = 1` (also `t = −1`, `s = 2`): for `m = 3`
and `d = ⌈9/2⌉ = 5`, every finite family of polytopes in `ℝ^5` with `χ(KG^4) ≤ 3` is pierced by
two affine hyperplanes. -/
theorem theorem_1_6_three {ι : Type} [Finite ι] (P : ι → Finset (Pt 5))
    (hP : KGColorable 4 3 fun i => convexHull ℝ (P i : Set (Pt 5))) :
    ∃ H : Fin 2 → Pt 5 × ℝ, (∀ t, (H t).1 ≠ 0) ∧
      Pierces H fun i => convexHull ℝ (P i : Set (Pt 5)) := by
  have h := affinePiercing_U (m := 3) (k := 2) (by norm_num)
  rw [U_three] at h
  exact h ι P (by simpa using hP)

/-! ### Two maximally different Radon partitions -/

/-- The text after Theorem 1.9 of arXiv:2210.15423, for Radon pairs: any `d + 4` points of `ℝ^d`
(indexed, repetitions allowed) have two Radon pairs `(A, B)` and `(C, D)` such that each of
`A ∩ C`, `A ∩ D`, `B ∩ C`, `B ∩ D` has at most `(d + 4)/4` points. This is Theorem 4.1 with
`k = 2`, `m = 1` and `F` the family of sets with more than `(d + 4)/4` points. -/
theorem two_radon_pairs {d : ℕ} (a : Fin (d + 4) → Pt d) :
    ∃ A B C D : Finset (Fin (d + 4)), IsRadonPair a A B ∧ IsRadonPair a C D ∧
      4 * (A ∩ C).card ≤ d + 4 ∧ 4 * (A ∩ D).card ≤ d + 4 ∧
      4 * (B ∩ C).card ≤ d + 4 ∧ 4 * (B ∩ D).card ≤ d + 4 := by
  classical
  let F : Set (Finset (Fin (d + 3 + 1))) := {S | d + 4 < 4 * S.card}
  have hF : FamilyColorable (2 ^ 2) 1 F := by
    refine ⟨fun _ => 0, fun _ _ => Nat.one_pos, fun σ hσ hdis => ?_⟩
    exfalso
    have hdisj : (Set.univ : Set (Fin (2 ^ 2))).PairwiseDisjoint σ :=
      fun x _ y _ hxy => hdis x y hxy
    have hcard : ∑ x, (σ x).card ≤ d + 4 := by
      rw [← Finset.card_biUnion fun x _ y _ hxy => hdisj (Set.mem_univ x) (Set.mem_univ y) hxy]
      exact (Finset.card_le_univ _).trans (by simp)
    have hbig (x : Fin (2 ^ 2)) : d + 4 < 4 * (σ x).card := hσ x
    have : 4 * (d + 4) < 4 * ∑ x, (σ x).card := by
      rw [Finset.mul_sum]
      calc 4 * (d + 4) = ∑ _x : Fin (2 ^ 2), (d + 4) := by simp
        _ < ∑ x, 4 * (σ x).card :=
          Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ _⟩ fun x _ => hbig x
    omega
  have hU : U 1 2 = 2 := by
    have := U_eq (p := 0) (q := 0) 2 (by norm_num)
    simpa using this
  obtain ⟨σ, τ, hστ, hav⟩ := exists_radonPairs_of_admissibleOdd (k := 2) (m := 1) (e := 2)
    (by simpa using Dickson.admissibleOdd_mlvz (k := 2) (t := 0) (r := 0) (by norm_num))
    (by omega) F hF (linearMap a) (continuous_linearMap a).continuousOn
  have hR (t : Fin 2) : IsRadonPair a (σ t) (τ t) := (isRadonPairFor_linearMap_iff a _ _).mp (hστ t)
  have h4 := avoidsFamily_two hav
  refine ⟨σ 0, τ 0, σ 1, τ 1, hR 0, hR 1, ?_, ?_, ?_, ?_⟩ <;> by_contra hlt <;> push Not at hlt
  · exact (h4 _ hlt).1 (subset_refl _)
  · exact (h4 _ hlt).2.1 (subset_refl _)
  · exact (h4 _ hlt).2.2.1 (subset_refl _)
  · exact (h4 _ hlt).2.2.2 (subset_refl _)

end TransversalEquipartitions
