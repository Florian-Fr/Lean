module

public import SignRank.GHD
public import TopologicalFLM.Main
public import TopComb.Index.Sphere

@[expose] public section

/-!
# The questions and the conjecture of arXiv:2604.01510

Questions 7, 9, 37 and Conjecture 39 as propositions. Question 37 has a positive answer by the
topological Figiel–Lindenstrauss–Milman theorem of arXiv:2609.10402 (`question_37_answer`, with the
constant `4`), and for sign complexes `question_37_sign`: `ind(S(A)) ≤ 4 log(2N) log(2M)`.
`question_9_imp_conjecture_39`: a positive answer to Question 9 implies Conjecture 39, by
Theorem 17.
-/

noncomputable section
open Set Filter Topology

namespace SignRank
open TopComb TopologicalFLM

/-- A total sign matrix: every entry is `1` or `-1`. -/
def IsTotal {I J : Type*} (A : I → J → ℝ) : Prop := ∀ i j, A i j = 1 ∨ A i j = -1

/-- **Question 7** of arXiv:2604.01510: is there `f : ℕ → ℕ` with `rank^±(A) ≤ f(ind(S(A)))` for
every total sign matrix `A`? -/
def question_7 : Prop :=
  ∃ f : ℕ → ℕ, ∀ (I J : Type) [Fintype I] [Fintype J] (A : I → J → ℝ), IsTotal A →
    ∀ d : ℕ, index (Sign.neg A) = ((d : ℝ) : WithTop ℝ) → signRank A ≤ f d

/-- **Question 9** of arXiv:2604.01510: is there `f : ℕ → ℕ` with `coind(S(A)) ≤ f(VC(A))` for
every total sign matrix `A`? -/
def question_9 : Prop :=
  ∃ f : ℕ → ℕ, ∀ (I J : Type) [Fintype I] [Fintype J] (A : I → J → ℝ), IsTotal A →
    ∀ d : ℕ, CoindexGE (Sign.neg A) d → d ≤ f (Sign.vc A)

/-- **Question 37** of arXiv:2604.01510: does every finite strongly regular free ℤ/2-CW complex
with `N` vertices and `M` inclusion-maximal cells satisfy `ind(K) ≤ O(log N log M)`? The complex
is a nonempty finite strongly regular Hausdorff CW complex `X` with a fixed-point-free involution
permuting its closed cells. -/
def question_37 : Prop :=
  ∃ C : ℝ, ∀ (X : Type) [TopologicalSpace X] [T2Space X] [Nonempty X]
    [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)],
    CW.StrongRegular X → ∀ τ : C(X, X), Function.Involutive τ → (∀ x, τ x ≠ x) →
      CW.PermutesCells τ →
        IndexLE τ ⌊C * Real.log (Nat.card (CW.Vertex X)) * Real.log (Nat.card (CW.Facet X))⌋₊

/-- **Question 37** of arXiv:2604.01510 has a positive answer, with the constant `4`: the
topological Figiel–Lindenstrauss–Milman theorem (Theorem 2 of arXiv:2609.10402). -/
theorem question_37_answer : question_37 :=
  ⟨4, fun _ _ _ _ _ _ h τ hi hf hperm => topologicalFLM h τ hi hf hperm⟩

/-- The consequence of Question 37 for sign complexes stated after it in arXiv:2604.01510: for an
`M × N` partial sign matrix, `ind(S(A)) ≤ 4 log(2N) log(2M)` (Theorem 2 of arXiv:2609.10402 for
sign complexes). -/
theorem question_37_sign {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (A : I → J → ℝ) :
    index (Sign.neg A) ≤
      ((4 * Real.log (2 * (Fintype.card J : ℝ)) * Real.log (2 * (Fintype.card I : ℝ)) : ℝ) :
        WithTop ℝ) :=
  Sign.row_bound A

/-- **Conjecture 39** of arXiv:2604.01510: there is `g : ℕ → ℕ` tending to infinity such that every
completion of `GHD_k^n` to a total sign matrix has VC dimension at least `g k`. -/
def conjecture_39 : Prop :=
  ∃ g : ℕ → ℕ, Tendsto g atTop atTop ∧
    ∀ (n k : ℕ) (A : (Fin n → Bool) → (Fin n → Bool) → ℝ), 2 * k < n → IsTotal A →
      (∀ x y, ghd n k x y ≠ 0 → A x y = ghd n k x y) → g k ≤ Sign.vc A

/-- A total completion `A` of `GHD_k^n` contains `S(GHD_k^n)`: `coind(S(A)) ≥ k` by Theorem 17. -/
theorem coindexGE_completion {n k : ℕ} (h : 2 * k < n) (A : (Fin n → Bool) → (Fin n → Bool) → ℝ)
    (hA : ∀ x y, ghd n k x y ≠ 0 → A x y = ghd n k x y) : CoindexGE (Sign.neg A) k := by
  have hhit (a : Signed.Label (Fin n → Bool)) (l : Signed.Label (Fin n → Bool))
      (hl : Sign.hit (ghd n k) a l) : Sign.hit A a l := by
    rcases a with a | a <;> rcases l with l | l <;>
      simp only [Sign.hit, Sign.val, Sum.elim_inl, Sum.elim_inr] at hl ⊢ <;>
      rw [hA _ _ (by intro h0; rw [h0] at hl; norm_num at hl)] <;> exact hl
  let ι : C(Sign.points (ghd n k), Sign.points A) :=
    ⟨fun p => ⟨p.1, p.2.1, by
      obtain ⟨a, ha⟩ := p.2.2
      exact ⟨a, fun l hl => hhit a l (ha l hl)⟩⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨f, hf⟩ := theorem_17 h
  exact ⟨ι.comp f, fun x => by rw [ContinuousMap.comp_apply, hf]; rfl⟩

/-- The implication of Section 7 of arXiv:2604.01510: a positive answer to Question 9 implies
Conjecture 39. If `coind(S(A)) ≤ f(VC(A))` for total `A`, then every total completion `A` of
`GHD_k^n` has `k ≤ coind(S(A)) ≤ f(VC(A))` by Theorem 17, so `VC(A) ≥ g(k)` for the least `v`
with `k ≤ max_{w ≤ v} f(w)`, and `g(k) → ∞`. -/
theorem question_9_imp_conjecture_39 : question_9 → conjecture_39 := by
  rintro ⟨f, hf⟩
  classical
  -- `F v = max_{w ≤ v} f w`
  let F : ℕ → ℕ := fun v => (Finset.range (v + 1)).sup f
  have hFmono : Monotone F := fun v w hvw =>
    Finset.sup_mono (Finset.range_subset_range.2 (by omega))
  have hle (n k : ℕ) (h : 2 * k < n) (A : (Fin n → Bool) → (Fin n → Bool) → ℝ)
      (hT : IsTotal A) (hA : ∀ x y, ghd n k x y ≠ 0 → A x y = ghd n k x y) :
      k ≤ F (Sign.vc A) :=
    (hf _ _ A hT k (coindexGE_completion h A hA)).trans
      (Finset.le_sup (f := f) (Finset.self_mem_range_succ _))
  -- every `k` is reached: complete `GHD_k^{2k+1}` by `1`
  have hne (k : ℕ) : ∃ v, k ≤ F v := by
    let A : (Fin (2 * k + 1) → Bool) → (Fin (2 * k + 1) → Bool) → ℝ := fun x y =>
      if ghd (2 * k + 1) k x y = 0 then 1 else ghd (2 * k + 1) k x y
    refine ⟨_, hle (2 * k + 1) k (by omega) A (fun x y => ?_) (fun x y h0 => by simp [A, h0])⟩
    simp only [A, ghd]
    split_ifs <;> simp_all
  refine ⟨fun k => Nat.find (hne k), ?_, fun n k A h hT hA =>
    Nat.find_min' (hne k) (hle n k h A hT hA)⟩
  refine Filter.tendsto_atTop_atTop.2 fun b => ⟨F b + 1, fun k hk => ?_⟩
  by_contra hlt
  have := hFmono (le_of_lt (not_le.1 hlt))
  have := Nat.find_spec (hne k)
  omega

end SignRank
