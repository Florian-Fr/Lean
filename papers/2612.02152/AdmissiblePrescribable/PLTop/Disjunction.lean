module

public import AdmissiblePrescribable.PLTop.Transfer
public import AdmissiblePrescribable.PLTop.Extend
public import AdmissiblePrescribable.PL.Moves

@[expose] public section

/-!
# Global disjunction (Thm 6.1): the counting arguments

[paper, Thm 6.1] Let `r ≥ 2`, `d ≥ 5`, `d₁ ≤ ⋯ ≤ d_r ≤ d - 2`, `d_r ≥ 3`,
`∑ dᵢ = (r-1)d`, `K` of dimension `d_r`, and `f` a general-position PL map. Let `σ₁, …, σ_r` be
pairwise disjoint faces with `dim σᵢ = dᵢ`, and `x, y` coincidences on `σ` of opposite signs.
Then there is a general-position PL map `f'` with `f' = f` on `⋂ᵢ (K - σᵢ)` whose signed
`(d₁, …, d_r)`-coincidences are those of `f` except `x` and `y`. `GlobalDisjunctionStmt` is
this statement in the encoding of `PL/Intersection.lean`, as a statement about coincidence
points and their signs. `globalDisjunction_of_stmt` derives from it the counting form
`GlobalDisjunction` (`PL/Moves.lean`) that the codimension-2 theorems use.

The paper's `⌊d/2⌋ ≤ d₁` is dropped, as the remark after [paper, Thm. 7.1] allows. §6 uses it
only to see that the cones `K_{≥σᵢ}`, `K_{≥σⱼ}`, `i ≠ j`, are disjoint. That follows from
`dᵢ ≤ d - 2` and `∑ dᵢ = (r-1)d` (`IsExactCell.disjoint_upCone`, via
`not_subset_of_isExactCell` of `PL/Moves.lean`).

The proof builds maps `f = f₁, …, f_r = f'`. Each `fᵢ` changes `fᵢ₋₁` only over a regular
neighbourhood `U(D)` of a 2-disk `D`, using [paper, Lemma 6.2] (AMSW). It then checks two
properties: (b) `fᵢ` has no `(d₁, …, d_r)`-coincidence over `U(D)` for `i < r`, and (b') `f_r` has
none either. That check is a counting argument over the three kinds of preimage points of
`U(D)` [paper, bullets in Step 1]. These are the statements formalized here:

* `no_interPts_step`, property (b). The preimage of a point of `U` lies in
  `K_{≥σ₁} ⊔ ⋯ ⊔ K_{≥σᵢ}`, `i ≤ r - 1`, or in `K_{≥σᵢ}` together with a small ball inside an open
  face. No `r`-fold coincidence is possible (here `r ≥ 3`).
* `no_interPts_final`, property (b'). This is where `d ≥ 5` and the maximality of `σ_r` enter:
  the case of a ball point forces `r = 2` and `d₁ = d₂ = d - 2`.

Together with `isGP_of_localized` (the coincidences outside `U(D)` are unchanged), these reduce
Thm 6.1 to the PL construction of each step (`PLTop/Disj*.lean`, assembled in
`PLTop/DisjProof.lean`; the route is described in `docs/routes.tex`).
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r N d : ℕ}

/-- Two summands of `prodDim`. -/
private theorem add_dims_le_prodDim {ν : Fin r → Finset (Fin (N + 1))} {l m : Fin r}
    (h : l ≠ m) : dims ν l + dims ν m ≤ prodDim ν := by
  rw [prodDim, ← Finset.sum_pair h]
  exact Finset.sum_le_sum_of_subset (subset_univ _)

/-- [paper, remark after Thm 6.1] For a top cell `σ` and `i ≠ j`, the cones `K_{≥σᵢ}` and
`K_{≥σⱼ}` are disjoint on `|K|` (this replaces the paper's use of `⌊d/2⌋ ≤ d₁`). -/
theorem IsExactCell.disjoint_upCone {K : Cx N} {dd : Fin r → ℕ} (hr : 2 ≤ r)
    (hdd : ∀ i, dd i + 2 ≤ d) (hsum : ∑ i, dd i = (r - 1) * d)
    (hK : ∀ τ ∈ K.faces, ∃ k, #τ ≤ dd k + 1) {σ : Fin r → Finset (Fin (N + 1))}
    (hσ : IsExactCell K dd σ) {i j : Fin r} (hij : i ≠ j) :
    Disjoint (K.space ∩ upCone (σ i)) (K.space ∩ upCone (σ j)) :=
  AdmissiblePrescribable.disjoint_upCone fun _ hρ =>
    not_subset_of_isExactCell hr hdd hsum hK hσ hij hρ

/-- [paper, Thm 6.1] as a statement: the coincidences of `f'` on every cell of dimension
`(r-1)d` are those of `f`, with their signs and their image points in `ℝ^d`, except `x` and `y`;
and `f' = f` outside the cones `K_{≥σᵢ}`.

"General position" is `IsGP ∧ IsStrongGP`, as in the paper. With the weak `IsGP` alone the
statement is false. Take `r = 2`, `d = 6`, `d₁ = d₂ = 3`, and `K` three disjoint 3-simplices
`τ₁, τ₂, τ₃` whose images pass through one point `O = f pᵢ`, `pᵢ ∈ τᵢ`, with `f(τ₂)` bent so that
it meets `f(τ₁)` a second time, with the opposite sign. Then `IsGP` holds. Remove `x = (p₁, p₂)`
and that second coincidence `y` on `σ = (τ₁, τ₂)`. Keeping the coincidences `(p₁, p₃)` of
`(τ₁, τ₃)` and `(p₂, p₃)` of `(τ₂, τ₃)` forces `f' p₁ = f' p₃ = f' p₂`, so `x` stays.
`IsStrongGP` excludes the triple point (`IsStrongGP.eq_of_mem_interPts`). -/
def GlobalDisjunctionStmt (r d : ℕ) : Prop :=
  ∀ dd : Fin r → ℕ, 2 ≤ r → 5 ≤ d → Monotone dd → (∀ i, dd i + 2 ≤ d) → (∃ i, 3 ≤ dd i) →
    ∑ i, dd i = (r - 1) * d →
    ∀ (N : ℕ) (K : Cx N), (∀ σ ∈ K.faces, ∃ i, #σ ≤ dd i + 1) →
    ∀ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsGP K dd f → IsStrongGP K f →
    ∀ σ : Fin r → Finset (Fin (N + 1)), IsExactCell K dd σ →
    ∀ x ∈ interPts f σ, ∀ y ∈ interPts f σ, localSign f σ x = 1 → localSign f σ y = -1 →
      ∃ f' : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsGP K dd f' ∧ IsStrongGP K f' ∧
        (∀ p ∈ K.space, (∀ i, p ∉ upCone (σ i)) → f' p = f p) ∧
        (∀ ν, IsCell K dd ((r - 1) * d) ν → (∀ π : Equiv.Perm (Fin r), tupAct π σ ≠ ν) →
          interPts f' ν = interPts f ν ∧ ∀ z ∈ interPts f' ν, localSign f' ν z = localSign f ν z) ∧
        interPts f' σ = interPts f σ \ {x, y} ∧
        (∀ z ∈ interPts f' σ, localSign f' σ z = localSign f σ z) ∧
        ∀ ν, IsCell K dd ((r - 1) * d) ν → ∀ z ∈ interPts f' ν, ∀ i, f' (z i) = f (z i)

/-- `GlobalDisjunctionStmt` for one dimension vector `dd`. `GlobalDisjunctionStmt.at` checks that
it is the body of `GlobalDisjunctionStmt`. -/
def GlobalDisjunctionStmtAt (r d : ℕ) (dd : Fin r → ℕ) : Prop :=
  ∀ (N : ℕ) (K : Cx N), (∀ σ ∈ K.faces, ∃ i, #σ ≤ dd i + 1) →
    ∀ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsGP K dd f → IsStrongGP K f →
    ∀ σ : Fin r → Finset (Fin (N + 1)), IsExactCell K dd σ →
    ∀ x ∈ interPts f σ, ∀ y ∈ interPts f σ, localSign f σ x = 1 → localSign f σ y = -1 →
      ∃ f' : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsGP K dd f' ∧ IsStrongGP K f' ∧
        (∀ p ∈ K.space, (∀ i, p ∉ upCone (σ i)) → f' p = f p) ∧
        (∀ ν, IsCell K dd ((r - 1) * d) ν → (∀ π : Equiv.Perm (Fin r), tupAct π σ ≠ ν) →
          interPts f' ν = interPts f ν ∧ ∀ z ∈ interPts f' ν, localSign f' ν z = localSign f ν z) ∧
        interPts f' σ = interPts f σ \ {x, y} ∧
        (∀ z ∈ interPts f' σ, localSign f' σ z = localSign f σ z) ∧
        ∀ ν, IsCell K dd ((r - 1) * d) ν → ∀ z ∈ interPts f' ν, ∀ i, f' (z i) = f (z i)

theorem GlobalDisjunctionStmt.at {dd : Fin r → ℕ} (h : GlobalDisjunctionStmt r d) (hr : 2 ≤ r)
    (hd : 5 ≤ d) (hmono : Monotone dd) (hdd : ∀ i, dd i + 2 ≤ d) (h3 : ∃ i, 3 ≤ dd i)
    (hsum : ∑ i, dd i = (r - 1) * d) : GlobalDisjunctionStmtAt r d dd :=
  h dd hr hd hmono hdd h3 hsum

/-- **[paper, Thm 6.1] in codimension `≥ 3`**: `GlobalDisjunctionStmt` for `dᵢ ≤ d - 3`. It is a
special case of Thm 6.1 (`GlobalDisjunctionStmt.codim3`). With it, `mwInput_of_parts` proves
`MWInput` from `MWPosInput` and the codimension-2 inputs. -/
def GlobalDisjunctionStmt3 (r d : ℕ) : Prop :=
  ∀ dd : Fin r → ℕ, 2 ≤ r → 5 ≤ d → Monotone dd → (∀ i, dd i + 3 ≤ d) → (∃ i, 3 ≤ dd i) →
    ∑ i, dd i = (r - 1) * d → GlobalDisjunctionStmtAt r d dd

theorem GlobalDisjunctionStmt.codim3 (h : GlobalDisjunctionStmt r d) :
    GlobalDisjunctionStmt3 r d :=
  fun _ hr hd hmono hdd h3 hsum => h.at hr hd hmono (fun i => by have := hdd i; omega) h3 hsum

/-- The coincidences of sign `s` on a permuted cell are those of sign `twist · s` on the cell. -/
theorem signCount_tupAct (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (π : Equiv.Perm (Fin r))
    (σ : Fin r → Finset (Fin (N + 1))) (s : ℤ) :
    signCount f (tupAct π σ) s = signCount f σ (twist d π σ * s) := by
  unfold signCount
  have hset : {x | x ∈ interPts f (tupAct π σ) ∧ localSign f (tupAct π σ) x = s} =
      tupAct π '' {x | x ∈ interPts f σ ∧ localSign f σ x = twist d π σ * s} := by
    ext z
    constructor
    · rintro ⟨hz, hzs⟩
      rw [interPts_tupAct] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      refine ⟨w, ⟨hw, ?_⟩, rfl⟩
      rw [localSign_tupAct] at hzs
      rw [← hzs, ← mul_assoc, twist_mul_self, one_mul]
    · rintro ⟨w, ⟨hw, hws⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [interPts_tupAct]
        exact Set.mem_image_of_mem _ hw
      · rw [localSign_tupAct, hws, ← mul_assoc, twist_mul_self, one_mul]
  rw [hset, Set.ncard_image_of_injective _ (tupAct_injective π)]

/-- **Theorem 6.1, counting form.** `GlobalDisjunctionStmtAt` implies `GlobalDisjunctionAt`
(`PL/Moves.lean`): on the orbit of `σ` each sign loses exactly one coincidence (`x` or `y`,
permuted), and elsewhere nothing changes. -/
theorem globalDisjunctionAt_of_stmtAt {dd : Fin r → ℕ} (hsum : ∑ i, dd i = (r - 1) * d)
    (h : GlobalDisjunctionStmtAt r d dd) : GlobalDisjunctionAt r d dd := by
  intro N K hK f hf hfs σ hσ x hx y hy hx1 hy1
  obtain ⟨f', hf', hfs', -, hother, hσeq, hσsign, -⟩ := h N K hK f hf hfs σ hσ x hx y hy hx1 hy1
  -- on `σ` itself, each sign loses one coincidence: `x` for `+1`, `y` for `-1`
  have hσcount : ∀ s : ℤ, (s = 1 ∨ s = -1) → signCount f' σ s + 1 = signCount f σ s := by
    intro s hs
    obtain ⟨w, hw, hws, hwxy, hxy⟩ : ∃ w, w ∈ interPts f σ ∧ localSign f σ w = s ∧
        w ∈ ({x, y} : Set (Fin r → Fin (N + 1) → ℝ)) ∧
        ∀ z ∈ ({x, y} : Set (Fin r → Fin (N + 1) → ℝ)), localSign f σ z = s → z = w := by
      rcases hs with rfl | rfl
      · refine ⟨x, hx, hx1, by simp, fun z hz hzs => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with hz | hz
        · exact hz
        · rw [hz, hy1] at hzs
          norm_num at hzs
      · refine ⟨y, hy, hy1, by simp, fun z hz hzs => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with hz | hz
        · rw [hz, hx1] at hzs
          norm_num at hzs
        · exact hz
    have hset : {z | z ∈ interPts f' σ ∧ localSign f' σ z = s} =
        {z | z ∈ interPts f σ ∧ localSign f σ z = s} \ {w} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hz, hzs⟩
        have hz' : z ∈ interPts f σ \ {x, y} := hσeq ▸ hz
        rw [hσsign z hz] at hzs
        exact ⟨⟨hz'.1, hzs⟩, fun hzw => hz'.2 (hzw ▸ hwxy)⟩
      · rintro ⟨⟨hz, hzs⟩, hzw⟩
        have hz' : z ∈ interPts f' σ := by
          rw [hσeq]
          exact ⟨hz, fun hzxy => hzw (hxy z hzxy hzs)⟩
        exact ⟨hz', by rw [hσsign z hz']; exact hzs⟩
    unfold signCount
    rw [hset]
    exact Set.ncard_sdiff_singleton_add_one ⟨hw, hws⟩
      ((hf.finite (hσ.isCell hsum)).subset fun z hz => hz.1)
  refine ⟨f', hf', hfs', fun τ hτ s hs => ⟨?_, fun hnot => ?_⟩⟩
  · rintro ⟨π, rfl⟩
    rw [signCount_tupAct, signCount_tupAct]
    refine hσcount _ ?_
    rcases twist_eq_one_or d π σ with ht | ht <;> rcases hs with rfl | rfl <;> simp [ht]
  · -- off the orbit of `σ` nothing changes
    obtain ⟨heq, hsg⟩ := hother τ (hτ.isCell hsum) hnot
    unfold signCount
    congr 1
    ext z
    constructor
    · rintro ⟨hz, hzs⟩
      exact ⟨heq ▸ hz, by rw [← hsg z hz]; exact hzs⟩
    · rintro ⟨hz, hzs⟩
      have hz' : z ∈ interPts f' τ := heq ▸ hz
      exact ⟨hz', by rw [hsg z hz']; exact hzs⟩

/-- **Theorem 6.1, counting form**, for all `dd` (`globalDisjunctionAt_of_stmtAt`). -/
theorem globalDisjunction_of_stmt (h : GlobalDisjunctionStmt r d) : GlobalDisjunction r d :=
  fun _ hr hd hmono hdd h3 hsum =>
    globalDisjunctionAt_of_stmtAt hsum (h.at hr hd hmono hdd h3 hsum)

/-- **Property (b)** [paper, proof of Thm 6.1, Step 1]. Let `3 ≤ r`, and let `g` send every point
of `|K|` that it maps into `U` either into a cone `K_{≥σⱼ}`, `j ∈ S`, with `#S < r`, or into one
of the balls. A ball lies in an open face, and a ball point shares its image only with points of
`K_{≥σᵢ₀}`. Then `g` has no coincidence over `U` on any cell. -/
theorem no_interPts_step {K : Cx N} {dd : Fin r → ℕ} (hr : 3 ≤ r)
    {σ : Fin r → Finset (Fin (N + 1))} (hσ : ∀ i, (σ i).Nonempty) (S : Finset (Fin r))
    (hS : #S < r) (i₀ : Fin r) {g : (Fin (N + 1) → ℝ) → Fin d → ℝ} {U : Set (Fin d → ℝ)}
    {ι : Type*} (ρ : ι → Finset (Fin (N + 1))) (ball : ι → Set (Fin (N + 1) → ℝ))
    (hball : ∀ j, ball j ⊆ openFace (ρ j))
    (H1 : ∀ p ∈ K.space, g p ∈ U → (∃ i ∈ S, p ∈ upCone (σ i)) ∨ ∃ j, p ∈ ball j)
    (H2 : ∀ j, ∀ p ∈ ball j, ∀ q ∈ K.space, g q = g p → q = p ∨ q ∈ upCone (σ i₀))
    {ν : Fin r → Finset (Fin (N + 1))} (hν : IsPiCell K dd ν) {x : Fin r → Fin (N + 1) → ℝ}
    (hx : x ∈ interPts g ν) (k : Fin r) : g (x k) ∉ U := by
  intro hU
  have hsp : ∀ l, x l ∈ K.space := fun l => face_subset_space (hν.1 l) (hx.1 l)
  have hUl : ∀ l, g (x l) ∈ U := fun l => (hx.2 l k) ▸ hU
  have hsimp : ∀ l, x l ∈ Simplex N := fun l => (hx.1 l).1
  by_cases hb : ∃ l j, x l ∈ ball j
  · obtain ⟨l, j, hlj⟩ := hb
    have hlρ : supp (x l) = ρ j := (hball j hlj).2
    have hm : ∀ m, m ≠ l → x m ∈ upCone (σ i₀) := by
      intro m hml
      rcases H2 j (x l) hlj (x m) (hsp m) (hx.2 m l) with h | h
      · exfalso
        obtain ⟨v, hv⟩ := supp_nonempty_of_mem_simplex (hsimp l)
        exact Finset.disjoint_left.1 (disjoint_supp_of_mem_interPts hν.2.1 hx hml)
          (by rw [h]; exact hv) hv
      · exact h
    have := card_le_of_forall_mem_upCone hν.2.1 hx (univ : Finset Bool)
      (fun b => cond b (σ i₀) (ρ j)) (fun b _ => ?_) (fun m => ?_)
    · simp at this
      omega
    · cases b
      · exact hlρ ▸ supp_nonempty_of_mem_simplex (hsimp l)
      · exact hσ i₀
    · by_cases hml : m = l
      · subst hml
        exact ⟨false, mem_univ _, hsimp m, hlρ.ge⟩
      · exact ⟨true, mem_univ _, hm m hml⟩
  · push Not at hb
    have := card_le_of_forall_mem_upCone hν.2.1 hx S σ (fun i _ => hσ i) fun l => by
      rcases H1 (x l) (hsp l) (hUl l) with h | ⟨j, hj⟩
      · exact h
      · exact absurd hj (hb l j)
    omega

/-- **Property (b')** [paper, proof of Thm 6.1, Step 2]. Here `σ` is a cell with `dim σᵢ = dᵢ`,
`σ_{i_r}` has the largest dimension (so it is a maximal face of `K`), and `d ≥ 5`. The balls lie
in open faces of dimension `d - 2`. Assume:
* (H1) a point of `|K|` mapped into `U` lies in a cone `K_{≥σᵢ}` with `i ≠ i_r`, in
  `relint σ_{i_r}`, or in a ball;
* (H2) a ball point shares its image only with points of `relint σ_{i_r}`;
* (H3) no point of `relint σ_{i_r}` is mapped into `U ∩ B` (Lemma 6.2(ii));
* (H4) every point of `U` that is hit from `relint σᵢ` for all `i ≠ i_r` lies in `B`
  (`B_{r-1} ∩ U(D)` is all of `⋂_{i<r} f(relint σᵢ) ∩ U(D)`).

Then `g` has no coincidence over `U` on any cell. -/
theorem no_interPts_final {K : Cx N} {dd : Fin r → ℕ} (hr : 2 ≤ r) (hd : 5 ≤ d)
    (hsum : ∑ i, dd i = (r - 1) * d) (hK : ∀ ρ ∈ K.faces, ∃ i, #ρ ≤ dd i + 1)
    {σ : Fin r → Finset (Fin (N + 1))} (hσ : IsPiCell K dd σ) (hσd : ∀ i, dims σ i = dd i)
    (ir : Fin r) (hir : ∀ i, dd i ≤ dd ir) {g : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {U B : Set (Fin d → ℝ)} {ι : Type*} (ρ : ι → Finset (Fin (N + 1)))
    (ball : ι → Set (Fin (N + 1) → ℝ)) (hρ : ∀ j, ρ j ∈ K.faces ∧ #(ρ j) + 1 = d)
    (hball : ∀ j, ball j ⊆ openFace (ρ j))
    (H1 : ∀ p ∈ K.space, g p ∈ U →
      (∃ i ≠ ir, p ∈ upCone (σ i)) ∨ p ∈ openFace (σ ir) ∨ ∃ j, p ∈ ball j)
    (H2 : ∀ j, ∀ p ∈ ball j, ∀ q ∈ K.space, g q = g p → q = p ∨ q ∈ openFace (σ ir))
    (H3 : ∀ z ∈ U, z ∈ B → ∀ p ∈ openFace (σ ir), g p ≠ z)
    (H4 : ∀ z ∈ U, (∀ i ≠ ir, ∃ p ∈ openFace (σ i), g p = z) → z ∈ B)
    {ν : Fin r → Finset (Fin (N + 1))} (hν : IsPiCell K dd ν) {x : Fin r → Fin (N + 1) → ℝ}
    (hx : x ∈ interPts g ν) (k : Fin r) : g (x k) ∉ U := by
  intro hU
  have hsp : ∀ l, x l ∈ K.space := fun l => face_subset_space (hν.1 l) (hx.1 l)
  have hUl : ∀ l, g (x l) ∈ U := fun l => (hx.2 l k) ▸ hU
  have hsimp : ∀ l, x l ∈ Simplex N := fun l => (hx.1 l).1
  have hle := hν.prodDim_le
  rw [hsum] at hle
  by_cases hb : ∃ l j, x l ∈ ball j
  · obtain ⟨l, j, hlj⟩ := hb
    have hlρ : supp (x l) = ρ j := (hball j hlj).2
    have hm : ∀ m, m ≠ l → x m ∈ openFace (σ ir) := by
      intro m hml
      rcases H2 j (x l) hlj (x m) (hsp m) (hx.2 m l) with h | h
      · exfalso
        obtain ⟨v, hv⟩ := supp_nonempty_of_mem_simplex (hsimp l)
        exact Finset.disjoint_left.1 (disjoint_supp_of_mem_interPts hν.2.1 hx hml)
          (by rw [h]; exact hv) hv
      · exact h
    have hr2 : r ≤ 2 := by
      have := card_le_of_forall_mem_upCone hν.2.1 hx (univ : Finset Bool)
        (fun b => cond b (σ ir) (ρ j)) (fun b _ => ?_) (fun m => ?_)
      · simpa using this
      · cases b
        · exact K.nonempty_of_mem _ (hρ j).1
        · exact hσ.nonempty ir
      · by_cases hml : m = l
        · subst hml
          exact ⟨false, mem_univ _, hsimp m, hlρ.ge⟩
        · exact ⟨true, mem_univ _, openFace_subset_upCone subset_rfl (hm m hml)⟩
    have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 hr
    obtain ⟨m, hml⟩ := exists_ne l
    have h1 : #(ρ j) ≤ #(ν l) := card_le_card (hlρ ▸ (hx.1 l).2)
    have h2 : #(σ ir) ≤ #(ν m) := card_le_card ((hm m hml).2 ▸ (hx.1 m).2)
    obtain ⟨i, hi⟩ := hK _ (hρ j).1
    have h3 := hir i
    have h4 := (hρ j).2
    have h5 := hσd ir
    have h6 := (hσ.nonempty ir).card_pos
    have h7 := add_dims_le_prodDim (ν := ν) hml.symm
    have hr' : r - 1 = 1 := by omega
    rw [hr', one_mul] at hle
    simp only [dims] at h5 h7
    omega
  · push Not at hb
    have hslot : ∀ l, ∃ i, x l ∈ upCone (σ i) := by
      intro l
      rcases H1 (x l) (hsp l) (hUl l) with ⟨i, -, h⟩ | h | ⟨j, hj⟩
      · exact ⟨i, h⟩
      · exact ⟨ir, openFace_subset_upCone subset_rfl h⟩
      · exact absurd hj (hb l j)
    choose s hs using hslot
    have hinj : Function.Injective s := by
      refine slot_injective hν.2.1 hx s fun l m hlm hdj => ?_
      obtain ⟨v, hv⟩ := hσ.nonempty (s l)
      have hm := (hs m).2
      rw [← hlm] at hm
      exact Finset.disjoint_left.1 hdj ((hs l).2 hv) (hm hv)
    have hbij : Function.Bijective s := Finite.injective_iff_bijective.1 hinj
    have hsub : ∀ l, σ (s l) ⊆ ν l := fun l => (hs l).2.trans (hx.1 l).2
    have hdle : ∀ l ∈ univ, dims σ (s l) ≤ dims ν l := fun l _ => by
      have := card_le_card (hsub l)
      simp only [dims]
      omega
    have hsumσ : ∑ l, dims σ (s l) = (r - 1) * d := by
      rw [hbij.sum_comp (dims σ), ← hsum]
      exact Finset.sum_congr rfl fun i _ => hσd i
    have heq : ∀ l ∈ univ, dims σ (s l) = dims ν l :=
      (Finset.sum_eq_sum_iff_of_le hdle).1
        (le_antisymm (Finset.sum_le_sum hdle) (by rw [hsumσ]; exact hle))
    have hopen : ∀ l, x l ∈ openFace (σ (s l)) := by
      intro l
      have h1 := heq l (mem_univ _)
      have hne1 := (hσ.nonempty (s l)).card_pos
      have hne2 := (hν.nonempty l).card_pos
      simp only [dims] at h1
      have hc : σ (s l) = ν l := eq_of_subset_of_card_le (hsub l) (by omega)
      refine ⟨hsimp l, subset_antisymm ?_ (hs l).2⟩
      rw [hc]
      exact (hx.1 l).2
    obtain ⟨l₀, hl₀⟩ := hbij.2 ir
    have hB : g (x k) ∈ B := H4 _ hU fun i _ => by
      obtain ⟨l, hl⟩ := hbij.2 i
      exact ⟨x l, hl ▸ hopen l, hx.2 l k⟩
    exact H3 _ hU hB (x l₀) (hl₀ ▸ hopen l₀) (hx.2 l₀ k)

end AdmissiblePrescribable

end
