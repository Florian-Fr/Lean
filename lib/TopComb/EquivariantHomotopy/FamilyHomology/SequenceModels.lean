module

public import TopComb.EquivariantHomotopy.FamilyHomology.UnionModels

/-!
# Classifying spaces of unions of increasing sequences of families

Let `𝔉₀ ⊆ 𝔉₁ ⊆ ⋯` be families of subgroups of `G` and let the `G`-space `P` be the union of
`G`-subspaces `A₀ ⊆ A₁ ⊆ ⋯`, with the colimit topology, such that `A_n` is a classifying space for
`𝔉_n` and `A_n ⊆ A_{n+1}` is a closed `G`-cofibration. Then `P` is a classifying space for the union
of the families (`isFamilyClassifying_iUnion`); compare T. tom Dieck, *Transformation Groups*
(de Gruyter, 1987), (II.7.8), Exercise 2.

* `exists_function_of_sequence`: there is an invariant function on `P` which is `1` on `A₀` and
  whose positive set has a `G`-map to `A₀`;
* `subgroupContractible_sequence`: `P` is `H`-contractible if all `A_n` are.
-/

@[expose] public section

noncomputable section

open Set Function unitInterval Topology MulAction

namespace TopComb

universe u

section Colimit

variable {P : Type*} [TopologicalSpace P] {A : ℕ → Set P}

omit [TopologicalSpace P] in
/-- Functions `u_k : A_k → Y` which agree on the subsets `A_k` have a common extension. -/
theorem exists_sequence_limit {Y : Type*} (hmono : Monotone A) (hcov : ∀ x, ∃ n, x ∈ A n)
    (u : ℕ → P → Y) (h : ∀ k, ∀ x ∈ A k, u (k + 1) x = u k x) :
    ∃ U : P → Y, ∀ k, ∀ x ∈ A k, U x = u k x := by
  classical
  have key : ∀ k j, ∀ x ∈ A k, u (k + j) x = u k x := fun k j x hx => by
    induction j with
    | zero => rfl
    | succ j ih => exact (h (k + j) x (hmono (Nat.le_add_right k j) hx)).trans ih
  refine ⟨fun x => u (Nat.find (hcov x)) x, fun k x hx => ?_⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.find_min' (hcov x) hx)
  have h1 := key _ j x (Nat.find_spec (hcov x))
  rw [← hj] at h1
  exact h1.symm

theorem continuous_of_sequence
    (hcol : ∀ C : Set P, (∀ n, IsClosed ((↑) ⁻¹' C : Set (A n))) → IsClosed C)
    {Y : Type*} [TopologicalSpace Y] {f : P → Y} (h : ∀ n, Continuous fun x : A n => f x) :
    Continuous f :=
  continuous_iff_isClosed.2 fun _ hC => hcol _ fun n => hC.preimage (h n)

theorem continuousOn_of_sequence
    (hcol : ∀ C : Set P, (∀ n, IsClosed ((↑) ⁻¹' C : Set (A n))) → IsClosed C)
    {Y : Type*} [TopologicalSpace Y] {f : P → Y} {V : Set P} (hV : IsOpen V)
    (h : ∀ n, ContinuousOn (fun x : A n => f x) ((↑) ⁻¹' V)) : ContinuousOn f V := by
  refine (continuousOn_open_iff hV).2 fun t ht => ?_
  refine isClosed_compl_iff.1 (hcol _ fun n => ?_)
  have := (continuousOn_open_iff (hV.preimage continuous_subtype_val)).1 (h n) t ht
  exact this.isClosed_compl

/-- A homotopy on `P` is continuous if its restrictions to the subspaces `A_n` are. -/
theorem continuous_homotopy_of_sequence
    (hcol : ∀ C : Set P, (∀ n, IsClosed ((↑) ⁻¹' C : Set (A n))) → IsClosed C)
    (hcov : ∀ x, ∃ n, x ∈ A n) {Y : Type*} [TopologicalSpace Y] {f : I × P → Y}
    (h : ∀ n, Continuous fun q : I × A n => f (q.1, q.2)) : Continuous f := by
  have h1 (x : P) : Continuous fun t : I => f (t, x) := by
    obtain ⟨n, hn⟩ := hcov x
    exact (h n).comp (continuous_id.prodMk (continuous_const (y := (⟨x, hn⟩ : A n))))
  let g : P → C(I, Y) := fun x => ⟨fun t => f (t, x), h1 x⟩
  have hg : Continuous g := continuous_of_sequence hcol fun n =>
    ContinuousMap.continuous_of_continuous_uncurry _ ((h n).comp continuous_swap)
  exact continuous_eval.comp ((hg.comp continuous_snd).prodMk continuous_fst)

end Colimit

section Sequence

variable {G : Type u} [Group G] {P : Type u} [TopologicalSpace P] [MulAction G P]
  {A : ℕ → SubMulAction G P}

/-- **Contractibility of the union of a sequence.** Let `P` be the union of `A₀ ⊆ A₁ ⊆ ⋯` with the
colimit topology, and let `D_k` be an `H`-homotopy of `A_{k+1}` relative to `A_k` from the identity
to a map with values in `A_k`. If `A₀` is `H`-contractible, then `P` is `H`-contractible. -/
theorem subgroupContractible_sequence (hmono : ∀ n, A n ≤ A (n + 1)) (hcov : ∀ x, ∃ n, x ∈ A n)
    (hcol : ∀ C : Set P, (∀ n, IsClosed ((↑) ⁻¹' C : Set (A n))) → IsClosed C) {H : Subgroup G}
    (h₀ : SubgroupContractible H (A 0)) (D : ∀ k, C(I × A (k + 1), A (k + 1)))
    (hD : ∀ k t (a : H) x, D k (t, a • x) = a • D k (t, x)) (hD0 : ∀ k x, D k (0, x) = x)
    (hDA : ∀ k t, ∀ x : A (k + 1), (x : P) ∈ A k → D k (t, x) = x)
    (hD1 : ∀ k x, (D k (1, x) : P) ∈ A k) : SubgroupContractible H P := by
  classical
  let d (k : ℕ) (t : I) (x : P) : P := if h : x ∈ A (k + 1) then D k (t, ⟨x, h⟩) else x
  have hd {k : ℕ} {x : P} (h : x ∈ A (k + 1)) (t : I) : d k t x = D k (t, ⟨x, h⟩) :=
    dite_eq_left h
  let s (k : ℕ) (t : I) : I := projIcc 0 1 zero_le_one (2 ^ (k + 1) * (t : ℝ) - 1)
  have hs (k : ℕ) : Continuous (s k) := continuous_projIcc.comp (by fun_prop)
  have hs0 (k : ℕ) (t : I) (h : (t : ℝ) ≤ (1 / 2) ^ (k + 1)) : s k t = 0 := by
    refine projIcc_of_le_left _ (sub_nonpos.2 ?_)
    calc (2 : ℝ) ^ (k + 1) * t ≤ 2 ^ (k + 1) * (1 / 2) ^ (k + 1) := by gcongr
      _ = 1 := by rw [← mul_pow]; norm_num
  have hs1 (k : ℕ) (t : I) (h : (t : ℝ) = (1 / 2) ^ k) : s k t = 1 := by
    refine projIcc_of_right_le _ (le_of_eq ?_)
    have h1 : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [h, pow_succ]
    linarith
  -- the homotopy on `A_k`: first `D_{k-1}`, then `D_{k-2}`, and so on
  let E : ℕ → I × P → P := fun k => Nat.rec (fun q => q.2)
    (fun k E q => if (q.1 : ℝ) ≤ (1 / 2) ^ k then d k (s k q.1) q.2 else E (q.1, d k 1 q.2)) k
  have hE (k : ℕ) (t : I) (x : P) : E (k + 1) (t, x) =
      if (t : ℝ) ≤ (1 / 2) ^ k then d k (s k t) x else E k (t, d k 1 x) := rfl
  have hdA {k : ℕ} {x : P} (h : x ∈ A k) (t : I) : d k t x = x := by
    rw [hd (hmono k h), hDA k t _ h]
  have hd1 {k : ℕ} {x : P} (h : x ∈ A (k + 1)) : d k 1 x ∈ A k := by
    rw [hd h]
    exact hD1 k _
  have hEs : ∀ k (t : I), ∀ x ∈ A k, (t : ℝ) ≤ (1 / 2) ^ k → E k (t, x) = x := by
    intro k t x hx ht
    cases k with
    | zero => rfl
    | succ k =>
      have h1 : (t : ℝ) ≤ (1 / 2) ^ k :=
        ht.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k))
      rw [hE, ite_eq_left h1, hs0 k t ht, hd hx, hD0]
  have hEA : ∀ k, ∀ x ∈ A k, ∀ t, E (k + 1) (t, x) = E k (t, x) := by
    intro k x hx t
    rw [hE, hdA hx, hdA hx]
    split_ifs with h
    · exact (hEs k t x hx h).symm
    · rfl
  have hE1 : ∀ k, ∀ x ∈ A k, E k (1, x) ∈ A 0 := by
    intro k
    induction k with
    | zero => exact fun x hx => hx
    | succ k ih =>
      intro x hx
      rw [hE]
      split_ifs with h
      · have h1 : ((1 : I) : ℝ) = (1 / 2) ^ k :=
          le_antisymm h (pow_le_one₀ (by norm_num) (by norm_num))
        have h2 := ih _ (hd1 hx)
        rw [hEs k 1 _ (hd1 hx) h] at h2
        rwa [hs1 k 1 h1]
      · exact ih _ (hd1 hx)
  have hdG {k : ℕ} {x : P} (hx : x ∈ A (k + 1)) (t : I) (a : H) :
      d k t (a • x) = a • d k t x := by
    change d k t ((a : G) • x) = (a : G) • d k t x
    rw [hd hx, hd ((A (k + 1)).smul_mem (a : G) hx)]
    exact congrArg Subtype.val (hD k t a ⟨x, hx⟩)
  have hEG : ∀ k, ∀ x ∈ A k, ∀ (t : I) (a : H), E k (t, a • x) = a • E k (t, x) := by
    intro k
    induction k with
    | zero => exact fun _ _ _ _ => rfl
    | succ k ih =>
      intro x hx t a
      rw [hE, hE, hdG hx, hdG hx]
      split_ifs
      · rfl
      · exact ih _ (hd1 hx) t a
  have hEc : ∀ k, Continuous fun q : I × A k => E k (q.1, q.2) := by
    intro k
    induction k with
    | zero => exact continuous_subtype_val.comp continuous_snd
    | succ k ih =>
      have h1 : Continuous fun q : I × A (k + 1) => d k (s k q.1) q.2 := by
        refine Continuous.congr (f := fun q : I × A (k + 1) => (D k (s k q.1, q.2) : P)) ?_
          fun q => (hd q.2.2 _).symm
        exact continuous_subtype_val.comp ((D k).continuous.comp
          (((hs k).comp continuous_fst).prodMk continuous_snd))
      have h2 : Continuous fun q : I × A (k + 1) => E k (q.1, d k 1 q.2) := by
        refine Continuous.congr (f := fun q : I × A (k + 1) =>
          E k (q.1, (⟨(D k (1, q.2) : P), hD1 k q.2⟩ : A k))) ?_
            fun q => congrArg (fun y => E k (q.1, y)) (hd q.2.2 _).symm
        exact ih.comp (continuous_fst.prodMk ((continuous_subtype_val.comp ((D k).continuous.comp
          (continuous_const.prodMk continuous_snd))).subtype_mk _))
      refine Continuous.if_le h1 h2 (continuous_subtype_val.comp continuous_fst) continuous_const
        fun q hq => ?_
      rw [hs1 k q.1 hq]
      exact (hEs k q.1 _ (hd1 q.2.2) hq.le).symm
  have hmono' : Monotone fun n => (A n : Set P) := monotone_nat_of_le_succ hmono
  obtain ⟨U, hU⟩ := exists_sequence_limit (Y := I → P) hmono' hcov (fun k x t => E k (t, x))
    fun k x hx => funext (hEA k x hx)
  let F : C(I × P, P) := ⟨fun q => U q.2 q.1, continuous_homotopy_of_sequence
    (A := fun n => (A n : Set P)) hcol hcov fun n => (hEc n).congr fun q =>
      (congrFun (hU n q.2 q.2.2) q.1).symm⟩
  have hF (k : ℕ) (x : P) (hx : x ∈ A k) (t : I) : F (t, x) = E k (t, x) :=
    congrFun (hU k x hx) t
  have hF1 (x : P) : F (1, x) ∈ A 0 := by
    obtain ⟨k, hx⟩ := hcov x
    rw [hF k x hx]
    exact hE1 k x hx
  have hFG (t : I) (a : H) (x : P) : F (t, a • x) = a • F (t, x) := by
    obtain ⟨k, hx⟩ := hcov x
    rw [hF k x hx, ← hEG k x hx]
    exact hF k _ ((A k).smul_mem (a : G) hx) t
  -- the contraction of `A₀`
  obtain ⟨y₀, k, hk, hk0, hk1⟩ := h₀
  let F' : C(I × P, P) := ⟨fun q => k (q.1, ⟨F (1, q.2), hF1 q.2⟩), continuous_subtype_val.comp
    (k.continuous.comp (continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _)))⟩
  obtain ⟨L, hL0, hL1, hL⟩ := exists_concat F F' fun x =>
    (congrArg Subtype.val (hk0 ⟨F (1, x), hF1 x⟩) :).symm
  refine ⟨y₀, L, fun t a ha x => ?_, fun x => ?_, fun x => ?_⟩
  · rcases hL t with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [hr, hr]
      exact hFG r ⟨a, ha⟩ x
    · rw [hr, hr]
      refine Eq.trans ?_ (congrArg Subtype.val (hk r a ha _))
      exact congrArg (fun y : A 0 => (k (r, y) : P)) (Subtype.ext (hFG 1 ⟨a, ha⟩ x))
  · obtain ⟨n, hx⟩ := hcov x
    rw [hL0, hF n x hx]
    exact hEs n 0 x hx (by positivity)
  · rw [hL1]
    exact congrArg Subtype.val (hk1 _)

variable [TopologicalSpace G] [ContinuousSMul G P]

/-- Let `P` be the union of `A₀ ⊆ A₁ ⊆ ⋯` with the colimit topology, where the inclusions
`A_n ⊆ A_{n+1}` are closed `G`-cofibrations. There is an invariant function `P → [0, 1]` which is
`1` on `A₀` and whose positive set has a `G`-map to `A₀`. -/
theorem exists_function_of_sequence (hmono : ∀ n, A n ≤ A (n + 1)) (hcov : ∀ x, ∃ n, x ∈ A n)
    (hcol : ∀ C : Set P, (∀ n, IsClosed ((↑) ⁻¹' C : Set (A n))) → IsClosed C)
    (hc : ∀ n, IsGCofibration G (traceSub (A n) (A (n + 1)) : Set (A (n + 1)))) :
    ∃ (φ : C(P, ℝ)) (hφ : ∀ (g : G) x, φ (g • x) = φ x), (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ A 0, φ x = 1) ∧ Nonempty (EquivariantMap G (posSet φ hφ) (A 0)) := by
  classical
  choose w R hw hw0 hwA hR hR0 hRA hR1 using fun k => (hc k).exists_strong_halo
  let v (k : ℕ) (x : P) : ℝ := if h : x ∈ A (k + 1) then 1 - min (w k ⟨x, h⟩) 1 else 1
  let ρ (k : ℕ) (x : P) : P := if h : x ∈ A (k + 1) then R k (1, ⟨x, h⟩) else x
  have hv {k : ℕ} {x : P} (h : x ∈ A (k + 1)) : v k x = 1 - min (w k ⟨x, h⟩) 1 := dite_eq_left h
  have hρ {k : ℕ} {x : P} (h : x ∈ A (k + 1)) : ρ k x = R k (1, ⟨x, h⟩) := dite_eq_left h
  have hv01 (k : ℕ) (x : P) : v k x ∈ Icc (0 : ℝ) 1 := by
    by_cases h : x ∈ A (k + 1)
    · rw [hv h]
      exact ⟨sub_nonneg.2 (min_le_right _ _), sub_le_self _ (le_min (hw0 k _) zero_le_one)⟩
    · rw [show v k x = 1 from dite_eq_right h]
      exact ⟨zero_le_one, le_rfl⟩
  have hvA {k : ℕ} {x : P} (h : x ∈ A k) : v k x = 1 := by
    rw [hv (hmono k h), hwA k ⟨x, hmono k h⟩ h, min_eq_left zero_le_one, sub_zero]
  have hρA {k : ℕ} {x : P} (h : x ∈ A k) : ρ k x = x := by
    rw [hρ (hmono k h), hRA k 1 ⟨x, hmono k h⟩ h]
  have hρ1 {k : ℕ} {x : P} (h : x ∈ A (k + 1)) (h' : 0 < v k x) : ρ k x ∈ A k := by
    rw [hρ h]
    refine hR1 k _ ?_
    by_contra h1
    rw [hv h, min_eq_right (not_lt.1 h1)] at h'
    exact absurd h' (by norm_num)
  have hρ2 {k : ℕ} (y : A (k + 1)) (h : 0 < v k y) : (R k (1, y) : P) ∈ A k := by
    rw [← hρ y.2]
    exact hρ1 y.2 h
  have hvG {k : ℕ} {x : P} (h : x ∈ A (k + 1)) (g : G) : v k (g • x) = v k x := by
    rw [hv h, hv ((A (k + 1)).smul_mem g h)]
    exact congrArg (fun s => 1 - min s 1) (hw k g ⟨x, h⟩)
  have hρG {k : ℕ} {x : P} (h : x ∈ A (k + 1)) (g : G) : ρ k (g • x) = g • ρ k x := by
    rw [hρ h, hρ ((A (k + 1)).smul_mem g h)]
    exact congrArg Subtype.val (hR k 1 g ⟨x, h⟩)
  let φ : ℕ → P → ℝ := fun k => Nat.rec (fun _ => 1) (fun k f x => v k x * f (ρ k x)) k
  let f : ℕ → P → P := fun k => Nat.rec (fun x => x) (fun k f x => f (ρ k x)) k
  have hφ (k : ℕ) (x : P) : φ (k + 1) x = v k x * φ k (ρ k x) := rfl
  have hf (k : ℕ) (x : P) : f (k + 1) x = f k (ρ k x) := rfl
  have hφ01 : ∀ k x, φ k x ∈ Icc (0 : ℝ) 1 := by
    intro k
    induction k with
    | zero => exact fun x => ⟨zero_le_one, le_rfl⟩
    | succ k ih => exact fun x => ⟨mul_nonneg (hv01 k x).1 (ih _).1,
        (mul_le_of_le_one_right (hv01 k x).1 (ih _).2).trans (hv01 k x).2⟩
  have hpos {k : ℕ} {x : P} (h : 0 < φ (k + 1) x) : 0 < v k x ∧ 0 < φ k (ρ k x) :=
    ⟨pos_of_mul_pos_left h (hφ01 k _).1, pos_of_mul_pos_right h (hv01 k x).1⟩
  have hφG : ∀ k, ∀ x ∈ A k, ∀ g : G, φ k (g • x) = φ k x := by
    intro k
    induction k with
    | zero => exact fun _ _ _ => rfl
    | succ k ih =>
      intro x hx g
      rw [hφ, hφ, hvG hx, hρG hx]
      rcases (hv01 k x).1.eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      · rw [ih _ (hρ1 hx h)]
  have hfG : ∀ k, ∀ x ∈ A k, 0 < φ k x → f k x ∈ A 0 ∧ ∀ g : G, f k (g • x) = g • f k x := by
    intro k
    induction k with
    | zero => exact fun x hx _ => ⟨hx, fun _ => rfl⟩
    | succ k ih =>
      intro x hx h
      obtain ⟨h1, h2⟩ := ih _ (hρ1 hx (hpos h).1) (hpos h).2
      refine ⟨h1, fun g => ?_⟩
      rw [hf, hρG hx]
      exact h2 g
  have hφc : ∀ k, Continuous fun x : A k => φ k x := by
    intro k
    induction k with
    | zero => exact continuous_const
    | succ k ih =>
      have hvc : Continuous fun x : A (k + 1) => v k x :=
        (continuous_const.sub ((w k).continuous.min continuous_const)).congr
          fun x => (hv x.2).symm
      refine continuous_iff_continuousAt.2 fun x => ?_
      rcases (hv01 k x).1.eq_or_lt with h | h
      · have h1 : Filter.Tendsto (fun y : A (k + 1) => v k y) (𝓝 x) (𝓝 0) := by
          have := hvc.continuousAt (x := x)
          rwa [ContinuousAt, ← h] at this
        have h2 : φ (k + 1) x = 0 := by rw [hφ, ← h, zero_mul]
        rw [ContinuousAt, h2]
        exact squeeze_zero (fun y => (hφ01 (k + 1) y).1)
          (fun y => mul_le_of_le_one_right (hv01 k y).1 (hφ01 k _).2) h1
      · have hO : IsOpen {y : A (k + 1) | 0 < v k y} := isOpen_lt continuous_const hvc
        refine (hO.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, h⟩)).1 ?_
        refine Continuous.continuousAt (Continuous.congr (f := fun y : {y : A (k + 1) //
          0 < v k y} => v k y.1 * φ k ((⟨(R k (1, y.1) : P), hρ2 y.1 y.2⟩ : A k)))
            ?_ fun y => ?_)
        · exact (hvc.comp continuous_subtype_val).mul (ih.comp ((continuous_subtype_val.comp
            ((R k).continuous.comp (continuous_const.prodMk
              continuous_subtype_val))).subtype_mk _))
        · exact congrArg (fun z => v k y.1 * φ k z) (hρ y.1.2).symm
  have hfc : ∀ k, Continuous fun x : {x : A k // 0 < φ k x} => f k x.1 := by
    intro k
    induction k with
    | zero => exact continuous_subtype_val.comp continuous_subtype_val
    | succ k ih =>
      have h1 (x : {x : A (k + 1) // 0 < φ (k + 1) x}) : (R k (1, x.1) : P) = ρ k x.1 :=
        (hρ x.1.2).symm
      have h2 (x : {x : A (k + 1) // 0 < φ (k + 1) x}) : 0 < φ k (R k (1, x.1) : P) := by
        rw [h1 x]
        exact (hpos x.2).2
      refine Continuous.congr (f := fun x : {x : A (k + 1) // 0 < φ (k + 1) x} =>
        f k ((⟨⟨(R k (1, x.1) : P), hρ2 x.1 (hpos x.2).1⟩, h2 x⟩ :
          {x : A k // 0 < φ k x})).1) ?_ fun x => congrArg (f k) (h1 x)
      exact ih.comp (((continuous_subtype_val.comp ((R k).continuous.comp
        (continuous_const.prodMk continuous_subtype_val))).subtype_mk _).subtype_mk _)
  have hmono' : Monotone fun n => (A n : Set P) := monotone_nat_of_le_succ hmono
  obtain ⟨Φ, hΦ⟩ := exists_sequence_limit hmono' hcov φ fun k x hx => by
    rw [hφ, hvA hx, hρA hx, one_mul]
  obtain ⟨F, hF⟩ := exists_sequence_limit hmono' hcov f fun k x hx => by rw [hf, hρA hx]
  have hΦc : Continuous Φ := continuous_of_sequence (A := fun n => (A n : Set P)) hcol
    fun n => (hφc n).congr fun x => (hΦ n x x.2).symm
  have hΦG (g : G) (x : P) : Φ (g • x) = Φ x := by
    obtain ⟨k, hx⟩ := hcov x
    rw [hΦ k x hx, hΦ k _ ((A k).smul_mem g hx), hφG k x hx]
  have hFc : ContinuousOn F {x | 0 < Φ x} := by
    refine continuousOn_of_sequence (A := fun n => (A n : Set P)) hcol
      (isOpen_lt continuous_const hΦc) fun n => continuousOn_iff_continuous_domRestrict.2 ?_
    refine Continuous.congr (f := fun x : ((↑) ⁻¹' {x | 0 < Φ x} : Set (A n)) =>
      f n ((⟨x.1, (hΦ n x.1 x.1.2) ▸ x.2⟩ : {x : A n // 0 < φ n x})).1) ?_
        fun x => (hF n x.1 x.1.2).symm
    exact (hfc n).comp (continuous_subtype_val.subtype_mk _)
  have hFA (x : P) (hx : 0 < Φ x) : F x ∈ A 0 ∧ ∀ g : G, F (g • x) = g • F x := by
    obtain ⟨k, hk⟩ := hcov x
    rw [hΦ k x hk] at hx
    refine ⟨hF k x hk ▸ (hfG k x hk hx).1, fun g => ?_⟩
    rw [hF k x hk, hF k _ ((A k).smul_mem g hk)]
    exact (hfG k x hk hx).2 g
  refine ⟨⟨Φ, hΦc⟩, hΦG, fun x => ?_, fun x hx => hΦ 0 x hx, ⟨⟨⟨fun x => ⟨F x.1, (hFA x.1 x.2).1⟩,
    (continuousOn_iff_continuous_domRestrict.1 hFc).subtype_mk _⟩,
      fun g x => Subtype.ext ((hFA x.1 x.2).2 g)⟩⟩⟩
  obtain ⟨k, hx⟩ := hcov x
  change Φ x ∈ _
  rw [hΦ k x hx]
  exact hφ01 k x

variable [IsTopologicalGroup G]

/-- **Classifying spaces of unions of increasing sequences of families.** Let `P` be the union of
`G`-subspaces `A₀ ⊆ A₁ ⊆ ⋯`, with the colimit topology, where `A_n` is a classifying space for
`𝔉_n`, `𝔉₀ ⊆ 𝔉₁ ⊆ ⋯`, and `A_n ⊆ A_{n+1}` is a closed `G`-cofibration. Then `P` is a classifying
space for `⋃ 𝔉_n`. -/
theorem isFamilyClassifying_iUnion {𝔉 : ℕ → Set (Subgroup G)} (h𝔉 : Monotone 𝔉)
    (hmono : ∀ n, A n ≤ A (n + 1)) (hcov : ∀ x, ∃ n, x ∈ A n)
    (hcol : ∀ C : Set P, (∀ n, IsClosed ((↑) ⁻¹' C : Set (A n))) → IsClosed C)
    (hc : ∀ n, IsGCofibration G (traceSub (A n) (A (n + 1)) : Set (A (n + 1))))
    (hA : ∀ n, IsFamilyClassifying (𝔉 n) (A n)) : IsFamilyClassifying (⋃ n, 𝔉 n) P := by
  have hmono' : Monotone A := monotone_nat_of_le_succ hmono
  -- the sequence which starts with `A_n`
  have hcov' (n : ℕ) (x : P) : ∃ k, x ∈ A (n + k) := by
    obtain ⟨k, hk⟩ := hcov x
    exact ⟨k, hmono' (Nat.le_add_left k n) hk⟩
  have hcol' (n : ℕ) (C : Set P)
      (hC : ∀ k, IsClosed ((↑) ⁻¹' C : Set (A (n + k)))) : IsClosed C :=
    hcol C fun k => by
      have h1 : Continuous fun x : A k => (⟨x, hmono' (Nat.le_add_left k n) x.2⟩ : A (n + k)) :=
        continuous_subtype_val.subtype_mk _
      exact IsClosed.preimage h1 (hC k)
  have hnum : IsFamilyNumerable (⋃ n, 𝔉 n) P := by
    choose φ hφ h01 h1 hf using fun n => exists_function_of_sequence (A := fun k => A (n + k))
      (fun k => hmono (n + k)) (hcov' n) (hcol' n) fun k => hc (n + k)
    refine isFamilyNumerable_of_countable_cover φ (fun n x => (h01 n x).1) (fun n x => (h01 n x).2)
      hφ (fun x => ?_) fun n => ?_
    · obtain ⟨n, hn⟩ := hcov x
      exact ⟨n, (h1 n x hn).symm ▸ one_pos⟩
    · exact ((hA n).isFamilyNumerable.comap (hf n).some).mono (subset_iUnion 𝔉 n)
  refine (isFamilyClassifying_iff_contractible hnum).2 fun H hH => ?_
  obtain ⟨n, hn⟩ := mem_iUnion.1 hH
  have hcon (k : ℕ) : SubgroupContractible H (A (n + k)) :=
    (hA (n + k)).subgroupContractible (h𝔉 (Nat.le_add_right n k) hn)
  have key (k : ℕ) : ∃ D : C(I × A (n + k + 1), A (n + k + 1)),
      (∀ t (a : H) x, D (t, a • x) = a • D (t, x)) ∧ (∀ x, D (0, x) = x) ∧
        (∀ t, ∀ x ∈ traceSub (A (n + k)) (A (n + k + 1)), D (t, x) = x) ∧
          ∀ x, D (1, x) ∈ traceSub (A (n + k)) (A (n + k + 1)) := by
    obtain ⟨w, R, hw, -, hwA, hR, hR0, hRA, hR1⟩ := (hc (n + k)).exists_strong_halo
    obtain ⟨y, κ, h1, h2, h3⟩ := hcon (k + 1)
    obtain ⟨y', κ', h1', h2', h3'⟩ := hcon k
    let B := traceSub (A (n + k)) (A (n + k + 1))
    have : Nonempty B := ⟨⟨⟨y', hmono (n + k) y'.2⟩, y'.2⟩⟩
    let Φ : ParametricContraction H (A (n + k + 1)) (A (n + k + 1)) :=
      ⟨⟨fun q => κ (q.1, q.2.2), by fun_prop⟩, fun a t _ x => h1 t a a.2 x, fun _ x => h2 x,
        fun _ x x' => (h3 x).trans (h3 x').symm⟩
    let Ψ : ParametricContraction H (A (n + k + 1)) B :=
      ⟨⟨fun q => ⟨⟨κ' (q.1, ⟨q.2.2.1.1, q.2.2.2⟩), hmono (n + k) (κ' _).2⟩, (κ' _).2⟩,
        ((continuous_subtype_val.comp (κ'.continuous.comp (continuous_fst.prodMk
          (Continuous.subtype_mk (by fun_prop) _)))).subtype_mk _).subtype_mk _⟩,
        fun a t _ x => Subtype.ext (Subtype.ext
          (congrArg Subtype.val (h1' t a a.2 ⟨x.1.1, x.2⟩) :)),
        fun _ x => Subtype.ext (Subtype.ext (congrArg Subtype.val (h2' ⟨x.1.1, x.2⟩) :)),
        fun _ x x' => Subtype.ext (Subtype.ext (congrArg Subtype.val
          ((h3' ⟨x.1.1, x.2⟩).trans (h3' ⟨x'.1.1, x'.2⟩).symm) :))⟩
    exact exists_strong_deformation Φ Ψ w R hw hwA hR hR0 hRA hR1
  choose D hD hD0 hDA hD1 using key
  exact subgroupContractible_sequence (A := fun k => A (n + k)) (fun k => hmono (n + k)) (hcov' n)
    (hcol' n) (hcon 0) D hD hD0 hDA hD1

end Sequence

end TopComb
