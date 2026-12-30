module

public import TopComb.ShatterHelly.AlgBasic
public import TopComb.ShatterHelly.TopDefs
public import TopComb.ShatterHelly.TopSmall

/-!
# The Čech complex of singular chains of a family of open sets

For open sets `U i` with `i ∈ T`, the total complex of the signed Čech double complex of singular
chains has the homology of the union of the sets. This file proves the vanishing form that is used
in the counting argument: if the union has no homology in a positive degree `m`, then every cycle of
total degree `m` is a boundary. The proof is direct. In a fixed singular degree the augmented Čech
complex has a contraction, which is given by the choice of a member of the family for every small
simplex, and the augmentation takes values in the small chains.

## Main definitions

* `TopComb.ShatterHelly.familyDiagram`: the diagram of the singular chains in the intersections of a
  family.

## Main results

* `TopComb.ShatterHelly.cechExact_familyDiagram`: `CechExact` for open subsets of a `d`-thin space.
-/

@[expose] public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Module TopologicalSpace Set Convexity
open TopComb TopComb.AlgebraicHelly

universe u

namespace TopComb.ShatterHelly

section Signs

variable {K : Type u} [Field K] {n : ℕ}

theorem cechSign_mul_self (i : Fin n) (W : Finset (Fin n)) :
    cechSign K i W * cechSign K i W = 1 := by
  rw [cechSign, ← mul_pow]
  simp

theorem cechSign_insert {i k : Fin n} {V : Finset (Fin n)} (hi : i ∉ V) :
    cechSign K k (insert i V) = (if i < k then -1 else 1) * cechSign K k V := by
  unfold cechSign
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem fun h' => hi (Finset.mem_filter.1 h').1, pow_succ, mul_comm]
  · rw [one_mul]

theorem cechSign_swap {i k : Fin n} {V : Finset (Fin n)} (hi : i ∉ V) (hk : k ∉ V) (hik : i ≠ k) :
    cechSign K k (insert i V) * cechSign K i (insert k V) =
      -(cechSign K k V * cechSign K i V) := by
  rw [cechSign_insert hi, cechSign_insert hk]
  rcases lt_or_gt_of_ne hik with h | h
  · rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le)]
    ring
  · rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le)]
    ring

end Signs

section Rows

variable {K : Type u} [Field K] {n : ℕ} {G : Type*} (T : Finset (Fin n)) (ix : G → Fin n)

/-- The horizontal part of the differential of the Čech complex, in one singular degree. -/
def rowD (c : Finset (Fin n) → G →₀ K) (W : Finset (Fin n)) : G →₀ K :=
  ∑ i ∈ T \ W, cechSign K i W • c (insert i W)

open Classical in
/-- The contraction of a row given by the choice of an index for every simplex. -/
def rowH (c : Finset (Fin n) → G →₀ K) (W : Finset (Fin n)) : G →₀ K :=
  ∑ i ∈ W, cechSign K i (W.erase i) • (c (W.erase i)).filter fun σ => ix σ = i

variable {T ix}

theorem rowD_apply (c : Finset (Fin n) → G →₀ K) (W : Finset (Fin n)) (σ : G) :
    rowD T c W σ = ∑ i ∈ T \ W, cechSign K i W * c (insert i W) σ := by
  simp [rowD, Finsupp.finsetSum_apply]

theorem rowH_apply_of_mem (c : Finset (Fin n) → G →₀ K) {W : Finset (Fin n)} {σ : G}
    (h : ix σ ∈ W) :
    rowH ix c W σ = cechSign K (ix σ) (W.erase (ix σ)) * c (W.erase (ix σ)) σ := by
  classical
  rw [rowH, Finsupp.finsetSum_apply, Finset.sum_eq_single (ix σ)]
  · simp
  · intro i _ hi
    simp [hi.symm]
  · exact fun h' => (h' h).elim

theorem rowH_apply_of_notMem (c : Finset (Fin n) → G →₀ K) {W : Finset (Fin n)} {σ : G}
    (h : ix σ ∉ W) : rowH ix c W σ = 0 := by
  classical
  rw [rowH, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  have : ix σ ≠ i := fun h' => h (h' ▸ hi)
  simp [this]

/-- **Exactness of the rows.** A family whose horizontal differential vanishes at the sets
`W.erase i` with `i ∈ W` is at `W` the horizontal differential of its image under the
contraction. -/
theorem rowD_rowH (hix : ∀ σ, ix σ ∈ T) (c : Finset (Fin n) → G →₀ K) {W : Finset (Fin n)}
    (hc : ∀ i ∈ W, rowD T c (W.erase i) = 0) : rowD T (rowH ix c) W = c W := by
  classical
  ext σ
  rw [rowD_apply]
  by_cases h : ix σ ∈ W
  · set V := W.erase (ix σ) with hV
    have hiV : ix σ ∉ V := Finset.notMem_erase _ _
    have hWV : insert (ix σ) V = W := Finset.insert_erase h
    have hTV : T \ V = insert (ix σ) (T \ W) := by
      ext k
      simp only [hV, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_and]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hk : k = ix σ
        · exact Or.inl hk
        · exact Or.inr ⟨h1, h2 hk⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hix σ, fun h => (h rfl).elim⟩
        · exact ⟨h1, fun _ => h2⟩
    have h0 := DFunLike.congr_fun (hc _ h) σ
    rw [rowD_apply, hTV, Finset.sum_insert (by simp [h]), hWV, Finsupp.zero_apply] at h0
    have hs : ∀ k ∈ T \ W, cechSign K k W * rowH ix c (insert k W) σ =
        -cechSign K (ix σ) V * (cechSign K k V * c (insert k V) σ) := by
      intro k hk
      have hkW : k ∉ W := (Finset.mem_sdiff.1 hk).2
      have hki : ix σ ≠ k := fun h' => hkW (h' ▸ h)
      have hkV : k ∉ V := fun h' => hkW (Finset.mem_of_mem_erase h')
      have he : (insert k W).erase (ix σ) = insert k V := by
        rw [Finset.erase_insert_of_ne hki.symm]
      rw [rowH_apply_of_mem c (Finset.mem_insert_of_mem h), he, ← mul_assoc, ← hWV,
        cechSign_swap hiV hkV hki]
      ring
    rw [Finset.sum_congr rfl hs, ← Finset.mul_sum, eq_neg_of_add_eq_zero_right h0]
    linear_combination (c W σ) * cechSign_mul_self (K := K) (ix σ) V
  · rw [Finset.sum_eq_single (ix σ)]
    · rw [rowH_apply_of_mem c (Finset.mem_insert_self _ _), Finset.erase_insert h, ← mul_assoc,
        cechSign_mul_self, one_mul]
    · intro k hk hne
      rw [rowH_apply_of_notMem, mul_zero]
      simp only [Finset.mem_insert, not_or]
      exact ⟨hne.symm, h⟩
    · exact fun h' => (h' (Finset.mem_sdiff.2 ⟨hix σ, h⟩)).elim

theorem rowD_sub (c c' : Finset (Fin n) → G →₀ K) (W : Finset (Fin n)) :
    rowD T (fun V => c V - c' V) W = rowD T c W - rowD T c' W := by
  simp [rowD, smul_sub, Finset.sum_sub_distrib]

theorem rowD_smul (a : K) (c : Finset (Fin n) → G →₀ K) (W : Finset (Fin n)) :
    rowD T (fun V => a • c V) W = a • rowD T c W := by
  simp [rowD, Finset.smul_sum, smul_comm a]

theorem rowD_map {G' : Type*} (f : (G →₀ K) →ₗ[K] (G' →₀ K)) (c : Finset (Fin n) → G →₀ K)
    (W : Finset (Fin n)) : rowD T (fun V => f (c V)) W = f (rowD T c W) := by
  simp [rowD, map_sum]

/-- The horizontal differential has square zero at the empty set. -/
theorem rowD_rowD_empty (c : Finset (Fin n) → G →₀ K) : rowD T (rowD T c) ∅ = 0 := by
  classical
  unfold rowD
  simp only [Finset.smul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, k⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_insert, Finset.notMem_empty,
      or_false, not_false_eq_true, and_true] at hp
    have hs := cechSign_swap (K := K) (Finset.notMem_empty i) (Finset.notMem_empty k)
      (Ne.symm hp.2.2)
    have h0 : ∀ j : Fin n, cechSign K j ∅ = 1 := fun j => by simp [cechSign]
    have h1 : cechSign K k (insert i ∅) = -cechSign K i (insert k ∅) := by
      have h2 := cechSign_mul_self (K := K) i (insert k ∅)
      rw [h0, h0, one_mul] at hs
      linear_combination (cechSign K i (insert k ∅)) * hs - cechSign K k (insert i ∅) * h2
    simp only [h0, one_smul, h1, Finset.insert_comm k i, neg_smul, neg_add_cancel]
  · rintro ⟨i, k⟩ hp - h
    simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_insert, Finset.notMem_empty,
      or_false, not_false_eq_true, and_true] at hp
    exact hp.2.2 (congrArg Sigma.fst h)
  · rintro ⟨i, k⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_insert, Finset.notMem_empty,
      or_false, not_false_eq_true, and_true] at hp ⊢
    exact ⟨hp.2.1, hp.1, fun h => hp.2.2 h.symm⟩
  · rintro ⟨i, k⟩ _
    rfl

end Rows

section Zigzag

variable {K : Type u} [Field K] {n : ℕ} {G : ℕ → Type*}
  (bd : ∀ q, (G (q + 1) →₀ K) →ₗ[K] (G q →₀ K)) (ix : ∀ q, G q → Fin n)

/-- The successive solutions of the equations for a boundary, by the number of elements of the
index set. -/
def zigzag (c : Finset (Fin n) → ∀ q, G q →₀ K) : ℕ → Finset (Fin n) → ∀ q, G q →₀ K
  | 0 => fun _ _ => 0
  | w + 1 => fun W q =>
      rowH (ix q) (fun V => c V q - (-1 : K) ^ w • bd q (zigzag c w V (q + 1))) W

theorem zigzag_succ (c : Finset (Fin n) → ∀ q, G q →₀ K) (w : ℕ) (W : Finset (Fin n)) (q : ℕ) :
    zigzag bd ix c (w + 1) W q =
      rowH (ix q) (fun V => c V q - (-1 : K) ^ w • bd q (zigzag bd ix c w V (q + 1))) W := rfl

variable {bd ix}

theorem zigzag_spec (hbd : ∀ q x, bd q (bd (q + 1) x) = 0) {T : Finset (Fin n)}
    (hix : ∀ q σ, ix q σ ∈ T) (c : Finset (Fin n) → ∀ q, G q →₀ K) {m : ℕ}
    (hc : ∀ W ⊆ T, ∀ q, q + W.card = m →
      (-1 : K) ^ W.card • bd q (c W (q + 1)) + rowD T (fun V => c V q) W = 0) (w : ℕ) :
    ∀ W ⊆ T, W.card = w → ∀ q, q + w = m + 1 →
      rowD T (fun V => zigzag bd ix c (w + 1) V q) W =
        c W q - (-1 : K) ^ w • bd q (zigzag bd ix c w W (q + 1)) := by
  induction w with
  | zero =>
    intro W hW hw q hq
    simp only [zigzag_succ bd ix c 0]
    refine rowD_rowH (hix q) _ fun i hi => ?_
    rw [Finset.card_eq_zero.1 hw] at hi
    exact (Finset.notMem_empty i hi).elim
  | succ w ih =>
    intro W hW hw q hq
    simp only [zigzag_succ bd ix c (w + 1)]
    refine rowD_rowH (hix q) _ fun i hi => ?_
    have hV : W.erase i ⊆ T := (Finset.erase_subset i W).trans hW
    have hVc : (W.erase i).card = w := by rw [Finset.card_erase_of_mem hi, hw]; rfl
    rw [rowD_sub, rowD_smul, rowD_map, ih _ hV hVc (q + 1) (by omega), map_sub, map_smul, hbd,
      smul_zero, sub_zero]
    have h := hc _ hV q (by omega)
    rw [hVc] at h
    rw [eq_neg_of_add_eq_zero_right h, pow_succ]
    simp

end Zigzag

section Open

variable (X : TopCat.{u}) (K : Type u) [Field K] {n : ℕ}

/-- The diagram of the singular chains in the intersections of a family of sets. -/
def familyDiagram (A : Fin n → Set X) :
    Diagram (E := SingularChainSpace X K) n (singularBoundary X K) where
  V S q := supportedSingularChains X K (inter A S) q
  antitone h q := supportedSingularChains_mono X K (inter_anti A h) q
  boundary _ q := supportedSingularChains_boundary X K _ q

variable {X K}

/-- The boundary of a small chain in an intersection is again such a chain. -/
theorem boundary_mem_small_inter {κ : Type*} (V : κ → Set X) (B : Set X) (q : ℕ)
    {x : SingularChainSpace X K (q + 1)}
    (hx : x ∈ Finsupp.supported K K {σ : C(StdSimplex ℝ (Fin (q + 1 + 1)), X) |
      (∃ i, range σ ⊆ V i) ∧ range σ ⊆ B}) :
    singularBoundary X K q x ∈ Finsupp.supported K K {σ : C(StdSimplex ℝ (Fin (q + 1)), X) |
      (∃ i, range σ ⊆ V i) ∧ range σ ⊆ B} := by
  classical
  have h : {σ : C(StdSimplex ℝ (Fin (q + 1 + 1)), X) | (∃ i, range σ ⊆ V i) ∧ range σ ⊆ B} =
      ⋃ i, {σ : C(StdSimplex ℝ (Fin (q + 1 + 1)), X) | range σ ⊆ V i ∩ B} := by
    ext σ
    simp
  rw [h, Finsupp.supported_iUnion] at hx
  have hle : (⨆ i, Finsupp.supported K K {σ : C(StdSimplex ℝ (Fin (q + 1 + 1)), X) |
      range σ ⊆ V i ∩ B}) ≤ (Finsupp.supported K K
        {σ : C(StdSimplex ℝ (Fin (q + 1)), X) |
          (∃ i, range σ ⊆ V i) ∧ range σ ⊆ B}).comap (singularBoundary X K q) := by
    refine iSup_le fun i => ?_
    rw [← Submodule.map_le_iff_le_comap]
    refine (supportedSingularChains_boundary X K (V i ∩ B) q).trans (Finsupp.supported_mono ?_)
    intro σ hσ
    exact ⟨⟨i, fun _ hx => (hσ hx).1⟩, fun _ hx => (hσ hx).2⟩
  exact hle hx

/-- **The Čech complex of open sets.** In a positive degree in which the union of the open sets
`U i` with `i ∈ T` has no homology, for every `T`, the signed total Čech complexes of the singular
chains have no homology either. -/
theorem cechExact_familyDiagram_of_isZero (U : Fin n → Set X) (hU : ∀ i, IsOpen (U i)) {d : ℕ}
    (hd : 1 ≤ d) (hX : ∀ T : Finset (Fin n), ∀ m, d ≤ m →
      IsZero (fieldHomology K ↥(⋃ i : T, U i.1) m)) :
    CechExact (familyDiagram X K U) d := by
  classical
  intro T hT m hm c hcV hcd
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  let V : T → Set X := fun i => U i.1
  let bd := singularBoundary X K
  have hbd : ∀ q x, bd q (bd (q + 1) x) = 0 := fun q x =>
    DFunLike.congr_fun (singularBoundary_comp X K q) x
  -- the choice of a member for every simplex
  have hex : ∀ (q : ℕ) (σ : C(StdSimplex ℝ (Fin (q + 1)), X)), ∃ i ∈ T,
      (∃ i : T, range σ ⊆ V i) → range σ ⊆ U i := by
    intro q σ
    by_cases h : ∃ i : T, range σ ⊆ V i
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, i.2, fun _ => hi⟩
    · obtain ⟨i, hi⟩ := hT
      exact ⟨i, hi, fun h' => (h h').elim⟩
  choose ix hixT hixU using hex
  let P : Finset (Fin n) → ∀ q, Submodule K (SingularChainSpace X K q) := fun W q =>
    Finsupp.supported K K {σ | (∃ i, range σ ⊆ V i) ∧ range σ ⊆ inter U W}
  have hP : ∀ W ⊆ T, W.Nonempty → ∀ q, (familyDiagram X K U).V W q ≤ P W q := by
    rintro W hW ⟨i, hi⟩ q
    refine Finsupp.supported_mono fun σ hσ => ⟨⟨⟨i, hW hi⟩, fun x hx => ?_⟩, hσ⟩
    exact mem_inter.1 (hσ hx) i hi
  have hPV : ∀ W q, P W q ≤ (familyDiagram X K U).V W q := fun W q =>
    Finsupp.supported_mono fun σ hσ => hσ.2
  have hP0 : ∀ q, smallChains X K V q ≤ P ∅ q := fun q =>
    Finsupp.supported_mono fun σ hσ => ⟨hσ, by simp [inter]⟩
  -- the augmentation of the cycle
  let e : SingularChainSpace X K (m + 1) := rowD T (fun W => c W (m + 1)) ∅
  have he : e ∈ smallChains X K V (m + 1) := by
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
    have hiT : insert i ∅ ⊆ T := by simpa using hi
    have hle : P (insert i ∅) (m + 1) ≤ smallChains X K V (m + 1) :=
      Finsupp.supported_mono fun σ hσ => hσ.1
    have hne := Finset.insert_nonempty i ∅
    refine hle (hP _ hiT hne _ (hcV _ hiT hne _ ?_))
    simp
  have hebd : bd m e = 0 := by
    change bd m (rowD T (fun W => c W (m + 1)) ∅) = 0
    rw [← rowD_map]
    refine Eq.trans ?_ (rowD_rowD_empty (T := T) fun W => c W m)
    refine Finset.sum_congr rfl fun i hi => congrArg _ ?_
    have h := hcd (insert i ∅) (by simpa using hi) (Finset.insert_nonempty _ _) m (by simp)
    rw [show (insert i ∅ : Finset (Fin n)).card = 1 by simp, pow_one, neg_one_smul] at h
    exact neg_add_eq_zero.1 h
  obtain ⟨y, hy, hyb⟩ := exists_small_boundary V (fun i => hU i.1) (hX T (m + 1) hm) he hebd
  -- the cycle of the augmented complex
  let c' : Finset (Fin n) → ∀ q, SingularChainSpace X K q := fun W =>
    if W = ∅ then Function.update (fun _ => 0) (m + 2) (-y) else c W
  have hc'0 : c' ∅ (m + 2) = -y := by simp [c']
  have hc' : ∀ W : Finset (Fin n), W.Nonempty → c' W = c W := fun W hW => by simp [c', hW.ne_empty]
  have hrow : ∀ W q, rowD T (fun V => c' V q) W = rowD T (fun V => c V q) W := fun W q =>
    Finset.sum_congr rfl fun i _ => by simp only [hc' _ (Finset.insert_nonempty i W)]
  have hcyc : ∀ W ⊆ T, ∀ q, q + W.card = m + 1 →
      (-1 : K) ^ W.card • bd q (c' W (q + 1)) + rowD T (fun V => c' V q) W = 0 := by
    intro W hW q hq
    rw [hrow]
    rcases W.eq_empty_or_nonempty with rfl | hne
    · obtain rfl : q = m + 1 := by simpa using hq
      rw [hc'0, map_neg, Finset.card_empty, pow_zero, one_smul]
      exact neg_add_eq_zero.2 hyb
    · rw [hc' W hne]
      exact hcd W hW hne q hq
  have hspec := zigzag_spec hbd hixT c' hcyc
  have hmem : ∀ w, ∀ W ⊆ T, W.card = w → ∀ q, q + w = m + 3 →
      zigzag bd ix c' w W q ∈ P W q := by
    intro w
    induction w with
    | zero => exact fun W _ _ q _ => Submodule.zero_mem _
    | succ w ih =>
      intro W hW hw q hq
      rw [zigzag_succ]
      refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
      have hW' : W.erase i ⊆ T := (Finset.erase_subset i W).trans hW
      have hw' : (W.erase i).card = w := by rw [Finset.card_erase_of_mem hi, hw]; rfl
      have hF : c' (W.erase i) q - (-1 : K) ^ w • bd q (zigzag bd ix c' w (W.erase i) (q + 1)) ∈
          P (W.erase i) q := by
        refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _
          (boundary_mem_small_inter V _ q (ih _ hW' hw' (q + 1) (by omega))))
        rcases (W.erase i).eq_empty_or_nonempty with h0 | hne
        · rw [h0] at hw' ⊢
          obtain rfl : q = m + 2 := by simp at hw'; omega
          rw [hc'0]
          exact hP0 _ (Submodule.neg_mem _ hy)
        · rw [hc' _ hne]
          exact hP _ hW' hne q (hcV _ hW' hne q (by omega))
      refine (Finsupp.mem_supported K _).2 fun σ hσ => ?_
      rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hσ
      have h1 := (Finsupp.mem_supported K _).1 hF hσ.1
      refine ⟨h1.1, fun x hx => mem_inter.2 fun k hk => ?_⟩
      by_cases hki : k = i
      · have h2 := hixU q σ h1.1 hx
        rwa [hσ.2, ← hki] at h2
      · exact mem_inter.1 (h1.2 hx) k (Finset.mem_erase.2 ⟨hki, hk⟩)
  refine ⟨fun W q => zigzag bd ix c' W.card W q, fun W hW _ q hq =>
    hPV W q (hmem _ W hW rfl q hq), fun W hW hne q hq => ?_⟩
  have h := hspec W.card W hW rfl q hq
  rw [hc' W hne] at h
  refine (congrArg₂ (· + ·) rfl ?_).trans (eq_sub_iff_add_eq'.1 h)
  refine Finset.sum_congr rfl fun i hi => ?_
  beta_reduce
  rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hi).2]

/-- The vanishing of the homology of the Čech complexes for open subsets of a `d`-thin space. -/
theorem cechExact_familyDiagram {d : ℕ} (hd : 1 ≤ d) (hX : IsThin K d X) (U : Fin n → Set X)
    (hU : ∀ i, IsOpen (U i)) : CechExact (familyDiagram X K U) d :=
  cechExact_familyDiagram_of_isZero U hU hd fun T m hm =>
    hX ⟨⋃ i : T, U i.1, isOpen_iUnion fun i => hU i.1⟩ m hm

end Open

end TopComb.ShatterHelly
