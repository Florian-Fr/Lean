module

public import TopComb.Prescribable.Complex
public import TopComb.PL.Moves

@[expose] public section

/-!
# Almost embeddings: the constraint lemma and the join step

A continuous map `f : Δ_N → ℝ^d` is an *almost `r`-embedding* if no `r` pairwise disjoint faces of
`Δ_N` have images with a common point (`TopComb.IsAlmostEmb`) [Sk16, §1.2]. The topological Tverberg
conjecture says that there is no almost `r`-embedding `Δ_{(r-1)(d+1)} → ℝ^d`.

This file proves two elementary constructions of almost embeddings.

* **The constraint lemma** (`TopComb.constraint_lemma`) [Gromov, 2.9.c; Blagojević–Frick–Ziegler,
  Lem. 4.1 (iii), 4.2; Sk16, Lemma 1.8; AKS, Lemma 2.1]: for `M = (k+2)r − 2`, a map
  `Δ_M → ℝ^d` that maps no `r` pairwise disjoint faces of dimension `≤ k` to a common point gives
  an almost `r`-embedding `Δ_M → ℝ^{d+1}`. The extra coordinate is
  `ρ(x) = ∑_{|S| = k+2} ∏_{v ∈ S} x_v` (`TopComb.skelWeight`), which vanishes on `Δ_M` exactly on the
  `k`-skeleton; among `r` pairwise disjoint faces of `Δ_M` one has at most `k + 1` vertices.
* **Lovász's join step** (`TopComb.exists_isAlmostEmb_succ`) [Lovász, via de Longueville,
  Prop. 2.5; Sk16, Remark 1.5 (b)]: an almost `r`-embedding `Δ_N → ℝ^d` gives one
  `Δ_{N+r−1} → ℝ^{d+1}`. The new coordinate is the weight on the old vertices; the old
  coordinates are a Tietze extension of the old map from the old face. Of `r` pairwise disjoint
  faces, one avoids the `r − 1` new vertices, so all the points lie on the old face.

## References

* [Sk16] A. Skopenkov, *A user's guide to the topological Tverberg conjecture*, arXiv:1605.05141.
* [AKS] S. Avvakumov, R. Karasev, A. Skopenkov, *Stronger counterexamples to the topological
  Tverberg conjecture*, arXiv:1908.08731.
* M. de Longueville, *Notes on the topological Tverberg theorem*, Discrete Math. 247 (2002).
-/

noncomputable section

open Finset TopComb

namespace TopComb

variable {r : ℕ}

/-- `f : Δ_N → ℝ^d` is an *almost `r`-embedding*: it is continuous on `Δ_N`, and no `r` pairwise
disjoint nonempty faces of `Δ_N` have images with a common point [Sk16, §1.2]. -/
def IsAlmostEmb {N d : ℕ} (r : ℕ) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : Prop :=
  ContinuousOn f (Simplex N) ∧
    ∀ σ : Fin r → Finset (Fin (N + 1)), (∀ i, (σ i).Nonempty) →
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ¬ ImagesMeet f σ

/-- An almost embedding of `Δ_N` is one of `Δ_{N'}` when `N = N'` (transport along the
equality). -/
theorem exists_isAlmostEmb_of_eq {N N' d : ℕ} (h : N = N') :
    (∃ F : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsAlmostEmb r F) →
      ∃ F : (Fin (N' + 1) → ℝ) → Fin d → ℝ, IsAlmostEmb r F := by
  subst h; exact id

/-! ### The constraint lemma -/

/-- `ρ(x) = ∑_{|S| = k+2} ∏_{v ∈ S} x_v`. On `Δ_M` it vanishes exactly on the `k`-skeleton
(`TopComb.skelWeight_eq_zero`, `TopComb.card_supp_le_of_skelWeight_eq_zero`). -/
def skelWeight {M : ℕ} (k : ℕ) (x : Fin (M + 1) → ℝ) : ℝ :=
  ∑ S ∈ (univ : Finset (Fin (M + 1))).powersetCard (k + 2), ∏ v ∈ S, x v

theorem continuous_skelWeight {M : ℕ} (k : ℕ) : Continuous (skelWeight (M := M) k) := by
  unfold skelWeight
  fun_prop

theorem skelWeight_eq_zero {M k : ℕ} {x : Fin (M + 1) → ℝ} (hs : #(supp x) ≤ k + 1) :
    skelWeight k x = 0 := by
  refine sum_eq_zero fun S hS => ?_
  rw [mem_powersetCard] at hS
  obtain ⟨v, hvS, hv⟩ : ∃ v ∈ S, v ∉ supp x := by
    by_contra hc
    push Not at hc
    have := card_le_card (show S ⊆ supp x from hc)
    omega
  exact prod_eq_zero hvS (by simpa [mem_supp] using hv)

theorem card_supp_le_of_skelWeight_eq_zero {M k : ℕ} {x : Fin (M + 1) → ℝ} (hx : ∀ v, 0 ≤ x v)
    (h0 : skelWeight k x = 0) : #(supp x) ≤ k + 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (show k + 2 ≤ #(supp x) by omega)
  have hpos : 0 < ∏ v ∈ S, x v :=
    prod_pos fun v hv => lt_of_le_of_ne (hx v) (Ne.symm (mem_supp.1 (hS hv)))
  have hle : ∏ v ∈ S, x v ≤ skelWeight k x :=
    single_le_sum (f := fun S => ∏ v ∈ S, x v) (fun T _ => prod_nonneg fun v _ => hx v)
      (mem_powersetCard.2 ⟨subset_univ _, hcard⟩)
  linarith

/-- Pigeonhole for arbitrary vertex bounds: a disjoint family has a face of
dimension at most `k` if `N + 2 ≤ r(k + 2)`. -/
theorem exists_card_le_of_disjoint_le {N k : ℕ} (hN : N + 2 ≤ r * (k + 2))
    (σ : Fin r → Finset (Fin (N + 1)))
    (hdisj : ∀ i j, i ≠ j → Disjoint (σ i) (σ j)) :
    ∃ i, (σ i).card ≤ k + 1 := by
  by_contra hc
  push Not at hc
  have hsum : ∑ i, (σ i).card ≤ N + 1 := by
    rw [← card_biUnion (fun i _ j _ hij => hdisj i j hij)]
    exact (card_le_univ _).trans (by simp)
  have hlarge : ∑ _i : Fin r, (k + 2) ≤ ∑ i, (σ i).card :=
    sum_le_sum fun i _ => hc i
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hlarge
  omega

/-- The constraint lemma for every `N` with `N + 2 ≤ r(k + 2)`: if some continuous map
`Δ_N → ℝ^d` maps no `r` pairwise disjoint faces of dimension `≤ k` to a common point, then there is
an almost `r`-embedding `Δ_N → ℝ^{d+1}`. -/
theorem exists_isAlmostEmb_of_not_topPrescribableAt {N k d : ℕ} (hN : N + 2 ≤ r * (k + 2))
    (h : ¬ TopPrescribableAt r d N (fun _ => k)) :
    ∃ F : (Fin (N + 1) → ℝ) → Fin (d + 1) → ℝ, IsAlmostEmb r F := by
  unfold TopPrescribableAt at h
  push Not at h
  obtain ⟨f, hf, hno⟩ := h
  let F : (Fin (N + 1) → ℝ) → Fin (d + 1) → ℝ :=
    fun x j => if hj : (j : ℕ) < d then f x ⟨j, hj⟩ else skelWeight k x
  refine ⟨F, ?_, ?_⟩
  · refine continuousOn_pi.2 fun j => ?_
    by_cases hj : (j : ℕ) < d
    · simp only [F, hj]
      exact (continuous_apply _).comp_continuousOn hf
    · simp only [F, hj]
      exact (continuous_skelWeight k).continuousOn
  · rintro σ - hdisj ⟨y, hy⟩
    simp only [Set.mem_image] at hy
    choose x hx hxy using hy
    obtain ⟨i₀, hi₀⟩ := exists_card_le_of_disjoint_le hN σ hdisj
    have hlast : ∀ i, skelWeight k (x i) = y (Fin.last d) := fun i => by
      have := congrFun (hxy i) (Fin.last d)
      simpa [F] using this
    have h0 : ∀ i, skelWeight k (x i) = 0 := fun i => by
      rw [hlast i, ← hlast i₀]
      exact skelWeight_eq_zero ((card_le_card (hx i₀).2).trans hi₀)
    refine hno (fun i => supp (x i)) ⟨fun i => ⟨supp_nonempty_of_mem_Simplex (hx i).1,
      card_supp_le_of_skelWeight_eq_zero (hx i).1.1 (h0 i)⟩,
      fun i j hij => (hdisj i j hij).mono (hx i).2 (hx j).2⟩
      ⟨fun j => y (Fin.castSucc j), fun i => ⟨x i, ⟨(hx i).1, subset_rfl⟩, ?_⟩⟩
    funext j
    have := congrFun (hxy i) (Fin.castSucc j)
    simpa [F] using this
/-- **The constraint lemma** [Gromov, 2.9.c; Blagojević–Frick–Ziegler, Lem. 4.1 (iii), 4.2;
Sk16, Lemma 1.8; AKS, Lemma 2.1]. Let `M = (k+2)r − 2`. If some continuous map `Δ_M → ℝ^d` maps no
`r` pairwise disjoint faces of dimension `≤ k` to a common point (an almost `r`-embedding of the
`k`-skeleton, extended to `Δ_M`), then there is an almost `r`-embedding `Δ_M → ℝ^{d+1}`. -/
theorem constraint_lemma {k d : ℕ} (hr : 1 ≤ r)
    (h : ¬ TopPrescribableAt r d ((k + 2) * r - 2) (fun _ => k)) :
    ∃ F : (Fin ((k + 2) * r - 2 + 1) → ℝ) → Fin (d + 1) → ℝ, IsAlmostEmb r F :=
  exists_isAlmostEmb_of_not_topPrescribableAt (by have := Nat.mul_le_mul_right 2 hr; grind) h

/-- The constraint lemma for any `N` with `N = (k+2)r − 2`. -/
theorem constraint_lemma' {k d N : ℕ} (hr : 1 ≤ r) (hN : N = (k + 2) * r - 2)
    (h : ¬ TopPrescribableAt r d N (fun _ => k)) :
    ∃ F : (Fin (N + 1) → ℝ) → Fin (d + 1) → ℝ, IsAlmostEmb r F := by
  subst hN
  exact constraint_lemma hr h

/-! ### Lovász's join step -/

section Join

variable {N N' : ℕ}

/-- The vertices `0, …, N` of `Δ_{N'}`. -/
def lowSet (N N' : ℕ) : Finset (Fin (N' + 1)) := univ.filter fun w => (w : ℕ) < N + 1

theorem lowSet_eq_map (h : N + 1 ≤ N' + 1) : lowSet N N' = univ.map (Fin.castLEEmb h) := by
  ext w
  simp only [lowSet, mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
  exact ⟨fun hw => ⟨⟨w, hw⟩, rfl⟩, by rintro ⟨v, rfl⟩; simp; omega⟩

theorem sum_castLE_eq_sum_lowSet (h : N + 1 ≤ N' + 1) (x : Fin (N' + 1) → ℝ) :
    ∑ v : Fin (N + 1), x (Fin.castLE h v) = ∑ w ∈ lowSet N N', x w := by
  rw [lowSet_eq_map h, sum_map]
  rfl

theorem card_compl_lowSet (h : N' = N + (r - 1)) : #(lowSet N N')ᶜ = r - 1 := by
  rw [card_compl, Fintype.card_fin, lowSet_eq_map (by omega), card_map, card_univ,
    Fintype.card_fin]
  omega

/-- **Lovász's join step** [de Longueville, Prop. 2.5; Sk16, Remark 1.5 (b)]: an almost
`r`-embedding `Δ_N → ℝ^d` gives an almost `r`-embedding `Δ_{N+r−1} → ℝ^{d+1}`. -/
theorem exists_isAlmostEmb_succ (hr : 1 ≤ r) {d : ℕ} (hN' : N' = N + (r - 1))
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : IsAlmostEmb r f) :
    ∃ F : (Fin (N' + 1) → ℝ) → Fin (d + 1) → ℝ, IsAlmostEmb r F := by
  have hle : N + 1 ≤ N' + 1 := by omega
  let p : (Fin (N' + 1) → ℝ) → Fin (N + 1) → ℝ := fun x v => x (Fin.castLE hle v)
  have hp : Continuous p := by fun_prop
  -- the old face `face (lowSet N N')` is mapped into `Δ_N` by restriction
  have hpA : Set.MapsTo p (face (lowSet N N')) (Simplex N) := by
    intro x hx
    refine ⟨fun v => hx.1.1 _, ?_⟩
    rw [sum_castLE_eq_sum_lowSet hle, ← hx.1.2, ← sum_filter_add_sum_filter_not univ
      (fun w : Fin (N' + 1) => w ∈ lowSet N N')]
    simp only [filter_mem_eq_inter, univ_inter]
    rw [sum_eq_zero (s := univ.filter fun w => w ∉ lowSet N N'), add_zero]
    intro w hw
    by_contra hne
    exact (mem_filter.1 hw).2 (hx.2 (mem_supp.2 hne))
  obtain ⟨g, hgc, hgf⟩ := TopComb.exists_continuous_extension (TopComb.isClosed_face (lowSet N N'))
    (hf.1.comp hp.continuousOn hpA)
  let lam : (Fin (N' + 1) → ℝ) → ℝ := fun x => ∑ w ∈ lowSet N N', x w
  let F : (Fin (N' + 1) → ℝ) → Fin (d + 1) → ℝ :=
    fun x j => if hj : (j : ℕ) < d then g x ⟨j, hj⟩ else lam x
  refine ⟨F, ?_, ?_⟩
  · refine continuousOn_pi.2 fun j => ?_
    by_cases hj : (j : ℕ) < d
    · simp only [F, hj]
      exact ((continuous_apply _).comp hgc).continuousOn
    · simp only [F, hj]
      exact (by fun_prop : Continuous fun x : Fin (N' + 1) → ℝ =>
        ∑ w ∈ lowSet N N', x w).continuousOn
  · rintro σ hne hdisj ⟨y, hy⟩
    simp only [Set.mem_image] at hy
    choose x hx hxy using hy
    -- one of the `r` faces misses the `r - 1` new vertices
    obtain ⟨i₀, hi₀⟩ : ∃ i, σ i ⊆ lowSet N N' := by
      by_contra hc
      push Not at hc
      choose w hw hwL using fun i => not_subset.1 (hc i)
      have := card_le_card_of_injOn w (s := univ) (t := (lowSet N N')ᶜ)
        (fun i _ => mem_compl.2 (hwL i))
        (fun i _ j _ hij => by
          by_contra hne'
          exact disjoint_left.1 (hdisj i j hne') (hw i) (hij ▸ hw j))
      rw [card_univ, Fintype.card_fin, card_compl_lowSet hN'] at this
      omega
    have hsplit : ∀ i, lam (x i) + ∑ w ∈ (lowSet N N')ᶜ, x i w = 1 := fun i => by
      rw [← (hx i).1.2, ← sum_add_sum_compl (lowSet N N')]
    have hlast : ∀ i, lam (x i) = y (Fin.last d) := fun i => by
      have := congrFun (hxy i) (Fin.last d)
      simpa [F] using this
    -- so every point lies on the old face
    have hcomp0 : ∀ i, ∀ w ∈ (lowSet N N')ᶜ, x i w = 0 := by
      have h₀ : ∑ w ∈ (lowSet N N')ᶜ, x i₀ w = 0 :=
        sum_eq_zero fun w hw => by
          by_contra hne'
          exact mem_compl.1 hw (hi₀ ((hx i₀).2 (mem_supp.2 hne')))
      intro i
      have h1 : ∑ w ∈ (lowSet N N')ᶜ, x i w = 0 := by
        have a := hsplit i
        have b := hsplit i₀
        rw [hlast i] at a
        rw [hlast i₀] at b
        linarith
      exact (sum_eq_zero_iff_of_nonneg fun w _ => (hx i).1.1 w).1 h1
    have hA : ∀ i, x i ∈ face (lowSet N N') := fun i =>
      ⟨(hx i).1, fun w hw => by
        by_contra hwL
        exact mem_supp.1 hw (hcomp0 i w (mem_compl.2 hwL))⟩
    refine hf.2 (fun i => supp (p (x i))) (fun i => supp_nonempty_of_mem_Simplex (hpA (hA i)))
      (fun i j hij => disjoint_left.2 fun v hvi hvj => disjoint_left.1 (hdisj i j hij)
        ((hx i).2 (show Fin.castLE hle v ∈ supp (x i) from
          mem_supp.2 (show p (x i) v ≠ 0 from mem_supp.1 hvi)))
        ((hx j).2 (show Fin.castLE hle v ∈ supp (x j) from
          mem_supp.2 (show p (x j) v ≠ 0 from mem_supp.1 hvj))))
      ⟨fun j => y (Fin.castSucc j), fun i => ⟨p (x i), ⟨hpA (hA i), subset_rfl⟩, ?_⟩⟩
    funext j
    have := congrFun (hxy i) (Fin.castSucc j)
    simp only [F, Fin.val_castSucc, Fin.is_lt, dite_true] at this
    rw [← this, hgf (hA i)]
    rfl

end Join

/-- Iterating the join step: an almost `r`-embedding `Δ_{(r-1)(d₀+1)} → ℝ^{d₀}` gives almost
`r`-embeddings `Δ_{(r-1)(d+1)} → ℝ^d` for every `d ≥ d₀`. -/
theorem exists_isAlmostEmb_add {d₀ : ℕ} (hr : 1 ≤ r)
    (h0 : ∃ F : (Fin ((r - 1) * (d₀ + 1) + 1) → ℝ) → Fin d₀ → ℝ, IsAlmostEmb r F) (n : ℕ) :
    ∃ F : (Fin ((r - 1) * (d₀ + n + 1) + 1) → ℝ) → Fin (d₀ + n) → ℝ, IsAlmostEmb r F := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    obtain ⟨F, hF⟩ := ih
    exact exists_isAlmostEmb_succ (N' := (r - 1) * (d₀ + (n + 1) + 1)) hr (by ring) hF

end TopComb
