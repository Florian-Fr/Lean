module

public import TopComb.Tverberg.AlmostEmbedding
public import TopComb.Basic.Continuity

@[expose] public section

/-!
# Joins and join powers of almost embeddings

The join of an almost `r`-embedding `f : Δ_a → ℝ^d` and an almost `r`-embedding
`g : Δ_b → ℝ^e` is an almost `r`-embedding `f * g : Δ_{a+b+1} = Δ_a * Δ_b → ℝ^{d+e+1}`
(`TopComb.exists_isAlmostEmb_join`). On `x = s·u + t·v` (with `s + t = 1`, `u ∈ Δ_a`, `v ∈ Δ_b`) it
is `(s·f(u), t·g(v), s)`. Of `r` points with the same image, all have the same `s`, hence the same
`t = 1 − s`; one of `s`, `t` is positive, and on that side the normalized points give `r` pairwise
disjoint faces of `Δ_a` (or `Δ_b`) whose images meet.

Iterating gives the **join powers** of Blagojević–Frick–Ziegler [BFZ, Lemma 5.2; Sk16, Remark 1.5 (c)]
(`TopComb.exists_isAlmostEmb_joinPower`): an almost `r`-embedding `Δ_a → ℝ^d` gives an almost
`r`-embedding `Δ_{k(a+1)−1} → ℝ^{k(d+1)−1}` for every `k ≥ 1`.

## References

* [BFZ] P. Blagojević, F. Frick, G. Ziegler, *Barycenters of polytope skeleta and counterexamples to
  the topological Tverberg conjecture, via constraints*, arXiv:1510.07984. (Earlier versions of this
  file cited *Tverberg plus constraints*, arXiv:1401.0690, which has no join powers.)
* [Sk16] A. Skopenkov, *A user's guide to the topological Tverberg conjecture*, arXiv:1605.05141.
-/

noncomputable section

open Finset TopComb

namespace TopComb

variable {r N m d : ℕ}

/-! ### One side of the join -/

section Side

variable (e : Fin (m + 1) → Fin (N + 1))

/-- The weight `s_e(x) = ∑_v x_{e v}` of `x` on the vertices in the range of `e`. -/
def sideWt (x : Fin (N + 1) → ℝ) : ℝ := ∑ v, x (e v)

/-- The normalized restriction `s_e(x)⁻¹ • (x ∘ e)`, a point of `Δ_m` when `s_e(x) > 0`. -/
def sideNorm (x : Fin (N + 1) → ℝ) : Fin (m + 1) → ℝ := (sideWt e x)⁻¹ • fun v => x (e v)

/-- `s_e(x) • f(s_e(x)⁻¹ • (x ∘ e))` where `s_e(x) > 0`, and `0` elsewhere. -/
def sideMap (f : (Fin (m + 1) → ℝ) → Fin d → ℝ) (x : Fin (N + 1) → ℝ) : Fin d → ℝ :=
  if 0 < sideWt e x then sideWt e x • f (sideNorm e x) else 0

theorem continuous_sideWt : Continuous (sideWt e) := by
  unfold sideWt; fun_prop

theorem sideWt_nonneg {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) : 0 ≤ sideWt e x :=
  sum_nonneg fun _ _ => hx.1 _

theorem sideNorm_mem {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) (hs : 0 < sideWt e x) :
    sideNorm e x ∈ Simplex m := by
  refine ⟨fun v => mul_nonneg (inv_nonneg.2 hs.le) (hx.1 _), ?_⟩
  simp only [sideNorm, Pi.smul_apply, smul_eq_mul, ← mul_sum]
  exact inv_mul_cancel₀ hs.ne'

theorem mem_supp_sideNorm {x : Fin (N + 1) → ℝ} {v : Fin (m + 1)} (hv : v ∈ supp (sideNorm e x)) :
    e v ∈ supp x := by
  rw [mem_supp] at hv ⊢
  exact fun h => hv (by simp [sideNorm, h])

theorem continuousOn_sideMap {f : (Fin (m + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (Simplex m)) : ContinuousOn (sideMap e f) (Simplex N) := by
  obtain ⟨C, hC⟩ := norm_le_of_isCompact_continuousOn (TopComb.isCompact_Simplex m) hf
  have hn : ContinuousOn (sideNorm e) {x | x ∈ Simplex N ∧ 0 < sideWt e x} :=
    ContinuousOn.smul (ContinuousOn.inv₀ (continuous_sideWt e).continuousOn
      fun x (hx : x ∈ {x | x ∈ Simplex N ∧ 0 < sideWt e x}) => hx.2.ne')
      (by fun_prop : Continuous fun x : Fin (N + 1) → ℝ => fun v => x (e v)).continuousOn
  have hg : ContinuousOn (fun x => f (sideNorm e x)) {x | x ∈ Simplex N ∧ 0 < sideWt e x} :=
    hf.comp hn fun x hx => sideNorm_mem e hx.1 hx.2
  exact continuousOn_ite_pos_smul (continuous_sideWt e).continuousOn
    (fun x hx => sideWt_nonneg e hx) hg fun x hx hs => hC _ (sideNorm_mem e hx hs)

/-- If `r` points of pairwise disjoint faces of `Δ_N` have the same positive weight on the range
of `e` and the same value of `sideMap e f`, then `f` is not an almost `r`-embedding. -/
theorem side_false {f : (Fin (m + 1) → ℝ) → Fin d → ℝ} (hf : IsAlmostEmb r f)
    {σ : Fin r → Finset (Fin (N + 1))} (hdisj : ∀ i j, i ≠ j → Disjoint (σ i) (σ j))
    {x : Fin r → Fin (N + 1) → ℝ} (hx : ∀ i, x i ∈ face (σ i)) {s : ℝ} (hs : 0 < s)
    (hws : ∀ i, sideWt e (x i) = s) {c : Fin d → ℝ} (hc : ∀ i, sideMap e f (x i) = c) : False := by
  have hu : ∀ i, sideNorm e (x i) ∈ Simplex m := fun i =>
    sideNorm_mem e (hx i).1 ((hws i).symm ▸ hs)
  refine hf.2 (fun i => supp (sideNorm e (x i))) (fun i => supp_nonempty_of_mem_Simplex (hu i))
    (fun i j hij => disjoint_left.2 fun v hvi hvj => disjoint_left.1 (hdisj i j hij)
      ((hx i).2 (mem_supp_sideNorm e hvi)) ((hx j).2 (mem_supp_sideNorm e hvj)))
    ⟨s⁻¹ • c, fun i => ⟨sideNorm e (x i), ⟨hu i, subset_rfl⟩, ?_⟩⟩
  rw [← hc i]
  simp only [sideMap, hws i, hs, ↓reduceIte, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

end Side

/-! ### The join -/

/-- **The join of almost embeddings**: almost `r`-embeddings `Δ_a → ℝ^d` and `Δ_b → ℝ^e` give an
almost `r`-embedding `Δ_{a+b+1} → ℝ^{d+e+1}` (`N + 1 = (a + 1) + (b + 1)`, `D = d + e + 1`). -/
theorem exists_isAlmostEmb_join {a b e N D : ℕ} (hN : N + 1 = (a + 1) + (b + 1))
    (hD : D = d + e + 1) {f : (Fin (a + 1) → ℝ) → Fin d → ℝ} {g : (Fin (b + 1) → ℝ) → Fin e → ℝ}
    (hf : IsAlmostEmb r f) (hg : IsAlmostEmb r g) :
    ∃ F : (Fin (N + 1) → ℝ) → Fin D → ℝ, IsAlmostEmb r F := by
  subst hD
  let e₁ : Fin (a + 1) → Fin (N + 1) := fun v => Fin.cast hN.symm (Fin.castAdd (b + 1) v)
  let e₂ : Fin (b + 1) → Fin (N + 1) := fun v => Fin.cast hN.symm (Fin.natAdd (a + 1) v)
  have hsum : ∀ x : Fin (N + 1) → ℝ, sideWt e₁ x + sideWt e₂ x = ∑ w, x w := fun x => by
    rw [← Fin.sum_congr' x hN.symm, Fin.sum_univ_add]
    rfl
  let F : (Fin (N + 1) → ℝ) → Fin (d + e + 1) → ℝ := fun x =>
    Fin.append (Fin.append (sideMap e₁ f x) (sideMap e₂ g x)) fun _ : Fin 1 => sideWt e₁ x
  refine ⟨F, continuousOn_pi.2 fun j => ?_, ?_⟩
  · induction j using Fin.addCases with
    | left j =>
      induction j using Fin.addCases with
      | left j =>
        simp only [F, Fin.append_left]
        exact (continuous_apply j).comp_continuousOn (continuousOn_sideMap e₁ hf.1)
      | right j =>
        simp only [F, Fin.append_left, Fin.append_right]
        exact (continuous_apply j).comp_continuousOn (continuousOn_sideMap e₂ hg.1)
    | right j =>
      simp only [F, Fin.append_right]
      exact (continuous_sideWt e₁).continuousOn
  · rintro σ - hdisj ⟨y, hy⟩
    simp only [Set.mem_image] at hy
    choose x hx hxy using hy
    have h₁ : ∀ i, sideWt e₁ (x i) = y (Fin.natAdd (d + e) 0) := fun i => by
      simpa [F] using congrFun (hxy i) (Fin.natAdd (d + e) 0)
    have hf₁ : ∀ i, sideMap e₁ f (x i) = fun j => y (Fin.castAdd 1 (Fin.castAdd e j)) :=
      fun i => funext fun j => by simpa [F] using congrFun (hxy i) (Fin.castAdd 1 (Fin.castAdd e j))
    have hg₂ : ∀ i, sideMap e₂ g (x i) = fun j => y (Fin.castAdd 1 (Fin.natAdd d j)) :=
      fun i => funext fun j => by simpa [F] using congrFun (hxy i) (Fin.castAdd 1 (Fin.natAdd d j))
    have h₂ : ∀ i, sideWt e₂ (x i) = 1 - y (Fin.natAdd (d + e) 0) := fun i => by
      have := hsum (x i)
      rw [(hx i).1.2, h₁ i] at this
      linarith
    rcases lt_or_ge 0 (y (Fin.natAdd (d + e) 0)) with hs | hs
    · exact side_false e₁ hf hdisj hx hs h₁ hf₁
    · exact side_false e₂ hg hdisj hx (by linarith) h₂ hg₂

/-- **Join powers** [Blagojević–Frick–Ziegler; Sk16, Remark 1.5 (c)]: an almost `r`-embedding
`Δ_a → ℝ^d` gives an almost `r`-embedding `Δ_{k(a+1)−1} → ℝ^{k(d+1)−1}` for every `k ≥ 1`. -/
theorem exists_isAlmostEmb_joinPower {a : ℕ} {f : (Fin (a + 1) → ℝ) → Fin d → ℝ}
    (hf : IsAlmostEmb r f) {k : ℕ} (hk : 1 ≤ k) :
    ∃ F : (Fin (k * (a + 1) - 1 + 1) → ℝ) → Fin (k * (d + 1) - 1) → ℝ, IsAlmostEmb r F := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [show 1 * (a + 1) - 1 = a by omega, show 1 * (d + 1) - 1 = d by omega]
    exact ⟨f, hf⟩
  | succ k hk ih =>
    obtain ⟨F, hF⟩ := ih
    refine exists_isAlmostEmb_join (a := k * (a + 1) - 1) (b := a) (e := d) ?_ ?_ hF hf
    · have h1 : 0 < k * (a + 1) := Nat.mul_pos (by omega) (by omega)
      rw [show (k + 1) * (a + 1) = k * (a + 1) + (a + 1) by ring]
      generalize k * (a + 1) = P at *
      omega
    · have h1 : 0 < k * (d + 1) := Nat.mul_pos (by omega) (by omega)
      rw [show (k + 1) * (d + 1) = k * (d + 1) + (d + 1) by ring]
      generalize k * (d + 1) = P at *
      omega

end TopComb
