module

public import TopComb.PL.Intersection
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

/-!
# Strong general position: multiple-point sets of the expected dimension

The weak notion `IsGP K dd f` of `PL/Intersection.lean` only constrains the `r`-fold
coincidences on cells of `Π_r^{d₁,…,d_r}(K)`. It allows, for instance, three sheets of `f`
through one point of `ℝ^d` whose pairwise coincidences are all isolated and transverse. General
position in [paper, §§5–7] (as in Rourke–Sanderson and Zeeman) is stronger: for faces
`ρ₁, …, ρ_m` of `K` (not necessarily disjoint), the set of `m`-tuples of pairwise distinct points
`zⱼ ∈ ρⱼ` with a common image has dimension at most `∑ dim ρⱼ - (m - 1) d`, and is empty when
that number is negative.

Encoding:
* `DimLE S k`: `S` is covered by finitely many affine subspaces of dimension `≤ k` (`k : ℤ`). For
  the polyhedral sets that occur this is "`dim S ≤ k`". If `k < 0` it says `S = ∅`
  (`DimLE.eq_empty`).
* `coinSet f ρ`: the `m`-tuples of pairwise distinct points `zⱼ ∈ ρⱼ` with `f z₁ = ⋯ = f z_m`.
* `IsStrongGP K f`: for every `m ≥ 2` and faces `ρ₁, …, ρ_m` of `K`,
  `DimLE (coinSet f ρ) (∑ⱼ dim ρⱼ - (m - 1) d)`.

A simplexwise-affine map with generic vertex images (on some subdivision) is strongly in general
position; this is part of `PLApproxStatement` (proved: `exists_isGP_isStrongGP_approx`). An
injective map is strongly in general position (`isStrongGP_of_injOn`).

The consequence used for [paper, Thm. 6.1] (`IsStrongGP.eq_of_mem_interPts`): if all faces of
`K` have dimension `≤ d - 2`, an `r`-fold coincidence on a top cell (`∑ dim σᵢ = (r-1)d`) has no
further preimage. In particular no three sheets of a top coincidence pass through one point.
-/

noncomputable section

open Finset

namespace TopComb

variable {N d : ℕ}

/-! ### Dimension bounds by affine covers -/

/-- `S` is covered by finitely many affine subspaces of dimension at most `k`. -/
def DimLE {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) (k : ℤ) : Prop :=
  ∃ (n : ℕ) (P : Fin n → AffineSubspace ℝ E),
    S ⊆ ⋃ i, (P i : Set E) ∧ ∀ i, (Module.finrank ℝ (P i).direction : ℤ) ≤ k

theorem DimLE.mono {E : Type*} [AddCommGroup E] [Module ℝ E] {S T : Set E} {k l : ℤ}
    (h : DimLE T k) (hST : S ⊆ T) (hkl : k ≤ l) : DimLE S l := by
  obtain ⟨n, P, hT, hP⟩ := h
  exact ⟨n, P, hST.trans hT, fun i => (hP i).trans hkl⟩

theorem dimLE_empty {E : Type*} [AddCommGroup E] [Module ℝ E] (k : ℤ) : DimLE (∅ : Set E) k :=
  ⟨0, Fin.elim0, Set.empty_subset _, fun i => i.elim0⟩

/-- A set of negative dimension is empty. -/
theorem DimLE.eq_empty {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E} {k : ℤ}
    (h : DimLE S k) (hk : k < 0) : S = ∅ := by
  obtain ⟨n, P, hS, hP⟩ := h
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 (hS hz)
  have := hP i
  omega

/-! ### Multiple-point sets -/

/-- The `m`-tuples of pairwise distinct points `zⱼ ∈ ρⱼ` with a common image under `f`. -/
def coinSet (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) {m : ℕ} (ρ : Fin m → Finset (Fin (N + 1))) :
    Set (Fin m → Fin (N + 1) → ℝ) :=
  {z | (∀ j, z j ∈ face (ρ j)) ∧ Function.Injective z ∧ ∀ j k, f (z j) = f (z k)}

/-- **Strong general position**: for faces `ρ₁, …, ρ_m` of `K` (`m ≥ 2`), the `m`-fold
multiple-point set `coinSet f ρ` has dimension at most `∑ⱼ dim ρⱼ - (m - 1) d`. -/
def IsStrongGP (K : Cx N) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : Prop :=
  ∀ (m : ℕ) (ρ : Fin m → Finset (Fin (N + 1))), 2 ≤ m → (∀ j, ρ j ∈ K.faces) →
    DimLE (coinSet f ρ) (∑ j, ((#(ρ j) : ℤ) - 1) - ((m : ℤ) - 1) * d)

/-- An injective map has no multiple points, so it is strongly in general position. -/
theorem isStrongGP_of_injOn {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : Set.InjOn f K.space) : IsStrongGP K f := by
  intro m ρ hm hρ
  convert dimLE_empty (E := Fin m → Fin (N + 1) → ℝ) _
  refine Set.eq_empty_of_forall_notMem fun z ⟨hz, hinj, hzf⟩ => ?_
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hspace : ∀ j, z j ∈ K.space := fun j =>
    ⟨(hz j).1.1, (hz j).1.2,
      K.down_closed _ (hρ j) _ (hz j).2 (supp_nonempty_of_mem_Simplex (hz j).1)⟩
  exact h01 (hinj (hf (hspace _) (hspace _) (hzf _ _)))

/-- Points of disjoint faces are distinct. -/
theorem ne_of_mem_face_of_disjoint {σ τ : Finset (Fin (N + 1))} (hστ : Disjoint σ τ)
    {x y : Fin (N + 1) → ℝ} (hx : x ∈ face σ) (hy : y ∈ face τ) : x ≠ y := by
  rintro rfl
  obtain ⟨v, hv⟩ := supp_nonempty_of_mem_Simplex hx.1
  exact Finset.disjoint_left.1 hστ (hx.2 hv) (hy.2 hv)

/-- **No extra sheets through a top coincidence.** Let all faces of `K` have dimension
`≤ d - 2`, and let `σ₁, …, σ_r` be pairwise disjoint faces of `K` with
`∑ dim σᵢ = (r - 1) d`. If `f` is strongly in general position, `x ∈ interPts f σ` and
`z ∈ |K|` has the same image as the `xᵢ`, then `z = xᵢ` for some `i`: the `(r+1)`-fold
multiple-point set has expected dimension `dim τ - d < 0`. -/
theorem IsStrongGP.eq_of_mem_interPts {r : ℕ} {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsStrongGP K f) (hK : ∀ τ ∈ K.faces, #τ + 1 ≤ d) (hr : 1 ≤ r)
    {σ : Fin r → Finset (Fin (N + 1))} (hσK : ∀ i, σ i ∈ K.faces)
    (hσd : ∀ i j, i ≠ j → Disjoint (σ i) (σ j)) (hsum : ∑ i, (#(σ i) - 1) = (r - 1) * d)
    {x : Fin r → Fin (N + 1) → ℝ} (hx : x ∈ interPts f σ) {z : Fin (N + 1) → ℝ}
    (hz : z ∈ K.space) (hfz : ∀ i, f z = f (x i)) : ∃ i, z = x i := by
  by_contra hne
  push Not at hne
  obtain ⟨hxσ, hxf⟩ := hx
  let τ := supp z
  have hτ : τ ∈ K.faces := hz.2.2
  have hzτ : z ∈ face τ := mem_face_supp ⟨hz.1, hz.2.1⟩
  -- the `(r+1)`-tuple `(z, x₁, …, x_r)` on the faces `(τ, σ₁, …, σ_r)`
  have hmem : (Fin.cons z x : Fin (r + 1) → Fin (N + 1) → ℝ) ∈
      coinSet f (Fin.cons τ σ : Fin (r + 1) → Finset (Fin (N + 1))) := by
    refine ⟨fun j => ?_, fun j k hjk => ?_, fun j k => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) j
      · simpa using hzτ
      · simpa using hxσ i
    · induction j using Fin.cases with
      | zero =>
        induction k using Fin.cases with
        | zero => rfl
        | succ k => exact absurd (by simpa using hjk) (hne k)
      | succ j =>
        induction k using Fin.cases with
        | zero => exact absurd (by simpa using hjk.symm) (hne j)
        | succ k =>
          simp only [Fin.cons_succ] at hjk
          by_cases hjk' : j = k
          · rw [hjk']
          · exact absurd hjk (ne_of_mem_face_of_disjoint (hσd j k hjk') (hxσ j) (hxσ k))
    · have hall : ∀ j, f ((Fin.cons z x : Fin (r + 1) → Fin (N + 1) → ℝ) j) = f z := by
        intro j
        induction j using Fin.cases with
        | zero => simp
        | succ j => simp [hfz j]
      rw [hall j, hall k]
  have hρK : ∀ j, (Fin.cons τ σ : Fin (r + 1) → Finset (Fin (N + 1))) j ∈ K.faces := by
    intro j
    induction j using Fin.cases with
    | zero => simpa using hτ
    | succ i => simpa using hσK i
  have hdim := hf (r + 1) _ (by omega) hρK
  refine (hdim.eq_empty ?_).subset hmem
  have hτd := hK τ hτ
  have hτ1 : 1 ≤ #τ := (K.nonempty_of_mem τ hτ).card_pos
  have hσ1 : ∀ i, 1 ≤ #(σ i) := fun i => (K.nonempty_of_mem _ (hσK i)).card_pos
  have hsumZ : ∑ i, ((#(σ i) : ℤ) - 1) = ((r : ℤ) - 1) * d := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hsum
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hr, Nat.cast_one] at h
    rw [← h]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.cast_sub (hσ1 i), Nat.cast_one]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, hsumZ]
  push_cast
  have : (#τ : ℤ) + 1 ≤ d := by exact_mod_cast hτd
  nlinarith

end TopComb

end
